import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DivisorMoments
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.SmoothPoisson
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.PhaseTransform
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.Defs
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.LandreauShiu
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.CompPhaseTransform
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.CompDispHelpers
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.CompDispBase

open Finset BigOperators
open FouvryRadziwill (tau dyadic2 psiBump)

namespace FouvryRadziwillComp

/-! ### Off-Diagonal Bad-Tail Helpers for `compDispWBad` -/

private noncomputable def compWm (M : ℝ) (a : ℤ) (q₁ q₂ n₁ n₂ : ℕ) : ℝ :=
  ∑ _m ∈ (Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊).filter (fun m : ℕ =>
      (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
    (1 : ℝ)

private lemma compWm_nonneg (M : ℝ) (a : ℤ) (q₁ q₂ n₁ n₂ : ℕ) :
    0 ≤ compWm M a q₁ q₂ n₁ n₂ :=
  Finset.sum_nonneg fun _ _ => zero_le_one

private lemma compWm_comm (M : ℝ) (a : ℤ) (q₁ q₂ n₁ n₂ : ℕ) :
    compWm M a q₁ q₂ n₁ n₂ = compWm M a q₂ q₁ n₂ n₁ := by
  unfold compWm
  congr 1
  ext m
  simp only [Finset.mem_filter]
  tauto

private lemma norm_sum_psiBump_filter_le_card_Ioc {r : ℕ} (hr : 1 ≤ r) {M : ℝ} (hM : 1 ≤ M)
    (P : ℕ → Prop) [DecidablePred P] :
    ‖∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter P, (psiBump r ((m : ℝ) / M) : ℂ)‖ ≤
      ∑ _m ∈ (Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊).filter P, (1 : ℝ) := by
  have h1 : ‖∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter P,
      (psiBump r ((m : ℝ) / M) : ℂ)‖ ≤
      ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter P, psiBump r ((m : ℝ) / M) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (FouvryRadziwill.psiBump_nonneg r _)]
  have h2 : ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter P, psiBump r ((m : ℝ) / M) =
      ∑ m ∈ ((Finset.Icc 1 ⌊3 * M⌋₊).filter P).filter
          (fun m : ℕ => psiBump r ((m : ℝ) / M) ≠ 0),
        psiBump r ((m : ℝ) / M) :=
    (Finset.sum_filter_ne_zero _).symm
  have hsub : ((Finset.Icc 1 ⌊3 * M⌋₊).filter P).filter
      (fun m : ℕ => psiBump r ((m : ℝ) / M) ≠ 0) ⊆
      (Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊).filter P := by
    intro m hm
    obtain ⟨hm1, hne⟩ := Finset.mem_filter.mp hm
    obtain ⟨_, hP⟩ := Finset.mem_filter.mp hm1
    exact Finset.mem_filter.mpr ⟨psiBump_ne_zero_mem_Ioc hr hM hne, hP⟩
  calc
    ‖∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter P, (psiBump r ((m : ℝ) / M) : ℂ)‖
      ≤ ∑ m ∈ ((Finset.Icc 1 ⌊3 * M⌋₊).filter P).filter
            (fun m : ℕ => psiBump r ((m : ℝ) / M) ≠ 0),
          psiBump r ((m : ℝ) / M) := h1.trans (le_of_eq h2)
    _ ≤ ∑ _m ∈ ((Finset.Icc 1 ⌊3 * M⌋₊).filter P).filter
            (fun m : ℕ => psiBump r ((m : ℝ) / M) ≠ 0), (1 : ℝ) :=
        Finset.sum_le_sum fun m _ => FouvryRadziwill.psiBump_le_one r _
    _ ≤ ∑ _m ∈ (Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊).filter P, (1 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => zero_le_one

private lemma sum_ind_compSet_dvd_le_tau {Q : ℝ} {a : ℤ} {m n : ℕ}
    (hne : ((m * n : ℕ) : ℤ) ≠ a) :
    (∑ _q ∈ (compSet Q a).filter (fun q : ℕ => (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)), (1 : ℝ)) ≤
      tau (((m * n : ℕ) : ℤ) - a).natAbs := by
  have hsub : (compSet Q a).filter (fun q : ℕ => (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)) ⊆
      ((((m * n : ℕ) : ℤ) - a).natAbs).divisors := by
    intro q hq
    have hdvd : (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) := (Finset.mem_filter.mp hq).2
    refine Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp hdvd, ?_⟩
    exact Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  unfold tau
  exact_mod_cast Finset.card_le_card hsub

private lemma one_le_tau_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) ≤ tau n := by
  have hmem : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  have hcard : 1 ≤ n.divisors.card := Finset.card_pos.mpr ⟨1, hmem⟩
  unfold tau
  exact_mod_cast hcard

private lemma comp_shifted_ap_cond {M N x Q : ℝ} {a : ℤ} {q n : ℕ}
    (hN : 2 ≤ N) (hNM : N ≤ M) (hx_lo : M * N / 2 ≤ x)
    (hx_big : 42 * (2 : ℝ) ^ (20 : ℕ) ≤ x)
    (hQ : 1 ≤ Q) (hQMx : Q * x ^ ((1 : ℝ) / 10) ≤ M)
    (ha_le : (a.natAbs : ℝ) ≤ x / 12)
    (hq1 : 1 ≤ q) (hq_le : (q : ℝ) ≤ 2 * Q)
    (hn : n ∈ dyadic2 N) :
    (10 * M * (n : ℝ) + (a.natAbs : ℝ) + 2) ^ ((1 : ℝ) / (20 : ℕ)) ≤ M / (q : ℝ) := by
  have hx_pos : 0 < x := by nlinarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hM_pos : 0 < M := by linarith
  have hn_le : (n : ℝ) ≤ 2 * N := FouvryRadziwill.dyadic2_le (by linarith) hn
  have harg_le : 10 * M * (n : ℝ) + (a.natAbs : ℝ) + 2 ≤ 42 * x := by
    have h1 : 10 * M * (n : ℝ) ≤ 20 * M * N := by nlinarith
    have h2 : 20 * M * N ≤ 40 * x := by linarith
    have h3 : 2 ≤ x := by nlinarith
    linarith
  have hMq_ge : (1 / 2) * x ^ ((1 : ℝ) / 10) ≤ M / (q : ℝ) := by
    have h1 : (1 / 2) * x ^ ((1 : ℝ) / 10) = (Q * x ^ ((1 : ℝ) / 10)) / (2 * Q) := by
      have hQne : Q ≠ 0 := by linarith
      field_simp [hQne]
    rw [h1]
    calc
      (Q * x ^ ((1 : ℝ) / 10)) / (2 * Q)
        ≤ M / (2 * Q) := div_le_div_of_nonneg_right hQMx (by linarith)
      _ ≤ M / (q : ℝ) := div_le_div_of_nonneg_left hM_pos.le hq_pos hq_le
  have hpow20 : 42 * x ≤ (M / (q : ℝ)) ^ (20 : ℕ) := by
    have h1 : ((1 / 2) * x ^ ((1 : ℝ) / 10)) ^ (20 : ℕ) = (1 / (2 : ℝ) ^ (20 : ℕ)) * x ^ 2 := by
      rw [mul_pow, one_div_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 10)) 20,
        ← Real.rpow_mul hx_pos.le]
      have hexp : (1 : ℝ) / 10 * ((20 : ℕ) : ℝ) = (2 : ℕ) := by norm_num
      rw [hexp, Real.rpow_natCast]
    have h2 : 42 * x ≤ (1 / (2 : ℝ) ^ (20 : ℕ)) * x ^ 2 := by
      have h2p : (0 : ℝ) < (2 : ℝ) ^ (20 : ℕ) := by positivity
      rw [one_div, inv_mul_eq_div, le_div_iff₀ h2p]
      nlinarith
    calc
      42 * x ≤ ((1 / 2) * x ^ ((1 : ℝ) / 10)) ^ (20 : ℕ) := by linarith
      _ ≤ (M / (q : ℝ)) ^ (20 : ℕ) := pow_le_pow_left₀ (by positivity) hMq_ge 20
  have harg_nn : 0 ≤ 10 * M * (n : ℝ) + (a.natAbs : ℝ) + 2 := by positivity
  calc
    (10 * M * (n : ℝ) + (a.natAbs : ℝ) + 2) ^ ((1 : ℝ) / (20 : ℕ))
      ≤ (42 * x) ^ ((1 : ℝ) / (20 : ℕ)) :=
        Real.rpow_le_rpow harg_nn harg_le (by positivity)
    _ ≤ ((M / (q : ℝ)) ^ (20 : ℕ)) ^ ((1 : ℝ) / (20 : ℕ)) :=
        Real.rpow_le_rpow (by linarith) hpow20 (by positivity)
    _ = ((M / (q : ℝ)) ^ ((20 : ℕ) : ℝ)) ^ ((1 : ℝ) / (20 : ℕ)) := by
        rw [Real.rpow_natCast]
    _ = M / (q : ℝ) := by
        rw [← Real.rpow_mul (by positivity)]
        have h1 : ((20 : ℕ) : ℝ) * ((1 : ℝ) / (20 : ℕ)) = 1 := by norm_num
        rw [h1, Real.rpow_one]

private lemma sum_tau_pow_div_compSet_dvd (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℝ) (a : ℤ) (d : ℕ),
      1 ≤ Q → 1 ≤ d →
      ∑ q ∈ (compSet Q a).filter (fun q : ℕ => d ∣ q),
        tau q ^ B / (q : ℝ) ≤
      C * (tau d ^ B / (d : ℝ)) * (Real.log (4 * Q)) ^ (2 ^ B + 1) := by
  obtain ⟨Cdiv, hCdiv, hdiv⟩ := FouvryRadziwill.sum_tau_pow_div_le B
  refine ⟨Cdiv, hCdiv, fun Q a d hQ hd1 => ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hlog4Q_nn : 0 ≤ Real.log (4 * Q) := Real.log_nonneg (by linarith)
  by_cases hd_le : (d : ℝ) ≤ 2 * Q
  · have hX1 : 1 ≤ 2 * Q / (d : ℝ) := (one_le_div hd_pos).mpr hd_le
    have hsub : (compSet Q a).filter (fun q : ℕ => d ∣ q) ⊆
        (Finset.Icc 1 ⌊2 * Q / (d : ℝ)⌋₊).image (fun k => d * k) := by
      intro q hq
      obtain ⟨hqC, hdv⟩ := Finset.mem_filter.mp hq
      have hp := compSet_mem_props hQ hqC
      obtain ⟨k, rfl⟩ := hdv
      refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra hk0; push Not at hk0; interval_cases k; simp at hp
      · have hdk : (d : ℝ) * (k : ℝ) ≤ 2 * Q := by
          have h1 : ((d * k : ℕ) : ℝ) ≤ 2 * Q := hp.2.2.2.2.2
          push_cast at h1; exact h1
        exact (Nat.le_floor_iff (by positivity)).mpr ((le_div_iff₀ hd_pos).mpr (by linarith))
    have hlog_le : Real.log (2 * (2 * Q / (d : ℝ))) ≤ Real.log (4 * Q) := by
      refine Real.log_le_log (by positivity) ?_
      have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have h1 : 2 * Q / (d : ℝ) ≤ 2 * Q := div_le_self (by linarith) hd1R
      linarith
    have hlog_nn : 0 ≤ Real.log (2 * (2 * Q / (d : ℝ))) := Real.log_nonneg (by linarith)
    calc
      ∑ q ∈ (compSet Q a).filter (fun q : ℕ => d ∣ q), tau q ^ B / (q : ℝ)
        ≤ ∑ q ∈ (Finset.Icc 1 ⌊2 * Q / (d : ℝ)⌋₊).image (fun k => d * k),
            tau q ^ B / (q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            div_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) B) (Nat.cast_nonneg _)
      _ ≤ ∑ k ∈ Finset.Icc 1 ⌊2 * Q / (d : ℝ)⌋₊,
            tau (d * k) ^ B / ((d * k : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg fun _ _ =>
            div_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) B) (Nat.cast_nonneg _)
      _ ≤ ∑ k ∈ Finset.Icc 1 ⌊2 * Q / (d : ℝ)⌋₊,
            (tau d ^ B / (d : ℝ)) * (tau k ^ B / (k : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hmul : tau (d * k) ^ B ≤
              tau d ^ B * tau k ^ B := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (FouvryRadziwill.tau_nonneg _)
              (FouvryRadziwill.tau_mul_le d k hd1 hk1) B
          push_cast
          calc
            tau (d * k) ^ B / ((d : ℝ) * (k : ℝ))
              ≤ (tau d ^ B * tau k ^ B) / ((d : ℝ) * (k : ℝ)) :=
                div_le_div_of_nonneg_right hmul (by positivity)
            _ = (tau d ^ B / (d : ℝ)) * (tau k ^ B / (k : ℝ)) := by
                ring
      _ = (tau d ^ B / (d : ℝ)) *
            ∑ k ∈ Finset.Icc 1 ⌊2 * Q / (d : ℝ)⌋₊, tau k ^ B / (k : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (tau d ^ B / (d : ℝ)) *
            (Cdiv * (Real.log (2 * (2 * Q / (d : ℝ)))) ^ (2 ^ B + 1)) :=
          mul_le_mul_of_nonneg_left (hdiv (2 * Q / (d : ℝ)) hX1)
            (div_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg d) B) hd_pos.le)
      _ ≤ (tau d ^ B / (d : ℝ)) * (Cdiv * (Real.log (4 * Q)) ^ (2 ^ B + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le _) hCdiv.le)
            (div_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg d) B) hd_pos.le)
      _ = Cdiv * (tau d ^ B / (d : ℝ)) * (Real.log (4 * Q)) ^ (2 ^ B + 1) := by
          ring
  · push Not at hd_le
    have hemp : (compSet Q a).filter (fun q : ℕ => d ∣ q) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun q hq hdv => ?_
      have hp := compSet_mem_props hQ hq
      have h1 : (d : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_dvd hp.1 hdv
      linarith [hp.2.2.2.2.2]
    rw [hemp, Finset.sum_empty]
    exact mul_nonneg (mul_nonneg hCdiv.le
      (div_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg d) B) hd_pos.le))
      (pow_nonneg hlog4Q_nn _)

private lemma sum_WBad_m_single :
    ∃ (C : ℝ) (κ B : ℕ), 0 < C ∧ ∀ (M N x Q : ℝ) (a : ℤ) (q nA nB : ℕ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
      42 * (2 : ℝ) ^ (20 : ℕ) ≤ x →
      1 ≤ Q → Q * x ^ ((1 : ℝ) / 10) ≤ M →
      (a.natAbs : ℝ) ≤ x / 12 →
      q ∈ compSet Q a → nA ∈ dyadic2 N → nB ∈ dyadic2 N →
      Nat.Coprime nA q →
      ∑ q' ∈ compSet Q a, compWm M a q q' nA nB ≤
        C * (M / (q : ℝ)) * tau nB ^ B * tau q ^ B *
          (Real.log (2 * x)) ^ κ := by
  obtain ⟨Csh, κsh, Bsh, hCsh, hsh⟩ := sum_tau_pow_ap_shifted 1 20 (by norm_num) (by norm_num)
  refine ⟨Csh * (4 : ℝ) ^ κsh, κsh, Bsh, by positivity,
    fun M N x Q a q nA nB hN hNM hx_lo hx_hi hx_big hQ hQMx ha_le hq hnA hnB hcop => ?_⟩
  have hM0 : 0 ≤ M := by linarith
  have hp := compSet_mem_props hQ hq
  have hnB_pos : 1 ≤ nB := FouvryRadziwill.dyadic2_pos (by linarith) hnB
  have hnB_le : (nB : ℝ) ≤ 2 * N := FouvryRadziwill.dyadic2_le (by linarith) hnB
  have hswap : ∑ q' ∈ compSet Q a, compWm M a q q' nA nB =
      ∑ m ∈ (Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊).filter
          (fun m : ℕ => (q : ℤ) ∣ (((m * nA : ℕ) : ℤ) - a)),
        ∑ _q' ∈ (compSet Q a).filter (fun q' : ℕ => (q' : ℤ) ∣ (((m * nB : ℕ) : ℤ) - a)),
          (1 : ℝ) := by
    unfold compWm
    have h1 : ∀ q' : ℕ,
        ∑ _m ∈ (Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊).filter (fun m : ℕ =>
            (q : ℤ) ∣ (((m * nA : ℕ) : ℤ) - a) ∧ (q' : ℤ) ∣ (((m * nB : ℕ) : ℤ) - a)), (1 : ℝ) =
        ∑ m ∈ (Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊).filter
            (fun m : ℕ => (q : ℤ) ∣ (((m * nA : ℕ) : ℤ) - a)),
          if (q' : ℤ) ∣ (((m * nB : ℕ) : ℤ) - a) then (1 : ℝ) else 0 := fun q' => by
      rw [← Finset.sum_filter, Finset.filter_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_filter]
  let r₀ : ℕ := Int.toNat ((a * (BettinChandee.invVal nA q : ℤ)) % (q : ℤ))
  have hr₀ : ∀ m : ℕ, (q : ℤ) ∣ (((m * nA : ℕ) : ℤ) - a) ↔ m % q = r₀ % q := by
    intro m
    rw [dvd_mul_sub_iff_modEq_comp hp.1 hcop, Int.ModEq]
    have hqposZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hp.1
    have hr0_nn : 0 ≤ (a * (BettinChandee.invVal nA q : ℤ)) % (q : ℤ) :=
      Int.emod_nonneg _ hqposZ.ne'
    have hr0_lt : (a * (BettinChandee.invVal nA q : ℤ)) % (q : ℤ) < (q : ℤ) :=
      Int.emod_lt_of_pos _ hqposZ
    have hr0_cast : (r₀ : ℤ) = (a * (BettinChandee.invVal nA q : ℤ)) % (q : ℤ) :=
      Int.toNat_of_nonneg hr0_nn
    have hr0_mod : r₀ % q = r₀ := Nat.mod_eq_of_lt (by omega)
    rw [hr0_mod, ← hr0_cast, ← Int.natCast_emod, Int.ofNat_inj]
  have hfilt_eq : (Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊).filter
        (fun m : ℕ => (q : ℤ) ∣ (((m * nA : ℕ) : ℤ) - a)) =
      (Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊).filter
        (fun m : ℕ => m % q = r₀ % q ∧ ((m * nB : ℕ) : ℤ) ≠ a) := by
    ext m
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hm, hdvd⟩
      exact ⟨hm, (hr₀ m).mp hdvd, mn_ne_a_of_mem_Ioc hN hNM hx_hi ha_le hm hnB⟩
    · rintro ⟨hm, hmod, _⟩
      exact ⟨hm, (hr₀ m).mpr hmod⟩
  have hU_le : (10 * M * (nB : ℝ) + (a.natAbs : ℝ) + 2) ^ ((1 : ℝ) / ((20 : ℕ) : ℝ)) ≤ M / (q : ℝ) :=
    comp_shifted_ap_cond hN hNM hx_lo hx_big hQ hQMx ha_le hp.1 hp.2.2.2.2.2 hnB
  have hap := hsh M q r₀ nB a (by linarith) hp.1 hnB_pos hp.2.1 hU_le
  have harg_le : 10 * M * (nB : ℝ) + (a.natAbs : ℝ) + 2 ≤ 42 * x := by
    have h1 : 10 * M * (nB : ℝ) ≤ 20 * M * N := by nlinarith
    have h2 : 20 * M * N ≤ 40 * x := by linarith
    have h3 : 2 ≤ x := by nlinarith
    linarith
  have hlog_le : Real.log (10 * M * (nB : ℝ) + (a.natAbs : ℝ) + 2) ≤ 4 * Real.log (2 * x) :=
    (Real.log_le_log (by positivity) harg_le).trans (comp_log_fortyTwo_x_le hN hNM hx_lo)
  have hlog_nn : 0 ≤ Real.log (10 * M * (nB : ℝ) + (a.natAbs : ℝ) + 2) :=
    Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) a.natAbs])
  have hlog_pow : (Real.log (10 * M * (nB : ℝ) + (a.natAbs : ℝ) + 2)) ^ κsh ≤
      (4 : ℝ) ^ κsh * (Real.log (2 * x)) ^ κsh := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hlog_nn hlog_le κsh
  rw [hswap]
  calc
    ∑ m ∈ (Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊).filter
        (fun m : ℕ => (q : ℤ) ∣ (((m * nA : ℕ) : ℤ) - a)),
        ∑ _q' ∈ (compSet Q a).filter (fun q' : ℕ => (q' : ℤ) ∣ (((m * nB : ℕ) : ℤ) - a)), (1 : ℝ)
      ≤ ∑ m ∈ (Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊).filter
          (fun m : ℕ => (q : ℤ) ∣ (((m * nA : ℕ) : ℤ) - a)),
          (tau (((m * nB : ℕ) : ℤ) - a).natAbs) ^ (1 : ℕ) := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [pow_one]
        exact sum_ind_compSet_dvd_le_tau
          (mn_ne_a_of_mem_Ioc hN hNM hx_hi ha_le (Finset.mem_filter.mp hm).1 hnB)
    _ = ∑ m ∈ (Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊).filter
          (fun m : ℕ => m % q = r₀ % q ∧ ((m * nB : ℕ) : ℤ) ≠ a),
          (((((m * nB : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (1 : ℕ)) := by
        rw [hfilt_eq]; rfl
    _ ≤ Csh * (M / (q : ℝ)) * tau nB ^ Bsh * tau q ^ Bsh *
          (Real.log (10 * M * (nB : ℝ) + (a.natAbs : ℝ) + 2)) ^ κsh := hap
    _ ≤ Csh * (M / (q : ℝ)) * tau nB ^ Bsh * tau q ^ Bsh *
          ((4 : ℝ) ^ κsh * (Real.log (2 * x)) ^ κsh) :=
        mul_le_mul_of_nonneg_left hlog_pow
          (mul_nonneg (mul_nonneg (mul_nonneg hCsh.le (by positivity))
            (pow_nonneg (FouvryRadziwill.tau_nonneg _) _))
            (pow_nonneg (FouvryRadziwill.tau_nonneg _) _))
    _ = (Csh * (4 : ℝ) ^ κsh) * (M / (q : ℝ)) * tau nB ^ Bsh *
          tau q ^ Bsh * (Real.log (2 * x)) ^ κsh := by ring

/-! ### Small-`x` Bound for `compDispWBad` -/

private lemma norm_compDispWBad_small_x (k r : ℕ) (_hr : 1 ≤ r) :
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧ ∀ (M N x Q D : ℝ) (a : ℤ) (c β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → x < 42 * (2 : ℝ) ^ (20 : ℕ) →
      1 ≤ Q → Q * x ^ ((1 : ℝ) / 10) ≤ M →
      1 ≤ D → D ^ (10 : ℕ) < N →
      (∀ q : ℕ, ‖c q‖ ≤ 1) →
      (∀ n ∈ dyadic2 N, ‖β n‖ ≤ tau n ^ k) →
      ‖compDispWBad r M N Q D a c β‖ ≤ C * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by
  obtain ⟨C1, hC1, hβ1⟩ := comp_sum_beta_norm_le k
  let X0 : ℝ := 42 * (2 : ℝ) ^ (20 : ℕ)
  refine ⟨12 * C1 ^ 2 * X0 ^ 3, 2 * 2 ^ k, by positivity,
    fun M N x Q D a c β hN hNM hx_lo hx_sm hQ hQMx hD1 hDN10 hc hβ => ?_⟩
  have hM1 : 1 ≤ M := by linarith
  have hQM : Q ≤ M := comp_Q_le_M hN hNM hx_lo hQ hQMx
  have hMx : M ≤ x := by nlinarith
  have hQX0 : Q ≤ X0 := by linarith
  have hDN : D < N := by
    have hD_le : D ≤ D ^ (10 : ℕ) := by
      calc D = D ^ (1 : ℕ) := (pow_one D).symm
        _ ≤ D ^ (10 : ℕ) := pow_le_pow_right₀ hD1 (by norm_num)
    linarith
  have hsqrtD_le : Real.sqrt D ≤ X0 := by
    have h1 : Real.sqrt D ≤ D := (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
    linarith
  have hm_card : ∀ (q₁ q₂ n₁ n₂ : ℕ),
      ‖∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
          (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
        (psiBump r ((m : ℝ) / M) : ℂ)‖ ≤ 3 * M := by
    intro q₁ q₂ n₁ n₂
    calc
      ‖∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
          (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
          (psiBump r ((m : ℝ) / M) : ℂ)‖
        ≤ ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
            (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
            psiBump r ((m : ℝ) / M) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (FouvryRadziwill.psiBump_nonneg r _)]
      _ ≤ ∑ m ∈ Finset.Icc 1 ⌊3 * M⌋₊, psiBump r ((m : ℝ) / M) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => FouvryRadziwill.psiBump_nonneg r _
      _ ≤ 3 * M := comp_psiBump_sum_Icc_le r hM1
  have hS1 := hβ1 M N x β hN hNM hx_lo hβ
  have hS1_sq : (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 ≤
      C1 ^ 2 * N ^ 2 * (Real.log (2 * x)) ^ (2 * 2 ^ k) := by
    have h1 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hS1 2
    have h2 : (C1 * N * (Real.log (2 * x)) ^ (2 ^ k)) ^ 2 =
        C1 ^ 2 * N ^ 2 * (Real.log (2 * x)) ^ (2 * 2 ^ k) := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm (2 ^ k) 2]
    linarith only [h1, h2]
  have hnorm : ‖compDispWBad r M N Q D a c β‖ ≤
      4 * Q ^ 2 * (3 * M) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
    unfold compDispWBad
    calc
      ‖∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, _‖
        ≤ ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
            (3 * M) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₁ _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₂ _ => ?_)
          rw [norm_mul]
          refine (mul_le_mul (comp_norm_c_mul_conj_le_one hc q₁ q₂) ?_ (norm_nonneg _)
            zero_le_one).trans (by rw [one_mul])
          calc
            _ ≤ ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
                  ∑ n₂ ∈ (dyadic2 N).filter
                      (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
                    ‖β n₁‖ * ‖β n₂‖ * (3 * M) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ _ => ?_)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₂ _ => ?_)
                by_cases hg : ¬ isGoodCompQuad D q₁ q₂ n₁ n₂
                · rw [ite_eq_left_iff.mpr (fun h => absurd hg h), norm_mul, norm_mul, Complex.norm_conj]
                  exact mul_le_mul_of_nonneg_left (hm_card q₁ q₂ n₁ n₂) (by positivity)
                · rw [ite_eq_right_iff.mpr (fun h => absurd h hg), norm_zero]; positivity
            _ ≤ ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ dyadic2 N,
                  ‖β n₁‖ * ‖β n₂‖ * (3 * M) :=
                (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)
            _ = (3 * M) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
                rw [sq, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun n₁ _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ((compSet Q a).card : ℝ) * (((compSet Q a).card : ℝ) *
            ((3 * M) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Q) * ((2 * Q) * ((3 * M) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2)) :=
          mul_le_mul (compSet_card_le (by linarith) a)
            (mul_le_mul_of_nonneg_right (compSet_card_le (by linarith) a) (by positivity))
            (by positivity) (by positivity)
      _ = 4 * Q ^ 2 * (3 * M) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by ring
  have hQ2D : Q ^ 2 * Real.sqrt D ≤ X0 ^ 3 := by
    have h1 : Q ^ 2 ≤ X0 ^ 2 := pow_le_pow_left₀ (by linarith) hQX0 2
    calc Q ^ 2 * Real.sqrt D ≤ X0 ^ 2 * X0 :=
          mul_le_mul h1 hsqrtD_le (Real.sqrt_nonneg _) (by positivity)
      _ = X0 ^ 3 := by ring
  have hL_nn : 0 ≤ Real.log (2 * x) := by
    have := comp_one_le_log_two_x hN hNM hx_lo; linarith
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by linarith)
  calc
    ‖compDispWBad r M N Q D a c β‖
      ≤ 4 * Q ^ 2 * (3 * M) * (C1 ^ 2 * N ^ 2 * (Real.log (2 * x)) ^ (2 * 2 ^ k)) :=
        hnorm.trans (mul_le_mul_of_nonneg_left hS1_sq (by positivity))
    _ = 12 * C1 ^ 2 * (Q ^ 2 * Real.sqrt D) * M * N ^ 2 *
          (Real.log (2 * x)) ^ (2 * 2 ^ k) / Real.sqrt D := by
        field_simp [hsqrt_pos.ne']; ring
    _ ≤ 12 * C1 ^ 2 * X0 ^ 3 * M * N ^ 2 * (Real.log (2 * x)) ^ (2 * 2 ^ k) / Real.sqrt D := by
        refine div_le_div_of_nonneg_right ?_ hsqrt_pos.le
        have hfac : 0 ≤ 12 * C1 ^ 2 * M * N ^ 2 * (Real.log (2 * x)) ^ (2 * 2 ^ k) := by
          positivity
        nlinarith [mul_le_mul_of_nonneg_right hQ2D hfac]

/-! ### Bounds on the 5 Bad Tails of `compDispWBad` (Large `x`) -/

private lemma sum_WBad_n_pred (k : ℕ) :
    ∃ (C : ℝ) (κ B : ℕ), 0 < C ∧ ∀ (M N x Q : ℝ) (a : ℤ) (β : ℕ → ℂ)
      (P : ℕ → ℕ → Prop) [∀ n₁ n₂, Decidable (P n₁ n₂)],
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
      42 * (2 : ℝ) ^ (20 : ℕ) ≤ x →
      1 ≤ Q → Q * x ^ ((1 : ℝ) / 10) ≤ M →
      (a.natAbs : ℝ) ≤ x / 12 →
      (∀ n ∈ dyadic2 N, ‖β n‖ ≤ tau n ^ k) →
      ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter
              (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            (if P n₁ n₂ then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0) ≤
      C * M * (Real.log (2 * x)) ^ κ *
        ∑ n₁ ∈ dyadic2 N,
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
            tau n₁ ^ (k + B) * tau n₂ ^ (k + B) := by
  obtain ⟨Csh, κsh, Bsh, hCsh, hsh⟩ := sum_tau_pow_ap_shifted 2 20 (by norm_num) (by norm_num)
  refine ⟨Csh * (4 : ℝ) ^ κsh, κsh, Bsh, by positivity,
    fun M N x Q a β P _ hN hNM hx_lo hx_hi hx_big hQ hQMx ha_le hβ => ?_⟩
  have hM0 : 0 ≤ M := by linarith
  have hL_nn : 0 ≤ Real.log (2 * x) := by
    have := comp_one_le_log_two_x hN hNM hx_lo; linarith
  have hsingle_n : ∀ n ∈ dyadic2 N,
      ∑ m ∈ Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊,
        tau (((m * n : ℕ) : ℤ) - a).natAbs ^ 2 ≤
      (Csh * (4 : ℝ) ^ κsh) * M * tau n ^ Bsh * (Real.log (2 * x)) ^ κsh := by
    intro n hn
    have hn_pos : 1 ≤ n := FouvryRadziwill.dyadic2_pos (by linarith) hn
    have hn_le : (n : ℝ) ≤ 2 * N := FouvryRadziwill.dyadic2_le (by linarith) hn
    have hfilt : (Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊).filter
        (fun m : ℕ => m % 1 = 0 % 1 ∧ ((m * n : ℕ) : ℤ) ≠ a) =
        Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊ := by
      ext m
      simp only [Finset.mem_filter, Nat.mod_one, true_and, and_iff_left_iff_imp]
      intro hm
      exact mn_ne_a_of_mem_Ioc hN hNM hx_hi ha_le hm hn
    have hU : (10 * M * (n : ℝ) + (a.natAbs : ℝ) + 2) ^ ((1 : ℝ) / ((20 : ℕ) : ℝ)) ≤ M / (1 : ℕ) :=
      comp_shifted_ap_cond hN hNM hx_lo hx_big hQ hQMx ha_le le_rfl (by norm_num; linarith) hn
    have hap := hsh M 1 0 n a (by linarith) le_rfl hn_pos (Nat.coprime_one_left _) hU
    rw [hfilt] at hap
    have harg_le : 10 * M * (n : ℝ) + (a.natAbs : ℝ) + 2 ≤ 42 * x := by
      have h1 : 10 * M * (n : ℝ) ≤ 20 * M * N := by nlinarith
      have h2 : 20 * M * N ≤ 40 * x := by linarith
      have h3 : 2 ≤ x := by nlinarith
      linarith
    have hlog_le : Real.log (10 * M * (n : ℝ) + (a.natAbs : ℝ) + 2) ≤ 4 * Real.log (2 * x) :=
      (Real.log_le_log (by positivity) harg_le).trans (comp_log_fortyTwo_x_le hN hNM hx_lo)
    have hlog_nn : 0 ≤ Real.log (10 * M * (n : ℝ) + (a.natAbs : ℝ) + 2) :=
      Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) a.natAbs])
    have hlog_pow : (Real.log (10 * M * (n : ℝ) + (a.natAbs : ℝ) + 2)) ^ κsh ≤
        (4 : ℝ) ^ κsh * (Real.log (2 * x)) ^ κsh := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hlog_nn hlog_le κsh
    have htau1 : ((1 : ℕ).divisors.card : ℝ) = 1 := by simp
    rw [Nat.cast_one, div_one, htau1, one_pow, mul_one] at hap
    calc
      ∑ m ∈ Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊,
          tau (((m * n : ℕ) : ℤ) - a).natAbs ^ 2
        ≤ Csh * M * tau n ^ Bsh *
            (Real.log (10 * M * (n : ℝ) + (a.natAbs : ℝ) + 2)) ^ κsh := hap
      _ ≤ Csh * M * tau n ^ Bsh *
            ((4 : ℝ) ^ κsh * (Real.log (2 * x)) ^ κsh) :=
          mul_le_mul_of_nonneg_left hlog_pow
            (mul_nonneg (mul_nonneg hCsh.le (by linarith))
              (pow_nonneg (FouvryRadziwill.tau_nonneg _) _))
      _ = (Csh * (4 : ℝ) ^ κsh) * M * tau n ^ Bsh *
            (Real.log (2 * x)) ^ κsh := by ring
  have hinner_qq : ∀ n₁ ∈ dyadic2 N, ∀ n₂ ∈ dyadic2 N,
      ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, compWm M a q₁ q₂ n₁ n₂ ≤
        (Csh * (4 : ℝ) ^ κsh) * M * (Real.log (2 * x)) ^ κsh *
          (tau n₁ ^ Bsh * tau n₂ ^ Bsh) := by
    intro n₁ hn₁ n₂ hn₂
    have hn1_pos : 1 ≤ n₁ := FouvryRadziwill.dyadic2_pos (by linarith) hn₁
    have hn2_pos : 1 ≤ n₂ := FouvryRadziwill.dyadic2_pos (by linarith) hn₂
    have hsw : ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, compWm M a q₁ q₂ n₁ n₂ =
        ∑ m ∈ Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊,
          (∑ _q₁ ∈ (compSet Q a).filter (fun q₁ : ℕ => (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)), (1 : ℝ)) *
          (∑ _q₂ ∈ (compSet Q a).filter (fun q₂ : ℕ => (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)), (1 : ℝ)) := by
      unfold compWm
      simp_rw [Finset.sum_filter]
      have hmid : ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
          ∑ m ∈ Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊,
            (if (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)
             then (1 : ℝ) else 0) =
          ∑ m ∈ Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊,
            ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
              (if (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)
               then (1 : ℝ) else 0) := by
        calc
          _ = ∑ q₁ ∈ compSet Q a, ∑ m ∈ Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊, ∑ q₂ ∈ compSet Q a,
                (if (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)
                 then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hmid]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
      by_cases h1 : (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)
      · by_cases h2 : (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)
        · simp only [h1, h2, and_self, ite_true, mul_one]
        · simp only [h1, h2, and_false, ite_false, ite_true, mul_zero]
      · simp only [h1, false_and, ite_false, zero_mul]
    have hm_le : ∑ m ∈ Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊,
          (∑ _q₁ ∈ (compSet Q a).filter (fun q₁ : ℕ => (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)), (1 : ℝ)) *
          (∑ _q₂ ∈ (compSet Q a).filter (fun q₂ : ℕ => (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)), (1 : ℝ)) ≤
        (∑ m ∈ Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊,
            tau (((m * n₁ : ℕ) : ℤ) - a).natAbs ^ 2) / 2 +
        (∑ m ∈ Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊,
            tau (((m * n₂ : ℕ) : ℤ) - a).natAbs ^ 2) / 2 := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m hm => ?_
      have h1 := sum_ind_compSet_dvd_le_tau (Q := Q) (mn_ne_a_of_mem_Ioc hN hNM hx_hi ha_le hm hn₁)
      have h2 := sum_ind_compSet_dvd_le_tau (Q := Q) (mn_ne_a_of_mem_Ioc hN hNM hx_hi ha_le hm hn₂)
      have hmul := mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => zero_le_one)
        (FouvryRadziwill.tau_nonneg _)
      have ham : tau (((m * n₁ : ℕ) : ℤ) - a).natAbs *
          tau (((m * n₂ : ℕ) : ℤ) - a).natAbs ≤
          tau (((m * n₁ : ℕ) : ℤ) - a).natAbs ^ 2 / 2 +
          tau (((m * n₂ : ℕ) : ℤ) - a).natAbs ^ 2 / 2 := by
        nlinarith [sq_nonneg (tau (((m * n₁ : ℕ) : ℤ) - a).natAbs -
          tau (((m * n₂ : ℕ) : ℤ) - a).natAbs)]
      exact hmul.trans ham
    have h1 := hsingle_n n₁ hn₁
    have h2 := hsingle_n n₂ hn₂
    have ht1 : (1 : ℝ) ≤ tau n₁ ^ Bsh := one_le_pow₀ (one_le_tau_of_pos hn1_pos)
    have ht2 : (1 : ℝ) ≤ tau n₂ ^ Bsh := one_le_pow₀ (one_le_tau_of_pos hn2_pos)
    have havg : (tau n₁ ^ Bsh + tau n₂ ^ Bsh) / 2 ≤
        tau n₁ ^ Bsh * tau n₂ ^ Bsh := by
      have ha : tau n₁ ^ Bsh ≤
          tau n₁ ^ Bsh * tau n₂ ^ Bsh :=
        le_mul_of_one_le_right (pow_nonneg (FouvryRadziwill.tau_nonneg _) _) ht2
      have hb : tau n₂ ^ Bsh ≤
          tau n₁ ^ Bsh * tau n₂ ^ Bsh :=
        le_mul_of_one_le_left (pow_nonneg (FouvryRadziwill.tau_nonneg _) _) ht1
      linarith
    rw [hsw]
    calc
      _ ≤ ((Csh * (4 : ℝ) ^ κsh) * M * tau n₁ ^ Bsh * (Real.log (2 * x)) ^ κsh) / 2 +
          ((Csh * (4 : ℝ) ^ κsh) * M * tau n₂ ^ Bsh * (Real.log (2 * x)) ^ κsh) / 2 :=
          hm_le.trans (add_le_add (div_le_div_of_nonneg_right h1 (by norm_num))
            (div_le_div_of_nonneg_right h2 (by norm_num)))
      _ = (Csh * (4 : ℝ) ^ κsh) * M * (Real.log (2 * x)) ^ κsh *
            ((tau n₁ ^ Bsh + tau n₂ ^ Bsh) / 2) := by ring
      _ ≤ (Csh * (4 : ℝ) ^ κsh) * M * (Real.log (2 * x)) ^ κsh *
            (tau n₁ ^ Bsh * tau n₂ ^ Bsh) :=
          mul_le_mul_of_nonneg_left havg (by positivity)
  have hdrop :
      ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter
              (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            (if P n₁ n₂ then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0) ≤
      ∑ n₁ ∈ dyadic2 N,
        ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
          (‖β n₁‖ * ‖β n₂‖) * ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, compWm M a q₁ q₂ n₁ n₂ := by
    have h1 :
        ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter
                (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
              (if P n₁ n₂ then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0) ≤
        ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
          ∑ n₁ ∈ dyadic2 N,
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
              ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ := by
      refine Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => ?_
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => Finset.sum_nonneg fun _ _ => by
          split_ifs
          · exact mul_nonneg (by positivity) (compWm_nonneg _ _ _ _ _ _)
          · exact le_rfl).trans (Finset.sum_le_sum fun n₁ _ => ?_)
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun _ _ _ => mul_nonneg (by positivity) (compWm_nonneg _ _ _ _ _ _)
      intro n₂ hn₂
      obtain ⟨h1', hP⟩ := Finset.mem_filter.mp hn₂
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1').1, hP⟩
    have h2 :
        ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
          ∑ n₁ ∈ dyadic2 N,
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
              ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ =
        ∑ n₁ ∈ dyadic2 N,
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
            (‖β n₁‖ * ‖β n₂‖) * ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, compWm M a q₁ q₂ n₁ n₂ := by
      have hsw1 : ∀ q₁ : ℕ,
          ∑ q₂ ∈ compSet Q a, ∑ n₁ ∈ dyadic2 N,
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
              ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ =
          ∑ n₁ ∈ dyadic2 N,
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
              ∑ q₂ ∈ compSet Q a, ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ := fun q₁ => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n₁ _ => Finset.sum_comm
      simp_rw [hsw1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.mul_sum]
    exact h1.trans (le_of_eq h2)
  calc
    _ ≤ ∑ n₁ ∈ dyadic2 N,
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
            (‖β n₁‖ * ‖β n₂‖) *
              ((Csh * (4 : ℝ) ^ κsh) * M * (Real.log (2 * x)) ^ κsh *
                (tau n₁ ^ Bsh * tau n₂ ^ Bsh)) :=
        hdrop.trans (Finset.sum_le_sum fun n₁ hn₁ => Finset.sum_le_sum fun n₂ hn₂ =>
          mul_le_mul_of_nonneg_left (hinner_qq n₁ hn₁ n₂ (Finset.mem_filter.mp hn₂).1) (by positivity))
    _ ≤ ∑ n₁ ∈ dyadic2 N,
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
            (Csh * (4 : ℝ) ^ κsh) * M * (Real.log (2 * x)) ^ κsh *
              (tau n₁ ^ (k + Bsh) * tau n₂ ^ (k + Bsh)) := by
        refine Finset.sum_le_sum fun n₁ hn₁ => Finset.sum_le_sum fun n₂ hn₂ => ?_
        have hbn : ‖β n₁‖ * ‖β n₂‖ ≤ tau n₁ ^ k * tau n₂ ^ k :=
          mul_le_mul (hβ n₁ hn₁) (hβ n₂ (Finset.mem_filter.mp hn₂).1) (norm_nonneg _)
            (pow_nonneg (FouvryRadziwill.tau_nonneg _) _)
        have hpref_nn : 0 ≤ (Csh * (4 : ℝ) ^ κsh) * M * (Real.log (2 * x)) ^ κsh := by positivity
        have hmul := mul_le_mul_of_nonneg_right hbn
          (mul_nonneg hpref_nn
            (mul_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg n₁) Bsh)
              (pow_nonneg (FouvryRadziwill.tau_nonneg n₂) Bsh)))
        refine hmul.trans (le_of_eq ?_)
        rw [pow_add, pow_add]; ring
    _ = (Csh * (4 : ℝ) ^ κsh) * M * (Real.log (2 * x)) ^ κsh *
          ∑ n₁ ∈ dyadic2 N,
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
              tau n₁ ^ (k + Bsh) * tau n₂ ^ (k + Bsh) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n₁ _ => ?_
        rw [Finset.mul_sum]

private lemma sum_WBad_qGcd (k : ℕ) (hk : 1 ≤ k) :
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧ ∀ (M N x Q D : ℝ) (a : ℤ) (β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
      42 * (2 : ℝ) ^ (20 : ℕ) ≤ x →
      1 ≤ Q → Q * x ^ ((1 : ℝ) / 10) ≤ M →
      1 ≤ D → D ^ (10 : ℕ) < N → D ^ (3 : ℕ) < Q →
      (a.natAbs : ℝ) ≤ x / 12 →
      (∀ n ∈ dyadic2 N, ‖β n‖ ≤ tau n ^ k) →
      ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter
              (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            (if D < (qGcd q₁ q₂ : ℝ) then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0) ≤
      C * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by
  obtain ⟨Cm, κm, Bm, hCm, hm_single⟩ := sum_WBad_m_single
  obtain ⟨Cs, κs, Bs, hCs, hsm_n⟩ := comp_sum_n_pair_mod_eq_small_delta (k + Bm) k hk
  obtain ⟨Cl, κl, hCl, hlg_n⟩ := comp_sum_n_pair_mod_eq_large_delta (k + Bm) k hk
  obtain ⟨Cdiv, hCdiv, hdiv_q⟩ := sum_tau_pow_div_compSet_dvd Bm
  obtain ⟨Ct, hCt, htail⟩ := FouvryRadziwill.sum_tau_pow_div_sq_tail (Bm + Bs)
  obtain ⟨Cself, κself, hCself, hself⟩ := sum_tau_pow_div_self_Icc_le (Bm + 1)
  let κ1 : ℕ := κm + κs + (2 ^ Bm + 1) + (2 ^ (Bm + Bs) + 1)
  let κ2 : ℕ := κm + κl + κself
  let κ : ℕ := max κ1 κ2
  let K1 : ℝ := Cm * Cs * Cdiv * Ct * (2 : ℝ) ^ (κs + (2 ^ Bm + 1) + (2 ^ (Bm + Bs) + 1))
  let K2 : ℝ := Cm * Cl * Cself * (2 : ℝ) ^ (κl + κself)
  refine ⟨K1 + K2, κ, by positivity,
    fun M N x Q D a β hN hNM hx_lo hx_hi hx_big hQ hQMx hD1 hDN10 hDQ3 ha_le hβ => ?_⟩
  have hM0 : 0 ≤ M := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hL1 : 1 ≤ Real.log (2 * x) := comp_one_le_log_two_x hN hNM hx_lo
  have hL_nn : 0 ≤ Real.log (2 * x) := by linarith
  have hQM : Q ≤ M := comp_Q_le_M hN hNM hx_lo hQ hQMx
  have hlog4N : Real.log (4 * N) ≤ 2 * Real.log (2 * x) := comp_log_four_N_le hN hNM hx_lo
  have hlog4Q : Real.log (4 * Q) ≤ 2 * Real.log (2 * x) := comp_log_four_Q_le hN hNM hx_lo hQ hQM
  have hlog4N_nn : 0 ≤ Real.log (4 * N) := Real.log_nonneg (by linarith)
  have hlog4Q_nn : 0 ≤ Real.log (4 * Q) := Real.log_nonneg (by linarith)
  have hDQ : D < Q := by
    have hD_le : D ≤ D ^ (3 : ℕ) := by
      calc D = D ^ (1 : ℕ) := (pow_one D).symm
        _ ≤ D ^ (3 : ℕ) := pow_le_pow_right₀ hD1 (by norm_num)
    linarith
  have hD_sqrt : Real.sqrt D ≤ D := (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
  let S_n : ℕ → ℝ := fun δ =>
    ∑ n₁ ∈ dyadic2 N,
      ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => n₁ % δ = n₂ % δ),
        tau n₁ ^ (k + Bm) * tau n₂ ^ k
  have hSn_nn : ∀ δ, 0 ≤ S_n δ := fun δ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _)
        (pow_nonneg (FouvryRadziwill.tau_nonneg _) _)
  have hstep1 :
      ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter
              (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            (if D < (qGcd q₁ q₂ : ℝ) then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0) ≤
      Cm * M * (Real.log (2 * x)) ^ κm *
        ∑ q₂ ∈ compSet Q a, (tau q₂ ^ Bm / (q₂ : ℝ)) *
          ∑ δ ∈ q₂.divisors.filter (fun δ : ℕ => D < (δ : ℝ)), S_n δ := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun q₂ hq₂ => ?_
    have hp2 := compSet_mem_props hQ hq₂
    have hq2_ne : q₂ ≠ 0 := by omega
    have hinner_q2 :
        ∑ q₁ ∈ compSet Q a,
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter
                (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
              (if D < (qGcd q₁ q₂ : ℝ) then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0) ≤
        ∑ δ ∈ q₂.divisors.filter (fun δ : ℕ => D < (δ : ℝ)),
          ∑ n₁ ∈ dyadic2 N,
            ∑ n₂ ∈ (dyadic2 N).filter
                (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % δ = n₂ % δ),
              ‖β n₁‖ * ‖β n₂‖ * ∑ q₁ ∈ compSet Q a, compWm M a q₂ q₁ n₂ n₁ := by
      have h1 : ∀ q₁ ∈ compSet Q a,
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter
                (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
              (if D < (qGcd q₁ q₂ : ℝ) then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0) ≤
          ∑ δ ∈ q₂.divisors.filter (fun δ : ℕ => D < (δ : ℝ)),
            ∑ n₁ ∈ dyadic2 N,
              ∑ n₂ ∈ (dyadic2 N).filter
                  (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % δ = n₂ % δ),
                ‖β n₁‖ * ‖β n₂‖ * compWm M a q₂ q₁ n₂ n₁ := by
        intro q₁ _
        by_cases hgt : D < (qGcd q₁ q₂ : ℝ)
        · have hmem : qGcd q₁ q₂ ∈ q₂.divisors.filter (fun δ : ℕ => D < (δ : ℝ)) :=
            Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q₁ q₂, hq2_ne⟩, hgt⟩
          have hsub_n :
              ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
                ∑ n₂ ∈ (dyadic2 N).filter
                    (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
                  (if D < (qGcd q₁ q₂ : ℝ) then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0) ≤
              ∑ n₁ ∈ dyadic2 N,
                ∑ n₂ ∈ (dyadic2 N).filter
                    (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
                  ‖β n₁‖ * ‖β n₂‖ * compWm M a q₂ q₁ n₂ n₁ := by
            refine (Finset.sum_le_sum fun n₁ _ => Finset.sum_le_sum fun n₂ _ => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => Finset.sum_nonneg fun _ _ =>
                  mul_nonneg (by positivity) (compWm_nonneg _ _ _ _ _ _))
            rw [ite_eq_left_iff.mpr (fun h => absurd hgt h), compWm_comm]
          exact hsub_n.trans (Finset.single_le_sum
            (f := fun δ => ∑ n₁ ∈ dyadic2 N,
              ∑ n₂ ∈ (dyadic2 N).filter
                (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % δ = n₂ % δ),
                ‖β n₁‖ * ‖β n₂‖ * compWm M a q₂ q₁ n₂ n₁)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              mul_nonneg (by positivity) (compWm_nonneg _ _ _ _ _ _)) hmem)
        · have h0 : ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
              ∑ n₂ ∈ (dyadic2 N).filter
                  (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
                (if D < (qGcd q₁ q₂ : ℝ) then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0) = 0 :=
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              ite_eq_right_iff.mpr (fun h => absurd h hgt)
          rw [h0]
          exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (compWm_nonneg _ _ _ _ _ _)
      have h2 := Finset.sum_le_sum h1
      refine h2.trans (le_of_eq ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun δ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      rw [← Finset.mul_sum]
    have hbound_q2 :
        ∑ δ ∈ q₂.divisors.filter (fun δ : ℕ => D < (δ : ℝ)),
          ∑ n₁ ∈ dyadic2 N,
            ∑ n₂ ∈ (dyadic2 N).filter
                (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % δ = n₂ % δ),
              ‖β n₁‖ * ‖β n₂‖ * ∑ q₁ ∈ compSet Q a, compWm M a q₂ q₁ n₂ n₁ ≤
        Cm * M * (Real.log (2 * x)) ^ κm *
          ((tau q₂ ^ Bm / (q₂ : ℝ)) *
            ∑ δ ∈ q₂.divisors.filter (fun δ : ℕ => D < (δ : ℝ)), S_n δ) := by
      have hδ_le : ∀ δ ∈ q₂.divisors.filter (fun δ : ℕ => D < (δ : ℝ)),
          ∑ n₁ ∈ dyadic2 N,
            ∑ n₂ ∈ (dyadic2 N).filter
                (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % δ = n₂ % δ),
              ‖β n₁‖ * ‖β n₂‖ * ∑ q₁ ∈ compSet Q a, compWm M a q₂ q₁ n₂ n₁ ≤
          (Cm * M * (Real.log (2 * x)) ^ κm * (tau q₂ ^ Bm / (q₂ : ℝ))) * S_n δ := by
        intro δ _
        calc
          _ ≤ ∑ n₁ ∈ dyadic2 N,
                ∑ n₂ ∈ (dyadic2 N).filter
                    (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % δ = n₂ % δ),
                  (tau n₁ ^ k * tau n₂ ^ k) *
                    (Cm * (M / (q₂ : ℝ)) * tau n₁ ^ Bm *
                      tau q₂ ^ Bm * (Real.log (2 * x)) ^ κm) := by
              refine Finset.sum_le_sum fun n₁ hn₁ => Finset.sum_le_sum fun n₂ hn₂ => ?_
              obtain ⟨hn2D, hcop2, _⟩ := Finset.mem_filter.mp hn₂
              have hbn : ‖β n₁‖ * ‖β n₂‖ ≤
                  tau n₁ ^ k * tau n₂ ^ k :=
                mul_le_mul (hβ n₁ hn₁) (hβ n₂ hn2D) (norm_nonneg _)
                  (pow_nonneg (FouvryRadziwill.tau_nonneg _) _)
              have hm := hm_single M N x Q a q₂ n₂ n₁ hN hNM hx_lo hx_hi hx_big hQ hQMx ha_le
                hq₂ hn2D hn₁ hcop2
              exact mul_le_mul hbn hm
                (Finset.sum_nonneg fun _ _ => compWm_nonneg _ _ _ _ _ _)
                (mul_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _)
                  (pow_nonneg (FouvryRadziwill.tau_nonneg _) _))
          _ ≤ ∑ n₁ ∈ dyadic2 N,
                ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => n₁ % δ = n₂ % δ),
                  (Cm * M * (Real.log (2 * x)) ^ κm * (tau q₂ ^ Bm / (q₂ : ℝ))) *
                    (tau n₁ ^ (k + Bm) * tau n₂ ^ k) := by
              refine Finset.sum_le_sum fun n₁ _ => ?_
              have hsub : (dyadic2 N).filter
                    (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % δ = n₂ % δ) ⊆
                  (dyadic2 N).filter (fun n₂ : ℕ => n₁ % δ = n₂ % δ) := by
                intro n₂ hn₂
                obtain ⟨hD, _, hm⟩ := Finset.mem_filter.mp hn₂
                exact Finset.mem_filter.mpr ⟨hD, hm⟩
              refine (Finset.sum_le_sum fun n₂ _ => le_of_eq (by rw [pow_add]; ring)).trans
                (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ?_)
              have hL_nn : 0 ≤ Real.log (2 * x) := by linarith
              exact mul_nonneg
                (mul_nonneg (by positivity) (div_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _)
                  (Nat.cast_nonneg _)))
                (mul_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _)
                  (pow_nonneg (FouvryRadziwill.tau_nonneg _) _))
          _ = (Cm * M * (Real.log (2 * x)) ^ κm * (tau q₂ ^ Bm / (q₂ : ℝ))) *
                S_n δ := by
              have hrhs : ∀ A : ℝ, A * S_n δ =
                  ∑ n₁ ∈ dyadic2 N,
                    ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => n₁ % δ = n₂ % δ),
                      A * (tau n₁ ^ (k + Bm) * tau n₂ ^ k) := by
                intro A; dsimp [S_n]; rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
              exact (hrhs _).symm
      calc
        _ ≤ ∑ δ ∈ q₂.divisors.filter (fun δ : ℕ => D < (δ : ℝ)),
              (Cm * M * (Real.log (2 * x)) ^ κm * (tau q₂ ^ Bm / (q₂ : ℝ))) *
                S_n δ := Finset.sum_le_sum hδ_le
        _ = (Cm * M * (Real.log (2 * x)) ^ κm * (tau q₂ ^ Bm / (q₂ : ℝ))) *
              ∑ δ ∈ q₂.divisors.filter (fun δ : ℕ => D < (δ : ℝ)), S_n δ := by
            rw [← Finset.mul_sum]
        _ = _ := by ring
    exact hinner_q2.trans hbound_q2
  have hsplit_q :
      ∑ q₂ ∈ compSet Q a, (tau q₂ ^ Bm / (q₂ : ℝ)) *
        ∑ δ ∈ q₂.divisors.filter (fun δ : ℕ => D < (δ : ℝ)), S_n δ =
      (∑ q₂ ∈ compSet Q a, (tau q₂ ^ Bm / (q₂ : ℝ)) *
        ∑ δ ∈ (q₂.divisors.filter (fun δ : ℕ => D < (δ : ℝ))).filter
            (fun δ : ℕ => (δ : ℝ) ≤ N ^ ((1 : ℝ) / 4)), S_n δ) +
      (∑ q₂ ∈ compSet Q a, (tau q₂ ^ Bm / (q₂ : ℝ)) *
        ∑ δ ∈ (q₂.divisors.filter (fun δ : ℕ => D < (δ : ℝ))).filter
            (fun δ : ℕ => ¬ ((δ : ℝ) ≤ N ^ ((1 : ℝ) / 4))), S_n δ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [← mul_add, Finset.sum_filter_add_sum_filter_not]
  have hsmall_part :
      ∑ q₂ ∈ compSet Q a, (tau q₂ ^ Bm / (q₂ : ℝ)) *
        ∑ δ ∈ (q₂.divisors.filter (fun δ : ℕ => D < (δ : ℝ))).filter
            (fun δ : ℕ => (δ : ℝ) ≤ N ^ ((1 : ℝ) / 4)), S_n δ ≤
      Cs * Cdiv * Ct * (2 : ℝ) ^ (κs + (2 ^ Bm + 1) + (2 ^ (Bm + Bs) + 1)) *
        N ^ 2 * (Real.log (2 * x)) ^ (κs + (2 ^ Bm + 1) + (2 ^ (Bm + Bs) + 1)) / Real.sqrt D := by
    let Ds : Finset ℕ := (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun δ : ℕ => D < (δ : ℝ))
    have hswap_δ :
        ∑ q₂ ∈ compSet Q a, (tau q₂ ^ Bm / (q₂ : ℝ)) *
          ∑ δ ∈ (q₂.divisors.filter (fun δ : ℕ => D < (δ : ℝ))).filter
              (fun δ : ℕ => (δ : ℝ) ≤ N ^ ((1 : ℝ) / 4)), S_n δ ≤
        ∑ δ ∈ Ds, (Cs * (N ^ 2 / (δ : ℝ)) * tau δ ^ Bs * (Real.log (4 * N)) ^ κs) *
          ∑ q₂ ∈ (compSet Q a).filter (fun q₂ : ℕ => δ ∣ q₂),
            tau q₂ ^ Bm / (q₂ : ℝ) := by
      have h1 : ∀ q₂ ∈ compSet Q a,
          (tau q₂ ^ Bm / (q₂ : ℝ)) *
            ∑ δ ∈ (q₂.divisors.filter (fun δ : ℕ => D < (δ : ℝ))).filter
                (fun δ : ℕ => (δ : ℝ) ≤ N ^ ((1 : ℝ) / 4)), S_n δ ≤
          ∑ δ ∈ Ds, if δ ∣ q₂ then
              (tau q₂ ^ Bm / (q₂ : ℝ)) *
                (Cs * (N ^ 2 / (δ : ℝ)) * tau δ ^ Bs * (Real.log (4 * N)) ^ κs)
            else 0 := by
        intro q₂ hq₂
        have hp2 := compSet_mem_props hQ hq₂
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hsub : (q₂.divisors.filter (fun δ : ℕ => D < (δ : ℝ))).filter
            (fun δ : ℕ => (δ : ℝ) ≤ N ^ ((1 : ℝ) / 4)) ⊆ Ds.filter (fun δ : ℕ => δ ∣ q₂) := by
          intro δ hδ
          obtain ⟨hδ1, _⟩ := Finset.mem_filter.mp hδ
          obtain ⟨hdv, hgt⟩ := Finset.mem_filter.mp hδ1
          have hdvd := (Nat.mem_divisors.mp hdv).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd hp2.1,
              (Nat.le_of_dvd hp2.1 hdvd).trans hp2.2.2.2.1⟩, hgt⟩, hdvd⟩
        refine (Finset.sum_le_sum fun δ hδ => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            mul_nonneg (div_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _) (Nat.cast_nonneg _))
              (mul_nonneg (mul_nonneg (mul_nonneg hCs.le (by positivity))
                (pow_nonneg (FouvryRadziwill.tau_nonneg _) _)) (pow_nonneg hlog4N_nn _)))
        obtain ⟨hδ1, hle⟩ := Finset.mem_filter.mp hδ
        have hδ_pos : 1 ≤ δ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hδ1).1).1 hp2.1
        exact mul_le_mul_of_nonneg_left (hsm_n N δ hN hδ_pos hle)
          (div_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _) (Nat.cast_nonneg _))
      calc
        _ ≤ ∑ q₂ ∈ compSet Q a, ∑ δ ∈ Ds, if δ ∣ q₂ then
              (tau q₂ ^ Bm / (q₂ : ℝ)) *
                (Cs * (N ^ 2 / (δ : ℝ)) * tau δ ^ Bs * (Real.log (4 * N)) ^ κs)
            else 0 := Finset.sum_le_sum h1
        _ = ∑ δ ∈ Ds, ∑ q₂ ∈ compSet Q a, if δ ∣ q₂ then
              (tau q₂ ^ Bm / (q₂ : ℝ)) *
                (Cs * (N ^ 2 / (δ : ℝ)) * tau δ ^ Bs * (Real.log (4 * N)) ^ κs)
            else 0 := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun δ _ => ?_
            rw [← Finset.sum_filter, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hlog_p : (Real.log (4 * N)) ^ κs * (Real.log (4 * Q)) ^ (2 ^ Bm + 1) *
          (Real.log (4 * Q)) ^ (2 ^ (Bm + Bs) + 1) ≤
        (2 : ℝ) ^ (κs + (2 ^ Bm + 1) + (2 ^ (Bm + Bs) + 1)) *
          (Real.log (2 * x)) ^ (κs + (2 ^ Bm + 1) + (2 ^ (Bm + Bs) + 1)) := by
      have p1 := pow_le_pow_left₀ hlog4N_nn hlog4N κs
      have p2 := pow_le_pow_left₀ hlog4Q_nn hlog4Q (2 ^ Bm + 1)
      have p3 := pow_le_pow_left₀ hlog4Q_nn hlog4Q (2 ^ (Bm + Bs) + 1)
      calc
        _ ≤ (2 * Real.log (2 * x)) ^ κs * (2 * Real.log (2 * x)) ^ (2 ^ Bm + 1) *
              (2 * Real.log (2 * x)) ^ (2 ^ (Bm + Bs) + 1) :=
            mul_le_mul (mul_le_mul p1 p2 (by positivity) (by positivity)) p3 (by positivity) (by positivity)
        _ = (2 * Real.log (2 * x)) ^ (κs + (2 ^ Bm + 1) + (2 ^ (Bm + Bs) + 1)) := by
            rw [← pow_add, ← pow_add]
        _ = _ := mul_pow _ _ _
    have htail_bd := htail D (2 * Q) hD1 (by linarith)
    have h4Q : 2 * (2 * Q) = 4 * Q := by ring
    rw [h4Q] at htail_bd
    calc
      _ ≤ ∑ δ ∈ Ds, (Cs * (N ^ 2 / (δ : ℝ)) * tau δ ^ Bs * (Real.log (4 * N)) ^ κs) *
            (Cdiv * (tau δ ^ Bm / (δ : ℝ)) * (Real.log (4 * Q)) ^ (2 ^ Bm + 1)) :=
          hswap_δ.trans (Finset.sum_le_sum fun δ hδ =>
            mul_le_mul_of_nonneg_left
              (hdiv_q Q a δ hQ (Finset.mem_Icc.mp (Finset.mem_filter.mp hδ).1).1)
              (mul_nonneg (mul_nonneg (mul_nonneg hCs.le (by positivity))
                (pow_nonneg (FouvryRadziwill.tau_nonneg _) _)) (pow_nonneg hlog4N_nn _)))
      _ = (Cs * Cdiv * N ^ 2 * (Real.log (4 * N)) ^ κs * (Real.log (4 * Q)) ^ (2 ^ Bm + 1)) *
            ∑ δ ∈ Ds, tau δ ^ (Bm + Bs) / (δ : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun δ _ => by rw [pow_add]; ring
      _ ≤ (Cs * Cdiv * N ^ 2 * (Real.log (4 * N)) ^ κs * (Real.log (4 * Q)) ^ (2 ^ Bm + 1)) *
            (Ct * (Real.log (4 * Q)) ^ (2 ^ (Bm + Bs) + 1) / D) :=
          mul_le_mul_of_nonneg_left htail_bd (by positivity)
      _ = Cs * Cdiv * Ct * N ^ 2 * ((Real.log (4 * N)) ^ κs *
            (Real.log (4 * Q)) ^ (2 ^ Bm + 1) * (Real.log (4 * Q)) ^ (2 ^ (Bm + Bs) + 1)) / D := by
          ring
      _ ≤ Cs * Cdiv * Ct * N ^ 2 * ((2 : ℝ) ^ (κs + (2 ^ Bm + 1) + (2 ^ (Bm + Bs) + 1)) *
            (Real.log (2 * x)) ^ (κs + (2 ^ Bm + 1) + (2 ^ (Bm + Bs) + 1))) / D :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_p (by positivity)) (by linarith)
      _ ≤ Cs * Cdiv * Ct * N ^ 2 * ((2 : ℝ) ^ (κs + (2 ^ Bm + 1) + (2 ^ (Bm + Bs) + 1)) *
            (Real.log (2 * x)) ^ (κs + (2 ^ Bm + 1) + (2 ^ (Bm + Bs) + 1))) / Real.sqrt D :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by linarith)) hD_sqrt
      _ = _ := by ring
  have hlarge_part :
      ∑ q₂ ∈ compSet Q a, (tau q₂ ^ Bm / (q₂ : ℝ)) *
        ∑ δ ∈ (q₂.divisors.filter (fun δ : ℕ => D < (δ : ℝ))).filter
            (fun δ : ℕ => ¬ ((δ : ℝ) ≤ N ^ ((1 : ℝ) / 4))), S_n δ ≤
      Cl * Cself * (2 : ℝ) ^ (κl + κself) * N ^ 2 * (Real.log (2 * x)) ^ (κl + κself) /
        Real.sqrt D := by
    have hq_step : ∀ q₂ ∈ compSet Q a,
        (tau q₂ ^ Bm / (q₂ : ℝ)) *
          ∑ δ ∈ (q₂.divisors.filter (fun δ : ℕ => D < (δ : ℝ))).filter
              (fun δ : ℕ => ¬ ((δ : ℝ) ≤ N ^ ((1 : ℝ) / 4))), S_n δ ≤
        (Cl * (N ^ 2 / Real.sqrt D) * (Real.log (4 * N)) ^ κl) *
          (tau q₂ ^ (Bm + 1) / (q₂ : ℝ)) := by
      intro q₂ _
      have hcard_le : ∑ _δ ∈ (q₂.divisors.filter (fun δ : ℕ => D < (δ : ℝ))).filter
            (fun δ : ℕ => ¬ ((δ : ℝ) ≤ N ^ ((1 : ℝ) / 4))), (1 : ℝ) ≤ tau q₂ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        unfold tau
        exact_mod_cast Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      have hsum_δ :
          ∑ δ ∈ (q₂.divisors.filter (fun δ : ℕ => D < (δ : ℝ))).filter
              (fun δ : ℕ => ¬ ((δ : ℝ) ≤ N ^ ((1 : ℝ) / 4))), S_n δ ≤
          tau q₂ * (Cl * (N ^ 2 / Real.sqrt D) * (Real.log (4 * N)) ^ κl) := by
        calc
          _ ≤ ∑ _δ ∈ (q₂.divisors.filter (fun δ : ℕ => D < (δ : ℝ))).filter
                (fun δ : ℕ => ¬ ((δ : ℝ) ≤ N ^ ((1 : ℝ) / 4))),
                (1 : ℝ) * (Cl * (N ^ 2 / Real.sqrt D) * (Real.log (4 * N)) ^ κl) := by
              refine Finset.sum_le_sum fun δ hδ => ?_
              rw [one_mul]
              exact hlg_n N D δ hN hD1 hDN10 (lt_of_not_ge (Finset.mem_filter.mp hδ).2)
          _ = (∑ _δ ∈ (q₂.divisors.filter (fun δ : ℕ => D < (δ : ℝ))).filter
                (fun δ : ℕ => ¬ ((δ : ℝ) ≤ N ^ ((1 : ℝ) / 4))), (1 : ℝ)) *
                (Cl * (N ^ 2 / Real.sqrt D) * (Real.log (4 * N)) ^ κl) := by rw [← Finset.sum_mul]
          _ ≤ tau q₂ * (Cl * (N ^ 2 / Real.sqrt D) * (Real.log (4 * N)) ^ κl) :=
              mul_le_mul_of_nonneg_right hcard_le (by positivity)
      calc
        _ ≤ (tau q₂ ^ Bm / (q₂ : ℝ)) *
              (tau q₂ * (Cl * (N ^ 2 / Real.sqrt D) * (Real.log (4 * N)) ^ κl)) :=
            mul_le_mul_of_nonneg_left hsum_δ
              (div_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _) (Nat.cast_nonneg _))
        _ = _ := by rw [pow_succ]; ring
    have hlog_p : (Real.log (4 * N)) ^ κl * (Real.log (4 * Q)) ^ κself ≤
        (2 : ℝ) ^ (κl + κself) * (Real.log (2 * x)) ^ (κl + κself) := by
      calc
        _ ≤ (2 * Real.log (2 * x)) ^ κl * (2 * Real.log (2 * x)) ^ κself :=
            mul_le_mul (pow_le_pow_left₀ hlog4N_nn hlog4N κl)
              (pow_le_pow_left₀ hlog4Q_nn hlog4Q κself) (by positivity) (by positivity)
        _ = (2 * Real.log (2 * x)) ^ (κl + κself) := (pow_add _ _ _).symm
        _ = _ := mul_pow _ _ _
    calc
      _ ≤ ∑ q₂ ∈ compSet Q a, (Cl * (N ^ 2 / Real.sqrt D) * (Real.log (4 * N)) ^ κl) *
            (tau q₂ ^ (Bm + 1) / (q₂ : ℝ)) := Finset.sum_le_sum hq_step
      _ = (Cl * (N ^ 2 / Real.sqrt D) * (Real.log (4 * N)) ^ κl) *
            ∑ q₂ ∈ compSet Q a, tau q₂ ^ (Bm + 1) / (q₂ : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (Cl * (N ^ 2 / Real.sqrt D) * (Real.log (4 * N)) ^ κl) *
            ∑ q₂ ∈ (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q : ℕ => 1 ≤ q),
              ((q₂.divisors.card : ℝ) ^ (Bm + 1) / (q₂ : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (compSet_subset_Icc_pos Q a)
              fun _ _ _ => div_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _) (Nat.cast_nonneg _))
            (by positivity)
      _ ≤ (Cl * (N ^ 2 / Real.sqrt D) * (Real.log (4 * N)) ^ κl) *
            (Cself * (Real.log (4 * Q)) ^ κself) :=
          mul_le_mul_of_nonneg_left (hself Q hQ) (by positivity)
      _ = Cl * Cself * N ^ 2 * ((Real.log (4 * N)) ^ κl * (Real.log (4 * Q)) ^ κself) /
            Real.sqrt D := by ring
      _ ≤ Cl * Cself * N ^ 2 * ((2 : ℝ) ^ (κl + κself) * (Real.log (2 * x)) ^ (κl + κself)) /
            Real.sqrt D :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_p (by positivity))
            (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hp1 : (Real.log (2 * x)) ^ κ1 ≤ (Real.log (2 * x)) ^ κ := pow_le_pow_right₀ hL1 (le_max_left _ _)
  have hp2 : (Real.log (2 * x)) ^ κ2 ≤ (Real.log (2 * x)) ^ κ := pow_le_pow_right₀ hL1 (le_max_right _ _)
  have hcomb1 : Cm * M * (Real.log (2 * x)) ^ κm *
        (Cs * Cdiv * Ct * (2 : ℝ) ^ (κs + (2 ^ Bm + 1) + (2 ^ (Bm + Bs) + 1)) *
          N ^ 2 * (Real.log (2 * x)) ^ (κs + (2 ^ Bm + 1) + (2 ^ (Bm + Bs) + 1)) / Real.sqrt D) ≤
      K1 * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by
    have heq : Cm * M * (Real.log (2 * x)) ^ κm *
          (Cs * Cdiv * Ct * (2 : ℝ) ^ (κs + (2 ^ Bm + 1) + (2 ^ (Bm + Bs) + 1)) *
            N ^ 2 * (Real.log (2 * x)) ^ (κs + (2 ^ Bm + 1) + (2 ^ (Bm + Bs) + 1)) / Real.sqrt D) =
        K1 * M * N ^ 2 * (Real.log (2 * x)) ^ κ1 / Real.sqrt D := by
      dsimp [K1, κ1]; rw [pow_add, pow_add, pow_add]; ring
    rw [heq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 (by positivity)) (Real.sqrt_nonneg _)
  have hcomb2 : Cm * M * (Real.log (2 * x)) ^ κm *
        (Cl * Cself * (2 : ℝ) ^ (κl + κself) * N ^ 2 * (Real.log (2 * x)) ^ (κl + κself) /
          Real.sqrt D) ≤
      K2 * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by
    have heq : Cm * M * (Real.log (2 * x)) ^ κm *
          (Cl * Cself * (2 : ℝ) ^ (κl + κself) * N ^ 2 * (Real.log (2 * x)) ^ (κl + κself) /
            Real.sqrt D) =
        K2 * M * N ^ 2 * (Real.log (2 * x)) ^ κ2 / Real.sqrt D := by
      dsimp [K2, κ2]; rw [pow_add, pow_add]; ring
    rw [heq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 (by positivity)) (Real.sqrt_nonneg _)
  have hstep_add :
      ∑ q₂ ∈ compSet Q a, (tau q₂ ^ Bm / (q₂ : ℝ)) *
        ∑ δ ∈ q₂.divisors.filter (fun δ : ℕ => D < (δ : ℝ)), S_n δ ≤
      (Cs * Cdiv * Ct * (2 : ℝ) ^ (κs + (2 ^ Bm + 1) + (2 ^ (Bm + Bs) + 1)) *
        N ^ 2 * (Real.log (2 * x)) ^ (κs + (2 ^ Bm + 1) + (2 ^ (Bm + Bs) + 1)) / Real.sqrt D) +
      (Cl * Cself * (2 : ℝ) ^ (κl + κself) * N ^ 2 * (Real.log (2 * x)) ^ (κl + κself) /
        Real.sqrt D) := by
    rw [hsplit_q]
    exact add_le_add hsmall_part hlarge_part
  calc
    _ ≤ Cm * M * (Real.log (2 * x)) ^ κm *
          ((Cs * Cdiv * Ct * (2 : ℝ) ^ (κs + (2 ^ Bm + 1) + (2 ^ (Bm + Bs) + 1)) *
            N ^ 2 * (Real.log (2 * x)) ^ (κs + (2 ^ Bm + 1) + (2 ^ (Bm + Bs) + 1)) / Real.sqrt D) +
           (Cl * Cself * (2 : ℝ) ^ (κl + κself) * N ^ 2 * (Real.log (2 * x)) ^ (κl + κself) /
            Real.sqrt D)) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hstep_add (by positivity))
    _ = Cm * M * (Real.log (2 * x)) ^ κm *
          (Cs * Cdiv * Ct * (2 : ℝ) ^ (κs + (2 ^ Bm + 1) + (2 ^ (Bm + Bs) + 1)) *
            N ^ 2 * (Real.log (2 * x)) ^ (κs + (2 ^ Bm + 1) + (2 ^ (Bm + Bs) + 1)) / Real.sqrt D) +
        Cm * M * (Real.log (2 * x)) ^ κm *
          (Cl * Cself * (2 : ℝ) ^ (κl + κself) * N ^ 2 * (Real.log (2 * x)) ^ (κl + κself) /
            Real.sqrt D) := mul_add _ _ _
    _ ≤ K1 * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
        K2 * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := add_le_add hcomb1 hcomb2
    _ = (K1 + K2) * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by ring

private lemma sum_WBad_qSmooth1 (k : ℕ) (hk : 1 ≤ k) :
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧ ∀ (M N x Q D : ℝ) (a : ℤ) (β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
      42 * (2 : ℝ) ^ (20 : ℕ) ≤ x →
      1 ≤ Q → Q * x ^ ((1 : ℝ) / 10) ≤ M →
      1 ≤ D → D ^ (10 : ℕ) < N → D ^ (3 : ℕ) < Q →
      (a.natAbs : ℝ) ≤ x / 12 →
      (∀ n ∈ dyadic2 N, ‖β n‖ ≤ tau n ^ k) →
      ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter
              (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            (if (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth1 q₁ q₂ : ℝ)
             then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0) ≤
      C * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by
  obtain ⟨Cm, κm, Bm, hCm, hm_single⟩ := sum_WBad_m_single
  obtain ⟨Cs, κs, Bs, hCs, hsm_n⟩ := comp_sum_n_pair_mod_eq_small_delta k (k + Bm) (by omega)
  obtain ⟨Cdiv, hCdiv, hdiv_q⟩ := sum_tau_pow_div_compSet_dvd Bm
  obtain ⟨Csm, Esm, hCsm, hsmooth⟩ := FouvryRadziwill.sum_smooth_tau_div_sqrt_le Bm
  obtain ⟨Call, hCall, hall⟩ := FouvryRadziwill.sum_tau_pow_div_sq_all (Bm + Bs + Esm)
  let κ : ℕ := κm + κs + (2 ^ Bm + 1)
  let C : ℝ := Cm * Cs * Cdiv * Csm * Call * (2 : ℝ) ^ (κs + (2 ^ Bm + 1))
  refine ⟨C, κ, by positivity,
    fun M N x Q D a β hN hNM hx_lo hx_hi hx_big hQ hQMx hD1 hDN10 hDQ3 ha_le hβ => ?_⟩
  have hM0 : 0 ≤ M := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hQM : Q ≤ M := comp_Q_le_M hN hNM hx_lo hQ hQMx
  have hL1 : 1 ≤ Real.log (2 * x) := comp_one_le_log_two_x hN hNM hx_lo
  have hL_nn : 0 ≤ Real.log (2 * x) := by linarith
  have hlog4N : Real.log (4 * N) ≤ 2 * Real.log (2 * x) := comp_log_four_N_le hN hNM hx_lo
  have hlog4Q : Real.log (4 * Q) ≤ 2 * Real.log (2 * x) := comp_log_four_Q_le hN hNM hx_lo hQ hQM
  have hlog4N_nn : 0 ≤ Real.log (4 * N) := Real.log_nonneg (by linarith)
  have hlog4Q_nn : 0 ≤ Real.log (4 * Q) := Real.log_nonneg (by linarith)
  let D1s : ℕ → Finset ℕ := fun δ =>
    (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun δ₁ : ℕ => FouvryRadziwill.IsSmoothOver δ δ₁ ∧ D < (δ₁ : ℝ))
  let S_n : ℕ → ℝ := fun δ =>
    ∑ n₁ ∈ dyadic2 N,
      ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => n₁ % δ = n₂ % δ),
        tau n₁ ^ k * tau n₂ ^ (k + Bm)
  have hSn_nn : ∀ δ, 0 ≤ S_n δ := fun δ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _)
        (pow_nonneg (FouvryRadziwill.tau_nonneg _) _)
  have hstep1 :
      ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter
              (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            (if (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth1 q₁ q₂ : ℝ)
             then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0) ≤
      ∑ δ ∈ Finset.Icc 1 ⌊D⌋₊, ∑ δ₁ ∈ D1s δ,
        ∑ q₁ ∈ (compSet Q a).filter (fun q₁ : ℕ => δ * δ₁ ∣ q₁),
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => n₁ % δ = n₂ % δ),
              ‖β n₁‖ * ‖β n₂‖ * ∑ q₂ ∈ compSet Q a, compWm M a q₁ q₂ n₁ n₂ := by
    have hq1_le : ∀ q₁ ∈ compSet Q a,
        ∑ q₂ ∈ compSet Q a,
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter
                (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
              (if (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth1 q₁ q₂ : ℝ)
               then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0) ≤
        ∑ δ ∈ Finset.Icc 1 ⌊D⌋₊, ∑ δ₁ ∈ D1s δ,
          if δ * δ₁ ∣ q₁ then
            ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
              ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => n₁ % δ = n₂ % δ),
                ‖β n₁‖ * ‖β n₂‖ * ∑ q₂ ∈ compSet Q a, compWm M a q₁ q₂ n₁ n₂
          else 0 := by
      intro q₁ hq₁
      have hp1 := compSet_mem_props hQ hq₁
      have hq2_le : ∀ q₂ ∈ compSet Q a,
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter
                (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
              (if (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth1 q₁ q₂ : ℝ)
               then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0) ≤
          ∑ δ ∈ Finset.Icc 1 ⌊D⌋₊, ∑ δ₁ ∈ D1s δ,
            if δ * δ₁ ∣ q₁ then
              ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
                ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => n₁ % δ = n₂ % δ),
                  ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂
            else 0 := by
        intro q₂ hq₂
        have hp2 := compSet_mem_props hQ hq₂
        by_cases hc : (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth1 q₁ q₂ : ℝ)
        · obtain ⟨hδ_pos, hδ1_pos, _, _, _, _⟩ := q_decomp_pos hp1.1 hp2.1
          have hq1_eq := q1_eq_decomp hp1.1 hp2.1
          have hdvd : qGcd q₁ q₂ * qSmooth1 q₁ q₂ ∣ q₁ := ⟨qPrime1 q₁ q₂, hq1_eq⟩
          have hδ_mem : qGcd q₁ q₂ ∈ Finset.Icc 1 ⌊D⌋₊ :=
            Finset.mem_Icc.mpr ⟨hδ_pos, (Nat.le_floor_iff (by linarith)).mpr hc.1⟩
          have hδ1_le : qSmooth1 q₁ q₂ ≤ ⌊2 * Q⌋₊ :=
            (Nat.le_of_dvd hp1.1 (dvd_trans (dvd_mul_left _ _) hdvd)).trans hp1.2.2.2.1
          have hδ1_mem : qSmooth1 q₁ q₂ ∈ D1s (qGcd q₁ q₂) :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hδ1_pos, hδ1_le⟩,
              (qSmooth_isSmooth hp1.1 hp2.1).1, hc.2⟩
          have hsub_n :
              ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
                ∑ n₂ ∈ (dyadic2 N).filter
                    (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
                  (if (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth1 q₁ q₂ : ℝ)
                   then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0) ≤
              ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
                ∑ n₂ ∈ (dyadic2 N).filter
                    (fun n₂ : ℕ => n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
                  ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ := by
            refine Finset.sum_le_sum fun n₁ _ => ?_
            refine (Finset.sum_le_sum fun n₂ _ =>
              le_of_eq (ite_eq_left_iff.mpr fun h => absurd hc h)).trans ?_
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_
              fun _ _ _ => mul_nonneg (by positivity) (compWm_nonneg _ _ _ _ _ _)
            intro n₂ hn₂
            obtain ⟨hD, _, hm⟩ := Finset.mem_filter.mp hn₂
            exact Finset.mem_filter.mpr ⟨hD, hm⟩
          have hterm_eq :
              (if qGcd q₁ q₂ * qSmooth1 q₁ q₂ ∣ q₁ then
                ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
                  ∑ n₂ ∈ (dyadic2 N).filter
                      (fun n₂ : ℕ => n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
                    ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂
               else 0) =
              ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
                ∑ n₂ ∈ (dyadic2 N).filter
                    (fun n₂ : ℕ => n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
                  ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ :=
            ite_eq_left_iff.mpr fun h => absurd hdvd h
          have hnn_in : ∀ δ δ₁ : ℕ, 0 ≤
              (if δ * δ₁ ∣ q₁ then
                ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
                  ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => n₁ % δ = n₂ % δ),
                    ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂
               else 0) := fun δ δ₁ => by
            split_ifs
            · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                mul_nonneg (by positivity) (compWm_nonneg _ _ _ _ _ _)
            · exact le_rfl
          calc
            _ ≤ ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
                  ∑ n₂ ∈ (dyadic2 N).filter
                      (fun n₂ : ℕ => n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
                    ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ := hsub_n
            _ = (if qGcd q₁ q₂ * qSmooth1 q₁ q₂ ∣ q₁ then
                  ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
                    ∑ n₂ ∈ (dyadic2 N).filter
                        (fun n₂ : ℕ => n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
                      ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂
                 else 0) := hterm_eq.symm
            _ ≤ ∑ δ₁ ∈ D1s (qGcd q₁ q₂),
                  if qGcd q₁ q₂ * δ₁ ∣ q₁ then
                    ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
                      ∑ n₂ ∈ (dyadic2 N).filter
                          (fun n₂ : ℕ => n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
                        ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂
                  else 0 :=
                Finset.single_le_sum (fun δ₁ _ => hnn_in (qGcd q₁ q₂) δ₁) hδ1_mem
            _ ≤ ∑ δ ∈ Finset.Icc 1 ⌊D⌋₊, ∑ δ₁ ∈ D1s δ,
                  if δ * δ₁ ∣ q₁ then
                    ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
                      ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => n₁ % δ = n₂ % δ),
                        ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂
                  else 0 :=
                Finset.single_le_sum (fun δ _ => Finset.sum_nonneg fun δ₁ _ => hnn_in δ δ₁) hδ_mem
        · have h0 : ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
              ∑ n₂ ∈ (dyadic2 N).filter
                  (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
                (if (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth1 q₁ q₂ : ℝ)
                 then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0) = 0 :=
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              ite_eq_right_iff.mpr (fun h => absurd h hc)
          rw [h0]
          exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
            split_ifs
            · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                mul_nonneg (by positivity) (compWm_nonneg _ _ _ _ _ _)
            · exact le_rfl
      refine (Finset.sum_le_sum hq2_le).trans (le_of_eq ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun δ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun δ₁ _ => ?_
      by_cases hdv : δ * δ₁ ∣ q₁
      · simp only [hdv, ite_true]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n₂ _ => ?_
        rw [← Finset.mul_sum]
      · simp only [hdv, ite_false, Finset.sum_const_zero]
    refine (Finset.sum_le_sum hq1_le).trans (le_of_eq ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ₁ _ => ?_
    rw [← Finset.sum_filter]
  have hstep2 :
      ∑ δ ∈ Finset.Icc 1 ⌊D⌋₊, ∑ δ₁ ∈ D1s δ,
        ∑ q₁ ∈ (compSet Q a).filter (fun q₁ : ℕ => δ * δ₁ ∣ q₁),
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => n₁ % δ = n₂ % δ),
              ‖β n₁‖ * ‖β n₂‖ * ∑ q₂ ∈ compSet Q a, compWm M a q₁ q₂ n₁ n₂ ≤
      Cm * M * (Real.log (2 * x)) ^ κm *
        ∑ δ ∈ Finset.Icc 1 ⌊D⌋₊, S_n δ *
          ∑ δ₁ ∈ D1s δ, ∑ q₁ ∈ (compSet Q a).filter (fun q₁ : ℕ => δ * δ₁ ∣ q₁),
            tau q₁ ^ Bm / (q₁ : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun δ _ => ?_
    have hrhs : ∀ A : ℝ, Cm * M * (Real.log (2 * x)) ^ κm * (A *
          ∑ δ₁ ∈ D1s δ, ∑ q₁ ∈ (compSet Q a).filter (fun q₁ : ℕ => δ * δ₁ ∣ q₁),
            tau q₁ ^ Bm / (q₁ : ℝ)) =
        ∑ δ₁ ∈ D1s δ, ∑ q₁ ∈ (compSet Q a).filter (fun q₁ : ℕ => δ * δ₁ ∣ q₁),
          (Cm * M * (Real.log (2 * x)) ^ κm * (tau q₁ ^ Bm / (q₁ : ℝ))) * A := by
      intro A
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun δ₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₁ _ => by ring
    rw [hrhs (S_n δ)]
    refine Finset.sum_le_sum fun δ₁ _ => Finset.sum_le_sum fun q₁ hq₁f => ?_
    have hq₁ : q₁ ∈ compSet Q a := (Finset.mem_filter.mp hq₁f).1
    calc
      _ ≤ ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => n₁ % δ = n₂ % δ),
              (tau n₁ ^ k * tau n₂ ^ k) *
                (Cm * (M / (q₁ : ℝ)) * tau n₂ ^ Bm *
                  tau q₁ ^ Bm * (Real.log (2 * x)) ^ κm) := by
          refine Finset.sum_le_sum fun n₁ hn₁ => Finset.sum_le_sum fun n₂ hn₂ => ?_
          obtain ⟨hn1D, hcop1⟩ := Finset.mem_filter.mp hn₁
          have hn2D := (Finset.mem_filter.mp hn₂).1
          have hbn : ‖β n₁‖ * ‖β n₂‖ ≤
              tau n₁ ^ k * tau n₂ ^ k :=
            mul_le_mul (hβ n₁ hn1D) (hβ n₂ hn2D) (norm_nonneg _)
              (pow_nonneg (FouvryRadziwill.tau_nonneg _) _)
          have hm := hm_single M N x Q a q₁ n₁ n₂ hN hNM hx_lo hx_hi hx_big hQ hQMx ha_le
            hq₁ hn1D hn2D hcop1
          exact mul_le_mul hbn hm
            (Finset.sum_nonneg fun _ _ => compWm_nonneg _ _ _ _ _ _)
            (mul_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _)
              (pow_nonneg (FouvryRadziwill.tau_nonneg _) _))
      _ ≤ ∑ n₁ ∈ dyadic2 N,
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => n₁ % δ = n₂ % δ),
              (Cm * M * (Real.log (2 * x)) ^ κm * (tau q₁ ^ Bm / (q₁ : ℝ))) *
                (tau n₁ ^ k * tau n₂ ^ (k + Bm)) := by
          refine (Finset.sum_le_sum fun n₁ _ => Finset.sum_le_sum fun n₂ _ =>
            le_of_eq (by rw [pow_add]; ring)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => ?_)
          have hL_nn : 0 ≤ Real.log (2 * x) := by linarith
          exact mul_nonneg
            (mul_nonneg (by positivity)
              (div_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _) (Nat.cast_nonneg _)))
            (mul_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _)
              (pow_nonneg (FouvryRadziwill.tau_nonneg _) _))
      _ = (Cm * M * (Real.log (2 * x)) ^ κm * (tau q₁ ^ Bm / (q₁ : ℝ))) * S_n δ := by
          have hfact : ∀ A : ℝ, A * S_n δ =
              ∑ n₁ ∈ dyadic2 N,
                ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => n₁ % δ = n₂ % δ),
                  A * (tau n₁ ^ k * tau n₂ ^ (k + Bm)) := by
            intro A; dsimp [S_n]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
          exact (hfact _).symm
  have hδ_le_N4 : ∀ δ ∈ Finset.Icc 1 ⌊D⌋₊, (δ : ℝ) ≤ N ^ ((1 : ℝ) / 4) := by
    intro δ hδ
    have hδD : (δ : ℝ) ≤ D := ((Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hδ).2)
    have hD4_le : D ^ (4 : ℕ) ≤ N := by
      have h1 : D ^ (4 : ℕ) ≤ D ^ (10 : ℕ) := pow_le_pow_right₀ hD1 (by norm_num)
      linarith
    have hD_le : D ≤ N ^ ((1 : ℝ) / 4) := by
      calc D = (D ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast D 4, ← Real.rpow_mul (by linarith)]; norm_num
        _ ≤ N ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hD4_le (by norm_num)
    exact hδD.trans hD_le
  have hstep3 :
      ∑ δ ∈ Finset.Icc 1 ⌊D⌋₊, S_n δ *
        ∑ δ₁ ∈ D1s δ, ∑ q₁ ∈ (compSet Q a).filter (fun q₁ : ℕ => δ * δ₁ ∣ q₁),
          tau q₁ ^ Bm / (q₁ : ℝ) ≤
      (Cs * Cdiv * Csm * Call * N ^ 2 * (Real.log (4 * N)) ^ κs *
        (Real.log (4 * Q)) ^ (2 ^ Bm + 1)) / Real.sqrt D := by
    have hδ_term : ∀ δ ∈ Finset.Icc 1 ⌊D⌋₊,
        S_n δ * ∑ δ₁ ∈ D1s δ, ∑ q₁ ∈ (compSet Q a).filter (fun q₁ : ℕ => δ * δ₁ ∣ q₁),
          tau q₁ ^ Bm / (q₁ : ℝ) ≤
        ((Cs * Cdiv * Csm * N ^ 2 * (Real.log (4 * N)) ^ κs *
          (Real.log (4 * Q)) ^ (2 ^ Bm + 1)) / Real.sqrt D) *
          (tau δ ^ (Bm + Bs + Esm) / (δ : ℝ) ^ 2) := by
      intro δ hδ
      have hδ1 : 1 ≤ δ := (Finset.mem_Icc.mp hδ).1
      have hsn := hsm_n N δ hN hδ1 (hδ_le_N4 δ hδ)
      have hd1_sum :
          ∑ δ₁ ∈ D1s δ, ∑ q₁ ∈ (compSet Q a).filter (fun q₁ : ℕ => δ * δ₁ ∣ q₁),
            tau q₁ ^ Bm / (q₁ : ℝ) ≤
          (Cdiv * Csm * (Real.log (4 * Q)) ^ (2 ^ Bm + 1) / Real.sqrt D) *
            (tau δ ^ (Bm + Esm) / (δ : ℝ)) := by
        have h1 : ∀ δ₁ ∈ D1s δ,
            ∑ q₁ ∈ (compSet Q a).filter (fun q₁ : ℕ => δ * δ₁ ∣ q₁),
              tau q₁ ^ Bm / (q₁ : ℝ) ≤
            (Cdiv * (Real.log (4 * Q)) ^ (2 ^ Bm + 1) / Real.sqrt D *
              (tau δ ^ Bm / (δ : ℝ))) *
              (tau δ₁ ^ Bm / Real.sqrt (δ₁ : ℝ)) := by
          intro δ₁ hδ₁
          obtain ⟨hI, _, hgt⟩ := Finset.mem_filter.mp hδ₁
          have hδ1_1 : 1 ≤ δ₁ := (Finset.mem_Icc.mp hI).1
          have hδ1_pos : (0 : ℝ) < (δ₁ : ℝ) := by exact_mod_cast hδ1_1
          have hdd1 : 1 ≤ δ * δ₁ := Nat.mul_pos hδ1 hδ1_1
          have hq := hdiv_q Q a (δ * δ₁) hQ hdd1
          have htau_m : tau (δ * δ₁) ^ Bm ≤
              tau δ ^ Bm * tau δ₁ ^ Bm := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (FouvryRadziwill.tau_nonneg _)
              (FouvryRadziwill.tau_mul_le δ δ₁ hδ1 hδ1_1) Bm
          have hden : Real.sqrt D * Real.sqrt (δ₁ : ℝ) ≤ (δ₁ : ℝ) := by
            calc Real.sqrt D * Real.sqrt (δ₁ : ℝ)
                ≤ Real.sqrt (δ₁ : ℝ) * Real.sqrt (δ₁ : ℝ) :=
                  mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hgt.le) (Real.sqrt_nonneg _)
              _ = (δ₁ : ℝ) := Real.mul_self_sqrt hδ1_pos.le
          have hinv : 1 / (δ₁ : ℝ) ≤ 1 / (Real.sqrt D * Real.sqrt (δ₁ : ℝ)) :=
            one_div_le_one_div_of_le
              (mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr hδ1_pos)) hden
          calc
            _ ≤ Cdiv * ((tau δ ^ Bm * tau δ₁ ^ Bm) /
                  ((δ : ℝ) * (δ₁ : ℝ))) * (Real.log (4 * Q)) ^ (2 ^ Bm + 1) := by
                refine hq.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left ?_ hCdiv.le) (pow_nonneg hlog4Q_nn _))
                push_cast
                exact div_le_div_of_nonneg_right htau_m (by positivity)
            _ = (Cdiv * (Real.log (4 * Q)) ^ (2 ^ Bm + 1) *
                  (tau δ ^ Bm / (δ : ℝ)) * tau δ₁ ^ Bm) *
                  (1 / (δ₁ : ℝ)) := by ring
            _ ≤ (Cdiv * (Real.log (4 * Q)) ^ (2 ^ Bm + 1) *
                  (tau δ ^ Bm / (δ : ℝ)) * tau δ₁ ^ Bm) *
                  (1 / (Real.sqrt D * Real.sqrt (δ₁ : ℝ))) :=
                mul_le_mul_of_nonneg_left hinv
                  (mul_nonneg (mul_nonneg (mul_nonneg hCdiv.le (pow_nonneg hlog4Q_nn _))
                    (div_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _) (Nat.cast_nonneg _)))
                    (pow_nonneg (FouvryRadziwill.tau_nonneg _) _))
            _ = _ := by ring
        have hsub1 : D1s δ ⊆ (Finset.Icc 1 ⌊2 * Q⌋₊).filter
            (fun δ₁ : ℕ => FouvryRadziwill.IsSmoothOver δ δ₁) := by
          intro δ₁ hδ₁
          obtain ⟨hI, hsm, _⟩ := Finset.mem_filter.mp hδ₁
          exact Finset.mem_filter.mpr ⟨hI, hsm⟩
        have hpref_nn : 0 ≤ Cdiv * (Real.log (4 * Q)) ^ (2 ^ Bm + 1) / Real.sqrt D *
            (tau δ ^ Bm / (δ : ℝ)) :=
          mul_nonneg (by positivity)
            (div_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _) (Nat.cast_nonneg _))
        calc
          _ ≤ (Cdiv * (Real.log (4 * Q)) ^ (2 ^ Bm + 1) / Real.sqrt D *
                (tau δ ^ Bm / (δ : ℝ))) *
                ∑ δ₁ ∈ D1s δ, tau δ₁ ^ Bm / Real.sqrt (δ₁ : ℝ) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum h1
          _ ≤ (Cdiv * (Real.log (4 * Q)) ^ (2 ^ Bm + 1) / Real.sqrt D *
                (tau δ ^ Bm / (δ : ℝ))) *
                ∑ δ₁ ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter
                  (fun δ₁ : ℕ => FouvryRadziwill.IsSmoothOver δ δ₁),
                  tau δ₁ ^ Bm / Real.sqrt (δ₁ : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub1
                fun _ _ _ => div_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _)
                  (Real.sqrt_nonneg _)) hpref_nn
          _ ≤ (Cdiv * (Real.log (4 * Q)) ^ (2 ^ Bm + 1) / Real.sqrt D *
                (tau δ ^ Bm / (δ : ℝ))) *
                (Csm * tau δ ^ Esm) :=
              mul_le_mul_of_nonneg_left (hsmooth δ ⌊2 * Q⌋₊ hδ1) hpref_nn
          _ = _ := by rw [pow_add]; ring
      have hmul := mul_le_mul hsn hd1_sum
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          div_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _) (Nat.cast_nonneg _))
        (mul_nonneg (mul_nonneg (mul_nonneg hCs.le (by positivity))
          (pow_nonneg (FouvryRadziwill.tau_nonneg _) _)) (pow_nonneg hlog4N_nn _))
      refine hmul.trans (le_of_eq ?_)
      rw [pow_add, pow_add, pow_add]; ring
    calc
      _ ≤ ∑ δ ∈ Finset.Icc 1 ⌊D⌋₊,
            ((Cs * Cdiv * Csm * N ^ 2 * (Real.log (4 * N)) ^ κs *
              (Real.log (4 * Q)) ^ (2 ^ Bm + 1)) / Real.sqrt D) *
              (tau δ ^ (Bm + Bs + Esm) / (δ : ℝ) ^ 2) :=
          Finset.sum_le_sum hδ_term
      _ = ((Cs * Cdiv * Csm * N ^ 2 * (Real.log (4 * N)) ^ κs *
            (Real.log (4 * Q)) ^ (2 ^ Bm + 1)) / Real.sqrt D) *
            ∑ δ ∈ Finset.Icc 1 ⌊D⌋₊, tau δ ^ (Bm + Bs + Esm) / (δ : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ ((Cs * Cdiv * Csm * N ^ 2 * (Real.log (4 * N)) ^ κs *
            (Real.log (4 * Q)) ^ (2 ^ Bm + 1)) / Real.sqrt D) * Call :=
          mul_le_mul_of_nonneg_left (hall ⌊D⌋₊) (by positivity)
      _ = _ := by ring
  have hlog_p : (Real.log (4 * N)) ^ κs * (Real.log (4 * Q)) ^ (2 ^ Bm + 1) ≤
      (2 : ℝ) ^ (κs + (2 ^ Bm + 1)) * (Real.log (2 * x)) ^ (κs + (2 ^ Bm + 1)) := by
    calc
      _ ≤ (2 * Real.log (2 * x)) ^ κs * (2 * Real.log (2 * x)) ^ (2 ^ Bm + 1) :=
          mul_le_mul (pow_le_pow_left₀ hlog4N_nn hlog4N κs)
            (pow_le_pow_left₀ hlog4Q_nn hlog4Q (2 ^ Bm + 1)) (by positivity) (by positivity)
      _ = (2 * Real.log (2 * x)) ^ (κs + (2 ^ Bm + 1)) := (pow_add _ _ _).symm
      _ = _ := mul_pow _ _ _
  have hL_nn : 0 ≤ Real.log (2 * x) := by linarith
  calc
    _ ≤ Cm * M * (Real.log (2 * x)) ^ κm *
          ((Cs * Cdiv * Csm * Call * N ^ 2 * (Real.log (4 * N)) ^ κs *
            (Real.log (4 * Q)) ^ (2 ^ Bm + 1)) / Real.sqrt D) :=
        hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_left hstep3 (by positivity)))
    _ = Cm * Cs * Cdiv * Csm * Call * M * N ^ 2 * (Real.log (2 * x)) ^ κm *
          ((Real.log (4 * N)) ^ κs * (Real.log (4 * Q)) ^ (2 ^ Bm + 1)) / Real.sqrt D := by ring
    _ ≤ Cm * Cs * Cdiv * Csm * Call * M * N ^ 2 * (Real.log (2 * x)) ^ κm *
          ((2 : ℝ) ^ (κs + (2 ^ Bm + 1)) * (Real.log (2 * x)) ^ (κs + (2 ^ Bm + 1))) /
          Real.sqrt D :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_p (by positivity))
          (Real.sqrt_nonneg _)
    _ = C * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by
        dsimp [C, κ]; rw [pow_add, pow_add]; ring

/-! ### Main Exported Bound on `compDispWBad` -/

lemma norm_compDispWBad_le (k r : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧ ∀ (M N x Q D : ℝ) (a : ℤ) (c β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
      1 ≤ Q → Q * x ^ ((1 : ℝ) / 10) ≤ M →
      1 ≤ D → D ^ (10 : ℕ) < N → D ^ (3 : ℕ) < Q →
      (a.natAbs : ℝ) ≤ x / 12 →
      (∀ q : ℕ, ‖c q‖ ≤ 1) →
      (∀ n ∈ dyadic2 N, ‖β n‖ ≤ tau n ^ k) →
      ‖compDispWBad r M N Q D a c β‖ ≤ C * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by
  obtain ⟨Csm_x, κsm_x, hCsm_x, hsmall_x⟩ := norm_compDispWBad_small_x k r hr
  obtain ⟨Cn, κn, Bn, hCn, hn_pred⟩ := sum_WBad_n_pred k
  obtain ⟨Cg, κg, hCg, hgcd⟩ := comp_sum_tau_bad_gcd (k + Bn)
  obtain ⟨Cs, κs, hCs, hsm⟩ := comp_sum_tau_bad_smooth (k + Bn)
  obtain ⟨Cq, κq, hCq, hqgcd⟩ := sum_WBad_qGcd k hk
  obtain ⟨Cq1, κq1, hCq1, hqs1⟩ := sum_WBad_qSmooth1 k hk
  let κbig : ℕ := max (max (κn + κg) (κn + κs)) (max κq κq1)
  let κ : ℕ := max κsm_x κbig
  let Cbig : ℝ := Cn * Cg + Cn * Cs + Cq + 2 * Cq1
  let C : ℝ := max Csm_x Cbig
  have hCpos : 0 < C := lt_of_lt_of_le hCsm_x (le_max_left _ _)
  refine ⟨C, κ, hCpos,
    fun M N x Q D a c β hN hNM hx_lo hx_hi hQ hQMx hD1 hDN10 hDQ3 ha_le hc hβ => ?_⟩
  have hL1 : 1 ≤ Real.log (2 * x) := comp_one_le_log_two_x hN hNM hx_lo
  have hL_nn : 0 ≤ Real.log (2 * x) := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hN0 : 0 ≤ N := by linarith
  by_cases hx_small : x < 42 * (2 : ℝ) ^ (20 : ℕ)
  · have h1 := hsmall_x M N x Q D a c β hN hNM hx_lo hx_small hQ hQMx hD1 hDN10 hc hβ
    have hpow : (Real.log (2 * x)) ^ κsm_x ≤ (Real.log (2 * x)) ^ κ :=
      pow_le_pow_right₀ hL1 (le_max_left _ _)
    calc
      ‖compDispWBad r M N Q D a c β‖
        ≤ Csm_x * M * N ^ 2 * (Real.log (2 * x)) ^ κsm_x / Real.sqrt D := h1
      _ ≤ C * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by
          refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          calc
            Csm_x * M * N ^ 2 * (Real.log (2 * x)) ^ κsm_x
              ≤ Csm_x * M * N ^ 2 * (Real.log (2 * x)) ^ κ :=
                mul_le_mul_of_nonneg_left hpow (by positivity)
            _ = Csm_x * (M * N ^ 2 * (Real.log (2 * x)) ^ κ) := by ring
            _ ≤ C * (M * N ^ 2 * (Real.log (2 * x)) ^ κ) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
            _ = _ := by ring
  · push Not at hx_small
    have hM1 : 1 ≤ M := by linarith
    have hDN : D < N := by
      have hD_le : D ≤ D ^ (10 : ℕ) := by
        calc D = D ^ (1 : ℕ) := (pow_one D).symm
          _ ≤ D ^ (10 : ℕ) := pow_le_pow_right₀ hD1 (by norm_num)
      linarith
    have hnorm : ‖compDispWBad r M N Q D a c β‖ ≤
        ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter
                (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
              if ¬ isGoodCompQuad D q₁ q₂ n₁ n₂
              then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0 := by
      unfold compDispWBad
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₁ _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₂ _ => ?_)
      rw [norm_mul]
      refine (mul_le_mul (comp_norm_c_mul_conj_le_one hc q₁ q₂) ?_ (norm_nonneg _)
        zero_le_one).trans (by rw [one_mul])
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₂ _ => ?_)
      by_cases hg : ¬ isGoodCompQuad D q₁ q₂ n₁ n₂
      · rw [ite_eq_left_iff.mpr (fun h => absurd hg h), ite_eq_left_iff.mpr (fun h => absurd hg h),
          norm_mul, norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_left (norm_sum_psiBump_filter_le_card_Ioc hr hM1 _) (by positivity)
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hg),
          ite_eq_right_iff.mpr (fun h => absurd h hg), norm_zero]
    have hsplit :
        (∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter
                (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
              if ¬ isGoodCompQuad D q₁ q₂ n₁ n₂
              then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0) ≤
        (∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter
                (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
              if D < (Nat.gcd n₁ n₂ : ℝ) then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0) +
        (∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter
                (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
              if (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
                  D < (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ)
              then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0) +
        (∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter
                (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
              if D < (qGcd q₁ q₂ : ℝ) then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0) +
        (∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter
                (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
              if (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth1 q₁ q₂ : ℝ)
              then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0) +
        (∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter
                (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
              if (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth2 q₁ q₂ : ℝ)
              then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ =>
        Finset.sum_le_sum fun n₁ _ => Finset.sum_le_sum fun n₂ _ =>
          ite_not_good_comp_le (mul_nonneg (by positivity) (compWm_nonneg _ _ _ _ _ _))
    have hb1 :
        (∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter
                (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
              if D < (Nat.gcd n₁ n₂ : ℝ) then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0) ≤
        Cn * Cg * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by
      have h1 := hn_pred M N x Q a β (fun n₁ n₂ => D < (Nat.gcd n₁ n₂ : ℝ))
        hN hNM hx_lo hx_hi hx_small hQ hQMx ha_le hβ
      have h2 := hgcd M N x D hN hNM hx_lo hD1 hDN
      have hpow : (Real.log (2 * x)) ^ (κn + κg) ≤ (Real.log (2 * x)) ^ κ :=
        pow_le_pow_right₀ hL1 (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
      calc
        _ ≤ Cn * M * (Real.log (2 * x)) ^ κn *
              (Cg * N ^ 2 * (Real.log (2 * x)) ^ κg / Real.sqrt D) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = Cn * Cg * M * N ^ 2 * (Real.log (2 * x)) ^ (κn + κg) / Real.sqrt D := by
            rw [pow_add]; ring
        _ ≤ Cn * Cg * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
              (Real.sqrt_nonneg _)
    have hb2 :
        (∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter
                (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
              if (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
                  D < (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ)
              then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0) ≤
        Cn * Cs * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by
      have h1 := hn_pred M N x Q a β (fun n₁ n₂ => (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
        D < (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ))
        hN hNM hx_lo hx_hi hx_small hQ hQMx ha_le hβ
      have h2 := hsm M N x D hN hNM hx_lo hD1 hDN
      have hpow : (Real.log (2 * x)) ^ (κn + κs) ≤ (Real.log (2 * x)) ^ κ :=
        pow_le_pow_right₀ hL1 (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
      calc
        _ ≤ Cn * M * (Real.log (2 * x)) ^ κn *
              (Cs * N ^ 2 * (Real.log (2 * x)) ^ κs / Real.sqrt D) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = Cn * Cs * M * N ^ 2 * (Real.log (2 * x)) ^ (κn + κs) / Real.sqrt D := by
            rw [pow_add]; ring
        _ ≤ Cn * Cs * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
              (Real.sqrt_nonneg _)
    have hb3 :
        (∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter
                (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
              if D < (qGcd q₁ q₂ : ℝ) then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0) ≤
        Cq * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by
      have h1 := hqgcd M N x Q D a β hN hNM hx_lo hx_hi hx_small hQ hQMx hD1 hDN10 hDQ3 ha_le hβ
      have hpow : (Real.log (2 * x)) ^ κq ≤ (Real.log (2 * x)) ^ κ :=
        pow_le_pow_right₀ hL1 (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
        (Real.sqrt_nonneg _))
    have hb4 :
        (∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter
                (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
              if (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth1 q₁ q₂ : ℝ)
              then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0) ≤
        Cq1 * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by
      have h1 := hqs1 M N x Q D a β hN hNM hx_lo hx_hi hx_small hQ hQMx hD1 hDN10 hDQ3 ha_le hβ
      have hpow : (Real.log (2 * x)) ^ κq1 ≤ (Real.log (2 * x)) ^ κ :=
        pow_le_pow_right₀ hL1 (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
        (Real.sqrt_nonneg _))
    have hb5_eq :
        (∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter
                (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
              if (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth2 q₁ q₂ : ℝ)
              then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0) =
        (∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter
                (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
              if (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth1 q₁ q₂ : ℝ)
              then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₂ _ => Finset.sum_congr rfl fun q₁ _ => ?_
      have hgc : qGcd q₁ q₂ = qGcd q₂ q₁ := Nat.gcd_comm q₁ q₂
      have hsm2 : qSmooth2 q₁ q₂ = qSmooth1 q₂ q₁ := by unfold qSmooth2 qSmooth1; rw [hgc]
      rw [hgc, hsm2]
      simp_rw [Finset.sum_filter]
      have hpush : ∀ (qA qB : ℕ),
          ∑ n₁ ∈ dyadic2 N,
            (if Nat.Coprime n₁ qA then
              ∑ n₂ ∈ dyadic2 N,
                if Nat.Coprime n₂ qB ∧ n₁ % qGcd q₂ q₁ = n₂ % qGcd q₂ q₁ then
                  if (qGcd q₂ q₁ : ℝ) ≤ D ∧ D < (qSmooth1 q₂ q₁ : ℝ)
                  then ‖β n₁‖ * ‖β n₂‖ * compWm M a qA qB n₁ n₂ else 0
                else 0
             else 0) =
          ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ dyadic2 N,
            if Nat.Coprime n₁ qA ∧ Nat.Coprime n₂ qB ∧ n₁ % qGcd q₂ q₁ = n₂ % qGcd q₂ q₁ ∧
                (qGcd q₂ q₁ : ℝ) ≤ D ∧ D < (qSmooth1 q₂ q₁ : ℝ)
            then ‖β n₁‖ * ‖β n₂‖ * compWm M a qA qB n₁ n₂ else 0 := fun qA qB =>
        Finset.sum_congr rfl fun n₁ _ => by
          by_cases hA : Nat.Coprime n₁ qA
          · rw [ite_eq_left_iff.mpr (fun hn => absurd hA hn)]
            refine Finset.sum_congr rfl fun n₂ _ => by
              by_cases hB : Nat.Coprime n₂ qB ∧ n₁ % qGcd q₂ q₁ = n₂ % qGcd q₂ q₁
              · rw [ite_eq_left_iff.mpr (fun hn => absurd hB hn)]
                by_cases hC : (qGcd q₂ q₁ : ℝ) ≤ D ∧ D < (qSmooth1 q₂ q₁ : ℝ)
                · rw [ite_eq_left_iff.mpr (fun hn => absurd hC hn),
                      ite_eq_left_iff.mpr (fun hn => absurd ⟨hA, hB.1, hB.2, hC.1, hC.2⟩ hn)]
                · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hC),
                      ite_eq_right_iff.mpr (fun hc => absurd ⟨hc.2.2.2.1, hc.2.2.2.2⟩ hC)]
              · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hB),
                    ite_eq_right_iff.mpr (fun hc => absurd ⟨hc.2.1, hc.2.2.1⟩ hB)]
          · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hA)]
            symm
            exact Finset.sum_eq_zero fun n₂ _ =>
              ite_eq_right_iff.mpr (fun hc => absurd hc.1 hA)
      rw [hpush q₁ q₂, hpush q₂ q₁, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n₂ _ => Finset.sum_congr rfl fun n₁ _ => ?_
      have hiff : (Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₂ q₁ = n₂ % qGcd q₂ q₁ ∧
          (qGcd q₂ q₁ : ℝ) ≤ D ∧ D < (qSmooth1 q₂ q₁ : ℝ)) ↔
          (Nat.Coprime n₂ q₂ ∧ Nat.Coprime n₁ q₁ ∧ n₂ % qGcd q₂ q₁ = n₁ % qGcd q₂ q₁ ∧
          (qGcd q₂ q₁ : ℝ) ≤ D ∧ D < (qSmooth1 q₂ q₁ : ℝ)) := by
        constructor <;> rintro ⟨a1, a2, a3, a4, a5⟩ <;> exact ⟨a2, a1, a3.symm, a4, a5⟩
      by_cases h : Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₂ q₁ = n₂ % qGcd q₂ q₁ ∧
          (qGcd q₂ q₁ : ℝ) ≤ D ∧ D < (qSmooth1 q₂ q₁ : ℝ)
      · have h' := hiff.mp h
        rw [ite_eq_left_iff.mpr (fun hn => absurd h hn),
            ite_eq_left_iff.mpr (fun hn => absurd h' hn),
            mul_comm ‖β n₁‖ ‖β n₂‖, compWm_comm]
      · have h' : ¬ (Nat.Coprime n₂ q₂ ∧ Nat.Coprime n₁ q₁ ∧ n₂ % qGcd q₂ q₁ = n₁ % qGcd q₂ q₁ ∧
            (qGcd q₂ q₁ : ℝ) ≤ D ∧ D < (qSmooth1 q₂ q₁ : ℝ)) := fun hc => h (hiff.mpr hc)
        rw [ite_eq_right_iff.mpr (fun hc => absurd hc h),
            ite_eq_right_iff.mpr (fun hc => absurd hc h')]
    have hb5 :
        (∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter
                (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
              if (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth2 q₁ q₂ : ℝ)
              then ‖β n₁‖ * ‖β n₂‖ * compWm M a q₁ q₂ n₁ n₂ else 0) ≤
        Cq1 * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by
      rw [hb5_eq]; exact hb4
    have hCbig_le : Cbig * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D ≤
        C * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have hfac : 0 ≤ M * N ^ 2 * (Real.log (2 * x)) ^ κ := by positivity
      calc
        Cbig * M * N ^ 2 * (Real.log (2 * x)) ^ κ
          = Cbig * (M * N ^ 2 * (Real.log (2 * x)) ^ κ) := by ring
        _ ≤ C * (M * N ^ 2 * (Real.log (2 * x)) ^ κ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hfac
        _ = _ := by ring
    have hsum_id :
        Cn * Cg * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
        Cn * Cs * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
        Cq * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
        Cq1 * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
        Cq1 * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D =
        Cbig * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by
      dsimp [Cbig]; ring
    linarith [hnorm, hsplit, hb1, hb2, hb3, hb4, hb5, hsum_id, hCbig_le]

end FouvryRadziwillComp
