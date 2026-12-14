import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DivisorMoments
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.SmoothPoisson
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.PhaseTransform
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.Defs
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.LandreauShiu
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.CompPhaseTransform
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.CompDispHelpers

open Finset BigOperators

namespace FouvryRadziwillComp

/-! ### Bad-Gcd, Bad-Smooth, and Reciprocal-LCM Divisor Moment Lemmas -/

lemma comp_sum_tau_bad_gcd (K : ℕ) :
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧ ∀ (M N x D : ℝ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → 1 ≤ D → D < N →
      ∑ n₁ ∈ FouvryRadziwill.dyadic2 N,
        ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ => D < (Nat.gcd n₁ n₂ : ℝ)),
          FouvryRadziwill.tau n₁ ^ K * FouvryRadziwill.tau n₂ ^ K ≤
        C * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by
  obtain ⟨Ck, hCk, htau_k⟩ := FouvryRadziwill.sum_tau_pow_le K
  obtain ⟨Ct, hCt, htail⟩ := FouvryRadziwill.sum_tau_pow_div_sq_tail (2 * K)
  let E : ℕ := 2 * 2 ^ K + 2 ^ (2 * K) + 1
  refine ⟨4 * Ck ^ 2 * Ct * (2 : ℝ) ^ E, E, by positivity, fun M N x D hN hNM hx hD1 hDN => ?_⟩
  let S : Finset (ℕ × ℕ) := ((FouvryRadziwill.dyadic2 N) ×ˢ (FouvryRadziwill.dyadic2 N)).filter
    (fun p : ℕ × ℕ => D < (Nat.gcd p.1 p.2 : ℝ))
  let Ds : Finset ℕ := (Finset.Icc 1 ⌊2 * N⌋₊).filter (fun d : ℕ => D < (d : ℝ))
  let T : ℕ → Finset (ℕ × ℕ) := fun d =>
    (Finset.Icc 1 ⌊(2 * N) / (d : ℝ)⌋₊ ×ˢ Finset.Icc 1 ⌊(2 * N) / (d : ℝ)⌋₊).image
      (fun v => (d * v.1, d * v.2))
  have hcov : S ⊆ Ds.biUnion T := by
    intro p hp
    obtain ⟨hpP, hgt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpP
    have h1pos : 1 ≤ p.1 := FouvryRadziwill.dyadic2_pos (by linarith) hp1
    have h2pos : 1 ≤ p.2 := FouvryRadziwill.dyadic2_pos (by linarith) hp2
    have h1le : p.1 ≤ ⌊2 * N⌋₊ := (Finset.mem_Ioc.mp hp1).2
    set d := Nat.gcd p.1 p.2
    have hd1 : 1 ≤ d := Nat.gcd_pos_of_pos_left p.2 h1pos
    have hd_le : d ≤ ⌊2 * N⌋₊ :=
      (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left p.1 p.2)).trans h1le
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    set v₁ := p.1 / d
    set v₂ := p.2 / d
    have hv₁_eq : d * v₁ = p.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)
    have hv₂_eq : d * v₂ = p.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)
    have hv₁_pos : 1 ≤ v₁ := by
      by_contra h0; push Not at h0; interval_cases v₁; simp at hv₁_eq; omega
    have hv₂_pos : 1 ≤ v₂ := by
      by_contra h0; push Not at h0; interval_cases v₂; simp at hv₂_eq; omega
    have hv₁_le : v₁ ≤ ⌊(2 * N) / (d : ℝ)⌋₊ := by
      apply (Nat.le_floor_iff (by positivity)).mpr
      rw [le_div_iff₀ hd_pos]
      have h1R : ((d * v₁ : ℕ) : ℝ) ≤ 2 * N := by
        rw [hv₁_eq]; exact FouvryRadziwill.dyadic2_le (by linarith) hp1
      push_cast at h1R; linarith
    have hv₂_le : v₂ ≤ ⌊(2 * N) / (d : ℝ)⌋₊ := by
      apply (Nat.le_floor_iff (by positivity)).mpr
      rw [le_div_iff₀ hd_pos]
      have h2R : ((d * v₂ : ℕ) : ℝ) ≤ 2 * N := by
        rw [hv₂_eq]; exact FouvryRadziwill.dyadic2_le (by linarith) hp2
      push_cast at h2R; linarith
    refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_le⟩, hgt⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨(v₁, v₂),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hv₁_pos, hv₁_le⟩,
        Finset.mem_Icc.mpr ⟨hv₂_pos, hv₂_le⟩⟩, Prod.ext hv₁_eq hv₂_eq⟩
  have hlog4N_nn : 0 ≤ Real.log (4 * N) := Real.log_nonneg (by linarith)
  have hlog2x_nn : 0 ≤ Real.log (2 * x) := by linarith [comp_one_le_log_two_x hN hNM hx]
  have htau_nn : ∀ n : ℕ, 0 ≤ FouvryRadziwill.tau n ^ K :=
    fun n => pow_nonneg (FouvryRadziwill.tau_nonneg n) K
  have hsum_eq : ∑ n₁ ∈ FouvryRadziwill.dyadic2 N,
      ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ => D < (Nat.gcd n₁ n₂ : ℝ)),
        FouvryRadziwill.tau n₁ ^ K * FouvryRadziwill.tau n₂ ^ K =
      ∑ p ∈ S, FouvryRadziwill.tau p.1 ^ K * FouvryRadziwill.tau p.2 ^ K := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun n₁ _ => by rw [Finset.sum_filter]
  have hd_term : ∀ d ∈ Ds,
      ∑ p ∈ T d, FouvryRadziwill.tau p.1 ^ K * FouvryRadziwill.tau p.2 ^ K ≤
        4 * Ck ^ 2 * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ K) *
          (FouvryRadziwill.tau d ^ (2 * K) / (d : ℝ) ^ 2) := by
    intro d hd
    have hdI := (Finset.mem_filter.mp hd).1
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
    have hd_leN : (d : ℝ) ≤ 2 * N := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hdI).2
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have h2Nd_ge1 : 1 ≤ (2 * N) / (d : ℝ) := (one_le_div hd_pos).mpr hd_leN
    have hlog_le : Real.log (2 * ((2 * N) / (d : ℝ))) ≤ Real.log (4 * N) := by
      refine Real.log_le_log (by positivity) ?_
      have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have : (2 * N) / (d : ℝ) ≤ 2 * N := div_le_self (by linarith) hd1R
      linarith
    have hinner : ∑ v ∈ Finset.Icc 1 ⌊(2 * N) / (d : ℝ)⌋₊, FouvryRadziwill.tau v ^ K ≤
        Ck * (2 * N / (d : ℝ)) * (Real.log (4 * N)) ^ (2 ^ K) :=
      (htau_k (2 * N / (d : ℝ)) h2Nd_ge1).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le _) (by positivity))
    calc
      ∑ p ∈ T d, FouvryRadziwill.tau p.1 ^ K * FouvryRadziwill.tau p.2 ^ K
        ≤ ∑ v ∈ Finset.Icc 1 ⌊(2 * N) / (d : ℝ)⌋₊ ×ˢ Finset.Icc 1 ⌊(2 * N) / (d : ℝ)⌋₊,
            FouvryRadziwill.tau (d * v.1) ^ K * FouvryRadziwill.tau (d * v.2) ^ K :=
          Finset.sum_image_le_of_nonneg fun _ _ => mul_nonneg (htau_nn _) (htau_nn _)
      _ ≤ ∑ v ∈ Finset.Icc 1 ⌊(2 * N) / (d : ℝ)⌋₊ ×ˢ Finset.Icc 1 ⌊(2 * N) / (d : ℝ)⌋₊,
            (FouvryRadziwill.tau d ^ K * FouvryRadziwill.tau v.1 ^ K) *
            (FouvryRadziwill.tau d ^ K * FouvryRadziwill.tau v.2 ^ K) := by
          refine Finset.sum_le_sum fun v hv => ?_
          obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
          have h1 : FouvryRadziwill.tau (d * v.1) ^ K ≤
              FouvryRadziwill.tau d ^ K * FouvryRadziwill.tau v.1 ^ K := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (FouvryRadziwill.tau_nonneg _)
              (FouvryRadziwill.tau_mul_le d v.1 hd1 (Finset.mem_Icc.mp hv1).1) K
          have h2 : FouvryRadziwill.tau (d * v.2) ^ K ≤
              FouvryRadziwill.tau d ^ K * FouvryRadziwill.tau v.2 ^ K := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (FouvryRadziwill.tau_nonneg _)
              (FouvryRadziwill.tau_mul_le d v.2 hd1 (Finset.mem_Icc.mp hv2).1) K
          exact mul_le_mul h1 h2 (htau_nn _) (mul_nonneg (htau_nn _) (htau_nn _))
      _ = FouvryRadziwill.tau d ^ (2 * K) *
            (∑ v ∈ Finset.Icc 1 ⌊(2 * N) / (d : ℝ)⌋₊, FouvryRadziwill.tau v ^ K) ^ 2 := by
          rw [Finset.sum_product, sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v₂ _ => ?_
          have hpow : FouvryRadziwill.tau d ^ (2 * K) =
              FouvryRadziwill.tau d ^ K * FouvryRadziwill.tau d ^ K := by rw [two_mul, pow_add]
          rw [hpow]; ring
      _ ≤ FouvryRadziwill.tau d ^ (2 * K) *
            (Ck * (2 * N / (d : ℝ)) * (Real.log (4 * N)) ^ (2 ^ K)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (FouvryRadziwill.tau_nonneg _) _)
          exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => htau_nn _) hinner 2
      _ = 4 * Ck ^ 2 * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ K) *
            (FouvryRadziwill.tau d ^ (2 * K) / (d : ℝ) ^ 2) := by
          have hlp : ((Real.log (4 * N)) ^ (2 ^ K)) ^ 2 = (Real.log (4 * N)) ^ (2 * 2 ^ K) := by
            rw [← pow_mul, mul_comm (2 ^ K) 2]
          rw [mul_pow, mul_pow, div_pow, hlp]; ring
  have hD_sqrt : Real.sqrt D ≤ D := (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
  have htail_bd := htail D (2 * N) hD1 (by linarith)
  have hlog_comb : (Real.log (4 * N)) ^ (2 * 2 ^ K) * (Real.log (4 * N)) ^ (2 ^ (2 * K) + 1) =
      (Real.log (4 * N)) ^ E := by
    rw [← pow_add]
    exact congrArg ((Real.log (4 * N)) ^ ·) (by dsimp [E]; omega)
  have hlogE : (Real.log (4 * N)) ^ E ≤ (2 : ℝ) ^ E * (Real.log (2 * x)) ^ E := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hlog4N_nn (comp_log_four_N_le hN hNM hx) E
  rw [hsum_eq]
  calc
    ∑ p ∈ S, FouvryRadziwill.tau p.1 ^ K * FouvryRadziwill.tau p.2 ^ K
      ≤ ∑ p ∈ Ds.biUnion T, FouvryRadziwill.tau p.1 ^ K * FouvryRadziwill.tau p.2 ^ K :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => mul_nonneg (htau_nn _) (htau_nn _)
    _ ≤ ∑ d ∈ Ds, ∑ p ∈ T d, FouvryRadziwill.tau p.1 ^ K * FouvryRadziwill.tau p.2 ^ K :=
        comp_sum_biUnion_le_nonneg Ds T _ fun _ _ _ _ => mul_nonneg (htau_nn _) (htau_nn _)
    _ ≤ ∑ d ∈ Ds, 4 * Ck ^ 2 * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ K) *
          (FouvryRadziwill.tau d ^ (2 * K) / (d : ℝ) ^ 2) := Finset.sum_le_sum hd_term
    _ = 4 * Ck ^ 2 * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ K) *
          ∑ d ∈ Ds, FouvryRadziwill.tau d ^ (2 * K) / (d : ℝ) ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ 4 * Ck ^ 2 * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ K) *
          (Ct * (Real.log (2 * (2 * N))) ^ (2 ^ (2 * K) + 1) / D) :=
        mul_le_mul_of_nonneg_left htail_bd (by positivity)
    _ = 4 * Ck ^ 2 * Ct * N ^ 2 *
          ((Real.log (4 * N)) ^ (2 * 2 ^ K) * (Real.log (4 * N)) ^ (2 ^ (2 * K) + 1)) / D := by
        have h4 : 2 * (2 * N) = 4 * N := by ring
        rw [h4]; ring
    _ = 4 * Ck ^ 2 * Ct * N ^ 2 * (Real.log (4 * N)) ^ E / D := by rw [hlog_comb]
    _ ≤ 4 * Ck ^ 2 * Ct * N ^ 2 * ((2 : ℝ) ^ E * (Real.log (2 * x)) ^ E) / D := by
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        exact mul_le_mul_of_nonneg_left hlogE (by positivity)
    _ ≤ 4 * Ck ^ 2 * Ct * N ^ 2 * ((2 : ℝ) ^ E * (Real.log (2 * x)) ^ E) / Real.sqrt D :=
        div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by linarith)) hD_sqrt
    _ = (4 * Ck ^ 2 * Ct * (2 : ℝ) ^ E) * N ^ 2 * (Real.log (2 * x)) ^ E / Real.sqrt D := by ring

lemma comp_sum_tau_bad_smooth (K : ℕ) :
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧ ∀ (M N x D : ℝ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → 1 ≤ D → D < N →
      ∑ n₁ ∈ FouvryRadziwill.dyadic2 N,
        ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ =>
            (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
            D < (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ)),
          FouvryRadziwill.tau n₁ ^ K * FouvryRadziwill.tau n₂ ^ K ≤
        C * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by
  obtain ⟨Ck, hCk, htau_k⟩ := FouvryRadziwill.sum_tau_pow_le K
  obtain ⟨Csm, Esm, hCsm, hsmooth⟩ := FouvryRadziwill.sum_smooth_tau_div_sqrt_le K
  obtain ⟨Call, hCall, hall⟩ := FouvryRadziwill.sum_tau_pow_div_sq_all (2 * K + Esm)
  refine ⟨4 * Ck ^ 2 * Csm * Call * (2 : ℝ) ^ (2 * 2 ^ K), 2 * 2 ^ K, by positivity,
    fun M N x D hN hNM hx hD1 hDN => ?_⟩
  let S : Finset (ℕ × ℕ) := ((FouvryRadziwill.dyadic2 N) ×ˢ (FouvryRadziwill.dyadic2 N)).filter
    (fun p : ℕ × ℕ => (FouvryRadziwill.nGcd p.1 p.2 : ℝ) ≤ D ∧ D < (FouvryRadziwill.nSmooth p.1 p.2 : ℝ))
  let Ds : Finset ℕ := Finset.Icc 1 ⌊2 * N⌋₊
  let D1s : ℕ → Finset ℕ := fun d =>
    (Finset.Icc 1 ⌊(2 * N) / (d : ℝ)⌋₊).filter
      (fun d₁ : ℕ => FouvryRadziwill.IsSmoothOver d d₁ ∧ D < (d₁ : ℝ))
  let T : ℕ → ℕ → Finset (ℕ × ℕ) := fun d d₁ =>
    (Finset.Icc 1 ⌊(2 * N) / ((d * d₁ : ℕ) : ℝ)⌋₊ ×ˢ Finset.Icc 1 ⌊(2 * N) / (d : ℝ)⌋₊).image
      (fun v => (d * d₁ * v.1, d * v.2))
  have hcov : S ⊆ Ds.biUnion (fun d => (D1s d).biUnion (fun d₁ => T d d₁)) := by
    intro p hp
    obtain ⟨hpP, _, hsm_gt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpP
    have h1pos : 1 ≤ p.1 := FouvryRadziwill.dyadic2_pos (by linarith) hp1
    have h2pos : 1 ≤ p.2 := FouvryRadziwill.dyadic2_pos (by linarith) hp2
    have h1le : p.1 ≤ ⌊2 * N⌋₊ := (Finset.mem_Ioc.mp hp1).2
    set d := FouvryRadziwill.nGcd p.1 p.2
    set d₁ := FouvryRadziwill.nSmooth p.1 p.2
    set ν₁' := FouvryRadziwill.nPrime1 p.1 p.2
    set ν₂ := FouvryRadziwill.nRed2 p.1 p.2
    have hd1 : 1 ≤ d := FouvryRadziwill.nGcd_pos h1pos
    have hd₁1 : 1 ≤ d₁ := FouvryRadziwill.nSmooth_pos h1pos
    have hν₁'1 : 1 ≤ ν₁' := FouvryRadziwill.nPrime1_pos h1pos
    have hν₂1 : 1 ≤ ν₂ := FouvryRadziwill.nRed2_pos h2pos
    have hp1_eq : p.1 = d * d₁ * ν₁' := FouvryRadziwill.n1_eq_decomp h1pos
    have hp2_eq : p.2 = d * ν₂ := FouvryRadziwill.n2_eq_decomp
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hdd1_pos : (0 : ℝ) < ((d * d₁ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd1 hd₁1
    have hp1R : (p.1 : ℝ) ≤ 2 * N := FouvryRadziwill.dyadic2_le (by linarith) hp1
    have hp2R : (p.2 : ℝ) ≤ 2 * N := FouvryRadziwill.dyadic2_le (by linarith) hp2
    have hd_le : d ≤ ⌊2 * N⌋₊ :=
      (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left p.1 p.2)).trans h1le
    have hd₁_le : d₁ ≤ ⌊(2 * N) / (d : ℝ)⌋₊ := by
      apply (Nat.le_floor_iff (by positivity)).mpr
      rw [le_div_iff₀ hd_pos]
      have hmul : d * d₁ ≤ p.1 := by rw [hp1_eq]; exact Nat.le_mul_of_pos_right _ hν₁'1
      have hmulR : ((d * d₁ : ℕ) : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hmul
      push_cast at hmulR; linarith
    have hν₁'_le : ν₁' ≤ ⌊(2 * N) / ((d * d₁ : ℕ) : ℝ)⌋₊ := by
      apply (Nat.le_floor_iff (by positivity)).mpr
      rw [le_div_iff₀ hdd1_pos]
      have hmulR : (((d * d₁) * ν₁' : ℕ) : ℝ) ≤ 2 * N := by rw [← hp1_eq]; exact hp1R
      push_cast at hmulR ⊢; linarith
    have hν₂_le : ν₂ ≤ ⌊(2 * N) / (d : ℝ)⌋₊ := by
      apply (Nat.le_floor_iff (by positivity)).mpr
      rw [le_div_iff₀ hd_pos]
      have hmulR : ((d * ν₂ : ℕ) : ℝ) ≤ 2 * N := by rw [← hp2_eq]; exact hp2R
      push_cast at hmulR; linarith
    have hsm : FouvryRadziwill.IsSmoothOver d d₁ :=
      fun q hq hqd => FouvryRadziwill.nSmooth_prime_dvd h1pos hq hqd
    refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd1, hd_le⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨d₁,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd₁1, hd₁_le⟩, hsm, hsm_gt⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨(ν₁', ν₂),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hν₁'1, hν₁'_le⟩,
        Finset.mem_Icc.mpr ⟨hν₂1, hν₂_le⟩⟩, Prod.ext hp1_eq.symm hp2_eq.symm⟩
  have hlog4N_nn : 0 ≤ Real.log (4 * N) := Real.log_nonneg (by linarith)
  have htau_nn : ∀ n : ℕ, 0 ≤ FouvryRadziwill.tau n ^ K :=
    fun n => pow_nonneg (FouvryRadziwill.tau_nonneg n) K
  have hsum_eq : ∑ n₁ ∈ FouvryRadziwill.dyadic2 N,
      ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ =>
          (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
          D < (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ)),
        FouvryRadziwill.tau n₁ ^ K * FouvryRadziwill.tau n₂ ^ K =
      ∑ p ∈ S, FouvryRadziwill.tau p.1 ^ K * FouvryRadziwill.tau p.2 ^ K := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun n₁ _ => by rw [Finset.sum_filter]; rfl
  have hinner_d1 : ∀ d ∈ Ds, ∀ d₁ ∈ D1s d,
      ∑ p ∈ T d d₁, FouvryRadziwill.tau p.1 ^ K * FouvryRadziwill.tau p.2 ^ K ≤
        (4 * Ck ^ 2 * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ K) / Real.sqrt D) *
          (FouvryRadziwill.tau d ^ (2 * K) / (d : ℝ) ^ 2) *
          (FouvryRadziwill.tau d₁ ^ K / Real.sqrt (d₁ : ℝ)) := by
    intro d hd d₁ hd₁
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_leN : (d : ℝ) ≤ 2 * N := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hd).2
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    obtain ⟨hd₁I, _, hd₁_gt⟩ := Finset.mem_filter.mp hd₁
    have hd₁1 : 1 ≤ d₁ := (Finset.mem_Icc.mp hd₁I).1
    have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast hd₁1
    have hd₁_le : (d₁ : ℝ) ≤ (2 * N) / (d : ℝ) :=
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hd₁I).2
    have hdd1_le : ((d * d₁ : ℕ) : ℝ) ≤ 2 * N := by
      push_cast; exact (le_div_iff₀ hd_pos).mp hd₁_le |> fun h => by linarith
    have hdd1_pos : (0 : ℝ) < ((d * d₁ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd1 hd₁1
    have h1_dd1 : 1 ≤ (2 * N) / ((d * d₁ : ℕ) : ℝ) := (one_le_div hdd1_pos).mpr hdd1_le
    have h1_d : 1 ≤ (2 * N) / (d : ℝ) := (one_le_div hd_pos).mpr hd_leN
    have hlog1 : Real.log (2 * ((2 * N) / ((d * d₁ : ℕ) : ℝ))) ≤ Real.log (4 * N) := by
      refine Real.log_le_log (by positivity) ?_
      have hge1 : (1 : ℝ) ≤ ((d * d₁ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd1 hd₁1
      have : (2 * N) / ((d * d₁ : ℕ) : ℝ) ≤ 2 * N := div_le_self (by linarith) hge1
      linarith
    have hlog2 : Real.log (2 * ((2 * N) / (d : ℝ))) ≤ Real.log (4 * N) := by
      refine Real.log_le_log (by positivity) ?_
      have hge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have : (2 * N) / (d : ℝ) ≤ 2 * N := div_le_self (by linarith) hge1
      linarith
    have hS1 : ∑ v ∈ Finset.Icc 1 ⌊(2 * N) / ((d * d₁ : ℕ) : ℝ)⌋₊, FouvryRadziwill.tau v ^ K ≤
        Ck * (2 * N / ((d * d₁ : ℕ) : ℝ)) * (Real.log (4 * N)) ^ (2 ^ K) :=
      (htau_k _ h1_dd1).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog1 _) (by positivity))
    have hS2 : ∑ v ∈ Finset.Icc 1 ⌊(2 * N) / (d : ℝ)⌋₊, FouvryRadziwill.tau v ^ K ≤
        Ck * (2 * N / (d : ℝ)) * (Real.log (4 * N)) ^ (2 ^ K) :=
      (htau_k _ h1_d).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog2 _) (by positivity))
    have hinv_d1 : (1 : ℝ) / (d₁ : ℝ) ≤ 1 / (Real.sqrt D * Real.sqrt (d₁ : ℝ)) := by
      have hden : Real.sqrt D * Real.sqrt (d₁ : ℝ) ≤ (d₁ : ℝ) := by
        calc Real.sqrt D * Real.sqrt (d₁ : ℝ)
            ≤ Real.sqrt (d₁ : ℝ) * Real.sqrt (d₁ : ℝ) :=
              mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hd₁_gt.le) (Real.sqrt_nonneg _)
          _ = (d₁ : ℝ) := Real.mul_self_sqrt hd₁_pos.le
      exact one_div_le_one_div_of_le (mul_pos (Real.sqrt_pos.mpr (by linarith))
        (Real.sqrt_pos.mpr hd₁_pos)) hden
    have htd_nn : 0 ≤ FouvryRadziwill.tau d ^ (2 * K) / (d : ℝ) ^ 2 :=
      div_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg d) (2 * K)) (sq_nonneg _)
    calc
      ∑ p ∈ T d d₁, FouvryRadziwill.tau p.1 ^ K * FouvryRadziwill.tau p.2 ^ K
        ≤ ∑ v ∈ Finset.Icc 1 ⌊(2 * N) / ((d * d₁ : ℕ) : ℝ)⌋₊ ×ˢ Finset.Icc 1 ⌊(2 * N) / (d : ℝ)⌋₊,
            FouvryRadziwill.tau (d * d₁ * v.1) ^ K * FouvryRadziwill.tau (d * v.2) ^ K :=
          Finset.sum_image_le_of_nonneg fun _ _ => mul_nonneg (htau_nn _) (htau_nn _)
      _ ≤ ∑ v ∈ Finset.Icc 1 ⌊(2 * N) / ((d * d₁ : ℕ) : ℝ)⌋₊ ×ˢ Finset.Icc 1 ⌊(2 * N) / (d : ℝ)⌋₊,
            (FouvryRadziwill.tau d ^ K * FouvryRadziwill.tau d₁ ^ K * FouvryRadziwill.tau v.1 ^ K) *
            (FouvryRadziwill.tau d ^ K * FouvryRadziwill.tau v.2 ^ K) := by
          refine Finset.sum_le_sum fun v hv => ?_
          obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
          have h1a : FouvryRadziwill.tau (d * d₁ * v.1) ≤
              FouvryRadziwill.tau d * FouvryRadziwill.tau d₁ * FouvryRadziwill.tau v.1 :=
            (FouvryRadziwill.tau_mul_le (d * d₁) v.1 (Nat.mul_pos hd1 hd₁1)
              (Finset.mem_Icc.mp hv1).1).trans
              (mul_le_mul_of_nonneg_right (FouvryRadziwill.tau_mul_le d d₁ hd1 hd₁1)
                (FouvryRadziwill.tau_nonneg _))
          have h1 : FouvryRadziwill.tau (d * d₁ * v.1) ^ K ≤
              FouvryRadziwill.tau d ^ K * FouvryRadziwill.tau d₁ ^ K * FouvryRadziwill.tau v.1 ^ K := by
            rw [← mul_pow, ← mul_pow]
            exact pow_le_pow_left₀ (FouvryRadziwill.tau_nonneg _) h1a K
          have h2 : FouvryRadziwill.tau (d * v.2) ^ K ≤
              FouvryRadziwill.tau d ^ K * FouvryRadziwill.tau v.2 ^ K := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (FouvryRadziwill.tau_nonneg _)
              (FouvryRadziwill.tau_mul_le d v.2 hd1 (Finset.mem_Icc.mp hv2).1) K
          exact mul_le_mul h1 h2 (htau_nn _)
            (mul_nonneg (mul_nonneg (htau_nn _) (htau_nn _)) (htau_nn _))
      _ = FouvryRadziwill.tau d ^ (2 * K) * FouvryRadziwill.tau d₁ ^ K *
            ((∑ v ∈ Finset.Icc 1 ⌊(2 * N) / ((d * d₁ : ℕ) : ℝ)⌋₊, FouvryRadziwill.tau v ^ K) *
             (∑ v ∈ Finset.Icc 1 ⌊(2 * N) / (d : ℝ)⌋₊, FouvryRadziwill.tau v ^ K)) := by
          rw [Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v₂ _ => ?_
          have hpow : FouvryRadziwill.tau d ^ (2 * K) =
              FouvryRadziwill.tau d ^ K * FouvryRadziwill.tau d ^ K := by rw [two_mul, pow_add]
          rw [hpow]; ring
      _ ≤ FouvryRadziwill.tau d ^ (2 * K) * FouvryRadziwill.tau d₁ ^ K *
            ((Ck * (2 * N / ((d * d₁ : ℕ) : ℝ)) * (Real.log (4 * N)) ^ (2 ^ K)) *
             (Ck * (2 * N / (d : ℝ)) * (Real.log (4 * N)) ^ (2 ^ K))) := by
          have hprod := mul_le_mul hS1 hS2 (Finset.sum_nonneg fun _ _ => htau_nn _) (by positivity)
          exact mul_le_mul_of_nonneg_left hprod
            (mul_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg d) (2 * K)) (htau_nn d₁))
      _ = 4 * Ck ^ 2 * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ K) *
            (FouvryRadziwill.tau d ^ (2 * K) / (d : ℝ) ^ 2) * FouvryRadziwill.tau d₁ ^ K *
            (1 / (d₁ : ℝ)) := by
          have hlp : (Real.log (4 * N)) ^ (2 ^ K) * (Real.log (4 * N)) ^ (2 ^ K) =
              (Real.log (4 * N)) ^ (2 * 2 ^ K) := by rw [← pow_add, two_mul]
          rw [← hlp, Nat.cast_mul]
          field_simp [hd_pos.ne', hd₁_pos.ne']
          ring
      _ ≤ 4 * Ck ^ 2 * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ K) *
            (FouvryRadziwill.tau d ^ (2 * K) / (d : ℝ) ^ 2) * FouvryRadziwill.tau d₁ ^ K *
            (1 / (Real.sqrt D * Real.sqrt (d₁ : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv_d1
            (mul_nonneg (mul_nonneg (by positivity) htd_nn) (htau_nn d₁))
      _ = (4 * Ck ^ 2 * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ K) / Real.sqrt D) *
            (FouvryRadziwill.tau d ^ (2 * K) / (d : ℝ) ^ 2) *
            (FouvryRadziwill.tau d₁ ^ K / Real.sqrt (d₁ : ℝ)) := by ring
  have hd_step : ∀ d ∈ Ds,
      ∑ d₁ ∈ D1s d, ∑ p ∈ T d d₁, FouvryRadziwill.tau p.1 ^ K * FouvryRadziwill.tau p.2 ^ K ≤
        (4 * Ck ^ 2 * Csm * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ K) / Real.sqrt D) *
          (FouvryRadziwill.tau d ^ (2 * K + Esm) / (d : ℝ) ^ 2) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have htd_nn : 0 ≤ FouvryRadziwill.tau d ^ (2 * K) / (d : ℝ) ^ 2 :=
      div_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg d) (2 * K)) (sq_nonneg _)
    have hpref_nn : 0 ≤ (4 * Ck ^ 2 * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ K) / Real.sqrt D) *
        (FouvryRadziwill.tau d ^ (2 * K) / (d : ℝ) ^ 2) := mul_nonneg (by positivity) htd_nn
    have hsub_d1 : D1s d ⊆ (Finset.Icc 1 ⌊2 * N⌋₊).filter (fun d₁ => FouvryRadziwill.IsSmoothOver d d₁) := by
      intro d₁ hd₁
      obtain ⟨hd₁I, hsm, _⟩ := Finset.mem_filter.mp hd₁
      have hd₁_le : d₁ ≤ ⌊2 * N⌋₊ := by
        have h1 : (d₁ : ℝ) ≤ (2 * N) / (d : ℝ) :=
          (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hd₁I).2
        have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        have h2 : (2 * N) / (d : ℝ) ≤ 2 * N := div_le_self (by linarith) hd1R
        exact (Nat.le_floor_iff (by linarith)).mpr (h1.trans h2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd₁I).1, hd₁_le⟩, hsm⟩
    calc
      ∑ d₁ ∈ D1s d, ∑ p ∈ T d d₁, FouvryRadziwill.tau p.1 ^ K * FouvryRadziwill.tau p.2 ^ K
        ≤ ∑ d₁ ∈ D1s d,
            (4 * Ck ^ 2 * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ K) / Real.sqrt D) *
              (FouvryRadziwill.tau d ^ (2 * K) / (d : ℝ) ^ 2) *
              (FouvryRadziwill.tau d₁ ^ K / Real.sqrt (d₁ : ℝ)) :=
          Finset.sum_le_sum fun d₁ hd₁ => hinner_d1 d hd d₁ hd₁
      _ = (4 * Ck ^ 2 * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ K) / Real.sqrt D) *
            (FouvryRadziwill.tau d ^ (2 * K) / (d : ℝ) ^ 2) *
            ∑ d₁ ∈ D1s d, FouvryRadziwill.tau d₁ ^ K / Real.sqrt (d₁ : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (4 * Ck ^ 2 * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ K) / Real.sqrt D) *
            (FouvryRadziwill.tau d ^ (2 * K) / (d : ℝ) ^ 2) *
            ∑ d₁ ∈ (Finset.Icc 1 ⌊2 * N⌋₊).filter (fun d₁ => FouvryRadziwill.IsSmoothOver d d₁),
              FouvryRadziwill.tau d₁ ^ K / Real.sqrt (d₁ : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_d1 fun _ _ _ =>
              div_nonneg (htau_nn _) (Real.sqrt_nonneg _)) hpref_nn
      _ ≤ (4 * Ck ^ 2 * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ K) / Real.sqrt D) *
            (FouvryRadziwill.tau d ^ (2 * K) / (d : ℝ) ^ 2) * (Csm * FouvryRadziwill.tau d ^ Esm) :=
          mul_le_mul_of_nonneg_left (hsmooth d ⌊2 * N⌋₊ hd1) hpref_nn
      _ = (4 * Ck ^ 2 * Csm * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ K) / Real.sqrt D) *
            (FouvryRadziwill.tau d ^ (2 * K + Esm) / (d : ℝ) ^ 2) := by rw [pow_add]; ring
  have hlog2k : (Real.log (4 * N)) ^ (2 * 2 ^ K) ≤
      (2 : ℝ) ^ (2 * 2 ^ K) * (Real.log (2 * x)) ^ (2 * 2 ^ K) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hlog4N_nn (comp_log_four_N_le hN hNM hx) _
  rw [hsum_eq]
  calc
    ∑ p ∈ S, FouvryRadziwill.tau p.1 ^ K * FouvryRadziwill.tau p.2 ^ K
      ≤ ∑ p ∈ Ds.biUnion (fun d => (D1s d).biUnion (fun d₁ => T d d₁)),
          FouvryRadziwill.tau p.1 ^ K * FouvryRadziwill.tau p.2 ^ K :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => mul_nonneg (htau_nn _) (htau_nn _)
    _ ≤ ∑ d ∈ Ds, ∑ p ∈ (D1s d).biUnion (fun d₁ => T d d₁),
          FouvryRadziwill.tau p.1 ^ K * FouvryRadziwill.tau p.2 ^ K :=
        comp_sum_biUnion_le_nonneg Ds _ _ fun _ _ _ _ => mul_nonneg (htau_nn _) (htau_nn _)
    _ ≤ ∑ d ∈ Ds, ∑ d₁ ∈ D1s d, ∑ p ∈ T d d₁,
          FouvryRadziwill.tau p.1 ^ K * FouvryRadziwill.tau p.2 ^ K :=
        Finset.sum_le_sum fun d _ =>
          comp_sum_biUnion_le_nonneg (D1s d) _ _ fun _ _ _ _ => mul_nonneg (htau_nn _) (htau_nn _)
    _ ≤ ∑ d ∈ Ds, (4 * Ck ^ 2 * Csm * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ K) / Real.sqrt D) *
          (FouvryRadziwill.tau d ^ (2 * K + Esm) / (d : ℝ) ^ 2) := Finset.sum_le_sum hd_step
    _ = (4 * Ck ^ 2 * Csm * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ K) / Real.sqrt D) *
          ∑ d ∈ Ds, FouvryRadziwill.tau d ^ (2 * K + Esm) / (d : ℝ) ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ (4 * Ck ^ 2 * Csm * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ K) / Real.sqrt D) * Call :=
        mul_le_mul_of_nonneg_left (hall ⌊2 * N⌋₊) (by positivity)
    _ ≤ (4 * Ck ^ 2 * Csm * N ^ 2 *
          ((2 : ℝ) ^ (2 * 2 ^ K) * (Real.log (2 * x)) ^ (2 * 2 ^ K)) / Real.sqrt D) * Call := by
        refine mul_le_mul_of_nonneg_right ?_ hCall.le
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg D)
        exact mul_le_mul_of_nonneg_left hlog2k (by positivity)
    _ = (4 * Ck ^ 2 * Csm * Call * (2 : ℝ) ^ (2 * 2 ^ K)) *
          N ^ 2 * (Real.log (2 * x)) ^ (2 * 2 ^ K) / Real.sqrt D := by ring

lemma sum_inv_lcm_compSet_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℝ) (a : ℤ), 1 ≤ Q →
      ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
        (1 : ℝ) / ((Nat.lcm q₁ q₂ : ℕ) : ℝ) ≤ C * (Real.log (4 * Q)) ^ 2 := by
  obtain ⟨C0, hC0, hdiv⟩ := FouvryRadziwill.sum_tau_pow_div_le 0
  refine ⟨16 * C0, by positivity, fun Q a hQ => ?_⟩
  let f : ℕ × ℕ → ℕ × ℕ × ℕ := fun p =>
    (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)
  let K : ℕ → Finset ℕ := fun δ =>
    (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun k : ℕ => ⌊Q⌋₊ ≤ δ * k ∧ δ * k ≤ ⌊2 * Q⌋₊)
  let T : Finset (ℕ × ℕ × ℕ) :=
    (Finset.Icc 1 ⌊2 * Q⌋₊).biUnion (fun δ => (K δ ×ˢ K δ).image (fun v => (δ, v.1, v.2)))
  have hinj : Set.InjOn f ((compSet Q a ×ˢ compSet Q a : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro p₁ _ p₂ _ heq
    have h1 : (f p₁).1 * (f p₁).2.1 = p₁.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁.1 p₁.2)
    have h2 : (f p₁).1 * (f p₁).2.2 = p₁.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁.1 p₁.2)
    have h3 : (f p₂).1 * (f p₂).2.1 = p₂.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p₂.1 p₂.2)
    have h4 : (f p₂).1 * (f p₂).2.2 = p₂.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p₂.1 p₂.2)
    rw [heq] at h1 h2
    exact Prod.ext (h1.symm.trans h3) (h2.symm.trans h4)
  have hsub : (compSet Q a ×ˢ compSet Q a).image f ⊆ T := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have h1 := compSet_mem_props hQ hp1
    have h2 := compSet_mem_props hQ hp2
    set δ := Nat.gcd p.1 p.2
    have hδ1 : 1 ≤ δ := Nat.gcd_pos_of_pos_left p.2 h1.1
    have hδ_le : δ ≤ ⌊2 * Q⌋₊ :=
      (Nat.le_of_dvd h1.1 (Nat.gcd_dvd_left p.1 p.2)).trans h1.2.2.2.1
    have hk1_eq : δ * (p.1 / δ) = p.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)
    have hk2_eq : δ * (p.2 / δ) = p.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)
    have hk1_mem : p.1 / δ ∈ K δ := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1.1 (Nat.gcd_dvd_left p.1 p.2)) hδ1,
        (Nat.div_le_self p.1 δ).trans h1.2.2.2.1⟩, by rw [hk1_eq]; exact ⟨h1.2.2.1, h1.2.2.2.1⟩⟩
    have hk2_mem : p.2 / δ ∈ K δ := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h2.1 (Nat.gcd_dvd_right p.1 p.2)) hδ1,
        (Nat.div_le_self p.2 δ).trans h2.2.2.2.1⟩, by rw [hk2_eq]; exact ⟨h2.2.2.1, h2.2.2.2.1⟩⟩
    exact Finset.mem_biUnion.mpr ⟨δ, Finset.mem_Icc.mpr ⟨hδ1, hδ_le⟩,
      Finset.mem_image.mpr ⟨(p.1 / δ, p.2 / δ), Finset.mem_product.mpr ⟨hk1_mem, hk2_mem⟩, rfl⟩⟩
  let g : ℕ × ℕ × ℕ → ℝ := fun t => (1 : ℝ) / ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ)
  have hsum_img : ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, (1 : ℝ) / ((Nat.lcm q₁ q₂ : ℕ) : ℝ) =
      ∑ t ∈ (compSet Q a ×ˢ compSet Q a).image f, g t := by
    rw [← Finset.sum_product', Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h1 := (compSet_mem_props hQ (Finset.mem_product.mp hp).1).1
    have hδ : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 h1
    have hlcm : Nat.lcm p.1 p.2 = Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) * (p.2 / Nat.gcd p.1 p.2) := by
      apply Nat.eq_of_mul_eq_mul_left hδ
      have h1' : Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) = p.1 :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)
      have h2' : Nat.gcd p.1 p.2 * (p.2 / Nat.gcd p.1 p.2) = p.2 :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)
      calc Nat.gcd p.1 p.2 * Nat.lcm p.1 p.2 = p.1 * p.2 := Nat.gcd_mul_lcm p.1 p.2
        _ = (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2)) *
            (Nat.gcd p.1 p.2 * (p.2 / Nat.gcd p.1 p.2)) := by rw [h1', h2']
        _ = Nat.gcd p.1 p.2 * (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) *
            (p.2 / Nat.gcd p.1 p.2)) := by ring
    dsimp [g, f]; rw [hlcm]
  have hT_bd : ∑ t ∈ T, g t ≤ 16 * ∑ δ ∈ Finset.Icc 1 ⌊2 * Q⌋₊, (1 : ℝ) / (δ : ℝ) := by
    calc
      ∑ t ∈ T, g t
        ≤ ∑ δ ∈ Finset.Icc 1 ⌊2 * Q⌋₊,
            ∑ t ∈ (K δ ×ˢ K δ).image (fun v => (δ, v.1, v.2)), g t :=
          comp_sum_biUnion_le_nonneg _ _ _ fun _ _ _ _ => by dsimp [g]; positivity
      _ ≤ ∑ δ ∈ Finset.Icc 1 ⌊2 * Q⌋₊, ∑ v ∈ K δ ×ˢ K δ, g (δ, v.1, v.2) :=
          Finset.sum_le_sum fun δ _ =>
            Finset.sum_image_le_of_nonneg fun _ _ => by dsimp [g]; positivity
      _ = ∑ δ ∈ Finset.Icc 1 ⌊2 * Q⌋₊,
            ((1 : ℝ) / (δ : ℝ)) * (∑ k ∈ K δ, (1 : ℝ) / (k : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl fun δ _ => ?_
          rw [Finset.sum_product, sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₂ _ => ?_
          dsimp [g]
          push_cast
          ring
      _ ≤ ∑ δ ∈ Finset.Icc 1 ⌊2 * Q⌋₊, ((1 : ℝ) / (δ : ℝ)) * (4 : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun δ hδ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
            (sum_inv_k_filter_le_four hQ (Finset.mem_Icc.mp hδ).1) 2
      _ = 16 * ∑ δ ∈ Finset.Icc 1 ⌊2 * Q⌋₊, (1 : ℝ) / (δ : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun δ _ => by ring
  have hharm : ∑ δ ∈ Finset.Icc 1 ⌊2 * Q⌋₊, (1 : ℝ) / (δ : ℝ) ≤ C0 * (Real.log (4 * Q)) ^ 2 := by
    have h0 := hdiv (2 * Q) (by linarith)
    simpa [pow_zero, show 2 * (2 * Q) = 4 * Q by ring] using h0
  rw [hsum_img]
  calc
    ∑ t ∈ (compSet Q a ×ˢ compSet Q a).image f, g t
      ≤ ∑ t ∈ T, g t := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by dsimp [g]; positivity
    _ ≤ 16 * ∑ δ ∈ Finset.Icc 1 ⌊2 * Q⌋₊, (1 : ℝ) / (δ : ℝ) := hT_bd
    _ ≤ 16 * (C0 * (Real.log (4 * Q)) ^ 2) := mul_le_mul_of_nonneg_left hharm (by norm_num)
    _ = (16 * C0) * (Real.log (4 * Q)) ^ 2 := by ring

/-! ### Good/Bad Split of `compDispW` and `compDispWMT` -/

abbrev isGoodCompQuad (D : ℝ) (q₁ q₂ n₁ n₂ : ℕ) : Prop :=
  (qGcd q₁ q₂ : ℝ) ≤ D ∧
  (qSmooth1 q₁ q₂ : ℝ) ≤ D ∧
  (qSmooth2 q₁ q₂ : ℝ) ≤ D ∧
  (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
  (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D

noncomputable def compDispWGood (r : ℕ) (M N Q D : ℝ) (a : ℤ) (c β : ℕ → ℂ) : ℂ :=
  ∑ q₁ ∈ compSet Q a,
    ∑ q₂ ∈ (compSet Q a).filter (fun q₂ : ℕ =>
        (qGcd q₁ q₂ : ℝ) ≤ D ∧ (qSmooth1 q₁ q₂ : ℝ) ≤ D ∧ (qSmooth2 q₁ q₂ : ℝ) ≤ D),
      (c q₁ * starRingEnd ℂ (c q₂)) *
      ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
        ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ =>
            Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
            (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
            (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
          β n₁ * starRingEnd ℂ (β n₂) *
          ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
              (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
            (FouvryRadziwill.psiBump r ((m : ℝ) / M) : ℂ)

noncomputable def compDispWBad (r : ℕ) (M N Q D : ℝ) (a : ℤ) (c β : ℕ → ℂ) : ℂ :=
  ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
    (c q₁ * starRingEnd ℂ (c q₂)) *
    ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
      ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter
          (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
        if ¬ isGoodCompQuad D q₁ q₂ n₁ n₂ then
          β n₁ * starRingEnd ℂ (β n₂) *
          ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
              (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
            (FouvryRadziwill.psiBump r ((m : ℝ) / M) : ℂ)
        else 0

noncomputable def compDispWMTGood (M N Q D : ℝ) (a : ℤ) (c β : ℕ → ℂ) : ℂ :=
  ∑ q₁ ∈ compSet Q a,
    ∑ q₂ ∈ (compSet Q a).filter (fun q₂ : ℕ =>
        (qGcd q₁ q₂ : ℝ) ≤ D ∧ (qSmooth1 q₁ q₂ : ℝ) ≤ D ∧ (qSmooth2 q₁ q₂ : ℝ) ≤ D),
      (c q₁ * starRingEnd ℂ (c q₂)) *
        (((3 : ℂ) / 2) * ((M : ℂ) / ((Nat.lcm q₁ q₂ : ℕ) : ℂ))) *
      ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
        ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ =>
            Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
            (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
            (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
          β n₁ * starRingEnd ℂ (β n₂)

noncomputable def compDispWMTBad (M N Q D : ℝ) (a : ℤ) (c β : ℕ → ℂ) : ℂ :=
  ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
    (c q₁ * starRingEnd ℂ (c q₂)) *
      (((3 : ℂ) / 2) * ((M : ℂ) / ((Nat.lcm q₁ q₂ : ℕ) : ℂ))) *
    ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
      ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter
          (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
        if ¬ isGoodCompQuad D q₁ q₂ n₁ n₂ then β n₁ * starRingEnd ℂ (β n₂) else 0

private lemma split_good_bad_comp (D : ℝ) (P S : Finset ℕ) (w : ℕ → ℕ → ℂ)
    (F : ℕ → ℕ → ℕ → ℕ → ℂ) :
    ∑ q₁ ∈ P, ∑ q₂ ∈ P, w q₁ q₂ *
      ∑ n₁ ∈ S.filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
        ∑ n₂ ∈ S.filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
          F q₁ q₂ n₁ n₂ =
    (∑ q₁ ∈ P, ∑ q₂ ∈ P.filter (fun q₂ : ℕ =>
        (qGcd q₁ q₂ : ℝ) ≤ D ∧ (qSmooth1 q₁ q₂ : ℝ) ≤ D ∧ (qSmooth2 q₁ q₂ : ℝ) ≤ D),
      w q₁ q₂ *
      ∑ n₁ ∈ S.filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
        ∑ n₂ ∈ S.filter (fun n₂ : ℕ =>
            Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
            (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
            (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
          F q₁ q₂ n₁ n₂) +
    (∑ q₁ ∈ P, ∑ q₂ ∈ P, w q₁ q₂ *
      ∑ n₁ ∈ S.filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
        ∑ n₂ ∈ S.filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
          if ¬ isGoodCompQuad D q₁ q₂ n₁ n₂ then F q₁ q₂ n₁ n₂ else 0) := by
  have hgood :
      ∑ q₁ ∈ P, ∑ q₂ ∈ P.filter (fun q₂ : ℕ =>
          (qGcd q₁ q₂ : ℝ) ≤ D ∧ (qSmooth1 q₁ q₂ : ℝ) ≤ D ∧ (qSmooth2 q₁ q₂ : ℝ) ≤ D),
        w q₁ q₂ *
        ∑ n₁ ∈ S.filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ S.filter (fun n₂ : ℕ =>
              Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
              (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
              (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
            F q₁ q₂ n₁ n₂ =
      ∑ q₁ ∈ P, ∑ q₂ ∈ P, w q₁ q₂ *
        ∑ n₁ ∈ S.filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ S.filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            if isGoodCompQuad D q₁ q₂ n₁ n₂ then F q₁ q₂ n₁ n₂ else 0 := by
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    by_cases hq : (qGcd q₁ q₂ : ℝ) ≤ D ∧ (qSmooth1 q₁ q₂ : ℝ) ≤ D ∧ (qSmooth2 q₁ q₂ : ℝ) ≤ D
    · rw [ite_eq_left_iff.mpr (fun h => absurd hq h)]
      congr 1
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      have hf2 : S.filter (fun n₂ : ℕ =>
            Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
            (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
            (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D) =
          (S.filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂)).filter
            (fun n₂ : ℕ => isGoodCompQuad D q₁ q₂ n₁ n₂) := by
        ext n₂; simp only [Finset.mem_filter, isGoodCompQuad]; tauto
      rw [hf2, Finset.sum_filter]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hq)]
      symm
      have h0 : ∑ n₁ ∈ S.filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ S.filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            (if isGoodCompQuad D q₁ q₂ n₁ n₂ then F q₁ q₂ n₁ n₂ else 0) = 0 := by
        refine Finset.sum_eq_zero fun n₁ _ => Finset.sum_eq_zero fun n₂ _ => ?_
        exact ite_eq_right_iff.mpr fun hg => absurd ⟨hg.1, hg.2.1, hg.2.2.1⟩ hq
      rw [h0, mul_zero]
  rw [hgood, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q₂ _ => ?_
  rw [← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n₁ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n₂ _ => ?_
  by_cases hg : isGoodCompQuad D q₁ q₂ n₁ n₂ <;> simp [hg]

lemma compDispW_eq_good_add_bad (r : ℕ) {M N Q D : ℝ} (hQ : 1 ≤ Q) (a : ℤ) (c β : ℕ → ℂ) :
    compDispW r M N Q a c β = compDispWGood r M N Q D a c β + compDispWBad r M N Q D a c β := by
  rw [compDispW_eq_expanded r hQ]
  exact split_good_bad_comp D (compSet Q a) (FouvryRadziwill.dyadic2 N) _ _

lemma compDispWMT_eq_good_add_bad (M N Q D : ℝ) (a : ℤ) (c β : ℕ → ℂ) :
    compDispWMT M N Q a c β = compDispWMTGood M N Q D a c β + compDispWMTBad M N Q D a c β :=
  split_good_bad_comp D (compSet Q a) (FouvryRadziwill.dyadic2 N) _ _

lemma ite_not_good_comp_le {D x : ℝ} {q₁ q₂ n₁ n₂ : ℕ} (hx : 0 ≤ x) :
    (if ¬ isGoodCompQuad D q₁ q₂ n₁ n₂ then x else 0) ≤
    (if D < (Nat.gcd n₁ n₂ : ℝ) then x else 0) +
    (if (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
        D < (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) then x else 0) +
    (if D < (qGcd q₁ q₂ : ℝ) then x else 0) +
    (if (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth1 q₁ q₂ : ℝ) then x else 0) +
    (if (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth2 q₁ q₂ : ℝ) then x else 0) := by
  have hnn : ∀ (P : Prop) [Decidable P], 0 ≤ (if P then x else 0) := fun P _ => by
    split_ifs <;> linarith
  by_cases hg : isGoodCompQuad D q₁ q₂ n₁ n₂
  · rw [ite_eq_right_iff.mpr (fun h => absurd hg h)]
    have h1 := hnn (D < (Nat.gcd n₁ n₂ : ℝ))
    have h2 := hnn ((Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
      D < (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ))
    have h3 := hnn (D < (qGcd q₁ q₂ : ℝ))
    have h4 := hnn ((qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth1 q₁ q₂ : ℝ))
    have h5 := hnn ((qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth2 q₁ q₂ : ℝ))
    linarith
  · rw [ite_eq_left_iff.mpr (fun h => absurd hg h)]
    have h1 := hnn (D < (Nat.gcd n₁ n₂ : ℝ))
    have h2 := hnn ((Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
      D < (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ))
    have h3 := hnn (D < (qGcd q₁ q₂ : ℝ))
    have h4 := hnn ((qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth1 q₁ q₂ : ℝ))
    have h5 := hnn ((qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth2 q₁ q₂ : ℝ))
    by_cases c1 : D < (Nat.gcd n₁ n₂ : ℝ)
    · simp only [c1, ite_true]; linarith
    · push Not at c1
      by_cases c2 : D < (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ)
      · have h12 : (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
            D < (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) := ⟨c1, c2⟩
        have heq : (if (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
            D < (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ)
            then x else 0) = x := ite_eq_left_iff.mpr fun h => absurd h12 h
        rw [heq]; linarith
      · push Not at c2
        by_cases c3 : D < (qGcd q₁ q₂ : ℝ)
        · have heq : (if D < (qGcd q₁ q₂ : ℝ) then x else 0) = x :=
            ite_eq_left_iff.mpr fun h => absurd c3 h
          rw [heq]; linarith
        · push Not at c3
          by_cases c4 : D < (qSmooth1 q₁ q₂ : ℝ)
          · have h34 : (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth1 q₁ q₂ : ℝ) := ⟨c3, c4⟩
            have heq : (if (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth1 q₁ q₂ : ℝ) then x else 0) = x :=
              ite_eq_left_iff.mpr fun h => absurd h34 h
            rw [heq]; linarith
          · push Not at c4
            by_cases c5 : D < (qSmooth2 q₁ q₂ : ℝ)
            · have h35 : (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth2 q₁ q₂ : ℝ) := ⟨c3, c5⟩
              have heq : (if (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth2 q₁ q₂ : ℝ) then x else 0) = x :=
                ite_eq_left_iff.mpr fun h => absurd h35 h
              rw [heq]; linarith
            · push Not at c5
              exact absurd ⟨c3, c4, c5, c1, c2⟩ hg

/-! ### Bounds on the 5 Bad Tails of `compDispWMTBad` -/

private lemma sum_WMTBad_n_pred {M N Q : ℝ} {a : ℤ} {β : ℕ → ℂ} {k : ℕ}
    (hM : 0 ≤ M) (hβ : ∀ n ∈ FouvryRadziwill.dyadic2 N, ‖β n‖ ≤ FouvryRadziwill.tau n ^ k)
    (P : ℕ → ℕ → Prop) [∀ n₁ n₂, Decidable (P n₁ n₂)] :
    ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
      ((3 / 2) * (M / ((Nat.lcm q₁ q₂ : ℕ) : ℝ))) *
      ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
        ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter
            (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
          (if P n₁ n₂ then ‖β n₁‖ * ‖β n₂‖ else 0) ≤
      (3 / 2) * M *
        (∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, (1 : ℝ) / ((Nat.lcm q₁ q₂ : ℕ) : ℝ)) *
        ∑ n₁ ∈ FouvryRadziwill.dyadic2 N,
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
            FouvryRadziwill.tau n₁ ^ k * FouvryRadziwill.tau n₂ ^ k := by
  set S : ℝ := ∑ n₁ ∈ FouvryRadziwill.dyadic2 N,
    ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
      FouvryRadziwill.tau n₁ ^ k * FouvryRadziwill.tau n₂ ^ k
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) k)
      (pow_nonneg (FouvryRadziwill.tau_nonneg _) k)
  calc
    _ ≤ ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
          ((3 / 2) * (M / ((Nat.lcm q₁ q₂ : ℕ) : ℝ))) * S := by
        refine Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc
          ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
              ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter
                  (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
                (if P n₁ n₂ then ‖β n₁‖ * ‖β n₂‖ else 0)
            ≤ ∑ n₁ ∈ FouvryRadziwill.dyadic2 N, ∑ n₂ ∈ FouvryRadziwill.dyadic2 N,
                (if P n₁ n₂ then ‖β n₁‖ * ‖β n₂‖ else 0) := by
              refine (Finset.sum_le_sum fun n₁ _ =>
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
                  split_ifs <;> positivity).trans ?_
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
          _ ≤ ∑ n₁ ∈ FouvryRadziwill.dyadic2 N, ∑ n₂ ∈ FouvryRadziwill.dyadic2 N,
                (if P n₁ n₂ then FouvryRadziwill.tau n₁ ^ k * FouvryRadziwill.tau n₂ ^ k else 0) := by
              refine Finset.sum_le_sum fun n₁ hn₁ => Finset.sum_le_sum fun n₂ hn₂ => ?_
              split_ifs
              · exact mul_le_mul (hβ n₁ hn₁) (hβ n₂ hn₂) (norm_nonneg _)
                  (pow_nonneg (FouvryRadziwill.tau_nonneg _) k)
              · exact le_rfl
          _ = S := by
              dsimp [S]
              refine Finset.sum_congr rfl fun n₁ _ => (Finset.sum_filter _ _).symm
    _ = (3 / 2) * M *
          (∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, (1 : ℝ) / ((Nat.lcm q₁ q₂ : ℕ) : ℝ)) * S := by
        symm
        rw [Finset.mul_sum (compSet Q a), Finset.sum_mul]
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [Finset.mul_sum (compSet Q a), Finset.sum_mul]
        refine Finset.sum_congr rfl fun q₂ _ => by ring

private lemma sum_WMTBad_qGcd (k : ℕ) (hk : 1 ≤ k) :
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧ ∀ (M N x Q D : ℝ) (a : ℤ) (β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → 1 ≤ Q → Q ≤ M →
      1 ≤ D → D ^ (10 : ℕ) < N → D ^ (3 : ℕ) < Q →
      (∀ n ∈ FouvryRadziwill.dyadic2 N, ‖β n‖ ≤ FouvryRadziwill.tau n ^ k) →
      ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
        ((3 / 2) * (M / ((Nat.lcm q₁ q₂ : ℕ) : ℝ))) *
        ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter
              (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            (if D < (qGcd q₁ q₂ : ℝ) then ‖β n₁‖ * ‖β n₂‖ else 0) ≤
        C * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by
  obtain ⟨Cs, κs, Bs, hCs, hsmall⟩ := comp_sum_n_pair_mod_eq_small_delta k k hk
  obtain ⟨Cl, κl, hCl, hlarge⟩ := comp_sum_n_pair_mod_eq_large_delta k k hk
  obtain ⟨Ct, hCt, htail⟩ := FouvryRadziwill.sum_tau_pow_div_sq_tail Bs
  obtain ⟨Ch, hCh, hharm⟩ := FouvryRadziwill.sum_tau_pow_div_le 0
  let κ : ℕ := max (κs + 2 ^ Bs + 1) (κl + 2)
  let C : ℝ := 24 * (Cs * Ct + Cl * Ch) * (2 : ℝ) ^ κ
  refine ⟨C, κ, by positivity, fun M N x Q D a β hN hNM hx hQ hQM hD1 hDN10 hDQ3 hβ => ?_⟩
  have hM0 : 0 ≤ M := by linarith
  have hL1 : 1 ≤ Real.log (2 * x) := comp_one_le_log_two_x hN hNM hx
  have hL0 : 0 ≤ Real.log (2 * x) := by linarith
  have hlog4N : Real.log (4 * N) ≤ 2 * Real.log (2 * x) := comp_log_four_N_le hN hNM hx
  have hlog4Q : Real.log (4 * Q) ≤ 2 * Real.log (2 * x) := comp_log_four_Q_le hN hNM hx hQ hQM
  have hlog4N_nn : 0 ≤ Real.log (4 * N) := Real.log_nonneg (by linarith)
  have hlog4Q_nn : 0 ≤ Real.log (4 * Q) := Real.log_nonneg (by linarith)
  have hDQ : D ≤ 2 * Q := by
    have h1 : D ≤ D ^ (3 : ℕ) := by
      have hpow : D ^ (3 : ℕ) = D * D * D := by ring
      nlinarith
    linarith
  have hD_sqrt : Real.sqrt D ≤ D := (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
  let S_n : ℕ → ℝ := fun δ =>
    ∑ n₁ ∈ FouvryRadziwill.dyadic2 N,
      ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ => n₁ % δ = n₂ % δ),
        FouvryRadziwill.tau n₁ ^ k * FouvryRadziwill.tau n₂ ^ k
  have hSn_nn : ∀ δ, 0 ≤ S_n δ := fun _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) k)
      (pow_nonneg (FouvryRadziwill.tau_nonneg _) k)
  let f : ℕ × ℕ → ℕ × ℕ × ℕ := fun p => (qGcd p.1 p.2, p.1 / qGcd p.1 p.2, p.2 / qGcd p.1 p.2)
  let K : ℕ → Finset ℕ := fun δ =>
    (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun k : ℕ => ⌊Q⌋₊ ≤ δ * k ∧ δ * k ≤ ⌊2 * Q⌋₊)
  let Ds : Finset ℕ := (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun δ : ℕ => D < (δ : ℝ))
  let T : Finset (ℕ × ℕ × ℕ) :=
    Ds.biUnion (fun δ => (K δ ×ˢ K δ).image (fun v => (δ, v.1, v.2)))
  let g : ℕ × ℕ × ℕ → ℝ := fun t => ((1 : ℝ) / ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ)) * S_n t.1
  have hg_nn : ∀ t, 0 ≤ g t := fun t => mul_nonneg (by positivity) (hSn_nn t.1)
  have hstep1 :
      ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
        ((3 / 2) * (M / ((Nat.lcm q₁ q₂ : ℕ) : ℝ))) *
        ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter
              (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            (if D < (qGcd q₁ q₂ : ℝ) then ‖β n₁‖ * ‖β n₂‖ else 0) ≤
      (3 / 2) * M * ∑ p ∈ (compSet Q a ×ˢ compSet Q a).filter (fun p => D < (qGcd p.1 p.2 : ℝ)),
        ((1 : ℝ) / ((Nat.lcm p.1 p.2 : ℕ) : ℝ)) * S_n (qGcd p.1 p.2) := by
    rw [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun q₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q₂ _ => ?_
    by_cases hgt : D < (qGcd q₁ q₂ : ℝ)
    · rw [ite_eq_left_iff.mpr (fun h => absurd hgt h)]
      have heq : (3 / 2) * (M / ((Nat.lcm q₁ q₂ : ℕ) : ℝ)) =
          (3 / 2) * M * ((1 : ℝ) / ((Nat.lcm q₁ q₂ : ℕ) : ℝ)) := by ring
      rw [heq, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
      simp only [hgt, ite_true]
      calc
        ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter
                (fun n₂ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
              ‖β n₁‖ * ‖β n₂‖
          ≤ ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ => Nat.Coprime n₁ q₁),
              ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ => n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
                ‖β n₁‖ * ‖β n₂‖ :=
            Finset.sum_le_sum fun n₁ _ => Finset.sum_le_sum_of_subset_of_nonneg
              (fun n₂ hn₂ => by
                obtain ⟨hD, _, hm⟩ := Finset.mem_filter.mp hn₂
                exact Finset.mem_filter.mpr ⟨hD, hm⟩) (fun _ _ _ => by positivity)
        _ ≤ ∑ n₁ ∈ FouvryRadziwill.dyadic2 N,
              ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ => n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
                ‖β n₁‖ * ‖β n₂‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity
        _ ≤ S_n (qGcd q₁ q₂) :=
            Finset.sum_le_sum fun n₁ hn₁ => Finset.sum_le_sum fun n₂ hn₂ =>
              mul_le_mul (hβ n₁ hn₁) (hβ n₂ (Finset.mem_filter.mp hn₂).1) (norm_nonneg _)
                (pow_nonneg (FouvryRadziwill.tau_nonneg _) k)
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hgt), mul_zero]
      have h0 : ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter
              (fun n₂ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            (if D < (qGcd q₁ q₂ : ℝ) then ‖β n₁‖ * ‖β n₂‖ else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          ite_eq_right_iff.mpr (fun h => absurd h hgt)
      rw [h0, mul_zero]
  have hinj : Set.InjOn f (((compSet Q a ×ˢ compSet Q a).filter (fun p => D < (qGcd p.1 p.2 : ℝ)) :
      Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro p₁ _ p₂ _ heq
    have h1 : (f p₁).1 * (f p₁).2.1 = p₁.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁.1 p₁.2)
    have h2 : (f p₁).1 * (f p₁).2.2 = p₁.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁.1 p₁.2)
    have h3 : (f p₂).1 * (f p₂).2.1 = p₂.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p₂.1 p₂.2)
    have h4 : (f p₂).1 * (f p₂).2.2 = p₂.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p₂.1 p₂.2)
    rw [heq] at h1 h2
    exact Prod.ext (h1.symm.trans h3) (h2.symm.trans h4)
  have hsub : ((compSet Q a ×ˢ compSet Q a).filter (fun p => D < (qGcd p.1 p.2 : ℝ))).image f ⊆ T := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hpP, hgt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpP
    have h1 := compSet_mem_props hQ hp1
    have h2 := compSet_mem_props hQ hp2
    set δ := qGcd p.1 p.2
    have hδ1 : 1 ≤ δ := Nat.gcd_pos_of_pos_left p.2 h1.1
    have hδ_le : δ ≤ ⌊2 * Q⌋₊ := (Nat.le_of_dvd h1.1 (Nat.gcd_dvd_left p.1 p.2)).trans h1.2.2.2.1
    have hk1_eq : δ * (p.1 / δ) = p.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)
    have hk2_eq : δ * (p.2 / δ) = p.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)
    have hk1_mem : p.1 / δ ∈ K δ := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1.1 (Nat.gcd_dvd_left p.1 p.2)) hδ1,
        (Nat.div_le_self p.1 δ).trans h1.2.2.2.1⟩, by rw [hk1_eq]; exact ⟨h1.2.2.1, h1.2.2.2.1⟩⟩
    have hk2_mem : p.2 / δ ∈ K δ := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h2.1 (Nat.gcd_dvd_right p.1 p.2)) hδ1,
        (Nat.div_le_self p.2 δ).trans h2.2.2.2.1⟩, by rw [hk2_eq]; exact ⟨h2.2.2.1, h2.2.2.2.1⟩⟩
    exact Finset.mem_biUnion.mpr ⟨δ, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hδ1, hδ_le⟩, hgt⟩,
      Finset.mem_image.mpr ⟨(p.1 / δ, p.2 / δ), Finset.mem_product.mpr ⟨hk1_mem, hk2_mem⟩, rfl⟩⟩
  have hreidx : ∑ p ∈ (compSet Q a ×ˢ compSet Q a).filter (fun p => D < (qGcd p.1 p.2 : ℝ)),
      ((1 : ℝ) / ((Nat.lcm p.1 p.2 : ℕ) : ℝ)) * S_n (qGcd p.1 p.2) =
      ∑ t ∈ ((compSet Q a ×ˢ compSet Q a).filter (fun p => D < (qGcd p.1 p.2 : ℝ))).image f, g t := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h1 := (compSet_mem_props hQ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
    have hδ : 0 < qGcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 h1
    have hlcm : Nat.lcm p.1 p.2 = qGcd p.1 p.2 * (p.1 / qGcd p.1 p.2) * (p.2 / qGcd p.1 p.2) := by
      apply Nat.eq_of_mul_eq_mul_left hδ
      have h1' : qGcd p.1 p.2 * (p.1 / qGcd p.1 p.2) = p.1 :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)
      have h2' : qGcd p.1 p.2 * (p.2 / qGcd p.1 p.2) = p.2 :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)
      calc qGcd p.1 p.2 * Nat.lcm p.1 p.2 = p.1 * p.2 := Nat.gcd_mul_lcm p.1 p.2
        _ = (qGcd p.1 p.2 * (p.1 / qGcd p.1 p.2)) * (qGcd p.1 p.2 * (p.2 / qGcd p.1 p.2)) := by
            rw [h1', h2']
        _ = qGcd p.1 p.2 * (qGcd p.1 p.2 * (p.1 / qGcd p.1 p.2) * (p.2 / qGcd p.1 p.2)) := by ring
    dsimp [g, f]; rw [hlcm]
  have hT_bd : ∑ t ∈ T, g t ≤ 16 * ∑ δ ∈ Ds, ((1 : ℝ) / (δ : ℝ)) * S_n δ := by
    calc
      ∑ t ∈ T, g t
        ≤ ∑ δ ∈ Ds, ∑ t ∈ (K δ ×ˢ K δ).image (fun v => (δ, v.1, v.2)), g t :=
          comp_sum_biUnion_le_nonneg _ _ _ fun _ _ t _ => hg_nn t
      _ ≤ ∑ δ ∈ Ds, ∑ v ∈ K δ ×ˢ K δ, g (δ, v.1, v.2) :=
          Finset.sum_le_sum fun δ _ => Finset.sum_image_le_of_nonneg fun t _ => hg_nn t
      _ = ∑ δ ∈ Ds, ((1 : ℝ) / (δ : ℝ)) * S_n δ * (∑ k ∈ K δ, (1 : ℝ) / (k : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl fun δ _ => ?_
          rw [Finset.sum_product]
          have hrhs : ∀ A : ℝ, A * (∑ k ∈ K δ, (1 : ℝ) / (k : ℝ)) ^ 2 =
              ∑ k₁ ∈ K δ, ∑ k₂ ∈ K δ, A * (((1 : ℝ) / (k₁ : ℝ)) * ((1 : ℝ) / (k₂ : ℝ))) := by
            intro A
            rw [sq (∑ k ∈ K δ, (1 : ℝ) / (k : ℝ)), Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k₁ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
          rw [hrhs]
          refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
          dsimp [g]; push_cast; ring
      _ ≤ ∑ δ ∈ Ds, ((1 : ℝ) / (δ : ℝ)) * S_n δ * (4 : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun δ hδ => ?_
          have hδ1 : 1 ≤ δ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hδ).1).1
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (hSn_nn δ))
          exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
            (sum_inv_k_filter_le_four hQ hδ1) 2
      _ = 16 * ∑ δ ∈ Ds, ((1 : ℝ) / (δ : ℝ)) * S_n δ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hDs_split : ∑ δ ∈ Ds, ((1 : ℝ) / (δ : ℝ)) * S_n δ ≤
      (Cs * Ct + Cl * Ch) * (2 : ℝ) ^ κ * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by
    rw [← Finset.sum_filter_add_sum_filter_not Ds (fun δ : ℕ => (δ : ℝ) ≤ N ^ ((1 : ℝ) / 4))]
    have hsm_part : ∑ δ ∈ Ds.filter (fun δ : ℕ => (δ : ℝ) ≤ N ^ ((1 : ℝ) / 4)),
        ((1 : ℝ) / (δ : ℝ)) * S_n δ ≤
        Cs * Ct * (2 : ℝ) ^ κ * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by
      have h1 : ∑ δ ∈ Ds.filter (fun δ : ℕ => (δ : ℝ) ≤ N ^ ((1 : ℝ) / 4)),
            ((1 : ℝ) / (δ : ℝ)) * S_n δ ≤
          Cs * N ^ 2 * (Real.log (4 * N)) ^ κs *
            ∑ δ ∈ Ds, FouvryRadziwill.tau δ ^ Bs / (δ : ℝ) ^ 2 := by
        calc
          _ ≤ ∑ δ ∈ Ds.filter (fun δ : ℕ => (δ : ℝ) ≤ N ^ ((1 : ℝ) / 4)),
                Cs * N ^ 2 * (Real.log (4 * N)) ^ κs * (FouvryRadziwill.tau δ ^ Bs / (δ : ℝ) ^ 2) := by
              refine Finset.sum_le_sum fun δ hδ => ?_
              obtain ⟨hδD, hle⟩ := Finset.mem_filter.mp hδ
              have hδ1 : 1 ≤ δ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hδD).1).1
              have hsn := hsmall N δ hN hδ1 hle
              calc ((1 : ℝ) / (δ : ℝ)) * S_n δ
                  ≤ ((1 : ℝ) / (δ : ℝ)) * (Cs * (N ^ 2 / (δ : ℝ)) * FouvryRadziwill.tau δ ^ Bs *
                      (Real.log (4 * N)) ^ κs) := mul_le_mul_of_nonneg_left hsn (by positivity)
                _ = Cs * N ^ 2 * (Real.log (4 * N)) ^ κs *
                      (FouvryRadziwill.tau δ ^ Bs / (δ : ℝ) ^ 2) := by ring
          _ ≤ ∑ δ ∈ Ds, Cs * N ^ 2 * (Real.log (4 * N)) ^ κs *
                (FouvryRadziwill.tau δ ^ Bs / (δ : ℝ) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
                mul_nonneg (by positivity) (div_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _) (sq_nonneg _))
          _ = _ := by rw [← Finset.mul_sum]
      have ht := htail D (2 * Q) hD1 hDQ
      have harg : 2 * (2 * Q) = 4 * Q := by ring
      rw [harg] at ht
      have hlog_p1 : (Real.log (4 * N)) ^ κs ≤ (2 * Real.log (2 * x)) ^ κs :=
        pow_le_pow_left₀ hlog4N_nn hlog4N κs
      have hlog_p2 : (Real.log (4 * Q)) ^ (2 ^ Bs + 1) ≤ (2 * Real.log (2 * x)) ^ (2 ^ Bs + 1) :=
        pow_le_pow_left₀ hlog4Q_nn hlog4Q (2 ^ Bs + 1)
      have hlog_comb : (2 * Real.log (2 * x)) ^ κs * (2 * Real.log (2 * x)) ^ (2 ^ Bs + 1) ≤
          (2 : ℝ) ^ κ * (Real.log (2 * x)) ^ κ := by
        rw [← pow_add, ← mul_pow]
        have h2L : 1 ≤ 2 * Real.log (2 * x) := by linarith
        exact pow_le_pow_right₀ h2L (le_trans (by omega) (le_max_left _ _))
      calc
        _ ≤ Cs * N ^ 2 * (Real.log (4 * N)) ^ κs *
              (Ct * (Real.log (4 * Q)) ^ (2 ^ Bs + 1) / D) :=
            h1.trans (mul_le_mul_of_nonneg_left ht (by positivity))
        _ = Cs * Ct * N ^ 2 * ((Real.log (4 * N)) ^ κs * (Real.log (4 * Q)) ^ (2 ^ Bs + 1)) / D := by ring
        _ ≤ Cs * Ct * N ^ 2 * ((2 : ℝ) ^ κ * (Real.log (2 * x)) ^ κ) / D := by
            refine div_le_div_of_nonneg_right ?_ (by linarith)
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (mul_le_mul hlog_p1 hlog_p2 (by positivity) (by positivity)).trans hlog_comb
        _ ≤ Cs * Ct * N ^ 2 * ((2 : ℝ) ^ κ * (Real.log (2 * x)) ^ κ) / Real.sqrt D :=
            div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by linarith)) hD_sqrt
        _ = Cs * Ct * (2 : ℝ) ^ κ * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by ring
    have hlg_part : ∑ δ ∈ Ds.filter (fun δ : ℕ => ¬ (δ : ℝ) ≤ N ^ ((1 : ℝ) / 4)),
        ((1 : ℝ) / (δ : ℝ)) * S_n δ ≤
        Cl * Ch * (2 : ℝ) ^ κ * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by
      have h1 : ∑ δ ∈ Ds.filter (fun δ : ℕ => ¬ (δ : ℝ) ≤ N ^ ((1 : ℝ) / 4)),
            ((1 : ℝ) / (δ : ℝ)) * S_n δ ≤
          (Cl * (N ^ 2 / Real.sqrt D) * (Real.log (4 * N)) ^ κl) *
            ∑ δ ∈ Finset.Icc 1 ⌊2 * Q⌋₊, (1 : ℝ) / (δ : ℝ) := by
        calc
          _ ≤ ∑ δ ∈ Ds.filter (fun δ : ℕ => ¬ (δ : ℝ) ≤ N ^ ((1 : ℝ) / 4)),
                (Cl * (N ^ 2 / Real.sqrt D) * (Real.log (4 * N)) ^ κl) * ((1 : ℝ) / (δ : ℝ)) := by
              refine Finset.sum_le_sum fun δ hδ => ?_
              have hgt : N ^ ((1 : ℝ) / 4) < (δ : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hδ).2
              have hsn := hlarge N D δ hN hD1 hDN10 hgt
              have hmul := mul_le_mul_of_nonneg_left hsn (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (δ : ℝ))
              linarith only [hmul]
          _ ≤ ∑ δ ∈ Finset.Icc 1 ⌊2 * Q⌋₊,
                (Cl * (N ^ 2 / Real.sqrt D) * (Real.log (4 * N)) ^ κl) * ((1 : ℝ) / (δ : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
                fun _ _ _ => by positivity
          _ = _ := by rw [← Finset.mul_sum]
      have hh : ∑ δ ∈ Finset.Icc 1 ⌊2 * Q⌋₊, (1 : ℝ) / (δ : ℝ) ≤ Ch * (Real.log (4 * Q)) ^ 2 := by
        simpa [pow_zero, show 2 * (2 * Q) = 4 * Q by ring] using hharm (2 * Q) (by linarith)
      have hlog_p1 : (Real.log (4 * N)) ^ κl ≤ (2 * Real.log (2 * x)) ^ κl :=
        pow_le_pow_left₀ hlog4N_nn hlog4N κl
      have hlog_p2 : (Real.log (4 * Q)) ^ 2 ≤ (2 * Real.log (2 * x)) ^ 2 :=
        pow_le_pow_left₀ hlog4Q_nn hlog4Q 2
      have hlog_comb : (2 * Real.log (2 * x)) ^ κl * (2 * Real.log (2 * x)) ^ 2 ≤
          (2 : ℝ) ^ κ * (Real.log (2 * x)) ^ κ := by
        rw [← pow_add, ← mul_pow]
        have h2L : 1 ≤ 2 * Real.log (2 * x) := by linarith
        exact pow_le_pow_right₀ h2L (le_max_right _ _)
      calc
        _ ≤ (Cl * (N ^ 2 / Real.sqrt D) * (Real.log (4 * N)) ^ κl) *
              (Ch * (Real.log (4 * Q)) ^ 2) :=
            h1.trans (mul_le_mul_of_nonneg_left hh (by positivity))
        _ = Cl * Ch * N ^ 2 * ((Real.log (4 * N)) ^ κl * (Real.log (4 * Q)) ^ 2) / Real.sqrt D := by ring
        _ ≤ Cl * Ch * N ^ 2 * ((2 : ℝ) ^ κ * (Real.log (2 * x)) ^ κ) / Real.sqrt D := by
            refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg D)
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (mul_le_mul hlog_p1 hlog_p2 (by positivity) (by positivity)).trans hlog_comb
        _ = Cl * Ch * (2 : ℝ) ^ κ * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by ring
    have hcomb : Cs * Ct * (2 : ℝ) ^ κ * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
        Cl * Ch * (2 : ℝ) ^ κ * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D =
        (Cs * Ct + Cl * Ch) * (2 : ℝ) ^ κ * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by ring
    linarith [hsm_part, hlg_part, hcomb]
  calc
    _ ≤ (3 / 2) * M * ∑ p ∈ (compSet Q a ×ˢ compSet Q a).filter (fun p => D < (qGcd p.1 p.2 : ℝ)),
          ((1 : ℝ) / ((Nat.lcm p.1 p.2 : ℕ) : ℝ)) * S_n (qGcd p.1 p.2) := hstep1
    _ = (3 / 2) * M * ∑ t ∈ ((compSet Q a ×ˢ compSet Q a).filter
          (fun p => D < (qGcd p.1 p.2 : ℝ))).image f, g t := by rw [hreidx]
    _ ≤ (3 / 2) * M * ∑ t ∈ T, g t :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => hg_nn t)
          (by positivity)
    _ ≤ (3 / 2) * M * (16 * ∑ δ ∈ Ds, ((1 : ℝ) / (δ : ℝ)) * S_n δ) :=
        mul_le_mul_of_nonneg_left hT_bd (by positivity)
    _ ≤ (3 / 2) * M * (16 * ((Cs * Ct + Cl * Ch) * (2 : ℝ) ^ κ * N ^ 2 *
          (Real.log (2 * x)) ^ κ / Real.sqrt D)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDs_split (by norm_num)) (by positivity)
    _ = C * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by dsimp [C]; ring

private lemma sum_WMTBad_qSmooth1 (k : ℕ) (hk : 1 ≤ k) :
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧ ∀ (M N x Q D : ℝ) (a : ℤ) (β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → 1 ≤ Q → Q ≤ M →
      1 ≤ D → D ^ (10 : ℕ) < N → D ^ (3 : ℕ) < Q →
      (∀ n ∈ FouvryRadziwill.dyadic2 N, ‖β n‖ ≤ FouvryRadziwill.tau n ^ k) →
      ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
        ((3 / 2) * (M / ((Nat.lcm q₁ q₂ : ℕ) : ℝ))) *
        ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter
              (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            (if (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth1 q₁ q₂ : ℝ) then ‖β n₁‖ * ‖β n₂‖ else 0) ≤
        C * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by
  obtain ⟨Cs, κs, Bs, hCs, hsmall⟩ := comp_sum_n_pair_mod_eq_small_delta k k hk
  obtain ⟨Csm, Esm, hCsm, hsmooth⟩ := FouvryRadziwill.sum_smooth_tau_div_sqrt_le 0
  obtain ⟨Call, hCall, hall⟩ := FouvryRadziwill.sum_tau_pow_div_sq_all (Bs + Esm)
  obtain ⟨Ch, hCh, hharm⟩ := FouvryRadziwill.sum_tau_pow_div_le 0
  let κ : ℕ := κs + 2
  let C : ℝ := 6 * Cs * Csm * Call * Ch * (2 : ℝ) ^ κ
  refine ⟨C, κ, by positivity, fun M N x Q D a β hN hNM hx hQ hQM hD1 hDN10 _hDQ3 hβ => ?_⟩
  have hM0 : 0 ≤ M := by linarith
  have hL1 : 1 ≤ Real.log (2 * x) := comp_one_le_log_two_x hN hNM hx
  have hL0 : 0 ≤ Real.log (2 * x) := by linarith
  have hlog4N : Real.log (4 * N) ≤ 2 * Real.log (2 * x) := comp_log_four_N_le hN hNM hx
  have hlog4Q : Real.log (4 * Q) ≤ 2 * Real.log (2 * x) := comp_log_four_Q_le hN hNM hx hQ hQM
  have hlog4N_nn : 0 ≤ Real.log (4 * N) := Real.log_nonneg (by linarith)
  have hlog4Q_nn : 0 ≤ Real.log (4 * Q) := Real.log_nonneg (by linarith)
  have hD_le_N14 : D ≤ N ^ ((1 : ℝ) / 4) := by
    have hD_nn : 0 ≤ D := by linarith
    have h1 : D = (D ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD_nn]; norm_num
    rw [h1]
    calc (D ^ (10 : ℕ)) ^ ((1 : ℝ) / 10)
        ≤ N ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (by positivity) hDN10.le (by norm_num)
      _ ≤ N ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  let S_n : ℕ → ℝ := fun δ =>
    ∑ n₁ ∈ FouvryRadziwill.dyadic2 N,
      ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ : ℕ => n₁ % δ = n₂ % δ),
        FouvryRadziwill.tau n₁ ^ k * FouvryRadziwill.tau n₂ ^ k
  have hSn_nn : ∀ δ, 0 ≤ S_n δ := fun _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) k)
      (pow_nonneg (FouvryRadziwill.tau_nonneg _) k)
  let Pset : Finset (ℕ × ℕ) := (compSet Q a ×ˢ compSet Q a).filter
    (fun p => (qGcd p.1 p.2 : ℝ) ≤ D ∧ D < (qSmooth1 p.1 p.2 : ℝ))
  let f : ℕ × ℕ → ℕ × ℕ × ℕ × ℕ := fun p =>
    (qGcd p.1 p.2, qSmooth1 p.1 p.2, qPrime1 p.1 p.2, p.2 / qGcd p.1 p.2)
  let K : ℕ → Finset ℕ := fun δ =>
    (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun k : ℕ => ⌊Q⌋₊ ≤ δ * k ∧ δ * k ≤ ⌊2 * Q⌋₊)
  let D1s : ℕ → Finset ℕ := fun δ =>
    (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun δ₁ : ℕ => FouvryRadziwill.IsSmoothOver δ δ₁ ∧ D < (δ₁ : ℝ))
  let T : Finset (ℕ × ℕ × ℕ × ℕ) :=
    (Finset.Icc 1 ⌊D⌋₊).biUnion (fun δ =>
      (D1s δ ×ˢ (Finset.Icc 1 ⌊2 * Q⌋₊ ×ˢ K δ)).image (fun v => (δ, v.1, v.2.1, v.2.2)))
  let g : ℕ × ℕ × ℕ × ℕ → ℝ := fun t =>
    ((1 : ℝ) / ((t.1 * t.2.1 * t.2.2.1 * t.2.2.2 : ℕ) : ℝ)) * S_n t.1
  have hg_nn : ∀ t, 0 ≤ g t := fun t => mul_nonneg (by positivity) (hSn_nn t.1)
  have hstep1 :
      ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
        ((3 / 2) * (M / ((Nat.lcm q₁ q₂ : ℕ) : ℝ))) *
        ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter
              (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            (if (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth1 q₁ q₂ : ℝ) then ‖β n₁‖ * ‖β n₂‖ else 0) ≤
      (3 / 2) * M * ∑ p ∈ Pset, ((1 : ℝ) / ((Nat.lcm p.1 p.2 : ℕ) : ℝ)) * S_n (qGcd p.1 p.2) := by
    dsimp [Pset]
    rw [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun q₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q₂ _ => ?_
    by_cases hcond : (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth1 q₁ q₂ : ℝ)
    · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
      have heq : (3 / 2) * (M / ((Nat.lcm q₁ q₂ : ℕ) : ℝ)) =
          (3 / 2) * M * ((1 : ℝ) / ((Nat.lcm q₁ q₂ : ℕ) : ℝ)) := by ring
      rw [heq, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
      simp only [hcond, and_self, ite_true]
      calc
        _ ≤ ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ => Nat.Coprime n₁ q₁),
              ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ => n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
                ‖β n₁‖ * ‖β n₂‖ :=
            Finset.sum_le_sum fun n₁ _ => Finset.sum_le_sum_of_subset_of_nonneg
              (fun n₂ hn₂ => Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp hn₂).1, (Finset.mem_filter.mp hn₂).2.2⟩)
              (fun _ _ _ => by positivity)
        _ ≤ ∑ n₁ ∈ FouvryRadziwill.dyadic2 N,
              ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ => n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
                ‖β n₁‖ * ‖β n₂‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity
        _ ≤ S_n (qGcd q₁ q₂) :=
            Finset.sum_le_sum fun n₁ hn₁ => Finset.sum_le_sum fun n₂ hn₂ =>
              mul_le_mul (hβ n₁ hn₁) (hβ n₂ (Finset.mem_filter.mp hn₂).1) (norm_nonneg _)
                (pow_nonneg (FouvryRadziwill.tau_nonneg _) k)
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond), mul_zero]
      have h0 : ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter
              (fun n₂ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            (if (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth1 q₁ q₂ : ℝ) then ‖β n₁‖ * ‖β n₂‖ else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          ite_eq_right_iff.mpr (fun h => absurd h hcond)
      rw [h0, mul_zero]
  have hinj : Set.InjOn f (Pset : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hp1a := (compSet_mem_props hQ (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).1
    have hp1b := (compSet_mem_props hQ (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2).1
    have hp2a := (compSet_mem_props hQ (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1).1
    have hp2b := (compSet_mem_props hQ (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2).1
    have h1 := (q1_eq_decomp hp1a hp1b).symm
    have h2 : (f p₁).1 * (f p₁).2.2.2 = p₁.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁.1 p₁.2)
    have h3 := (q1_eq_decomp hp2a hp2b).symm
    have h4 : (f p₂).1 * (f p₂).2.2.2 = p₂.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p₂.1 p₂.2)
    change (f p₁).1 * (f p₁).2.1 * (f p₁).2.2.1 = p₁.1 at h1
    change (f p₂).1 * (f p₂).2.1 * (f p₂).2.2.1 = p₂.1 at h3
    rw [heq] at h1 h2
    exact Prod.ext (h1.symm.trans h3) (h2.symm.trans h4)
  have hsub : Pset.image f ⊆ T := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hpP, hδ_le, hδ1_gt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpP
    have h1 := compSet_mem_props hQ hp1
    have h2 := compSet_mem_props hQ hp2
    obtain ⟨hδ, hδ₁, _, hk'₁, _, _⟩ := q_decomp_pos h1.1 h2.1
    have hsm1 := (qSmooth_isSmooth h1.1 h2.1).1
    have hq1_eq := q1_eq_decomp h1.1 h2.1
    have hδ_fl : qGcd p.1 p.2 ≤ ⌊D⌋₊ := (Nat.le_floor_iff (by linarith)).mpr hδ_le
    have hδ1_le : qSmooth1 p.1 p.2 ≤ ⌊2 * Q⌋₊ :=
      (Nat.le_of_dvd h1.1 ⟨qGcd p.1 p.2 * qPrime1 p.1 p.2, by
        conv_lhs => rw [hq1_eq]
        ring⟩).trans h1.2.2.2.1
    have hk'1_le : qPrime1 p.1 p.2 ≤ ⌊2 * Q⌋₊ :=
      (Nat.le_of_dvd h1.1 ⟨qGcd p.1 p.2 * qSmooth1 p.1 p.2, by
        conv_lhs => rw [hq1_eq]
        ring⟩).trans h1.2.2.2.1
    have hk2_eq : qGcd p.1 p.2 * (p.2 / qGcd p.1 p.2) = p.2 :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)
    have hk2_mem : p.2 / qGcd p.1 p.2 ∈ K (qGcd p.1 p.2) := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h2.1 (Nat.gcd_dvd_right p.1 p.2)) hδ,
        (Nat.div_le_self p.2 _).trans h2.2.2.2.1⟩, by rw [hk2_eq]; exact ⟨h2.2.2.1, h2.2.2.2.1⟩⟩
    refine Finset.mem_biUnion.mpr ⟨qGcd p.1 p.2, Finset.mem_Icc.mpr ⟨hδ, hδ_fl⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨(qSmooth1 p.1 p.2, qPrime1 p.1 p.2, p.2 / qGcd p.1 p.2),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hδ₁, hδ1_le⟩, hsm1, hδ1_gt⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk'₁, hk'1_le⟩, hk2_mem⟩⟩, rfl⟩
  have hreidx : ∑ p ∈ Pset, ((1 : ℝ) / ((Nat.lcm p.1 p.2 : ℕ) : ℝ)) * S_n (qGcd p.1 p.2) =
      ∑ t ∈ Pset.image f, g t := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h1 := (compSet_mem_props hQ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
    have h2 := (compSet_mem_props hQ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).1
    have hδ : 0 < qGcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 h1
    have hlcm : Nat.lcm p.1 p.2 =
        qGcd p.1 p.2 * qSmooth1 p.1 p.2 * qPrime1 p.1 p.2 * (p.2 / qGcd p.1 p.2) := by
      apply Nat.eq_of_mul_eq_mul_left hδ
      have h1' := q1_eq_decomp h1 h2
      have h2' : qGcd p.1 p.2 * (p.2 / qGcd p.1 p.2) = p.2 :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)
      calc qGcd p.1 p.2 * Nat.lcm p.1 p.2 = p.1 * p.2 := Nat.gcd_mul_lcm p.1 p.2
        _ = (qGcd p.1 p.2 * qSmooth1 p.1 p.2 * qPrime1 p.1 p.2) *
            (qGcd p.1 p.2 * (p.2 / qGcd p.1 p.2)) := by rw [← h1', h2']
        _ = qGcd p.1 p.2 * (qGcd p.1 p.2 * qSmooth1 p.1 p.2 * qPrime1 p.1 p.2 *
            (p.2 / qGcd p.1 p.2)) := by ring
    dsimp [g, f]; rw [hlcm]
  have hhh : ∑ k' ∈ Finset.Icc 1 ⌊2 * Q⌋₊, (1 : ℝ) / (k' : ℝ) ≤ Ch * (Real.log (4 * Q)) ^ 2 := by
    simpa [pow_zero, show 2 * (2 * Q) = 4 * Q by ring] using hharm (2 * Q) (by linarith)
  have hT_bd : ∑ t ∈ T, g t ≤
      4 * Cs * Csm * Call * Ch * (2 : ℝ) ^ κ * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by
    have hδ_step : ∀ δ ∈ Finset.Icc 1 ⌊D⌋₊,
        ∑ v ∈ D1s δ ×ˢ (Finset.Icc 1 ⌊2 * Q⌋₊ ×ˢ K δ), g (δ, v.1, v.2.1, v.2.2) ≤
        (4 * Cs * Csm * Ch * N ^ 2 * (Real.log (4 * N)) ^ κs * (Real.log (4 * Q)) ^ 2 / Real.sqrt D) *
          (FouvryRadziwill.tau δ ^ (Bs + Esm) / (δ : ℝ) ^ 2) := by
      intro δ hδ
      have hδ1 : 1 ≤ δ := (Finset.mem_Icc.mp hδ).1
      have hδD : (δ : ℝ) ≤ D := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hδ).2
      have hsn := hsmall N δ hN hδ1 (hδD.trans hD_le_N14)
      have hfact : ∑ v ∈ D1s δ ×ˢ (Finset.Icc 1 ⌊2 * Q⌋₊ ×ˢ K δ), g (δ, v.1, v.2.1, v.2.2) =
          (((1 : ℝ) / (δ : ℝ)) * S_n δ) *
          (∑ δ₁ ∈ D1s δ, (1 : ℝ) / (δ₁ : ℝ)) *
          (∑ k' ∈ Finset.Icc 1 ⌊2 * Q⌋₊, (1 : ℝ) / (k' : ℝ)) *
          (∑ k₂ ∈ K δ, (1 : ℝ) / (k₂ : ℝ)) := by
        symm
        rw [Finset.sum_product, Finset.mul_sum (D1s δ), Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun δ₁ _ => ?_
        rw [Finset.sum_product, Finset.mul_sum (Finset.Icc 1 ⌊2 * Q⌋₊), Finset.sum_mul]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [Finset.mul_sum (K δ)]
        refine Finset.sum_congr rfl fun k₂ _ => by dsimp [g]; push_cast; ring
      have hd1_bd : ∑ δ₁ ∈ D1s δ, (1 : ℝ) / (δ₁ : ℝ) ≤
          (1 / Real.sqrt D) * (Csm * FouvryRadziwill.tau δ ^ Esm) := by
        have hterm : ∀ δ₁ ∈ D1s δ,
            (1 : ℝ) / (δ₁ : ℝ) ≤ (1 / Real.sqrt D) * (FouvryRadziwill.tau δ₁ ^ 0 / Real.sqrt (δ₁ : ℝ)) := by
          intro δ₁ hd₁
          obtain ⟨hd₁I, _, hgt⟩ := Finset.mem_filter.mp hd₁
          have hd₁_pos : (0 : ℝ) < (δ₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd₁I).1
          rw [pow_zero, mul_one_div, div_div]
          have hden : Real.sqrt D * Real.sqrt (δ₁ : ℝ) ≤ (δ₁ : ℝ) := by
            calc Real.sqrt D * Real.sqrt (δ₁ : ℝ)
                ≤ Real.sqrt (δ₁ : ℝ) * Real.sqrt (δ₁ : ℝ) :=
                  mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hgt.le) (Real.sqrt_nonneg _)
              _ = (δ₁ : ℝ) := Real.mul_self_sqrt hd₁_pos.le
          exact one_div_le_one_div_of_le (mul_pos (Real.sqrt_pos.mpr (by linarith))
            (Real.sqrt_pos.mpr hd₁_pos)) hden
        have hsub1 : D1s δ ⊆ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun δ₁ => FouvryRadziwill.IsSmoothOver δ δ₁) := by
          intro δ₁ hd₁
          obtain ⟨hI, hsm, _⟩ := Finset.mem_filter.mp hd₁
          exact Finset.mem_filter.mpr ⟨hI, hsm⟩
        calc
          ∑ δ₁ ∈ D1s δ, (1 : ℝ) / (δ₁ : ℝ)
            ≤ (1 / Real.sqrt D) * ∑ δ₁ ∈ D1s δ, FouvryRadziwill.tau δ₁ ^ 0 / Real.sqrt (δ₁ : ℝ) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
          _ ≤ (1 / Real.sqrt D) * ∑ δ₁ ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter
                (fun δ₁ => FouvryRadziwill.IsSmoothOver δ δ₁),
                FouvryRadziwill.tau δ₁ ^ 0 / Real.sqrt (δ₁ : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => by positivity) (by positivity)
          _ ≤ (1 / Real.sqrt D) * (Csm * FouvryRadziwill.tau δ ^ Esm) :=
              mul_le_mul_of_nonneg_left (hsmooth δ ⌊2 * Q⌋₊ hδ1) (by positivity)
      rw [hfact]
      have hb1 : ((1 : ℝ) / (δ : ℝ)) * S_n δ ≤
          Cs * N ^ 2 * (Real.log (4 * N)) ^ κs * (FouvryRadziwill.tau δ ^ Bs / (δ : ℝ) ^ 2) := by
        calc _ ≤ ((1 : ℝ) / (δ : ℝ)) * (Cs * (N ^ 2 / (δ : ℝ)) * FouvryRadziwill.tau δ ^ Bs *
              (Real.log (4 * N)) ^ κs) := mul_le_mul_of_nonneg_left hsn (by positivity)
          _ = _ := by ring
      have h12 := mul_le_mul hb1 hd1_bd (Finset.sum_nonneg fun _ _ => by positivity)
        (mul_nonneg (by positivity) (div_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _) (sq_nonneg _)))
      have h123 := mul_le_mul h12 hhh (Finset.sum_nonneg fun _ _ => by positivity)
        (mul_nonneg (mul_nonneg (by positivity)
          (div_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _) (sq_nonneg _)))
          (mul_nonneg (by positivity) (mul_nonneg hCsm.le (pow_nonneg (FouvryRadziwill.tau_nonneg _) _))))
      have h1234 := mul_le_mul h123 (sum_inv_k_filter_le_four hQ hδ1)
        (Finset.sum_nonneg fun _ _ => by positivity)
        (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (div_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _) (sq_nonneg _)))
          (mul_nonneg (by positivity) (mul_nonneg hCsm.le (pow_nonneg (FouvryRadziwill.tau_nonneg _) _))))
          (by positivity))
      exact h1234.trans (le_of_eq (by rw [pow_add]; ring))
    have hlog_p1 : (Real.log (4 * N)) ^ κs ≤ (2 * Real.log (2 * x)) ^ κs :=
      pow_le_pow_left₀ hlog4N_nn hlog4N κs
    have hlog_p2 : (Real.log (4 * Q)) ^ 2 ≤ (2 * Real.log (2 * x)) ^ 2 :=
      pow_le_pow_left₀ hlog4Q_nn hlog4Q 2
    have hlog_comb : (Real.log (4 * N)) ^ κs * (Real.log (4 * Q)) ^ 2 ≤
        (2 : ℝ) ^ κ * (Real.log (2 * x)) ^ κ := by
      calc _ ≤ (2 * Real.log (2 * x)) ^ κs * (2 * Real.log (2 * x)) ^ 2 :=
            mul_le_mul hlog_p1 hlog_p2 (by positivity) (by positivity)
        _ = (2 : ℝ) ^ κ * (Real.log (2 * x)) ^ κ := by rw [← pow_add, mul_pow]
    calc
      ∑ t ∈ T, g t
        ≤ ∑ δ ∈ Finset.Icc 1 ⌊D⌋₊,
            ∑ t ∈ (D1s δ ×ˢ (Finset.Icc 1 ⌊2 * Q⌋₊ ×ˢ K δ)).image (fun v => (δ, v.1, v.2.1, v.2.2)),
              g t := comp_sum_biUnion_le_nonneg _ _ _ fun _ _ t _ => hg_nn t
      _ ≤ ∑ δ ∈ Finset.Icc 1 ⌊D⌋₊,
            ∑ v ∈ D1s δ ×ˢ (Finset.Icc 1 ⌊2 * Q⌋₊ ×ˢ K δ), g (δ, v.1, v.2.1, v.2.2) :=
          Finset.sum_le_sum fun δ _ => Finset.sum_image_le_of_nonneg fun t _ => hg_nn t
      _ ≤ ∑ δ ∈ Finset.Icc 1 ⌊D⌋₊,
            (4 * Cs * Csm * Ch * N ^ 2 * (Real.log (4 * N)) ^ κs * (Real.log (4 * Q)) ^ 2 / Real.sqrt D) *
              (FouvryRadziwill.tau δ ^ (Bs + Esm) / (δ : ℝ) ^ 2) := Finset.sum_le_sum hδ_step
      _ = (4 * Cs * Csm * Ch * N ^ 2 * ((Real.log (4 * N)) ^ κs * (Real.log (4 * Q)) ^ 2) / Real.sqrt D) *
            ∑ δ ∈ Finset.Icc 1 ⌊D⌋₊, FouvryRadziwill.tau δ ^ (Bs + Esm) / (δ : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (4 * Cs * Csm * Ch * N ^ 2 * ((2 : ℝ) ^ κ * (Real.log (2 * x)) ^ κ) / Real.sqrt D) * Call := by
          refine mul_le_mul ?_ (hall ⌊D⌋₊)
            (Finset.sum_nonneg fun _ _ => div_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _) (sq_nonneg _))
            (by positivity)
          refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg D)
          exact mul_le_mul_of_nonneg_left hlog_comb (by positivity)
      _ = 4 * Cs * Csm * Call * Ch * (2 : ℝ) ^ κ * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by ring
  calc
    _ ≤ (3 / 2) * M * ∑ p ∈ Pset, ((1 : ℝ) / ((Nat.lcm p.1 p.2 : ℕ) : ℝ)) * S_n (qGcd p.1 p.2) := hstep1
    _ = (3 / 2) * M * ∑ t ∈ Pset.image f, g t := by rw [hreidx]
    _ ≤ (3 / 2) * M * ∑ t ∈ T, g t :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => hg_nn t)
          (by positivity)
    _ ≤ (3 / 2) * M * (4 * Cs * Csm * Call * Ch * (2 : ℝ) ^ κ * N ^ 2 *
          (Real.log (2 * x)) ^ κ / Real.sqrt D) := mul_le_mul_of_nonneg_left hT_bd (by positivity)
    _ = C * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by dsimp [C]; ring

lemma norm_compDispWMTBad_le (k : ℕ) (hk : 1 ≤ k) :
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧ ∀ (M N x Q D : ℝ) (a : ℤ) (c β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → 1 ≤ Q → Q ≤ M →
      1 ≤ D → D ^ (10 : ℕ) < N → D ^ (3 : ℕ) < Q →
      (∀ q : ℕ, ‖c q‖ ≤ 1) →
      (∀ n ∈ FouvryRadziwill.dyadic2 N, ‖β n‖ ≤ FouvryRadziwill.tau n ^ k) →
      ‖compDispWMTBad M N Q D a c β‖ ≤ C * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by
  obtain ⟨Clcm, hClcm, hlcm⟩ := sum_inv_lcm_compSet_le
  obtain ⟨Cg, κg, hCg, hgcd⟩ := comp_sum_tau_bad_gcd k
  obtain ⟨Cs, κs, hCs, hsm⟩ := comp_sum_tau_bad_smooth k
  obtain ⟨Cq, κq, hCq, hqgcd⟩ := sum_WMTBad_qGcd k hk
  obtain ⟨Cq1, κq1, hCq1, hqs1⟩ := sum_WMTBad_qSmooth1 k hk
  let κ : ℕ := max (max (κg + 2) (κs + 2)) (max κq κq1)
  let C : ℝ := 6 * Clcm * Cg + 6 * Clcm * Cs + Cq + 2 * Cq1
  refine ⟨C, κ, by positivity, fun M N x Q D a c β hN hNM hx hQ hQM hD1 hDN10 hDQ3 hc hβ => ?_⟩
  have hM0 : 0 ≤ M := by linarith
  have hL1 : 1 ≤ Real.log (2 * x) := comp_one_le_log_two_x hN hNM hx
  have hLpow : ∀ j, j ≤ κ → (Real.log (2 * x)) ^ j ≤ (Real.log (2 * x)) ^ κ :=
    fun j hj => pow_le_pow_right₀ hL1 hj
  have hDN : D < N := by
    have h1 : D ≤ D ^ (10 : ℕ) := by
      have : (1 : ℝ) ≤ D ^ (9 : ℕ) := one_le_pow₀ hD1
      have hpow : D ^ (10 : ℕ) = D * D ^ (9 : ℕ) := by rw [pow_succ']
      nlinarith
    linarith
  have hlcm_bd : ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, (1 : ℝ) / ((Nat.lcm q₁ q₂ : ℕ) : ℝ) ≤
      4 * Clcm * (Real.log (2 * x)) ^ 2 := by
    have hlog4Q := comp_log_four_Q_le hN hNM hx hQ hQM
    have hsq : (Real.log (4 * Q)) ^ 2 ≤ 4 * (Real.log (2 * x)) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog4Q 2
      linarith [show (2 * Real.log (2 * x)) ^ 2 = 4 * (Real.log (2 * x)) ^ 2 by ring]
    calc _ ≤ Clcm * (Real.log (4 * Q)) ^ 2 := hlcm Q a hQ
      _ ≤ Clcm * (4 * (Real.log (2 * x)) ^ 2) := mul_le_mul_of_nonneg_left hsq hClcm.le
      _ = 4 * Clcm * (Real.log (2 * x)) ^ 2 := by ring
  have hnorm : ‖compDispWMTBad M N Q D a c β‖ ≤
      ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
        ((3 / 2) * (M / ((Nat.lcm q₁ q₂ : ℕ) : ℝ))) *
        ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter
              (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            if ¬ isGoodCompQuad D q₁ q₂ n₁ n₂ then ‖β n₁‖ * ‖β n₂‖ else 0 := by
    unfold compDispWMTBad
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₁ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₂ _ => ?_)
    rw [norm_mul, norm_mul]
    have hcoeff : ‖((3 : ℂ) / 2) * ((M : ℂ) / ((Nat.lcm q₁ q₂ : ℕ) : ℂ))‖ =
        (3 / 2) * (M / ((Nat.lcm q₁ q₂ : ℕ) : ℝ)) := by
      rw [norm_mul, norm_div, norm_div, Complex.norm_ofNat, Complex.norm_ofNat,
        Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs, abs_of_nonneg hM0]
    rw [hcoeff]
    have h1 := mul_le_mul_of_nonneg_right (comp_norm_c_mul_conj_le_one hc q₁ q₂)
      (by positivity : 0 ≤ (3 / 2) * (M / ((Nat.lcm q₁ q₂ : ℕ) : ℝ)))
    rw [one_mul] at h1
    refine mul_le_mul h1 ?_ (norm_nonneg _) (by positivity)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₂ _ => ?_)
    by_cases hg : isGoodCompQuad D q₁ q₂ n₁ n₂
    · simp [hg]
    · simp only [hg, not_false_eq_true, ite_true, norm_mul, Complex.norm_conj]; exact le_rfl
  have hsplit :
      ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
        ((3 / 2) * (M / ((Nat.lcm q₁ q₂ : ℕ) : ℝ))) *
        ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter
              (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            (if ¬ isGoodCompQuad D q₁ q₂ n₁ n₂ then ‖β n₁‖ * ‖β n₂‖ else 0) ≤
      (∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, ((3 / 2) * (M / ((Nat.lcm q₁ q₂ : ℕ) : ℝ))) *
        ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter
              (fun n₂ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            if D < (Nat.gcd n₁ n₂ : ℝ) then ‖β n₁‖ * ‖β n₂‖ else 0) +
      (∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, ((3 / 2) * (M / ((Nat.lcm q₁ q₂ : ℕ) : ℝ))) *
        ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter
              (fun n₂ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            if (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
              D < (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ)
            then ‖β n₁‖ * ‖β n₂‖ else 0) +
      (∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, ((3 / 2) * (M / ((Nat.lcm q₁ q₂ : ℕ) : ℝ))) *
        ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter
              (fun n₂ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            if D < (qGcd q₁ q₂ : ℝ) then ‖β n₁‖ * ‖β n₂‖ else 0) +
      (∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, ((3 / 2) * (M / ((Nat.lcm q₁ q₂ : ℕ) : ℝ))) *
        ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter
              (fun n₂ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            if (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth1 q₁ q₂ : ℝ) then ‖β n₁‖ * ‖β n₂‖ else 0) +
      (∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, ((3 / 2) * (M / ((Nat.lcm q₁ q₂ : ℕ) : ℝ))) *
        ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter
              (fun n₂ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            if (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth2 q₁ q₂ : ℝ) then ‖β n₁‖ * ‖β n₂‖ else 0) := by
    simp_rw [← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ =>
      mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun n₁ _ => Finset.sum_le_sum fun n₂ _ =>
      ite_not_good_comp_le (by positivity)
  have hb1 : ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, ((3 / 2) * (M / ((Nat.lcm q₁ q₂ : ℕ) : ℝ))) *
        ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter
              (fun n₂ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            (if D < (Nat.gcd n₁ n₂ : ℝ) then ‖β n₁‖ * ‖β n₂‖ else 0) ≤
      6 * Clcm * Cg * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by
    calc _ ≤ (3 / 2) * M *
            (∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, (1 : ℝ) / ((Nat.lcm q₁ q₂ : ℕ) : ℝ)) *
            ∑ n₁ ∈ FouvryRadziwill.dyadic2 N,
              ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ => D < (Nat.gcd n₁ n₂ : ℝ)),
                FouvryRadziwill.tau n₁ ^ k * FouvryRadziwill.tau n₂ ^ k :=
          sum_WMTBad_n_pred hM0 hβ _
      _ ≤ (3 / 2) * M * (4 * Clcm * (Real.log (2 * x)) ^ 2) *
            (Cg * N ^ 2 * (Real.log (2 * x)) ^ κg / Real.sqrt D) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlcm_bd (by positivity))
            (hgcd M N x D hN hNM hx hD1 hDN)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              mul_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) k)
                (pow_nonneg (FouvryRadziwill.tau_nonneg _) k)) (by positivity)
      _ = 6 * Clcm * Cg * M * N ^ 2 * (Real.log (2 * x)) ^ (κg + 2) / Real.sqrt D := by
          rw [pow_add]; ring
      _ ≤ 6 * Clcm * Cg * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (hLpow (κg + 2) ((le_max_left _ _).trans (le_max_left _ _))) (by positivity))
            (Real.sqrt_nonneg D)
  have hb2 : ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, ((3 / 2) * (M / ((Nat.lcm q₁ q₂ : ℕ) : ℝ))) *
        ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter
              (fun n₂ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            (if (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
              D < (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ)
             then ‖β n₁‖ * ‖β n₂‖ else 0) ≤
      6 * Clcm * Cs * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by
    calc _ ≤ (3 / 2) * M *
            (∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, (1 : ℝ) / ((Nat.lcm q₁ q₂ : ℕ) : ℝ)) *
            ∑ n₁ ∈ FouvryRadziwill.dyadic2 N,
              ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₂ => (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
                D < (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ)),
                FouvryRadziwill.tau n₁ ^ k * FouvryRadziwill.tau n₂ ^ k :=
          sum_WMTBad_n_pred hM0 hβ _
      _ ≤ (3 / 2) * M * (4 * Clcm * (Real.log (2 * x)) ^ 2) *
            (Cs * N ^ 2 * (Real.log (2 * x)) ^ κs / Real.sqrt D) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlcm_bd (by positivity))
            (hsm M N x D hN hNM hx hD1 hDN)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              mul_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) k)
                (pow_nonneg (FouvryRadziwill.tau_nonneg _) k)) (by positivity)
      _ = 6 * Clcm * Cs * M * N ^ 2 * (Real.log (2 * x)) ^ (κs + 2) / Real.sqrt D := by
          rw [pow_add]; ring
      _ ≤ 6 * Clcm * Cs * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (hLpow (κs + 2) ((le_max_right _ _).trans (le_max_left _ _))) (by positivity))
            (Real.sqrt_nonneg D)
  have hb3 : ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, ((3 / 2) * (M / ((Nat.lcm q₁ q₂ : ℕ) : ℝ))) *
        ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter
              (fun n₂ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            (if D < (qGcd q₁ q₂ : ℝ) then ‖β n₁‖ * ‖β n₂‖ else 0) ≤
      Cq * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D :=
    (hqgcd M N x Q D a β hN hNM hx hQ hQM hD1 hDN10 hDQ3 hβ).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hLpow κq ((le_max_left _ _).trans (le_max_right _ _))) (by positivity)) (Real.sqrt_nonneg D))
  have hb4 : ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, ((3 / 2) * (M / ((Nat.lcm q₁ q₂ : ℕ) : ℝ))) *
        ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter
              (fun n₂ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            (if (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth1 q₁ q₂ : ℝ) then ‖β n₁‖ * ‖β n₂‖ else 0) ≤
      Cq1 * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D :=
    (hqs1 M N x Q D a β hN hNM hx hQ hQM hD1 hDN10 hDQ3 hβ).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hLpow κq1 ((le_max_right _ _).trans (le_max_right _ _))) (by positivity)) (Real.sqrt_nonneg D))
  have hb5_eq : ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, ((3 / 2) * (M / ((Nat.lcm q₁ q₂ : ℕ) : ℝ))) *
        ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter
              (fun n₂ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            (if (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth2 q₁ q₂ : ℝ) then ‖β n₁‖ * ‖β n₂‖ else 0) =
      ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, ((3 / 2) * (M / ((Nat.lcm q₁ q₂ : ℕ) : ℝ))) *
        ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter
              (fun n₂ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            (if (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth1 q₁ q₂ : ℝ) then ‖β n₁‖ * ‖β n₂‖ else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₂ _ => Finset.sum_congr rfl fun q₁ _ => ?_
    have hgc : qGcd q₁ q₂ = qGcd q₂ q₁ := Nat.gcd_comm q₁ q₂
    have hsm2 : qSmooth2 q₁ q₂ = qSmooth1 q₂ q₁ := by unfold qSmooth2 qSmooth1; rw [hgc]
    rw [Nat.lcm_comm q₁ q₂, hgc, hsm2]
    congr 1
    simp_rw [Finset.sum_filter]
    have hpush : ∀ (qA qB : ℕ),
        ∑ n₁ ∈ FouvryRadziwill.dyadic2 N,
          (if Nat.Coprime n₁ qA then
            ∑ n₂ ∈ FouvryRadziwill.dyadic2 N,
              if Nat.Coprime n₂ qB ∧ n₁ % qGcd q₂ q₁ = n₂ % qGcd q₂ q₁ then
                if (qGcd q₂ q₁ : ℝ) ≤ D ∧ D < (qSmooth1 q₂ q₁ : ℝ) then ‖β n₁‖ * ‖β n₂‖ else 0
              else 0
           else 0) =
        ∑ n₁ ∈ FouvryRadziwill.dyadic2 N, ∑ n₂ ∈ FouvryRadziwill.dyadic2 N,
          if Nat.Coprime n₁ qA ∧ Nat.Coprime n₂ qB ∧ n₁ % qGcd q₂ q₁ = n₂ % qGcd q₂ q₁ ∧
              (qGcd q₂ q₁ : ℝ) ≤ D ∧ D < (qSmooth1 q₂ q₁ : ℝ)
          then ‖β n₁‖ * ‖β n₂‖ else 0 := fun qA qB =>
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
          ite_eq_left_iff.mpr (fun hn => absurd h' hn), mul_comm]
    · have h' : ¬ (Nat.Coprime n₂ q₂ ∧ Nat.Coprime n₁ q₁ ∧ n₂ % qGcd q₂ q₁ = n₁ % qGcd q₂ q₁ ∧
          (qGcd q₂ q₁ : ℝ) ≤ D ∧ D < (qSmooth1 q₂ q₁ : ℝ)) := fun hc => h (hiff.mpr hc)
      rw [ite_eq_right_iff.mpr (fun hc => absurd hc h),
          ite_eq_right_iff.mpr (fun hc => absurd hc h')]
  have hb5 : ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, ((3 / 2) * (M / ((Nat.lcm q₁ q₂ : ℕ) : ℝ))) *
        ∑ n₁ ∈ (FouvryRadziwill.dyadic2 N).filter (fun n₁ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (FouvryRadziwill.dyadic2 N).filter
              (fun n₂ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            (if (qGcd q₁ q₂ : ℝ) ≤ D ∧ D < (qSmooth2 q₁ q₂ : ℝ) then ‖β n₁‖ * ‖β n₂‖ else 0) ≤
      Cq1 * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by
    rw [hb5_eq]; exact hb4
  have hsum_id :
      6 * Clcm * Cg * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
      6 * Clcm * Cs * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
      Cq * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
      Cq1 * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
      Cq1 * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D =
      C * M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by
    dsimp [C]; ring
  linarith [hnorm, hsplit, hb1, hb2, hb3, hb4, hb5, hsum_id]

end FouvryRadziwillComp
