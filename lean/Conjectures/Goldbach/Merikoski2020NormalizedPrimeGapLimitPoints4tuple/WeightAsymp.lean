import Conjectures.Goldbach.Merikoski2020NormalizedPrimeGapLimitPoints4tuple.WAsymp
import Conjectures.Goldbach.R32TaoZieglerPartialSumsets.MultiScaleMarkov
import Conjectures.Goldbach.ChenProgressionsNThirtieth.MertensCore

open Finset BigOperators

namespace Merikoski4

/-!
Uniform 1D Maynard-Tao weight asymptotics for `W_z = primorial zStar * Wbad`
and high-precision (`1 - 10⁻⁶`) Markov diagonal bounds.
-/

/-- Prime exclusion set `S_z = {p ≤ zStar prime} ∪ Wbad.primeFactors`. -/
def SZ (zStar Wbad : ℕ) : Finset ℕ :=
  ((Finset.Icc 2 zStar).filter Nat.Prime) ∪ Wbad.primeFactors

/-- Modulus encoding `S_z`: `W_z = primorial zStar * Wbad`. -/
def Wz (zStar Wbad : ℕ) : ℕ :=
  TZPS.primorial zStar * Wbad

lemma SZ_prime {zStar Wbad p : ℕ} (hp : p ∈ SZ zStar Wbad) : p.Prime := by
  rcases Finset.mem_union.mp hp with h1 | h2
  · exact (Finset.mem_filter.mp h1).2
  · exact Nat.prime_of_mem_primeFactors h2

lemma Wz_pos {zStar Wbad : ℕ} (hWb : 1 ≤ Wbad) : 1 ≤ Wz zStar Wbad :=
  Nat.mul_pos (TZPS.primorial_pos zStar) hWb

lemma coprime_Wz_iff {zStar Wbad d : ℕ} (hWb : 1 ≤ Wbad) :
    Nat.Coprime d (Wz zStar Wbad) ↔ ∀ p ∈ SZ zStar Wbad, ¬ p ∣ d := by
  unfold Wz SZ
  rw [Nat.coprime_mul_iff_right]
  constructor
  · rintro ⟨h1, h2⟩ p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · obtain ⟨hI, hpp⟩ := Finset.mem_filter.mp hp1
      intro hdvd
      have hpw : p ∣ TZPS.primorial zStar := (TZPS.prime_dvd_primorial_iff hpp).mpr (Finset.mem_Icc.mp hI).2
      exact hpp.not_dvd_one (h1.gcd_eq_one ▸ Nat.dvd_gcd hdvd hpw)
    · have hpp := Nat.prime_of_mem_primeFactors hp2
      have hpw := Nat.dvd_of_mem_primeFactors hp2
      intro hdvd
      exact hpp.not_dvd_one (h2.gcd_eq_one ▸ Nat.dvd_gcd hdvd hpw)
  · intro hall
    constructor
    · rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      have hmin := Nat.minFac_prime hne
      have hpg := Nat.minFac_dvd (Nat.gcd d (TZPS.primorial zStar))
      have hpd := hpg.trans (Nat.gcd_dvd_left _ _)
      have hpw := hpg.trans (Nat.gcd_dvd_right _ _)
      have hle := (TZPS.prime_dvd_primorial_iff hmin).mp hpw
      exact hall _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmin.two_le, hle⟩, hmin⟩)) hpd
    · rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      have hmin := Nat.minFac_prime hne
      have hpg := Nat.minFac_dvd (Nat.gcd d Wbad)
      have hpd := hpg.trans (Nat.gcd_dvd_left _ _)
      have hpw := hpg.trans (Nat.gcd_dvd_right _ _)
      have hmem : (Nat.gcd d Wbad).minFac ∈ Wbad.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hmin, hpw, by omega⟩
      exact hall _ (Finset.mem_union_right _ hmem) hpd

lemma CoordSqf_Wz_eq_roughSqf {zStar Wbad u : ℕ} (hWb : 1 ≤ Wbad) :
    TZPS.CoordSqf u (Wz zStar Wbad) = roughSqf (SZ zStar Wbad) u := by
  ext d
  unfold roughSqf
  simp only [TZPS.mem_CoordSqf_iff, Finset.mem_filter, Finset.mem_Icc, coprime_Wz_iff hWb, and_assoc]
  constructor
  · rintro ⟨hd1, hdu, hsq, hnd⟩
    refine ⟨hd1, hdu, hsq, fun p hp hmem => hnd p hmem (Nat.dvd_of_mem_primeFactors hp)⟩
  · rintro ⟨hd1, hdu, hsq, hnd⟩
    refine ⟨hd1, hdu, hsq, fun p hmem hdvd =>
      hnd p (Nat.mem_primeFactors.mpr ⟨SZ_prime hmem, hdvd, by omega⟩) hmem⟩

lemma sqfHarmonic_Wz_eq_roughHarmonic {zStar Wbad u : ℕ} (hWb : 1 ≤ Wbad) :
    TZPS.sqfHarmonic (Wz zStar Wbad) u = roughHarmonic (SZ zStar Wbad) u := by
  unfold TZPS.sqfHarmonic roughHarmonic
  have hfeq : (Finset.Icc 1 u).filter (fun d => Squarefree d ∧ Nat.Coprime d (Wz zStar Wbad)) =
      roughSqf (SZ zStar Wbad) u := by
    rw [← CoordSqf_Wz_eq_roughSqf hWb]; rfl
  rw [hfeq]

lemma prime_gt_zStar_of_coprime_Wz {zStar Wbad d p : ℕ} (hWb : 1 ≤ Wbad)
    (hcop : Nat.Coprime d (Wz zStar Wbad)) (hp : p ∈ d.primeFactors) :
    zStar < p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  by_contra hle
  push Not at hle
  exact (coprime_Wz_iff hWb).mp hcop p
    (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le, hle⟩, hpp⟩)) hpd

lemma eulerInv_SZ_eq_div_totient {zStar Wbad : ℕ} (hWb : 1 ≤ Wbad) :
    eulerInv (SZ zStar Wbad) = ((Wz zStar Wbad : ℕ) : ℝ) / ((Wz zStar Wbad).totient : ℝ) := by
  have hpf : (Wz zStar Wbad).primeFactors = SZ zStar Wbad := by
    unfold Wz SZ
    rw [Nat.primeFactors_mul (TZPS.primorial_pos zStar).ne' (by omega)]
    congr 1
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hpp, hpd, _⟩
      exact ⟨⟨hpp.two_le, (TZPS.prime_dvd_primorial_iff hpp).mp hpd⟩, hpp⟩
    · rintro ⟨⟨_, hle⟩, hpp⟩
      exact ⟨hpp, (TZPS.prime_dvd_primorial_iff hpp).mpr hle, (TZPS.primorial_pos zStar).ne'⟩
  rw [← hpf, eulerInv_primeFactors_eq (Wz_pos hWb)]

private lemma wt1_telescoping_sums {A : ℝ} (hA : 100 ≤ A) (Q : ℕ) (hQ_ge : 100 * A ≤ (Q : ℝ)) :
    let Δ : ℝ := 1 / (4 * (Q : ℝ))
    let t : ℕ → ℝ := fun j => (j : ℝ) * Δ
    (∀ j : ℕ, 1 + A * t (j + 1) ≤ (401 / 400 : ℝ) * (1 + A * t j)) ∧
    (∑ j ∈ Finset.range Q, Δ / ((1 + A * t j) * (1 + A * t (j + 1)))) =
      (1 / A) * (1 - 1 / (1 + A / 4)) ∧
    (400 / 401 : ℝ) * (Real.log (1 + A / 4) / A) ≤ ∑ j ∈ Finset.range Q, Δ / (1 + A * t (j + 1)) ∧
    (∑ j ∈ Finset.range Q, Δ / (1 + A * t j)) ≤ (401 / 400 : ℝ) * (Real.log (1 + A / 4) / A) := by
  intro Δ t
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by linarith
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hAΔ : A * Δ ≤ 1 / 400 := by
    dsimp only [Δ]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have htQ : t Q = 1 / 4 := by dsimp only [t, Δ]; field_simp [hQ_pos.ne']
  have hratio_step : ∀ j : ℕ, 1 + A * t (j + 1) ≤ (401 / 400 : ℝ) * (1 + A * t j) := fun j => by
    have htd : t (j + 1) = t j + Δ := by dsimp only [t]; push_cast; ring
    have hnn : 0 ≤ A * t j := by dsimp only [t]; positivity
    rw [htd]; nlinarith only [hAΔ, hnn]
  have htel_I : (∑ j ∈ Finset.range Q, Δ / ((1 + A * t j) * (1 + A * t (j + 1)))) =
      (1 / A) * (1 - 1 / (1 + A / 4)) := by
    have hpt : ∀ j : ℕ, Δ / ((1 + A * t j) * (1 + A * t (j + 1))) =
        (1 / A) * (1 / (1 + A * t j) - 1 / (1 + A * t (j + 1))) := fun j => by
      have h1 : 0 < 1 + A * t j := by dsimp only [t]; positivity
      have h2 : 0 < 1 + A * t (j + 1) := by dsimp only [t]; positivity
      have htd : t (j + 1) - t j = Δ := by dsimp only [t]; push_cast; ring
      field_simp [h1.ne', h2.ne', (by linarith : A ≠ 0)]; rw [← htd]; ring
    simp_rw [hpt]
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j => 1 / (1 + A * t j)) Q]
    simp only [t, Nat.cast_zero, zero_mul, mul_zero, add_zero, div_one]
    rw [show (Q : ℝ) * Δ = 1 / 4 from htQ]; ring
  have hlog_tel : (∑ j ∈ Finset.range Q, (Real.log (1 + A * t (j + 1)) - Real.log (1 + A * t j))) =
      Real.log (1 + A / 4) := by
    rw [Finset.sum_range_sub (fun j => Real.log (1 + A * t j)) Q]
    simp only [t, Nat.cast_zero, zero_mul, mul_zero, add_zero, Real.log_one, sub_zero]
    rw [show (Q : ℝ) * Δ = 1 / 4 from htQ]; ring_nf
  have htel_J_lo : (400 / 401 : ℝ) * (Real.log (1 + A / 4) / A) ≤ ∑ j ∈ Finset.range Q, Δ / (1 + A * t (j + 1)) := by
    have hpt : ∀ j ∈ Finset.range Q,
        (400 / 401 : ℝ) * ((Real.log (1 + A * t (j + 1)) - Real.log (1 + A * t j)) / A) ≤
        Δ / (1 + A * t (j + 1)) := fun j _ => by
      have h1 : 0 < 1 + A * t j := by dsimp only [t]; positivity
      have h2 : 0 < 1 + A * t (j + 1) := by dsimp only [t]; positivity
      have htd : t (j + 1) = t j + Δ := by dsimp only [t]; push_cast; ring
      have hdiv : (1 + A * t (j + 1)) / (1 + A * t j) - 1 = A * Δ / (1 + A * t j) := by
        rw [htd]; field_simp [h1.ne']; ring
      have hlog_ub : Real.log (1 + A * t (j + 1)) - Real.log (1 + A * t j) ≤ A * Δ / (1 + A * t j) := by
        rw [← Real.log_div h2.ne' h1.ne']
        exact (Real.log_le_sub_one_of_pos (div_pos h2 h1)).trans_eq hdiv
      have hdivA : (Real.log (1 + A * t (j + 1)) - Real.log (1 + A * t j)) / A ≤ Δ / (1 + A * t j) := by
        rw [div_le_iff₀ (by linarith : 0 < A)]; exact hlog_ub.trans_eq (by ring)
      have hstep : (400 / 401 : ℝ) * (Δ / (1 + A * t j)) ≤ Δ / (1 + A * t (j + 1)) := by
        rw [← mul_div_assoc, div_le_div_iff₀ h1 h2]; nlinarith only [hratio_step j, hΔ_pos]
      exact (mul_le_mul_of_nonneg_left hdivA (by norm_num)).trans hstep
    have hsum := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum] at hsum; simp_rw [div_eq_mul_inv] at hsum
    rw [← Finset.sum_mul, hlog_tel, ← div_eq_mul_inv] at hsum; exact hsum
  have htel_J_hi : (∑ j ∈ Finset.range Q, Δ / (1 + A * t j)) ≤ (401 / 400 : ℝ) * (Real.log (1 + A / 4) / A) := by
    have hpt : ∀ j ∈ Finset.range Q,
        Δ / (1 + A * t j) ≤ (401 / 400 : ℝ) * ((Real.log (1 + A * t (j + 1)) - Real.log (1 + A * t j)) / A) := fun j _ => by
      have h1 : 0 < 1 + A * t j := by dsimp only [t]; positivity
      have h2 : 0 < 1 + A * t (j + 1) := by dsimp only [t]; positivity
      have htd : t (j + 1) = t j + Δ := by dsimp only [t]; push_cast; ring
      have hdiv : 1 - ((1 + A * t (j + 1)) / (1 + A * t j))⁻¹ = A * Δ / (1 + A * t (j + 1)) := by
        rw [htd] at h2 ⊢; field_simp [h1.ne', h2.ne']; ring
      have hlog_lb : A * Δ / (1 + A * t (j + 1)) ≤ Real.log (1 + A * t (j + 1)) - Real.log (1 + A * t j) := by
        rw [← Real.log_div h2.ne' h1.ne']
        exact hdiv.symm ▸ Real.one_sub_inv_le_log_of_pos (div_pos h2 h1)
      have hdivA : Δ / (1 + A * t (j + 1)) ≤ (Real.log (1 + A * t (j + 1)) - Real.log (1 + A * t j)) / A := by
        rw [le_div_iff₀ (by linarith : 0 < A)]
        exact (by ring : Δ / (1 + A * t (j + 1)) * A = A * Δ / (1 + A * t (j + 1))).trans_le hlog_lb
      have hstep : Δ / (1 + A * t j) ≤ (401 / 400 : ℝ) * (Δ / (1 + A * t (j + 1))) := by
        rw [← mul_div_assoc, div_le_div_iff₀ h1 h2]; nlinarith only [hratio_step j, hΔ_pos]
      exact hstep.trans (mul_le_mul_of_nonneg_left hdivA (by norm_num))
    have hsum := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum] at hsum; simp_rw [div_eq_mul_inv] at hsum
    rw [← Finset.sum_mul, hlog_tel, ← div_eq_mul_inv] at hsum; exact hsum
  exact ⟨hratio_step, htel_I, htel_J_lo, htel_J_hi⟩

private lemma wt1_block_decomp_gen {W R Q : ℕ} {A cW CW : ℝ}
    (hA : 100 ≤ A) (hQ_ge : 100 * A ≤ (Q : ℝ)) (hR2 : 2 ≤ R)
    (hcW_pos : 0 < cW) (hcW_le1 : cW ≤ 1)
    (hΔL : 2 ≤ (1 / (4 * (Q : ℝ))) * Real.log (R : ℝ))
    (hsqf : ∀ u : ℕ, 1 ≤ u → |TZPS.sqfHarmonic W u - cW * Real.log (u : ℝ)| ≤ CW) :
    let Δ : ℝ := 1 / (4 * (Q : ℝ))
    let t : ℕ → ℝ := fun j => (j : ℝ) * Δ
    let u : ℕ → ℕ := fun j => ⌊(R : ℝ) ^ (t j)⌋₊
    let L : ℝ := Real.log (R : ℝ)
    (TZPS.I1 W A R = (TZPS.wt1 W A R 1) ^ 2 / ((1 : ℕ).totient : ℝ) +
      ∑ j ∈ Finset.range Q, ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ)) ∧
    (TZPS.J1 W A R = TZPS.wt1 W A R 1 / ((1 : ℕ).totient : ℝ) +
      ∑ j ∈ Finset.range Q, ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), TZPS.wt1 W A R d / (d.totient : ℝ)) ∧
    (∀ j < Q, (cW * Δ * L - (2 * CW + 2)) / (1 + A * t (j + 1)) ^ 2 ≤
      ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ)) ∧
    (∀ j < Q, (∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ)) ≤
      (cW * Δ * L + (2 * CW + 2)) / (1 + A * t j) ^ 2) ∧
    (∀ j < Q, (cW * Δ * L - (2 * CW + 2)) / (1 + A * t (j + 1)) ≤
      ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), TZPS.wt1 W A R d / (d.totient : ℝ)) ∧
    (∀ j < Q, (∑ d ∈ Finset.Ioc (u j) (u (j + 1)), TZPS.wt1 W A R d / (d.totient : ℝ)) ≤
      (cW * Δ * L + (2 * CW + 2)) / (1 + A * t j)) := by
  intro Δ t u L
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by linarith
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have htQ : t Q = 1 / 4 := by dsimp only [t, Δ]; field_simp [hQ_pos.ne']
  have hu0 : u 0 = 1 := by simp [u, t]
  have hu_mono : ∀ j ≤ Q, u j ≤ u (j + 1) := fun j _ =>
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ R by omega))
      (by dsimp only [t]; push_cast; nlinarith only [hΔ_pos]))
  have hu_ge1 : ∀ j, 1 ≤ u j := fun j =>
    Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow (by exact_mod_cast (show 1 ≤ R by omega)) (by dsimp only [t]; positivity))
  have hu_le_R : ∀ j ≤ Q, u j ≤ R := fun j hj => by
    have htj : t j ≤ 1 := by
      have : t j ≤ t Q := by dsimp only [t]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hΔ_pos.le
      linarith only [this, htQ]
    have h1 : (R : ℝ) ^ (t j) ≤ (R : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ R by omega)) htj
    exact Nat.floor_le_of_le (by exact_mod_cast h1)
  have hpart : ∀ (f : ℕ → ℝ), (∀ d, u Q < d → d ≤ R → f d = 0) →
      (∑ d ∈ Finset.Icc 1 R, f d) = f 1 + ∑ j ∈ Finset.range Q, ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), f d := by
    intro f hf0
    have hIcc_eq : (∑ d ∈ Finset.Icc 1 R, f d) = ∑ d ∈ Finset.Icc 1 (u Q), f d := by
      symm
      refine Finset.sum_subset (fun d hd => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1, (Finset.mem_Icc.mp hd).2.trans (hu_le_R Q le_rfl)⟩) fun d hd hnd => ?_
      have hd1 := (Finset.mem_Icc.mp hd).1
      have hdR := (Finset.mem_Icc.mp hd).2
      have hgt : u Q < d := by by_contra hle; exact hnd (Finset.mem_Icc.mpr ⟨hd1, by omega⟩)
      exact hf0 d hgt hdR
    rw [hIcc_eq]
    have hind : ∀ k ≤ Q, (∑ d ∈ Finset.Icc 1 (u k), f d) = f 1 + ∑ j ∈ Finset.range k, ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), f d := by
      intro k
      induction k with
      | zero => intro _; rw [hu0]; simp
      | succ k ih =>
        intro hk
        rw [Finset.sum_range_succ, ← add_assoc, ← ih (Nat.le_of_succ_le hk)]
        have hdisj : Disjoint (Finset.Icc 1 (u k)) (Finset.Ioc (u k) (u (k + 1))) := by
          rw [Finset.disjoint_left]; intro d h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
        have hunion : Finset.Icc 1 (u (k + 1)) = Finset.Icc 1 (u k) ∪ Finset.Ioc (u k) (u (k + 1)) := by
          ext d; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
          have hle := hu_mono k (Nat.le_of_succ_le hk); have h1 := hu_ge1 k; omega
        rw [hunion, Finset.sum_union hdisj]
    exact hind Q le_rfl
  have hwt_zero_gt : ∀ d, u Q < d → TZPS.wt1 W A R d = 0 := fun d hgt => by
    unfold TZPS.wt1
    split_ifs with h
    · exfalso
      have h1 : d ≤ ⌊(R : ℝ) ^ (1 / 4 : ℝ)⌋₊ := Nat.le_floor h.2.1
      have h2 : u Q = ⌊(R : ℝ) ^ (1 / 4 : ℝ)⌋₊ := by dsimp only [u]; rw [htQ]
      omega
    · rfl
  have hI1_eq : TZPS.I1 W A R = (TZPS.wt1 W A R 1) ^ 2 / ((1 : ℕ).totient : ℝ) +
      ∑ j ∈ Finset.range Q, ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ) :=
    hpart _ fun d hgt _ => by rw [hwt_zero_gt d hgt]; simp
  have hJ1_eq : TZPS.J1 W A R = TZPS.wt1 W A R 1 / ((1 : ℕ).totient : ℝ) +
      ∑ j ∈ Finset.range Q, ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), TZPS.wt1 W A R d / (d.totient : ℝ) :=
    hpart _ fun d hgt _ => by rw [hwt_zero_gt d hgt]; simp
  have hwt_blk : ∀ j < Q, ∀ d ∈ Finset.Ioc (u j) (u (j + 1)), Squarefree d → Nat.Coprime d W →
      1 / (1 + A * t (j + 1)) ≤ TZPS.wt1 W A R d ∧ TZPS.wt1 W A R d ≤ 1 / (1 + A * t j) := by
    intro j hjQ d hd hsq hcop
    have hdu1 : u j < d := (Finset.mem_Ioc.mp hd).1
    have hdu2 : d ≤ u (j + 1) := (Finset.mem_Ioc.mp hd).2
    have hd1 : 1 ≤ d := by have := hu_ge1 j; omega
    have hd_gt : (R : ℝ) ^ (t j) < (d : ℝ) := by
      have h1 : (R : ℝ) ^ (t j) < (u j : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (u j : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hdu1
      linarith
    have hd_le : (d : ℝ) ≤ (R : ℝ) ^ (t (j + 1)) :=
      (by exact_mod_cast hdu2 : (d : ℝ) ≤ (u (j + 1) : ℝ)).trans (Nat.floor_le (by positivity))
    have ht_le : t (j + 1) ≤ 1 / 4 := by
      rw [← htQ]; dsimp only [t]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjQ) hΔ_pos.le
    have hd_r14 : (d : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ) :=
      hd_le.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ R by omega)) ht_le)
    have hwt_val : TZPS.wt1 W A R d = 1 / (1 + A * (Real.log (d : ℝ) / L)) := by
      unfold TZPS.wt1
      have hcond : 1 ≤ d ∧ (d : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ) ∧ Squarefree d ∧ Nat.Coprime d W :=
        ⟨hd1, hd_r14, hsq, hcop⟩
      split_ifs with hc
      · rfl
      · exact absurd hcond hc
    rw [hwt_val]
    have hlog_lo : t j ≤ Real.log (d : ℝ) / L := by
      rw [le_div_iff₀ hL_pos]
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hR_pos _) hd_gt.le
      rwa [Real.log_rpow hR_pos] at h1
    have hlog_hi : Real.log (d : ℝ) / L ≤ t (j + 1) := by
      rw [div_le_iff₀ hL_pos]
      have h1 := Real.log_le_log (by exact_mod_cast hd1) hd_le
      rwa [Real.log_rpow hR_pos] at h1
    have hden_d : 0 < 1 + A * (Real.log (d : ℝ) / L) := by
      have : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1); positivity
    constructor
    · refine div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hden_d ?_
      have := mul_le_mul_of_nonneg_left hlog_hi (by linarith : 0 ≤ A); linarith
    · refine div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by dsimp only [t]; positivity) ?_
      have := mul_le_mul_of_nonneg_left hlog_lo (by linarith : 0 ≤ A); linarith
  have hblk_cnt : ∀ j < Q, |TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j) - cW * Δ * L| ≤ 2 * CW + 2 := by
    intro j hjQ
    have h1 := hsqf (u (j + 1)) (hu_ge1 (j + 1))
    have h2 := hsqf (u j) (hu_ge1 j)
    have hlog_u : ∀ k, k ≤ Q → |Real.log (u k : ℝ) - t k * L| ≤ 1 := fun k _ => by
      have hge1_r : (1 : ℝ) ≤ (R : ℝ) ^ (t k) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ R by omega)) (by dsimp only [t]; positivity)
      have hle : (u k : ℝ) ≤ (R : ℝ) ^ (t k) := Nat.floor_le (by positivity)
      have hgt : (R : ℝ) ^ (t k) / 2 ≤ (u k : ℝ) := by
        have hlt : (R : ℝ) ^ (t k) - 1 < (u k : ℝ) := Nat.sub_one_lt_floor _
        have hu1 : (1 : ℝ) ≤ (u k : ℝ) := by exact_mod_cast hu_ge1 k
        linarith
      have hl_hi : Real.log (u k : ℝ) ≤ t k * L := by
        have := Real.log_le_log (by exact_mod_cast hu_ge1 k) hle
        rwa [Real.log_rpow hR_pos] at this
      have hl_lo : t k * L - Real.log 2 ≤ Real.log (u k : ℝ) := by
        have := Real.log_le_log (by positivity) hgt
        rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hR_pos] at this
        exact this
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have := Real.log_le_log (by norm_num) h2e; rwa [Real.log_exp] at this
      rw [abs_le]; constructor <;> linarith
    have hlu1 := hlog_u (j + 1) hjQ
    have hlu0 := hlog_u j (Nat.le_of_lt hjQ)
    have htdiff : t (j + 1) * L - t j * L = Δ * L := by dsimp only [t]; push_cast; ring
    have hdiff_log : |Real.log (u (j + 1) : ℝ) - Real.log (u j : ℝ) - Δ * L| ≤ 2 := by
      rw [abs_le] at hlu1 hlu0 ⊢; constructor <;> linarith
    have hcW_diff : |cW * (Real.log (u (j + 1) : ℝ) - Real.log (u j : ℝ) - Δ * L)| ≤ 2 := by
      rw [abs_mul, abs_of_pos hcW_pos]; nlinarith [abs_nonneg (Real.log (u (j + 1) : ℝ) - Real.log (u j : ℝ) - Δ * L)]
    rw [abs_le] at h1 h2 hcW_diff ⊢
    constructor <;> linarith
  have hsqf_diff : ∀ j < Q, TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j) =
      ∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W), (1 : ℝ) / (d.totient : ℝ) := by
    intro j hjQ
    unfold TZPS.sqfHarmonic
    have hdisj : Disjoint ((Finset.Icc 1 (u j)).filter (fun d => Squarefree d ∧ Nat.Coprime d W))
        ((Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W)) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    have hunion : (Finset.Icc 1 (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W) =
        (Finset.Icc 1 (u j)).filter (fun d => Squarefree d ∧ Nat.Coprime d W) ∪
        (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W) := by
      ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
      have hle := hu_mono j (Nat.le_of_lt hjQ); have h1 := hu_ge1 j
      constructor
      · rintro ⟨⟨hd1, hd2⟩, h3⟩
        by_cases h : d ≤ u j
        · left; exact ⟨⟨hd1, h⟩, h3⟩
        · right; exact ⟨⟨by omega, hd2⟩, h3⟩
      · rintro (⟨⟨hd1, hd2⟩, h3⟩ | ⟨⟨hd1, hd2⟩, h3⟩)
        · exact ⟨⟨hd1, hd2.trans hle⟩, h3⟩
        · exact ⟨⟨by omega, hd2⟩, h3⟩
    rw [hunion, Finset.sum_union hdisj]; ring
  have hfilter_I : ∀ j < Q, (∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ)) =
      ∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W),
        (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ) := fun j _ => by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnd => ?_
    have hnot : ¬ (Squarefree d ∧ Nat.Coprime d W) := fun h => hnd (Finset.mem_filter.mpr ⟨hd, h⟩)
    have h0 : TZPS.wt1 W A R d = 0 := by unfold TZPS.wt1; split_ifs with hc; exact absurd ⟨hc.2.2.1, hc.2.2.2⟩ hnot; rfl
    rw [h0]; simp
  have hfilter_J : ∀ j < Q, (∑ d ∈ Finset.Ioc (u j) (u (j + 1)), TZPS.wt1 W A R d / (d.totient : ℝ)) =
      ∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W),
        TZPS.wt1 W A R d / (d.totient : ℝ) := fun j _ => by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnd => ?_
    have hnot : ¬ (Squarefree d ∧ Nat.Coprime d W) := fun h => hnd (Finset.mem_filter.mpr ⟨hd, h⟩)
    have h0 : TZPS.wt1 W A R d = 0 := by unfold TZPS.wt1; split_ifs with hc; exact absurd ⟨hc.2.2.1, hc.2.2.2⟩ hnot; rfl
    rw [h0]; simp
  refine ⟨hI1_eq, hJ1_eq, fun j hjQ => ?_, fun j hjQ => ?_, fun j hjQ => ?_, fun j hjQ => ?_⟩
  · rw [hfilter_I j hjQ]
    have h1 : (1 / (1 + A * t (j + 1)) ^ 2) * (TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j)) ≤
        ∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W),
          (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ) := by
      rw [hsqf_diff j hjQ, Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨hdI, hsq, hcop⟩ := Finset.mem_filter.mp hd
      have hsq_le := pow_le_pow_left₀ (by dsimp only [t]; positivity) (hwt_blk j hjQ d hdI hsq hcop).1 2
      rw [one_div_pow] at hsq_le
      have hre : 1 / (1 + A * t (j + 1)) ^ 2 * (1 / (d.totient : ℝ)) = (1 / (1 + A * t (j + 1)) ^ 2) / (d.totient : ℝ) := by ring
      rw [hre]
      exact div_le_div_of_nonneg_right hsq_le (Nat.cast_nonneg _)
    have hcnt := (abs_le.mp (hblk_cnt j hjQ)).1
    have h2 := mul_le_mul_of_nonneg_left (by linarith : cW * Δ * L - (2 * CW + 2) ≤ TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j))
      (by dsimp only [t]; positivity : 0 ≤ 1 / (1 + A * t (j + 1)) ^ 2)
    exact (one_div_mul_eq_div ((1 + A * t (j + 1)) ^ 2) (cW * Δ * L - (2 * CW + 2))).symm.le.trans (h2.trans h1)
  · rw [hfilter_I j hjQ]
    have h1 : (∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W),
          (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ)) ≤
        (1 / (1 + A * t j) ^ 2) * (TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j)) := by
      rw [hsqf_diff j hjQ, Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨hdI, hsq, hcop⟩ := Finset.mem_filter.mp hd
      have hsq_le := pow_le_pow_left₀ (TZPS.wt1_nonneg (by linarith) hR2) (hwt_blk j hjQ d hdI hsq hcop).2 2
      rw [one_div_pow] at hsq_le
      have hre : 1 / (1 + A * t j) ^ 2 * (1 / (d.totient : ℝ)) = (1 / (1 + A * t j) ^ 2) / (d.totient : ℝ) := by ring
      rw [hre]
      exact div_le_div_of_nonneg_right hsq_le (Nat.cast_nonneg _)
    have hcnt := (abs_le.mp (hblk_cnt j hjQ)).2
    have h2 := mul_le_mul_of_nonneg_left (by linarith : TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j) ≤ cW * Δ * L + (2 * CW + 2))
      (by dsimp only [t]; positivity : 0 ≤ 1 / (1 + A * t j) ^ 2)
    exact h1.trans (h2.trans_eq (one_div_mul_eq_div _ _))
  · rw [hfilter_J j hjQ]
    have h1 : (1 / (1 + A * t (j + 1))) * (TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j)) ≤
        ∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W),
          TZPS.wt1 W A R d / (d.totient : ℝ) := by
      rw [hsqf_diff j hjQ, Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨hdI, hsq, hcop⟩ := Finset.mem_filter.mp hd
      have hre : 1 / (1 + A * t (j + 1)) * (1 / (d.totient : ℝ)) = (1 / (1 + A * t (j + 1))) / (d.totient : ℝ) := by ring
      rw [hre]
      exact div_le_div_of_nonneg_right (hwt_blk j hjQ d hdI hsq hcop).1 (Nat.cast_nonneg _)
    have hcnt := (abs_le.mp (hblk_cnt j hjQ)).1
    have h2 := mul_le_mul_of_nonneg_left (by linarith : cW * Δ * L - (2 * CW + 2) ≤ TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j))
      (by dsimp only [t]; positivity : 0 ≤ 1 / (1 + A * t (j + 1)))
    exact (one_div_mul_eq_div (1 + A * t (j + 1)) (cW * Δ * L - (2 * CW + 2))).symm.le.trans (h2.trans h1)
  · rw [hfilter_J j hjQ]
    have h1 : (∑ d ∈ (Finset.Ioc (u j) (u (j + 1))).filter (fun d => Squarefree d ∧ Nat.Coprime d W),
          TZPS.wt1 W A R d / (d.totient : ℝ)) ≤
        (1 / (1 + A * t j)) * (TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j)) := by
      rw [hsqf_diff j hjQ, Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨hdI, hsq, hcop⟩ := Finset.mem_filter.mp hd
      have hre : 1 / (1 + A * t j) * (1 / (d.totient : ℝ)) = (1 / (1 + A * t j)) / (d.totient : ℝ) := by ring
      rw [hre]
      exact div_le_div_of_nonneg_right (hwt_blk j hjQ d hdI hsq hcop).2 (Nat.cast_nonneg _)
    have hcnt := (abs_le.mp (hblk_cnt j hjQ)).2
    have h2 := mul_le_mul_of_nonneg_left (by linarith : TZPS.sqfHarmonic W (u (j + 1)) - TZPS.sqfHarmonic W (u j) ≤ cW * Δ * L + (2 * CW + 2))
      (by dsimp only [t]; positivity : 0 ≤ 1 / (1 + A * t j))
    exact h1.trans (h2.trans_eq (one_div_mul_eq_div _ _))

/-- Uniform asymptotic bounds for `I1 W A R` and `J1 W A R` whenever `sqfHarmonic W u`
approximates `cW * log u` within `CW` and `log R` dominates `A * Q * (CW + 1) / cW`. -/
lemma wt1_I1_J1_uniform_bounds {W R : ℕ} {A cW CW : ℝ}
    (hA : 100 ≤ A) (hR2 : 2 ≤ R)
    (hcW_pos : 0 < cW) (hcW_le1 : cW ≤ 1) (hCW : 0 ≤ CW)
    (hsqf : ∀ u : ℕ, 1 ≤ u → |TZPS.sqfHarmonic W u - cW * Real.log (u : ℝ)| ≤ CW)
    (hL1 : 8 * ((Nat.ceil (100 * A) : ℕ) : ℝ) ≤ Real.log (R : ℝ))
    (hL2 : 10 * A * (((Nat.ceil (100 * A) : ℕ) : ℝ) * (2 * CW + 2) + 1) / cW ≤ Real.log (R : ℝ)) :
    cW * Real.log (R : ℝ) / (2 * A) ≤ TZPS.I1 W A R ∧
    TZPS.I1 W A R ≤ 2 * cW * Real.log (R : ℝ) / A ∧
    cW * Real.log (R : ℝ) * Real.log (1 + A / 4) / (2 * A) ≤ TZPS.J1 W A R ∧
    TZPS.J1 W A R ≤ 2 * cW * Real.log (R : ℝ) * Real.log (1 + A / 4) / A := by
  set Q : ℕ := Nat.ceil (100 * A)
  have hQ_ge : 100 * A ≤ (Q : ℝ) := Nat.le_ceil (100 * A)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by linarith
  set Δ : ℝ := 1 / (4 * (Q : ℝ))
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  set L : ℝ := Real.log (R : ℝ)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hΔL : 2 ≤ Δ * L := by
    dsimp only [Δ, L]; rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  have herr_small : (Q : ℝ) * (2 * CW + 2) + 1 ≤ cW * L / (10 * A) := by
    have h1 := (div_le_iff₀ hcW_pos).mp hL2
    rw [le_div_iff₀ (by positivity)]
    linarith
  set t : ℕ → ℝ := fun j => (j : ℝ) * Δ
  set u : ℕ → ℕ := fun j => ⌊(R : ℝ) ^ (t j)⌋₊
  obtain ⟨hratio_step, htel_I, htel_J_lo, htel_J_hi⟩ := wt1_telescoping_sums hA Q hQ_ge
  obtain ⟨hI1_eq, hJ1_eq, hI_blk_lo, hI_blk_hi, hJ_blk_lo, hJ_blk_hi⟩ :=
    wt1_block_decomp_gen hA hQ_ge hR2 hcW_pos hcW_le1 hΔL hsqf
  change ∀ j : ℕ, 1 + A * t (j + 1) ≤ (401 / 400 : ℝ) * (1 + A * t j) at hratio_step
  change (∑ j ∈ Finset.range Q, Δ / ((1 + A * t j) * (1 + A * t (j + 1)))) = (1 / A) * (1 - 1 / (1 + A / 4)) at htel_I
  change (400 / 401 : ℝ) * (Real.log (1 + A / 4) / A) ≤ ∑ j ∈ Finset.range Q, Δ / (1 + A * t (j + 1)) at htel_J_lo
  change (∑ j ∈ Finset.range Q, Δ / (1 + A * t j)) ≤ (401 / 400 : ℝ) * (Real.log (1 + A / 4) / A) at htel_J_hi
  change TZPS.I1 W A R = (TZPS.wt1 W A R 1) ^ 2 / ((1 : ℕ).totient : ℝ) +
      ∑ j ∈ Finset.range Q, ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ) at hI1_eq
  change TZPS.J1 W A R = TZPS.wt1 W A R 1 / ((1 : ℕ).totient : ℝ) +
      ∑ j ∈ Finset.range Q, ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), TZPS.wt1 W A R d / (d.totient : ℝ) at hJ1_eq
  change ∀ j < Q, (cW * Δ * L - (2 * CW + 2)) / (1 + A * t (j + 1)) ^ 2 ≤
      ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ) at hI_blk_lo
  change ∀ j < Q, (∑ d ∈ Finset.Ioc (u j) (u (j + 1)), (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ)) ≤
      (cW * Δ * L + (2 * CW + 2)) / (1 + A * t j) ^ 2 at hI_blk_hi
  change ∀ j < Q, (cW * Δ * L - (2 * CW + 2)) / (1 + A * t (j + 1)) ≤
      ∑ d ∈ Finset.Ioc (u j) (u (j + 1)), TZPS.wt1 W A R d / (d.totient : ℝ) at hJ_blk_lo
  change ∀ j < Q, (∑ d ∈ Finset.Ioc (u j) (u (j + 1)), TZPS.wt1 W A R d / (d.totient : ℝ)) ≤
      (cW * Δ * L + (2 * CW + 2)) / (1 + A * t j) at hJ_blk_hi
  have hwt1_at1 : TZPS.wt1 W A R 1 = 1 := by
    unfold TZPS.wt1
    have hcond : 1 ≤ (1 : ℕ) ∧ ((1 : ℕ) : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ) ∧ Squarefree 1 ∧ Nat.Coprime 1 W :=
      ⟨le_rfl, by simpa only [Nat.cast_one] using Real.one_le_rpow (by exact_mod_cast (show 1 ≤ R by omega)) (by norm_num),
        squarefree_one, Nat.coprime_one_left W⟩
    split_ifs with hc
    · simp
    · exact absurd hcond hc
  have h1A4 : (25 / 26 : ℝ) ≤ 1 - 1 / (1 + A / 4) := by
    have : 1 / (1 + A / 4) ≤ 1 / 26 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) (by linarith)
    linarith
  have hlogA4 : (1 : ℝ) ≤ Real.log (1 + A / 4) := by
    have h3 : (3 : ℝ) ≤ 1 + A / 4 := by linarith
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact le_of_lt ((Real.lt_log_iff_exp_lt (by linarith)).mpr (lt_of_lt_of_le he3 h3))
  have herr_J : (Q : ℝ) * (2 * CW + 2) + 1 ≤ cW * L * Real.log (1 + A / 4) / (10 * A) := by
    have h1 := mul_le_mul_of_nonneg_left hlogA4 (by positivity : 0 ≤ cW * L / (10 * A))
    have hre : cW * L / (10 * A) * Real.log (1 + A / 4) = cW * L * Real.log (1 + A / 4) / (10 * A) := by ring
    linarith only [herr_small, h1, hre]
  have hI_lo : cW * L / (2 * A) ≤ TZPS.I1 W A R := by
    rw [hI1_eq]
    have hsum := Finset.sum_le_sum fun j hj => hI_blk_lo j (Finset.mem_range.mp hj)
    have hsub_s : cW * L * (400 / 401 : ℝ) * ((1 / A) * (1 - 1 / (1 + A / 4))) - (Q : ℝ) * (2 * CW + 2) ≤
        ∑ j ∈ Finset.range Q, (cW * Δ * L - (2 * CW + 2)) / (1 + A * t (j + 1)) ^ 2 := by
      have hpt : ∀ j ∈ Finset.range Q,
          cW * L * (400 / 401 : ℝ) * (Δ / ((1 + A * t j) * (1 + A * t (j + 1)))) - (2 * CW + 2) ≤
          (cW * Δ * L - (2 * CW + 2)) / (1 + A * t (j + 1)) ^ 2 := fun j _ => by
        rw [sub_div]
        have hpos1 : 0 < 1 + A * t j := by dsimp only [t]; positivity
        have hpos2 : 0 < 1 + A * t (j + 1) := by dsimp only [t]; positivity
        have h1 : 1 ≤ (1 + A * t (j + 1)) ^ 2 := by
          have hnn : 0 ≤ A * t (j + 1) := by dsimp only [t]; positivity
          nlinarith only [hnn]
        have herr : (2 * CW + 2) / (1 + A * t (j + 1)) ^ 2 ≤ 2 * CW + 2 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith only [h1, hCW]
        have hstep : (400 / 401 : ℝ) / ((1 + A * t j) * (1 + A * t (j + 1))) ≤ 1 / (1 + A * t (j + 1)) ^ 2 := by
          rw [div_le_div_iff₀ (mul_pos hpos1 hpos2) (pow_pos hpos2 2)]; nlinarith only [hratio_step j, hpos2]
        have hm := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ cW * Δ * L)
        have hre1 : cW * Δ * L * ((400 / 401 : ℝ) / ((1 + A * t j) * (1 + A * t (j + 1)))) =
            cW * L * (400 / 401 : ℝ) * (Δ / ((1 + A * t j) * (1 + A * t (j + 1)))) := by ring
        have hre2 : cW * Δ * L * (1 / (1 + A * t (j + 1)) ^ 2) = cW * Δ * L / (1 + A * t (j + 1)) ^ 2 := by ring
        linarith only [hm, hre1, hre2, herr]
      have hs := Finset.sum_le_sum hpt
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htel_I, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
      exact hs
    have h1_nn : (0 : ℝ) ≤ (TZPS.wt1 W A R 1) ^ 2 / ((1 : ℕ).totient : ℝ) := by positivity
    have hmain_lo : cW * L * (9 / 10 : ℝ) / A ≤ cW * L * (400 / 401 : ℝ) * ((1 / A) * (1 - 1 / (1 + A / 4))) := by
      have hm := mul_le_mul_of_nonneg_left h1A4 (by positivity : 0 ≤ cW * L * (400 / 401 : ℝ) * (1 / A))
      have hre : cW * L * (400 / 401 : ℝ) * (1 / A) * (25 / 26) = (10000 / 10426 : ℝ) * (cW * L / A) := by ring
      have hre2 : cW * L * (400 / 401 : ℝ) * ((1 / A) * (1 - 1 / (1 + A / 4))) =
          cW * L * (400 / 401 : ℝ) * (1 / A) * (1 - 1 / (1 + A / 4)) := by ring
      have hre3 : cW * L * (9 / 10 : ℝ) / A = (9 / 10 : ℝ) * (cW * L / A) := by ring
      have hpos : 0 ≤ cW * L / A := by positivity
      linarith only [hm, hre, hre2, hre3, hpos]
    have hre3 : cW * L / (2 * A) = (1 / 2 : ℝ) * (cW * L / A) := by ring
    have hre4 : cW * L / (10 * A) = (1 / 10 : ℝ) * (cW * L / A) := by ring
    have hre5 : cW * L * (9 / 10 : ℝ) / A = (9 / 10 : ℝ) * (cW * L / A) := by ring
    have hpos : 0 ≤ cW * L / A := by positivity
    linarith only [hsum, hsub_s, h1_nn, hmain_lo, herr_small, hre3, hre4, hre5, hpos]
  have hI_hi : TZPS.I1 W A R ≤ 2 * cW * L / A := by
    rw [hI1_eq, hwt1_at1]; simp only [one_pow, Nat.totient_one, Nat.cast_one, div_one]
    have hsum := Finset.sum_le_sum fun j hj => hI_blk_hi j (Finset.mem_range.mp hj)
    have hhi_s : (∑ j ∈ Finset.range Q, (cW * Δ * L + (2 * CW + 2)) / (1 + A * t j) ^ 2) ≤
        cW * L * (401 / 400 : ℝ) * ((1 / A) * (1 - 1 / (1 + A / 4))) + (Q : ℝ) * (2 * CW + 2) := by
      have hpt : ∀ j ∈ Finset.range Q,
          (cW * Δ * L + (2 * CW + 2)) / (1 + A * t j) ^ 2 ≤
          cW * L * (401 / 400 : ℝ) * (Δ / ((1 + A * t j) * (1 + A * t (j + 1)))) + (2 * CW + 2) := fun j _ => by
        rw [add_div]
        have hpos1 : 0 < 1 + A * t j := by dsimp only [t]; positivity
        have hpos2 : 0 < 1 + A * t (j + 1) := by dsimp only [t]; positivity
        have h1 : 1 ≤ (1 + A * t j) ^ 2 := by
          have hnn : 0 ≤ A * t j := by dsimp only [t]; positivity
          nlinarith only [hnn]
        have herr : (2 * CW + 2) / (1 + A * t j) ^ 2 ≤ 2 * CW + 2 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith only [h1, hCW]
        have hstep : 1 / (1 + A * t j) ^ 2 ≤ (401 / 400 : ℝ) / ((1 + A * t j) * (1 + A * t (j + 1))) := by
          rw [div_le_div_iff₀ (pow_pos hpos1 2) (mul_pos hpos1 hpos2)]; nlinarith only [hratio_step j, hpos1]
        have hm := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ cW * Δ * L)
        have hre1 : cW * Δ * L * (1 / (1 + A * t j) ^ 2) = cW * Δ * L / (1 + A * t j) ^ 2 := by ring
        have hre2 : cW * Δ * L * ((401 / 400 : ℝ) / ((1 + A * t j) * (1 + A * t (j + 1)))) =
            cW * L * (401 / 400 : ℝ) * (Δ / ((1 + A * t j) * (1 + A * t (j + 1)))) := by ring
        linarith only [hm, hre1, hre2, herr]
      have hs := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, htel_I, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
      exact hs
    have hmain_hi : cW * L * (401 / 400 : ℝ) * ((1 / A) * (1 - 1 / (1 + A / 4))) ≤ (401 / 400 : ℝ) * (cW * L / A) := by
      have hle1 : 1 - 1 / (1 + A / 4) ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (1 + A / 4) by positivity]
      have hm := mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ cW * L * (401 / 400 : ℝ) * (1 / A))
      have hre1 : cW * L * (401 / 400 : ℝ) * ((1 / A) * (1 - 1 / (1 + A / 4))) =
          cW * L * (401 / 400 : ℝ) * (1 / A) * (1 - 1 / (1 + A / 4)) := by ring
      have hre2 : cW * L * (401 / 400 : ℝ) * (1 / A) * 1 = (401 / 400 : ℝ) * (cW * L / A) := by ring
      linarith only [hm, hre1, hre2]
    have hre3 : 2 * cW * L / A = 2 * (cW * L / A) := by ring
    have hre4 : cW * L / (10 * A) = (1 / 10 : ℝ) * (cW * L / A) := by ring
    have hpos : 0 ≤ cW * L / A := by positivity
    linarith only [hsum, hhi_s, hmain_hi, herr_small, hre3, hre4, hpos]
  have hJ_lo : cW * L * Real.log (1 + A / 4) / (2 * A) ≤ TZPS.J1 W A R := by
    rw [hJ1_eq]
    have hsum := Finset.sum_le_sum fun j hj => hJ_blk_lo j (Finset.mem_range.mp hj)
    have hlo_s : cW * L * ((400 / 401 : ℝ) * (Real.log (1 + A / 4) / A)) - (Q : ℝ) * (2 * CW + 2) ≤
        ∑ j ∈ Finset.range Q, (cW * Δ * L - (2 * CW + 2)) / (1 + A * t (j + 1)) := by
      have hpt : ∀ j ∈ Finset.range Q,
          cW * L * (Δ / (1 + A * t (j + 1))) - (2 * CW + 2) ≤
          (cW * Δ * L - (2 * CW + 2)) / (1 + A * t (j + 1)) := fun j _ => by
        rw [sub_div]
        have h1 : 1 ≤ 1 + A * t (j + 1) := by dsimp only [t]; linarith [show 0 ≤ A * t (j + 1) by positivity]
        have herr : (2 * CW + 2) / (1 + A * t (j + 1)) ≤ 2 * CW + 2 := by
          rw [div_le_iff₀ (by linarith)]; nlinarith only [h1, hCW]
        have hre : cW * L * (Δ / (1 + A * t (j + 1))) = cW * Δ * L / (1 + A * t (j + 1)) := by ring
        linarith only [herr, hre]
      have hs := Finset.sum_le_sum hpt
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
      have hm := mul_le_mul_of_nonneg_left htel_J_lo (by positivity : 0 ≤ cW * L)
      linarith only [hs, hm]
    have h1_nn : (0 : ℝ) ≤ TZPS.wt1 W A R 1 / ((1 : ℕ).totient : ℝ) := by positivity
    have hre1 : cW * L * ((400 / 401 : ℝ) * (Real.log (1 + A / 4) / A)) = (400 / 401 : ℝ) * (cW * L * Real.log (1 + A / 4) / A) := by ring
    have hre2 : cW * L * Real.log (1 + A / 4) / (2 * A) = (1 / 2 : ℝ) * (cW * L * Real.log (1 + A / 4) / A) := by ring
    have hre3 : cW * L * Real.log (1 + A / 4) / (10 * A) = (1 / 10 : ℝ) * (cW * L * Real.log (1 + A / 4) / A) := by ring
    have hpos : 0 ≤ cW * L * Real.log (1 + A / 4) / A := by positivity
    linarith only [hsum, hlo_s, h1_nn, herr_J, hre1, hre2, hre3, hpos]
  have hJ_hi : TZPS.J1 W A R ≤ 2 * cW * L * Real.log (1 + A / 4) / A := by
    rw [hJ1_eq, hwt1_at1]; simp only [Nat.totient_one, Nat.cast_one, div_one]
    have hsum := Finset.sum_le_sum fun j hj => hJ_blk_hi j (Finset.mem_range.mp hj)
    have hhi_s : (∑ j ∈ Finset.range Q, (cW * Δ * L + (2 * CW + 2)) / (1 + A * t j)) ≤
        cW * L * ((401 / 400 : ℝ) * (Real.log (1 + A / 4) / A)) + (Q : ℝ) * (2 * CW + 2) := by
      have hpt : ∀ j ∈ Finset.range Q,
          (cW * Δ * L + (2 * CW + 2)) / (1 + A * t j) ≤
          cW * L * (Δ / (1 + A * t j)) + (2 * CW + 2) := fun j _ => by
        rw [add_div]
        have h1 : 1 ≤ 1 + A * t j := by dsimp only [t]; linarith [show 0 ≤ A * t j by positivity]
        have herr : (2 * CW + 2) / (1 + A * t j) ≤ 2 * CW + 2 := by
          rw [div_le_iff₀ (by linarith)]; nlinarith only [h1, hCW]
        have hre : cW * L * (Δ / (1 + A * t j)) = cW * Δ * L / (1 + A * t j) := by ring
        linarith only [herr, hre]
      have hs := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
      have hm := mul_le_mul_of_nonneg_left htel_J_hi (by positivity : 0 ≤ cW * L)
      linarith only [hs, hm]
    have hre1 : cW * L * ((401 / 400 : ℝ) * (Real.log (1 + A / 4) / A)) = (401 / 400 : ℝ) * (cW * L * Real.log (1 + A / 4) / A) := by ring
    have hre2 : 2 * cW * L * Real.log (1 + A / 4) / A = 2 * (cW * L * Real.log (1 + A / 4) / A) := by ring
    have hre3 : cW * L * Real.log (1 + A / 4) / (10 * A) = (1 / 10 : ℝ) * (cW * L * Real.log (1 + A / 4) / A) := by ring
    have hpos : 0 ≤ cW * L * Real.log (1 + A / 4) / A := by positivity
    linarith only [hsum, hhi_s, herr_J, hre1, hre2, hre3, hpos]
  exact ⟨hI_lo, hI_hi, hJ_lo, hJ_hi⟩

/-! ### Tight (`1 - 10⁻⁶`) Markov bounds for uniform 1D product weights -/

def BoxSW {K : ℕ} (R W : ℕ) (S : Finset (Fin K)) : Finset (Fin K → ℕ) :=
  Fintype.piFinset (fun i : Fin K => if i ∈ S then TZPS.CoordSqf R W else {1})

noncomputable def wSW {K : ℕ} (W : ℕ) (A : ℝ) (R : ℕ) (S : Finset (Fin K)) (u : Fin K → ℕ) : ℝ :=
  ∏ i ∈ S, (TZPS.wt1 W A R (u i)) ^ 2 / ((u i).totient : ℝ)

noncomputable def pfInvSumM (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, (1 : ℝ) / ((p : ℝ) - 1)

private lemma wSW_nonneg {K W R : ℕ} (A : ℝ) (S : Finset (Fin K)) (u : Fin K → ℕ) :
    0 ≤ wSW W A R S u :=
  Finset.prod_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

private lemma sum_BoxSW_prod {K R W : ℕ} (S : Finset (Fin K)) (g : Fin K → ℕ → ℝ) :
    (∑ u ∈ BoxSW R W S, ∏ i ∈ S, g i (u i)) = ∏ i ∈ S, ∑ d ∈ TZPS.CoordSqf R W, g i d := by
  have hrew : (∑ u ∈ BoxSW R W S, ∏ i ∈ S, g i (u i)) =
      ∑ u ∈ BoxSW R W S, ∏ i : Fin K, (if i ∈ S then g i (u i) else 1) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.prod_filter]; congr 1; ext i; simp
  rw [hrew, BoxSW, ← Finset.prod_univ_sum (t := fun i : Fin K => if i ∈ S then TZPS.CoordSqf R W else {1})
    (f := fun (i : Fin K) (d : ℕ) => if i ∈ S then g i d else 1)]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin K => i ∈ S)]
  have hfeq : Finset.univ.filter (fun i : Fin K => i ∈ S) = S := by ext i; simp
  rw [hfeq]
  have h1 : (∏ i ∈ S, ∑ d ∈ (if i ∈ S then TZPS.CoordSqf R W else {1}), if i ∈ S then g i d else 1) =
      ∏ i ∈ S, ∑ d ∈ TZPS.CoordSqf R W, g i d :=
    Finset.prod_congr rfl fun i hi => by simp [hi]
  have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin K => ¬ i ∈ S),
        ∑ d ∈ (if i ∈ S then TZPS.CoordSqf R W else {1}), if i ∈ S then g i d else 1) = 1 :=
    Finset.prod_eq_one fun i hi => by
      have hni : ¬ i ∈ S := (Finset.mem_filter.mp hi).2
      simp [hni]
  rw [h1, h2, mul_one]

private lemma sum_BoxSW_wSW {K R W : ℕ} (A : ℝ) (S : Finset (Fin K)) :
    (∑ u ∈ BoxSW R W S, wSW W A R S u) = (TZPS.I1 W A R) ^ S.card := by
  unfold wSW
  rw [sum_BoxSW_prod S (fun _ d => (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ))]
  simp_rw [← TZPS.I1_eq_sum_CoordSqf]
  rw [Finset.prod_const]

private lemma sum_CoordSqf_dvd_prime_wt1_sq_le_M {W R p : ℕ} {A : ℝ}
    (hA : 0 ≤ A) (hR : 2 ≤ R) (hp : p.Prime) :
    (∑ d ∈ (TZPS.CoordSqf R W).filter (fun d => p ∣ d), (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ)) ≤
      (1 / ((p : ℝ) - 1)) * TZPS.I1 W A R := by
  have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have hpt : ∀ d ∈ (TZPS.CoordSqf R W).filter (fun d => p ∣ d),
      (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ) ≤
        (1 / ((p : ℝ) - 1)) * ((TZPS.wt1 W A R (d / p)) ^ 2 / ((d / p).totient : ℝ)) := fun d hd => by
    have hd' := TZPS.mem_CoordSqf_iff.mp (Finset.mem_filter.mp hd).1
    have hpd := (Finset.mem_filter.mp hd).2
    have hcop := TZPS.coprime_div_of_squarefree hd'.2.2.1 hpd
    have hmul : (d / p) * p = d := by rw [mul_comm]; exact Nat.mul_div_cancel' hpd
    have hwt : TZPS.wt1 W A R d ≤ TZPS.wt1 W A R (d / p) := by
      conv_lhs => rw [← hmul]
      exact TZPS.wt1_mul_le hA hR
    have hsq := pow_le_pow_left₀ (TZPS.wt1_nonneg hA hR) hwt 2
    have htot : (d.totient : ℝ) = ((p : ℝ) - 1) * ((d / p).totient : ℝ) := by
      have h1 : d.totient = p.totient * (d / p).totient := by
        conv_lhs => rw [← Nat.mul_div_cancel' hpd]; exact Nat.totient_mul hcop
      rw [h1, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
    rw [htot]
    have hdiv := div_le_div_of_nonneg_right hsq (mul_nonneg hp_pos.le (Nat.cast_nonneg ((d / p).totient)))
    exact hdiv.trans_eq (by rw [div_mul_eq_div_div]; ring)
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum, TZPS.I1_eq_sum_CoordSqf]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hinj : Set.InjOn (fun d : ℕ => d / p) (((TZPS.CoordSqf R W).filter (fun d => p ∣ d)) : Set ℕ) := by
    intro d1 hd1 d2 hd2 heq; dsimp only at heq
    rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp (Finset.mem_coe.mp hd1)).2,
        ← Nat.mul_div_cancel' (Finset.mem_filter.mp (Finset.mem_coe.mp hd2)).2, heq]
  have hsub : ((TZPS.CoordSqf R W).filter (fun d => p ∣ d)).image (fun d => d / p) ⊆ TZPS.CoordSqf R W := by
    intro a ha; obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
    have hd' := TZPS.mem_CoordSqf_iff.mp (Finset.mem_filter.mp hd).1
    have hpd := (Finset.mem_filter.mp hd).2
    have hdvd : d / p ∣ d := ⟨p, by rw [mul_comm, Nat.mul_div_cancel' hpd]⟩
    exact TZPS.mem_CoordSqf_iff.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos,
      (Nat.div_le_self _ _).trans hd'.2.1, TZPS.squarefree_of_dvd hd'.2.2.1 hdvd, hd'.2.2.2.coprime_dvd_left hdvd⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun a : ℕ => (TZPS.wt1 W A R a) ^ 2 / (a.totient : ℝ)) (fun _ _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  rwa [Finset.sum_image hinj] at hle

private lemma sum_CoordSqf_dvd_prime_wt1_le_M {W R p : ℕ} {A : ℝ}
    (hA : 0 ≤ A) (hR : 2 ≤ R) (hp : p.Prime) :
    (∑ d ∈ (TZPS.CoordSqf R W).filter (fun d => p ∣ d), TZPS.wt1 W A R d / (d.totient : ℝ)) ≤
      (1 / ((p : ℝ) - 1)) * TZPS.J1 W A R := by
  have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have hpt : ∀ d ∈ (TZPS.CoordSqf R W).filter (fun d => p ∣ d),
      TZPS.wt1 W A R d / (d.totient : ℝ) ≤
        (1 / ((p : ℝ) - 1)) * (TZPS.wt1 W A R (d / p) / ((d / p).totient : ℝ)) := fun d hd => by
    have hd' := TZPS.mem_CoordSqf_iff.mp (Finset.mem_filter.mp hd).1
    have hpd := (Finset.mem_filter.mp hd).2
    have hcop := TZPS.coprime_div_of_squarefree hd'.2.2.1 hpd
    have hmul : (d / p) * p = d := by rw [mul_comm]; exact Nat.mul_div_cancel' hpd
    have hwt : TZPS.wt1 W A R d ≤ TZPS.wt1 W A R (d / p) := by
      conv_lhs => rw [← hmul]
      exact TZPS.wt1_mul_le hA hR
    have htot : (d.totient : ℝ) = ((p : ℝ) - 1) * ((d / p).totient : ℝ) := by
      have h1 : d.totient = p.totient * (d / p).totient := by
        conv_lhs => rw [← Nat.mul_div_cancel' hpd]; exact Nat.totient_mul hcop
      rw [h1, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
    rw [htot]
    have hdiv := div_le_div_of_nonneg_right hwt (mul_nonneg hp_pos.le (Nat.cast_nonneg ((d / p).totient)))
    exact hdiv.trans_eq (by rw [div_mul_eq_div_div]; ring)
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum, TZPS.J1_eq_sum_CoordSqf]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hinj : Set.InjOn (fun d : ℕ => d / p) (((TZPS.CoordSqf R W).filter (fun d => p ∣ d)) : Set ℕ) := by
    intro d1 hd1 d2 hd2 heq; dsimp only at heq
    rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp (Finset.mem_coe.mp hd1)).2,
        ← Nat.mul_div_cancel' (Finset.mem_filter.mp (Finset.mem_coe.mp hd2)).2, heq]
  have hsub : ((TZPS.CoordSqf R W).filter (fun d => p ∣ d)).image (fun d => d / p) ⊆ TZPS.CoordSqf R W := by
    intro a ha; obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
    have hd' := TZPS.mem_CoordSqf_iff.mp (Finset.mem_filter.mp hd).1
    have hpd := (Finset.mem_filter.mp hd).2
    have hdvd : d / p ∣ d := ⟨p, by rw [mul_comm, Nat.mul_div_cancel' hpd]⟩
    exact TZPS.mem_CoordSqf_iff.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos,
      (Nat.div_le_self _ _).trans hd'.2.1, TZPS.squarefree_of_dvd hd'.2.2.1 hdvd, hd'.2.2.2.coprime_dvd_left hdvd⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun a : ℕ => TZPS.wt1 W A R a / (a.totient : ℝ)) (fun _ _ _ => div_nonneg (TZPS.wt1_nonneg hA hR) (Nat.cast_nonneg _))
  rwa [Finset.sum_image hinj] at hle

private lemma sum_union_le_add_M {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ A ∩ B, 0 ≤ f x) :
    (∑ x ∈ A ∪ B, f x) ≤ (∑ x ∈ A, f x) + (∑ x ∈ B, f x) := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  linarith [Finset.sum_nonneg hf]

private lemma sum_biUnion_le_sum_M {α β : Type*} [DecidableEq β] (S : Finset α) (t : α → Finset β) (f : β → ℝ)
    (hf : ∀ a ∈ S, ∀ x ∈ t a, 0 ≤ f x) :
    (∑ x ∈ S.biUnion t, f x) ≤ ∑ a ∈ S, ∑ x ∈ t a, f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := sum_union_le_add_M (t a) (S.biUnion t) f fun x hx =>
      hf a (Finset.mem_insert_self a S) x (Finset.mem_inter.mp hx).1
    have h2 := ih fun b hb x hx => hf b (Finset.mem_insert_of_mem hb) x hx
    linarith

/-- Tight Markov bound 1: `¬ Squarefree (∏_{i ∈ S} u_i)` has mass `≤ (2 * K^2 / zStar) * I1^|S|`. -/
private lemma markov_not_sqf_tight {K R zStar Wbad : ℕ}
    (hWb : 1 ≤ Wbad) (hR : 2 ≤ R) (hz : 4 ≤ zStar)
    {A : ℝ} (hA : 0 ≤ A) (S : Finset (Fin K)) :
    (∑ u ∈ (BoxSW R (Wz zStar Wbad) S).filter (fun u => ¬ Squarefree (∏ i ∈ S, u i)),
      wSW (Wz zStar Wbad) A R S u) ≤
      (((K * K : ℕ) : ℝ) * (2 / (zStar : ℝ))) * (TZPS.I1 (Wz zStar Wbad) A R) ^ S.card := by
  set W := Wz zStar Wbad
  set Pairs := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  set P := (Finset.Ioc zStar R).filter Nat.Prime
  have hI_nn : 0 ≤ TZPS.I1 W A R := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hunion_le : (∑ u ∈ (BoxSW R W S).filter (fun u => ¬ Squarefree (∏ i ∈ S, u i)), wSW W A R S u) ≤
      ∑ ij ∈ Pairs, ∑ p ∈ P, ∑ u ∈ (BoxSW R W S).filter (fun u => p ∣ u ij.1 ∧ p ∣ u ij.2), wSW W A R S u := by
    have hpt : ∀ u ∈ (BoxSW R W S).filter (fun u => ¬ Squarefree (∏ i ∈ S, u i)),
        wSW W A R S u ≤ ∑ ij ∈ Pairs, ∑ p ∈ P, if p ∣ u ij.1 ∧ p ∣ u ij.2 then wSW W A R S u else 0 := by
      intro u hu
      obtain ⟨huB, hnsq⟩ := Finset.mem_filter.mp hu
      have hnot_pair : ¬ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (u i) (u j) := by
        intro hcop; apply hnsq
        have hgen : ∀ T : Finset (Fin K), T ⊆ S → Squarefree (∏ i ∈ T, u i) := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _; simp
          | insert a T ha ih =>
            intro hsub
            have haS : a ∈ S := hsub (Finset.mem_insert_self a T)
            have hTS : T ⊆ S := fun x hx => hsub (Finset.mem_insert_of_mem hx)
            rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
            have hua := Fintype.mem_piFinset.mp huB a
            simp only [haS, ↓reduceIte, TZPS.mem_CoordSqf_iff] at hua
            exact ⟨Nat.Coprime.prod_right fun j hj => hcop a haS j (hTS hj) (fun h => ha (h ▸ hj)), hua.2.2.1, ih hTS⟩
        exact hgen S Subset.rfl
      push Not at hnot_pair
      obtain ⟨i0, hi0, j0, hj0, hne, hncop⟩ := hnot_pair
      have hg_ne1 : Nat.gcd (u i0) (u j0) ≠ 1 := fun h => hncop (Nat.coprime_iff_gcd_eq_one.mpr h)
      set p0 := (Nat.gcd (u i0) (u j0)).minFac
      have hp0 : p0.Prime := Nat.minFac_prime hg_ne1
      have hpg : p0 ∣ Nat.gcd (u i0) (u j0) := Nat.minFac_dvd _
      have hpi0 : p0 ∣ u i0 := hpg.trans (Nat.gcd_dvd_left _ _)
      have hpj0 : p0 ∣ u j0 := hpg.trans (Nat.gcd_dvd_right _ _)
      have hui0 := Fintype.mem_piFinset.mp huB i0
      simp only [hi0, ↓reduceIte, TZPS.mem_CoordSqf_iff] at hui0
      have hp0_mem : p0 ∈ P := Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨prime_gt_zStar_of_coprime_Wz hWb hui0.2.2.2
          (Nat.mem_primeFactors.mpr ⟨hp0, hpi0, by omega⟩), (Nat.le_of_dvd (by omega) hpi0).trans hui0.2.1⟩, hp0⟩
      have hij0 : (i0, j0) ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi0, hj0⟩, hne⟩
      have h1 : wSW W A R S u ≤ ∑ p ∈ P, if p ∣ u i0 ∧ p ∣ u j0 then wSW W A R S u else 0 := by
        simpa [hpi0, hpj0] using Finset.single_le_sum
          (f := fun p => if p ∣ u i0 ∧ p ∣ u j0 then wSW W A R S u else 0)
          (fun _ _ => by split_ifs; exact wSW_nonneg A S u; exact le_rfl) hp0_mem
      exact h1.trans (Finset.single_le_sum
        (f := fun ij => ∑ p ∈ P, if p ∣ u ij.1 ∧ p ∣ u ij.2 then wSW W A R S u else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact wSW_nonneg A S u; exact le_rfl) hij0)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ij _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun u hu => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1, (Finset.mem_filter.mp hu).2⟩)
      fun u _ _ => wSW_nonneg A S u
  have hpair_p : ∀ ij ∈ Pairs, ∀ p ∈ P,
      (∑ u ∈ (BoxSW R W S).filter (fun u => p ∣ u ij.1 ∧ p ∣ u ij.2), wSW W A R S u) ≤
        ((1 : ℝ) / ((p : ℝ) - 1) ^ 2) * (TZPS.I1 W A R) ^ S.card := by
    intro ij hij p hp
    have hiS : ij.1 ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp hij).1).1
    have hjS : ij.2 ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp hij).1).2
    have hne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hrew : (∑ u ∈ (BoxSW R W S).filter (fun u => p ∣ u ij.1 ∧ p ∣ u ij.2), wSW W A R S u) =
        ∑ u ∈ BoxSW R W S, ∏ ℓ ∈ S,
          if ℓ = ij.1 ∨ ℓ = ij.2 then (if p ∣ u ℓ then (TZPS.wt1 W A R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ) else 0)
          else (TZPS.wt1 W A R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold wSW
      by_cases hd : p ∣ u ij.1 ∧ p ∣ u ij.2
      · simp only [hd, and_self, ↓reduceIte]
        refine Finset.prod_congr rfl fun ℓ _ => ?_
        split_ifs with h1 h2
        · rfl
        · exfalso; rcases h1 with rfl | rfl; exact h2 hd.1; exact h2 hd.2
        · rfl
      · simp only [hd, ↓reduceIte]; symm
        by_cases h1 : p ∣ u ij.1
        · exact Finset.prod_eq_zero hjS (by simp [show ¬ p ∣ u ij.2 from fun h => hd ⟨h1, h⟩])
        · exact Finset.prod_eq_zero hiS (by simp [h1])
    rw [hrew, sum_BoxSW_prod (g := fun ℓ d =>
      if ℓ = ij.1 ∨ ℓ = ij.2 then (if p ∣ d then (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ) else 0)
      else (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ))]
    have hprod_le : (∏ ℓ ∈ S, ∑ d ∈ TZPS.CoordSqf R W,
          if ℓ = ij.1 ∨ ℓ = ij.2 then (if p ∣ d then (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ) else 0)
          else (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ)) ≤
        ∏ ℓ ∈ S, (if ℓ = ij.1 ∨ ℓ = ij.2 then (1 / ((p : ℝ) - 1)) * TZPS.I1 W A R else TZPS.I1 W A R) := by
      refine TZPS.prod_le_prod_nonneg (fun ℓ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) fun ℓ _ => ?_
      by_cases h12 : ℓ = ij.1 ∨ ℓ = ij.2
      · simp only [h12, ↓reduceIte, ← Finset.sum_filter]
        exact sum_CoordSqf_dvd_prime_wt1_sq_le_M hA hR hp_prime
      · simp only [h12, ↓reduceIte, TZPS.I1_eq_sum_CoordSqf]; exact le_rfl
    refine hprod_le.trans_eq ?_
    have hj_in : ij.2 ∈ S.erase ij.1 := Finset.mem_erase.mpr ⟨hne.symm, hjS⟩
    rw [← Finset.mul_prod_erase S _ hiS, ← Finset.mul_prod_erase (S.erase ij.1) _ hj_in]
    have hrest : (∏ ℓ ∈ (S.erase ij.1).erase ij.2,
          if ℓ = ij.1 ∨ ℓ = ij.2 then (1 / ((p : ℝ) - 1)) * TZPS.I1 W A R else TZPS.I1 W A R) =
        (TZPS.I1 W A R) ^ ((S.erase ij.1).erase ij.2).card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun ℓ hℓ => ?_
      have hlj : ℓ ≠ ij.2 := (Finset.mem_erase.mp hℓ).1
      have hli : ℓ ≠ ij.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hℓ).2).1
      simp [hli, hlj]
    have hcard_eq : ((S.erase ij.1).erase ij.2).card + 2 = S.card := by
      rw [Finset.card_erase_of_mem hj_in, Finset.card_erase_of_mem hiS]
      have h2 : 2 ≤ S.card := by
        have hsub : ({ij.1, ij.2} : Finset (Fin K)) ⊆ S := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        have := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at this
      omega
    have hp_ne : (p : ℝ) - 1 ≠ 0 := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      linarith
    simp only [true_or, or_true, ↓reduceIte, hrest]
    rw [← hcard_eq, pow_add, pow_two]; field_simp [hp_ne]
  have hsum_le : (∑ ij ∈ Pairs, ∑ p ∈ P,
        ∑ u ∈ (BoxSW R W S).filter (fun u => p ∣ u ij.1 ∧ p ∣ u ij.2), wSW W A R S u) ≤
      ((Pairs.card : ℝ) * (2 / (zStar : ℝ))) * (TZPS.I1 W A R) ^ S.card := by
    have h1 := Finset.sum_le_sum fun ij hij => Finset.sum_le_sum fun p hp => hpair_p ij hij p hp
    have h2 : (∑ _ij ∈ Pairs, ∑ p ∈ P, ((1 : ℝ) / ((p : ℝ) - 1) ^ 2) * (TZPS.I1 W A R) ^ S.card) =
        (Pairs.card : ℝ) * (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) ^ 2) * (TZPS.I1 W A R) ^ S.card := by
      simp_rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (TZPS.sum_inv_prime_sub_one_sq_le zStar R hz) (Nat.cast_nonneg _)) (pow_nonneg hI_nn _))
  refine hunion_le.trans (hsum_le.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hI_nn _)))
  have hPairs_card : Pairs.card ≤ K * K := by
    have h1 : Pairs.card ≤ (S ×ˢ S).card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : S.card ≤ K := by simpa using Finset.card_le_univ S
    rw [Finset.card_product] at h1; exact h1.trans (Nat.mul_le_mul h2 h2)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hPairs_card) (by positivity)

/-- Tight Markov bound 2: `∏_{i ∈ S} u_i > R^(3/4)` has mass `≤ (4/3) * (|S| * M1 / I1) * I1^|S|`. -/
private lemma markov_large_prod_tight {K R W : ℕ} (hR : 2 ≤ R)
    {A : ℝ} (hI_pos : 0 < TZPS.I1 W A R) (S : Finset (Fin K)) :
    (∑ u ∈ (BoxSW R W S).filter (fun u => (R : ℝ) ^ (3 / 4 : ℝ) < ((∏ i ∈ S, u i : ℕ) : ℝ)),
      wSW W A R S u) ≤
      (4 / 3 : ℝ) * ((S.card : ℝ) * (TZPS.M1 W A R / TZPS.I1 W A R)) * (TZPS.I1 W A R) ^ S.card := by
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hstep1 : (3 / 4 : ℝ) * (∑ u ∈ (BoxSW R W S).filter (fun u => (R : ℝ) ^ (3 / 4 : ℝ) < ((∏ i ∈ S, u i : ℕ) : ℝ)),
        wSW W A R S u) ≤
      ∑ u ∈ BoxSW R W S, (∑ i ∈ S, Real.log (u i : ℝ) / Real.log (R : ℝ)) * wSW W A R S u := by
    rw [Finset.mul_sum]
    have hpt : ∀ u ∈ (BoxSW R W S).filter (fun u => (R : ℝ) ^ (3 / 4 : ℝ) < ((∏ i ∈ S, u i : ℕ) : ℝ)),
        (3 / 4 : ℝ) * wSW W A R S u ≤ (∑ i ∈ S, Real.log (u i : ℝ) / Real.log (R : ℝ)) * wSW W A R S u := by
      intro u hu
      obtain ⟨huB, hgt⟩ := Finset.mem_filter.mp hu
      refine mul_le_mul_of_nonneg_right ?_ (wSW_nonneg A S u)
      have hlog_lt := Real.log_lt_log (Real.rpow_pos_of_pos hR_pos (3 / 4 : ℝ)) hgt
      rw [Real.log_rpow hR_pos] at hlog_lt
      have hlog_prod : Real.log ((∏ i ∈ S, u i : ℕ) : ℝ) = ∑ i ∈ S, Real.log (u i : ℝ) := by
        push_cast
        rw [Real.log_prod fun i hi => ?_]
        have hm := Fintype.mem_piFinset.mp huB i
        simp only [hi, ↓reduceIte, TZPS.mem_CoordSqf_iff] at hm
        exact_mod_cast (show u i ≠ 0 by omega)
      rw [hlog_prod] at hlog_lt
      have hdiv_sum : (∑ i ∈ S, Real.log (u i : ℝ) / Real.log (R : ℝ)) =
          (∑ i ∈ S, Real.log (u i : ℝ)) / Real.log (R : ℝ) := by
        simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
      rw [hdiv_sum, le_div_iff₀ hlogR_pos]; exact hlog_lt.le
    refine (Finset.sum_le_sum hpt).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u hu _ => ?_
    refine mul_nonneg (Finset.sum_nonneg fun i hi => ?_) (wSW_nonneg A S u)
    have hm := Fintype.mem_piFinset.mp hu i
    simp only [hi, ↓reduceIte, TZPS.mem_CoordSqf_iff] at hm
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hm.1)) hlogR_pos.le
  have hstep2 : (∑ u ∈ BoxSW R W S, (∑ i ∈ S, Real.log (u i : ℝ) / Real.log (R : ℝ)) * wSW W A R S u) =
      ((S.card : ℝ) * (TZPS.M1 W A R / TZPS.I1 W A R)) * (TZPS.I1 W A R) ^ S.card := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hcoord : ∀ i ∈ S,
        (∑ u ∈ BoxSW R W S, (Real.log (u i : ℝ) / Real.log (R : ℝ)) * wSW W A R S u) =
        (TZPS.M1 W A R / TZPS.I1 W A R) * (TZPS.I1 W A R) ^ S.card := by
      intro i hi
      have hprod_eq : ∀ u ∈ BoxSW R W S,
          (Real.log (u i : ℝ) / Real.log (R : ℝ)) * wSW W A R S u =
          ∏ ℓ ∈ S, if ℓ = i then (Real.log (u ℓ : ℝ) / Real.log (R : ℝ)) * (TZPS.wt1 W A R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ)
            else (TZPS.wt1 W A R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ) := fun u _ => by
        unfold wSW
        rw [← Finset.mul_prod_erase S _ hi]
        conv_rhs => rw [← Finset.mul_prod_erase S _ hi]
        simp only [↓reduceIte]
        have hrest : (∏ ℓ ∈ S.erase i, if ℓ = i then (Real.log (u ℓ : ℝ) / Real.log (R : ℝ)) * (TZPS.wt1 W A R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ)
              else (TZPS.wt1 W A R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ)) =
            ∏ ℓ ∈ S.erase i, (TZPS.wt1 W A R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ) :=
          Finset.prod_congr rfl fun ℓ hℓ => by simp [(Finset.mem_erase.mp hℓ).1]
        rw [hrest]; ring
      rw [Finset.sum_congr rfl hprod_eq, sum_BoxSW_prod (g := fun ℓ d =>
        if ℓ = i then (Real.log (d : ℝ) / Real.log (R : ℝ)) * (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ)
        else (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ)), ← Finset.mul_prod_erase S _ hi]
      simp only [↓reduceIte]
      have hM_eq : (∑ d ∈ TZPS.CoordSqf R W, (Real.log (d : ℝ) / Real.log (R : ℝ)) * (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ)) =
          TZPS.M1 W A R := (TZPS.M1_eq_sum_CoordSqf W A R).symm
      have hrest : (∏ ℓ ∈ S.erase i, ∑ d ∈ TZPS.CoordSqf R W, if ℓ = i then (Real.log (d : ℝ) / Real.log (R : ℝ)) * (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ)
            else (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ)) = (TZPS.I1 W A R) ^ (S.erase i).card := by
        rw [← Finset.prod_const]
        exact Finset.prod_congr rfl fun ℓ hℓ => by simp [(Finset.mem_erase.mp hℓ).1, TZPS.I1_eq_sum_CoordSqf]
      have hcard : (S.erase i).card + 1 = S.card := by
        rw [Finset.card_erase_of_mem hi]; have := Finset.card_pos.mpr ⟨i, hi⟩; omega
      rw [hM_eq, hrest, ← hcard, pow_succ]
      field_simp [hI_pos.ne']
    rw [Finset.sum_congr rfl hcoord, Finset.sum_const, nsmul_eq_mul]; ring
  linarith

/-- Tight Markov bound 3: `pfInvSumM (∏_{i ∈ S} u_i) > 10⁻⁷` has mass `≤ 10⁷ * (2 * K / zStar) * I1^|S|`. -/
private lemma markov_large_pfsum_tight {K R zStar Wbad : ℕ}
    (hWb : 1 ≤ Wbad) (hR : 2 ≤ R) (hz : 4 ≤ zStar)
    {A : ℝ} (hA : 0 ≤ A) (S : Finset (Fin K)) :
    (∑ u ∈ (BoxSW R (Wz zStar Wbad) S).filter (fun u => (1 / (10 ^ 7 : ℝ)) < pfInvSumM (∏ i ∈ S, u i)),
      wSW (Wz zStar Wbad) A R S u) ≤
      (10 ^ 7 : ℝ) * ((K : ℝ) * (2 / (zStar : ℝ))) * (TZPS.I1 (Wz zStar Wbad) A R) ^ S.card := by
  set W := Wz zStar Wbad
  set P := (Finset.Ioc zStar R).filter Nat.Prime
  have hI_nn : 0 ≤ TZPS.I1 W A R := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hstep1 : (1 / (10 ^ 7 : ℝ)) * (∑ u ∈ (BoxSW R W S).filter (fun u => (1 / (10 ^ 7 : ℝ)) < pfInvSumM (∏ i ∈ S, u i)),
        wSW W A R S u) ≤
      ∑ u ∈ BoxSW R W S, (∑ i ∈ S, pfInvSumM (u i)) * wSW W A R S u := by
    rw [Finset.mul_sum]
    have hpt : ∀ u ∈ (BoxSW R W S).filter (fun u => (1 / (10 ^ 7 : ℝ)) < pfInvSumM (∏ i ∈ S, u i)),
        (1 / (10 ^ 7 : ℝ)) * wSW W A R S u ≤ (∑ i ∈ S, pfInvSumM (u i)) * wSW W A R S u := by
      intro u hu
      obtain ⟨huB, hgt⟩ := Finset.mem_filter.mp hu
      refine mul_le_mul_of_nonneg_right (hgt.le.trans ?_) (wSW_nonneg A S u)
      unfold pfInvSumM
      have hsub : (∏ i ∈ S, u i).primeFactors ⊆ S.biUnion (fun i => (u i).primeFactors) := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        obtain ⟨i, hi, hpi⟩ := (TZPS.prime_dvd_finset_prod_iff hpp S u).mp (Nat.dvd_of_mem_primeFactors hp)
        have hui := Fintype.mem_piFinset.mp huB i
        simp only [hi, ↓reduceIte, TZPS.mem_CoordSqf_iff] at hui
        exact Finset.mem_biUnion.mpr ⟨i, hi, Nat.mem_primeFactors.mpr ⟨hpp, hpi, by omega⟩⟩
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1)) fun p hp _ => by
          obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
          have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hpi).two_le
          have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity
      exact h1.trans (sum_biUnion_le_sum_M S (fun i => (u i).primeFactors) (fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1))
        fun i _ p hp => by
          have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity)
    refine (Finset.sum_le_sum hpt).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ => ?_
    refine mul_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun p hp => ?_) (wSW_nonneg A S u)
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  have h1D : (∑ d ∈ TZPS.CoordSqf R W, pfInvSumM d * ((TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ))) ≤
      (2 / (zStar : ℝ)) * TZPS.I1 W A R := by
    have hpf_eq : ∀ d ∈ TZPS.CoordSqf R W, pfInvSumM d = ∑ p ∈ P, if p ∣ d then (1 : ℝ) / ((p : ℝ) - 1) else 0 := by
      intro d hd; have hd' := TZPS.mem_CoordSqf_iff.mp hd
      unfold pfInvSumM; rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p; simp only [P, Finset.mem_filter, Finset.mem_Ioc, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hpp, hpd, _⟩
        exact ⟨⟨⟨prime_gt_zStar_of_coprime_Wz hWb hd'.2.2.2 (Nat.mem_primeFactors.mpr ⟨hpp, hpd, by omega⟩),
          (Nat.le_of_dvd (by omega) hpd).trans hd'.2.1⟩, hpp⟩, hpd⟩
      · rintro ⟨⟨_, hpp⟩, hpd⟩; exact ⟨hpp, hpd, by omega⟩
    have hswap : (∑ d ∈ TZPS.CoordSqf R W, pfInvSumM d * ((TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ))) =
        ∑ p ∈ P, ((1 : ℝ) / ((p : ℝ) - 1)) *
          ∑ d ∈ (TZPS.CoordSqf R W).filter (fun d => p ∣ d), (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ) := by
      have h1 : ∀ d ∈ TZPS.CoordSqf R W,
          pfInvSumM d * ((TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ)) =
          ∑ p ∈ P, if p ∣ d then ((1 : ℝ) / ((p : ℝ) - 1)) * ((TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ)) else 0 := fun d hd => by
        rw [hpf_eq d hd, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => by rw [← Finset.sum_filter, ← Finset.mul_sum]
    rw [hswap]
    have hpt_p : ∀ p ∈ P, ((1 : ℝ) / ((p : ℝ) - 1)) *
          (∑ d ∈ (TZPS.CoordSqf R W).filter (fun d => p ∣ d), (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ)) ≤
        ((1 : ℝ) / ((p : ℝ) - 1) ^ 2) * TZPS.I1 W A R := fun p hp => by
      have hpp := (Finset.mem_filter.mp hp).2
      have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      exact (mul_le_mul_of_nonneg_left (sum_CoordSqf_dvd_prime_wt1_sq_le_M hA hR hpp) (by positivity)).trans_eq
        (by field_simp [hpos.ne'])
    refine (Finset.sum_le_sum hpt_p).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (TZPS.sum_inv_prime_sub_one_sq_le zStar R hz) hI_nn
  have hstep2 : (∑ u ∈ BoxSW R W S, (∑ i ∈ S, pfInvSumM (u i)) * wSW W A R S u) ≤
      ((S.card : ℝ) * (2 / (zStar : ℝ))) * (TZPS.I1 W A R) ^ S.card := by
    have hdist : (∑ u ∈ BoxSW R W S, (∑ i ∈ S, pfInvSumM (u i)) * wSW W A R S u) =
        ∑ i ∈ S, ∑ u ∈ BoxSW R W S, pfInvSumM (u i) * wSW W A R S u := by
      rw [Finset.sum_congr rfl fun u _ => Finset.sum_mul S (fun i => pfInvSumM (u i)) (wSW W A R S u), Finset.sum_comm]
    rw [hdist]
    have hcoord : ∀ i ∈ S, (∑ u ∈ BoxSW R W S, pfInvSumM (u i) * wSW W A R S u) ≤
        (2 / (zStar : ℝ)) * (TZPS.I1 W A R) ^ S.card := fun i hi => by
      have hprod_eq : ∀ u ∈ BoxSW R W S,
          pfInvSumM (u i) * wSW W A R S u =
          ∏ ℓ ∈ S, if ℓ = i then pfInvSumM (u ℓ) * ((TZPS.wt1 W A R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ))
            else (TZPS.wt1 W A R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ) := fun u _ => by
        unfold wSW
        rw [← Finset.mul_prod_erase S _ hi]; conv_rhs => rw [← Finset.mul_prod_erase S _ hi]
        simp only [↓reduceIte]
        have hrest : (∏ ℓ ∈ S.erase i, if ℓ = i then pfInvSumM (u ℓ) * ((TZPS.wt1 W A R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ))
              else (TZPS.wt1 W A R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ)) =
            ∏ ℓ ∈ S.erase i, (TZPS.wt1 W A R (u ℓ)) ^ 2 / ((u ℓ).totient : ℝ) :=
          Finset.prod_congr rfl fun ℓ hℓ => by simp [(Finset.mem_erase.mp hℓ).1]
        rw [hrest]; ring
      rw [Finset.sum_congr rfl hprod_eq, sum_BoxSW_prod (g := fun ℓ d =>
        if ℓ = i then pfInvSumM d * ((TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ))
        else (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ)), ← Finset.mul_prod_erase S _ hi]
      simp only [↓reduceIte]
      have hrest : (∏ ℓ ∈ S.erase i, ∑ d ∈ TZPS.CoordSqf R W,
            if ℓ = i then pfInvSumM d * ((TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ))
            else (TZPS.wt1 W A R d) ^ 2 / (d.totient : ℝ)) = (TZPS.I1 W A R) ^ (S.erase i).card := by
        rw [← Finset.prod_const]
        exact Finset.prod_congr rfl fun ℓ hℓ => by simp [(Finset.mem_erase.mp hℓ).1, TZPS.I1_eq_sum_CoordSqf]
      have hcard : (S.erase i).card + 1 = S.card := by
        rw [Finset.card_erase_of_mem hi]; have := Finset.card_pos.mpr ⟨i, hi⟩; omega
      rw [hrest, ← hcard, pow_succ]
      exact (mul_le_mul_of_nonneg_right h1D (pow_nonneg hI_nn _)).trans_eq (by ring)
    refine (Finset.sum_le_sum hcoord).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hS_le : (S.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show S.card ≤ K by simpa using Finset.card_le_univ S)
  have hcomb := hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hS_le (by positivity)) (pow_nonneg hI_nn _)))
  have hmul := mul_le_mul_of_nonneg_left hcomb (show (0 : ℝ) ≤ (10 ^ 7 : ℝ) by norm_num)
  linarith

/-- Combined tight good-set mass bound: `≥ (1 - 4 * 10⁻⁷) * I1^|S|`. -/
lemma goodS_mass_tight {K R zStar Wbad : ℕ}
    (hWb : 1 ≤ Wbad) (hR : 2 ≤ R) (hz : 10 ^ 16 * (K * K + 1) ≤ zStar)
    {A : ℝ} (hA : 0 ≤ A) (hI_pos : 0 < TZPS.I1 (Wz zStar Wbad) A R)
    (hratio : (K : ℝ) * (TZPS.M1 (Wz zStar Wbad) A R / TZPS.I1 (Wz zStar Wbad) A R) ≤ 1 / (10 ^ 7 : ℝ))
    (S : Finset (Fin K)) :
    (1 - 4 / (10 ^ 7 : ℝ)) * (TZPS.I1 (Wz zStar Wbad) A R) ^ S.card ≤
      ∑ u ∈ (BoxSW R (Wz zStar Wbad) S).filter (fun u =>
        Squarefree (∏ i ∈ S, u i) ∧
        ((∏ i ∈ S, u i : ℕ) : ℝ) ≤ (R : ℝ) ^ (3 / 4 : ℝ) ∧
        pfInvSumM (∏ i ∈ S, u i) ≤ 1 / (10 ^ 7 : ℝ)),
        wSW (Wz zStar Wbad) A R S u := by
  set W := Wz zStar Wbad
  have hz4 : 4 ≤ zStar := by omega
  have hz_pos : (0 : ℝ) < (zStar : ℝ) := by exact_mod_cast (show 0 < zStar by omega)
  set Bad1 := (BoxSW R W S).filter (fun u => ¬ Squarefree (∏ i ∈ S, u i))
  set Bad2 := (BoxSW R W S).filter (fun u => (R : ℝ) ^ (3 / 4 : ℝ) < ((∏ i ∈ S, u i : ℕ) : ℝ))
  set Bad3 := (BoxSW R W S).filter (fun u => (1 / (10 ^ 7 : ℝ)) < pfInvSumM (∏ i ∈ S, u i))
  have hsplit := Finset.sum_filter_add_sum_filter_not (BoxSW R W S)
    (fun u => Squarefree (∏ i ∈ S, u i) ∧
      ((∏ i ∈ S, u i : ℕ) : ℝ) ≤ (R : ℝ) ^ (3 / 4 : ℝ) ∧
      pfInvSumM (∏ i ∈ S, u i) ≤ 1 / (10 ^ 7 : ℝ)) (fun u => wSW W A R S u)
  rw [sum_BoxSW_wSW] at hsplit
  have hbad_le : (∑ u ∈ (BoxSW R W S).filter (fun u => ¬ (Squarefree (∏ i ∈ S, u i) ∧
        ((∏ i ∈ S, u i : ℕ) : ℝ) ≤ (R : ℝ) ^ (3 / 4 : ℝ) ∧
        pfInvSumM (∏ i ∈ S, u i) ≤ 1 / (10 ^ 7 : ℝ))), wSW W A R S u) ≤
      (∑ u ∈ Bad1, wSW W A R S u) + (∑ u ∈ Bad2, wSW W A R S u) + (∑ u ∈ Bad3, wSW W A R S u) := by
    have hsub : (BoxSW R W S).filter (fun u => ¬ (Squarefree (∏ i ∈ S, u i) ∧
        ((∏ i ∈ S, u i : ℕ) : ℝ) ≤ (R : ℝ) ^ (3 / 4 : ℝ) ∧
        pfInvSumM (∏ i ∈ S, u i) ≤ 1 / (10 ^ 7 : ℝ))) ⊆ Bad1 ∪ (Bad2 ∪ Bad3) := by
      intro u hu; obtain ⟨huB, hnot⟩ := Finset.mem_filter.mp hu
      simp only [Finset.mem_union, Bad1, Bad2, Bad3, Finset.mem_filter]
      by_cases h1 : Squarefree (∏ i ∈ S, u i)
      · by_cases h2 : ((∏ i ∈ S, u i : ℕ) : ℝ) ≤ (R : ℝ) ^ (3 / 4 : ℝ)
        · right; right; refine ⟨huB, ?_⟩
          by_contra h3; push Not at h3; exact hnot ⟨h1, h2, h3⟩
        · right; left; exact ⟨huB, lt_of_not_ge h2⟩
      · left; exact ⟨huB, h1⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun u => wSW W A R S u) fun u _ _ => wSW_nonneg A S u
    have h2 := sum_union_le_add_M Bad1 (Bad2 ∪ Bad3) (fun u => wSW W A R S u) (fun u _ => wSW_nonneg A S u)
    have h3 := sum_union_le_add_M Bad2 Bad3 (fun u => wSW W A R S u) (fun u _ => wSW_nonneg A S u)
    linarith
  have hb1 := markov_not_sqf_tight hWb hR hz4 hA S
  have hb2 := markov_large_prod_tight hR hI_pos S
  have hb3 := markov_large_pfsum_tight hWb hR hz4 hA S
  have hI_pow_nn : 0 ≤ (TZPS.I1 W A R) ^ S.card := pow_nonneg hI_pos.le _
  have hc1 : ((K * K : ℕ) : ℝ) * (2 / (zStar : ℝ)) ≤ 1 / (10 ^ 7 : ℝ) := by
    have hzR : (10 ^ 16 : ℝ) * (((K * K : ℕ) : ℝ) + 1) ≤ (zStar : ℝ) := by exact_mod_cast hz
    rw [mul_div_assoc', div_le_div_iff₀ hz_pos (by norm_num)]; nlinarith only [hzR, Nat.cast_nonneg (α := ℝ) (K * K)]
  have hc2 : (4 / 3 : ℝ) * ((S.card : ℝ) * (TZPS.M1 W A R / TZPS.I1 W A R)) ≤ 2 / (10 ^ 7 : ℝ) := by
    have hS_le : (S.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show S.card ≤ K by simpa using Finset.card_le_univ S)
    have hM_nn : 0 ≤ TZPS.M1 W A R := Finset.sum_nonneg fun d hd => by
      have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
      have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hd).1)
      positivity
    have hm1 : (S.card : ℝ) * (TZPS.M1 W A R / TZPS.I1 W A R) ≤ (K : ℝ) * (TZPS.M1 W A R / TZPS.I1 W A R) :=
      mul_le_mul_of_nonneg_right hS_le (div_nonneg hM_nn hI_pos.le)
    linarith only [hm1, hratio]
  have hc3 : (10 ^ 7 : ℝ) * ((K : ℝ) * (2 / (zStar : ℝ))) ≤ 1 / (10 ^ 7 : ℝ) := by
    have hK_le : K ≤ K * K + 1 := by have := Nat.le_mul_self K; omega
    have hzR : (10 ^ 16 : ℝ) * (K : ℝ) ≤ (zStar : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left (10 ^ 16) hK_le).trans hz
    have hre : (10 ^ 7 : ℝ) * ((K : ℝ) * (2 / (zStar : ℝ))) = (2 * (10 ^ 7 : ℝ) * (K : ℝ)) / (zStar : ℝ) := by ring
    rw [hre, div_le_div_iff₀ hz_pos (by norm_num)]; nlinarith only [hzR, Nat.cast_nonneg (α := ℝ) K]
  have h1 := hb1.trans (mul_le_mul_of_nonneg_right hc1 hI_pow_nn)
  have h2 := hb2.trans (mul_le_mul_of_nonneg_right hc2 hI_pow_nn)
  have h3 := hb3.trans (mul_le_mul_of_nonneg_right hc3 hI_pow_nn)
  change (∑ u ∈ Bad1, wSW W A R S u) ≤ (1 / (10 ^ 7 : ℝ)) * (TZPS.I1 W A R) ^ S.card at h1
  change (∑ u ∈ Bad2, wSW W A R S u) ≤ (2 / (10 ^ 7 : ℝ)) * (TZPS.I1 W A R) ^ S.card at h2
  change (∑ u ∈ Bad3, wSW W A R S u) ≤ (1 / (10 ^ 7 : ℝ)) * (TZPS.I1 W A R) ^ S.card at h3
  linarith only [hsplit, hbad_le, h1, h2, h3]

lemma D_sqf_yProd_tight_bounds {K R zStar Wbad : ℕ}
    (hWb : 1 ≤ Wbad) (hR : 2 ≤ R) (hz : 10 ^ 16 * (K * K + 1) ≤ zStar)
    {A : ℝ} (hA : 0 ≤ A) (hI_pos : 0 < TZPS.I1 (Wz zStar Wbad) A R)
    (hratio : (K : ℝ) * (TZPS.M1 (Wz zStar Wbad) A R / TZPS.I1 (Wz zStar Wbad) A R) ≤ 1 / (10 ^ 7 : ℝ)) :
    (1 - 1 / (10 ^ 6 : ℝ)) * (TZPS.I1 (Wz zStar Wbad) A R) ^ K ≤
      TZPS.D_sqf K R (Wz zStar Wbad) (TZPS.yProd (Wz zStar Wbad) (fun _ => A) R) ∧
    TZPS.D_sqf K R (Wz zStar Wbad) (TZPS.yProd (Wz zStar Wbad) (fun _ => A) R) ≤
      (TZPS.I1 (Wz zStar Wbad) A R) ^ K := by
  set W := Wz zStar Wbad
  have hBox_univ : BoxSW R W (Finset.univ : Finset (Fin K)) = TZPS.SqfTupleBox K R W := by
    ext u; simp [BoxSW, TZPS.SqfTupleBox]
  have hwS_eq : ∀ u : Fin K → ℕ,
      wSW W A R Finset.univ u = (∏ i : Fin K, TZPS.wt1 W A R (u i)) ^ 2 / (∏ i : Fin K, ((u i).totient : ℝ)) := fun u => by
    unfold wSW; rw [Finset.prod_div_distrib, Finset.prod_pow]
  constructor
  · have hgood := goodS_mass_tight hWb hR hz hA hI_pos hratio (Finset.univ : Finset (Fin K))
    rw [Finset.card_univ, Fintype.card_fin] at hgood
    have hstep : (1 - 1 / (10 ^ 6 : ℝ)) * (TZPS.I1 W A R) ^ K ≤ (1 - 4 / (10 ^ 7 : ℝ)) * (TZPS.I1 W A R) ^ K :=
      mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hI_pos.le K)
    refine hstep.trans (hgood.trans ?_)
    rw [hBox_univ]; unfold TZPS.D_sqf
    have hsub : (TZPS.SqfTupleBox K R W).filter (fun u => Squarefree (∏ i : Fin K, u i) ∧
        ((∏ i : Fin K, u i : ℕ) : ℝ) ≤ (R : ℝ) ^ (3 / 4 : ℝ) ∧
        pfInvSumM (∏ i : Fin K, u i) ≤ 1 / (10 ^ 7 : ℝ)) ⊆
        (TZPS.SqfTupleBox K R W).filter (fun u => Squarefree (∏ i : Fin K, u i)) := fun u hu =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.1⟩
    have hpt : ∀ u ∈ (TZPS.SqfTupleBox K R W).filter (fun u => Squarefree (∏ i : Fin K, u i) ∧
          ((∏ i : Fin K, u i : ℕ) : ℝ) ≤ (R : ℝ) ^ (3 / 4 : ℝ) ∧
          pfInvSumM (∏ i : Fin K, u i) ≤ 1 / (10 ^ 7 : ℝ)),
        wSW W A R Finset.univ u = (TZPS.yProd W (fun _ => A) R u) ^ 2 / (∏ i : Fin K, ((u i).totient : ℝ)) := fun u hu => by
      obtain ⟨hu_sq, hsq, hprod_le, _⟩ := Finset.mem_filter.mp hu
      have hR34 : (R : ℝ) ^ (3 / 4 : ℝ) ≤ (R : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ R by omega)) (by norm_num : (3 / 4 : ℝ) ≤ 1)
      have hu_tb : u ∈ TZPS.TupleBox K R W := Finset.mem_filter.mpr ⟨hu_sq, hsq, by exact_mod_cast (hprod_le.trans hR34)⟩
      rw [hwS_eq]; unfold TZPS.yProd; simp only [hu_tb, ↓reduceIte]
    rw [Finset.sum_congr rfl hpt]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  · unfold TZPS.D_sqf
    have h1 : (∑ r ∈ (TZPS.SqfTupleBox K R W).filter (fun r => Squarefree (∏ i : Fin K, r i)),
          (TZPS.yProd W (fun _ => A) R r) ^ 2 / (∏ i : Fin K, ((r i).totient : ℝ))) ≤
        ∑ r ∈ TZPS.SqfTupleBox K R W, wSW W A R Finset.univ r := by
      refine (Finset.sum_le_sum fun r _ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ => wSW_nonneg A Finset.univ u)
      rw [hwS_eq]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (TZPS.yProd_nonneg (fun _ => hA) hR r)
        (TZPS.yProd_le_prod (fun _ => hA) hR r) 2) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    have hsum := sum_BoxSW_wSW (K := K) (R := R) (W := W) A Finset.univ
    rw [hBox_univ, Finset.card_univ, Fintype.card_fin] at hsum
    exact h1.trans_eq hsum

lemma D2_diag_yProd_tight_lower {K R zStar Wbad : ℕ}
    (hWb : 1 ≤ Wbad) (hR : 2 ≤ R) (hz : 10 ^ 16 * (K * K + 1) ≤ zStar)
    {A : ℝ} (hA : 0 ≤ A) (hI_pos : 0 < TZPS.I1 (Wz zStar Wbad) A R)
    (hratio : (K : ℝ) * (TZPS.M1 (Wz zStar Wbad) A R / TZPS.I1 (Wz zStar Wbad) A R) ≤ 1 / (10 ^ 7 : ℝ))
    (m : Fin K) :
    (1 - 1 / (10 ^ 6 : ℝ)) * (TZPS.J1 (Wz zStar Wbad) A R) ^ 2 * (TZPS.I1 (Wz zStar Wbad) A R) ^ (K - 1) ≤
      TZPS.D2_diag R (Wz zStar Wbad) m (TZPS.yProd (Wz zStar Wbad) (fun _ => A) R) := by
  set W := Wz zStar Wbad
  set S := Finset.univ.erase m
  have hS_card : S.card = K - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
  set Good := (BoxSW R W S).filter (fun u =>
    Squarefree (∏ i ∈ S, u i) ∧
    ((∏ i ∈ S, u i : ℕ) : ℝ) ≤ (R : ℝ) ^ (3 / 4 : ℝ) ∧
    pfInvSumM (∏ i ∈ S, u i) ≤ 1 / (10 ^ 7 : ℝ))
  have hgood_mass := goodS_mass_tight hWb hR hz hA hI_pos hratio S
  rw [hS_card] at hgood_mass
  have h1R : (1 : ℕ) ∈ TZPS.CoordSqf R W := TZPS.mem_CoordSqf_iff.mpr ⟨le_rfl, by omega, squarefree_one, Nat.coprime_one_left W⟩
  have hsub : Good ⊆ (TZPS.TupleBox K R W).filter (fun u => u m = 1) := by
    intro u hu; obtain ⟨huB, hsq, hprod_le, _⟩ := Finset.mem_filter.mp hu
    have hum : u m = 1 := by
      have hm := Fintype.mem_piFinset.mp huB m
      simp only [S, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, ↓reduceIte, Finset.mem_singleton] at hm
      exact hm
    have hu_sqbox : u ∈ TZPS.SqfTupleBox K R W := by
      rw [TZPS.SqfTupleBox, Fintype.mem_piFinset]; intro i
      have hi := Fintype.mem_piFinset.mp huB i
      by_cases him : i = m
      · subst him; rw [hum]; exact h1R
      · have hmem : i ∈ S := Finset.mem_erase.mpr ⟨him, Finset.mem_univ i⟩; simpa [hmem] using hi
    have hprod_eq : (∏ i : Fin K, u i) = ∏ i ∈ S, u i := by
      rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ m), hum, one_mul]
    have hR34 : (R : ℝ) ^ (3 / 4 : ℝ) ≤ (R : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ R by omega)) (by norm_num : (3 / 4 : ℝ) ≤ 1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hu_sqbox, hprod_eq.symm ▸ hsq,
      by rw [hprod_eq]; exact_mod_cast (hprod_le.trans hR34)⟩, hum⟩
  have hY_ge : ∀ u ∈ Good,
      (1 - 1 / (10 ^ 7 : ℝ)) * TZPS.J1 W A R * (∏ i ∈ S, TZPS.wt1 W A R (u i)) ≤
        TZPS.Ymarg R W m (TZPS.yProd W (fun _ => A) R) u := by
    intro u hu; obtain ⟨huB, hsqQ, hQ_le, hpfQ⟩ := Finset.mem_filter.mp hu
    set Q := ∏ i ∈ S, u i
    have hQ_pos : 0 < Q := Finset.prod_pos fun i hi => by
      have hm := Fintype.mem_piFinset.mp huB i; simp only [hi, ↓reduceIte, TZPS.mem_CoordSqf_iff] at hm; exact hm.1
    have hY_cop : (∏ i ∈ S, TZPS.wt1 W A R (u i)) *
          (∑ rm ∈ (TZPS.CoordSqf R W).filter (fun rm => Nat.Coprime rm Q), TZPS.wt1 W A R rm / (rm.totient : ℝ)) ≤
        TZPS.Ymarg R W m (TZPS.yProd W (fun _ => A) R) u := by
      unfold TZPS.Ymarg; rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun rm hrm => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          div_nonneg (TZPS.yProd_nonneg (fun _ => hA) hR _) (Nat.cast_nonneg _))
      obtain ⟨hrm_c, hcop_rm⟩ := Finset.mem_filter.mp hrm
      by_cases hrm_le : (rm : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ)
      · have hupd_sqbox : Function.update u m rm ∈ TZPS.SqfTupleBox K R W := by
          rw [TZPS.SqfTupleBox, Fintype.mem_piFinset]; intro i
          by_cases him : i = m
          · subst him; simpa using hrm_c
          · have hiS : i ∈ S := Finset.mem_erase.mpr ⟨him, Finset.mem_univ i⟩
            have hi := Fintype.mem_piFinset.mp huB i; simp only [hiS, ↓reduceIte] at hi; simpa [him] using hi
        have hupd_prod : (∏ i : Fin K, Function.update u m rm i) = rm * Q := by
          rw [← Finset.mul_prod_erase Finset.univ (Function.update u m rm) (Finset.mem_univ m), Function.update_self]
          congr 1; exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
        have hupd_sqf : Squarefree (∏ i : Fin K, Function.update u m rm i) := by
          rw [hupd_prod, Nat.squarefree_mul_iff]; exact ⟨hcop_rm, (TZPS.mem_CoordSqf_iff.mp hrm_c).2.2.1, hsqQ⟩
        have hupd_le : (∏ i : Fin K, Function.update u m rm i) ≤ R := by
          rw [hupd_prod]
          have hmulR : ((rm * Q : ℕ) : ℝ) ≤ (R : ℝ) := by
            rw [Nat.cast_mul]
            have h1 := mul_le_mul hrm_le hQ_le (Nat.cast_nonneg Q) (Real.rpow_nonneg (Nat.cast_nonneg R) _)
            rw [← Real.rpow_add (by exact_mod_cast (show 0 < R by omega))] at h1
            rwa [show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one] at h1
          exact_mod_cast hmulR
        have hupd_tb : Function.update u m rm ∈ TZPS.TupleBox K R W := Finset.mem_filter.mpr ⟨hupd_sqbox, hupd_sqf, hupd_le⟩
        have hy_eq : TZPS.yProd W (fun _ => A) R (Function.update u m rm) =
            TZPS.wt1 W A R rm * ∏ i ∈ S, TZPS.wt1 W A R (u i) := by
          unfold TZPS.yProd; simp only [hupd_tb, ↓reduceIte]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m), Function.update_self]
          congr 1; exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
        rw [hy_eq]; exact le_of_eq (by ring)
      · have hwt0 : TZPS.wt1 W A R rm = 0 := by unfold TZPS.wt1; split_ifs with h; exact absurd h.2.1 hrm_le; rfl
        rw [hwt0, zero_div, mul_zero]; exact div_nonneg (TZPS.yProd_nonneg (fun _ => hA) hR _) (Nat.cast_nonneg _)
    have hcop_ge : (1 - 1 / (10 ^ 7 : ℝ)) * TZPS.J1 W A R ≤
        ∑ rm ∈ (TZPS.CoordSqf R W).filter (fun rm => Nat.Coprime rm Q), TZPS.wt1 W A R rm / (rm.totient : ℝ) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (TZPS.CoordSqf R W) (fun rm => Nat.Coprime rm Q)
        (fun rm => TZPS.wt1 W A R rm / (rm.totient : ℝ))
      rw [← TZPS.J1_eq_sum_CoordSqf] at hsplit
      have hdrop_le : (∑ rm ∈ (TZPS.CoordSqf R W).filter (fun rm => ¬ Nat.Coprime rm Q), TZPS.wt1 W A R rm / (rm.totient : ℝ)) ≤
          (1 / (10 ^ 7 : ℝ)) * TZPS.J1 W A R := by
        have hpt_nc : ∀ rm ∈ (TZPS.CoordSqf R W).filter (fun rm => ¬ Nat.Coprime rm Q),
            TZPS.wt1 W A R rm / (rm.totient : ℝ) ≤
              ∑ p ∈ Q.primeFactors, if p ∣ rm then TZPS.wt1 W A R rm / (rm.totient : ℝ) else 0 := fun rm hrm => by
          have hg_ne1 : Nat.gcd rm Q ≠ 1 := fun h => (Finset.mem_filter.mp hrm).2 (Nat.coprime_iff_gcd_eq_one.mpr h)
          set p := (Nat.gcd rm Q).minFac
          have hp : p.Prime := Nat.minFac_prime hg_ne1
          have hpg : p ∣ Nat.gcd rm Q := Nat.minFac_dvd _
          have hp_mem : p ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpg.trans (Nat.gcd_dvd_right _ _), by omega⟩
          simpa [hpg.trans (Nat.gcd_dvd_left _ _)] using Finset.single_le_sum
            (f := fun q => if q ∣ rm then TZPS.wt1 W A R rm / (rm.totient : ℝ) else 0)
            (fun _ _ => by split_ifs; exact div_nonneg (TZPS.wt1_nonneg hA hR) (Nat.cast_nonneg _); exact le_rfl) hp_mem
        refine (Finset.sum_le_sum hpt_nc).trans ?_
        rw [Finset.sum_comm]
        have hper_p : ∀ p ∈ Q.primeFactors,
            (∑ rm ∈ (TZPS.CoordSqf R W).filter (fun rm => ¬ Nat.Coprime rm Q),
              if p ∣ rm then TZPS.wt1 W A R rm / (rm.totient : ℝ) else 0) ≤
            ((1 : ℝ) / ((p : ℝ) - 1)) * TZPS.J1 W A R := fun p hp => by
          rw [← Finset.sum_filter]
          have hsub_p : ((TZPS.CoordSqf R W).filter (fun rm => ¬ Nat.Coprime rm Q)).filter (fun rm => p ∣ rm) ⊆
              (TZPS.CoordSqf R W).filter (fun rm => p ∣ rm) :=
            fun rm hrm => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hrm).1).1, (Finset.mem_filter.mp hrm).2⟩
          have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_p
            (f := fun rm => TZPS.wt1 W A R rm / (rm.totient : ℝ))
            fun _ _ _ => div_nonneg (TZPS.wt1_nonneg hA hR) (Nat.cast_nonneg _)
          exact hle1.trans (sum_CoordSqf_dvd_prime_wt1_le_M hA hR (Nat.prime_of_mem_primeFactors hp))
        refine (Finset.sum_le_sum hper_p).trans ?_
        rw [← Finset.sum_mul]
        have hJ_nn : 0 ≤ TZPS.J1 W A R := Finset.sum_nonneg fun _ _ => div_nonneg (TZPS.wt1_nonneg hA hR) (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right hpfQ hJ_nn
      linarith
    have hprod_nn : 0 ≤ ∏ i ∈ S, TZPS.wt1 W A R (u i) := Finset.prod_nonneg fun i _ => TZPS.wt1_nonneg hA hR
    have hm := mul_le_mul_of_nonneg_left hcop_ge hprod_nn
    linarith [hY_cop, hm]
  unfold TZPS.D2_diag
  have hJ_nn : 0 ≤ TZPS.J1 W A R := Finset.sum_nonneg fun _ _ => div_nonneg (TZPS.wt1_nonneg hA hR) (Nat.cast_nonneg _)
  have h1 : (∑ u ∈ Good, (1 - 1 / (10 ^ 7 : ℝ)) ^ 2 * (TZPS.J1 W A R) ^ 2 * wSW W A R S u) ≤
      ∑ u ∈ Good, (TZPS.Ymarg R W m (TZPS.yProd W (fun _ => A) R) u) ^ 2 / (∏ i : Fin K, ((u i).totient : ℝ)) := by
    refine Finset.sum_le_sum fun u hu => ?_
    have hprod_nn : 0 ≤ ∏ i ∈ S, TZPS.wt1 W A R (u i) := Finset.prod_nonneg fun i _ => TZPS.wt1_nonneg hA hR
    have hsq := pow_le_pow_left₀ (by positivity) (hY_ge u hu) 2
    have hum : u m = 1 := (Finset.mem_filter.mp (hsub hu)).2
    have hphi_eq : (∏ i : Fin K, ((u i).totient : ℝ)) = ∏ i ∈ S, ((u i).totient : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => ((u i).totient : ℝ)) (Finset.mem_univ m), hum, Nat.totient_one, Nat.cast_one, one_mul]
    rw [hphi_eq]
    have hdiv := div_le_div_of_nonneg_right hsq (Finset.prod_nonneg (s := S) (f := fun i : Fin K => ((u i).totient : ℝ)) fun _ _ => Nat.cast_nonneg _)
    refine le_trans ?_ hdiv
    unfold wSW; rw [Finset.prod_div_distrib, Finset.prod_pow]; exact le_of_eq (by ring)
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun u : Fin K → ℕ => (TZPS.Ymarg R W m (TZPS.yProd W (fun _ => A) R) u) ^ 2 / (∏ i : Fin K, ((u i).totient : ℝ)))
    fun _ _ _ => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  rw [← Finset.mul_sum] at h1
  have h3 := mul_le_mul_of_nonneg_left hgood_mass (by positivity : 0 ≤ (1 - 1 / (10 ^ 7 : ℝ)) ^ 2 * (TZPS.J1 W A R) ^ 2)
  change (1 - 1 / (10 ^ 7 : ℝ)) ^ 2 * (TZPS.J1 W A R) ^ 2 * ((1 - 4 / (10 ^ 7 : ℝ)) * (TZPS.I1 W A R) ^ (K - 1)) ≤
      (1 - 1 / (10 ^ 7 : ℝ)) ^ 2 * (TZPS.J1 W A R) ^ 2 * ∑ u ∈ Good, wSW W A R S u at h3
  have hcoeff : (1 - 1 / (10 ^ 6 : ℝ)) ≤ (1 - 1 / (10 ^ 7 : ℝ)) ^ 2 * (1 - 4 / (10 ^ 7 : ℝ)) := by norm_num
  have h4 := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ (TZPS.J1 W A R) ^ 2 * (TZPS.I1 W A R) ^ (K - 1))
  linarith only [h1, h2, h3, h4,
    show (1 - 1 / (10 ^ 7 : ℝ)) ^ 2 * (TZPS.J1 W A R) ^ 2 * ((1 - 4 / (10 ^ 7 : ℝ)) * (TZPS.I1 W A R) ^ (K - 1)) =
      (1 - 1 / (10 ^ 7 : ℝ)) ^ 2 * (1 - 4 / (10 ^ 7 : ℝ)) * ((TZPS.J1 W A R) ^ 2 * (TZPS.I1 W A R) ^ (K - 1)) by ring,
    show (1 - 1 / (10 ^ 6 : ℝ)) * (TZPS.J1 W A R) ^ 2 * (TZPS.I1 W A R) ^ (K - 1) =
      (1 - 1 / (10 ^ 6 : ℝ)) * ((TZPS.J1 W A R) ^ 2 * (TZPS.I1 W A R) ^ (K - 1)) by ring]

/-- Pair diagonal target `D2_pair R W i j y = ∑_{u ∈ TupleBox, u i = u j = 1} yRest(u)^2 / ∏ φ(u ℓ)`. -/
noncomputable def D2_pair {K : ℕ} (R W : ℕ) (i j : Fin K) (y : (Fin K → ℕ) → ℝ) : ℝ :=
  ∑ u ∈ (TZPS.TupleBox K R W).filter (fun u => u i = 1 ∧ u j = 1),
    (TZPS.yRest R W i j y u) ^ 2 / (∏ ℓ : Fin K, ((u ℓ).totient : ℝ))

lemma D2_pair_yProd_upper {K R W : ℕ} {i j : Fin K} (hij : i ≠ j)
    (hR : 2 ≤ R) {A : ℝ} (hA : 0 ≤ A) :
    D2_pair R W i j (TZPS.yProd W (fun _ => A) R) ≤
      (TZPS.J1 W A R) ^ 4 * (TZPS.I1 W A R) ^ (K - 2) := by
  set S := (Finset.univ.erase i).erase j
  have hj_in : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hS_card : S.card = K - 2 := by
    rw [Finset.card_erase_of_mem hj_in, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
  have hsub : (TZPS.TupleBox K R W).filter (fun u => u i = 1 ∧ u j = 1) ⊆ BoxSW R W S := by
    intro u hu; obtain ⟨hu_tb, hui, huj⟩ := Finset.mem_filter.mp hu
    have hu_sq := (Finset.mem_filter.mp hu_tb).1
    rw [BoxSW, Fintype.mem_piFinset]; intro ℓ
    by_cases hlj : ℓ = j
    · subst hlj; simp [S, huj]
    · by_cases hli : ℓ = i
      · subst hli; simp [S, hui]
      · have hℓS : ℓ ∈ S := Finset.mem_erase.mpr ⟨hlj, Finset.mem_erase.mpr ⟨hli, Finset.mem_univ ℓ⟩⟩
        simp only [hℓS, ↓reduceIte]; exact Fintype.mem_piFinset.mp hu_sq ℓ
  have hJ_nn : 0 ≤ TZPS.J1 W A R := Finset.sum_nonneg fun _ _ => div_nonneg (TZPS.wt1_nonneg hA hR) (Nat.cast_nonneg _)
  have hpt : ∀ u ∈ (TZPS.TupleBox K R W).filter (fun u => u i = 1 ∧ u j = 1),
      (TZPS.yRest R W i j (TZPS.yProd W (fun _ => A) R) u) ^ 2 / (∏ ℓ : Fin K, ((u ℓ).totient : ℝ)) ≤
        (TZPS.J1 W A R) ^ 4 * wSW W A R S u := by
    intro u hu; obtain ⟨_, hui, huj⟩ := Finset.mem_filter.mp hu
    have hyR_le : TZPS.yRest R W i j (TZPS.yProd W (fun _ => A) R) u ≤
        (TZPS.J1 W A R) ^ 2 * ∏ ℓ ∈ S, TZPS.wt1 W A R (u ℓ) := by
      unfold TZPS.yRest
      have hterm : ∀ a ∈ TZPS.CoordSqf R W, ∀ b ∈ TZPS.CoordSqf R W,
          TZPS.yProd W (fun _ => A) R (TZPS.upd2 i j u a b) / ((a.totient : ℝ) * (b.totient : ℝ)) ≤
            (TZPS.wt1 W A R a / (a.totient : ℝ)) * (TZPS.wt1 W A R b / (b.totient : ℝ)) *
              ∏ ℓ ∈ S, TZPS.wt1 W A R (u ℓ) := fun a _ b _ => by
        have h1 := TZPS.yProd_le_prod (W := W) (A := fun _ => A) (R := R) (fun _ => hA) hR (TZPS.upd2 i j u a b)
        have hsplit : (∏ ℓ : Fin K, TZPS.wt1 W A R (TZPS.upd2 i j u a b ℓ)) =
            TZPS.wt1 W A R a * TZPS.wt1 W A R b * ∏ ℓ ∈ S, TZPS.wt1 W A R (u ℓ) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
              ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_in]
          have hli_u : TZPS.upd2 i j u a b i = a := by unfold TZPS.upd2; rw [Function.update_of_ne hij, Function.update_self]
          have hlj_u : TZPS.upd2 i j u a b j = b := by unfold TZPS.upd2; rw [Function.update_self]
          rw [hli_u, hlj_u]
          have hrest : (∏ ℓ ∈ S, TZPS.wt1 W A R (TZPS.upd2 i j u a b ℓ)) = ∏ ℓ ∈ S, TZPS.wt1 W A R (u ℓ) :=
            Finset.prod_congr rfl fun ℓ hℓ => by
              have h1 := (Finset.mem_erase.mp hℓ).1; have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hℓ).2).1
              unfold TZPS.upd2; rw [Function.update_of_ne h1, Function.update_of_ne h2]
          rw [hrest]; ring
        rw [hsplit] at h1
        exact (div_le_div_of_nonneg_right h1 (by positivity)).trans_eq (by ring)
      have hsum := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hterm a ha b hb
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum] at hsum
      rw [← Finset.sum_mul, ← TZPS.J1_eq_sum_CoordSqf] at hsum
      exact hsum.trans_eq (by ring)
    have hyR_nn : 0 ≤ TZPS.yRest R W i j (TZPS.yProd W (fun _ => A) R) u :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => div_nonneg (TZPS.yProd_nonneg (fun _ => hA) hR _) (by positivity)
    have hsq := pow_le_pow_left₀ hyR_nn hyR_le 2
    have hphi_eq : (∏ ℓ : Fin K, ((u ℓ).totient : ℝ)) = ∏ ℓ ∈ S, ((u ℓ).totient : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun ℓ => ((u ℓ).totient : ℝ)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) (fun ℓ => ((u ℓ).totient : ℝ)) hj_in,
          hui, huj, Nat.totient_one, Nat.cast_one, one_mul, one_mul]
    rw [hphi_eq]
    have hdiv := div_le_div_of_nonneg_right hsq (Finset.prod_nonneg (s := S) (f := fun ℓ => ((u ℓ).totient : ℝ)) fun _ _ => Nat.cast_nonneg _)
    refine hdiv.trans_eq ?_
    unfold wSW; rw [Finset.prod_div_distrib, Finset.prod_pow]; ring
  unfold D2_pair
  refine (Finset.sum_le_sum hpt).trans ?_
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun u => (TZPS.J1 W A R) ^ 4 * wSW W A R S u)
    fun u _ _ => mul_nonneg (pow_nonneg hJ_nn 4) (wSW_nonneg A S u)
  have hrhs : (∑ u ∈ BoxSW R W S, (TZPS.J1 W A R) ^ 4 * wSW W A R S u) = (TZPS.J1 W A R) ^ 4 * (TZPS.I1 W A R) ^ (K - 2) := by
    rw [← Finset.mul_sum, sum_BoxSW_wSW, hS_card]
  exact hle.trans_eq hrhs

/-! ### Fixed universal Maynard-Tao parameters `A_fixed`, `m_fixed`, `K_fixed` -/

noncomputable def A_fixed : ℝ := 4 * Real.exp ((10 : ℝ) ^ 25)

noncomputable def m_fixed : ℕ :=
  ⌊(1 / (10 ^ 8 : ℝ)) * A_fixed / (16 * Real.log (1 + A_fixed / 4))⌋₊

noncomputable def K_fixed : ℕ := 4 * m_fixed

lemma A_fixed_ge_100 : (100 : ℝ) ≤ A_fixed := by
  unfold A_fixed
  have h1 : (10 : ℝ) ^ 25 + 1 ≤ Real.exp ((10 : ℝ) ^ 25) := by linarith [Real.add_one_le_exp ((10 : ℝ) ^ 25)]
  have h2 : (100 : ℝ) ≤ 4 * ((10 : ℝ) ^ 25 + 1) := by norm_num
  linarith

lemma log_one_add_A_fixed_bounds :
    (10 : ℝ) ^ 25 ≤ Real.log (1 + A_fixed / 4) ∧
    Real.log (1 + A_fixed / 4) ≤ 2 * (10 : ℝ) ^ 25 := by
  have hA4 : A_fixed / 4 = Real.exp ((10 : ℝ) ^ 25) := by unfold A_fixed; ring
  rw [hA4]
  constructor
  · have h1 := Real.log_le_log (Real.exp_pos _) (by linarith : Real.exp ((10 : ℝ) ^ 25) ≤ 1 + Real.exp ((10 : ℝ) ^ 25))
    rwa [Real.log_exp] at h1
  · have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have het : (1 : ℝ) ≤ Real.exp ((10 : ℝ) ^ 25) := Real.one_le_exp (by positivity)
    have hle : 1 + Real.exp ((10 : ℝ) ^ 25) ≤ Real.exp ((10 : ℝ) ^ 25 + 1) := by
      rw [Real.exp_add]; nlinarith
    have hlog := Real.log_le_log (by positivity) hle
    rw [Real.log_exp] at hlog
    have h1 : (10 : ℝ) ^ 25 + 1 ≤ 2 * (10 : ℝ) ^ 25 := by norm_num
    linarith

lemma m_fixed_bounds :
    2 ≤ m_fixed ∧
    (1 / (10 ^ 8 : ℝ)) * A_fixed / (32 * Real.log (1 + A_fixed / 4)) ≤ (m_fixed : ℝ) ∧
    (m_fixed : ℝ) ≤ (1 / (10 ^ 8 : ℝ)) * A_fixed / (16 * Real.log (1 + A_fixed / 4)) := by
  set t : ℝ := (10 : ℝ) ^ 25
  set q : ℝ := (1 / (10 ^ 8 : ℝ)) * A_fixed / (16 * Real.log (1 + A_fixed / 4))
  have hlog := log_one_add_A_fixed_bounds
  have hlog_pos : 0 < Real.log (1 + A_fixed / 4) := by linarith [hlog.1, show (0 : ℝ) < (10 : ℝ) ^ 25 by norm_num]
  have hq2 : (2 : ℝ) ≤ q := by
    dsimp only [q]
    rw [le_div_iff₀ (by positivity)]
    have hexp3 : (t / 3) ^ 3 ≤ Real.exp t := by
      have h1 : t / 3 ≤ Real.exp (t / 3) := by linarith [Real.add_one_le_exp (t / 3)]
      have h2 := pow_le_pow_left₀ (by dsimp only [t]; positivity) h1 3
      rw [← Real.exp_nat_mul] at h2
      rwa [show ((3 : ℕ) : ℝ) * (t / 3) = t by push_cast; ring] at h2
    have hA_ge : 4 * (t / 3) ^ 3 ≤ A_fixed := by
      unfold A_fixed; change 4 * (t / 3) ^ 3 ≤ 4 * Real.exp t; linarith
    have hden_le : 2 * (16 * Real.log (1 + A_fixed / 4)) ≤ 64 * t := by dsimp only [t]; linarith [hlog.2]
    have hnum : 64 * t ≤ (1 / (10 ^ 8 : ℝ)) * (4 * (t / 3) ^ 3) := by dsimp only [t]; norm_num
    linarith
  have hq_nn : 0 ≤ q := by linarith
  refine ⟨Nat.le_floor hq2, ?_, Nat.floor_le hq_nn⟩
  have hlt : q - 1 < (m_fixed : ℝ) := Nat.sub_one_lt_floor q
  have hhalf : (1 / (10 ^ 8 : ℝ)) * A_fixed / (32 * Real.log (1 + A_fixed / 4)) = q / 2 := by dsimp only [q]; ring
  rw [hhalf]; linarith

lemma K_fixed_ratio_le :
    (K_fixed : ℝ) * (4 * Real.log (1 + A_fixed / 4) / A_fixed) ≤ 1 / (10 ^ 8 : ℝ) := by
  unfold K_fixed; push_cast
  have hA_pos : 0 < A_fixed := by linarith [A_fixed_ge_100]
  have hlog_pos : 0 < Real.log (1 + A_fixed / 4) := by linarith [log_one_add_A_fixed_bounds.1, show (0 : ℝ) < (10 : ℝ) ^ 25 by norm_num]
  have hm := m_fixed_bounds.2.2
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 4))
    (by positivity : 0 ≤ 4 * Real.log (1 + A_fixed / 4) / A_fixed)
  refine h1.trans_eq ?_
  set L := Real.log (1 + A_fixed / 4)
  have hL_ne : L ≠ 0 := hlog_pos.ne'
  field_simp [hA_pos.ne', hL_ne]; ring

end Merikoski4
