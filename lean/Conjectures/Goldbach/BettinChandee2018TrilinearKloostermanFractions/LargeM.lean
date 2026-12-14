import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.IncompleteKloosterman
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagDefs

open Finset BigOperators

namespace BettinChandee

private lemma log_add_one_le_rpow {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    Real.log x + 1 ≤ (1 / δ + 1) * x ^ δ := by
  have hx_pos : 0 < x := by linarith only [hx]
  have hpow_pos : 0 < x ^ δ := Real.rpow_pos_of_pos hx_pos δ
  have hpow_ge1 : 1 ≤ x ^ δ := Real.one_le_rpow hx hδ.le
  have hlog : Real.log (x ^ δ) ≤ x ^ δ - 1 := Real.log_le_sub_one_of_pos hpow_pos
  rw [Real.log_rpow hx_pos] at hlog
  have hlog_le : Real.log x ≤ (1 / δ) * x ^ δ := by
    rw [one_div_mul_eq_div, le_div_iff₀ hδ]
    linarith only [hlog]
  have hrhs : (1 / δ + 1) * x ^ δ = (1 / δ) * x ^ δ + x ^ δ := by ring
  linarith only [hlog_le, hpow_ge1, hrhs]

private lemma dyadic_eq_Icc (M : ℝ) :
    dyadic M = Finset.Icc (⌊M / 2⌋₊ + 1) ⌊M⌋₊ := by
  ext m
  simp only [dyadic, Finset.mem_Ioc, Finset.mem_Icc]
  omega

private lemma floor_half_add_one_le_floor {M : ℝ} (hM : 1 ≤ M) :
    ⌊M / 2⌋₊ + 1 ≤ ⌊M⌋₊ := by
  set k := ⌊M / 2⌋₊
  have hk : (k : ℝ) ≤ M / 2 := Nat.floor_le (by linarith only [hM])
  have hle : ((k + 1 : ℕ) : ℝ) ≤ M := by
    push_cast
    by_cases hk0 : k = 0
    · rw [hk0]; push_cast; linarith only [hM]
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      linarith only [hk, hk1]
  exact (Nat.le_floor_iff (by linarith only [hM])).mpr hle

private lemma invVal_modEq_of_dvd {m d γ : ℕ} (hd : 1 ≤ d) (hγ : 1 ≤ γ)
    (hdγ : d ∣ γ) (hcop : Nat.Coprime m γ) :
    invVal m γ ≡ invVal m d [MOD d] := by
  have hcop_d : Nat.Coprime m d := hcop.coprime_dvd_right hdγ
  have h1 : m * invVal m γ ≡ 1 [MOD d] := (invVal_mul_modEq hγ hcop).of_dvd hdγ
  have h2 : m * invVal m d ≡ 1 [MOD d] := invVal_mul_modEq hd hcop_d
  exact Nat.ModEq.cancel_left_of_coprime hcop_d.symm (h1.trans h2.symm)

private lemma eC_phaseDiff_one_eq_lcm {n₁ n₂ a m : ℕ} {ϑ : ℤ} {lam : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hm : 1 ≤ m)
    (hcop : Nat.Coprime m (Nat.lcm n₁ n₂)) :
    let g₀ := Nat.gcd n₁ n₂
    let r₁ := n₁ / g₀
    let r₂ := n₂ / g₀
    let γ := Nat.lcm n₁ n₂
    eC (phaseDiff 1 m n₁ n₂ a a ϑ lam) =
      eC ((((ϑ * (a : ℤ) * ((r₂ : ℤ) - (r₁ : ℤ))) * (invVal m γ : ℤ) : ℤ) : ℝ) / (γ : ℝ)) *
        eC (lam * (ϑ : ℝ) * (a : ℝ) * (1 / (n₁ : ℝ) - 1 / (n₂ : ℝ)) / (m : ℝ)) := by
  dsimp only
  set g₀ := Nat.gcd n₁ n₂
  set r₁ := n₁ / g₀
  set r₂ := n₂ / g₀
  set γ := Nat.lcm n₁ n₂
  have hg₀_pos : 1 ≤ g₀ := Nat.gcd_pos_of_pos_left n₂ hn₁
  have hr₁_mul : g₀ * r₁ = n₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left n₁ n₂)
  have hr₂_mul : g₀ * r₂ = n₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right n₁ n₂)
  have hr₁_pos : 1 ≤ r₁ := Nat.div_pos (Nat.le_of_dvd hn₁ (Nat.gcd_dvd_left n₁ n₂)) hg₀_pos
  have hr₂_pos : 1 ≤ r₂ := Nat.div_pos (Nat.le_of_dvd hn₂ (Nat.gcd_dvd_right n₁ n₂)) hg₀_pos
  have hγ_pos : 1 ≤ γ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hγ_r₂ : γ = r₂ * n₁ := by
    apply Nat.eq_of_mul_eq_mul_left hg₀_pos
    calc g₀ * γ = n₁ * n₂ := Nat.gcd_mul_lcm n₁ n₂
      _ = n₁ * (g₀ * r₂) := by rw [hr₂_mul]
      _ = g₀ * (r₂ * n₁) := by ring
  have hγ_r₁ : γ = r₁ * n₂ := by
    apply Nat.eq_of_mul_eq_mul_left hg₀_pos
    calc g₀ * γ = n₁ * n₂ := Nat.gcd_mul_lcm n₁ n₂
      _ = (g₀ * r₁) * n₂ := by rw [hr₁_mul]
      _ = g₀ * (r₁ * n₂) := by ring
  have h1 := invVal_modEq_of_dvd hn₁ hγ_pos (Nat.dvd_lcm_left n₁ n₂) hcop
  have h2 := invVal_modEq_of_dvd hn₂ hγ_pos (Nat.dvd_lcm_right n₁ n₂) hcop
  obtain ⟨k₁, hk₁⟩ := Nat.modEq_iff_dvd.mp h1
  obtain ⟨k₂, hk₂⟩ := Nat.modEq_iff_dvd.mp h2
  rw [← eC_add]
  apply eC_eq_of_int_sub (k := ϑ * (a : ℤ) * (k₁ - k₂))
  have hn₁0 : (n₁ : ℝ) ≠ 0 := by positivity
  have hn₂0 : (n₂ : ℝ) ≠ 0 := by positivity
  have hr₁0 : (r₁ : ℝ) ≠ 0 := by positivity
  have hr₂0 : (r₂ : ℝ) ≠ 0 := by positivity
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hγ1R : (γ : ℝ) = (r₂ : ℝ) * (n₁ : ℝ) := by exact_mod_cast hγ_r₂
  have hγ2R : (γ : ℝ) = (r₁ : ℝ) * (n₂ : ℝ) := by exact_mod_cast hγ_r₁
  have hk₁R : (invVal m n₁ : ℝ) - (invVal m γ : ℝ) = (n₁ : ℝ) * (k₁ : ℝ) := by exact_mod_cast hk₁
  have hk₂R : (invVal m n₂ : ℝ) - (invVal m γ : ℝ) = (n₂ : ℝ) * (k₂ : ℝ) := by exact_mod_cast hk₂
  have hq1 : (invVal m n₁ : ℝ) / (n₁ : ℝ) - (r₂ : ℝ) * (invVal m γ : ℝ) / (γ : ℝ) = (k₁ : ℝ) := by
    rw [hγ1R, mul_div_mul_left _ _ hr₂0, ← sub_div, hk₁R, mul_div_cancel_left₀ _ hn₁0]
  have hq2 : (invVal m n₂ : ℝ) / (n₂ : ℝ) - (r₁ : ℝ) * (invVal m γ : ℝ) / (γ : ℝ) = (k₂ : ℝ) := by
    rw [hγ2R, mul_div_mul_left _ _ hr₁0, ← sub_div, hk₂R, mul_div_cancel_left₀ _ hn₂0]
  have hsmooth :
      lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * (n₁ : ℝ)) -
        lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * (n₂ : ℝ)) =
      lam * (ϑ : ℝ) * (a : ℝ) * (1 / (n₁ : ℝ) - 1 / (n₂ : ℝ)) / (m : ℝ) := by
    field_simp [hm0, hn₁0, hn₂0]
  unfold phaseDiff phaseBC
  simp only [one_mul, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
  have hrew :
      ((ϑ : ℝ) * (a : ℝ) * (invVal m n₁ : ℝ) / (n₁ : ℝ) +
          lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * (n₁ : ℝ)) -
        ((ϑ : ℝ) * (a : ℝ) * (invVal m n₂ : ℝ) / (n₂ : ℝ) +
          lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * (n₂ : ℝ)))) -
      ((ϑ : ℝ) * (a : ℝ) * ((r₂ : ℝ) - (r₁ : ℝ)) * (invVal m γ : ℝ) / (γ : ℝ) +
        lam * (ϑ : ℝ) * (a : ℝ) * (1 / (n₁ : ℝ) - 1 / (n₂ : ℝ)) / (m : ℝ)) =
      (ϑ : ℝ) * (a : ℝ) *
        (((invVal m n₁ : ℝ) / (n₁ : ℝ) - (r₂ : ℝ) * (invVal m γ : ℝ) / (γ : ℝ)) -
         ((invVal m n₂ : ℝ) / (n₂ : ℝ) - (r₁ : ℝ) * (invVal m γ : ℝ) / (γ : ℝ))) +
      (lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * (n₁ : ℝ)) -
        lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * (n₂ : ℝ)) -
        lam * (ϑ : ℝ) * (a : ℝ) * (1 / (n₁ : ℝ) - 1 / (n₂ : ℝ)) / (m : ℝ)) := by
    ring
  rw [hrew, hq1, hq2, hsmooth, sub_self, add_zero]

private lemma total_variation_div_nat_le {L R : ℕ} (hL : 1 ≤ L) (hLR : L ≤ R) (c : ℝ) :
    ∑ m ∈ Finset.Ico L R, |c / (m : ℝ) - c / ((m + 1 : ℕ) : ℝ)| ≤ |c| / (L : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
  by_cases hc : 0 ≤ c
  · have hanti : ∀ m ∈ Finset.Ico L R, c / ((m + 1 : ℕ) : ℝ) ≤ c / (m : ℝ) := by
      intro m hm
      have hm1 : 1 ≤ m := by have := (Finset.mem_Ico.mp hm).1; omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      exact div_le_div_of_nonneg_left hc hm_pos hle
    rw [total_variation_antitone_le hLR (fun m => c / (m : ℝ)) hanti, abs_of_nonneg hc]
    have hnn : 0 ≤ c / (R : ℝ) := div_nonneg hc hR_pos.le
    linarith only [hnn]
  · push Not at hc
    have hmono : ∀ m ∈ Finset.Ico L R, c / (m : ℝ) ≤ c / ((m + 1 : ℕ) : ℝ) := by
      intro m hm
      have hm1 : 1 ≤ m := by have := (Finset.mem_Ico.mp hm).1; omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      have h := div_le_div_of_nonneg_left (neg_nonneg.mpr hc.le) hm_pos hle
      rw [neg_div, neg_div] at h
      linarith only [h]
    rw [total_variation_monotone_le hLR (fun m => c / (m : ℝ)) hmono, abs_of_neg hc, neg_div]
    have hnp : c / (R : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc.le hR_pos.le
    linarith only [hnp]

private lemma smooth_phase_var_le {M N A : ℝ} {n₁ n₂ a : ℕ} {ϑ : ℤ} {lam : ℝ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hA : 1 ≤ A) (hlam : |lam| ≤ 1)
    (hn₁ : n₁ ∈ dyadic N) (hn₂ : n₂ ∈ dyadic N) (ha : a ∈ dyadic A) :
    let c := lam * (ϑ : ℝ) * (a : ℝ) * (1 / (n₁ : ℝ) - 1 / (n₂ : ℝ))
    ∑ m ∈ Finset.Ico (⌊M / 2⌋₊ + 1) ⌊M⌋₊,
      |c / (m : ℝ) - c / ((m + 1 : ℕ) : ℝ)| ≤
      4 * (((Int.natAbs ϑ : ℝ) * A) / (M * N)) := by
  dsimp only
  set c := lam * (ϑ : ℝ) * (a : ℝ) * (1 / (n₁ : ℝ) - 1 / (n₂ : ℝ))
  have hLR := floor_half_add_one_le_floor hM
  have h1 := total_variation_div_nat_le (by omega : 1 ≤ ⌊M / 2⌋₊ + 1) hLR c
  have hL_gt : M / 2 < ((⌊M / 2⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one (M / 2)
  have hM_pos : 0 < M := by linarith only [hM]
  have hN_pos : 0 < N := by linarith only [hN]
  have hinvL : 1 / ((⌊M / 2⌋₊ + 1 : ℕ) : ℝ) ≤ 2 / M := by
    have hL_pos : (0 : ℝ) < ((⌊M / 2⌋₊ + 1 : ℕ) : ℝ) := by linarith only [hL_gt, hM_pos]
    rw [div_le_div_iff₀ hL_pos hM_pos]
    linarith only [hL_gt]
  have hdiff_le : |1 / (n₁ : ℝ) - 1 / (n₂ : ℝ)| ≤ 2 / N := by
    have hn₁_gt : N / 2 < (n₁ : ℝ) := dyadic_gt_half hn₁
    have hn₂_gt : N / 2 < (n₂ : ℝ) := dyadic_gt_half hn₂
    have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by linarith only [hn₁_gt, hN_pos]
    have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := by linarith only [hn₂_gt, hN_pos]
    have h1_le : 1 / (n₁ : ℝ) ≤ 2 / N := by
      rw [div_le_div_iff₀ hn₁_pos hN_pos]; linarith only [hn₁_gt]
    have h2_le : 1 / (n₂ : ℝ) ≤ 2 / N := by
      rw [div_le_div_iff₀ hn₂_pos hN_pos]; linarith only [hn₂_gt]
    have h1_nn : 0 ≤ 1 / (n₁ : ℝ) := by positivity
    have h2_nn : 0 ≤ 1 / (n₂ : ℝ) := by positivity
    rw [abs_le]
    constructor <;> linarith only [h1_le, h2_le, h1_nn, h2_nn]
  have ha_le : (a : ℝ) ≤ A := dyadic_le (by linarith only [hA]) ha
  have habs_ϑ : |(ϑ : ℝ)| = (Int.natAbs ϑ : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have habs_a : |(a : ℝ)| = (a : ℝ) := abs_of_nonneg (Nat.cast_nonneg a)
  have hc_le : |c| ≤ (Int.natAbs ϑ : ℝ) * A * (2 / N) := by
    dsimp only [c]
    rw [abs_mul, abs_mul, abs_mul, habs_ϑ, habs_a]
    have h12 : |lam| * (Int.natAbs ϑ : ℝ) ≤ (Int.natAbs ϑ : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hlam (Nat.cast_nonneg ϑ.natAbs)
    have h123 : |lam| * (Int.natAbs ϑ : ℝ) * (a : ℝ) ≤ (Int.natAbs ϑ : ℝ) * A :=
      mul_le_mul h12 ha_le (Nat.cast_nonneg a) (Nat.cast_nonneg ϑ.natAbs)
    exact mul_le_mul h123 hdiff_le (abs_nonneg _) (by positivity)
  calc
    ∑ m ∈ Finset.Ico (⌊M / 2⌋₊ + 1) ⌊M⌋₊, |c / (m : ℝ) - c / ((m + 1 : ℕ) : ℝ)|
      ≤ |c| / ((⌊M / 2⌋₊ + 1 : ℕ) : ℝ) := h1
    _ = |c| * (1 / ((⌊M / 2⌋₊ + 1 : ℕ) : ℝ)) := by ring
    _ ≤ ((Int.natAbs ϑ : ℝ) * A * (2 / N)) * (2 / M) :=
        mul_le_mul hc_le hinvL (by positivity) (by positivity)
    _ = 4 * (((Int.natAbs ϑ : ℝ) * A) / (M * N)) := by ring

private lemma gcd_mul_dvd_mul_gcd (x y z : ℕ) :
    Nat.gcd (x * y) z ∣ Nat.gcd x z * Nat.gcd y z := by
  by_cases hz : z = 0
  · subst hz; simp
  · set g := Nat.gcd x z
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right x (Nat.pos_of_ne_zero hz)
    have hx : g * (x / g) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x z)
    have hz' : g * (z / g) = z := Nat.mul_div_cancel' (Nat.gcd_dvd_right x z)
    have hcop : Nat.Coprime (x / g) (z / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have h1 : Nat.gcd (x * y) z = g * Nat.gcd y (z / g) := by
      conv_lhs => rw [← hx, ← hz', mul_assoc]
      rw [Nat.gcd_mul_left, hcop.gcd_mul_left_cancel]
    rw [h1]
    exact Nat.mul_dvd_mul_left g
      (Nat.dvd_gcd (Nat.gcd_dvd_left y (z / g))
        ((Nat.gcd_dvd_right y (z / g)).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right x z))))

private lemma coprime_sub_natAbs_mul {r₁ r₂ : ℕ} (hcop : Nat.Coprime r₁ r₂) :
    Nat.Coprime ((r₂ : ℤ) - (r₁ : ℤ)).natAbs (r₁ * r₂) := by
  refine Nat.coprime_of_dvd fun p hp hpd hpmul => ?_
  have hpZ : (p : ℤ) ∣ (r₂ : ℤ) - (r₁ : ℤ) := Int.natCast_dvd.mpr hpd
  rcases hp.dvd_mul.mp hpmul with hp1 | hp2
  · have hp2 : p ∣ r₂ := by
      have h1 : (p : ℤ) ∣ (r₁ : ℤ) := Int.natCast_dvd_natCast.mpr hp1
      exact Int.natCast_dvd_natCast.mp (by simpa using dvd_add hpZ h1)
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hp1 hp2)
  · have hp1 : p ∣ r₁ := by
      have h2 : (p : ℤ) ∣ (r₂ : ℤ) := Int.natCast_dvd_natCast.mpr hp2
      exact Int.natCast_dvd_natCast.mp (by simpa using dvd_sub h2 hpZ)
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hp1 hp2)

private lemma gcd_alpha_le {a g₀ r₁ r₂ : ℕ} {ϑ : ℤ}
    (hg₀ : 1 ≤ g₀) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (hcop_r : Nat.Coprime r₁ r₂) (hcop_ϑ : Nat.Coprime (g₀ * (r₁ * r₂)) ϑ.natAbs) :
    Nat.gcd (ϑ * (a : ℤ) * ((r₂ : ℤ) - (r₁ : ℤ))).natAbs (g₀ * (r₁ * r₂)) ≤
      Nat.gcd a (g₀ * (r₁ * r₂)) * g₀ := by
  set γ := g₀ * (r₁ * r₂)
  have hγ_pos : 1 ≤ γ := Nat.mul_pos hg₀ (Nat.mul_pos hr₁ hr₂)
  have h1 : (ϑ * (a : ℤ) * ((r₂ : ℤ) - (r₁ : ℤ))).natAbs =
      ϑ.natAbs * (a * ((r₂ : ℤ) - (r₁ : ℤ)).natAbs) := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, mul_assoc]
  rw [h1, hcop_ϑ.symm.gcd_mul_left_cancel]
  have hdvd1 : Nat.gcd (a * ((r₂ : ℤ) - (r₁ : ℤ)).natAbs) γ ∣
      Nat.gcd a γ * Nat.gcd ((r₂ : ℤ) - (r₁ : ℤ)).natAbs γ :=
    gcd_mul_dvd_mul_gcd a ((r₂ : ℤ) - (r₁ : ℤ)).natAbs γ
  have hcop_diff : Nat.Coprime ((r₂ : ℤ) - (r₁ : ℤ)).natAbs (r₁ * r₂) :=
    coprime_sub_natAbs_mul hcop_r
  have h2 : Nat.gcd ((r₂ : ℤ) - (r₁ : ℤ)).natAbs γ =
      Nat.gcd ((r₂ : ℤ) - (r₁ : ℤ)).natAbs g₀ := by
    dsimp only [γ]
    rw [Nat.gcd_comm, Nat.mul_comm, hcop_diff.symm.gcd_mul_left_cancel, Nat.gcd_comm]
  have hdvd2 : Nat.gcd ((r₂ : ℤ) - (r₁ : ℤ)).natAbs γ ∣ g₀ := by
    rw [h2]; exact Nat.gcd_dvd_right _ _
  have hdvd : Nat.gcd (a * ((r₂ : ℤ) - (r₁ : ℤ)).natAbs) γ ∣ Nat.gcd a γ * g₀ :=
    hdvd1.trans (Nat.mul_dvd_mul_left _ hdvd2)
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right a hγ_pos) hg₀) hdvd

private lemma lcm_eq_gcd_mul_quot (n₁ n₂ : ℕ) (hn₁ : 1 ≤ n₁) :
    Nat.lcm n₁ n₂ = Nat.gcd n₁ n₂ * ((n₁ / Nat.gcd n₁ n₂) * (n₂ / Nat.gcd n₁ n₂)) := by
  set g₀ := Nat.gcd n₁ n₂
  have hg₀_pos : 1 ≤ g₀ := Nat.gcd_pos_of_pos_left n₂ hn₁
  have hr₁ : g₀ * (n₁ / g₀) = n₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left n₁ n₂)
  have hr₂ : g₀ * (n₂ / g₀) = n₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right n₁ n₂)
  apply Nat.eq_of_mul_eq_mul_left hg₀_pos
  calc g₀ * Nat.lcm n₁ n₂ = n₁ * n₂ := Nat.gcd_mul_lcm n₁ n₂
    _ = (g₀ * (n₁ / g₀)) * (g₀ * (n₂ / g₀)) := by rw [hr₁, hr₂]
    _ = g₀ * (g₀ * ((n₁ / g₀) * (n₂ / g₀))) := by ring

private lemma coprime_mul_iff_coprime_lcm (m n₁ n₂ : ℕ) :
    Nat.Coprime m (n₁ * n₂) ↔ Nat.Coprime m (Nat.lcm n₁ n₂) := by
  constructor
  · intro h
    exact h.coprime_dvd_right (Nat.lcm_dvd (dvd_mul_right n₁ n₂) (dvd_mul_left n₂ n₁))
  · intro h
    exact (h.coprime_dvd_right (Nat.dvd_lcm_left n₁ n₂)).mul_right
      (h.coprime_dvd_right (Nat.dvd_lcm_right n₁ n₂))

private lemma norm_sum_m_phaseDiff_le {M N A : ℝ} {n₁ n₂ a : ℕ} {ϑ : ℤ} {lam : ℝ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hA : 1 ≤ A) (hlam : |lam| ≤ 1)
    (hn₁ : n₁ ∈ dyadic N) (hn₂ : n₂ ∈ dyadic N) (ha : a ∈ dyadic A)
    (hc₁ : Nat.Coprime n₁ ϑ.natAbs) (hc₂ : Nat.Coprime n₂ ϑ.natAbs) :
    let γ := Nat.lcm n₁ n₂
    let r₁ := n₁ / Nat.gcd n₁ n₂
    let r₂ := n₂ / Nat.gcd n₁ n₂
    ‖∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m (n₁ * n₂)),
        eC (phaseDiff 1 m n₁ n₂ a a ϑ lam)‖ ≤
      (1 + 2 * Real.pi * (4 * (((Int.natAbs ϑ : ℝ) * A) / (M * N)))) *
        (((Nat.divisors γ).card : ℝ) * ((Nat.gcd a γ : ℝ) / ((r₁ * r₂ : ℕ) : ℝ)) * M +
         3 * ((Nat.divisors γ).card : ℝ) ^ 2 * (Real.log (γ : ℝ) + 1) * Real.sqrt (γ : ℝ)) := by
  dsimp only
  set g₀ := Nat.gcd n₁ n₂
  set r₁ := n₁ / g₀
  set r₂ := n₂ / g₀
  set γ := Nat.lcm n₁ n₂
  have hn₁_pos : 1 ≤ n₁ := dyadic_pos hn₁
  have hn₂_pos : 1 ≤ n₂ := dyadic_pos hn₂
  have hg₀_pos : 1 ≤ g₀ := Nat.gcd_pos_of_pos_left n₂ hn₁_pos
  have hr₁_pos : 1 ≤ r₁ := Nat.div_pos (Nat.le_of_dvd hn₁_pos (Nat.gcd_dvd_left n₁ n₂)) hg₀_pos
  have hr₂_pos : 1 ≤ r₂ := Nat.div_pos (Nat.le_of_dvd hn₂_pos (Nat.gcd_dvd_right n₁ n₂)) hg₀_pos
  have hγ_pos : 1 ≤ γ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hγ_eq : γ = g₀ * (r₁ * r₂) := lcm_eq_gcd_mul_quot n₁ n₂ hn₁_pos
  set L := ⌊M / 2⌋₊ + 1
  set R := ⌊M⌋₊
  set α : ℤ := ϑ * (a : ℤ) * ((r₂ : ℤ) - (r₁ : ℤ))
  set φ : ℕ → ℝ := fun m => lam * (ϑ : ℝ) * (a : ℝ) * (1 / (n₁ : ℝ) - 1 / (n₂ : ℝ)) / (m : ℝ)
  set V : ℝ := 4 * (((Int.natAbs ϑ : ℝ) * A) / (M * N))
  have hV_nn : 0 ≤ V := by
    have hM_pos : 0 < M := by linarith only [hM]
    have hN_pos : 0 < N := by linarith only [hN]
    have hA_nn : 0 ≤ A := by linarith only [hA]
    positivity
  have hfilt : (dyadic M).filter (fun m => Nat.Coprime m (n₁ * n₂)) =
      (Finset.Icc L R).filter (fun x : ℕ => (x : ℤ) ≡ 0 [ZMOD (1 : ℤ)] ∧ Nat.Coprime x (γ * 1)) := by
    ext m
    simp only [dyadic_eq_Icc, Finset.mem_filter, mul_one, Int.modEq_one, true_and]
    exact and_congr_right fun _ => coprime_mul_iff_coprime_lcm m n₁ n₂
  have hsum_eq :
      ∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m (n₁ * n₂)),
          eC (phaseDiff 1 m n₁ n₂ a a ϑ lam) =
        ∑ m ∈ (Finset.Icc L R).filter (fun x : ℕ => (x : ℤ) ≡ 0 [ZMOD (1 : ℤ)] ∧ Nat.Coprime x (γ * 1)),
          eC (((α * (invVal m γ : ℤ) : ℤ) : ℝ) / (γ : ℝ)) * eC (φ m) := by
    rw [hfilt]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨hmI, _, hcop⟩ := Finset.mem_filter.mp hm
    have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hmI).1; omega
    rw [mul_one] at hcop
    exact eC_phaseDiff_one_eq_lcm hn₁_pos hn₂_pos hm1 hcop
  rw [hsum_eq]
  have hvar : ∑ m ∈ Finset.Ico L R, |φ m - φ (m + 1)| ≤ V :=
    smooth_phase_var_le hM hN hA hlam hn₁ hn₂ ha
  have hap := incomplete_kloosterman_ap_phase L R 1 γ 1 le_rfl hγ_pos le_rfl 0 α φ V hV_nn hvar
  dsimp only at hap
  have hgi : gcdInfty 1 γ = 1 := gcdInfty_eq_one_of_coprime hγ_pos (Nat.coprime_one_left γ)
  have hdiv1 : ((Nat.divisors 1).card : ℝ) = 1 := by norm_num
  simp only [hgi, Nat.div_one, Nat.gcd_one_left, hdiv1, one_mul, Nat.cast_one, div_one, mul_one] at hap
  have hlen : ((R + 1 - L : ℕ) : ℝ) ≤ M := by
    have hsub : R + 1 - L ≤ R := by dsimp only [L, R]; omega
    calc ((R + 1 - L : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hsub
      _ ≤ M := Nat.floor_le (by linarith only [hM])
  have hcop_γ_ϑ : Nat.Coprime γ ϑ.natAbs :=
    (hc₁.mul_left hc₂).coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right n₁ n₂) (dvd_mul_left n₂ n₁))
  have hgcd_le : Nat.gcd α.natAbs γ ≤ Nat.gcd a γ * g₀ := by
    have hcop_r : Nat.Coprime r₁ r₂ := Nat.coprime_div_gcd_div_gcd hg₀_pos
    have hcop_ϑ' : Nat.Coprime (g₀ * (r₁ * r₂)) ϑ.natAbs := hγ_eq ▸ hcop_γ_ϑ
    simpa only [← hγ_eq] using gcd_alpha_le hg₀_pos hr₁_pos hr₂_pos hcop_r hcop_ϑ'
  have hratio : (Nat.gcd α.natAbs γ : ℝ) * (((R + 1 - L : ℕ) : ℝ) / (γ : ℝ)) ≤
      ((Nat.gcd a γ : ℝ) / ((r₁ * r₂ : ℕ) : ℝ)) * M := by
    have hg₀R : (0 : ℝ) < (g₀ : ℝ) := by exact_mod_cast hg₀_pos
    have hrR : (0 : ℝ) < ((r₁ * r₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hr₁_pos hr₂_pos
    have hγR : (γ : ℝ) = (g₀ : ℝ) * ((r₁ * r₂ : ℕ) : ℝ) := by exact_mod_cast hγ_eq
    have hgcdR : (Nat.gcd α.natAbs γ : ℝ) ≤ (Nat.gcd a γ : ℝ) * (g₀ : ℝ) := by
      exact_mod_cast hgcd_le
    calc
      (Nat.gcd α.natAbs γ : ℝ) * (((R + 1 - L : ℕ) : ℝ) / (γ : ℝ))
        ≤ ((Nat.gcd a γ : ℝ) * (g₀ : ℝ)) * (M / (γ : ℝ)) := by
          gcongr
      _ = ((Nat.gcd a γ : ℝ) / ((r₁ * r₂ : ℕ) : ℝ)) * M := by
          rw [hγR]
          field_simp [hg₀R.ne', hrR.ne']
  have hfac_nn : 0 ≤ 1 + 2 * Real.pi * V := by positivity
  simp only [mul_one]
  refine hap.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hfac_nn)
  calc
    ((Nat.divisors γ).card : ℝ) * (Nat.gcd α.natAbs γ : ℝ) * (((R + 1 - L : ℕ) : ℝ) / (γ : ℝ))
      = ((Nat.divisors γ).card : ℝ) * ((Nat.gcd α.natAbs γ : ℝ) * (((R + 1 - L : ℕ) : ℝ) / (γ : ℝ))) := by ring
    _ ≤ ((Nat.divisors γ).card : ℝ) * (((Nat.gcd a γ : ℝ) / ((r₁ * r₂ : ℕ) : ℝ)) * M) :=
        mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
    _ = ((Nat.divisors γ).card : ℝ) * ((Nat.gcd a γ : ℝ) / ((r₁ * r₂ : ℕ) : ℝ)) * M := by ring

private lemma sum_a_norm_sum_m_le {M N A : ℝ} {n₁ n₂ : ℕ} {ϑ : ℤ} {lam : ℝ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hA : 1 ≤ A) (hlam : |lam| ≤ 1)
    (hn₁ : n₁ ∈ dyadic N) (hn₂ : n₂ ∈ dyadic N)
    (hc₁ : Nat.Coprime n₁ ϑ.natAbs) (hc₂ : Nat.Coprime n₂ ϑ.natAbs) :
    let γ := Nat.lcm n₁ n₂
    let r₁ := n₁ / Nat.gcd n₁ n₂
    let r₂ := n₂ / Nat.gcd n₁ n₂
    ∑ a ∈ dyadic A,
      ‖∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m (n₁ * n₂)),
          eC (phaseDiff 1 m n₁ n₂ a a ϑ lam)‖ ≤
      (1 + 2 * Real.pi * (4 * (((Int.natAbs ϑ : ℝ) * A) / (M * N)))) *
        (((Nat.divisors γ).card : ℝ) ^ 2 *
            ((1 : ℝ) / ((r₁ * r₂ : ℕ) : ℝ)) * A * M +
         3 * ((Nat.divisors γ).card : ℝ) ^ 2 * (Real.log (γ : ℝ) + 1) * Real.sqrt (γ : ℝ) * A) := by
  dsimp only
  set γ := Nat.lcm n₁ n₂
  set r₁ := n₁ / Nat.gcd n₁ n₂
  set r₂ := n₂ / Nat.gcd n₁ n₂
  have hn₁_pos : 1 ≤ n₁ := dyadic_pos hn₁
  have hn₂_pos : 1 ≤ n₂ := dyadic_pos hn₂
  have hγ_pos : 1 ≤ γ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  set F : ℝ := 1 + 2 * Real.pi * (4 * (((Int.natAbs ϑ : ℝ) * A) / (M * N)))
  have hF_nn : 0 ≤ F := by
    have hM_pos : 0 < M := by linarith only [hM]
    have hN_pos : 0 < N := by linarith only [hN]
    have hA_nn : 0 ≤ A := by linarith only [hA]
    positivity
  have hstep1 :
      ∑ a ∈ dyadic A,
          ‖∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m (n₁ * n₂)),
              eC (phaseDiff 1 m n₁ n₂ a a ϑ lam)‖ ≤
        F * (∑ a ∈ dyadic A,
          (((Nat.divisors γ).card : ℝ) * ((Nat.gcd a γ : ℝ) / ((r₁ * r₂ : ℕ) : ℝ)) * M +
           3 * ((Nat.divisors γ).card : ℝ) ^ 2 * (Real.log (γ : ℝ) + 1) * Real.sqrt (γ : ℝ))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a ha => norm_sum_m_phaseDiff_le hM hN hA hlam hn₁ hn₂ ha hc₁ hc₂
  refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ hF_nn)
  rw [Finset.sum_add_distrib]
  apply add_le_add
  · have hrew :
        ∑ a ∈ dyadic A, ((Nat.divisors γ).card : ℝ) * ((Nat.gcd a γ : ℝ) / ((r₁ * r₂ : ℕ) : ℝ)) * M =
          ((Nat.divisors γ).card : ℝ) * ((1 : ℝ) / ((r₁ * r₂ : ℕ) : ℝ)) * M *
            ∑ a ∈ dyadic A, (Nat.gcd a γ : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hrew]
    have hgcd_sum := sum_gcd_dyadic_le γ hγ_pos A (by linarith only [hA])
    have hmul := mul_le_mul_of_nonneg_left hgcd_sum
      (by positivity : (0 : ℝ) ≤ ((Nat.divisors γ).card : ℝ) * ((1 : ℝ) / ((r₁ * r₂ : ℕ) : ℝ)) * M)
    calc
      _ ≤ ((Nat.divisors γ).card : ℝ) * ((1 : ℝ) / ((r₁ * r₂ : ℕ) : ℝ)) * M *
            (((Nat.divisors γ).card : ℝ) * A) := hmul
      _ = ((Nat.divisors γ).card : ℝ) ^ 2 * ((1 : ℝ) / ((r₁ * r₂ : ℕ) : ℝ)) * A * M := by ring
  · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hlog_nn : 0 ≤ Real.log (γ : ℝ) := Real.log_nonneg (by exact_mod_cast hγ_pos)
    exact mul_le_mul_of_nonneg_left (dyadic_card_le (by linarith only [hA])) (by positivity)

private lemma sum_Icc_inv_le_log_add_one_lm (K : ℕ) :
    ∑ u ∈ Finset.Icc 1 K, (u : ℝ)⁻¹ ≤ Real.log (K : ℝ) + 1 := by
  have hh := harmonic_le_one_add_log K
  have heq : (harmonic K : ℝ) = ∑ u ∈ Finset.Icc 1 K, (u : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [Rat.cast_inv, Rat.cast_natCast]
  linarith only [hh, heq]

private lemma sum_inv_quot_gcd_le {N : ℝ} (hN : 1 ≤ N) {n₁ : ℕ} (hn₁ : 1 ≤ n₁) :
    ∑ n₂ ∈ dyadic N,
        (1 : ℝ) / (((n₁ / Nat.gcd n₁ n₂) * (n₂ / Nat.gcd n₁ n₂) : ℕ) : ℝ) ≤
      ((Nat.divisors n₁).card : ℝ) * (Real.log N + 1) := by
  have hsub_dy : dyadic N ⊆ Finset.Icc 1 ⌊N⌋₊ := fun n₂ hn₂ =>
    Finset.mem_Icc.mpr ⟨dyadic_pos hn₂, (Finset.mem_Ioc.mp hn₂).2⟩
  have hlog_le : Real.log (⌊N⌋₊ : ℝ) + 1 ≤ Real.log N + 1 := by
    have hfl_pos : 1 ≤ ⌊N⌋₊ := (Nat.le_floor_iff (by linarith only [hN])).mpr (by exact_mod_cast hN)
    have hfl_posR : (0 : ℝ) < (⌊N⌋₊ : ℝ) := by exact_mod_cast hfl_pos
    have h := Real.log_le_log hfl_posR (Nat.floor_le (by linarith only [hN]))
    linarith only [h]
  have hstep1 : ∀ n₂ ∈ Finset.Icc 1 ⌊N⌋₊,
      (1 : ℝ) / (((n₁ / Nat.gcd n₁ n₂) * (n₂ / Nat.gcd n₁ n₂) : ℕ) : ℝ) ≤
        ∑ d ∈ n₁.divisors, if d ∣ n₂ then (1 : ℝ) / ((n₂ / d : ℕ) : ℝ) else 0 := by
    intro n₂ hn₂
    have hn₂_pos : 1 ≤ n₂ := (Finset.mem_Icc.mp hn₂).1
    set g₀ := Nat.gcd n₁ n₂
    have hg₀_pos : 1 ≤ g₀ := Nat.gcd_pos_of_pos_left n₂ hn₁
    have hg₀_mem : g₀ ∈ n₁.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n₁ n₂, by omega⟩
    have hr₁_pos : 1 ≤ n₁ / g₀ := Nat.div_pos (Nat.le_of_dvd hn₁ (Nat.gcd_dvd_left n₁ n₂)) hg₀_pos
    have hr₂_pos : 1 ≤ n₂ / g₀ := Nat.div_pos (Nat.le_of_dvd hn₂_pos (Nat.gcd_dvd_right n₁ n₂)) hg₀_pos
    have hle_den : n₂ / g₀ ≤ (n₁ / g₀) * (n₂ / g₀) := Nat.le_mul_of_pos_left _ hr₁_pos
    have hle_inv : (1 : ℝ) / (((n₁ / g₀) * (n₂ / g₀) : ℕ) : ℝ) ≤ (1 : ℝ) / ((n₂ / g₀ : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hr₂_pos) (by exact_mod_cast hle_den)
    calc
      (1 : ℝ) / (((n₁ / g₀) * (n₂ / g₀) : ℕ) : ℝ)
        ≤ (1 : ℝ) / ((n₂ / g₀ : ℕ) : ℝ) := hle_inv
      _ = if g₀ ∣ n₂ then (1 : ℝ) / ((n₂ / g₀ : ℕ) : ℝ) else 0 :=
          (ite_eq_left_iff.mpr (fun h => absurd (Nat.gcd_dvd_right n₁ n₂) h)).symm
      _ ≤ ∑ d ∈ n₁.divisors, if d ∣ n₂ then (1 : ℝ) / ((n₂ / d : ℕ) : ℝ) else 0 :=
          Finset.single_le_sum (f := fun d => if d ∣ n₂ then (1 : ℝ) / ((n₂ / d : ℕ) : ℝ) else 0)
            (fun d _ => by split_ifs <;> positivity) hg₀_mem
  calc
    ∑ n₂ ∈ dyadic N,
        (1 : ℝ) / (((n₁ / Nat.gcd n₁ n₂) * (n₂ / Nat.gcd n₁ n₂) : ℕ) : ℝ)
      ≤ ∑ n₂ ∈ Finset.Icc 1 ⌊N⌋₊,
          (1 : ℝ) / (((n₁ / Nat.gcd n₁ n₂) * (n₂ / Nat.gcd n₁ n₂) : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_dy fun _ _ _ => by positivity
    _ ≤ ∑ n₂ ∈ Finset.Icc 1 ⌊N⌋₊,
          ∑ d ∈ n₁.divisors, if d ∣ n₂ then (1 : ℝ) / ((n₂ / d : ℕ) : ℝ) else 0 :=
        Finset.sum_le_sum hstep1
    _ = ∑ d ∈ n₁.divisors,
          ∑ n₂ ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun n₂ => d ∣ n₂), (1 : ℝ) / ((n₂ / d : ℕ) : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_filter]
    _ ≤ ∑ _d ∈ n₁.divisors, (Real.log N + 1) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        have hsub : (Finset.Icc 1 ⌊N⌋₊).filter (fun n₂ => d ∣ n₂) ⊆
            (Finset.Icc 1 ⌊N⌋₊).image (fun r => d * r) := by
          intro n₂ hn₂
          obtain ⟨hn₂I, ⟨r, rfl⟩⟩ := Finset.mem_filter.mp hn₂
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn₂I
          refine Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
          · by_contra hr0; push Not at hr0; interval_cases r; simp at h1
          · exact (Nat.le_mul_of_pos_left r hd_pos).trans h2
        calc
          ∑ n₂ ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun n₂ => d ∣ n₂), (1 : ℝ) / ((n₂ / d : ℕ) : ℝ)
            ≤ ∑ n₂ ∈ (Finset.Icc 1 ⌊N⌋₊).image (fun r => d * r), (1 : ℝ) / ((n₂ / d : ℕ) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ ≤ ∑ r ∈ Finset.Icc 1 ⌊N⌋₊, (1 : ℝ) / (((d * r) / d : ℕ) : ℝ) :=
              Finset.sum_image_le_of_nonneg fun _ _ => by positivity
          _ = ∑ r ∈ Finset.Icc 1 ⌊N⌋₊, (r : ℝ)⁻¹ := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Nat.mul_div_cancel_left r hd_pos, one_div]
          _ ≤ Real.log (⌊N⌋₊ : ℝ) + 1 := sum_Icc_inv_le_log_add_one_lm ⌊N⌋₊
          _ ≤ Real.log N + 1 := hlog_le
    _ = ((Nat.divisors n₁).card : ℝ) * (Real.log N + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]

private lemma sumCb_one_le_double_sum (M N A : ℝ) (ϑ : ℤ) (lam : ℝ) (β ν : ℕ → ℂ) :
    let Nsupp := (dyadic N).filter (fun n => β n ≠ 0)
    sumCb 1 M N A ϑ lam β ν ≤
      (l2Norm (dyadic A) ν) ^ 2 *
        ∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ‖β n₁‖ * ‖β n₂‖ *
          ∑ a ∈ dyadic A,
            ‖∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m (n₁ * n₂)),
                eC (phaseDiff 1 m n₁ n₂ a a ϑ lam)‖ := by
  dsimp only
  set Nsupp := (dyadic N).filter (fun n => β n ≠ 0)
  set S : ℕ → ℕ → ℂ := fun m a =>
    ∑ n ∈ (dyadic N).filter (fun n => Nat.Coprime m n), β n * eC (phaseBC 1 m n a ϑ lam)
  have hcb_le : sumCb 1 M N A ϑ lam β ν ≤
      (l2Norm (dyadic A) ν) ^ 2 * ∑ a ∈ dyadic A, ∑ m ∈ dyadic M, ‖S m a‖ ^ 2 := by
    unfold sumCb
    have hfilt1 : (dyadic M).filter (fun m => Nat.Coprime m 1) = dyadic M := by ext m; simp
    rw [hfilt1, Finset.sum_comm (s := dyadic A), Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have hinner :
        ∑ a ∈ dyadic A, ∑ n ∈ (dyadic N).filter (fun n => Nat.Coprime m n),
            β n * ν a * eC (phaseBC 1 m n a ϑ lam) =
          ∑ a ∈ dyadic A, ν a * S m a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    change ‖∑ a ∈ dyadic A, ∑ n ∈ (dyadic N).filter (fun n => Nat.Coprime m n),
        β n * ν a * eC (phaseBC 1 m n a ϑ lam)‖ ^ 2 ≤ _
    rw [hinner]
    have htri : ‖∑ a ∈ dyadic A, ν a * S m a‖ ≤ ∑ a ∈ dyadic A, ‖ν a‖ * ‖S m a‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => le_of_eq (norm_mul _ _))
    have hsq : ‖∑ a ∈ dyadic A, ν a * S m a‖ ^ 2 ≤ (∑ a ∈ dyadic A, ‖ν a‖ * ‖S m a‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (dyadic A) (fun a => ‖ν a‖) (fun a => ‖S m a‖)
    rw [l2Norm_sq]
    exact hsq.trans hcs
  have hS_supp : ∀ m a, S m a =
      ∑ n ∈ Nsupp, if Nat.Coprime m n then β n * eC (phaseBC 1 m n a ϑ lam) else 0 := by
    intro m a
    dsimp only [S, Nsupp]
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hβ : β n = 0 <;> by_cases hc : Nat.Coprime m n <;> simp [hβ, hc]
  have hinner_a : ∀ a ∈ dyadic A,
      ∑ m ∈ dyadic M, ‖S m a‖ ^ 2 ≤
        ∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ‖β n₁‖ * ‖β n₂‖ *
          ‖∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m (n₁ * n₂)),
              eC (phaseDiff 1 m n₁ n₂ a a ϑ lam)‖ := by
    intro a _
    have hnn : 0 ≤ ∑ m ∈ dyadic M, ‖S m a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcast_eq :
        ((∑ m ∈ dyadic M, ‖S m a‖ ^ 2 : ℝ) : ℂ) =
          ∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp,
            β n₁ * starRingEnd ℂ (β n₂) *
              ∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m (n₁ * n₂)),
                eC (phaseDiff 1 m n₁ n₂ a a ϑ lam) := by
      have hterm : ∀ m ∈ dyadic M,
          ((‖S m a‖ : ℝ) : ℂ) ^ 2 =
            ∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp,
              if Nat.Coprime m (n₁ * n₂) then
                β n₁ * starRingEnd ℂ (β n₂) * eC (phaseDiff 1 m n₁ n₂ a a ϑ lam)
              else 0 := by
        intro m _
        rw [← Complex.mul_conj', hS_supp m a, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n₂ _ => ?_
        by_cases h1 : Nat.Coprime m n₁ <;> by_cases h2 : Nat.Coprime m n₂
        · have h12 : Nat.Coprime m (n₁ * n₂) := h1.mul_right h2
          simp only [ite_eq_left h1, ite_eq_left h2, ite_eq_left h12, map_mul]
          calc
            β n₁ * eC (phaseBC 1 m n₁ a ϑ lam) *
                (starRingEnd ℂ (β n₂) * starRingEnd ℂ (eC (phaseBC 1 m n₂ a ϑ lam)))
              = β n₁ * starRingEnd ℂ (β n₂) *
                  (eC (phaseBC 1 m n₁ a ϑ lam) * starRingEnd ℂ (eC (phaseBC 1 m n₂ a ϑ lam))) := by ring
            _ = β n₁ * starRingEnd ℂ (β n₂) * eC (phaseDiff 1 m n₁ n₂ a a ϑ lam) := by
                rw [eC_phaseBC_mul_conj]
        · have h12 : ¬ Nat.Coprime m (n₁ * n₂) := fun h => h2 h.coprime_mul_left_right
          simp only [ite_eq_right h2, ite_eq_right h12, map_zero, mul_zero]
        · have h12 : ¬ Nat.Coprime m (n₁ * n₂) := fun h => h1 h.coprime_mul_right_right
          simp only [ite_eq_right h1, ite_eq_right h12, zero_mul]
        · have h12 : ¬ Nat.Coprime m (n₁ * n₂) := fun h => h1 h.coprime_mul_right_right
          simp only [ite_eq_right h1, ite_eq_right h12, zero_mul]
      push_cast
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
    calc
      ∑ m ∈ dyadic M, ‖S m a‖ ^ 2
        = ‖((∑ m ∈ dyadic M, ‖S m a‖ ^ 2 : ℝ) : ℂ)‖ := (Complex.norm_of_nonneg hnn).symm
      _ = ‖∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp,
            β n₁ * starRingEnd ℂ (β n₂) *
              ∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m (n₁ * n₂)),
                eC (phaseDiff 1 m n₁ n₂ a a ϑ lam)‖ := by rw [hcast_eq]
      _ ≤ ∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp,
            ‖β n₁ * starRingEnd ℂ (β n₂) *
              ∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m (n₁ * n₂)),
                eC (phaseDiff 1 m n₁ n₂ a a ϑ lam)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ _ => norm_sum_le _ _)
      _ = ∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ‖β n₁‖ * ‖β n₂‖ *
            ‖∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m (n₁ * n₂)),
                eC (phaseDiff 1 m n₁ n₂ a a ϑ lam)‖ := by
          refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_conj]
  refine hcb_le.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  calc
    ∑ a ∈ dyadic A, ∑ m ∈ dyadic M, ‖S m a‖ ^ 2
      ≤ ∑ a ∈ dyadic A, ∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ‖β n₁‖ * ‖β n₂‖ *
          ‖∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m (n₁ * n₂)),
              eC (phaseDiff 1 m n₁ n₂ a a ϑ lam)‖ :=
        Finset.sum_le_sum hinner_a
    _ = ∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ‖β n₁‖ * ‖β n₂‖ *
          ∑ a ∈ dyadic A,
            ‖∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m (n₁ * n₂)),
                eC (phaseDiff 1 m n₁ n₂ a a ϑ lam)‖ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n₂ _ => ?_
        rw [Finset.mul_sum]

theorem sumCb_one_largeM_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M N A : ℝ) (ϑ : ℤ) (lam : ℝ) (β ν : ℕ → ℂ),
        1 ≤ M → 1 ≤ N → 1 ≤ A → ϑ ≠ 0 → |lam| ≤ 1 →
        N ^ 2 ≤ M →
        (∀ n ∈ dyadic N, β n ≠ 0 → Nat.Coprime n ϑ.natAbs) →
        sumCb 1 M N A ϑ lam β ν ≤
          C * ((M * N) ^ ε) * (1 + ((Int.natAbs ϑ : ℝ) * A) / (M * N)) *
            (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 * A * M := by
  obtain ⟨C_d, hCd_pos, hCd⟩ := divisor_bound (ε / 4) (by linarith only [hε])
  set K_log : ℝ := 4 / ε + 1
  have hKlog_pos : 0 < K_log := by positivity
  set C : ℝ := (8 * Real.pi) * (C_d ^ 3 * K_log + 3 * C_d ^ 2 * K_log)
  refine ⟨C, by positivity, ?_⟩
  intro M N A ϑ lam β ν hM hN hA _hϑ hlam hN2 hcop_β
  have hM_pos : 0 < M := by linarith only [hM]
  have hN_pos : 0 < N := by linarith only [hN]
  have hMN : 1 ≤ M * N := one_le_mul_of_one_le_of_one_le hM hN
  have hM_le_MN : M ≤ M * N := le_mul_of_one_le_right hM_pos.le hN
  set Nsupp := (dyadic N).filter (fun n => β n ≠ 0)
  set F : ℝ := 1 + 2 * Real.pi * (4 * (((Int.natAbs ϑ : ℝ) * A) / (M * N)))
  have hF_le : F ≤ (8 * Real.pi) * (1 + ((Int.natAbs ϑ : ℝ) * A) / (M * N)) := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hfrac_nn : 0 ≤ ((Int.natAbs ϑ : ℝ) * A) / (M * N) := by positivity
    dsimp only [F]
    nlinarith only [hpi, hfrac_nn]
  have hF_nn : 0 ≤ F := by
    have hfrac_nn : 0 ≤ ((Int.natAbs ϑ : ℝ) * A) / (M * N) := by positivity
    dsimp only [F]; positivity
  set f : ℕ → ℕ → ℝ := fun n₁ n₂ =>
    (1 : ℝ) / (((n₁ / Nat.gcd n₁ n₂) * (n₂ / Nat.gcd n₁ n₂) : ℕ) : ℝ)
  have hf_symm : ∀ n₁ n₂, f n₁ n₂ = f n₂ n₁ := by
    intro n₁ n₂; dsimp only [f]; rw [Nat.gcd_comm n₁ n₂, mul_comm]
  have hpair_le : ∀ n₁ ∈ Nsupp, ∀ n₂ ∈ Nsupp,
      ∑ a ∈ dyadic A,
          ‖∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m (n₁ * n₂)),
              eC (phaseDiff 1 m n₁ n₂ a a ϑ lam)‖ ≤
        F * (C_d ^ 2 * M ^ (ε / 2) * A * M * f n₁ n₂ +
          3 * C_d ^ 2 * K_log * M ^ (3 * ε / 4) * N * A) := by
    intro n₁ hn₁ n₂ hn₂
    obtain ⟨hn₁_dy, hβ₁⟩ := Finset.mem_filter.mp hn₁
    obtain ⟨hn₂_dy, hβ₂⟩ := Finset.mem_filter.mp hn₂
    have hn₁_pos : 1 ≤ n₁ := dyadic_pos hn₁_dy
    have hn₂_pos : 1 ≤ n₂ := dyadic_pos hn₂_dy
    have hc₁ := hcop_β n₁ hn₁_dy hβ₁
    have hc₂ := hcop_β n₂ hn₂_dy hβ₂
    set γ := Nat.lcm n₁ n₂
    have hγ_pos : 1 ≤ γ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hγ_le_mul : γ ≤ n₁ * n₂ :=
      Nat.le_of_dvd (Nat.mul_pos hn₁_pos hn₂_pos)
        (Nat.lcm_dvd (dvd_mul_right n₁ n₂) (dvd_mul_left n₂ n₁))
    have hγ_le_N2 : (γ : ℝ) ≤ N ^ 2 := by
      have h1 : (γ : ℝ) ≤ (n₁ : ℝ) * (n₂ : ℝ) := by exact_mod_cast hγ_le_mul
      have h2 : (n₁ : ℝ) ≤ N := dyadic_le hN_pos.le hn₁_dy
      have h3 : (n₂ : ℝ) ≤ N := dyadic_le hN_pos.le hn₂_dy
      calc
        (γ : ℝ) ≤ (n₁ : ℝ) * (n₂ : ℝ) := h1
        _ ≤ N * N := mul_le_mul h2 h3 (Nat.cast_nonneg n₂) hN_pos.le
        _ = N ^ 2 := (sq N).symm
    have hγ_le_M : (γ : ℝ) ≤ M := hγ_le_N2.trans hN2
    have hτ_le : ((Nat.divisors γ).card : ℝ) ≤ C_d * M ^ (ε / 4) := by
      calc
        ((Nat.divisors γ).card : ℝ) ≤ C_d * (γ : ℝ) ^ (ε / 4) := hCd γ hγ_pos
        _ ≤ C_d * M ^ (ε / 4) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg γ) hγ_le_M (by linarith only [hε])) hCd_pos.le
    have hτ_sq : ((Nat.divisors γ).card : ℝ) ^ 2 ≤ C_d ^ 2 * M ^ (ε / 2) := by
      calc
        ((Nat.divisors γ).card : ℝ) ^ 2 ≤ (C_d * M ^ (ε / 4)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hτ_le 2
        _ = C_d ^ 2 * (M ^ (ε / 4) * M ^ (ε / 4)) := by ring
        _ = C_d ^ 2 * M ^ (ε / 2) := by
            rw [← Real.rpow_add hM_pos, show ε / 4 + ε / 4 = ε / 2 by ring]
    have hlog_le : Real.log (γ : ℝ) + 1 ≤ K_log * M ^ (ε / 4) := by
      have h1 := log_add_one_le_rpow (by exact_mod_cast hγ_pos : (1 : ℝ) ≤ (γ : ℝ))
        (by linarith only [hε] : 0 < ε / 4)
      have h2 : (1 / (ε / 4) + 1 : ℝ) = K_log := by dsimp only [K_log]; ring
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg γ) hγ_le_M (by linarith only [hε])) hKlog_pos.le)
    have hsqrt_le : Real.sqrt (γ : ℝ) ≤ N :=
      Real.sqrt_le_iff.mpr ⟨hN_pos.le, hγ_le_N2⟩
    have hmain := sum_a_norm_sum_m_le hM hN hA hlam hn₁_dy hn₂_dy hc₁ hc₂
    dsimp only at hmain
    refine hmain.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hF_nn)
    · have hnn : 0 ≤ f n₁ n₂ * A * M := by dsimp only [f]; positivity
      have h := mul_le_mul_of_nonneg_right hτ_sq hnn
      dsimp only [f] at h ⊢
      linarith only [h]
    · have hlog_nn : 0 ≤ Real.log (γ : ℝ) + 1 := by
        have := Real.log_nonneg (by exact_mod_cast hγ_pos : (1 : ℝ) ≤ (γ : ℝ))
        linarith only [this]
      have hprod1 :
          ((Nat.divisors γ).card : ℝ) ^ 2 * (Real.log (γ : ℝ) + 1) ≤
            (C_d ^ 2 * M ^ (ε / 2)) * (K_log * M ^ (ε / 4)) :=
        mul_le_mul hτ_sq hlog_le hlog_nn (by positivity)
      have hprod2 :
          ((Nat.divisors γ).card : ℝ) ^ 2 * (Real.log (γ : ℝ) + 1) * Real.sqrt (γ : ℝ) ≤
            (C_d ^ 2 * M ^ (ε / 2)) * (K_log * M ^ (ε / 4)) * N :=
        mul_le_mul hprod1 hsqrt_le (Real.sqrt_nonneg _) (by positivity)
      have hpow34 : M ^ (ε / 2) * M ^ (ε / 4) = M ^ (3 * ε / 4) := by
        rw [← Real.rpow_add hM_pos, show ε / 2 + ε / 4 = 3 * ε / 4 by ring]
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod2 (by norm_num : (0 : ℝ) ≤ 3))
        (by linarith only [hA] : 0 ≤ A)
      calc
        3 * ((Nat.divisors γ).card : ℝ) ^ 2 * (Real.log (γ : ℝ) + 1) * Real.sqrt (γ : ℝ) * A
          = 3 * (((Nat.divisors γ).card : ℝ) ^ 2 * (Real.log (γ : ℝ) + 1) * Real.sqrt (γ : ℝ)) * A := by ring
        _ ≤ 3 * ((C_d ^ 2 * M ^ (ε / 2)) * (K_log * M ^ (ε / 4)) * N) * A := hmul
        _ = 3 * C_d ^ 2 * K_log * (M ^ (ε / 2) * M ^ (ε / 4)) * N * A := by ring
        _ = 3 * C_d ^ 2 * K_log * M ^ (3 * ε / 4) * N * A := by rw [hpow34]
  have hsum_f :
      ∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ‖β n₁‖ * ‖β n₂‖ * f n₁ n₂ ≤
        C_d * K_log * N ^ (ε / 2) * (l2Norm (dyadic N) β) ^ 2 := by
    have hamgm :
        ∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ‖β n₁‖ * ‖β n₂‖ * f n₁ n₂ ≤
          ∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ((‖β n₁‖ ^ 2 + ‖β n₂‖ ^ 2) / 2) * f n₁ n₂ := by
      refine Finset.sum_le_sum fun n₁ _ => Finset.sum_le_sum fun n₂ _ => ?_
      have hxy : ‖β n₁‖ * ‖β n₂‖ ≤ (‖β n₁‖ ^ 2 + ‖β n₂‖ ^ 2) / 2 := by
        nlinarith only [sq_nonneg (‖β n₁‖ - ‖β n₂‖)]
      exact mul_le_mul_of_nonneg_right hxy (by dsimp only [f]; positivity)
    have hsplit :
        ∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ((‖β n₁‖ ^ 2 + ‖β n₂‖ ^ 2) / 2) * f n₁ n₂ =
          ∑ n₁ ∈ Nsupp, ‖β n₁‖ ^ 2 * ∑ n₂ ∈ Nsupp, f n₁ n₂ := by
      have h1 :
          ∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ((‖β n₁‖ ^ 2 + ‖β n₂‖ ^ 2) / 2) * f n₁ n₂ =
            (1 / 2 : ℝ) * (∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ‖β n₁‖ ^ 2 * f n₁ n₂) +
            (1 / 2 : ℝ) * (∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ‖β n₂‖ ^ 2 * f n₁ n₂) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n₂ _ => by ring
      have h2 :
          ∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ‖β n₂‖ ^ 2 * f n₁ n₂ =
            ∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ‖β n₁‖ ^ 2 * f n₁ n₂ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n₂ _ => Finset.sum_congr rfl fun n₁ _ => ?_
        rw [hf_symm n₁ n₂]
      rw [h1, h2]
      have h3 : (1 / 2 : ℝ) * (∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ‖β n₁‖ ^ 2 * f n₁ n₂) +
          (1 / 2 : ℝ) * (∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ‖β n₁‖ ^ 2 * f n₁ n₂) =
          ∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ‖β n₁‖ ^ 2 * f n₁ n₂ := by ring
      rw [h3]
      refine Finset.sum_congr rfl fun n₁ _ => (Finset.mul_sum _ _ _).symm
    have hlogN : Real.log N + 1 ≤ K_log * N ^ (ε / 4) := by
      have h := log_add_one_le_rpow hN (by linarith only [hε] : 0 < ε / 4)
      have h2 : (1 / (ε / 4) + 1 : ℝ) = K_log := by dsimp only [K_log]; ring
      rwa [h2] at h
    have hNpow : N ^ (ε / 4) * N ^ (ε / 4) = N ^ (ε / 2) := by
      rw [← Real.rpow_add hN_pos, show ε / 4 + ε / 4 = ε / 2 by ring]
    calc
      ∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ‖β n₁‖ * ‖β n₂‖ * f n₁ n₂
        ≤ ∑ n₁ ∈ Nsupp, ‖β n₁‖ ^ 2 * ∑ n₂ ∈ Nsupp, f n₁ n₂ := hamgm.trans (le_of_eq hsplit)
      _ ≤ ∑ n₁ ∈ Nsupp, ‖β n₁‖ ^ 2 * (C_d * K_log * N ^ (ε / 2)) := by
          refine Finset.sum_le_sum fun n₁ hn₁ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hn₁_dy : n₁ ∈ dyadic N := (Finset.mem_filter.mp hn₁).1
          have hn₁_pos : 1 ≤ n₁ := dyadic_pos hn₁_dy
          have hsub : ∑ n₂ ∈ Nsupp, f n₁ n₂ ≤ ∑ n₂ ∈ dyadic N, f n₁ n₂ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => by dsimp only [f]; positivity
          have hdiv_n₁ : ((Nat.divisors n₁).card : ℝ) ≤ C_d * N ^ (ε / 4) := by
            calc
              ((Nat.divisors n₁).card : ℝ) ≤ C_d * (n₁ : ℝ) ^ (ε / 4) := hCd n₁ hn₁_pos
              _ ≤ C_d * N ^ (ε / 4) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (Nat.cast_nonneg n₁) (dyadic_le hN_pos.le hn₁_dy)
                      (by linarith only [hε])) hCd_pos.le
          have hlogN_nn : 0 ≤ Real.log N + 1 := by
            have := Real.log_nonneg hN; linarith only [this]
          calc
            ∑ n₂ ∈ Nsupp, f n₁ n₂ ≤ ∑ n₂ ∈ dyadic N, f n₁ n₂ := hsub
            _ ≤ ((Nat.divisors n₁).card : ℝ) * (Real.log N + 1) :=
                sum_inv_quot_gcd_le hN hn₁_pos
            _ ≤ (C_d * N ^ (ε / 4)) * (K_log * N ^ (ε / 4)) :=
                mul_le_mul hdiv_n₁ hlogN hlogN_nn (by positivity)
            _ = C_d * K_log * (N ^ (ε / 4) * N ^ (ε / 4)) := by ring
            _ = C_d * K_log * N ^ (ε / 2) := by rw [hNpow]
      _ = C_d * K_log * N ^ (ε / 2) * ∑ n₁ ∈ Nsupp, ‖β n₁‖ ^ 2 := by
          rw [← Finset.sum_mul]; ring
      _ ≤ C_d * K_log * N ^ (ε / 2) * (l2Norm (dyadic N) β) ^ 2 := by
          rw [l2Norm_sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _)
            (by positivity)
  have hsum_norm :
      ∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ‖β n₁‖ * ‖β n₂‖ * N ≤ M * (l2Norm (dyadic N) β) ^ 2 := by
    have hfac :
        ∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ‖β n₁‖ * ‖β n₂‖ * N =
          (∑ n ∈ Nsupp, ‖β n‖) * (∑ n ∈ Nsupp, ‖β n‖) * N := by
      symm
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    have h1 : ∑ n ∈ Nsupp, ‖β n‖ ≤ Real.sqrt N * l2Norm (dyadic N) β := by
      calc
        ∑ n ∈ Nsupp, ‖β n‖ ≤ ∑ n ∈ dyadic N, ‖β n‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => norm_nonneg _
        _ ≤ Real.sqrt N * l2Norm (dyadic N) β := sum_norm_le_sqrt_X_mul_l2Norm hN_pos.le β
    have hnn_sum : 0 ≤ ∑ n ∈ Nsupp, ‖β n‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hsq_le :
        (∑ n ∈ Nsupp, ‖β n‖) * (∑ n ∈ Nsupp, ‖β n‖) ≤ N * (l2Norm (dyadic N) β) ^ 2 := by
      calc
        (∑ n ∈ Nsupp, ‖β n‖) * (∑ n ∈ Nsupp, ‖β n‖)
          ≤ (Real.sqrt N * l2Norm (dyadic N) β) * (Real.sqrt N * l2Norm (dyadic N) β) :=
            mul_le_mul h1 h1 hnn_sum (mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg _ _))
        _ = (Real.sqrt N) ^ 2 * (l2Norm (dyadic N) β) ^ 2 := by ring
        _ = N * (l2Norm (dyadic N) β) ^ 2 := by rw [Real.sq_sqrt hN_pos.le]
    rw [hfac]
    calc
      (∑ n ∈ Nsupp, ‖β n‖) * (∑ n ∈ Nsupp, ‖β n‖) * N
        ≤ (N * (l2Norm (dyadic N) β) ^ 2) * N := mul_le_mul_of_nonneg_right hsq_le hN_pos.le
      _ = N ^ 2 * (l2Norm (dyadic N) β) ^ 2 := by ring
      _ ≤ M * (l2Norm (dyadic N) β) ^ 2 := mul_le_mul_of_nonneg_right hN2 (sq_nonneg _)
  have hpow_half : M ^ (ε / 2) * N ^ (ε / 2) ≤ (M * N) ^ ε := by
    rw [← Real.mul_rpow hM_pos.le hN_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hMN (by linarith only [hε])
  have hpow_34 : M ^ (3 * ε / 4) ≤ (M * N) ^ ε := by
    calc
      M ^ (3 * ε / 4) ≤ M ^ ε := Real.rpow_le_rpow_of_exponent_le hM (by linarith only [hε])
      _ ≤ (M * N) ^ ε := Real.rpow_le_rpow hM_pos.le hM_le_MN hε.le
  have hdouble :
      ∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ‖β n₁‖ * ‖β n₂‖ *
          ∑ a ∈ dyadic A,
            ‖∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m (n₁ * n₂)),
                eC (phaseDiff 1 m n₁ n₂ a a ϑ lam)‖ ≤
        F * ((C_d ^ 3 * K_log + 3 * C_d ^ 2 * K_log) * (M * N) ^ ε *
          (l2Norm (dyadic N) β) ^ 2 * A * M) := by
    have h1 :
        ∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ‖β n₁‖ * ‖β n₂‖ *
            ∑ a ∈ dyadic A,
              ‖∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m (n₁ * n₂)),
                  eC (phaseDiff 1 m n₁ n₂ a a ϑ lam)‖ ≤
          F * (C_d ^ 2 * M ^ (ε / 2) * A * M *
                (∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ‖β n₁‖ * ‖β n₂‖ * f n₁ n₂) +
              3 * C_d ^ 2 * K_log * M ^ (3 * ε / 4) * A *
                (∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ‖β n₁‖ * ‖β n₂‖ * N)) := by
      have hrew :
          F * (C_d ^ 2 * M ^ (ε / 2) * A * M *
                (∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ‖β n₁‖ * ‖β n₂‖ * f n₁ n₂) +
              3 * C_d ^ 2 * K_log * M ^ (3 * ε / 4) * A *
                (∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ‖β n₁‖ * ‖β n₂‖ * N)) =
            ∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ‖β n₁‖ * ‖β n₂‖ *
              (F * (C_d ^ 2 * M ^ (ε / 2) * A * M * f n₁ n₂ +
                3 * C_d ^ 2 * K_log * M ^ (3 * ε / 4) * N * A)) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n₂ _ => by ring
      rw [hrew]
      exact Finset.sum_le_sum fun n₁ hn₁ => Finset.sum_le_sum fun n₂ hn₂ =>
        mul_le_mul_of_nonneg_left (hpair_le n₁ hn₁ n₂ hn₂) (by positivity)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hF_nn)
    have hterm1 :
        C_d ^ 2 * M ^ (ε / 2) * A * M *
            (∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ‖β n₁‖ * ‖β n₂‖ * f n₁ n₂) ≤
          C_d ^ 3 * K_log * (M * N) ^ ε * (l2Norm (dyadic N) β) ^ 2 * A * M := by
      have hm1 := mul_le_mul_of_nonneg_left hsum_f
        (by positivity : (0 : ℝ) ≤ C_d ^ 2 * M ^ (ε / 2) * A * M)
      calc
        _ ≤ C_d ^ 2 * M ^ (ε / 2) * A * M * (C_d * K_log * N ^ (ε / 2) * (l2Norm (dyadic N) β) ^ 2) := hm1
        _ = (M ^ (ε / 2) * N ^ (ε / 2)) * (C_d ^ 3 * K_log * (l2Norm (dyadic N) β) ^ 2 * A * M) := by ring
        _ ≤ (M * N) ^ ε * (C_d ^ 3 * K_log * (l2Norm (dyadic N) β) ^ 2 * A * M) :=
            mul_le_mul_of_nonneg_right hpow_half (by positivity)
        _ = C_d ^ 3 * K_log * (M * N) ^ ε * (l2Norm (dyadic N) β) ^ 2 * A * M := by ring
    have hterm2 :
        3 * C_d ^ 2 * K_log * M ^ (3 * ε / 4) * A *
            (∑ n₁ ∈ Nsupp, ∑ n₂ ∈ Nsupp, ‖β n₁‖ * ‖β n₂‖ * N) ≤
          3 * C_d ^ 2 * K_log * (M * N) ^ ε * (l2Norm (dyadic N) β) ^ 2 * A * M := by
      have hm2 := mul_le_mul_of_nonneg_left hsum_norm
        (by positivity : (0 : ℝ) ≤ 3 * C_d ^ 2 * K_log * M ^ (3 * ε / 4) * A)
      calc
        _ ≤ 3 * C_d ^ 2 * K_log * M ^ (3 * ε / 4) * A * (M * (l2Norm (dyadic N) β) ^ 2) := hm2
        _ = M ^ (3 * ε / 4) * (3 * C_d ^ 2 * K_log * (l2Norm (dyadic N) β) ^ 2 * A * M) := by ring
        _ ≤ (M * N) ^ ε * (3 * C_d ^ 2 * K_log * (l2Norm (dyadic N) β) ^ 2 * A * M) :=
            mul_le_mul_of_nonneg_right hpow_34 (by positivity)
        _ = 3 * C_d ^ 2 * K_log * (M * N) ^ ε * (l2Norm (dyadic N) β) ^ 2 * A * M := by ring
    have hsum12 := add_le_add hterm1 hterm2
    have hring :
        C_d ^ 3 * K_log * (M * N) ^ ε * (l2Norm (dyadic N) β) ^ 2 * A * M +
          3 * C_d ^ 2 * K_log * (M * N) ^ ε * (l2Norm (dyadic N) β) ^ 2 * A * M =
        (C_d ^ 3 * K_log + 3 * C_d ^ 2 * K_log) * (M * N) ^ ε *
          (l2Norm (dyadic N) β) ^ 2 * A * M := by ring
    linarith only [hsum12, hring]
  calc
    sumCb 1 M N A ϑ lam β ν
      ≤ (l2Norm (dyadic A) ν) ^ 2 *
          (F * ((C_d ^ 3 * K_log + 3 * C_d ^ 2 * K_log) * (M * N) ^ ε *
            (l2Norm (dyadic N) β) ^ 2 * A * M)) :=
        (sumCb_one_le_double_sum M N A ϑ lam β ν).trans
          (mul_le_mul_of_nonneg_left hdouble (sq_nonneg _))
    _ ≤ (l2Norm (dyadic A) ν) ^ 2 *
          (((8 * Real.pi) * (1 + ((Int.natAbs ϑ : ℝ) * A) / (M * N))) *
            ((C_d ^ 3 * K_log + 3 * C_d ^ 2 * K_log) * (M * N) ^ ε *
              (l2Norm (dyadic N) β) ^ 2 * A * M)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hF_le (by positivity)) (sq_nonneg _)
    _ = C * ((M * N) ^ ε) * (1 + ((Int.natAbs ϑ : ℝ) * A) / (M * N)) *
          (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 * A * M := by
        dsimp only [C]; ring

end BettinChandee
