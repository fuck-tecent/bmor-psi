import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionSpin2DPVSingleFI

/-!
# Prime-Factored Gaussian Spin Bound in Congruence Classes and Sectors (FI 1998)

Completes Stack B for `L-goldbach-friedlander-iwaniec-1998-primes-x2-plus-y4`:
1. Regime 1 (`d₀ ≥ H`) via `hyperbola_bilinear_gSpin_bound` and Regime 2 (`1 ≤ d₀ < H`) via
   `single_base_prime_spin_bound`.
2. Main theorem `primeFactored_gBoxPrimary_spin_congr_sector_bound` and its log-power corollary
   `primeFactored_gBoxPrimary_spin_congr_sector_log_le`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical
open Real (pi sqrt exp)
open GaussianChen (gnorm gSquarefree gDivisors gMu gTau gLambda gPrimaryBall primary)

/-! ### Section 5: Prime-Factored Spin Bound on `gBoxPrimary` (Regime 1 + Regime 2) -/

private lemma isPrimitive_of_squarefree_norm {z : GaussianInt}
    (hz : 1 ≤ z.norm.toNat) (hsqf : Squarefree z.norm.toNat) : IsPrimitive z := by
  unfold IsPrimitive
  by_contra hne1
  have hz_ne : z ≠ 0 := fun h0 => by rw [h0, Zsqrtd.norm_zero] at hz; omega
  have hg0 : Int.gcd z.re z.im ≠ 0 := fun h0 =>
    hz_ne (Zsqrtd.ext (Int.gcd_eq_zero_iff.mp h0).1 (Int.gcd_eq_zero_iff.mp h0).2)
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne1
  have hre : (q : ℤ) ∣ z.re := Int.natCast_dvd.mpr (dvd_trans hqd (Nat.gcd_dvd_left _ _))
  have him : (q : ℤ) ∣ z.im := Int.natCast_dvd.mpr (dvd_trans hqd (Nat.gcd_dvd_right _ _))
  have hq2 : q * q ∣ z.norm.toNat := by
    have hZ : ((q * q : ℕ) : ℤ) ∣ (z.norm.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg (gnorm_nonneg z), gnorm_eq]; push_cast
      exact dvd_add (by rw [sq]; exact mul_dvd_mul hre hre) (by rw [sq]; exact mul_dvd_mul him him)
    exact Int.natCast_dvd_natCast.mp hZ
  exact hq.not_isUnit (hsqf q hq2)

private lemma disjoint_primPrimary_of_ne {a b : ℕ} (hab : a ≠ b) :
    Disjoint (primPrimary a) (primPrimary b) := by
  rw [Finset.disjoint_left]
  intro z hza hzb
  exact hab (by exact_mod_cast (mem_primPrimary_iff.mp hza).2.2.symm.trans (mem_primPrimary_iff.mp hzb).2.2)

private lemma sum_gBoxPrimary_primeFactored_eq
    {Y D₀ D₁ : ℕ} {α : ℕ → ℝ} (hY : 2 ≤ Y)
    (hα : PrimeFactoredCoeff Y D₀ D₁ α) (F : GaussianInt → ℂ) :
    (∑ z ∈ gBoxPrimary D₀ D₁, (α z.norm.toNat : ℂ) * F z) =
    ∑ d₀ ∈ hα.base.filter (fun d₀ => hα.c d₀ ≠ 0), (hα.c d₀ : ℂ) *
      ∑ z₀ ∈ primPrimary d₀,
        ∑ p ∈ (Finset.Icc (hα.L d₀) (hα.R d₀)).filter (fun p => p.Prime ∧ Odd p),
          ∑ π ∈ primPrimary p, F (z₀ * π) := by
  have hexp1 :
      (∑ z ∈ gBoxPrimary D₀ D₁, (α z.norm.toNat : ℂ) * F z) =
      ∑ d₀ ∈ hα.base.filter (fun d₀ => hα.c d₀ ≠ 0), (hα.c d₀ : ℂ) *
        ∑ z ∈ (gBoxPrimary D₀ D₁).filter
          (fun z => d₀ ∣ z.norm.toNat ∧ (z.norm.toNat / d₀).Prime ∧
            hα.L d₀ ≤ z.norm.toNat / d₀ ∧ z.norm.toNat / d₀ ≤ hα.R d₀), F z := by
    have hinner : ∀ z ∈ gBoxPrimary D₀ D₁,
        (α z.norm.toNat : ℂ) * F z =
        ∑ d₀ ∈ hα.base, (hα.c d₀ : ℂ) *
          if d₀ ∣ z.norm.toNat ∧ (z.norm.toNat / d₀).Prime ∧
             hα.L d₀ ≤ z.norm.toNat / d₀ ∧ z.norm.toNat / d₀ ≤ hα.R d₀
          then F z else 0 := fun z _ => by
      rw [hα.eq_sum z.norm.toNat, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₀ _ => ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    symm
    refine (Finset.sum_congr rfl fun d₀ _ => ?_).trans
      (Finset.sum_subset (Finset.filter_subset _ _) fun d₀ hd₀ hnot => ?_)
    · rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun _ _ => ?_
      split_ifs <;> simp
    · have hc0 : hα.c d₀ = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hd₀, hne⟩)
      simp [hc0]
  rw [hexp1]
  refine Finset.sum_congr rfl fun d₀ hd₀_f => ?_
  rcases Finset.mem_filter.mp hd₀_f with ⟨hd₀, hc0⟩
  rcases hα.base_spec d₀ hd₀ with ⟨hd0_1, _, _, hd0_odd⟩
  congr 1
  have hp_box : ∀ p, p.Prime → hα.L d₀ ≤ p → p ≤ hα.R d₀ →
      D₀ ≤ d₀ * p ∧ d₀ * p ≤ D₁ ∧ Squarefree (d₀ * p) ∧ Odd p := by
    intro p hp hLp hpR
    have hpY : Y < p := lt_of_lt_of_le (hα.L_gt_Y d₀ hd₀) hLp
    have hp_odd : Odd p := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · omega
      · exact Nat.odd_iff.mpr hodd
    have hmax : maxPrimeFac (d₀ * p) = p :=
      maxPrimeFac_mul_prime_of_gt hd0_1 hp
        (fun r hr => lt_of_lt_of_le (hα.L_gt_fac d₀ hd₀ r hr) hLp)
    have hval : α (d₀ * p) = hα.c d₀ := by
      rw [hα.eq_sum (d₀ * p), Finset.sum_eq_single d₀]
      · have hdiv : d₀ * p / d₀ = p := Nat.mul_div_cancel_left p (by omega)
        have hc : d₀ ∣ d₀ * p ∧ (d₀ * p / d₀).Prime ∧
            hα.L d₀ ≤ d₀ * p / d₀ ∧ d₀ * p / d₀ ≤ hα.R d₀ := by
          rw [hdiv]; exact ⟨dvd_mul_right d₀ p, hp, hLp, hpR⟩
        simp [hc]
      · intro d₀' hd₀' hne
        have hnc : ¬ (d₀' ∣ d₀ * p ∧ (d₀ * p / d₀').Prime ∧
            hα.L d₀' ≤ d₀ * p / d₀' ∧ d₀ * p / d₀' ≤ hα.R d₀') := by
          rintro ⟨hdvd', hp'_pr, hLp', _⟩
          have hd0'_1 : 1 ≤ d₀' := (hα.base_spec d₀' hd₀').1
          have hmul' : d₀' * (d₀ * p / d₀') = d₀ * p := Nat.mul_div_cancel' hdvd'
          have hmax' : maxPrimeFac (d₀ * p) = d₀ * p / d₀' := by
            have h1 := maxPrimeFac_mul_prime_of_gt hd0'_1 hp'_pr
              (fun r hr => lt_of_lt_of_le (hα.L_gt_fac d₀' hd₀' r hr) hLp')
            rwa [hmul'] at h1
          have hp_eq : d₀ * p / d₀' = p := hmax'.symm.trans hmax
          rw [hp_eq] at hmul'
          exact hne (Nat.eq_of_mul_eq_mul_right hp.pos hmul')
        simp [hnc]
      · intro hnot; exact False.elim (hnot hd₀)
    have hs := hα.supp (d₀ * p) (by rw [hval]; exact hc0)
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hp_odd⟩
  have hmaps : ∀ z ∈ (gBoxPrimary D₀ D₁).filter
      (fun z => d₀ ∣ z.norm.toNat ∧ (z.norm.toNat / d₀).Prime ∧
        hα.L d₀ ≤ z.norm.toNat / d₀ ∧ z.norm.toNat / d₀ ≤ hα.R d₀),
      z.norm.toNat / d₀ ∈ (Finset.Icc (hα.L d₀) (hα.R d₀)).filter (fun p => p.Prime ∧ Odd p) := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨_, _, hp_pr, hLp, hpR⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hLp, hpR⟩, hp_pr, (hp_box _ hp_pr hLp hpR).2.2.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_comm (s := primPrimary d₀)]
  refine Finset.sum_congr rfl fun p hpP => ?_
  rcases Finset.mem_filter.mp hpP with ⟨hpI, hp_pr, hp_odd⟩
  rcases Finset.mem_Icc.mp hpI with ⟨hLp, hpR⟩
  have hb := hp_box p hp_pr hLp hpR
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun pair _ => pair.1 * pair.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro pair hpair
    rcases Finset.mem_product.mp hpair with ⟨hz0_m, hπ_m⟩
    rcases mem_primPrimary_iff.mp hz0_m with ⟨hz0p, _, hz0n⟩
    rcases mem_primPrimary_iff.mp hπ_m with ⟨hπp, _, hπn⟩
    have hnorm : (pair.1 * pair.2).norm = ((d₀ * p : ℕ) : ℤ) := by
      rw [Zsqrtd.norm_mul, hz0n, hπn]; push_cast; rfl
    have htoNat : (pair.1 * pair.2).norm.toNat = d₀ * p := by
      rw [hnorm]; exact Int.toNat_natCast _
    have hprim_prod : IsPrimitive (pair.1 * pair.2) :=
      isPrimitive_of_squarefree_norm (by rw [htoNat]; exact Nat.mul_pos hd0_1 hp_pr.pos)
        (htoNat ▸ hb.2.2.1)
    have hdiv : d₀ * p / d₀ = p := Nat.mul_div_cancel_left p (by omega)
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_gBoxPrimary_iff.mpr
      ⟨isPrimary_mul hz0p hπp, hprim_prod, by rw [hnorm]; exact_mod_cast hd0_odd.mul hp_odd,
       by rw [hnorm]; exact_mod_cast hb.1, by rw [hnorm]; exact_mod_cast hb.2.1⟩, ?_⟩, ?_⟩
    · rw [htoNat, hdiv]; exact ⟨dvd_mul_right d₀ p, hp_pr, hLp, hpR⟩
    · rw [htoNat, hdiv]
  · intro pair₁ hpair₁ pair₂ hpair₂ heq
    rcases Finset.mem_product.mp hpair₁ with ⟨hz1_m, hπ1_m⟩
    rcases Finset.mem_product.mp hpair₂ with ⟨hz2_m, _⟩
    rcases mem_primPrimary_iff.mp hz1_m with ⟨hz1p, _, hz1n⟩
    rcases mem_primPrimary_iff.mp hπ1_m with ⟨_, _, hπ1n⟩
    rcases mem_primPrimary_iff.mp hz2_m with ⟨hz2p, _, hz2n⟩
    have hnorm1 : (pair₁.1 * pair₁.2).norm = ((d₀ * p : ℕ) : ℤ) := by
      rw [Zsqrtd.norm_mul, hz1n, hπ1n]; push_cast; rfl
    have htoNat1 : (pair₁.1 * pair₁.2).norm.toNat = d₀ * p := by
      rw [hnorm1]; exact Int.toNat_natCast _
    have hprod_pr : IsPrimitive (pair₁.1 * pair₁.2) :=
      isPrimitive_of_squarefree_norm (by rw [htoNat1]; exact Nat.mul_pos hd0_1 hp_pr.pos)
        (htoNat1 ▸ hb.2.2.1)
    have hodd_prod : Odd (pair₁.1 * pair₁.2).norm := by
      rw [hnorm1]; exact_mod_cast hd0_odd.mul hp_odd
    obtain ⟨w₀, _, hw₀_uniq⟩ := exists_unique_primary_dvd_of_dvd_norm hprod_pr hodd_prod hd0_1
      (by rw [Zsqrtd.norm_mul, hz1n]; exact dvd_mul_right _ _)
    have hz0_eq : pair₁.1 = pair₂.1 :=
      (hw₀_uniq pair₁.1 ⟨hz1p, dvd_mul_right _ _, hz1n⟩).trans
        (hw₀_uniq pair₂.1 ⟨hz2p, heq.symm ▸ dvd_mul_right _ _, hz2n⟩).symm
    have hz1_ne : pair₁.1 ≠ 0 := ne_zero_of_odd_norm (odd_norm_of_isPrimary hz1p)
    exact Prod.ext hz0_eq (mul_left_cancel₀ hz1_ne (by rwa [← hz0_eq] at heq))
  · intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzS, hdiv_eq⟩
    rcases Finset.mem_filter.mp hzS with ⟨hzB, hd0_dvd, _, _, _⟩
    rcases mem_gBoxPrimary_iff.mp hzB with ⟨hzp, hzpr, hzodd, _, _⟩
    have hmul_nat : d₀ * p = z.norm.toNat := by
      rw [← hdiv_eq]; exact Nat.mul_div_cancel' hd0_dvd
    have hnorm_z : z.norm = ((d₀ * p : ℕ) : ℤ) := by
      rw [hmul_nat, Int.toNat_of_nonneg (gnorm_nonneg z)]
    obtain ⟨z₀, ⟨hz0p, ⟨π, hzeq⟩, hz0n⟩, _⟩ :=
      exists_unique_primary_dvd_of_dvd_norm hzpr hzodd hd0_1
        (by rw [hnorm_z]; exact Int.natCast_dvd_natCast.mpr (dvd_mul_right d₀ p))
    have hπp : IsPrimary π := isPrimary_of_mul_right hz0p (hzeq ▸ hzp)
    have hπn : π.norm = (p : ℤ) := by
      have h1 : z₀.norm * π.norm = ((d₀ * p : ℕ) : ℤ) := by
        rw [← Zsqrtd.norm_mul, ← hzeq, hnorm_z]
      rw [hz0n] at h1; push_cast at h1
      exact mul_left_cancel₀ (by exact_mod_cast (by omega : d₀ ≠ 0)) h1
    have hz0_pr : IsPrimitive z₀ := by
      by_contra hnp
      exact absurd (hzeq ▸ hzpr) (by rw [mul_comm]; exact not_isPrimitive_mul_right hz0p hnp)
    have hπ_pr : IsPrimitive π := by
      by_contra hnp
      exact absurd (hzeq ▸ hzpr) (not_isPrimitive_mul_right hπp hnp)
    exact ⟨(z₀, π), Finset.mem_product.mpr
      ⟨mem_primPrimary_iff.mpr ⟨hz0p, hz0_pr, hz0n⟩,
       mem_primPrimary_iff.mpr ⟨hπp, hπ_pr, hπn⟩⟩, hzeq.symm⟩

private lemma floor_rpow_ge_four {Y : ℕ} {a : ℝ} (h4 : 4 ≤ (Y : ℝ) ^ a) :
    2 ≤ ⌊(Y : ℝ) ^ a⌋₊ ∧
    (1 / 2 : ℝ) * (Y : ℝ) ^ a ≤ (⌊(Y : ℝ) ^ a⌋₊ : ℝ) ∧
    (⌊(Y : ℝ) ^ a⌋₊ : ℝ) ≤ (Y : ℝ) ^ a := by
  have hnn : 0 ≤ (Y : ℝ) ^ a := by linarith
  exact ⟨Nat.le_floor (by norm_num; linarith),
    by linarith [Nat.sub_one_lt_floor ((Y : ℝ) ^ a)], Nat.floor_le hnn⟩

private lemma half_neg_rpow_le_two {a : ℝ} (ha1 : a ≤ 1) :
    (1 / 2 : ℝ) ^ (-a) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ^ (-a) = (2 : ℝ) ^ a := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
  rw [h1]
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ha1).trans_eq (Real.rpow_one 2)

private lemma rpow_mul_rpow_le {Y : ℝ} (hY1 : 1 ≤ Y) {a b c : ℝ} (habc : a + b ≤ c) :
    Y ^ a * Y ^ b ≤ Y ^ c := by
  rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hY1)]
  exact Real.rpow_le_rpow_of_exponent_le hY1 habc

private lemma norm_sum_gBoxPrimary_gSpinCS_trivial {D₀ D₁ Q : ℕ} {α : ℕ → ℝ}
    (hD₁ : 1 ≤ D₁) (hbd : ∀ n, |α n| ≤ 1) (a₀ b₀ : ℤ) (θ₁ θ₂ : ℝ) :
    ‖∑ z ∈ gBoxPrimary D₀ D₁, (α z.norm.toNat : ℂ) * gSpinCS Q a₀ b₀ θ₁ θ₂ z‖ ≤
      9 * (D₁ : ℝ) := by
  have hcard : ((gBoxPrimary D₀ D₁).card : ℝ) ≤ 9 * (D₁ : ℝ) :=
    card_primary_le_nine_mul hD₁ fun z hz =>
      ⟨(mem_gBoxPrimary_iff.mp hz).1, (mem_gBoxPrimary_iff.mp hz).2.2.2.2⟩
  calc ‖∑ z ∈ gBoxPrimary D₀ D₁, (α z.norm.toNat : ℂ) * gSpinCS Q a₀ b₀ θ₁ θ₂ z‖
      ≤ ∑ z ∈ gBoxPrimary D₀ D₁, ‖(α z.norm.toNat : ℂ) * gSpinCS Q a₀ b₀ θ₁ θ₂ z‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _z ∈ gBoxPrimary D₀ D₁, (1 : ℝ) := Finset.sum_le_sum fun z _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul (hbd _) (norm_gSpinCS_le Q a₀ b₀ θ₁ θ₂ z)
          (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
    _ = ((gBoxPrimary D₀ D₁).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ 9 * (D₁ : ℝ) := hcard

private lemma regime1_spin_bound
    {Y D₀ D₁ Q K₁ D_cut : ℕ} {α : ℕ → ℝ} {C_hyp : ℝ} (hC_hyp : 0 < C_hyp)
    (hhyp : ∀ {D₁ M₀ N₀ Q K : ℕ} {a₀ b₀ : ℤ} {θ₁ θ₂ : ℝ}
      {U V : Finset GaussianInt} {L_fn R_fn : GaussianInt → ℕ} {a b : GaussianInt → ℂ},
      1 ≤ D₁ → 2 ≤ M₀ → 2 ≤ N₀ → 1 ≤ Q → 1 ≤ K →
      (∀ u ∈ U, IsPrimary u ∧ IsPrimitive u ∧ (M₀ : ℤ) ≤ u.norm ∧ u.norm ≤ (D₁ : ℤ)) →
      (∀ v ∈ V, IsPrimary v ∧ IsPrimitive v ∧ (N₀ : ℤ) ≤ v.norm ∧ v.norm ≤ (D₁ : ℤ)) →
      (∀ u ∈ U, u.norm * (R_fn u : ℤ) ≤ (D₁ : ℤ)) →
      (∀ u ∈ U, ‖a u‖ ≤ 1) → (∀ v ∈ V, ‖b v‖ ≤ 1) →
      ‖∑ u ∈ U, ∑ v ∈ V,
        if (L_fn u : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn u : ℤ)
        then a u * b v * gSpinCS Q a₀ b₀ θ₁ θ₂ (u * v) else 0‖ ≤
        C_hyp * (Real.log (D₁ : ℝ) + 2) *
          ((D₁ : ℝ) / (K : ℝ) + (D₁ : ℝ) / sqrt (N₀ : ℝ) +
            (Q : ℝ) ^ 4 * (K : ℝ) ^ 2 * (D₁ : ℝ) *
              ((min M₀ N₀ : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) * (Real.log (D₁ : ℝ) + 2) ^ 2))
    (hY : 2 ≤ Y) (hD₁ : 1 ≤ D₁) (hQ : 1 ≤ Q) (hα : PrimeFactoredCoeff Y D₀ D₁ α)
    (hK₁ : 2 ≤ K₁ ∧ (1 / 2 : ℝ) * (Y : ℝ) ^ ((1 : ℝ) / 2048) ≤ (K₁ : ℝ) ∧
      (K₁ : ℝ) ≤ (Y : ℝ) ^ ((1 : ℝ) / 2048))
    (hDc : 2 ≤ D_cut ∧ (Y : ℝ) ^ ((3 : ℝ) / 256) ≤ ((D_cut + 1 : ℕ) : ℝ) ∧ D_cut ≤ Y)
    (a₀ b₀ : ℤ) (θ₁ θ₂ : ℝ) :
    ‖∑ d₀ ∈ (hα.base.filter (fun d₀ => hα.c d₀ ≠ 0)).filter (fun d₀ => D_cut < d₀),
      (hα.c d₀ : ℂ) * ∑ z₀ ∈ primPrimary d₀,
        ∑ p ∈ (Finset.Icc (hα.L d₀) (hα.R d₀)).filter (fun p => p.Prime ∧ Odd p),
          ∑ π ∈ primPrimary p, gSpinCS Q a₀ b₀ θ₁ θ₂ (z₀ * π)‖ ≤
      4 * C_hyp * (Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048) *
        (Real.log (D₁ : ℝ) + 2) ^ 8 := by
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁
  have hQ4_ge1 : (1 : ℝ) ≤ (Q : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hQ)
  set L_D : ℝ := Real.log (D₁ : ℝ) + 2
  have hLD_ge2 : (2 : ℝ) ≤ L_D := by
    dsimp only [L_D]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ (D₁ : ℝ) by exact_mod_cast hD₁)]
  set B_hi := (hα.base.filter (fun d₀ => hα.c d₀ ≠ 0)).filter (fun d₀ => D_cut < d₀)
  set U_hi := B_hi.biUnion primPrimary
  set P_all := (Finset.Icc (Y + 1) D₁).filter (fun p => p.Prime ∧ Odd p)
  set V_all := P_all.biUnion primPrimary
  have hrew1 :
      (∑ d₀ ∈ B_hi, (hα.c d₀ : ℂ) * ∑ z₀ ∈ primPrimary d₀,
        ∑ p ∈ (Finset.Icc (hα.L d₀) (hα.R d₀)).filter (fun p => p.Prime ∧ Odd p),
          ∑ π ∈ primPrimary p, gSpinCS Q a₀ b₀ θ₁ θ₂ (z₀ * π)) =
      ∑ u ∈ U_hi, ∑ v ∈ V_all,
        if (hα.L u.norm.toNat : ℤ) ≤ v.norm ∧ v.norm ≤ (hα.R u.norm.toNat : ℤ)
        then (hα.c u.norm.toNat : ℂ) * (1 : ℂ) * gSpinCS Q a₀ b₀ θ₁ θ₂ (u * v) else 0 := by
    dsimp only [U_hi, V_all]
    rw [Finset.sum_biUnion (fun a _ b _ hab => disjoint_primPrimary_of_ne hab)]
    refine Finset.sum_congr rfl fun d₀ hd₀_hi => ?_
    have hd₀ : d₀ ∈ hα.base := (Finset.mem_filter.mp (Finset.mem_filter.mp hd₀_hi).1).1
    have hd0_1 : 1 ≤ d₀ := (hα.base_spec d₀ hd₀).1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hun : u.norm.toNat = d₀ := by
      rw [(mem_primPrimary_iff.mp hu).2.2]; exact Int.toNat_natCast d₀
    rw [hun, Finset.sum_biUnion (fun a _ b _ hab => disjoint_primPrimary_of_ne hab), Finset.mul_sum]
    set P_d0 := (Finset.Icc (hα.L d₀) (hα.R d₀)).filter (fun p => p.Prime ∧ Odd p)
    have hsubP : P_d0 ⊆ P_all := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpI, hp_pr, hp_odd⟩
      rcases Finset.mem_Icc.mp hpI with ⟨hLp, hpR⟩
      have hp_lo : Y + 1 ≤ p := lt_of_lt_of_le (hα.L_gt_Y d₀ hd₀) hLp
      have hp_hi : p ≤ D₁ :=
        (Nat.le_mul_of_pos_left p hd0_1).trans ((Nat.mul_le_mul_left d₀ hpR).trans (hα.R_le d₀ hd₀))
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_lo, hp_hi⟩, hp_pr, hp_odd⟩
    trans (∑ p ∈ P_d0, ∑ v ∈ primPrimary p,
      if (hα.L d₀ : ℤ) ≤ v.norm ∧ v.norm ≤ (hα.R d₀ : ℤ)
      then (hα.c d₀ : ℂ) * 1 * gSpinCS Q a₀ b₀ θ₁ θ₂ (u * v) else 0)
    · refine Finset.sum_congr rfl fun p hp => ?_
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1 with ⟨hLp, hpR⟩
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvn : v.norm = (p : ℤ) := (mem_primPrimary_iff.mp hv).2.2
      have hc : (hα.L d₀ : ℤ) ≤ v.norm ∧ v.norm ≤ (hα.R d₀ : ℤ) := by
        rw [hvn]; exact ⟨by exact_mod_cast hLp, by exact_mod_cast hpR⟩
      rw [ite_eq_left_iff.mpr (fun hn => absurd hc hn), mul_one]
    · refine Finset.sum_subset hsubP fun p hpP hnot => Finset.sum_eq_zero fun v hv => ?_
      have hvn : v.norm = (p : ℤ) := (mem_primPrimary_iff.mp hv).2.2
      have hpo : p.Prime ∧ Odd p := (Finset.mem_filter.mp hpP).2
      refine ite_eq_right_iff.mpr fun hc => ?_
      have hLp : hα.L d₀ ≤ p := by exact_mod_cast (hvn ▸ hc.1 : (hα.L d₀ : ℤ) ≤ (p : ℤ))
      have hpR : p ≤ hα.R d₀ := by exact_mod_cast (hvn ▸ hc.2 : (p : ℤ) ≤ (hα.R d₀ : ℤ))
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hLp, hpR⟩, hpo⟩) hnot
  rw [hrew1]
  have hU_spec : ∀ u ∈ U_hi, IsPrimary u ∧ IsPrimitive u ∧
      ((D_cut + 1 : ℕ) : ℤ) ≤ u.norm ∧ u.norm ≤ (D₁ : ℤ) := fun u hu => by
    rcases Finset.mem_biUnion.mp hu with ⟨d₀, hd₀_hi, hu_d0⟩
    rcases mem_primPrimary_iff.mp hu_d0 with ⟨hup, hupr, hun⟩
    have hd₀ : d₀ ∈ hα.base := (Finset.mem_filter.mp (Finset.mem_filter.mp hd₀_hi).1).1
    have hgt : D_cut + 1 ≤ d₀ := (Finset.mem_filter.mp hd₀_hi).2
    have hle : d₀ ≤ D₁ := (hα.base_spec d₀ hd₀).2.1
    exact ⟨hup, hupr, by rw [hun]; exact_mod_cast hgt, by rw [hun]; exact_mod_cast hle⟩
  have hV_spec : ∀ v ∈ V_all, IsPrimary v ∧ IsPrimitive v ∧
      ((Y + 1 : ℕ) : ℤ) ≤ v.norm ∧ v.norm ≤ (D₁ : ℤ) := fun v hv => by
    rcases Finset.mem_biUnion.mp hv with ⟨p, hpP, hv_p⟩
    rcases mem_primPrimary_iff.mp hv_p with ⟨hvp, hvpr, hvn⟩
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1 with ⟨hlo, hhi⟩
    exact ⟨hvp, hvpr, by rw [hvn]; exact_mod_cast hlo, by rw [hvn]; exact_mod_cast hhi⟩
  have hR_le : ∀ u ∈ U_hi, u.norm * (hα.R u.norm.toNat : ℤ) ≤ (D₁ : ℤ) := fun u hu => by
    rcases Finset.mem_biUnion.mp hu with ⟨d₀, hd₀_hi, hu_d0⟩
    have hd₀ : d₀ ∈ hα.base := (Finset.mem_filter.mp (Finset.mem_filter.mp hd₀_hi).1).1
    have hun : u.norm = (d₀ : ℤ) := (mem_primPrimary_iff.mp hu_d0).2.2
    have htoNat : u.norm.toNat = d₀ := by rw [hun]; exact Int.toNat_natCast d₀
    rw [htoNat, hun]; exact_mod_cast hα.R_le d₀ hd₀
  have ha_bd : ∀ u ∈ U_hi, ‖(hα.c u.norm.toNat : ℂ)‖ ≤ 1 := fun u hu => by
    rcases Finset.mem_biUnion.mp hu with ⟨d₀, hd₀_hi, hu_d0⟩
    have hd₀ : d₀ ∈ hα.base := (Finset.mem_filter.mp (Finset.mem_filter.mp hd₀_hi).1).1
    have htoNat : u.norm.toNat = d₀ := by
      rw [(mem_primPrimary_iff.mp hu_d0).2.2]; exact Int.toNat_natCast d₀
    rw [htoNat, Complex.norm_real, Real.norm_eq_abs]; exact hα.c_bound d₀ hd₀
  have hb_bd : ∀ _v ∈ V_all, ‖(1 : ℂ)‖ ≤ 1 := fun _ _ => by norm_num
  have hDc1_2 : 2 ≤ D_cut + 1 := by linarith [hDc.1]
  have hK₁_1 : 1 ≤ K₁ := by linarith [hK₁.1]
  refine (hhyp hD₁ hDc1_2 (by omega : 2 ≤ Y + 1) hQ hK₁_1 hU_spec hV_spec hR_le ha_bd hb_bd).trans ?_
  have hprod_Y : (Y : ℝ) ^ (-(1 : ℝ) / 2048) * (Y : ℝ) ^ ((1 : ℝ) / 2048) = 1 := by
    rw [← Real.rpow_add hY_pos]; norm_num
  have ht1 : (D₁ : ℝ) / (K₁ : ℝ) ≤ 2 * (Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048) := by
    rw [div_le_iff₀ (show (0 : ℝ) < (K₁ : ℝ) by exact_mod_cast hK₁_1)]
    have h2 : (1 : ℝ) ≤ 2 * (Y : ℝ) ^ (-(1 : ℝ) / 2048) * (K₁ : ℝ) := by
      calc (1 : ℝ) = 2 * (Y : ℝ) ^ (-(1 : ℝ) / 2048) * ((1 / 2 : ℝ) * (Y : ℝ) ^ ((1 : ℝ) / 2048)) := by
            linarith [hprod_Y]
        _ ≤ 2 * (Y : ℝ) ^ (-(1 : ℝ) / 2048) * (K₁ : ℝ) :=
            mul_le_mul_of_nonneg_left hK₁.2.1 (by positivity)
    calc (D₁ : ℝ) = (D₁ : ℝ) * 1 * 1 := by ring
      _ ≤ (D₁ : ℝ) * (Q : ℝ) ^ 4 * (2 * (Y : ℝ) ^ (-(1 : ℝ) / 2048) * (K₁ : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQ4_ge1 hD₁_pos.le) h2 zero_le_one (by positivity)
      _ = 2 * (Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048) * (K₁ : ℝ) := by ring
  have ht2 : (D₁ : ℝ) / sqrt ((Y + 1 : ℕ) : ℝ) ≤
      (Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048) := by
    have hsq_ge : (Y : ℝ) ^ ((1 : ℝ) / 2048) ≤ sqrt ((Y + 1 : ℕ) : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1 : ℝ) / 2048 ≤ 1 / 2)).trans
        ((Real.sqrt_eq_rpow (Y : ℝ)).symm ▸ Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ Y))
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have h2 : (1 : ℝ) ≤ (Y : ℝ) ^ (-(1 : ℝ) / 2048) * sqrt ((Y + 1 : ℕ) : ℝ) := by
      calc (1 : ℝ) = (Y : ℝ) ^ (-(1 : ℝ) / 2048) * (Y : ℝ) ^ ((1 : ℝ) / 2048) := hprod_Y.symm
        _ ≤ (Y : ℝ) ^ (-(1 : ℝ) / 2048) * sqrt ((Y + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hsq_ge (Real.rpow_nonneg hY_pos.le _)
    calc (D₁ : ℝ) = (D₁ : ℝ) * 1 * 1 := by ring
      _ ≤ (D₁ : ℝ) * (Q : ℝ) ^ 4 * ((Y : ℝ) ^ (-(1 : ℝ) / 2048) * sqrt ((Y + 1 : ℕ) : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQ4_ge1 hD₁_pos.le) h2 zero_le_one (by positivity)
      _ = (Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048) * sqrt ((Y + 1 : ℕ) : ℝ) := by ring
  have ht3 : (Q : ℝ) ^ 4 * (K₁ : ℝ) ^ 2 * (D₁ : ℝ) *
      ((min (D_cut + 1) (Y + 1) : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) * L_D ^ 2 ≤
      (Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048) * L_D ^ 2 := by
    rw [Nat.min_eq_left (Nat.add_le_add_right hDc.2.2 1)]
    have hrpow_Dc : ((D_cut + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) ≤ (Y : ℝ) ^ (-(3 : ℝ) / 2048) :=
      (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hY_pos _) hDc.2.1 (by norm_num)).trans_eq
        (by rw [← Real.rpow_mul hY_pos.le]; norm_num)
    have hK1_sq : (K₁ : ℝ) ^ 2 ≤ (Y : ℝ) ^ ((2 : ℝ) / 2048) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hK₁.2.2 2).trans_eq
        (by rw [← Real.rpow_natCast ((Y : ℝ) ^ _), ← Real.rpow_mul hY_pos.le]; norm_num)
    have hcomb : (K₁ : ℝ) ^ 2 * ((D_cut + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) ≤
        (Y : ℝ) ^ (-(1 : ℝ) / 2048) :=
      (mul_le_mul hK1_sq hrpow_Dc (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_nonneg hY_pos.le _)).trans (rpow_mul_rpow_le hY1 (by norm_num))
    have hm := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ (Q : ℝ) ^ 4 * (D₁ : ℝ) * L_D ^ 2)
    linarith [show (Q : ℝ) ^ 4 * (D₁ : ℝ) * L_D ^ 2 * ((K₁ : ℝ) ^ 2 * ((D_cut + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 8)) =
      (Q : ℝ) ^ 4 * (K₁ : ℝ) ^ 2 * (D₁ : ℝ) * ((D_cut + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) * L_D ^ 2 by ring,
      show (Q : ℝ) ^ 4 * (D₁ : ℝ) * L_D ^ 2 * (Y : ℝ) ^ (-(1 : ℝ) / 2048) =
      (Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048) * L_D ^ 2 by ring]
  have hLD2_ge1 : (1 : ℝ) ≤ L_D ^ 2 := one_le_pow₀ (by linarith)
  have hLD3_le8 : L_D ^ 3 ≤ L_D ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hbase_nn : 0 ≤ (Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048) := by positivity
  have hsum3 : (D₁ : ℝ) / (K₁ : ℝ) + (D₁ : ℝ) / sqrt ((Y + 1 : ℕ) : ℝ) +
      (Q : ℝ) ^ 4 * (K₁ : ℝ) ^ 2 * (D₁ : ℝ) *
        ((min (D_cut + 1) (Y + 1) : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) * L_D ^ 2 ≤
      4 * ((Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048)) * L_D ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hLD2_ge1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hbase_nn)
    linarith
  calc C_hyp * L_D * ((D₁ : ℝ) / (K₁ : ℝ) + (D₁ : ℝ) / sqrt ((Y + 1 : ℕ) : ℝ) +
          (Q : ℝ) ^ 4 * (K₁ : ℝ) ^ 2 * (D₁ : ℝ) *
            ((min (D_cut + 1) (Y + 1) : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) * L_D ^ 2)
      ≤ C_hyp * L_D * (4 * ((Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048)) * L_D ^ 2) :=
        mul_le_mul_of_nonneg_left hsum3 (by positivity)
    _ = 4 * C_hyp * ((Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048)) * L_D ^ 3 := by ring
    _ ≤ 4 * C_hyp * ((Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048)) * L_D ^ 8 :=
        mul_le_mul_of_nonneg_left hLD3_le8 (by positivity)
    _ = 4 * C_hyp * (Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048) * L_D ^ 8 := by ring

private lemma regime2_spin_bound
    {Y D₀ D₁ Q D_cut K₂ U_V : ℕ} {α : ℕ → ℝ} {C_sb : ℝ} (hC_sb : 0 < C_sb)
    (hsb : ∀ {D₁ Q U_V K₂ L' R' : ℕ} {z₀ : GaussianInt} {a₀ b₀ : ℤ} {θ₁ θ₂ : ℝ},
      IsPrimary z₀ → IsPrimitive z₀ → 1 ≤ D₁ → 1 ≤ Q → 2 ≤ U_V → 1 ≤ K₂ →
      U_V < L' → L' ≤ R' → U_V * U_V ≤ D₁ → z₀.norm.toNat * R' ≤ D₁ →
      ‖∑ p ∈ (Finset.Icc L' R').filter (fun p => p.Prime ∧ Odd p),
        ∑ π ∈ primPrimary p, gSpinCS Q a₀ b₀ θ₁ θ₂ (z₀ * π)‖ ≤
        C_sb * (Real.log (D₁ : ℝ) + 2) ^ 4 *
          (sqrt (D₁ : ℝ) +
           (U_V : ℝ) ^ 2 * (D₁ : ℝ) ^ ((3 : ℝ) / 4) +
           (Q : ℝ) * (z₀.norm : ℝ) * (U_V : ℝ) ^ 4 * (D₁ : ℝ) ^ ((1 : ℝ) / 4) +
           (D₁ : ℝ) / (K₂ : ℝ) + (D₁ : ℝ) / sqrt (U_V : ℝ) +
           (Q : ℝ) ^ 4 * (K₂ : ℝ) ^ 2 * (D₁ : ℝ) * ((U_V : ℝ) ^ (-(1 : ℝ) / 8))))
    (hY : 2 ≤ Y) (hD₁ : 1 ≤ D₁) (hQ : 1 ≤ Q) (hY4_D1 : (Y : ℝ) ^ (4 : ℝ) ≤ (D₁ : ℝ))
    (hα : PrimeFactoredCoeff Y D₀ D₁ α)
    (hDc : 2 ≤ D_cut ∧ (1 / 2 : ℝ) * (Y : ℝ) ^ ((3 : ℝ) / 256) ≤ (D_cut : ℝ) ∧
      (D_cut : ℝ) ≤ (Y : ℝ) ^ ((3 : ℝ) / 256))
    (hK₂ : 2 ≤ K₂ ∧ (1 / 2 : ℝ) * (Y : ℝ) ^ ((25 : ℝ) / 2048) ≤ (K₂ : ℝ) ∧
      (K₂ : ℝ) ≤ (Y : ℝ) ^ ((25 : ℝ) / 2048))
    (hUV : 2 ≤ U_V ∧ (1 / 2 : ℝ) * (Y : ℝ) ^ ((15 : ℝ) / 32) ≤ (U_V : ℝ) ∧
      (U_V : ℝ) ≤ (Y : ℝ) ^ ((15 : ℝ) / 32))
    (hUV_le_Y : U_V ≤ Y) (hUV_sq_D1 : U_V * U_V ≤ D₁)
    (a₀ b₀ : ℤ) (θ₁ θ₂ : ℝ) :
    ‖∑ d₀ ∈ (hα.base.filter (fun d₀ => hα.c d₀ ≠ 0)).filter (fun d₀ => ¬ D_cut < d₀),
      (hα.c d₀ : ℂ) * ∑ z₀ ∈ primPrimary d₀,
        ∑ p ∈ (Finset.Icc (hα.L d₀) (hα.R d₀)).filter (fun p => p.Prime ∧ Odd p),
          ∑ π ∈ primPrimary p, gSpinCS Q a₀ b₀ θ₁ θ₂ (z₀ * π)‖ ≤
      90 * C_sb * (Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048) *
        (Real.log (D₁ : ℝ) + 2) ^ 8 := by
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hQ4_ge1 : (1 : ℝ) ≤ (Q : ℝ) ^ 4 := one_le_pow₀ hQ1
  set L_D : ℝ := Real.log (D₁ : ℝ) + 2
  have hLD_ge2 : (2 : ℝ) ≤ L_D := by
    dsimp only [L_D]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ (D₁ : ℝ) by exact_mod_cast hD₁)]
  set B_lo := (hα.base.filter (fun d₀ => hα.c d₀ ≠ 0)).filter (fun d₀ => ¬ D_cut < d₀)
  set U_lo := B_lo.biUnion primPrimary
  set B_sb : ℝ := C_sb * L_D ^ 4 *
    (sqrt (D₁ : ℝ) +
     (U_V : ℝ) ^ 2 * (D₁ : ℝ) ^ ((3 : ℝ) / 4) +
     (Q : ℝ) * (D_cut : ℝ) * (U_V : ℝ) ^ 4 * (D₁ : ℝ) ^ ((1 : ℝ) / 4) +
     (D₁ : ℝ) / (K₂ : ℝ) + (D₁ : ℝ) / sqrt (U_V : ℝ) +
     (Q : ℝ) ^ 4 * (K₂ : ℝ) ^ 2 * (D₁ : ℝ) * ((U_V : ℝ) ^ (-(1 : ℝ) / 8)))
  have hB_sb_nn : 0 ≤ B_sb := by positivity
  have hUlo_card : (U_lo.card : ℝ) ≤ 9 * (D_cut : ℝ) := by
    refine card_primary_le_nine_mul (by linarith [hDc.1]) fun z₀ hz₀ => ?_
    rcases Finset.mem_biUnion.mp hz₀ with ⟨d₀, hd₀_lo, hz0_d⟩
    rcases mem_primPrimary_iff.mp hz0_d with ⟨hz0p, _, hz0n⟩
    exact ⟨hz0p, by rw [hz0n]; exact_mod_cast Nat.le_of_not_lt (Finset.mem_filter.mp hd₀_lo).2⟩
  have hper_lo :
      ‖∑ d₀ ∈ B_lo, (hα.c d₀ : ℂ) * ∑ z₀ ∈ primPrimary d₀,
        ∑ p ∈ (Finset.Icc (hα.L d₀) (hα.R d₀)).filter (fun p => p.Prime ∧ Odd p),
          ∑ π ∈ primPrimary p, gSpinCS Q a₀ b₀ θ₁ θ₂ (z₀ * π)‖ ≤
      (U_lo.card : ℝ) * B_sb := by
    have hrew2 :
        (∑ d₀ ∈ B_lo, (hα.c d₀ : ℂ) * ∑ z₀ ∈ primPrimary d₀,
          ∑ p ∈ (Finset.Icc (hα.L d₀) (hα.R d₀)).filter (fun p => p.Prime ∧ Odd p),
            ∑ π ∈ primPrimary p, gSpinCS Q a₀ b₀ θ₁ θ₂ (z₀ * π)) =
        ∑ z₀ ∈ U_lo, (hα.c z₀.norm.toNat : ℂ) *
          ∑ p ∈ (Finset.Icc (hα.L z₀.norm.toNat) (hα.R z₀.norm.toNat)).filter
            (fun p => p.Prime ∧ Odd p),
            ∑ π ∈ primPrimary p, gSpinCS Q a₀ b₀ θ₁ θ₂ (z₀ * π) := by
      dsimp only [U_lo]
      rw [Finset.sum_biUnion (fun a _ b _ hab => disjoint_primPrimary_of_ne hab)]
      refine Finset.sum_congr rfl fun d₀ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z₀ hz₀ => ?_
      have htoNat : z₀.norm.toNat = d₀ := by
        rw [(mem_primPrimary_iff.mp hz₀).2.2]; exact Int.toNat_natCast d₀
      rw [htoNat]
    rw [hrew2]
    calc ‖∑ z₀ ∈ U_lo, _‖ ≤ ∑ z₀ ∈ U_lo, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _z₀ ∈ U_lo, B_sb := Finset.sum_le_sum fun z₀ hz₀ => by
          rcases Finset.mem_biUnion.mp hz₀ with ⟨d₀, hd₀_lo, hz0_d⟩
          have hd₀ : d₀ ∈ hα.base := (Finset.mem_filter.mp (Finset.mem_filter.mp hd₀_lo).1).1
          have hle_Dc : d₀ ≤ D_cut := Nat.le_of_not_lt (Finset.mem_filter.mp hd₀_lo).2
          rcases mem_primPrimary_iff.mp hz0_d with ⟨hz0p, hz0pr, hz0n⟩
          have htoNat : z₀.norm.toNat = d₀ := by rw [hz0n]; exact Int.toNat_natCast d₀
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, htoNat]
          have hinner_bd :
              ‖∑ p ∈ (Finset.Icc (hα.L d₀) (hα.R d₀)).filter (fun p => p.Prime ∧ Odd p),
                ∑ π ∈ primPrimary p, gSpinCS Q a₀ b₀ θ₁ θ₂ (z₀ * π)‖ ≤ B_sb := by
            by_cases hLR : hα.L d₀ ≤ hα.R d₀
            · have hUL : U_V < hα.L d₀ := lt_of_le_of_lt hUV_le_Y (hα.L_gt_Y d₀ hd₀)
              have hRD : z₀.norm.toNat * hα.R d₀ ≤ D₁ := by rw [htoNat]; exact hα.R_le d₀ hd₀
              refine (hsb (U_V := U_V) (K₂ := K₂) hz0p hz0pr hD₁ hQ hUV.1 (by linarith [hK₂.1])
                hUL hLR hUV_sq_D1 hRD).trans ?_
              have hzn_le : (z₀.norm : ℝ) ≤ (D_cut : ℝ) := by rw [hz0n]; exact_mod_cast hle_Dc
              have hm := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hzn_le (Nat.cast_nonneg Q))
                (by positivity : 0 ≤ (U_V : ℝ) ^ 4 * (D₁ : ℝ) ^ ((1 : ℝ) / 4))
              dsimp only [B_sb, L_D]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              linarith [show (Q : ℝ) * (z₀.norm : ℝ) * ((U_V : ℝ) ^ 4 * (D₁ : ℝ) ^ ((1 : ℝ) / 4)) =
                (Q : ℝ) * (z₀.norm : ℝ) * (U_V : ℝ) ^ 4 * (D₁ : ℝ) ^ ((1 : ℝ) / 4) by ring,
                show (Q : ℝ) * (D_cut : ℝ) * ((U_V : ℝ) ^ 4 * (D₁ : ℝ) ^ ((1 : ℝ) / 4)) =
                (Q : ℝ) * (D_cut : ℝ) * (U_V : ℝ) ^ 4 * (D₁ : ℝ) ^ ((1 : ℝ) / 4) by ring]
            · rw [Finset.Icc_eq_empty hLR, Finset.filter_empty, Finset.sum_empty, norm_zero]
              exact hB_sb_nn
          exact (mul_le_mul (hα.c_bound d₀ hd₀) hinner_bd (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = (U_lo.card : ℝ) * B_sb := by rw [Finset.sum_const, nsmul_eq_mul]
  refine hper_lo.trans ((mul_le_mul_of_nonneg_right hUlo_card hB_sb_nn).trans ?_)
  have hD1_m14 : (D₁ : ℝ) ^ (-(1 : ℝ) / 4) ≤ (Y : ℝ) ^ (-(1 : ℝ)) :=
    (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hY_pos _) hY4_D1 (by norm_num)).trans_eq
      (by rw [← Real.rpow_mul hY_pos.le]; norm_num)
  have hD1_m12 : (D₁ : ℝ) ^ (-(1 : ℝ) / 2) ≤ (Y : ℝ) ^ (-(2 : ℝ)) :=
    (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hY_pos _) hY4_D1 (by norm_num)).trans_eq
      (by rw [← Real.rpow_mul hY_pos.le]; norm_num)
  have hD1_m34 : (D₁ : ℝ) ^ (-(3 : ℝ) / 4) ≤ (Y : ℝ) ^ (-(3 : ℝ)) :=
    (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hY_pos _) hY4_D1 (by norm_num)).trans_eq
      (by rw [← Real.rpow_mul hY_pos.le]; norm_num)
  have hQD_ge : (D₁ : ℝ) ≤ (Q : ℝ) ^ 4 * (D₁ : ℝ) := by
    simpa using mul_le_mul_of_nonneg_right hQ4_ge1 hD₁_pos.le
  have hr1 : (D_cut : ℝ) * sqrt (D₁ : ℝ) ≤
      (Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048) := by
    have hsq : sqrt (D₁ : ℝ) = (D₁ : ℝ) * (D₁ : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]; nth_rw 2 [← Real.rpow_one (D₁ : ℝ)]
      rw [← Real.rpow_add hD₁_pos]; norm_num
    have h1 : (D_cut : ℝ) * (D₁ : ℝ) ^ (-(1 : ℝ) / 2) ≤ (Y : ℝ) ^ (-(1 : ℝ) / 2048) :=
      (mul_le_mul hDc.2.2 hD1_m12 (Real.rpow_nonneg hD₁_pos.le _) (Real.rpow_nonneg hY_pos.le _)).trans
        (rpow_mul_rpow_le hY1 (by norm_num))
    rw [hsq, show (D_cut : ℝ) * ((D₁ : ℝ) * (D₁ : ℝ) ^ (-(1 : ℝ) / 2)) =
        (D₁ : ℝ) * ((D_cut : ℝ) * (D₁ : ℝ) ^ (-(1 : ℝ) / 2)) by ring]
    exact mul_le_mul hQD_ge h1 (by positivity) (by positivity)
  have hr2 : (D_cut : ℝ) * ((U_V : ℝ) ^ 2 * (D₁ : ℝ) ^ ((3 : ℝ) / 4)) ≤
      (Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048) := by
    have h34 : (D₁ : ℝ) ^ ((3 : ℝ) / 4) = (D₁ : ℝ) * (D₁ : ℝ) ^ (-(1 : ℝ) / 4) := by
      nth_rw 2 [← Real.rpow_one (D₁ : ℝ)]; rw [← Real.rpow_add hD₁_pos]; norm_num
    have hUV2 : (U_V : ℝ) ^ 2 ≤ (Y : ℝ) ^ ((15 : ℝ) / 16) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hUV.2.2 2).trans_eq
        (by rw [← Real.rpow_natCast ((Y : ℝ) ^ _), ← Real.rpow_mul hY_pos.le]; norm_num)
    have h1a : (D_cut : ℝ) * (U_V : ℝ) ^ 2 ≤ (Y : ℝ) ^ ((243 : ℝ) / 256) :=
      (mul_le_mul hDc.2.2 hUV2 (sq_nonneg _) (Real.rpow_nonneg hY_pos.le _)).trans
        (rpow_mul_rpow_le hY1 (by norm_num))
    have h1 : (D_cut : ℝ) * (U_V : ℝ) ^ 2 * (D₁ : ℝ) ^ (-(1 : ℝ) / 4) ≤ (Y : ℝ) ^ (-(1 : ℝ) / 2048) :=
      (mul_le_mul h1a hD1_m14 (Real.rpow_nonneg hD₁_pos.le _) (Real.rpow_nonneg hY_pos.le _)).trans
        (rpow_mul_rpow_le hY1 (by norm_num))
    rw [h34, show (D_cut : ℝ) * ((U_V : ℝ) ^ 2 * ((D₁ : ℝ) * (D₁ : ℝ) ^ (-(1 : ℝ) / 4))) =
        (D₁ : ℝ) * ((D_cut : ℝ) * (U_V : ℝ) ^ 2 * (D₁ : ℝ) ^ (-(1 : ℝ) / 4)) by ring]
    exact mul_le_mul hQD_ge h1 (by positivity) (by positivity)
  have hr3 : (D_cut : ℝ) * ((Q : ℝ) * (D_cut : ℝ) * (U_V : ℝ) ^ 4 * (D₁ : ℝ) ^ ((1 : ℝ) / 4)) ≤
      (Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048) := by
    have h14 : (D₁ : ℝ) ^ ((1 : ℝ) / 4) = (D₁ : ℝ) * (D₁ : ℝ) ^ (-(3 : ℝ) / 4) := by
      nth_rw 2 [← Real.rpow_one (D₁ : ℝ)]; rw [← Real.rpow_add hD₁_pos]; norm_num
    have hUV4 : (U_V : ℝ) ^ 4 ≤ (Y : ℝ) ^ ((15 : ℝ) / 8) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hUV.2.2 4).trans_eq
        (by rw [← Real.rpow_natCast ((Y : ℝ) ^ _), ← Real.rpow_mul hY_pos.le]; norm_num)
    have hDc2 : (D_cut : ℝ) * (D_cut : ℝ) ≤ (Y : ℝ) ^ ((6 : ℝ) / 256) :=
      (mul_le_mul hDc.2.2 hDc.2.2 (Nat.cast_nonneg _) (Real.rpow_nonneg hY_pos.le _)).trans
        (rpow_mul_rpow_le hY1 (by norm_num))
    have h1a : ((D_cut : ℝ) * (D_cut : ℝ)) * (U_V : ℝ) ^ 4 ≤ (Y : ℝ) ^ ((486 : ℝ) / 256) :=
      (mul_le_mul hDc2 hUV4 (by positivity) (Real.rpow_nonneg hY_pos.le _)).trans
        (rpow_mul_rpow_le hY1 (by norm_num))
    have h1 : ((D_cut : ℝ) * (D_cut : ℝ)) * (U_V : ℝ) ^ 4 * (D₁ : ℝ) ^ (-(3 : ℝ) / 4) ≤
        (Y : ℝ) ^ (-(1 : ℝ) / 2048) :=
      (mul_le_mul h1a hD1_m34 (Real.rpow_nonneg hD₁_pos.le _) (Real.rpow_nonneg hY_pos.le _)).trans
        (rpow_mul_rpow_le hY1 (by norm_num))
    have hQ_le4 : (Q : ℝ) * (D₁ : ℝ) ≤ (Q : ℝ) ^ 4 * (D₁ : ℝ) :=
      mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ hQ1 (by norm_num : 1 ≤ 4)) hD₁_pos.le
    rw [h14, show (D_cut : ℝ) * ((Q : ℝ) * (D_cut : ℝ) * (U_V : ℝ) ^ 4 * ((D₁ : ℝ) * (D₁ : ℝ) ^ (-(3 : ℝ) / 4))) =
        ((Q : ℝ) * (D₁ : ℝ)) * (((D_cut : ℝ) * (D_cut : ℝ)) * (U_V : ℝ) ^ 4 * (D₁ : ℝ) ^ (-(3 : ℝ) / 4)) by ring]
    exact mul_le_mul hQ_le4 h1 (by positivity) (by positivity)
  have hr4 : (D_cut : ℝ) * ((D₁ : ℝ) / (K₂ : ℝ)) ≤
      2 * (Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048) := by
    rw [← mul_div_assoc, div_le_iff₀ (show (0 : ℝ) < (K₂ : ℝ) by exact_mod_cast (by linarith [hK₂.1] : 0 < K₂))]
    have hp : (Y : ℝ) ^ (-(1 : ℝ) / 2048) * (Y : ℝ) ^ ((25 : ℝ) / 2048) = (Y : ℝ) ^ ((3 : ℝ) / 256) := by
      rw [← Real.rpow_add hY_pos]; norm_num
    have h1 : (D_cut : ℝ) ≤ 2 * (Y : ℝ) ^ (-(1 : ℝ) / 2048) * (K₂ : ℝ) :=
      hDc.2.2.trans ((by linarith [hp] : (Y : ℝ) ^ ((3 : ℝ) / 256) ≤
        2 * (Y : ℝ) ^ (-(1 : ℝ) / 2048) * ((1 / 2 : ℝ) * (Y : ℝ) ^ ((25 : ℝ) / 2048))).trans
        (mul_le_mul_of_nonneg_left hK₂.2.1 (by positivity)))
    calc (D_cut : ℝ) * (D₁ : ℝ) = (D₁ : ℝ) * (D_cut : ℝ) := mul_comm _ _
      _ ≤ ((Q : ℝ) ^ 4 * (D₁ : ℝ)) * (2 * (Y : ℝ) ^ (-(1 : ℝ) / 2048) * (K₂ : ℝ)) :=
          mul_le_mul hQD_ge h1 (Nat.cast_nonneg _) (by positivity)
      _ = 2 * (Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048) * (K₂ : ℝ) := by ring
  have hr5 : (D_cut : ℝ) * ((D₁ : ℝ) / sqrt (U_V : ℝ)) ≤
      2 * (Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048) := by
    have hsq_pos : 0 < sqrt (U_V : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by linarith [hUV.1] : 0 < U_V))
    have hsq_ge : (1 / 2 : ℝ) * (Y : ℝ) ^ ((15 : ℝ) / 64) ≤ sqrt (U_V : ℝ) := by
      have hquarter : (1 / 4 : ℝ) * (Y : ℝ) ^ ((15 : ℝ) / 32) ≤ (U_V : ℝ) := by
        linarith [hUV.2.1, Real.rpow_pos_of_pos hY_pos ((15 : ℝ) / 32)]
      calc (1 / 2 : ℝ) * (Y : ℝ) ^ ((15 : ℝ) / 64)
          = sqrt ((1 / 4 : ℝ) * (Y : ℝ) ^ ((15 : ℝ) / 32)) := by
            rw [Real.sqrt_mul (by norm_num), show sqrt (1 / 4 : ℝ) = 1 / 2 by norm_num,
                Real.sqrt_eq_rpow, ← Real.rpow_mul hY_pos.le]; norm_num
        _ ≤ sqrt (U_V : ℝ) := Real.sqrt_le_sqrt hquarter
    rw [← mul_div_assoc, div_le_iff₀ hsq_pos]
    have hp : (Y : ℝ) ^ (-(1 : ℝ) / 2048) * (Y : ℝ) ^ ((15 : ℝ) / 64) = (Y : ℝ) ^ ((479 : ℝ) / 2048) := by
      rw [← Real.rpow_add hY_pos]; norm_num
    have h1 : (D_cut : ℝ) ≤ 2 * (Y : ℝ) ^ (-(1 : ℝ) / 2048) * sqrt (U_V : ℝ) :=
      (hDc.2.2.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (3 : ℝ) / 256 ≤ 479 / 2048))).trans
        ((by linarith [hp] : (Y : ℝ) ^ ((479 : ℝ) / 2048) ≤
          2 * (Y : ℝ) ^ (-(1 : ℝ) / 2048) * ((1 / 2 : ℝ) * (Y : ℝ) ^ ((15 : ℝ) / 64))).trans
          (mul_le_mul_of_nonneg_left hsq_ge (by positivity)))
    calc (D_cut : ℝ) * (D₁ : ℝ) = (D₁ : ℝ) * (D_cut : ℝ) := mul_comm _ _
      _ ≤ ((Q : ℝ) ^ 4 * (D₁ : ℝ)) * (2 * (Y : ℝ) ^ (-(1 : ℝ) / 2048) * sqrt (U_V : ℝ)) :=
          mul_le_mul hQD_ge h1 (Nat.cast_nonneg _) (by positivity)
      _ = 2 * (Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048) * sqrt (U_V : ℝ) := by ring
  have hr6 : (D_cut : ℝ) * ((Q : ℝ) ^ 4 * (K₂ : ℝ) ^ 2 * (D₁ : ℝ) * ((U_V : ℝ) ^ (-(1 : ℝ) / 8))) ≤
      2 * (Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048) := by
    have hUV_m18 : (U_V : ℝ) ^ (-(1 : ℝ) / 8) ≤ 2 * (Y : ℝ) ^ (-(15 : ℝ) / 256) := by
      have h2_18 : (1 / 2 : ℝ) ^ (-(1 : ℝ) / 8) ≤ 2 := by
        rw [show (-(1 : ℝ) / 8) = -((1 : ℝ) / 8) by ring]
        exact half_neg_rpow_le_two (by norm_num)
      calc (U_V : ℝ) ^ (-(1 : ℝ) / 8)
          ≤ ((1 / 2 : ℝ) * (Y : ℝ) ^ ((15 : ℝ) / 32)) ^ (-(1 : ℝ) / 8) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hUV.2.1 (by norm_num)
        _ = (1 / 2 : ℝ) ^ (-(1 : ℝ) / 8) * (Y : ℝ) ^ (-(15 : ℝ) / 256) := by
            rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hY_pos.le _), ← Real.rpow_mul hY_pos.le]; norm_num
        _ ≤ 2 * (Y : ℝ) ^ (-(15 : ℝ) / 256) :=
            mul_le_mul_of_nonneg_right h2_18 (Real.rpow_nonneg hY_pos.le _)
    have hK2_sq : (K₂ : ℝ) ^ 2 ≤ (Y : ℝ) ^ ((50 : ℝ) / 2048) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hK₂.2.2 2).trans_eq
        (by rw [← Real.rpow_natCast ((Y : ℝ) ^ _), ← Real.rpow_mul hY_pos.le]; norm_num)
    have h1a : (D_cut : ℝ) * (K₂ : ℝ) ^ 2 ≤ (Y : ℝ) ^ ((74 : ℝ) / 2048) :=
      (mul_le_mul hDc.2.2 hK2_sq (sq_nonneg _) (Real.rpow_nonneg hY_pos.le _)).trans
        (rpow_mul_rpow_le hY1 (by norm_num))
    have h1 : (D_cut : ℝ) * (K₂ : ℝ) ^ 2 * (U_V : ℝ) ^ (-(1 : ℝ) / 8) ≤
        2 * (Y : ℝ) ^ (-(1 : ℝ) / 2048) := by
      have hm1 := mul_le_mul h1a hUV_m18 (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_left
        (rpow_mul_rpow_le hY1 (by norm_num : (74 : ℝ) / 2048 + -(15 : ℝ) / 256 ≤ -(1 : ℝ) / 2048))
        zero_le_two
      linarith
    have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (Q : ℝ) ^ 4 * (D₁ : ℝ))
    linarith [show (Q : ℝ) ^ 4 * (D₁ : ℝ) * ((D_cut : ℝ) * (K₂ : ℝ) ^ 2 * (U_V : ℝ) ^ (-(1 : ℝ) / 8)) =
      (D_cut : ℝ) * ((Q : ℝ) ^ 4 * (K₂ : ℝ) ^ 2 * (D₁ : ℝ) * (U_V : ℝ) ^ (-(1 : ℝ) / 8)) by ring,
      show (Q : ℝ) ^ 4 * (D₁ : ℝ) * (2 * (Y : ℝ) ^ (-(1 : ℝ) / 2048)) =
      2 * (Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048) by ring]
  have hsum6 : (D_cut : ℝ) *
      (sqrt (D₁ : ℝ) +
       (U_V : ℝ) ^ 2 * (D₁ : ℝ) ^ ((3 : ℝ) / 4) +
       (Q : ℝ) * (D_cut : ℝ) * (U_V : ℝ) ^ 4 * (D₁ : ℝ) ^ ((1 : ℝ) / 4) +
       (D₁ : ℝ) / (K₂ : ℝ) + (D₁ : ℝ) / sqrt (U_V : ℝ) +
       (Q : ℝ) ^ 4 * (K₂ : ℝ) ^ 2 * (D₁ : ℝ) * ((U_V : ℝ) ^ (-(1 : ℝ) / 8))) ≤
      10 * ((Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048)) := by
    have hnn : 0 ≤ (Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048) := by positivity
    rw [mul_add, mul_add, mul_add, mul_add, mul_add]
    linarith [hr1, hr2, hr3, hr4, hr5, hr6]
  have hLD4_le8 : L_D ^ 4 ≤ L_D ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  dsimp only [B_sb]
  calc 9 * (D_cut : ℝ) * (C_sb * L_D ^ 4 *
          (sqrt (D₁ : ℝ) + (U_V : ℝ) ^ 2 * (D₁ : ℝ) ^ ((3 : ℝ) / 4) +
           (Q : ℝ) * (D_cut : ℝ) * (U_V : ℝ) ^ 4 * (D₁ : ℝ) ^ ((1 : ℝ) / 4) +
           (D₁ : ℝ) / (K₂ : ℝ) + (D₁ : ℝ) / sqrt (U_V : ℝ) +
           (Q : ℝ) ^ 4 * (K₂ : ℝ) ^ 2 * (D₁ : ℝ) * ((U_V : ℝ) ^ (-(1 : ℝ) / 8))))
      = 9 * C_sb * L_D ^ 4 * ((D_cut : ℝ) *
          (sqrt (D₁ : ℝ) + (U_V : ℝ) ^ 2 * (D₁ : ℝ) ^ ((3 : ℝ) / 4) +
           (Q : ℝ) * (D_cut : ℝ) * (U_V : ℝ) ^ 4 * (D₁ : ℝ) ^ ((1 : ℝ) / 4) +
           (D₁ : ℝ) / (K₂ : ℝ) + (D₁ : ℝ) / sqrt (U_V : ℝ) +
           (Q : ℝ) ^ 4 * (K₂ : ℝ) ^ 2 * (D₁ : ℝ) * ((U_V : ℝ) ^ (-(1 : ℝ) / 8)))) := by ring
    _ ≤ 9 * C_sb * L_D ^ 4 * (10 * ((Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048))) :=
        mul_le_mul_of_nonneg_left hsum6 (by positivity)
    _ = 90 * C_sb * ((Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048)) * L_D ^ 4 := by ring
    _ ≤ 90 * C_sb * ((Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048)) * L_D ^ 8 :=
        mul_le_mul_of_nonneg_left hLD4_le8 (by positivity)
    _ = 90 * C_sb * (Q : ℝ) ^ 4 * (D₁ : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 2048) * L_D ^ 8 := by ring

/-- **Prime-Factored Gaussian Spin Congruence-Sector Bound**:
for any `PrimeFactoredCoeff Y D₀ D₁ α` with `2 ≤ Y`, `2 ≤ D₀ ≤ D₁`, `Y^4 ≤ D₀`, and `1 ≤ Q`,
the `gSpin` sum over `gBoxPrimary D₀ D₁` restricted to a congruence class mod `Q` and an
angular sector `[θ₁, θ₂]` saves `(Y : ℝ)^(-1/2048)`. -/
theorem primeFactored_gBoxPrimary_spin_congr_sector_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Y D₀ D₁ Q : ℕ} {α : ℕ → ℝ} (a₀ b₀ : ℤ) (θ₁ θ₂ : ℝ),
        2 ≤ Y → 2 ≤ D₀ → D₀ ≤ D₁ →
        (Y : ℝ) ^ 4 ≤ (D₀ : ℝ) → 1 ≤ Q →
        PrimeFactoredCoeff Y D₀ D₁ α →
        |∑ z ∈ gBoxPrimary D₀ D₁,
          if (Q : ℤ) ∣ (z.re - a₀) ∧ (Q : ℤ) ∣ (z.im - b₀) ∧
             θ₁ ≤ Complex.arg (gToComplex z) ∧ Complex.arg (gToComplex z) ≤ θ₂
          then α z.norm.toNat * (gSpin z : ℝ) else 0| ≤
          C * (Q : ℝ) ^ 4 * (D₁ : ℝ) *
            ((Y : ℝ) ^ (-(1 : ℝ) / 2048) + (D₀ : ℝ) ^ (-(1 : ℝ) / 2048)) *
            (Real.log (D₁ : ℝ) + 2) ^ 8 := by
  obtain ⟨C_hyp, hC_hyp, hhyp⟩ := hyperbola_bilinear_gSpin_bound
  obtain ⟨C_sb, hC_sb, hsb⟩ := single_base_prime_spin_bound
  refine ⟨36 + 4 * C_hyp + 90 * C_sb, by positivity,
    fun {Y D₀ D₁ Q α} a₀ b₀ θ₁ θ₂ hY hD₀ hD₀₁ hY4 hQ hα => ?_⟩
  have hD₁ : 1 ≤ D₁ := le_trans (by omega : 1 ≤ D₀) hD₀₁
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁
  have hQ4_ge1 : (1 : ℝ) ≤ (Q : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hQ)
  set L_D : ℝ := Real.log (D₁ : ℝ) + 2
  have hLD_ge2 : (2 : ℝ) ≤ L_D := by
    dsimp only [L_D]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ (D₁ : ℝ) by exact_mod_cast hD₁)]
  have hLD8_ge1 : (1 : ℝ) ≤ L_D ^ 8 := one_le_pow₀ (by linarith)
  have hY4_D1 : (Y : ℝ) ^ (4 : ℝ) ≤ (D₁ : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hY4.trans (by exact_mod_cast hD₀₁)
  have hcast_CS :
      |∑ z ∈ gBoxPrimary D₀ D₁,
        if (Q : ℤ) ∣ (z.re - a₀) ∧ (Q : ℤ) ∣ (z.im - b₀) ∧
           θ₁ ≤ Complex.arg (gToComplex z) ∧ Complex.arg (gToComplex z) ≤ θ₂
        then α z.norm.toNat * (gSpin z : ℝ) else 0| =
      ‖∑ z ∈ gBoxPrimary D₀ D₁, (α z.norm.toNat : ℂ) * gSpinCS Q a₀ b₀ θ₁ θ₂ z‖ := by
    have heq : (∑ z ∈ gBoxPrimary D₀ D₁, (α z.norm.toNat : ℂ) * gSpinCS Q a₀ b₀ θ₁ θ₂ z) =
        ((∑ z ∈ gBoxPrimary D₀ D₁,
          if (Q : ℤ) ∣ (z.re - a₀) ∧ (Q : ℤ) ∣ (z.im - b₀) ∧
             θ₁ ≤ Complex.arg (gToComplex z) ∧ Complex.arg (gToComplex z) ≤ θ₂
          then α z.norm.toNat * (gSpin z : ℝ) else 0 : ℝ) : ℂ) := by
      push_cast; refine Finset.sum_congr rfl fun z _ => ?_
      unfold gSpinCS; split_ifs <;> simp
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
  rw [hcast_CS]
  by_cases hY_big : (4 : ℝ) ≤ (Y : ℝ) ^ ((1 : ℝ) / 2048)
  · set K₁ : ℕ := ⌊(Y : ℝ) ^ ((1 : ℝ) / 2048)⌋₊
    set D_cut : ℕ := ⌊(Y : ℝ) ^ ((3 : ℝ) / 256)⌋₊
    set K₂ : ℕ := ⌊(Y : ℝ) ^ ((25 : ℝ) / 2048)⌋₊
    set U_V : ℕ := ⌊(Y : ℝ) ^ ((15 : ℝ) / 32)⌋₊
    have hK₁ := floor_rpow_ge_four hY_big
    have hDc := floor_rpow_ge_four (hY_big.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1 : ℝ) / 2048 ≤ 3 / 256)))
    have hK₂ := floor_rpow_ge_four (hY_big.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1 : ℝ) / 2048 ≤ 25 / 2048)))
    have hUV := floor_rpow_ge_four (hY_big.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1 : ℝ) / 2048 ≤ 15 / 32)))
    have hDc_le_Y : D_cut ≤ Y := by
      exact_mod_cast (hDc.2.2.trans ((Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)).trans_eq (Real.rpow_one _)))
    have hUV_le_Y : U_V ≤ Y := by
      exact_mod_cast (hUV.2.2.trans ((Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)).trans_eq (Real.rpow_one _)))
    have hUV_sq_D1 : U_V * U_V ≤ D₁ := by
      have h1 : ((U_V * U_V : ℕ) : ℝ) ≤ (D₁ : ℝ) := by
        push_cast
        exact ((mul_le_mul hUV.2.2 hUV.2.2 (Nat.cast_nonneg _)
          (Real.rpow_nonneg hY_pos.le _)).trans (rpow_mul_rpow_le hY1 (by norm_num : (15 : ℝ) / 32 + 15 / 32 ≤ 4))).trans hY4_D1
      exact_mod_cast h1
    have hDc1_ge : (Y : ℝ) ^ ((3 : ℝ) / 256) ≤ ((D_cut + 1 : ℕ) : ℝ) := by
      push_cast; exact (Nat.lt_floor_add_one _).le
    rw [sum_gBoxPrimary_primeFactored_eq hY hα (gSpinCS Q a₀ b₀ θ₁ θ₂)]
    set B_nz := hα.base.filter (fun d₀ => hα.c d₀ ≠ 0)
    rw [← Finset.sum_filter_add_sum_filter_not B_nz (fun d₀ => D_cut < d₀)]
    have hReg1 := regime1_spin_bound hC_hyp hhyp hY hD₁ hQ hα hK₁ ⟨hDc.1, hDc1_ge, hDc_le_Y⟩ a₀ b₀ θ₁ θ₂
    have hReg2 := regime2_spin_bound hC_sb hsb hY hD₁ hQ hY4_D1 hα hDc hK₂ hUV hUV_le_Y hUV_sq_D1 a₀ b₀ θ₁ θ₂
    have htri := norm_add_le
      (∑ d₀ ∈ B_nz.filter (fun d₀ => D_cut < d₀),
        (hα.c d₀ : ℂ) * ∑ z₀ ∈ primPrimary d₀,
          ∑ p ∈ (Finset.Icc (hα.L d₀) (hα.R d₀)).filter (fun p => p.Prime ∧ Odd p),
            ∑ π ∈ primPrimary p, gSpinCS Q a₀ b₀ θ₁ θ₂ (z₀ * π))
      (∑ d₀ ∈ B_nz.filter (fun d₀ => ¬ D_cut < d₀),
        (hα.c d₀ : ℂ) * ∑ z₀ ∈ primPrimary d₀,
          ∑ p ∈ (Finset.Icc (hα.L d₀) (hα.R d₀)).filter (fun p => p.Prime ∧ Odd p),
            ∑ π ∈ primPrimary p, gSpinCS Q a₀ b₀ θ₁ θ₂ (z₀ * π))
    have hextra1 : 0 ≤ (36 : ℝ) * (Q : ℝ) ^ 4 * (D₁ : ℝ) *
        ((Y : ℝ) ^ (-(1 : ℝ) / 2048) + (D₀ : ℝ) ^ (-(1 : ℝ) / 2048)) * L_D ^ 8 := by positivity
    have hextra2 : 0 ≤ (4 * C_hyp + 90 * C_sb) * (Q : ℝ) ^ 4 * (D₁ : ℝ) *
        (D₀ : ℝ) ^ (-(1 : ℝ) / 2048) * L_D ^ 8 := by positivity
    dsimp only [L_D] at hextra1 hextra2 ⊢
    linarith
  · have htriv := norm_sum_gBoxPrimary_gSpinCS_trivial (D₀ := D₀) (Q := Q) hD₁ hα.bound a₀ b₀ θ₁ θ₂
    have hYm_ge : (1 / 4 : ℝ) ≤ (Y : ℝ) ^ (-(1 : ℝ) / 2048) := by
      have hrew : (Y : ℝ) ^ (-(1 : ℝ) / 2048) = ((Y : ℝ) ^ ((1 : ℝ) / 2048))⁻¹ := by
        rw [show (-(1 : ℝ) / 2048) = -((1 : ℝ) / 2048) by ring, Real.rpow_neg hY_pos.le]
      rw [hrew, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos hY_pos _) (lt_of_not_ge hY_big).le
    have hD0_nn : 0 ≤ (D₀ : ℝ) ^ (-(1 : ℝ) / 2048) := Real.rpow_nonneg (Nat.cast_nonneg D₀) _
    have h9_le : 9 * (D₁ : ℝ) ≤
        36 * (Q : ℝ) ^ 4 * (D₁ : ℝ) *
          ((Y : ℝ) ^ (-(1 : ℝ) / 2048) + (D₀ : ℝ) ^ (-(1 : ℝ) / 2048)) * L_D ^ 8 := by
      calc 9 * (D₁ : ℝ) = 36 * 1 * (D₁ : ℝ) * (1 / 4 : ℝ) * 1 := by ring
        _ ≤ 36 * (Q : ℝ) ^ 4 * (D₁ : ℝ) *
              ((Y : ℝ) ^ (-(1 : ℝ) / 2048) + (D₀ : ℝ) ^ (-(1 : ℝ) / 2048)) * L_D ^ 8 := by
            have h1 : 36 * (1 : ℝ) * (D₁ : ℝ) ≤ 36 * (Q : ℝ) ^ 4 * (D₁ : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ4_ge1 (by norm_num)) hD₁_pos.le
            have h2 := mul_le_mul h1 (by linarith : (1 / 4 : ℝ) ≤ (Y : ℝ) ^ (-(1 : ℝ) / 2048) + (D₀ : ℝ) ^ (-(1 : ℝ) / 2048))
              (by norm_num) (by positivity)
            exact mul_le_mul h2 hLD8_ge1 zero_le_one (by positivity)
    have hextra : 0 ≤ (4 * C_hyp + 90 * C_sb) * (Q : ℝ) ^ 4 * (D₁ : ℝ) *
        ((Y : ℝ) ^ (-(1 : ℝ) / 2048) + (D₀ : ℝ) ^ (-(1 : ℝ) / 2048)) * L_D ^ 8 := by positivity
    dsimp only [L_D] at h9_le hextra ⊢
    linarith

/-- **Log-Power Corollary** for `Y = ⌊exp((log x)^(2/3))⌋₊` and `Q ≤ (log x)^A₀`. -/
theorem primeFactored_gBoxPrimary_spin_congr_sector_log_le
    (A₀ B₀ : ℝ) (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
      ∀ (D₀ D₁ Q : ℕ) (α : ℕ → ℝ) (a₀ b₀ : ℤ) (θ₁ θ₂ : ℝ),
        2 ≤ D₀ → D₀ ≤ D₁ → (x : ℝ) ^ ((1 : ℝ) / 5) ≤ (D₀ : ℝ) → (D₁ : ℝ) ≤ x →
        1 ≤ Q → (Q : ℝ) ≤ (Real.log x) ^ A₀ →
        PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α →
        |∑ z ∈ gBoxPrimary D₀ D₁,
          if (Q : ℤ) ∣ (z.re - a₀) ∧ (Q : ℤ) ∣ (z.im - b₀) ∧
             θ₁ ≤ Complex.arg (gToComplex z) ∧ Complex.arg (gToComplex z) ≤ θ₂
          then α z.norm.toNat * (gSpin z : ℝ) else 0| ≤
          C * (D₁ : ℝ) / (Real.log x) ^ B₀ := by
  obtain ⟨C₀, hC₀, hmain⟩ := primeFactored_gBoxPrimary_spin_congr_sector_bound
  set K_exp : ℝ := 4 * A₀ + B₀ + 8
  have hK_pos : 0 < K_exp := by positivity
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      16 ≤ x ∧
      (2 : ℝ) ≤ Real.log x ∧
      (4 : ℝ) ≤ Real.exp ((Real.log x) ^ ((2 : ℝ) / 3)) ∧
      4 * (Real.log x) ^ ((2 : ℝ) / 3) ≤ (1 / 5 : ℝ) * Real.log x ∧
      1024 * (Real.log x) ^ K_exp ≤
        Real.exp ((1 / 2048 : ℝ) * (Real.log x) ^ ((2 : ℝ) / 3)) := by
    have hlog_top : Filter.Tendsto Real.log Filter.atTop Filter.atTop := Real.tendsto_log_atTop
    have h23_top : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ ((2 : ℝ) / 3))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hlog_top
    have h13_top : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ ((1 : ℝ) / 3))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hlog_top
    have ht_top : Filter.Tendsto (fun x : ℝ => (1 / 2048 : ℝ) * (Real.log x) ^ ((2 : ℝ) / 3))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2048) h23_top
    have h1 : ∀ᶠ x : ℝ in Filter.atTop, 16 ≤ x := Filter.eventually_ge_atTop 16
    have h2 : ∀ᶠ x : ℝ in Filter.atTop, (2 : ℝ) ≤ Real.log x :=
      hlog_top.eventually (Filter.eventually_ge_atTop 2)
    have h3 : ∀ᶠ x : ℝ in Filter.atTop, (4 : ℝ) ≤ Real.exp ((Real.log x) ^ ((2 : ℝ) / 3)) := by
      filter_upwards [h23_top.eventually (Filter.eventually_ge_atTop (Real.log 4))] with x hx
      calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp ((Real.log x) ^ ((2 : ℝ) / 3)) := Real.exp_le_exp.mpr hx
    have h4 : ∀ᶠ x : ℝ in Filter.atTop,
        4 * (Real.log x) ^ ((2 : ℝ) / 3) ≤ (1 / 5 : ℝ) * Real.log x := by
      filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop 1),
          h13_top.eventually (Filter.eventually_ge_atTop 20)] with x hl1 h13
      have hl_pos : 0 < Real.log x := by linarith
      have hsplit : Real.log x = (Real.log x) ^ ((1 : ℝ) / 3) * (Real.log x) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add hl_pos]; norm_num
      have hmul : 4 * (Real.log x) ^ ((2 : ℝ) / 3) ≤
          (1 / 5 : ℝ) * ((Real.log x) ^ ((1 : ℝ) / 3) * (Real.log x) ^ ((2 : ℝ) / 3)) := by
        nlinarith [Real.rpow_nonneg hl_pos.le ((2 : ℝ) / 3)]
      rwa [← hsplit] at hmul
    have h5 : ∀ᶠ x : ℝ in Filter.atTop,
        1024 * (Real.log x) ^ K_exp ≤
          Real.exp ((1 / 2048 : ℝ) * (Real.log x) ^ ((2 : ℝ) / 3)) := by
      have ho := isLittleO_rpow_exp_atTop (2 * K_exp)
      set c_inv : ℝ := 1 / (1024 * (2048 : ℝ) ^ (2 * K_exp))
      have hc_pos : 0 < c_inv := by positivity
      filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop 1),
          ht_top.eventually (ho.bound hc_pos)] with x hl1 hbd
      have hl_pos : 0 < Real.log x := by linarith
      set t : ℝ := (1 / 2048 : ℝ) * (Real.log x) ^ ((2 : ℝ) / 3)
      have ht_pos : 0 < t := by positivity
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _),
          Real.norm_of_nonneg (Real.exp_pos _).le] at hbd
      have h2048t : 2048 * t = (Real.log x) ^ ((2 : ℝ) / 3) := by dsimp only [t]; ring
      have hl_le : (Real.log x) ^ K_exp ≤ (2048 : ℝ) ^ (2 * K_exp) * t ^ (2 * K_exp) := by
        rw [← Real.mul_rpow (by norm_num) ht_pos.le, h2048t, ← Real.rpow_mul hl_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
      have hm := mul_le_mul_of_nonneg_left hl_le (by norm_num : (0 : ℝ) ≤ 1024)
      have hc_mul : (1024 * (2048 : ℝ) ^ (2 * K_exp)) * c_inv = 1 := by
        dsimp only [c_inv]; field_simp
      have hbd' := mul_le_mul_of_nonneg_left hbd
        (by positivity : 0 ≤ 1024 * (2048 : ℝ) ^ (2 * K_exp))
      rw [← mul_assoc, hc_mul, one_mul] at hbd'
      linarith
    filter_upwards [h1, h2, h3, h4, h5] with x h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨X₀, hX₀⟩ := hev.exists_forall_of_atTop
  set X₁ : ℝ := max 16 X₀
  set C_sm : ℝ := 9 * (Real.log X₁) ^ B₀
  refine ⟨max C_sm C₀, lt_of_lt_of_le hC₀ (le_max_right _ _),
    fun x hx16 D₀ D₁ Q α a₀ b₀ θ₁ θ₂ hD₀ hD₀₁ hxD₀ hD₁x hQ hQ_le hα => ?_⟩
  have hD₁ : 1 ≤ D₁ := le_trans (by omega : 1 ≤ D₀) hD₀₁
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hsm : x ≤ X₁
  · have hcast_CS :
        |∑ z ∈ gBoxPrimary D₀ D₁,
          if (Q : ℤ) ∣ (z.re - a₀) ∧ (Q : ℤ) ∣ (z.im - b₀) ∧
             θ₁ ≤ Complex.arg (gToComplex z) ∧ Complex.arg (gToComplex z) ≤ θ₂
          then α z.norm.toNat * (gSpin z : ℝ) else 0| =
        ‖∑ z ∈ gBoxPrimary D₀ D₁, (α z.norm.toNat : ℂ) * gSpinCS Q a₀ b₀ θ₁ θ₂ z‖ := by
      have heq : (∑ z ∈ gBoxPrimary D₀ D₁, (α z.norm.toNat : ℂ) * gSpinCS Q a₀ b₀ θ₁ θ₂ z) =
          ((∑ z ∈ gBoxPrimary D₀ D₁,
            if (Q : ℤ) ∣ (z.re - a₀) ∧ (Q : ℤ) ∣ (z.im - b₀) ∧
               θ₁ ≤ Complex.arg (gToComplex z) ∧ Complex.arg (gToComplex z) ≤ θ₂
            then α z.norm.toNat * (gSpin z : ℝ) else 0 : ℝ) : ℂ) := by
        push_cast; refine Finset.sum_congr rfl fun z _ => ?_
        unfold gSpinCS; split_ifs <;> simp
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
    rw [hcast_CS]
    have htriv := norm_sum_gBoxPrimary_gSpinCS_trivial (D₀ := D₀) (Q := Q) hD₁ hα.bound a₀ b₀ θ₁ θ₂
    have hpow_le : (Real.log x) ^ B₀ ≤ (Real.log X₁) ^ B₀ :=
      Real.rpow_le_rpow hlogx_pos.le (Real.log_le_log (by linarith) hsm) hB₀.le
    calc ‖∑ z ∈ gBoxPrimary D₀ D₁, (α z.norm.toNat : ℂ) * gSpinCS Q a₀ b₀ θ₁ θ₂ z‖
        ≤ 9 * (D₁ : ℝ) := htriv
      _ = 9 * (Real.log x) ^ B₀ * (D₁ : ℝ) / (Real.log x) ^ B₀ := by
          field_simp [(Real.rpow_pos_of_pos hlogx_pos B₀).ne']
      _ ≤ C_sm * (D₁ : ℝ) / (Real.log x) ^ B₀ := by dsimp only [C_sm]; gcongr
      _ ≤ max C_sm C₀ * (D₁ : ℝ) / (Real.log x) ^ B₀ := by gcongr; exact le_max_left _ _
  · push Not at hsm
    obtain ⟨_, hlog2, hexp4, h4_15, hexp_dom⟩ := hX₀ x (le_trans (le_max_right 16 X₀) hsm.le)
    set E : ℝ := Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))
    set Y : ℕ := ⌊E⌋₊
    have hY_ge4 : 4 ≤ Y := Nat.le_floor hexp4
    have hY2 : 2 ≤ Y := by omega
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    have hY_le_E : (Y : ℝ) ≤ E := Nat.floor_le (Real.exp_pos _).le
    have hE_half : (1 / 2 : ℝ) * E ≤ (Y : ℝ) := by linarith [Nat.lt_floor_add_one E]
    have hY4_D₀ : (Y : ℝ) ^ 4 ≤ (D₀ : ℝ) := by
      calc (Y : ℝ) ^ 4 ≤ E ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg Y) hY_le_E 4
        _ = Real.exp (4 * (Real.log x) ^ ((2 : ℝ) / 3)) := by
            dsimp only [E]; rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp ((1 / 5 : ℝ) * Real.log x) := Real.exp_le_exp.mpr h4_15
        _ = x ^ ((1 : ℝ) / 5) := by
            rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < x), mul_comm]
        _ ≤ (D₀ : ℝ) := hxD₀
    refine (hmain a₀ b₀ θ₁ θ₂ hY2 hD₀ hD₀₁ hY4_D₀ hQ hα).trans ?_
    have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
    have hY_le_D₀ : (Y : ℝ) ≤ (D₀ : ℝ) :=
      (by simpa using pow_le_pow_right₀ hY1 (by norm_num : 1 ≤ 4) : (Y : ℝ) ≤ (Y : ℝ) ^ 4).trans hY4_D₀
    have hD0_le_Y : (D₀ : ℝ) ^ (-(1 : ℝ) / 2048) ≤ (Y : ℝ) ^ (-(1 : ℝ) / 2048) :=
      Real.rpow_le_rpow_of_nonpos hY_pos hY_le_D₀ (by norm_num)
    have hY_rpow_le : (Y : ℝ) ^ (-(1 : ℝ) / 2048) ≤
        2 * Real.exp (-(1 / 2048 : ℝ) * (Real.log x) ^ ((2 : ℝ) / 3)) := by
      have h2_b : (1 / 2 : ℝ) ^ (-(1 : ℝ) / 2048) ≤ 2 := by
        rw [show (-(1 : ℝ) / 2048) = -((1 : ℝ) / 2048) by ring]
        exact half_neg_rpow_le_two (by norm_num)
      have hE_rpow : E ^ (-(1 : ℝ) / 2048) =
          Real.exp (-(1 / 2048 : ℝ) * (Real.log x) ^ ((2 : ℝ) / 3)) := by
        dsimp only [E]; rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring
      calc (Y : ℝ) ^ (-(1 : ℝ) / 2048)
          ≤ ((1 / 2 : ℝ) * E) ^ (-(1 : ℝ) / 2048) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hE_half (by norm_num)
        _ = (1 / 2 : ℝ) ^ (-(1 : ℝ) / 2048) * E ^ (-(1 : ℝ) / 2048) :=
            Real.mul_rpow (by norm_num) (Real.exp_pos _).le
        _ ≤ 2 * Real.exp (-(1 / 2048 : ℝ) * (Real.log x) ^ ((2 : ℝ) / 3)) := by
            rw [← hE_rpow]
            exact mul_le_mul_of_nonneg_right h2_b (Real.rpow_nonneg (Real.exp_pos _).le _)
    have hsum_Y : (Y : ℝ) ^ (-(1 : ℝ) / 2048) + (D₀ : ℝ) ^ (-(1 : ℝ) / 2048) ≤
        4 * Real.exp (-(1 / 2048 : ℝ) * (Real.log x) ^ ((2 : ℝ) / 3)) := by
      linarith [hD0_le_Y, hY_rpow_le]
    have hQ4_le : (Q : ℝ) ^ 4 ≤ (Real.log x) ^ (4 * A₀) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 4).trans_eq
        (by rw [← Real.rpow_natCast ((Real.log x) ^ A₀), ← Real.rpow_mul hlogx_pos.le]; congr 1; ring)
    have hLD8_le : (Real.log (D₁ : ℝ) + 2) ^ 8 ≤ 256 * (Real.log x) ^ (8 : ℝ) := by
      have hlogD : Real.log (D₁ : ℝ) ≤ Real.log x :=
        Real.log_le_log (by exact_mod_cast hD₁) hD₁x
      have hnn : 0 ≤ Real.log (D₁ : ℝ) + 2 := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ (D₁ : ℝ) by exact_mod_cast hD₁)]
      calc (Real.log (D₁ : ℝ) + 2) ^ 8 ≤ (2 * Real.log x) ^ 8 := pow_le_pow_left₀ hnn (by linarith) 8
        _ = 256 * (Real.log x) ^ (8 : ℕ) := by ring
        _ = 256 * (Real.log x) ^ (8 : ℝ) := by
            rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hfactor_le :
        (Q : ℝ) ^ 4 * ((Y : ℝ) ^ (-(1 : ℝ) / 2048) + (D₀ : ℝ) ^ (-(1 : ℝ) / 2048)) *
          (Real.log (D₁ : ℝ) + 2) ^ 8 ≤ 1 / (Real.log x) ^ B₀ := by
      have hm1 := mul_le_mul hQ4_le hsum_Y
        (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (Real.rpow_nonneg hlogx_pos.le _)
      have hm2 := mul_le_mul hm1 hLD8_le
        (pow_nonneg (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (D₁ : ℝ) by exact_mod_cast hD₁)]) 8)
        (by positivity)
      have hadd_p : (Real.log x) ^ (4 * A₀) * (Real.log x) ^ (8 : ℝ) =
          (Real.log x) ^ (4 * A₀ + 8) := (Real.rpow_add hlogx_pos _ _).symm
      have h1 : (Q : ℝ) ^ 4 * ((Y : ℝ) ^ (-(1 : ℝ) / 2048) + (D₀ : ℝ) ^ (-(1 : ℝ) / 2048)) *
            (Real.log (D₁ : ℝ) + 2) ^ 8 ≤
          1024 * (Real.log x) ^ (4 * A₀ + 8) *
            Real.exp (-(1 / 2048 : ℝ) * (Real.log x) ^ ((2 : ℝ) / 3)) :=
        hm2.trans_eq (by rw [← hadd_p]; ring)
      refine h1.trans ?_
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos B₀)]
      have hK_split : (Real.log x) ^ (4 * A₀ + 8) * (Real.log x) ^ B₀ = (Real.log x) ^ K_exp := by
        rw [← Real.rpow_add hlogx_pos]; dsimp only [K_exp]; congr 1; ring
      have hexp_inv : Real.exp ((1 / 2048 : ℝ) * (Real.log x) ^ ((2 : ℝ) / 3)) *
          Real.exp (-(1 / 2048 : ℝ) * (Real.log x) ^ ((2 : ℝ) / 3)) = 1 := by
        rw [← Real.exp_add]; norm_num
      calc 1024 * (Real.log x) ^ (4 * A₀ + 8) *
            Real.exp (-(1 / 2048 : ℝ) * (Real.log x) ^ ((2 : ℝ) / 3)) * (Real.log x) ^ B₀
          = (1024 * (Real.log x) ^ K_exp) *
              Real.exp (-(1 / 2048 : ℝ) * (Real.log x) ^ ((2 : ℝ) / 3)) := by
            rw [← hK_split]; ring
        _ ≤ Real.exp ((1 / 2048 : ℝ) * (Real.log x) ^ ((2 : ℝ) / 3)) *
              Real.exp (-(1 / 2048 : ℝ) * (Real.log x) ^ ((2 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_right hexp_dom (Real.exp_pos _).le
        _ = 1 := hexp_inv
    calc C₀ * (Q : ℝ) ^ 4 * (D₁ : ℝ) *
          ((Y : ℝ) ^ (-(1 : ℝ) / 2048) + (D₀ : ℝ) ^ (-(1 : ℝ) / 2048)) *
          (Real.log (D₁ : ℝ) + 2) ^ 8
        = C₀ * (D₁ : ℝ) *
          ((Q : ℝ) ^ 4 * ((Y : ℝ) ^ (-(1 : ℝ) / 2048) + (D₀ : ℝ) ^ (-(1 : ℝ) / 2048)) *
            (Real.log (D₁ : ℝ) + 2) ^ 8) := by ring
      _ ≤ C₀ * (D₁ : ℝ) * (1 / (Real.log x) ^ B₀) :=
          mul_le_mul_of_nonneg_left hfactor_le (by positivity)
      _ = C₀ * (D₁ : ℝ) / (Real.log x) ^ B₀ := by ring
      _ ≤ max C_sm C₀ * (D₁ : ℝ) / (Real.log x) ^ B₀ := by gcongr; exact le_max_right _ _

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
