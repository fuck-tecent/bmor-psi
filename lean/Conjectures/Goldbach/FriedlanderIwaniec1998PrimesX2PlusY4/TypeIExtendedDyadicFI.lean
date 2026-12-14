import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.CongruenceDensity
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.MainTermAsymptotic
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIEstimate
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.LargeSieve
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIExtendedFourierFI

/-!
# Dyadic Fourier-Reciprocity Bound for Extended Type I

Proves the dyadic L1 Type I error bound for `fiScaledCongCount` after Mobius inversion
for `gcd(b, d) = 1`:
1. Expresses `countParityCong` via the root-sum `rootCongCount` over `ν ∈ roots d`,
   and proves the trivial bound `|rootCongCount - (rho d / (2 d)) * M| ≤ 2 * rho d`.
2. Proves discrete Abel summation for complex exponential sums and Lipschitz bound
   `‖eExp θ₁ - eExp θ₂‖ ≤ 2 * π * |θ₁ - θ₂|`.
3. Applies Gaussian reciprocity (`gaussian_reciprocity_of_root`, `gaussian_reciprocity_fiber_eq`)
   and the Farey additive Large Sieve (`additive_large_sieve_farey`) to bound the
   short Fourier sum over `(d, ν)` with `D₁ < d ≤ 2 D₁`.
4. Combines 3-fold box smoothing (`sum_boxWeight3_cong_eq_fourier`), Fourier tail,
   and Abel-summed Large Sieve to obtain `sum_dyadic_rootCong_err_le`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-! ### Section 1: Root-Sum Decomposition `rootCongCount` -/

/-- The set of roots `ν ∈ [0, d - 1]` of `ν^2 + 1 ≡ 0 (mod d)`. -/
def roots (d : ℕ) : Finset ℕ :=
  (Finset.range d).filter (fun ν => (ν ^ 2 + 1) % d = 0)

lemma card_roots (d : ℕ) : (roots d).card = rho d := rfl

/-- Lifted residue class modulo `2 * d` matching `c * ν (mod d)` and `par (mod 2)` (for odd `d`). -/
def congResidue (par c d ν : ℕ) : ℤ :=
  (c * ν : ℤ) + if (c * ν) % 2 = par % 2 then 0 else (d : ℤ)

/-- Root-summed congruence count over `ν ∈ roots d` (well-defined for all `c`, even when `¬ Coprime c d`). -/
noncomputable def rootCongCount (par c d M : ℕ) : ℝ :=
  ∑ ν ∈ roots d,
    (((Finset.Icc (1 : ℤ) (M : ℤ)).filter
      (fun a => ((2 * d : ℕ) : ℤ) ∣ (a - congResidue par c d ν))).card : ℝ)

lemma congResidue_mod_two {par c d ν : ℕ} (hodd : Odd d) :
    congResidue par c d ν % 2 = ((par % 2 : ℕ) : ℤ) := by
  unfold congResidue
  rcases hodd with ⟨k, rfl⟩
  split_ifs with h
  · omega
  · omega

/-- When `d > 0` is odd and `Nat.Coprime c d`, `countParityCong par c d M = rootCongCount par c d M`. -/
theorem countParityCong_eq_rootCongCount {par c d M : ℕ} (hd : 0 < d) (hodd : Odd d)
    (hcop : Nat.Coprime c d) :
    (countParityCong par c d M : ℝ) = rootCongCount par c d M := by
  have : NeZero d := ⟨by omega⟩
  unfold countParityCong rootCongCount
  rw [← Nat.cast_sum]
  congr 1
  rw [← Finset.card_sigma]
  let u : (ZMod d)ˣ := ZMod.unitOfCoprime c hcop
  have hu : (u : ZMod d) = (c : ZMod d) := ZMod.coe_unitOfCoprime c hcop
  refine Finset.card_bij
    (fun (a : ℕ) _ => (⟨((a : ZMod d) * (u⁻¹ : (ZMod d)ˣ)).val, (a : ℤ)⟩ : Σ _ : ℕ, ℤ))
    ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha
    rw [Finset.mem_sigma]
    set ν : ℕ := ((a : ZMod d) * (u⁻¹ : (ZMod d)ˣ)).val
    have hν_lt : ν < d := ZMod.val_lt _
    have hν_mem : ν ∈ roots d := by
      simp only [roots, Finset.mem_filter, Finset.mem_range]
      refine ⟨hν_lt, ?_⟩
      rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
      push_cast
      dsimp only [ν]
      rw [ZMod.natCast_zmod_val]
      have ha0 : ((a : ZMod d) ^ 2 + (c : ZMod d) ^ 2) = 0 := by
        have h1 : ((a ^ 2 + c ^ 2 : ℕ) : ZMod d) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr ha.2.2
        simpa using h1
      have hinv : ((u : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d)) = 1 := by
        exact_mod_cast Units.mul_inv u
      calc ((a : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d)) ^ 2 + 1
          = (a : ZMod d) ^ 2 * ((u⁻¹ : (ZMod d)ˣ) : ZMod d) ^ 2 +
              ((u : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d)) ^ 2 := by rw [hinv]; ring
        _ = ((a : ZMod d) ^ 2 + (c : ZMod d) ^ 2) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d) ^ 2 := by
              rw [hu]; ring
        _ = 0 := by rw [ha0, zero_mul]
    refine ⟨hν_mem, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hmod_d : (d : ℤ) ∣ ((a : ℤ) - congResidue par c d ν) := by
      have hz : (a : ZMod d) = (c : ZMod d) * (ν : ZMod d) := by
        dsimp only [ν]
        rw [ZMod.natCast_zmod_val, ← hu]
        have hinv : ((u : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d)) = 1 := by
          exact_mod_cast Units.mul_inv u
        calc (a : ZMod d) = (a : ZMod d) * 1 := (mul_one _).symm
          _ = (a : ZMod d) * ((u : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d)) := by rw [hinv]
          _ = (u : ZMod d) * ((a : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d)) := by ring
      have hd1 : (d : ℤ) ∣ ((a : ℤ) - (c * ν : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        exact sub_eq_zero.mpr hz
      unfold congResidue
      split_ifs
      · simpa using hd1
      · have hsub : (a : ℤ) - ((c * ν : ℤ) + (d : ℤ)) = ((a : ℤ) - (c * ν : ℤ)) - (d : ℤ) := by ring
        rw [hsub]
        exact dvd_sub hd1 dvd_rfl
    have hmod_2 : (2 : ℤ) ∣ ((a : ℤ) - congResidue par c d ν) := by
      have hr2 := congResidue_mod_two (par := par) (c := c) (ν := ν) hodd
      have ha2 : (a : ℤ) % 2 = ((par % 2 : ℕ) : ℤ) := by omega
      refine ⟨(a : ℤ) / 2 - congResidue par c d ν / 2, ?_⟩
      have h1 := Int.emod_add_mul_ediv (a : ℤ) 2
      have h2 := Int.emod_add_mul_ediv (congResidue par c d ν) 2
      linarith
    have hcop2d : IsCoprime (2 : ℤ) (d : ℤ) := by
      have h1 : Nat.Coprime 2 d := Nat.coprime_two_left.mpr hodd
      exact Nat.isCoprime_iff_coprime.mpr h1
    push_cast
    exact hcop2d.mul_dvd hmod_2 hmod_d
  · intro a₁ _ a₂ _ heq
    have h2 : (a₁ : ℤ) = (a₂ : ℤ) := by
      simpa using congrArg Sigma.snd heq
    exact_mod_cast h2
  · rintro ⟨ν, z⟩ hz
    rw [Finset.mem_sigma] at hz
    simp only [roots, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hz
    set a : ℕ := z.toNat
    have haz : (a : ℤ) = z := Int.toNat_of_nonneg (by omega)
    have h2d : ((2 * d : ℕ) : ℤ) ∣ ((a : ℤ) - congResidue par c d ν) := by
      rw [haz]; exact hz.2.2
    have h2_dvd : (2 : ℤ) ∣ ((a : ℤ) - congResidue par c d ν) :=
      dvd_trans ⟨(d : ℤ), by push_cast; ring⟩ h2d
    have hd_dvd : (d : ℤ) ∣ ((a : ℤ) - congResidue par c d ν) :=
      dvd_trans ⟨(2 : ℤ), by push_cast; ring⟩ h2d
    have ha_par : a % 2 = par % 2 := by
      have hr2 := congResidue_mod_two (par := par) (c := c) (ν := ν) hodd
      rcases h2_dvd with ⟨q, hq⟩
      omega
    have ha_cong : (a : ZMod d) = (c : ZMod d) * (ν : ZMod d) := by
      have hd1 : (d : ℤ) ∣ ((a : ℤ) - (c * ν : ℤ)) := by
        unfold congResidue at hd_dvd
        split_ifs at hd_dvd
        · simpa using hd_dvd
        · have hadd : (a : ℤ) - (c * ν : ℤ) = ((a : ℤ) - ((c * ν : ℤ) + (d : ℤ))) + (d : ℤ) := by ring
          rw [hadd]
          exact dvd_add hd_dvd dvd_rfl
      have h0 : (((a : ℤ) - (c * ν : ℤ) : ℤ) : ZMod d) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd1
      push_cast at h0
      exact sub_eq_zero.mp h0
    have hd_dvd_sq : d ∣ a ^ 2 + c ^ 2 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ha_cong]
      have hν0 : ((ν : ZMod d) ^ 2 + 1) = 0 := by
        have h1 : ((ν ^ 2 + 1 : ℕ) : ZMod d) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hz.1.2)
        simpa using h1
      calc ((c : ZMod d) * (ν : ZMod d)) ^ 2 + (c : ZMod d) ^ 2
          = (c : ZMod d) ^ 2 * ((ν : ZMod d) ^ 2 + 1) := by ring
        _ = 0 := by rw [hν0, mul_zero]
    refine ⟨a, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, ha_par, hd_dvd_sq⟩
    · apply Sigma.ext
      · dsimp only
        rw [ha_cong, ← hu]
        have hinv : (u : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d) = 1 := by
          exact_mod_cast Units.mul_inv u
        have h1 : (u : ZMod d) * (ν : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d) = (ν : ZMod d) := by
          calc (u : ZMod d) * (ν : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d)
              = (ν : ZMod d) * ((u : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d)) := by ring
            _ = (ν : ZMod d) := by rw [hinv, mul_one]
        rw [h1]
        exact ZMod.val_natCast_of_lt hz.1.1
      · exact heq_of_eq haz

/-- Elementary bound: any residue class modulo `M ≥ 1` in `Finset.Icc (1 : ℤ) (N : ℤ)` has
cardinality within `1` of `N / M`. -/
lemma abs_card_Icc_cong_sub_le {M : ℕ} (hM : 1 ≤ M) (N : ℕ) (r : ℤ) :
    |(((Finset.Icc (1 : ℤ) (N : ℤ)).filter (fun a => (M : ℤ) ∣ (a - r))).card : ℝ) -
      (N : ℝ) / (M : ℝ)| ≤ 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hmul_ediv_le : ∀ x : ℤ, (M : ℤ) * (x / (M : ℤ)) ≤ x := fun x => by
    linarith [Int.emod_add_mul_ediv x (M : ℤ), Int.emod_nonneg x (by omega : (M : ℤ) ≠ 0)]
  set k_lo : ℤ := (1 - r + (M : ℤ) - 1) / (M : ℤ)
  set k_hi : ℤ := (N - r) / (M : ℤ)
  have hcard : ((Finset.Icc (1 : ℤ) (N : ℤ)).filter (fun a => (M : ℤ) ∣ (a - r))).card =
      (Finset.Icc k_lo k_hi).card := by
    refine Finset.card_bij (fun a _ => (a - r) / (M : ℤ)) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha
      rcases ha.2 with ⟨k, hk⟩
      have hdiv : (a - r) / (M : ℤ) = k := by
        rw [hk, Int.mul_ediv_cancel_left _ (by omega : (M : ℤ) ≠ 0)]
      rw [hdiv, Finset.mem_Icc]
      have hlo : 1 - r ≤ (M : ℤ) * k := by linarith
      have hhi : (M : ℤ) * k ≤ (N : ℤ) - r := by linarith
      constructor
      · dsimp only [k_lo]
        have h1 := hmul_ediv_le (1 - r + (M : ℤ) - 1)
        nlinarith
      · dsimp only [k_hi]
        have h1 : (N : ℤ) - r < (M : ℤ) * (((N : ℤ) - r) / (M : ℤ) + 1) := by
          have := Int.emod_add_mul_ediv ((N : ℤ) - r) (M : ℤ)
          have hmod := Int.emod_lt_of_pos ((N : ℤ) - r) (by omega : (0 : ℤ) < (M : ℤ))
          linarith
        nlinarith
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [Finset.mem_filter] at ha₁ ha₂
      rcases ha₁.2 with ⟨k₁, hk₁⟩
      rcases ha₂.2 with ⟨k₂, hk₂⟩
      rw [hk₁, hk₂, Int.mul_ediv_cancel_left _ (by omega : (M : ℤ) ≠ 0),
        Int.mul_ediv_cancel_left _ (by omega : (M : ℤ) ≠ 0)] at heq
      rw [heq] at hk₁
      linarith
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨r + (M : ℤ) * k, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        have hlo : 1 ≤ r + (M : ℤ) * k := by
          have h1 : 1 - r ≤ (M : ℤ) * k_lo := by
            dsimp only [k_lo]
            have hrem := Int.emod_add_mul_ediv (1 - r + (M : ℤ) - 1) (M : ℤ)
            have hlt := Int.emod_lt_of_pos (1 - r + (M : ℤ) - 1) (by omega : (0 : ℤ) < (M : ℤ))
            linarith
          have h2 : (M : ℤ) * k_lo ≤ (M : ℤ) * k :=
            mul_le_mul_of_nonneg_left hk.1 (by omega)
          linarith
        have hhi : r + (M : ℤ) * k ≤ (N : ℤ) := by
          have h1 : (M : ℤ) * k_hi ≤ (N : ℤ) - r := hmul_ediv_le ((N : ℤ) - r)
          have h2 : (M : ℤ) * k ≤ (M : ℤ) * k_hi :=
            mul_le_mul_of_nonneg_left hk.2 (by omega)
          linarith
        exact ⟨⟨hlo, hhi⟩, ⟨k, by ring⟩⟩
      · have hsub : r + (M : ℤ) * k - r = (M : ℤ) * k := by ring
        rw [hsub, Int.mul_ediv_cancel_left _ (by omega : (M : ℤ) ≠ 0)]
  rw [hcard, Int.card_Icc]
  have hlo_ub : (M : ℤ) * k_lo ≤ 1 - r + (M : ℤ) - 1 := hmul_ediv_le (1 - r + (M : ℤ) - 1)
  have hlo_lb : 1 - r ≤ (M : ℤ) * k_lo := by
    dsimp only [k_lo]
    have hrem := Int.emod_add_mul_ediv (1 - r + (M : ℤ) - 1) (M : ℤ)
    have hlt := Int.emod_lt_of_pos (1 - r + (M : ℤ) - 1) (by omega : (0 : ℤ) < (M : ℤ))
    linarith
  have hhi_ub : (M : ℤ) * k_hi ≤ (N : ℤ) - r := hmul_ediv_le ((N : ℤ) - r)
  have hhi_lb : (N : ℤ) - r - (M : ℤ) + 1 ≤ (M : ℤ) * k_hi := by
    dsimp only [k_hi]
    have hrem := Int.emod_add_mul_ediv ((N : ℤ) - r) (M : ℤ)
    have hlt := Int.emod_lt_of_pos ((N : ℤ) - r) (by omega : (0 : ℤ) < (M : ℤ))
    linarith
  have hdiff_lb : (N : ℤ) - (M : ℤ) ≤ (M : ℤ) * (k_hi + 1 - k_lo) := by linarith
  have hdiff_ub : (M : ℤ) * (k_hi + 1 - k_lo) ≤ (N : ℤ) + (M : ℤ) := by linarith
  by_cases hnn : 0 ≤ k_hi + 1 - k_lo
  · have hcast : (((k_hi + 1 - k_lo).toNat : ℕ) : ℝ) = ((k_hi + 1 - k_lo : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    rw [hcast, abs_le]
    have hdl : (N : ℝ) - (M : ℝ) ≤ (M : ℝ) * ((k_hi + 1 - k_lo : ℤ) : ℝ) := by exact_mod_cast hdiff_lb
    have hdu : (M : ℝ) * ((k_hi + 1 - k_lo : ℤ) : ℝ) ≤ (N : ℝ) + (M : ℝ) := by exact_mod_cast hdiff_ub
    constructor
    · rw [le_sub_iff_add_le, ← div_le_iff₀' hM_pos] at *
      have : ((N : ℝ) - (M : ℝ)) / (M : ℝ) = (N : ℝ) / (M : ℝ) - 1 := by field_simp [hM_pos.ne']
      linarith
    · have : ((N : ℝ) + (M : ℝ)) / (M : ℝ) = (N : ℝ) / (M : ℝ) + 1 := by field_simp [hM_pos.ne']
      have h1 : ((k_hi + 1 - k_lo : ℤ) : ℝ) ≤ ((N : ℝ) + (M : ℝ)) / (M : ℝ) :=
        (le_div_iff₀' hM_pos).mpr hdu
      linarith
  · push Not at hnn
    have h0 : (k_hi + 1 - k_lo).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
    rw [h0, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    have hN_le : (N : ℝ) ≤ (M : ℝ) := by
      have : (M : ℤ) * (k_hi + 1 - k_lo) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      have : (N : ℤ) ≤ (M : ℤ) := by linarith
      exact_mod_cast this
    exact (div_le_one hM_pos).mpr hN_le

/-- Trivial error bound for `rootCongCount par c d ⌊y⌋₊` against `(rho d / (2 d)) * y`:
bounded by `2 * rho d` for every `y ≥ 0` and `d ≥ 1` (no coprimality needed). -/
theorem abs_rootCongCount_sub_main_le {d : ℕ} (hd : 1 ≤ d) (par c : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    |rootCongCount par c d ⌊y⌋₊ - ((rho d : ℝ) / (2 * (d : ℝ))) * y| ≤ 2 * (rho d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  unfold rootCongCount
  have hmain : ((rho d : ℝ) / (2 * (d : ℝ))) * y =
      ∑ _ν ∈ roots d, (y / (2 * (d : ℝ))) := by
    rw [Finset.sum_const, card_roots, nsmul_eq_mul]; ring
  rw [hmain, ← Finset.sum_sub_distrib]
  calc |∑ ν ∈ roots d,
        ((((Finset.Icc (1 : ℤ) (⌊y⌋₊ : ℤ)).filter
            (fun a => ((2 * d : ℕ) : ℤ) ∣ (a - congResidue par c d ν))).card : ℝ) -
          y / (2 * (d : ℝ)))|
      ≤ ∑ ν ∈ roots d,
          |(((Finset.Icc (1 : ℤ) (⌊y⌋₊ : ℤ)).filter
              (fun a => ((2 * d : ℕ) : ℤ) ∣ (a - congResidue par c d ν))).card : ℝ) -
            y / (2 * (d : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ν ∈ roots d, (2 : ℝ) := by
        apply Finset.sum_le_sum; intro ν _
        have h1 := abs_card_Icc_cong_sub_le (M := 2 * d) (by omega) ⌊y⌋₊ (congResidue par c d ν)
        have hfl_le : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy
        have hfl_lt : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
        have h2 : |(⌊y⌋₊ : ℝ) / ((2 * d : ℕ) : ℝ) - y / (2 * (d : ℝ))| ≤ 1 := by
          have hcast : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by push_cast; ring
          rw [hcast, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (d : ℝ))]
          have hnum : |(⌊y⌋₊ : ℝ) - y| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          have hden : (1 : ℝ) ≤ 2 * (d : ℝ) := by
            have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            linarith
          exact (div_le_one (by positivity)).mpr (le_trans hnum hden)
        have htri := abs_add_le
          ((((Finset.Icc (1 : ℤ) (⌊y⌋₊ : ℤ)).filter
              (fun a => ((2 * d : ℕ) : ℤ) ∣ (a - congResidue par c d ν))).card : ℝ) -
            (⌊y⌋₊ : ℝ) / ((2 * d : ℕ) : ℝ))
          ((⌊y⌋₊ : ℝ) / ((2 * d : ℕ) : ℝ) - y / (2 * (d : ℝ)))
        have hrew : ((((Finset.Icc (1 : ℤ) (⌊y⌋₊ : ℤ)).filter
              (fun a => ((2 * d : ℕ) : ℤ) ∣ (a - congResidue par c d ν))).card : ℝ) -
            (⌊y⌋₊ : ℝ) / ((2 * d : ℕ) : ℝ)) +
            ((⌊y⌋₊ : ℝ) / ((2 * d : ℕ) : ℝ) - y / (2 * (d : ℝ))) =
          ((((Finset.Icc (1 : ℤ) (⌊y⌋₊ : ℤ)).filter
              (fun a => ((2 * d : ℕ) : ℤ) ∣ (a - congResidue par c d ν))).card : ℝ) -
            y / (2 * (d : ℝ))) := by ring
        rw [hrew] at htri
        linarith
    _ = 2 * (rho d : ℝ) := by
        rw [Finset.sum_const, card_roots, nsmul_eq_mul]; ring

/-! ### Section 2: Lipschitz Bound for `eExp`, Abel Summation, and Dyadic Pair Count -/

/-- Lipschitz bound `‖eExp θ₁ - eExp θ₂‖ ≤ 2 * π * |θ₁ - θ₂|`. -/
lemma norm_eExp_sub_le (θ₁ θ₂ : ℝ) :
    ‖eExp θ₁ - eExp θ₂‖ ≤ 2 * Real.pi * |θ₁ - θ₂| := by
  have h1 : eExp θ₁ - eExp θ₂ = eExp θ₂ * (eExp (θ₁ - θ₂) - 1) := by
    rw [mul_sub, mul_one, ← eExp_add]; congr 1; ring
  rw [h1, norm_mul, eExp_norm, one_mul]
  unfold eExp
  set t : ℝ := 2 * Real.pi * (θ₁ - θ₂)
  have hexp : 2 * ↑Real.pi * Complex.I * ↑(θ₁ - θ₂) = (t : ℂ) * Complex.I := by
    dsimp only [t]; push_cast; ring
  rw [hexp, Complex.exp_mul_I]
  have hnsq : ‖Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I - 1‖ ^ 2 =
      (Real.cos t - 1) ^ 2 + (Real.sin t) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hre : (Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I - 1).re = Real.cos t - 1 := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him : (Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I - 1).im = Real.sin t := by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    rw [Complex.normSq_apply, hre, him]; ring
  have htrig : (Real.cos t - 1) ^ 2 + (Real.sin t) ^ 2 = 4 * (Real.sin (t / 2)) ^ 2 := by
    have hsc : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    have hhalf : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h := Real.cos_two_mul' (t / 2)
      have ht2 : 2 * (t / 2) = t := by ring
      rw [ht2] at h
      have hsc2 := Real.cos_sq_add_sin_sq (t / 2)
      linarith
    nlinarith
  have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
  have hsq_le : ‖Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I - 1‖ ^ 2 ≤ |t| ^ 2 := by
    rw [hnsq, htrig]
    have h1 : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    have h2 : |t| ^ 2 = t ^ 2 := sq_abs t
    nlinarith
  have hle_t : ‖Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I - 1‖ ≤ |t| := by
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (abs_nonneg _)] at hsqrt
  calc ‖Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I - 1‖
      ≤ |t| := hle_t
    _ = 2 * Real.pi * |θ₁ - θ₂| := by
        dsimp only [t]
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

/-- Discrete Abel summation on `Finset.Icc 1 N`:
`∑_{n=1}^N f(n) g(n) = f(N) * S(N) - ∑_{n=1}^{N-1} (f(n+1) - f(n)) * S(n)`
where `S(m) = ∑_{k=1}^m g(k)`. -/
lemma sum_Icc_mul_eq_abel_complex (N : ℕ) (hN : 1 ≤ N) (f g : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 N, f n * g n) =
      f N * (∑ k ∈ Finset.Icc 1 N, g k) -
      ∑ n ∈ Finset.Icc 1 (N - 1), (f (n + 1) - f n) * (∑ k ∈ Finset.Icc 1 n, g k) := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      have hsplit2 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot2 : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
      have hsub_eq : m + 1 - 1 = m := by omega
      rw [hsplit, Finset.sum_insert hnot, ih hm1, Finset.sum_insert hnot, hsub_eq]
      have hsum_rhs : ∑ n ∈ Finset.Icc 1 m, (f (n + 1) - f n) * (∑ k ∈ Finset.Icc 1 n, g k) =
          (f (m + 1) - f m) * (∑ k ∈ Finset.Icc 1 m, g k) +
          ∑ n ∈ Finset.Icc 1 (m - 1), (f (n + 1) - f n) * (∑ k ∈ Finset.Icc 1 n, g k) := by
        conv_lhs => rw [hsplit2, Finset.sum_insert hnot2]
      rw [hsum_rhs]
      ring

/-- Norm bound from discrete Abel summation on `Finset.Icc 1 N`. -/
lemma norm_sum_Icc_mul_le_abel (N : ℕ) (f g : ℕ → ℂ) :
    ‖∑ n ∈ Finset.Icc 1 N, f n * g n‖ ≤
      (if 1 ≤ N then ‖f N‖ * ‖∑ k ∈ Finset.Icc 1 N, g k‖ else 0) +
      ∑ n ∈ Finset.Icc 1 (N - 1), ‖f (n + 1) - f n‖ * ‖∑ k ∈ Finset.Icc 1 n, g k‖ := by
  by_cases hN : 1 ≤ N
  · simp only [hN, ↓reduceIte]
    rw [sum_Icc_mul_eq_abel_complex N hN f g]
    calc ‖f N * (∑ k ∈ Finset.Icc 1 N, g k) -
          ∑ n ∈ Finset.Icc 1 (N - 1), (f (n + 1) - f n) * (∑ k ∈ Finset.Icc 1 n, g k)‖
        ≤ ‖f N * (∑ k ∈ Finset.Icc 1 N, g k)‖ +
          ‖∑ n ∈ Finset.Icc 1 (N - 1), (f (n + 1) - f n) * (∑ k ∈ Finset.Icc 1 n, g k)‖ :=
            norm_sub_le _ _
      _ ≤ ‖f N‖ * ‖∑ k ∈ Finset.Icc 1 N, g k‖ +
          ∑ n ∈ Finset.Icc 1 (N - 1), ‖(f (n + 1) - f n) * (∑ k ∈ Finset.Icc 1 n, g k)‖ := by
            rw [norm_mul]
            exact add_le_add le_rfl (norm_sum_le (Finset.Icc 1 (N - 1))
              (fun n => (f (n + 1) - f n) * ∑ k ∈ Finset.Icc 1 n, g k))
      _ = ‖f N‖ * ‖∑ k ∈ Finset.Icc 1 N, g k‖ +
          ∑ n ∈ Finset.Icc 1 (N - 1), ‖f (n + 1) - f n‖ * ‖∑ k ∈ Finset.Icc 1 n, g k‖ := by
            congr 1; apply Finset.sum_congr rfl; intro n _
            exact norm_mul (f (n + 1) - f n) (∑ k ∈ Finset.Icc 1 n, g k)
  · have hN0 : N = 0 := by omega
    subst hN0; simp

/-- For any odd squarefree `d`, `rho d ≤ d.divisors.card`. -/
lemma rho_le_card_divisors {d : ℕ} (hsq : Squarefree d) (_hodd : Odd d) :
    rho d ≤ d.divisors.card := by
  have hd0 : d ≠ 0 := hsq.ne_zero
  rw [rho_squarefree_eq_prod hsq, Nat.card_divisors hd0]
  refine Finset.prod_le_prod ?_
  intro p hp
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hge1 : 1 ≤ d.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp_pr hd0 (Nat.dvd_of_mem_primeFactors hp)
  have hle1 : d.factorization p ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ d.factorization p := by omega
    have hpp : p * p ∣ d := by
      have hpow : p ^ 2 ∣ d := (Nat.Prime.pow_dvd_iff_le_factorization hp_pr hd0).mpr h2
      simpa [sq] using hpow
    exact hp_pr.not_isUnit (hsq p hpp)
  have h2eq : d.factorization p + 1 = 2 := by omega
  rw [h2eq]
  exact rho_prime_le_two hp_pr

/-- Elementary upper bound `∑_{d ∈ S} rho d ≤ D * (log D + 1)` for any `S ⊆ (Icc 1 D).filter (Squarefree ∧ Odd)`. -/
lemma sum_rho_odd_sqf_le {D : ℕ} (hD : 1 ≤ D) {S : Finset ℕ}
    (hS : ∀ d ∈ S, d ∈ Finset.Icc 1 D ∧ Squarefree d ∧ Odd d) :
    (∑ d ∈ S, (rho d : ℝ)) ≤ (D : ℝ) * (Real.log (D : ℝ) + 1) := by
  have hle1 : (∑ d ∈ S, (rho d : ℝ)) ≤ ∑ d ∈ Finset.Icc 1 D, (d.divisors.card : ℝ) := by
    calc (∑ d ∈ S, (rho d : ℝ))
        ≤ ∑ d ∈ S, (d.divisors.card : ℝ) := by
            apply Finset.sum_le_sum; intro d hd
            exact_mod_cast rho_le_card_divisors (hS d hd).2.1 (hS d hd).2.2
      _ ≤ ∑ d ∈ Finset.Icc 1 D, (d.divisors.card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => (hS d hd).1) (fun _ _ _ => Nat.cast_nonneg _)
  have hdiv_sum : (∑ d ∈ Finset.Icc 1 D, (d.divisors.card : ℝ)) ≤ (D : ℝ) * (Real.log (D : ℝ) + 1) := by
    have hnat : ∑ d ∈ Finset.Icc 1 D, d.divisors.card = ∑ a ∈ Finset.Icc 1 D, D / a := by
      have hlhs : ∑ d ∈ Finset.Icc 1 D, d.divisors.card =
          ((Finset.Icc 1 D ×ˢ Finset.Icc 1 D).filter (fun p => p.2 ∣ p.1)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        apply Finset.sum_congr rfl; intro d hd
        simp only [Finset.mem_Icc] at hd
        rw [← Finset.card_filter]
        congr 1
        ext a
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨had, hd0⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos had (by omega), le_trans (Nat.le_of_dvd (by omega) had) hd.2⟩, had⟩
        · rintro ⟨_, had⟩
          exact ⟨had, by omega⟩
      have hrhs : ∑ a ∈ Finset.Icc 1 D, D / a =
          ((Finset.Icc 1 D ×ˢ Finset.Icc 1 D).filter (fun p => p.2 ∣ p.1)).card := by
        rw [Finset.card_filter, Finset.sum_product_right]
        apply Finset.sum_congr rfl; intro a ha
        simp only [Finset.mem_Icc] at ha
        rw [← Finset.card_filter]
        symm
        have hcard_rhs : (Finset.Icc 1 (D / a)).card = D / a := by simp
        rw [← hcard_rhs]
        refine Finset.card_bij (fun d _ => d / a) ?_ ?_ ?_
        · intro d hd
          simp only [Finset.mem_filter, Finset.mem_Icc] at hd
          rcases hd.2 with ⟨q, hq⟩
          have hdiv : d / a = q := by rw [hq, Nat.mul_div_cancel_left _ (by omega)]
          rw [hdiv]
          have hq1 : 1 ≤ q := by
            by_contra h
            have hq0 : q = 0 := by omega
            have hd0 : d = 0 := by rw [hq, hq0, mul_zero]
            omega
          have hqD : q ≤ D / a := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm, ← hq]; exact hd.1.2)
          exact Finset.mem_Icc.mpr ⟨hq1, hqD⟩
        · intro d₁ hd₁ d₂ hd₂ heq
          simp only [Finset.mem_filter] at hd₁ hd₂
          rcases hd₁.2 with ⟨q₁, hq₁⟩
          rcases hd₂.2 with ⟨q₂, hq₂⟩
          rw [hq₁, hq₂, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)] at heq
          rw [hq₁, hq₂, heq]
        · intro q hq
          simp only [Finset.mem_Icc] at hq
          refine ⟨a * q, ?_, Nat.mul_div_cancel_left _ (by omega)⟩
          simp only [Finset.mem_filter, Finset.mem_Icc]
          have hle : a * q ≤ D := by
            have := (Nat.le_div_iff_mul_le (by omega)).mp hq.2
            linarith
          exact ⟨⟨Nat.mul_pos (by omega) (by omega), hle⟩, ⟨q, rfl⟩⟩
      rw [hlhs, hrhs]
    calc (∑ d ∈ Finset.Icc 1 D, (d.divisors.card : ℝ))
        = ∑ a ∈ Finset.Icc 1 D, ((D / a : ℕ) : ℝ) := by exact_mod_cast hnat
      _ ≤ ∑ a ∈ Finset.Icc 1 D, (D : ℝ) / (a : ℝ) := by
            apply Finset.sum_le_sum; intro a ha
            simp only [Finset.mem_Icc] at ha
            exact Nat.cast_div_le
      _ = (D : ℝ) * ∑ a ∈ Finset.Icc 1 D, (1 : ℝ) / (a : ℝ) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
      _ ≤ (D : ℝ) * (Real.log (D : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (sum_Icc_one_div_le_log_add_one D hD) (Nat.cast_nonneg D)
  exact le_trans hle1 hdiv_sum

/-! ### Section 3: Reciprocity Farey Large Sieve Bound -/

/-- For each `(d, ν)` with `3 ≤ d`, `Odd d`, `ν ∈ roots d`, choose a reciprocity triple `(u, v, t)`. -/
noncomputable def recipTriple (d ν : ℕ) : ℤ × ℤ × ℤ :=
  if h : 3 ≤ d ∧ Odd d ∧ ν < d ∧ d ∣ ν ^ 2 + 1 then
    let u := Classical.choose (gaussian_reciprocity_of_root h.1 h.2.1 h.2.2.1 h.2.2.2)
    let h1 := Classical.choose_spec (gaussian_reciprocity_of_root h.1 h.2.1 h.2.2.1 h.2.2.2)
    let v := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let t := Classical.choose h2
    (u, v, t)
  else (0, 1, 0)

lemma recipTriple_spec {d ν : ℕ} (hd : 3 ≤ d) (hodd : Odd d) (hν : ν ∈ roots d) :
    let u := (recipTriple d ν).1
    let v := (recipTriple d ν).2.1
    let t := (recipTriple d ν).2.2
    u ^ 2 + v ^ 2 = (d : ℤ) ∧
    0 < v ∧
    |u| ≤ v ∧
    v * (ν : ℤ) = u + t * (d : ℤ) ∧
    Nat.Coprime u.natAbs v.natAbs ∧
    Nat.Coprime t.natAbs v.natAbs := by
  simp only [roots, Finset.mem_filter, Finset.mem_range] at hν
  have hcond : 3 ≤ d ∧ Odd d ∧ ν < d ∧ d ∣ ν ^ 2 + 1 :=
    ⟨hd, hodd, hν.1, Nat.dvd_of_mod_eq_zero hν.2⟩
  unfold recipTriple
  simp only [hcond]
  exact Classical.choose_spec
    (Classical.choose_spec
      (Classical.choose_spec (gaussian_reciprocity_of_root hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2)))

/-- Farey map `(d, ν) ↦ (q, r)` with `r / q ≡ -t / (2 v) (mod 1)`, `r < q`, `Coprime r q`,
and `q = 2 v` (if `t` odd) or `q = v` (if `t` even). -/
noncomputable def recipFarey (d ν : ℕ) : ℕ × ℕ :=
  let v := (recipTriple d ν).2.1
  let t := (recipTriple d ν).2.2
  if Odd t then
    (2 * v.natAbs, ((-t) % (2 * v)).toNat)
  else
    (v.natAbs, ((-(t / 2)) % v).toNat)

lemma recipFarey_props {D₁ d ν : ℕ} (hD₁ : 4 ≤ D₁) (hd_lo : D₁ < d) (hd_hi : d ≤ 2 * D₁)
    (hodd : Odd d) (hν : ν ∈ roots d) :
    let qr := recipFarey d ν
    let v := (recipTriple d ν).2.1
    let t := (recipTriple d ν).2.2
    1 ≤ qr.1 ∧
    qr.1 ≤ 2 * Nat.sqrt (2 * D₁) + 2 ∧
    qr.2 < qr.1 ∧
    Nat.Coprime qr.2 qr.1 ∧
    (∀ n : ℕ, eExp (-((n : ℝ) * ((t : ℝ) / (2 * (v : ℝ))))) =
      eExp ((n : ℝ) * ((qr.2 : ℝ) / (qr.1 : ℝ)))) := by
  have hspec := recipTriple_spec (by omega : 3 ≤ d) hodd hν
  set u := (recipTriple d ν).1
  set v := (recipTriple d ν).2.1
  set t := (recipTriple d ν).2.2
  rcases hspec with ⟨hsq, hv_pos, _, _, _, hcop_tv⟩
  have hv_cast : (v.natAbs : ℤ) = v := Int.natAbs_of_nonneg hv_pos.le
  have hv_castR : (v.natAbs : ℝ) = (v : ℝ) := by
    rw [← Int.cast_natCast, hv_cast]
  have hv_sq_le : v.natAbs ^ 2 ≤ 2 * D₁ := by
    have h1 : (v.natAbs : ℤ) ^ 2 ≤ (d : ℤ) := by
      rw [hv_cast]; nlinarith [sq_nonneg u]
    have h2 : v.natAbs ^ 2 ≤ d := by exact_mod_cast h1
    omega
  have hv_le_sqrt : v.natAbs ≤ Nat.sqrt (2 * D₁) := Nat.le_sqrt.mpr (by simpa [sq] using hv_sq_le)
  unfold recipFarey
  dsimp only
  split_ifs with ht_odd
  · -- Odd t: q = 2 * v.natAbs, r = ((-t) % (2 * v)).toNat
    set r : ℕ := ((-t) % (2 * v)).toNat
    have hr_nn : 0 ≤ (-t) % (2 * v) := Int.emod_nonneg _ (by omega)
    have hr_lt : (-t) % (2 * v) < 2 * v := Int.emod_lt_of_pos _ (by omega)
    have hr_cast : (r : ℤ) = (-t) % (2 * v) := Int.toNat_of_nonneg hr_nn
    have hr_lt_nat : r < 2 * v.natAbs := by
      have : (r : ℤ) < 2 * (v.natAbs : ℤ) := by rw [hr_cast, hv_cast]; exact hr_lt
      exact_mod_cast this
    refine ⟨by omega, by omega, hr_lt_nat, ?_, ?_⟩
    · -- Coprime r (2 * v.natAbs)
      rw [Nat.coprime_iff_gcd_eq_one]
      set g := Nat.gcd r (2 * v.natAbs)
      have hgr : (g : ℤ) ∣ (r : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
      have hg2v : (g : ℤ) ∣ 2 * v := by
        have h1 : (g : ℤ) ∣ ((2 * v.natAbs : ℕ) : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
        push_cast at h1; rwa [abs_of_pos hv_pos] at h1
      have hgt : (g : ℤ) ∣ t := by
        have hdiv := Int.emod_add_mul_ediv (-t) (2 * v)
        rw [← hr_cast] at hdiv
        have hneg_t : (g : ℤ) ∣ (-t) := by
          rw [← hdiv]
          exact dvd_add hgr (dvd_mul_of_dvd_left hg2v _)
        exact dvd_neg.mp hneg_t
      have hg_odd : Odd g := by
        by_contra hnot
        have h2g : (2 : ℤ) ∣ (g : ℤ) := Int.ofNat_dvd.mpr (Nat.not_odd_iff_even.mp hnot).two_dvd
        have h2t : (2 : ℤ) ∣ t := dvd_trans h2g hgt
        rcases h2t with ⟨m, hm⟩
        rcases ht_odd with ⟨k, hk⟩
        omega
      have hgv : g ∣ v.natAbs :=
        (Nat.coprime_two_left.mpr hg_odd).symm.dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _)
      have hgt_nat : g ∣ t.natAbs := Int.ofNat_dvd_left.mp hgt
      have hgdvd : g ∣ Nat.gcd t.natAbs v.natAbs := Nat.dvd_gcd hgt_nat hgv
      rw [Nat.coprime_iff_gcd_eq_one.mp hcop_tv] at hgdvd
      exact Nat.dvd_one.mp hgdvd
    · -- eExp identity
      intro n
      have hdiv := Int.emod_add_mul_ediv (-t) (2 * v)
      rw [← hr_cast] at hdiv
      set qz : ℤ := (-t) / (2 * v)
      have h2v_ne : (2 * (v : ℝ)) ≠ 0 := by positivity
      have hrat : ((r : ℝ) / ((2 * v.natAbs : ℕ) : ℝ)) =
          -((t : ℝ) / (2 * (v : ℝ))) - (qz : ℝ) := by
        have hcast : ((2 * v.natAbs : ℕ) : ℝ) = 2 * (v : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, hv_castR]
        rw [hcast]
        have hdivR : (r : ℝ) + 2 * (v : ℝ) * (qz : ℝ) = -(t : ℝ) := by exact_mod_cast hdiv
        field_simp [h2v_ne]
        linarith
      rw [hrat, mul_sub, sub_eq_add_neg, eExp_add]
      have hint : eExp (-((n : ℝ) * (qz : ℝ))) = 1 := by
        have : -((n : ℝ) * (qz : ℝ)) = ((-(n : ℤ) * qz : ℤ) : ℝ) := by push_cast; ring
        rw [this, eExp_int]
      rw [hint, mul_one]
      congr 1; ring
  · -- Even t: q = v.natAbs, r = (-(t / 2) % v).toNat
    have ht_even : Even t := Int.not_odd_iff_even.mp ht_odd
    rcases ht_even with ⟨t', ht'⟩
    have ht_div : t / 2 = t' := by omega
    set r : ℕ := ((-t') % v).toNat
    have hr_nn : 0 ≤ (-t') % v := Int.emod_nonneg _ (by omega)
    have hr_lt : (-t') % v < v := Int.emod_lt_of_pos _ hv_pos
    have hr_cast : (r : ℤ) = (-t') % v := Int.toNat_of_nonneg hr_nn
    have hr_lt_nat : r < v.natAbs := by
      have : (r : ℤ) < (v.natAbs : ℤ) := by rw [hr_cast, hv_cast]; exact hr_lt
      exact_mod_cast this
    rw [ht_div]
    refine ⟨by omega, by omega, hr_lt_nat, ?_, ?_⟩
    · -- Coprime r v.natAbs
      rw [Nat.coprime_iff_gcd_eq_one]
      set g := Nat.gcd r v.natAbs
      have hgr : (g : ℤ) ∣ (r : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
      have hgv : (g : ℤ) ∣ v := by
        have h1 : (g : ℤ) ∣ (v.natAbs : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
        rwa [hv_cast] at h1
      have hgt' : (g : ℤ) ∣ t' := by
        have hdiv := Int.emod_add_mul_ediv (-t') v
        rw [← hr_cast] at hdiv
        have hneg : (g : ℤ) ∣ (-t') := by
          rw [← hdiv]
          exact dvd_add hgr (dvd_mul_of_dvd_left hgv _)
        exact dvd_neg.mp hneg
      have hgt : (g : ℤ) ∣ t := by
        rw [ht']; exact dvd_add hgt' hgt'
      have hgt_nat : g ∣ t.natAbs := Int.ofNat_dvd_left.mp hgt
      have hgdvd : g ∣ Nat.gcd t.natAbs v.natAbs := Nat.dvd_gcd hgt_nat (Nat.gcd_dvd_right _ _)
      rw [Nat.coprime_iff_gcd_eq_one.mp hcop_tv] at hgdvd
      exact Nat.dvd_one.mp hgdvd
    · -- eExp identity
      intro n
      have hdiv := Int.emod_add_mul_ediv (-t') v
      rw [← hr_cast] at hdiv
      set qz : ℤ := (-t') / v
      have hv_ne : (v : ℝ) ≠ 0 := by positivity
      have hrat : ((r : ℝ) / (v.natAbs : ℝ)) =
          -((t : ℝ) / (2 * (v : ℝ))) - (qz : ℝ) := by
        have htR : (t : ℝ) = 2 * (t' : ℝ) := by
          have : t = 2 * t' := by omega
          exact_mod_cast this
        have hdivR : (r : ℝ) + (v : ℝ) * (qz : ℝ) = -(t' : ℝ) := by exact_mod_cast hdiv
        rw [hv_castR, htR]
        field_simp [hv_ne]
        linarith
      rw [hrat, mul_sub, sub_eq_add_neg, eExp_add]
      have hint : eExp (-((n : ℝ) * (qz : ℝ))) = 1 := by
        have : -((n : ℝ) * (qz : ℝ)) = ((-(n : ℤ) * qz : ℤ) : ℝ) := by push_cast; ring
        rw [this, eExp_int]
      rw [hint, mul_one]
      congr 1; ring

/-- Fiber size bound: within a fixed parity class of `t` (either `Odd t` or `¬ Odd t`),
at most 2 pairs `(d, ν) ∈ P` map to the same Farey fraction `(q, r)`. -/
lemma recipFarey_fiber_card_le_two {D₁ : ℕ} (hD₁ : 4 ≤ D₁) {S : Finset ℕ}
    (hS : ∀ d ∈ S, D₁ < d ∧ d ≤ 2 * D₁ ∧ Odd d) (parT : Bool) (qr : ℕ × ℕ) :
    ((S.sigma (fun d => roots d)).filter
      (fun p => decide (Odd (recipTriple p.1 p.2).2.2) = parT ∧ recipFarey p.1 p.2 = qr)).card ≤ 2 := by
  set F := (S.sigma (fun d => roots d)).filter
      (fun p => decide (Odd (recipTriple p.1 p.2).2.2) = parT ∧ recipFarey p.1 p.2 = qr)
  by_contra hgt
  push Not at hgt
  -- Extract 3 distinct elements p₁, p₂, p₃ ∈ F
  have h1 : ∃ p₁ ∈ F, True := by
    rcases Finset.card_pos.mp (by omega : 0 < F.card) with ⟨p₁, hp₁⟩
    exact ⟨p₁, hp₁, trivial⟩
  rcases h1 with ⟨p₁, hp₁, _⟩
  have hcard1 : 1 < (F.erase p₁).card := by rw [Finset.card_erase_of_mem hp₁]; omega
  rcases Finset.card_pos.mp (by omega : 0 < (F.erase p₁).card) with ⟨p₂, hp₂⟩
  have hcard2 : 0 < ((F.erase p₁).erase p₂).card := by rw [Finset.card_erase_of_mem hp₂]; omega
  rcases Finset.card_pos.mp hcard2 with ⟨p₃, hp₃⟩
  have hp₂_mem : p₂ ∈ F := Finset.mem_of_mem_erase hp₂
  have hp₂_ne : p₂ ≠ p₁ := Finset.ne_of_mem_erase hp₂
  have hp₃_mem : p₃ ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp₃)
  have hp₃_ne2 : p₃ ≠ p₂ := Finset.ne_of_mem_erase hp₃
  have hp₃_ne1 : p₃ ≠ p₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp₃)
  -- Helper: any two elements a, b ∈ F have same v and same t % v
  have hsame : ∀ a ∈ F, ∀ b ∈ F,
      (recipTriple a.1 a.2).2.1 = (recipTriple b.1 b.2).2.1 ∧
      (recipTriple a.1 a.2).2.2 % (recipTriple a.1 a.2).2.1 =
        (recipTriple b.1 b.2).2.2 % (recipTriple a.1 a.2).2.1 := by
    intro a ha b hb
    simp only [F, Finset.mem_filter, Finset.mem_sigma] at ha hb
    have hsa := recipTriple_spec (by have := (hS a.1 ha.1.1).1; omega) (hS a.1 ha.1.1).2.2 ha.1.2
    have hsb := recipTriple_spec (by have := (hS b.1 hb.1.1).1; omega) (hS b.1 hb.1.1).2.2 hb.1.2
    have hqr_eq : recipFarey a.1 a.2 = recipFarey b.1 b.2 := by rw [ha.2.2, hb.2.2]
    have hpar_eq : Odd (recipTriple a.1 a.2).2.2 ↔ Odd (recipTriple b.1 b.2).2.2 := by
      have h1 : decide (Odd (recipTriple a.1 a.2).2.2) = decide (Odd (recipTriple b.1 b.2).2.2) := by
        rw [ha.2.1, hb.2.1]
      simpa using h1
    set va := (recipTriple a.1 a.2).2.1
    set ta := (recipTriple a.1 a.2).2.2
    set vb := (recipTriple b.1 b.2).2.1
    set tb := (recipTriple b.1 b.2).2.2
    have hva_pos : 0 < va := hsa.2.1
    have hvb_pos : 0 < vb := hsb.2.1
    have hva_cast : (va.natAbs : ℤ) = va := Int.natAbs_of_nonneg hva_pos.le
    have hvb_cast : (vb.natAbs : ℤ) = vb := Int.natAbs_of_nonneg hvb_pos.le
    change (if Odd ta then (2 * va.natAbs, ((-ta) % (2 * va)).toNat)
      else (va.natAbs, ((-(ta / 2)) % va).toNat)) =
      (if Odd tb then (2 * vb.natAbs, ((-tb) % (2 * vb)).toNat)
      else (vb.natAbs, ((-(tb / 2)) % vb).toNat)) at hqr_eq
    by_cases hta : Odd ta
    · have htb : Odd tb := hpar_eq.mp hta
      simp only [hta, htb, ↓reduceIte, Prod.mk.injEq] at hqr_eq
      have hv_eq : va = vb := by
        have hnat : va.natAbs = vb.natAbs := by omega
        rw [← hva_cast, ← hvb_cast, hnat]
      refine ⟨hv_eq, ?_⟩
      have hmod2v : (-ta) % (2 * va) = (-tb) % (2 * va) := by
        rw [hv_eq] at hqr_eq ⊢
        have h1 : 0 ≤ (-ta) % (2 * vb) := Int.emod_nonneg _ (by omega)
        have h2 : 0 ≤ (-tb) % (2 * vb) := Int.emod_nonneg _ (by omega)
        have h3 : (((-ta) % (2 * vb)).toNat : ℤ) = (((-tb) % (2 * vb)).toNat : ℤ) := by
          exact_mod_cast hqr_eq.2
        rwa [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at h3
      have hdvd2v : (2 * va) ∣ (ta - tb) := by
        refine ⟨(-tb) / (2 * va) - (-ta) / (2 * va), ?_⟩
        have h1 := Int.emod_add_mul_ediv (-ta) (2 * va)
        have h2 := Int.emod_add_mul_ediv (-tb) (2 * va)
        linarith
      have hdvdv : va ∣ (ta - tb) := dvd_trans ⟨2, by ring⟩ hdvd2v
      rcases hdvdv with ⟨m, hm⟩
      have hta_eq : ta = tb + va * m := by linarith
      rw [hta_eq, Int.add_mul_emod_self_left]
    · have htb : ¬ Odd tb := fun h => hta (hpar_eq.mpr h)
      simp only [hta, htb, ↓reduceIte, Prod.mk.injEq] at hqr_eq
      have hv_eq : va = vb := by
        rw [← hva_cast, ← hvb_cast, hqr_eq.1]
      refine ⟨hv_eq, ?_⟩
      rcases Int.not_odd_iff_even.mp hta with ⟨ta', hta'⟩
      rcases Int.not_odd_iff_even.mp htb with ⟨tb', htb'⟩
      have hta_div : ta / 2 = ta' := by omega
      have htb_div : tb / 2 = tb' := by omega
      rw [hta_div, htb_div, ← hv_eq] at hqr_eq
      have hmodv : (-ta') % va = (-tb') % va := by
        have h1 : 0 ≤ (-ta') % va := Int.emod_nonneg _ (by omega)
        have h2 : 0 ≤ (-tb') % va := Int.emod_nonneg _ (by omega)
        have h3 : (((-ta') % va).toNat : ℤ) = (((-tb') % va).toNat : ℤ) := by
          exact_mod_cast hqr_eq.2
        rwa [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at h3
      have hdvdv' : va ∣ (ta' - tb') := by
        refine ⟨(-tb') / va - (-ta') / va, ?_⟩
        have h1 := Int.emod_add_mul_ediv (-ta') va
        have h2 := Int.emod_add_mul_ediv (-tb') va
        linarith
      have hdvdv : va ∣ (ta - tb) := by
        have : ta - tb = 2 * (ta' - tb') := by omega
        rw [this]; exact dvd_mul_of_dvd_right hdvdv' 2
      rcases hdvdv with ⟨m, hm⟩
      have hta_eq : ta = tb + va * m := by linarith
      rw [hta_eq, Int.add_mul_emod_self_left]
  -- Apply gaussian_reciprocity_fiber_eq to (p₁, p₂), (p₁, p₃), (p₂, p₃)
  have hrel : ∀ a ∈ F, ∀ b ∈ F, a ≠ b →
      (recipTriple b.1 b.2).1 = (recipTriple a.1 a.2).1 + (recipTriple a.1 a.2).2.1 ∨
      (recipTriple b.1 b.2).1 = (recipTriple a.1 a.2).1 - (recipTriple a.1 a.2).2.1 := by
    intro a ha b hb hne
    have ⟨hv_eq, ht_eq⟩ := hsame a ha b hb
    simp only [F, Finset.mem_filter, Finset.mem_sigma] at ha hb
    have hsa := recipTriple_spec (by have := (hS a.1 ha.1.1).1; omega) (hS a.1 ha.1.1).2.2 ha.1.2
    have hsb := recipTriple_spec (by have := (hS b.1 hb.1.1).1; omega) (hS b.1 hb.1.1).2.2 hb.1.2
    have hνa : a.2 < a.1 := (Finset.mem_range.mp (Finset.mem_filter.mp ha.1.2).1)
    have hνb : b.2 < b.1 := (Finset.mem_range.mp (Finset.mem_filter.mp hb.1.2).1)
    have hfib := gaussian_reciprocity_fiber_eq
      (by have := (hS a.1 ha.1.1).1; omega)
      (by have := (hS b.1 hb.1.1).1; omega)
      hνa hνb hsa.1 (by rw [hv_eq]; exact hsb.1) hsa.2.1 hsa.2.2.1
      (by rw [hv_eq]; exact hsb.2.2.1) hsa.2.2.2.1
      (by rw [hv_eq]; exact hsb.2.2.2.1) hsa.2.2.2.2.1
      (by rw [hv_eq]; exact hsb.2.2.2.2.1) ht_eq
    rcases hfib with ⟨_, hd_eq, hν_eq⟩ | hshift
    · exfalso; apply hne
      rcases a with ⟨d₁, ν₁⟩; rcases b with ⟨d₂, ν₂⟩
      dsimp only at hd_eq hν_eq
      subst hd_eq; subst hν_eq; rfl
    · exact hshift
  have h12 := hrel p₁ hp₁ p₂ hp₂_mem hp₂_ne.symm
  have h13 := hrel p₁ hp₁ p₃ hp₃_mem hp₃_ne1.symm
  have h23 := hrel p₂ hp₂_mem p₃ hp₃_mem hp₃_ne2.symm
  have hv12 := (hsame p₁ hp₁ p₂ hp₂_mem).1
  simp only [F, Finset.mem_filter, Finset.mem_sigma] at hp₁
  have hv_pos : 0 < (recipTriple p₁.1 p₁.2).2.1 :=
    (recipTriple_spec (by have := (hS p₁.1 hp₁.1.1).1; omega) (hS p₁.1 hp₁.1.1).2.2 hp₁.1.2).2.1
  -- h12, h13, h23 force u₃ - u₂ ∈ {±v}, while u₂ - u₁ ∈ {±v} and u₃ - u₁ ∈ {±v}, impossible for v > 0!
  rw [← hv12] at h23
  rcases h12 with h12 | h12 <;> rcases h13 with h13 | h13 <;> rcases h23 with h23 | h23 <;> omega

/-- Farey Large Sieve bound over reciprocity pairs `(d, ν) ∈ S.sigma roots`:
for any positive multiplier `C ≥ 1`, cutoff `B' : ℕ`, and parity `p_b : ℕ`,
`∑_{p ∈ P} ‖∑_{b ∈ Icc 1 B', b % 2 = p_b % 2} eExp (- C * b^2 * t_p / (2 * v_p))‖`
is bounded by `√(P.card) * √(4 * (4 * C * B'^2 + 4 * Q^2 + 4) * B')` where `Q = 2 * √(2 D₁) + 2`. -/
theorem sum_reciprocity_exp_le {D₁ : ℕ} (hD₁ : 4 ≤ D₁) {S : Finset ℕ}
    (hS : ∀ d ∈ S, D₁ < d ∧ d ≤ 2 * D₁ ∧ Odd d)
    {C : ℕ} (hC : 1 ≤ C) (B' p_b : ℕ) :
    (∑ p ∈ S.sigma (fun d => roots d),
      ‖∑ b ∈ (Finset.Icc 1 B').filter (fun b => b % 2 = p_b % 2),
        eExp (-(((C * b ^ 2 : ℕ) : ℝ) *
          (((recipTriple p.1 p.2).2.2 : ℝ) / (2 * ((recipTriple p.1 p.2).2.1 : ℝ)))))‖) ≤
      Real.sqrt ((S.sigma (fun d => roots d)).card : ℝ) *
        Real.sqrt (4 * (4 * ((C * B' ^ 2 : ℕ) : ℝ) +
          4 * ((2 * Nat.sqrt (2 * D₁) + 2 : ℕ) : ℝ) ^ 2 + 4) * (B' : ℝ)) := by
  set P := S.sigma (fun d => roots d)
  set Q : ℕ := 2 * Nat.sqrt (2 * D₁) + 2
  set N : ℕ := C * B' ^ 2
  set T : (Σ _ : ℕ, ℕ) → ℂ := fun p =>
    ∑ b ∈ (Finset.Icc 1 B').filter (fun b => b % 2 = p_b % 2),
      eExp (-(((C * b ^ 2 : ℕ) : ℝ) *
        (((recipTriple p.1 p.2).2.2 : ℝ) / (2 * ((recipTriple p.1 p.2).2.1 : ℝ)))))
  -- Step 1: Cauchy-Schwarz
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq P (fun _ => (1 : ℝ)) (fun p => ‖T p‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  -- Step 2: Define coefficient sequence a on Icc 1 N supported on {C * b^2 | b ∈ Icc 1 B', b % 2 = p_b % 2}
  set Bset := (Finset.Icc 1 B').filter (fun b => b % 2 = p_b % 2)
  set a : ℕ → ℂ := fun n => if ∃ b ∈ Bset, C * b ^ 2 = n then 1 else 0
  have hT_eq : ∀ p ∈ P, T p =
      ∑ n ∈ Finset.Icc (0 + 1) (0 + N),
        a n * eExp ((n : ℝ) * (((recipFarey p.1 p.2).2 : ℝ) / ((recipFarey p.1 p.2).1 : ℝ))) := by
    intro p hp
    simp only [P, Finset.mem_sigma] at hp
    have hprop := recipFarey_props hD₁ (hS p.1 hp.1).1 (hS p.1 hp.1).2.1 (hS p.1 hp.1).2.2 hp.2
    dsimp only [T]
    have h1 : (∑ b ∈ Bset, eExp (-(((C * b ^ 2 : ℕ) : ℝ) *
          (((recipTriple p.1 p.2).2.2 : ℝ) / (2 * ((recipTriple p.1 p.2).2.1 : ℝ)))))) =
        ∑ b ∈ Bset, eExp (((C * b ^ 2 : ℕ) : ℝ) *
          (((recipFarey p.1 p.2).2 : ℝ) / ((recipFarey p.1 p.2).1 : ℝ))) := by
      apply Finset.sum_congr rfl; intro b _
      exact hprop.2.2.2.2 (C * b ^ 2)
    rw [h1]
    have h2 : ∑ n ∈ Finset.Icc 1 N,
          a n * eExp ((n : ℝ) * (((recipFarey p.1 p.2).2 : ℝ) / ((recipFarey p.1 p.2).1 : ℝ))) =
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∃ b ∈ Bset, C * b ^ 2 = n),
          eExp ((n : ℝ) * (((recipFarey p.1 p.2).2 : ℝ) / ((recipFarey p.1 p.2).1 : ℝ))) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro n _
      dsimp only [a]; split_ifs <;> simp
    rw [zero_add, zero_add, h2]
    refine Finset.sum_bij (fun b _ => C * b ^ 2) ?_ ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hb_icc := (Finset.mem_filter.mp hb).1
      simp only [Finset.mem_Icc] at hb_icc
      refine ⟨⟨Nat.mul_pos (by omega) (by nlinarith), ?_⟩, ⟨b, hb, rfl⟩⟩
      exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left hb_icc.2 2)
    · intro b₁ hb₁ b₂ hb₂ heq
      have hsq : b₁ ^ 2 = b₂ ^ 2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < C) heq
      nlinarith
    · intro n hn
      simp only [Finset.mem_filter] at hn
      rcases hn.2 with ⟨b, hb, rfl⟩
      exact ⟨b, hb, rfl⟩
    · intro _ _; rfl
  -- Step 3: Bound ∑_{p ∈ P} ‖T p‖^2 via 2-to-1 fiber bound in each parity of t + additive_large_sieve_farey
  set Fsum : ℝ :=
    ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      ‖∑ n ∈ Finset.Icc (0 + 1) (0 + N), a n * eExp ((n : ℝ) * ((r : ℝ) / (q : ℝ)))‖ ^ 2
  have hpar_le : ∀ parT : Bool,
      (∑ p ∈ P.filter (fun p => decide (Odd (recipTriple p.1 p.2).2.2) = parT), ‖T p‖ ^ 2) ≤
        2 * Fsum := by
    intro parT
    set Ppar := P.filter (fun p => decide (Odd (recipTriple p.1 p.2).2.2) = parT)
    set FareySet : Finset (ℕ × ℕ) :=
      (Finset.Icc 1 Q).sigma (fun q => (Finset.range q).filter (fun r => Nat.Coprime r q)) |>.image
        (fun x => (x.1, x.2))
    have hmaps : ∀ p ∈ Ppar, recipFarey p.1 p.2 ∈ FareySet := by
      intro p hp
      simp only [Ppar, P, Finset.mem_filter, Finset.mem_sigma] at hp
      have hprop := recipFarey_props hD₁ (hS p.1 hp.1.1).1 (hS p.1 hp.1.1).2.1 (hS p.1 hp.1.1).2.2 hp.1.2
      simp only [FareySet, Finset.mem_image, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
        Finset.mem_range]
      exact ⟨⟨(recipFarey p.1 p.2).1, (recipFarey p.1 p.2).2⟩,
        ⟨⟨hprop.1, hprop.2.1⟩, ⟨hprop.2.2.1, hprop.2.2.2.1⟩⟩, rfl⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib_le : ∀ qr ∈ FareySet,
        (∑ p ∈ Ppar.filter (fun p => recipFarey p.1 p.2 = qr), ‖T p‖ ^ 2) ≤
          2 * ‖∑ n ∈ Finset.Icc (0 + 1) (0 + N), a n * eExp ((n : ℝ) * ((qr.2 : ℝ) / (qr.1 : ℝ)))‖ ^ 2 := by
      intro qr _
      have heq_norm : ∀ p ∈ Ppar.filter (fun p => recipFarey p.1 p.2 = qr),
          ‖T p‖ ^ 2 = ‖∑ n ∈ Finset.Icc (0 + 1) (0 + N), a n * eExp ((n : ℝ) * ((qr.2 : ℝ) / (qr.1 : ℝ)))‖ ^ 2 := by
        intro p hp
        simp only [Finset.mem_filter] at hp
        rw [hT_eq p (Finset.mem_filter.mp hp.1).1, hp.2]
      rw [Finset.sum_congr rfl heq_norm, Finset.sum_const, nsmul_eq_mul]
      have hcard_le : (Ppar.filter (fun p => recipFarey p.1 p.2 = qr)).card ≤ 2 := by
        have hrew : Ppar.filter (fun p => recipFarey p.1 p.2 = qr) =
            P.filter (fun p => decide (Odd (recipTriple p.1 p.2).2.2) = parT ∧ recipFarey p.1 p.2 = qr) := by
          ext p; simp only [Ppar, Finset.mem_filter]; tauto
        rw [hrew]
        exact recipFarey_fiber_card_le_two hD₁ hS parT qr
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (sq_nonneg _)
    calc ∑ qr ∈ FareySet, ∑ p ∈ Ppar.filter (fun p => recipFarey p.1 p.2 = qr), ‖T p‖ ^ 2
        ≤ ∑ qr ∈ FareySet,
            2 * ‖∑ n ∈ Finset.Icc (0 + 1) (0 + N), a n * eExp ((n : ℝ) * ((qr.2 : ℝ) / (qr.1 : ℝ)))‖ ^ 2 :=
            Finset.sum_le_sum hfib_le
      _ = 2 * ∑ qr ∈ FareySet,
            ‖∑ n ∈ Finset.Icc (0 + 1) (0 + N), a n * eExp ((n : ℝ) * ((qr.2 : ℝ) / (qr.1 : ℝ)))‖ ^ 2 := by
            rw [Finset.mul_sum]
      _ = 2 * Fsum := by
            congr 1
            dsimp only [FareySet, Fsum]
            rw [Finset.sum_image (by intro x _ y _ h; cases x; cases y; simp at h; rcases h with ⟨rfl, rfl⟩; rfl)]
            rw [Finset.sum_sigma]
  have hsum_sq : (∑ p ∈ P, ‖T p‖ ^ 2) ≤ 4 * Fsum := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not P
      (fun p => decide (Odd (recipTriple p.1 p.2).2.2) = true) (fun p => ‖T p‖ ^ 2)).symm
    have hfalse : P.filter (fun p => ¬ decide (Odd (recipTriple p.1 p.2).2.2) = true) =
        P.filter (fun p => decide (Odd (recipTriple p.1 p.2).2.2) = false) := by
      ext p; simp only [Finset.mem_filter]; cases decide (Odd (recipTriple p.1 p.2).2.2) <;> simp
    rw [hfalse] at hsplit
    linarith [hpar_le true, hpar_le false]
  -- Step 4: Apply additive_large_sieve_farey and bound ∑ ‖a n‖^2 ≤ B'
  have hls := additive_large_sieve_farey (Q := Q) (by omega) 0 N a
  have ha_l2 : (∑ n ∈ Finset.Icc (0 + 1) (0 + N), ‖a n‖ ^ 2) ≤ (B' : ℝ) := by
    have h1 : (∑ n ∈ Finset.Icc (0 + 1) (0 + N), ‖a n‖ ^ 2) =
        (((Finset.Icc 1 N).filter (fun n => ∃ b ∈ Bset, C * b ^ 2 = n)).card : ℝ) := by
      rw [zero_add, zero_add, Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro n _
      dsimp only [a]; split_ifs <;> simp
    rw [h1]
    have hcard_le : ((Finset.Icc 1 N).filter (fun n => ∃ b ∈ Bset, C * b ^ 2 = n)).card ≤ B' := by
      have hsub : (Finset.Icc 1 N).filter (fun n => ∃ b ∈ Bset, C * b ^ 2 = n) ⊆
          Bset.image (fun b => C * b ^ 2) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_image] at hn ⊢
        exact hn.2
      calc ((Finset.Icc 1 N).filter (fun n => ∃ b ∈ Bset, C * b ^ 2 = n)).card
          ≤ (Bset.image (fun b => C * b ^ 2)).card := Finset.card_le_card hsub
        _ ≤ Bset.card := Finset.card_image_le
        _ ≤ (Finset.Icc 1 B').card := Finset.card_filter_le _ _
        _ = B' := by simp
    exact_mod_cast hcard_le
  have hFsum_le : Fsum ≤ (4 * (N : ℝ) + 4 * (Q : ℝ) ^ 2 + 4) * (B' : ℝ) :=
    le_trans hls (mul_le_mul_of_nonneg_left ha_l2 (by positivity))
  have hsq_final : (∑ p ∈ P, ‖T p‖) ^ 2 ≤
      (P.card : ℝ) * (4 * (4 * (N : ℝ) + 4 * (Q : ℝ) ^ 2 + 4) * (B' : ℝ)) := by
    have h1 : (∑ p ∈ P, ‖T p‖ ^ 2) ≤ 4 * (4 * (N : ℝ) + 4 * (Q : ℝ) ^ 2 + 4) * (B' : ℝ) := by
      linarith
    exact le_trans hcs (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.le_sqrt_of_sq_le hsq_final

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
