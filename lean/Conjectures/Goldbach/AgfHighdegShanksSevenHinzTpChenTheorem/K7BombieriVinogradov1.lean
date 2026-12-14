import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart1
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart6
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7Primary

/-!
# Bombieri-Vinogradov on `boxW w` in `𝓞 K7`, Part 1: Divisor Bounds and Vaughan Identity

This module establishes:
1. Elementary coprimality, congruence-inversion, and unit-invariance lemmas on `𝓞 K7`.
2. Arbitrary-exponent divisor bound `kTau_le_rpow` (`kTau z ≤ C_ε * (nrm z)^ε` for all `ε > 0`).
3. Partial-summation bounds `sum_inv_sqrt_nrm_le` (`∑_{m ≤ X} 1 / √(nrm m) ≤ 3 * kBallConst * √X`)
   and `sum_inv_rpow_two_thirds_le` (`∑_{m ≤ X} 1 / (nrm m)^(2/3) ≤ 3 * kBallConst * X^(1/3)`).
4. Primary-divisor bridge (`kDivisors_eq_image_idealRep`, `sum_kDivisors_wt`) and
   pointwise Vaughan identity `shanks_vaughan_identity` on `𝓞 K7` in unit-free primary-divisor
   convolution form `z = m * kDiv z m`.
-/

open NumberField Finset CMGold
open scoped BigOperators Classical

noncomputable section

namespace Shanks7

/-! ### Part 1: Elementary arithmetic, coprimality, and congruence helpers -/

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hft : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hgt : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hgt hft (hfa.trans hga)

private lemma finset_prod_rpow_of_nonneg {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ) (r : ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma kMu_abs_le_one (z : 𝓞 K7) : |(kMu z : ℝ)| ≤ 1 := by
  unfold kMu
  split_ifs <;> simp [abs_pow]

lemma kMu_coprime_indicator_real {m r : 𝓞 K7} (hm : m ≠ 0) (hr : r ≠ 0) :
    (if IsCoprime m r then (1 : ℝ) else 0) =
      ∑ g ∈ kDivisors r, if g ∣ m then (kMu g : ℝ) else 0 := by
  have h := congrArg Complex.re (kMu_coprime_indicator hm hr)
  have hL : (if IsCoprime m r then (1 : ℂ) else 0).re =
      if IsCoprime m r then (1 : ℝ) else 0 := by
    split_ifs <;> simp
  have hR : (∑ g ∈ kDivisors r, if g ∣ m then (kMu g : ℂ) else 0).re =
      ∑ g ∈ kDivisors r, if g ∣ m then (kMu g : ℝ) else 0 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs <;> simp
  rw [hL, hR] at h
  exact h

lemma isCoprime_unit_mul_left_iff_k {u x d : 𝓞 K7} (hu : IsUnit u) :
    IsCoprime (u * x) d ↔ IsCoprime x d := by
  constructor
  · intro h; exact h.of_mul_left_right
  · intro h
    rcases hu with ⟨u', rfl⟩
    have hu_cop : IsCoprime (u' : 𝓞 K7) d :=
      ⟨((u'⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7), 0, by simp⟩
    exact hu_cop.mul_left h

lemma isCoprime_primary_left_iff {x d : 𝓞 K7} :
    IsCoprime (primary x) d ↔ IsCoprime x d := by
  rw [← primaryUnit_mul x, isCoprime_unit_mul_left_iff_k (primaryUnit_isUnit x)]

/-- If `IsCoprime w d` and `¬ IsCoprime m d`, no multiple `m * y` can be congruent to `w` mod `d`. -/
lemma not_dvd_sub_of_not_isCoprime {w m d y : 𝓞 K7}
    (hcop_wd : IsCoprime w d) (hnot : ¬ IsCoprime m d) :
    ¬ d ∣ m * y - w := by
  intro hdvd
  apply hnot
  set g := IsBezout.gcd m d
  have hgm : g ∣ m := IsBezout.gcd_dvd_left m d
  have hgd : g ∣ d := IsBezout.gcd_dvd_right m d
  have hg_my : g ∣ m * y := hgm.mul_right y
  have hg_sub : g ∣ m * y - w := hgd.trans hdvd
  have hgw : g ∣ w := by
    have h := dvd_sub hg_my hg_sub
    simpa only [sub_sub_cancel] using h
  rcases hcop_wd with ⟨a, b, hab⟩
  have hg1 : g ∣ 1 := by
    rw [← hab]
    exact dvd_add (hgw.mul_left a) (hgd.mul_left b)
  rcases isUnit_of_dvd_one hg1 with ⟨u, hu⟩
  obtain ⟨p, q, hpq⟩ : ∃ p q, p * m + q * d = g := IsBezout.gcd_eq_sum m d
  refine ⟨((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * p, ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * q, ?_⟩
  calc ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * p * m + ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * q * d
      = ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * (p * m + q * d) := by ring
    _ = ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * (u : 𝓞 K7) := by rw [hpq, ← hu]
    _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

/-- Multiplicative congruence inversion modulo `d`: when `IsCoprime m d`, `d ∣ m * y - w`
is equivalent to `d ∣ y - r0` for a residue `r0 : 𝓞 K7`. -/
lemma exists_cong_inv_of_isCoprime {m d : 𝓞 K7} (hcop : IsCoprime m d) (w : 𝓞 K7) :
    ∃ r0 : 𝓞 K7, ∀ y : 𝓞 K7, d ∣ m * y - w ↔ d ∣ y - r0 := by
  rcases hcop with ⟨a, b, hab⟩
  refine ⟨a * w, fun y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hid : y - a * w = a * (m * y - w) + d * (b * y) := by
      calc y - a * w = (a * m + b * d) * y - a * w := by rw [hab, one_mul]
        _ = a * (m * y - w) + d * (b * y) := by ring
    rw [hid]
    exact dvd_add (h.mul_left a) (dvd_mul_right d (b * y))
  · have hid : m * y - w = m * (y - a * w) - d * (b * w) := by
      calc m * y - w = m * y - (a * m + b * d) * w := by rw [hab, one_mul]
        _ = m * (y - a * w) - d * (b * w) := by ring
    rw [hid]
    exact dvd_sub (h.mul_left m) (dvd_mul_right d (b * w))

lemma card_dvd_kPrimaryBall_le {Q : ℕ} {x : 𝓞 K7} (hx : x ≠ 0) :
    ((kPrimaryBall Q).filter (fun d => d ∣ x)).card ≤ kTau x := by
  unfold kTau
  refine Finset.card_le_card fun d hd => ?_
  rcases Finset.mem_filter.1 hd with ⟨hdB, hdx⟩
  exact mem_kDivisors.2 ⟨hx, (mem_kPrimaryBall.1 hdB).1, hdx⟩

/-! ### Part 2: Arbitrary-exponent divisor bound `kTau_le_rpow` -/

/-- For every `ε > 0`, there exists `C ≥ 1` such that `kTau z ≤ C * (nrm z)^ε` for all `z ≠ 0`. -/
lemma kTau_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : 𝓞 K7, z ≠ 0 →
      (kTau z : ℝ) ≤ C * (CMGold.nrm z : ℝ) ^ ε := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let c0 : ℝ := min 1 (ε * Real.log (2 : ℝ))
  have hc0_pos : 0 < c0 := lt_min zero_lt_one (mul_pos hε hlog2)
  have hc0_le1 : c0 ≤ 1 := min_le_left _ _
  have hc0_le_eps : c0 ≤ ε * Real.log (2 : ℝ) := min_le_right _ _
  let M : ℝ := 1 / c0
  have hM_ge1 : 1 ≤ M := by
    dsimp [M]
    rwa [le_div_iff₀ hc0_pos, one_mul]
  let N_cut : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  let Psmall : Finset (𝓞 K7) := kPrimaryPrimes N_cut
  let C : ℝ := M ^ Psmall.card
  have hC_ge1 : 1 ≤ C := one_le_pow₀ hM_ge1
  refine ⟨C, hC_ge1, fun z hz => ?_⟩
  have h2pow : ∀ v : ℕ, (v + 1 : ℝ) ≤ (2 : ℝ) ^ v := by
    intro v
    induction v with
    | zero => norm_num
    | succ k ih =>
      push_cast
      rw [pow_succ]
      have hk1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      linarith only [ih, hk1]
  have hsmall_v : ∀ v : ℕ, (v + 1 : ℝ) ≤ M * ((2 : ℝ) ^ ε) ^ v := by
    intro v
    have hexp_eq : ((2 : ℝ) ^ ε) ^ v = Real.exp ((v : ℝ) * (ε * Real.log (2 : ℝ))) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ε) v, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [hexp_eq]
    have hlin : c0 * (v + 1 : ℝ) ≤ 1 + (v : ℝ) * (ε * Real.log (2 : ℝ)) := by
      have hv_nn : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
      have hmv : c0 * (v : ℝ) ≤ (v : ℝ) * (ε * Real.log (2 : ℝ)) := by
        nlinarith [hc0_le_eps, hv_nn]
      linarith only [hc0_le1, hmv]
    have hexp_ge : 1 + (v : ℝ) * (ε * Real.log (2 : ℝ)) ≤
        Real.exp ((v : ℝ) * (ε * Real.log (2 : ℝ))) := by
      linarith [Real.add_one_le_exp ((v : ℝ) * (ε * Real.log (2 : ℝ)))]
    have hle : c0 * (v + 1 : ℝ) ≤ Real.exp ((v : ℝ) * (ε * Real.log (2 : ℝ))) :=
      hlin.trans hexp_ge
    dsimp [M]
    rw [one_div_mul_eq_div, le_div_iff₀ hc0_pos, mul_comm]
    exact hle
  have hfac : ∀ p ∈ kPrimeFactors z,
      ((kVal z p + 1 : ℕ) : ℝ) ≤
        (if p ∈ Psmall then M else 1) * ((CMGold.nrm p ^ kVal z p : ℕ) : ℝ) ^ ε := by
    intro p hp
    have hpp := (mem_kPrimeFactors.1 hp).2.1
    have hp2 : 2 ≤ CMGold.nrm p := nrm_prime_ge_two hpp.2
    have hnp_nn : (0 : ℝ) ≤ (CMGold.nrm p : ℝ) := Nat.cast_nonneg _
    have hrpow_eq : ((CMGold.nrm p ^ kVal z p : ℕ) : ℝ) ^ ε =
        ((CMGold.nrm p : ℝ) ^ ε) ^ (kVal z p) := by
      push_cast
      rw [← Real.rpow_natCast (CMGold.nrm p : ℝ) (kVal z p),
        ← Real.rpow_mul hnp_nn, ← Real.rpow_natCast ((CMGold.nrm p : ℝ) ^ ε) (kVal z p),
        ← Real.rpow_mul hnp_nn, mul_comm]
    rw [hrpow_eq]
    by_cases hps : p ∈ Psmall
    · rw [ite_eq_left hps]
      have hge2 : (2 : ℝ) ^ ε ≤ (CMGold.nrm p : ℝ) ^ ε :=
        Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp2) hε.le
      calc ((kVal z p + 1 : ℕ) : ℝ)
          = (kVal z p : ℝ) + 1 := by push_cast; ring
        _ ≤ M * ((2 : ℝ) ^ ε) ^ (kVal z p) := hsmall_v (kVal z p)
        _ ≤ M * ((CMGold.nrm p : ℝ) ^ ε) ^ (kVal z p) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hge2 _)
              (zero_le_one.trans hM_ge1)
    · rw [ite_eq_right hps, one_mul]
      have hgt : N_cut < CMGold.nrm p := by
        by_contra hle
        push Not at hle
        exact hps (mem_kPrimaryPrimes.2 ⟨hpp, hle⟩)
      have hnp_ge : (2 : ℝ) ^ (1 / ε) ≤ (CMGold.nrm p : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hgt.le)
      have hge2 : (2 : ℝ) ≤ (CMGold.nrm p : ℝ) ^ ε := by
        have h2eq : (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hε.ne',
            Real.rpow_one]
        rw [h2eq]
        exact Real.rpow_le_rpow (by positivity) hnp_ge hε.le
      calc ((kVal z p + 1 : ℕ) : ℝ)
          = (kVal z p : ℝ) + 1 := by push_cast; ring
        _ ≤ (2 : ℝ) ^ (kVal z p) := h2pow (kVal z p)
        _ ≤ ((CMGold.nrm p : ℝ) ^ ε) ^ (kVal z p) :=
            pow_le_pow_left₀ (by norm_num) hge2 _
  have hprod_le : (kTau z : ℝ) ≤
      (∏ p ∈ kPrimeFactors z, (if p ∈ Psmall then M else 1)) *
        (∏ p ∈ kPrimeFactors z, ((CMGold.nrm p ^ kVal z p : ℕ) : ℝ) ^ ε) := by
    rw [kTau_eq_prod_kPrimeFactors hz, Nat.cast_prod, ← Finset.prod_mul_distrib]
    exact finset_prod_le_prod_of_nonneg _ _ _ (fun _ _ => by positivity) hfac
  have hconst_le : ∏ p ∈ kPrimeFactors z, (if p ∈ Psmall then M else 1) ≤ C := by
    rw [← Finset.prod_filter]
    have hcard : ((kPrimeFactors z).filter (fun p => p ∈ Psmall)).card ≤ Psmall.card :=
      Finset.card_le_card fun p hp => (Finset.mem_filter.1 hp).2
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ hM_ge1 hcard
  have hrpow_prod :
      ∏ p ∈ kPrimeFactors z, ((CMGold.nrm p ^ kVal z p : ℕ) : ℝ) ^ ε =
        (CMGold.nrm z : ℝ) ^ ε := by
    rw [← finset_prod_rpow_of_nonneg _ _ _ (fun _ _ => Nat.cast_nonneg _),
      ← Nat.cast_prod, ← nrm_eq_prod_kPrimeFactors hz]
  rw [hrpow_prod] at hprod_le
  exact hprod_le.trans (mul_le_mul_of_nonneg_right hconst_le (by positivity))

/-! ### Part 3: Partial-summation bounds over `kPrimaryBall X` -/

private lemma kPrimaryBall_zero : kPrimaryBall 0 = ∅ := by
  ext m
  simp only [mem_kPrimaryBall, Finset.notMem_empty, iff_false, not_and]
  intro hm h0
  have hpos : 0 < CMGold.nrm m := (nrm_pos_iff m).2 (isPrimary_ne_zero hm)
  omega

private lemma sum_kPrimaryBall_nrm_eq_abel (X : ℕ) (hX : 1 ≤ X) (φ : ℕ → ℝ) :
    ∑ m ∈ kPrimaryBall X, φ (CMGold.nrm m) =
      ((kPrimaryBall X).card : ℝ) * φ X +
        ∑ n ∈ Finset.Ico 1 X, ((kPrimaryBall n).card : ℝ) * (φ n - φ (n + 1)) := by
  let S : ℕ → ℝ := fun n => ((kPrimaryBall n).card : ℝ)
  have hS0 : S 0 = 0 := by dsimp [S]; rw [kPrimaryBall_zero]; simp
  have habel : ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, (S n - S (n - 1)) * φ n =
        S N * φ N + ∑ n ∈ Finset.Ico 1 N, S n * (φ n - φ (n + 1)) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      simp [hS0]
    | succ k _hk ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIco : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, hIco, Finset.sum_insert (by simp)]
      simp only [Nat.add_sub_cancel]
      ring
  have hfib : ∑ m ∈ kPrimaryBall X, φ (CMGold.nrm m) =
      ∑ n ∈ Finset.Icc 1 X, (S n - S (n - 1)) * φ n := by
    have h1 : ∑ m ∈ kPrimaryBall X, φ (CMGold.nrm m) =
        ∑ n ∈ Finset.Icc 1 X,
          ∑ m ∈ (kPrimaryBall X).filter (fun m => CMGold.nrm m = n), φ (CMGold.nrm m) := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun m hm => ?_) _
      rcases mem_kPrimaryBall.1 hm with ⟨hpm, hmX⟩
      exact Finset.mem_Icc.2 ⟨(nrm_pos_iff m).2 (isPrimary_ne_zero hpm), hmX⟩
    rw [h1]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hnX : n ≤ X := (Finset.mem_Icc.1 hn).2
    have hsub : kPrimaryBall (n - 1) ⊆ kPrimaryBall n := fun m hm =>
      mem_kPrimaryBall.2 ⟨(mem_kPrimaryBall.1 hm).1, (mem_kPrimaryBall.1 hm).2.trans (Nat.sub_le n 1)⟩
    have hsdiff : (kPrimaryBall X).filter (fun m => CMGold.nrm m = n) =
        kPrimaryBall n \ kPrimaryBall (n - 1) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_sdiff, mem_kPrimaryBall]
      constructor
      · rintro ⟨⟨hpm, _⟩, heq⟩; exact ⟨⟨hpm, heq.le⟩, fun h => by have := h.2; omega⟩
      · rintro ⟨⟨hpm, hle⟩, hnot⟩
        refine ⟨⟨hpm, hle.trans hnX⟩, ?_⟩
        by_contra hne
        exact hnot ⟨hpm, by omega⟩
    have hcongr : ∑ m ∈ (kPrimaryBall X).filter (fun m => CMGold.nrm m = n), φ (CMGold.nrm m) =
        ∑ _m ∈ (kPrimaryBall X).filter (fun m => CMGold.nrm m = n), φ n :=
      Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.1 hm).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hsdiff, Finset.card_sdiff_of_subset hsub,
      Nat.cast_sub (Finset.card_le_card hsub)]
  rw [hfib, habel X hX]

private lemma sum_Ico_telescoping (f : ℕ → ℝ) {X : ℕ} (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Ico 1 X, (f (n + 1) - f n) = f X - f 1 := by
  induction X, hX using Nat.le_induction with
  | base => simp
  | succ k _hk ih =>
    have hIco : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), ih]
    ring

/-- Partial-summation bound `∑_{m ∈ kPrimaryBall X} 1 / √(nrm m) ≤ 3 * kBallConst * √X`. -/
lemma sum_inv_sqrt_nrm_le (X : ℕ) :
    ∑ m ∈ kPrimaryBall X, (1 : ℝ) / Real.sqrt (CMGold.nrm m : ℝ) ≤
      3 * kBallConst * Real.sqrt (X : ℝ) := by
  have hkb := kBallConst_pos.le
  by_cases hX0 : X = 0
  · subst hX0; rw [kPrimaryBall_zero]; simp
  have hX : 1 ≤ X := Nat.one_le_iff_ne_zero.2 hX0
  rw [sum_kPrimaryBall_nrm_eq_abel X hX (fun n => (1 : ℝ) / Real.sqrt (n : ℝ))]
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hhead : ((kPrimaryBall X).card : ℝ) * ((1 : ℝ) / Real.sqrt (X : ℝ)) ≤
      kBallConst * Real.sqrt (X : ℝ) := by
    calc ((kPrimaryBall X).card : ℝ) * ((1 : ℝ) / Real.sqrt (X : ℝ))
        ≤ (kBallConst * (X : ℝ)) * ((1 : ℝ) / Real.sqrt (X : ℝ)) :=
          mul_le_mul_of_nonneg_right (card_kPrimaryBall_le X) (by positivity)
      _ = kBallConst * ((Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) / Real.sqrt (X : ℝ)) := by
          rw [Real.mul_self_sqrt hX_pos.le]; ring
      _ = kBallConst * Real.sqrt (X : ℝ) := by
          rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.2 hX_pos).ne']
  have hstep : ∀ n ∈ Finset.Ico 1 X,
      ((kPrimaryBall n).card : ℝ) *
        ((1 : ℝ) / Real.sqrt (n : ℝ) - (1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤
        2 * kBallConst * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Ico.1 hn).1
    set a := Real.sqrt (n : ℝ)
    set b := Real.sqrt ((n + 1 : ℕ) : ℝ)
    have ha_pos : 0 < a := Real.sqrt_pos.2 (by exact_mod_cast hn1)
    have hb_pos : 0 < b := Real.sqrt_pos.2 (by exact_mod_cast (Nat.succ_pos n))
    have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
    have hdiff_nn : 0 ≤ (1 : ℝ) / a - (1 : ℝ) / b :=
      sub_nonneg.2 (one_div_le_one_div_of_le ha_pos hab)
    have ha_sq : a * a = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
    have halg : (n : ℝ) * ((1 : ℝ) / a - (1 : ℝ) / b) ≤ 2 * (b - a) := by
      have hid : (n : ℝ) * ((1 : ℝ) / a - (1 : ℝ) / b) = (a / b) * (b - a) := by
        rw [← ha_sq]; field_simp [ha_pos.ne', hb_pos.ne']
      rw [hid]
      have hdiv_le : a / b ≤ 2 := by
        rw [div_le_iff₀ hb_pos]; linarith only [hab, hb_pos]
      exact mul_le_mul_of_nonneg_right hdiv_le (sub_nonneg.2 hab)
    calc ((kPrimaryBall n).card : ℝ) * ((1 : ℝ) / a - (1 : ℝ) / b)
        ≤ (kBallConst * (n : ℝ)) * ((1 : ℝ) / a - (1 : ℝ) / b) :=
          mul_le_mul_of_nonneg_right (card_kPrimaryBall_le n) hdiff_nn
      _ = kBallConst * ((n : ℝ) * ((1 : ℝ) / a - (1 : ℝ) / b)) := by ring
      _ ≤ kBallConst * (2 * (b - a)) := mul_le_mul_of_nonneg_left halg hkb
      _ = 2 * kBallConst * (b - a) := by ring
  have htail : ∑ n ∈ Finset.Ico 1 X, ((kPrimaryBall n).card : ℝ) *
        ((1 : ℝ) / Real.sqrt (n : ℝ) - (1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤
      2 * kBallConst * Real.sqrt (X : ℝ) := by
    calc ∑ n ∈ Finset.Ico 1 X, ((kPrimaryBall n).card : ℝ) *
          ((1 : ℝ) / Real.sqrt (n : ℝ) - (1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ))
        ≤ ∑ n ∈ Finset.Ico 1 X,
            2 * kBallConst * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = 2 * kBallConst *
            ∑ n ∈ Finset.Ico 1 X, (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = 2 * kBallConst * (Real.sqrt (X : ℝ) - Real.sqrt ((1 : ℕ) : ℝ)) := by
          rw [sum_Ico_telescoping (fun m => Real.sqrt (m : ℝ)) hX]
      _ ≤ 2 * kBallConst * Real.sqrt (X : ℝ) := by
          have h1 : 0 ≤ Real.sqrt ((1 : ℕ) : ℝ) := Real.sqrt_nonneg _
          nlinarith [hkb, h1]
  linarith only [hhead, htail]

/-- Partial-summation bound
`∑_{m ∈ kPrimaryBall X} 1 / (nrm m)^(2/3) ≤ 3 * kBallConst * X^(1/3)`. -/
lemma sum_inv_rpow_two_thirds_le (X : ℕ) :
    ∑ m ∈ kPrimaryBall X, (1 : ℝ) / (CMGold.nrm m : ℝ) ^ (2 / (3 : ℝ)) ≤
      3 * kBallConst * (X : ℝ) ^ (1 / (3 : ℝ)) := by
  have hkb := kBallConst_pos.le
  by_cases hX0 : X = 0
  · subst hX0; rw [kPrimaryBall_zero]; simp
  have hX : 1 ≤ X := Nat.one_le_iff_ne_zero.2 hX0
  rw [sum_kPrimaryBall_nrm_eq_abel X hX (fun n => (1 : ℝ) / (n : ℝ) ^ (2 / (3 : ℝ)))]
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hhead : ((kPrimaryBall X).card : ℝ) * ((1 : ℝ) / (X : ℝ) ^ (2 / (3 : ℝ))) ≤
      kBallConst * (X : ℝ) ^ (1 / (3 : ℝ)) := by
    have hsplit_X : (X : ℝ) = (X : ℝ) ^ (1 / (3 : ℝ)) * (X : ℝ) ^ (2 / (3 : ℝ)) := by
      rw [← Real.rpow_add hX_pos]
      norm_num
    have hden_pos : 0 < (X : ℝ) ^ (2 / (3 : ℝ)) := Real.rpow_pos_of_pos hX_pos _
    calc ((kPrimaryBall X).card : ℝ) * ((1 : ℝ) / (X : ℝ) ^ (2 / (3 : ℝ)))
        ≤ (kBallConst * (X : ℝ)) * ((1 : ℝ) / (X : ℝ) ^ (2 / (3 : ℝ))) :=
          mul_le_mul_of_nonneg_right (card_kPrimaryBall_le X) (by positivity)
      _ = kBallConst * ((X : ℝ) / (X : ℝ) ^ (2 / (3 : ℝ))) := by ring
      _ = kBallConst * (X : ℝ) ^ (1 / (3 : ℝ)) := by
          have hdiv : (X : ℝ) / (X : ℝ) ^ (2 / (3 : ℝ)) = (X : ℝ) ^ (1 / (3 : ℝ)) :=
            (div_eq_iff hden_pos.ne').2 hsplit_X
          rw [hdiv]
  have hstep : ∀ n ∈ Finset.Ico 1 X,
      ((kPrimaryBall n).card : ℝ) *
        ((1 : ℝ) / (n : ℝ) ^ (2 / (3 : ℝ)) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (2 / (3 : ℝ))) ≤
        2 * kBallConst * (((n + 1 : ℕ) : ℝ) ^ (1 / (3 : ℝ)) - (n : ℝ) ^ (1 / (3 : ℝ))) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Ico.1 hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos n)
    set a := (n : ℝ) ^ (1 / (3 : ℝ))
    set b := ((n + 1 : ℕ) : ℝ) ^ (1 / (3 : ℝ))
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hn_pos _
    have hb_pos : 0 < b := Real.rpow_pos_of_pos hn1_pos _
    have hab : a ≤ b := Real.rpow_le_rpow hn_pos.le (by exact_mod_cast Nat.le_succ n) (by norm_num)
    have ha2 : a ^ 2 = (n : ℝ) ^ (2 / (3 : ℝ)) := by
      dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have hb2 : b ^ 2 = ((n + 1 : ℕ) : ℝ) ^ (2 / (3 : ℝ)) := by
      dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn1_pos.le]; norm_num
    have ha3 : a ^ 3 = (n : ℝ) := by
      dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    rw [← ha2, ← hb2]
    have hdiff_nn : 0 ≤ (1 : ℝ) / a ^ 2 - (1 : ℝ) / b ^ 2 :=
      sub_nonneg.2 (one_div_le_one_div_of_le (pow_pos ha_pos 2) (pow_le_pow_left₀ ha_pos.le hab 2))
    have halg : (n : ℝ) * ((1 : ℝ) / a ^ 2 - (1 : ℝ) / b ^ 2) ≤ 2 * (b - a) := by
      have hid : (n : ℝ) * ((1 : ℝ) / a ^ 2 - (1 : ℝ) / b ^ 2) =
          ((a * (b + a)) / b ^ 2) * (b - a) := by
        rw [← ha3]; field_simp [ha_pos.ne', hb_pos.ne']; ring
      rw [hid]
      have hdiv_le : (a * (b + a)) / b ^ 2 ≤ 2 := by
        rw [div_le_iff₀ (pow_pos hb_pos 2)]
        nlinarith only [hab, ha_pos, hb_pos]
      exact mul_le_mul_of_nonneg_right hdiv_le (sub_nonneg.2 hab)
    calc ((kPrimaryBall n).card : ℝ) * ((1 : ℝ) / a ^ 2 - (1 : ℝ) / b ^ 2)
        ≤ (kBallConst * (n : ℝ)) * ((1 : ℝ) / a ^ 2 - (1 : ℝ) / b ^ 2) :=
          mul_le_mul_of_nonneg_right (card_kPrimaryBall_le n) hdiff_nn
      _ = kBallConst * ((n : ℝ) * ((1 : ℝ) / a ^ 2 - (1 : ℝ) / b ^ 2)) := by ring
      _ ≤ kBallConst * (2 * (b - a)) := mul_le_mul_of_nonneg_left halg hkb
      _ = 2 * kBallConst * (b - a) := by ring
  have htail : ∑ n ∈ Finset.Ico 1 X, ((kPrimaryBall n).card : ℝ) *
        ((1 : ℝ) / (n : ℝ) ^ (2 / (3 : ℝ)) -
          (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (2 / (3 : ℝ))) ≤
      2 * kBallConst * (X : ℝ) ^ (1 / (3 : ℝ)) := by
    calc ∑ n ∈ Finset.Ico 1 X, ((kPrimaryBall n).card : ℝ) *
          ((1 : ℝ) / (n : ℝ) ^ (2 / (3 : ℝ)) -
            (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (2 / (3 : ℝ)))
        ≤ ∑ n ∈ Finset.Ico 1 X,
            2 * kBallConst * (((n + 1 : ℕ) : ℝ) ^ (1 / (3 : ℝ)) - (n : ℝ) ^ (1 / (3 : ℝ))) :=
          Finset.sum_le_sum hstep
      _ = 2 * kBallConst *
            ∑ n ∈ Finset.Ico 1 X,
              (((n + 1 : ℕ) : ℝ) ^ (1 / (3 : ℝ)) - (n : ℝ) ^ (1 / (3 : ℝ))) := by
          rw [← Finset.mul_sum]
      _ = 2 * kBallConst *
            ((X : ℝ) ^ (1 / (3 : ℝ)) - ((1 : ℕ) : ℝ) ^ (1 / (3 : ℝ))) := by
          rw [sum_Ico_telescoping (fun m => (m : ℝ) ^ (1 / (3 : ℝ))) hX]
      _ ≤ 2 * kBallConst * (X : ℝ) ^ (1 / (3 : ℝ)) := by
          have h1 : 0 ≤ ((1 : ℕ) : ℝ) ^ (1 / (3 : ℝ)) := by positivity
          nlinarith [hkb, h1]
  linarith only [hhead, htail]

/-! ### Part 4: Primary-divisor bridge and Vaughan's Identity on `𝓞 K7` -/

lemma dvd_iff_spanI_dvd {a b : 𝓞 K7} :
    a ∣ b ↔ CMGold.spanI a ∣ CMGold.spanI b := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨CMGold.spanI c, CMGold.spanI_mul a c⟩
  · rintro ⟨J, hJ⟩
    have hle : CMGold.spanI b ≤ CMGold.spanI a := hJ ▸ Ideal.mul_le_left
    exact Ideal.mem_span_singleton.mp (hle (Ideal.subset_span (Set.mem_singleton b)))

lemma wt_unit_mul {u z : 𝓞 K7} (hu : IsUnit u) : CMGold.wt (u * z) = CMGold.wt z := by
  unfold CMGold.wt
  have hspan : CMGold.spanI (u * z) = CMGold.spanI z := by
    rcases hu with ⟨v, rfl⟩
    exact Ideal.span_singleton_eq_span_singleton.mpr ⟨v⁻¹, by
      rw [mul_comm (v : 𝓞 K7) z, mul_assoc, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, mul_one]⟩
  rw [hspan]

lemma wt_primary (z : 𝓞 K7) : CMGold.wt (primary z) = CMGold.wt z := by
  unfold CMGold.wt
  rw [spanI_primary]

lemma pwt_unit_mul {u z : 𝓞 K7} (hu : IsUnit u) : CMGold.pwt (u * z) = CMGold.pwt z := by
  have hp : Prime (u * z) ↔ Prime z := (associated_unit_mul_left z u hu).prime_iff
  have hn : CMGold.nrm (u * z) = CMGold.nrm z := by
    rw [CMGold.nrm_mul, (isUnit_iff_nrm_eq_one u).mp hu, one_mul]
  unfold CMGold.pwt
  by_cases h : Prime z
  · rw [ite_eq_left (hp.mpr h), ite_eq_left h, hn]
  · rw [ite_eq_right (mt hp.mp h), ite_eq_right h]

lemma pwt_primary (z : 𝓞 K7) : CMGold.pwt (primary z) = CMGold.pwt z := by
  rw [← primaryUnit_mul z, pwt_unit_mul (primaryUnit_isUnit z)]

lemma kDivisors_eq_image_idealRep {z : 𝓞 K7} (hz : z ≠ 0) :
    kDivisors z = (CMGold.idealDivisors (CMGold.spanI z)).image idealRep := by
  have hI0 : CMGold.spanI z ≠ 0 := mt CMGold.spanI_eq_zero.mp hz
  ext d
  rw [mem_kDivisors, Finset.mem_image]
  constructor
  · rintro ⟨_, hpd, hdz⟩
    refine ⟨CMGold.spanI d, (CMGold.mem_idealDivisors hI0).mpr (dvd_iff_spanI_dvd.mp hdz), hpd.2⟩
  · rintro ⟨D, hD, rfl⟩
    have hD_dvd : D ∣ CMGold.spanI z := (CMGold.mem_idealDivisors hI0).mp hD
    have hD0 : D ≠ 0 := ne_zero_of_dvd_ne_zero hI0 hD_dvd
    refine ⟨hz, isPrimary_idealRep hD0, dvd_iff_spanI_dvd.mpr ?_⟩
    rwa [spanI_idealRep]

/-- Divisor identity `∑_{d ∈ kDivisors z} wt d = log (nrm z)` on `𝓞 K7`. -/
lemma sum_kDivisors_wt {z : 𝓞 K7} (hz : z ≠ 0) :
    ∑ d ∈ kDivisors z, CMGold.wt d = Real.log (CMGold.nrm z : ℝ) := by
  have hI0 : CMGold.spanI z ≠ 0 := mt CMGold.spanI_eq_zero.mp hz
  rw [kDivisors_eq_image_idealRep hz, Finset.sum_image idealRep_injective.injOn]
  have hcongr : ∑ D ∈ CMGold.idealDivisors (CMGold.spanI z), CMGold.wt (idealRep D) =
      ∑ D ∈ CMGold.idealDivisors (CMGold.spanI z), CMGold.vm D := by
    refine Finset.sum_congr rfl fun D _ => ?_
    unfold CMGold.wt
    rw [spanI_idealRep]
  rw [hcongr, CMGold.sum_idealDivisors_vm hI0, CMGold.absNorm_spanI]

private lemma primary_kDiv_involution {z d : 𝓞 K7} (hd : d ∈ kDivisors z) :
    primary (kDiv z (primary (kDiv z d))) = d := by
  rcases mem_kDivisors.1 hd with ⟨hz, hpd, hdz⟩
  set e := primary (kDiv z d)
  have hq0 : kDiv z d ≠ 0 := kDiv_ne_zero hz hdz
  have hez : e ∣ z := (primary_associated (kDiv z d)).dvd_iff_dvd_left.2 (kDiv_dvd hdz)
  have hass1 : Associated (e * d) z := by
    rw [mul_comm]
    have h1 := (primary_associated (kDiv z d)).mul_left d
    rwa [mul_kDiv hdz] at h1
  have hass2 : e * kDiv z e = z := mul_kDiv hez
  have he0 : e ≠ 0 := primary_ne_zero_iff.2 hq0
  rcases hass1 with ⟨u, hu⟩
  have hcancel : d * (u : 𝓞 K7) = kDiv z e :=
    mul_left_cancel₀ he0 (by linear_combination hu.trans hass2.symm)
  have hass_d : Associated (kDiv z e) d := ⟨u⁻¹, by
    rw [← hcancel, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]⟩
  exact (associated_iff_primary_eq.1 hass_d).trans (primary_eq_self hpd)

private lemma sum_kDivisors_swap {M : Type*} [AddCommMonoid M] {z : 𝓞 K7} (_hz : z ≠ 0)
    (F : 𝓞 K7 → 𝓞 K7 → M) :
    ∑ d ∈ kDivisors z, F d (primary (kDiv z d)) =
      ∑ e ∈ kDivisors z, F (primary (kDiv z e)) e := by
  refine Finset.sum_nbij (fun d => primary (kDiv z d)) ?_ ?_ ?_ ?_
  · intro d hd
    rcases mem_kDivisors.1 hd with ⟨hz0, _, hdz⟩
    exact mem_kDivisors.2 ⟨hz0, isPrimary_primary (kDiv_ne_zero hz0 hdz),
      (primary_associated _).dvd_iff_dvd_left.2 (kDiv_dvd hdz)⟩
  · intro d1 hd1 d2 hd2 heq
    have h1 := primary_kDiv_involution hd1
    have h2 := primary_kDiv_involution hd2
    dsimp only at heq
    rw [← h1, ← h2, heq]
  · intro e he
    rw [Finset.mem_coe] at he
    rcases mem_kDivisors.1 he with ⟨hz0, _, hez⟩
    refine ⟨primary (kDiv z e), Finset.mem_coe.2 (mem_kDivisors.2
      ⟨hz0, isPrimary_primary (kDiv_ne_zero hz0 hez),
        (primary_associated _).dvd_iff_dvd_left.2 (kDiv_dvd hez)⟩), ?_⟩
    exact primary_kDiv_involution he
  · intro d hd
    rw [primary_kDiv_involution hd]

private lemma primary_kDiv_mul_primary {d e : 𝓞 K7} (hd : IsPrimary d) (he : IsPrimary e) :
    primary (kDiv (primary (d * e)) d) = e := by
  have hd0 : d ≠ 0 := isPrimary_ne_zero hd
  have he0 : e ≠ 0 := isPrimary_ne_zero he
  set g := primary (d * e)
  have hdg : d ∣ g := (dvd_mul_right d e).trans (primary_associated (d * e)).symm.dvd
  have h1 : d * kDiv g d = g := mul_kDiv hdg
  rcases (primary_associated (d * e)) with ⟨u, hu⟩
  have h2 : d * (kDiv g d * (u : 𝓞 K7)) = d * e := by
    calc d * (kDiv g d * (u : 𝓞 K7)) = (d * kDiv g d) * (u : 𝓞 K7) := by ring
      _ = g * (u : 𝓞 K7) := by rw [h1]
      _ = d * e := hu
  have h3 : kDiv g d * (u : 𝓞 K7) = e := mul_left_cancel₀ hd0 h2
  have hass : Associated (kDiv g d) e := ⟨u, h3⟩
  exact (associated_iff_primary_eq.1 hass).trans (primary_eq_self he)

private lemma sum_kDivisors_pair {M : Type*} [AddCommMonoid M] {z : 𝓞 K7} (_hz : z ≠ 0)
    (F : 𝓞 K7 → 𝓞 K7 → M) :
    (∑ d ∈ kDivisors z, ∑ e ∈ kDivisors (kDiv z d), F d e) =
      ∑ g ∈ kDivisors z, ∑ d ∈ kDivisors g, F d (primary (kDiv g d)) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij (fun p => ⟨primary (p.1 * p.2), p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_sigma.1 hp with ⟨hd, he⟩
    rcases mem_kDivisors.1 hd with ⟨hz0, hpd, hdz⟩
    rcases mem_kDivisors.1 he with ⟨_, hpe, heq⟩
    have hde0 : p.1 * p.2 ≠ 0 := mul_ne_zero (isPrimary_ne_zero hpd) (isPrimary_ne_zero hpe)
    have hde_z : p.1 * p.2 ∣ z := by
      rw [← mul_kDiv hdz]
      exact mul_dvd_mul_left p.1 heq
    have hg_z : primary (p.1 * p.2) ∣ z :=
      (primary_associated (p.1 * p.2)).dvd_iff_dvd_left.2 hde_z
    have hd_g : p.1 ∣ primary (p.1 * p.2) :=
      (dvd_mul_right p.1 p.2).trans (primary_associated (p.1 * p.2)).symm.dvd
    exact Finset.mem_sigma.2 ⟨mem_kDivisors.2 ⟨hz0, isPrimary_primary hde0, hg_z⟩,
      mem_kDivisors.2 ⟨primary_ne_zero_iff.2 hde0, hpd, hd_g⟩⟩
  · intro p1 hp1 p2 hp2 heq
    rcases Finset.mem_sigma.1 hp1 with ⟨hd1, he1⟩
    rcases Finset.mem_sigma.1 hp2 with ⟨hd2, he2⟩
    have hpd1 := (mem_kDivisors.1 hd1).2.1
    have hpe1 := (mem_kDivisors.1 he1).2.1
    have hpd2 := (mem_kDivisors.1 hd2).2.1
    have hpe2 := (mem_kDivisors.1 he2).2.1
    have hg_eq : primary (p1.1 * p1.2) = primary (p2.1 * p2.2) := congrArg Sigma.fst heq
    have hd_eq : p1.1 = p2.1 := by
      cases p1; cases p2
      injection heq
    have he_eq : p1.2 = p2.2 := by
      have h1 := primary_kDiv_mul_primary hpd1 hpe1
      have h2 := primary_kDiv_mul_primary hpd2 hpe2
      rw [← h1, ← h2, hg_eq, hd_eq]
    cases p1; cases p2; simp only at hd_eq he_eq; subst hd_eq; subst he_eq; rfl
  · intro q hq
    rw [Finset.mem_coe] at hq
    rcases Finset.mem_sigma.1 hq with ⟨hg, hd⟩
    rcases mem_kDivisors.1 hg with ⟨hz0, hpg, hgz⟩
    rcases mem_kDivisors.1 hd with ⟨hg0, hpd, hdg⟩
    set e := primary (kDiv q.1 q.2)
    have hpe : IsPrimary e := isPrimary_primary (kDiv_ne_zero hg0 hdg)
    have hg_eq : primary (q.2 * e) = q.1 := by
      have hass : Associated (q.2 * e) q.1 := by
        have h1 := (primary_associated (kDiv q.1 q.2)).mul_left q.2
        rwa [mul_kDiv hdg] at h1
      exact (associated_iff_primary_eq.1 hass).trans (primary_eq_self hpg)
    have hdz : q.2 ∣ z := hdg.trans hgz
    have he_q : e ∣ kDiv z q.2 := by
      have hde_z : q.2 * e ∣ z :=
        (primary_associated (q.2 * e)).symm.dvd.trans (hg_eq.symm ▸ hgz)
      rcases hde_z with ⟨c, hc⟩
      have hmul : q.2 * kDiv z q.2 = q.2 * (e * c) := by
        rw [mul_kDiv hdz, hc]; ring
      exact ⟨c, mul_left_cancel₀ (isPrimary_ne_zero hpd) hmul⟩
    refine ⟨⟨q.2, e⟩, Finset.mem_coe.2 (Finset.mem_sigma.2
      ⟨mem_kDivisors.2 ⟨hz0, hpd, hdz⟩,
        mem_kDivisors.2 ⟨kDiv_ne_zero hz0 hdz, hpe, he_q⟩⟩), ?_⟩
    cases q
    dsimp only at hg_eq ⊢
    rw [hg_eq]
  · intro p hp
    rcases Finset.mem_sigma.1 hp with ⟨hd, he⟩
    rw [primary_kDiv_mul_primary (mem_kDivisors.1 hd).2.1 (mem_kDivisors.1 he).2.1]

private lemma sum_kDivisors_pair_swap {M : Type*} [AddCommMonoid M] {z : 𝓞 K7} (hz : z ≠ 0)
    (F : 𝓞 K7 → 𝓞 K7 → M) :
    (∑ d ∈ kDivisors z, ∑ e ∈ kDivisors (kDiv z d), F d e) =
      ∑ e ∈ kDivisors z, ∑ d ∈ kDivisors (kDiv z e), F d e := by
  rw [sum_kDivisors_pair hz F, sum_kDivisors_pair hz (fun e d => F d e)]
  refine Finset.sum_congr rfl fun g hg => ?_
  exact sum_kDivisors_swap (isPrimary_ne_zero (mem_kDivisors.1 hg).2.1) F

/-- Truncated Mobius divisor sum `kVaughanA U m = ∑_{d ∈ kDivisors m, nrm d ≤ U} kMu d`. -/
def kVaughanA (U : ℕ) (m : 𝓞 K7) : ℤ :=
  ∑ d ∈ (kDivisors m).filter (fun d => CMGold.nrm d ≤ U), kMu d

/-- Vaughan Type-I small-product coefficient
`kVaughanC U V g = ∑_{d ∈ kDivisors g, nrm d ≤ U, nrm (g / d) ≤ V} kMu d * wt (g / d)`. -/
def kVaughanC (U V : ℕ) (g : 𝓞 K7) : ℝ :=
  ∑ d ∈ (kDivisors g).filter
    (fun d => CMGold.nrm d ≤ U ∧ CMGold.nrm (kDiv g d) ≤ V),
    (kMu d : ℝ) * CMGold.wt (kDiv g d)

lemma kVaughanA_primary (U : ℕ) (m : 𝓞 K7) : kVaughanA U (primary m) = kVaughanA U m := by
  unfold kVaughanA
  rw [kDivisors_primary]

lemma abs_kVaughanA_le (U : ℕ) (m : 𝓞 K7) :
    |(kVaughanA U m : ℝ)| ≤ (kTau m : ℝ) := by
  rw [kVaughanA, Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ d ∈ (kDivisors m).filter (fun d => CMGold.nrm d ≤ U), |(kMu d : ℝ)|
      ≤ ∑ _d ∈ (kDivisors m).filter (fun d => CMGold.nrm d ≤ U), (1 : ℝ) :=
        Finset.sum_le_sum fun d _ => kMu_abs_le_one d
    _ ≤ (kTau m : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, kTau]
        exact_mod_cast Finset.card_filter_le _ _

lemma abs_kVaughanC_le (U V : ℕ) {g : 𝓞 K7} (hg : g ≠ 0) :
    |kVaughanC U V g| ≤ Real.log (CMGold.nrm g : ℝ) := by
  unfold kVaughanC
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hwt_nn : ∀ x : 𝓞 K7, 0 ≤ CMGold.wt x := fun x => CMGold.vm_nonneg _
  calc ∑ d ∈ (kDivisors g).filter
          (fun d => CMGold.nrm d ≤ U ∧ CMGold.nrm (kDiv g d) ≤ V),
          |(kMu d : ℝ) * CMGold.wt (kDiv g d)|
      ≤ ∑ d ∈ (kDivisors g).filter
          (fun d => CMGold.nrm d ≤ U ∧ CMGold.nrm (kDiv g d) ≤ V),
          CMGold.wt (kDiv g d) := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [abs_mul, abs_of_nonneg (hwt_nn _)]
        exact mul_le_of_le_one_left (hwt_nn _) (kMu_abs_le_one d)
    _ ≤ ∑ d ∈ kDivisors g, CMGold.wt (kDiv g d) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => hwt_nn _)
    _ = ∑ d ∈ kDivisors g, CMGold.wt (primary (kDiv g d)) :=
        Finset.sum_congr rfl fun d _ => (wt_primary _).symm
    _ = ∑ e ∈ kDivisors g, CMGold.wt e :=
        sum_kDivisors_swap hg (fun _ e => CMGold.wt e)
    _ = Real.log (CMGold.nrm g : ℝ) := sum_kDivisors_wt hg

private lemma kVaughan_small (U V : ℕ) {z : 𝓞 K7} (hz : z ≠ 0) :
    (∑ g ∈ (kDivisors z).filter (fun g => CMGold.nrm g ≤ U * V), kVaughanC U V g) =
      ∑ d ∈ kDivisors z, ∑ e ∈ kDivisors (kDiv z d),
        if CMGold.nrm d ≤ U ∧ CMGold.nrm e ≤ V then (kMu d : ℝ) * CMGold.wt e else 0 := by
  rw [sum_kDivisors_pair hz (fun d e =>
    if CMGold.nrm d ≤ U ∧ CMGold.nrm e ≤ V then (kMu d : ℝ) * CMGold.wt e else 0)]
  have hrw : ∀ g ∈ kDivisors z,
      (∑ d ∈ kDivisors g,
        if CMGold.nrm d ≤ U ∧ CMGold.nrm (primary (kDiv g d)) ≤ V then
          (kMu d : ℝ) * CMGold.wt (primary (kDiv g d))
        else 0) = kVaughanC U V g := by
    intro g _
    unfold kVaughanC
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [nrm_primary, wt_primary]
  rw [Finset.sum_congr rfl hrw]
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro g hg hnot
  unfold kVaughanC
  refine Finset.sum_eq_zero fun d hd => ?_
  rcases Finset.mem_filter.1 hd with ⟨hdg, hdU, heV⟩
  have hgn : CMGold.nrm g = CMGold.nrm d * CMGold.nrm (kDiv g d) := by
    rw [← CMGold.nrm_mul, mul_kDiv (mem_kDivisors.1 hdg).2.2]
  have hle : CMGold.nrm g ≤ U * V := hgn ▸ Nat.mul_le_mul hdU heV
  exact False.elim (hnot (Finset.mem_filter.2 ⟨hg, hle⟩))

private lemma kVaughan_trunc (U : ℕ) {m : 𝓞 K7} (hm : m ≠ 0) (hu : CMGold.nrm m ≤ U) :
    kVaughanA U m = if IsUnit m then 1 else 0 := by
  rw [kVaughanA, ← sum_kDivisors_kMu hm]
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro d hd hnot
  have hle : CMGold.nrm d ≤ U :=
    (CMGold.nrm_le_of_dvd hm (mem_kDivisors.1 hd).2.2).trans hu
  exact False.elim (hnot (Finset.mem_filter.2 ⟨hd, hle⟩))

private lemma kVaughan_large {U V : ℕ} (hU : 1 ≤ U) {z : 𝓞 K7} (hz : z ≠ 0)
    (hzV : V < CMGold.nrm z) :
    (∑ d ∈ kDivisors z, ∑ e ∈ kDivisors (kDiv z d),
      if CMGold.nrm d ≤ U ∧ V < CMGold.nrm e then (kMu d : ℝ) * CMGold.wt e else 0) =
    CMGold.wt z +
      ∑ m ∈ (kDivisors z).filter
        (fun m => U < CMGold.nrm m ∧ V < CMGold.nrm (kDiv z m)),
        (kVaughanA U m : ℝ) * CMGold.wt (kDiv z m) := by
  rw [sum_kDivisors_pair_swap hz (fun d e =>
    if CMGold.nrm d ≤ U ∧ V < CMGold.nrm e then (kMu d : ℝ) * CMGold.wt e else 0)]
  have hpz_mem : primary z ∈ kDivisors z :=
    mem_kDivisors.2 ⟨hz, isPrimary_primary hz, (primary_associated z).dvd⟩
  have hsingleton : (∑ e ∈ kDivisors z, if e = primary z then CMGold.wt z else 0) = CMGold.wt z := by
    rw [Finset.sum_ite_eq', ite_eq_left hpz_mem]
  have hswap_rhs :
      (∑ m ∈ (kDivisors z).filter
        (fun m => U < CMGold.nrm m ∧ V < CMGold.nrm (kDiv z m)),
        (kVaughanA U m : ℝ) * CMGold.wt (kDiv z m)) =
      ∑ e ∈ (kDivisors z).filter
        (fun e => V < CMGold.nrm e ∧ U < CMGold.nrm (kDiv z e)),
        (kVaughanA U (kDiv z e) : ℝ) * CMGold.wt e := by
    rw [Finset.sum_filter, Finset.sum_filter]
    have hrw1 : ∀ m ∈ kDivisors z,
        (if U < CMGold.nrm m ∧ V < CMGold.nrm (kDiv z m) then
          (kVaughanA U m : ℝ) * CMGold.wt (kDiv z m) else 0) =
        (if U < CMGold.nrm m ∧ V < CMGold.nrm (primary (kDiv z m)) then
          (kVaughanA U m : ℝ) * CMGold.wt (primary (kDiv z m)) else 0) := by
      intro m _
      rw [nrm_primary, wt_primary]
    rw [Finset.sum_congr rfl hrw1,
      sum_kDivisors_swap hz (fun m e =>
        if U < CMGold.nrm m ∧ V < CMGold.nrm e then (kVaughanA U m : ℝ) * CMGold.wt e else 0)]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [nrm_primary, kVaughanA_primary, and_comm]
  rw [hswap_rhs]
  conv_rhs => lhs; rw [← hsingleton]
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  rcases mem_kDivisors.1 he with ⟨_, hpe, hez⟩
  have hq0 : kDiv z e ≠ 0 := kDiv_ne_zero hz hez
  by_cases heV : V < CMGold.nrm e
  · simp only [heV, and_true, true_and, ← Finset.sum_filter, ← Finset.sum_mul, ← Int.cast_sum]
    change (kVaughanA U (kDiv z e) : ℝ) * CMGold.wt e = _
    by_cases hi : e = primary z
    · subst hi
      have hunit_q : IsUnit (kDiv z (primary z)) := by
        have hgn : CMGold.nrm (primary z) * CMGold.nrm (kDiv z (primary z)) = CMGold.nrm z := by
          rw [← CMGold.nrm_mul, mul_kDiv hez]
        rw [nrm_primary] at hgn
        have hnpos : 0 < CMGold.nrm z := (nrm_pos_iff z).2 hz
        have hq1 : CMGold.nrm (kDiv z (primary z)) = 1 :=
          mul_left_cancel₀ hnpos.ne' (hgn.trans (mul_one _).symm)
        exact (isUnit_iff_nrm_eq_one _).2 hq1
      have hle : CMGold.nrm (kDiv z (primary z)) ≤ U := by
        rw [(isUnit_iff_nrm_eq_one _).1 hunit_q]; exact hU
      rw [ite_eq_left rfl, ite_eq_right (not_lt.2 hle), kVaughan_trunc U hq0 hle, ite_eq_left hunit_q,
        Int.cast_one, one_mul, add_zero, wt_primary]
    · rw [ite_eq_right hi, zero_add]
      by_cases hgt : U < CMGold.nrm (kDiv z e)
      · rw [ite_eq_left hgt]
      · rw [ite_eq_right hgt, kVaughan_trunc U hq0 (not_lt.1 hgt)]
        have hnot_unit : ¬ IsUnit (kDiv z e) := by
          intro hu
          apply hi
          rcases hu with ⟨u, hu_eq⟩
          have hass : Associated e z := ⟨u, by rw [hu_eq, mul_kDiv hez]⟩
          exact (primary_eq_self hpe).symm.trans (associated_iff_primary_eq.1 hass)
        rw [ite_eq_right hnot_unit, Int.cast_zero, zero_mul]
  · have hi : e ≠ primary z := by
      intro h; subst h
      rw [nrm_primary] at heV
      exact heV hzV
    simp only [heV, and_false, false_and, ↓reduceIte, hi, Finset.sum_const_zero, add_zero]

private lemma kVaughan_split (U V : ℕ) {z : 𝓞 K7} (hz : z ≠ 0) :
    (∑ d ∈ (kDivisors z).filter (fun d => CMGold.nrm d ≤ U),
      (kMu d : ℝ) * Real.log (CMGold.nrm (kDiv z d) : ℝ)) =
    (∑ d ∈ kDivisors z, ∑ e ∈ kDivisors (kDiv z d),
      if CMGold.nrm d ≤ U ∧ CMGold.nrm e ≤ V then (kMu d : ℝ) * CMGold.wt e else 0) +
    (∑ d ∈ kDivisors z, ∑ e ∈ kDivisors (kDiv z d),
      if CMGold.nrm d ≤ U ∧ V < CMGold.nrm e then (kMu d : ℝ) * CMGold.wt e else 0) := by
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← sum_kDivisors_wt (kDiv_ne_zero hz (mem_kDivisors.1 hd).2.2),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  by_cases hdU : CMGold.nrm d ≤ U
  · rw [ite_eq_left hdU]
    refine Finset.sum_congr rfl fun e _ => ?_
    rcases le_or_gt (CMGold.nrm e) V with heV | heV
    · simp only [hdU, heV, not_lt_of_ge heV, true_and, ↓reduceIte, add_zero]
    · simp only [hdU, heV, not_le_of_gt heV, true_and, ↓reduceIte, zero_add]
  · simp only [hdU, false_and, ↓reduceIte, add_zero, Finset.sum_const_zero]

/-- Vaughan's Identity on `𝓞 K7` in unit-free primary-divisor convolution form:
for `z ≠ 0`, `1 ≤ U`, and `V < nrm z`, `wt z` splits into two Type-I primary-divisor sums
(`nrm d ≤ U` and `nrm g ≤ U * V`) and one Type-II bilinear sum over `m ∈ kDivisors z` with
`U < nrm m` and `V < nrm (kDiv z m)` (`m * kDiv z m = z` with no extra unit). -/
theorem shanks_vaughan_identity {U V : ℕ} (hU : 1 ≤ U) {z : 𝓞 K7} (hz : z ≠ 0)
    (hzV : V < CMGold.nrm z) :
    CMGold.wt z =
      (∑ d ∈ (kDivisors z).filter (fun d => CMGold.nrm d ≤ U),
        (kMu d : ℝ) * Real.log (CMGold.nrm (kDiv z d) : ℝ)) -
      (∑ g ∈ (kDivisors z).filter (fun g => CMGold.nrm g ≤ U * V), kVaughanC U V g) -
      (∑ m ∈ (kDivisors z).filter
          (fun m => U < CMGold.nrm m ∧ V < CMGold.nrm (kDiv z m)),
        (kVaughanA U m : ℝ) * CMGold.wt (kDiv z m)) := by
  rw [kVaughan_split U V hz, ← kVaughan_small U V hz, kVaughan_large hU hz hzV]
  ring

end Shanks7
end
