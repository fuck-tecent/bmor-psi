import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalSelbergSieve
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalDigitalFourier
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalTypeIISimulApproxCore

/-!
Selberg Sieve Upper Bounds in Arithmetic Progressions and Abel Summation for the Selberg Majorant.

Provides:
1. `card_Icc_modEq_approx`: count of `n ∈ Icc A B` with `n ≡ r [MOD M]` is `(B - A + 1) / M + O(1)`.
2. `card_Icc_modEq_dvd_approx`: CRT count of `n ∈ Icc A B` with `n ≡ r [MOD q]` and `ℓ ∣ n`
   when `Nat.Coprime ℓ q`.
3. `selbergMajorant D m`: the Selberg upper-bound sieve weight `(∑_{d ∈ selbergSet 10 D, d ∣ m} λ_d)^2`.
4. `selbergMajorant_Icc_modEq_approx`: `|∑_{m ∈ Icc A B, m ≡ r [MOD q]} ν m - L / (q * G)| ≤ D^2`.
5. `card_rough_Icc_modEq_le`: upper bound on `z`-rough integers in an arithmetic progression.
6. `selbergMajorant_exp_sum_le`: Abel summation bound for `∑_{m ∈ Icc 1 U} ν m * e (-α * m)`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators

section CongruenceCounting

/-- Count of integers in `[0, L)` congruent to `r` mod `M` is within `1` of `L / M`. -/
lemma card_range_modEq_bounds {M : ℕ} (hM : 1 ≤ M) (L r : ℕ) :
    (L : ℝ) / (M : ℝ) - 1 ≤ (((Finset.range L).filter (fun n => n ≡ r [MOD M])).card : ℝ) ∧
    (((Finset.range L).filter (fun n => n ≡ r [MOD M])).card : ℝ) ≤ (L : ℝ) / (M : ℝ) + 1 := by
  set r0 : ℕ := r % M
  have hr0_lt : r0 < M := Nat.mod_lt r (by omega)
  have hfilt : (Finset.range L).filter (fun n => n ≡ r [MOD M]) =
      (Finset.range L).filter (fun n => n % M = r0) := by
    ext n; rw [Finset.mem_filter, Finset.mem_filter]; rfl
  rw [hfilt]
  set Q : ℕ := L / M
  set rem : ℕ := L % M
  have hL_eq : L = M * Q + rem := (Nat.div_add_mod L M).symm
  have hrem_lt : rem < M := Nat.mod_lt L (by omega)
  let f : ℕ → ℕ := fun t => M * t + r0
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ h
    dsimp [f] at h
    have : M * t₁ = M * t₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) this
  have hlo_sub : (Finset.range Q).image f ⊆ (Finset.range L).filter (fun n => n % M = r0) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨t, ht, rfl⟩
    have ht_lt : t < Q := Finset.mem_range.mp ht
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · dsimp [f]
      have h1 : M * (t + 1) ≤ M * Q := Nat.mul_le_mul_left M ht_lt
      have h2 : M * t + M = M * (t + 1) := by ring
      omega
    · dsimp [f]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr0_lt]
  have hhi_sub : (Finset.range L).filter (fun n => n % M = r0) ⊆ (Finset.range (Q + 1)).image f := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnL, hnmod⟩
    have hn_lt : n < L := Finset.mem_range.mp hnL
    refine Finset.mem_image.mpr ⟨n / M, Finset.mem_range.mpr ?_, ?_⟩
    · have : n / M ≤ Q := Nat.div_le_div_right (le_of_lt hn_lt)
      omega
    · dsimp [f]; rw [← hnmod, Nat.div_add_mod]
  have hcard_lo : Q ≤ ((Finset.range L).filter (fun n => n % M = r0)).card := by
    calc Q = (Finset.range Q).card := (Finset.card_range Q).symm
      _ = ((Finset.range Q).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ ((Finset.range L).filter (fun n => n % M = r0)).card := Finset.card_le_card hlo_sub
  have hcard_hi : ((Finset.range L).filter (fun n => n % M = r0)).card ≤ Q + 1 := by
    calc ((Finset.range L).filter (fun n => n % M = r0)).card
        ≤ ((Finset.range (Q + 1)).image f).card := Finset.card_le_card hhi_sub
      _ = (Finset.range (Q + 1)).card := Finset.card_image_of_injective _ hf_inj
      _ = Q + 1 := Finset.card_range (Q + 1)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hQ_le : (Q : ℝ) ≤ (L : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hMpos]
    have : M * Q ≤ L := Nat.mul_div_le L M
    have hR : ((M * Q : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
    push_cast at hR; linarith
  have hL_le : (L : ℝ) / (M : ℝ) ≤ (Q : ℝ) + 1 := by
    rw [div_le_iff₀ hMpos]
    have : L ≤ M * (Q + 1) := by nlinarith only [hL_eq, hrem_lt]
    have hR : (L : ℝ) ≤ ((M * (Q + 1) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hR; linarith
  have hloR : (Q : ℝ) ≤ (((Finset.range L).filter (fun n => n % M = r0)).card : ℝ) := by
    exact_mod_cast hcard_lo
  have hhiR : (((Finset.range L).filter (fun n => n % M = r0)).card : ℝ) ≤ (Q : ℝ) + 1 := by
    exact_mod_cast hcard_hi
  exact ⟨by linarith, by linarith⟩

/-- Count of integers in `Finset.Icc A B` congruent to `r` mod `M` is within `1` of `(B - A + 1) / M`. -/
lemma card_Icc_modEq_approx {M : ℕ} (hM : 1 ≤ M) {A B : ℕ} (hAB : A ≤ B) (r : ℕ) :
    |(((Finset.Icc A B).filter (fun n => n ≡ r [MOD M])).card : ℝ) -
      ((B - A + 1 : ℕ) : ℝ) / (M : ℝ)| ≤ 1 := by
  set L : ℕ := B - A + 1
  set r' : ℕ := (r + M - A % M) % M
  have hAmod : A % M < M := Nat.mod_lt A (by omega)
  have hbij : ((Finset.Icc A B).filter (fun n => n ≡ r [MOD M])).card =
      ((Finset.range L).filter (fun t => t ≡ r' [MOD M])).card := by
    refine Finset.card_bij (fun n _ => n - A) ?_ ?_ ?_
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, hnmod⟩
      rcases Finset.mem_Icc.mp hnIcc with ⟨hAn, hnB⟩
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by dsimp [L]; omega, ?_⟩
      change (n - A) % M = r' % M
      rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega : 0 < M))]
      have h1 : (n - A + A) % M = r % M := by
        rw [Nat.sub_add_cancel hAn]; exact hnmod
      have h2 : ((n - A) % M + A % M) % M = r % M := by
        rw [← Nat.add_mod]; exact h1
      have h3 : (n - A) % M < M := Nat.mod_lt _ (by omega)
      have h4 : r % M < M := Nat.mod_lt _ (by omega)
      have h5 : (r + M - A % M) % M = (r % M + M - A % M) % M := by
        have hsub : r + M - A % M = M * (r / M) + (r % M + M - A % M) := by
          have := Nat.div_add_mod r M; omega
        rw [hsub, Nat.mul_add_mod]
      change (n - A) % M = (r + M - A % M) % M
      rw [h5]
      by_cases hle : A % M ≤ r % M
      · have h6 : (r % M + M - A % M) % M = r % M - A % M := by
          have : r % M + M - A % M = M + (r % M - A % M) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [h6]
        by_cases hsum : (n - A) % M + A % M < M
        · rw [Nat.mod_eq_of_lt hsum] at h2; omega
        · have : ((n - A) % M + A % M) % M = (n - A) % M + A % M - M := by
            have hlt2 : (n - A) % M + A % M - M < M := by omega
            have heq : (n - A) % M + A % M = M + ((n - A) % M + A % M - M) := by omega
            conv_lhs => rw [heq]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
          rw [this] at h2; omega
      · have h6 : (r % M + M - A % M) % M = r % M + M - A % M :=
          Nat.mod_eq_of_lt (by omega)
        rw [h6]
        by_cases hsum : (n - A) % M + A % M < M
        · rw [Nat.mod_eq_of_lt hsum] at h2; omega
        · have : ((n - A) % M + A % M) % M = (n - A) % M + A % M - M := by
            have hlt2 : (n - A) % M + A % M - M < M := by omega
            have heq : (n - A) % M + A % M = M + ((n - A) % M + A % M - M) := by omega
            conv_lhs => rw [heq]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
          rw [this] at h2; omega
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1).1
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₂).1).1
      omega
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htL, htmod⟩
      have ht_lt : t < L := Finset.mem_range.mp htL
      refine ⟨t + A, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by dsimp [L] at ht_lt; omega⟩, ?_⟩, by omega⟩
      change (t + A) % M = r % M
      have ht1 : t % M = r' := by
        simpa [Nat.ModEq, r', Nat.mod_mod] using htmod
      rw [Nat.add_mod, ht1]
      dsimp [r']
      have hsub : r + M - A % M + A % M = r + M := by omega
      rw [Nat.mod_add_mod, hsub, Nat.add_mod_right]
  rw [hbij]
  rcases card_range_modEq_bounds hM L r' with ⟨hlo, hhi⟩
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- CRT count of `n ∈ Icc A B` with `n ≡ r [MOD q]` and `ℓ ∣ n` when `Nat.Coprime ℓ q`. -/
lemma card_Icc_modEq_dvd_approx {q ℓ : ℕ} (hq : 1 ≤ q) (hℓ : 1 ≤ ℓ) (hcop : Nat.Coprime ℓ q)
    {A B : ℕ} (hAB : A ≤ B) (r : ℕ) :
    |(((Finset.Icc A B).filter (fun n => n ≡ r [MOD q] ∧ ℓ ∣ n)).card : ℝ) -
      ((B - A + 1 : ℕ) : ℝ) / ((q * ℓ : ℕ) : ℝ)| ≤ 1 := by
  let c := Nat.chineseRemainder hcop 0 r
  have hc_ℓ : c.1 ≡ 0 [MOD ℓ] := c.2.1
  have hc_q : c.1 ≡ r [MOD q] := c.2.2
  have hfilt : (Finset.Icc A B).filter (fun n => n ≡ r [MOD q] ∧ ℓ ∣ n) =
      (Finset.Icc A B).filter (fun n => n ≡ c.1 [MOD q * ℓ]) := by
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hn, hnq, hℓn⟩
      refine ⟨hn, ?_⟩
      have hnℓ : n ≡ c.1 [MOD ℓ] := by
        have h0 : n ≡ 0 [MOD ℓ] := Nat.modEq_zero_iff_dvd.mpr hℓn
        exact h0.trans hc_ℓ.symm
      have hnq' : n ≡ c.1 [MOD q] := hnq.trans hc_q.symm
      rw [mul_comm]
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hnℓ, hnq'⟩
    · rintro ⟨hn, hnm⟩
      rw [mul_comm] at hnm
      rcases (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr hnm with ⟨hnℓ, hnq'⟩
      exact ⟨hn, hnq'.trans hc_q, Nat.modEq_zero_iff_dvd.mp (hnℓ.trans hc_ℓ)⟩
  rw [hfilt]
  exact card_Icc_modEq_approx (Nat.mul_pos hq hℓ) hAB c.1

end CongruenceCounting

section SelbergMajorantAP

/-- The Selberg upper-bound sieve majorant `ν_D(m) = (∑_{d ∈ selbergSet 10 D, d ∣ m} λ_d)^2`. -/
noncomputable def selbergMajorant (D m : ℕ) : ℝ :=
  (∑ d ∈ selbergSet 10 D, if d ∣ m then selbergWeight 10 D d else 0) ^ 2

lemma selbergMajorant_nonneg (D m : ℕ) : 0 ≤ selbergMajorant D m :=
  sq_nonneg _

/-- On any integer `m` whose prime factors are all `> D`, `selbergMajorant D m = 1`. -/
lemma selbergMajorant_eq_one_of_rough {D z m : ℕ} (hD : 1 ≤ D) (hDz : D < z)
    (hm : ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p) :
    selbergMajorant D m = 1 := by
  unfold selbergMajorant
  have h1mem : 1 ∈ selbergSet 10 D := one_mem_selbergSet hD
  have hsum : ∑ d ∈ selbergSet 10 D, (if d ∣ m then selbergWeight 10 D d else 0) =
      selbergWeight 10 D 1 := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro d hd hdne
      have hd_mem := mem_selbergSet.mp hd
      by_cases hdm : d ∣ m
      · exfalso
        have hd2 : 2 ≤ d := by omega
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
        have hpm : p ∣ m := dvd_trans hpd hdm
        have hzp : z ≤ p := hm p hp hpm
        have hpD : p ≤ D := le_trans (Nat.le_of_dvd (by omega) hpd) hd_mem.2.1
        omega
      · simp [hdm]
    · intro hnot; exact absurd h1mem hnot
  rw [hsum, selbergWeight_one hD, one_pow]

/-- If `1 ≤ q` and `coprime10Part q = 1`, then any `r` coprime to `10` is coprime to `q`. -/
lemma coprime_of_coprime_ten_of_smooth10 {q r : ℕ} (hq : 1 ≤ q) (hsm : coprime10Part q = 1)
    (hr : Nat.Coprime r 10) : Nat.Coprime r q := by
  have hq_eq : q = smooth10Part q := by
    have := smooth10Part_mul_coprime10Part hq
    rw [hsm, mul_one] at this; exact this.symm
  rw [hq_eq]
  unfold smooth10Part
  have hr2 : Nat.Coprime r 2 := hr.coprime_dvd_right (by norm_num : 2 ∣ 10)
  have hr5 : Nat.Coprime r 5 := hr.coprime_dvd_right (by norm_num : 5 ∣ 10)
  exact (hr2.pow_right _).mul_right (hr5.pow_right _)

/-- Asymptotic count of `selbergMajorant D m` in an arithmetic progression `m ≡ r [MOD q]`
with `coprime10Part q = 1`:
`|∑_{m ∈ Icc A B, m ≡ r [MOD q]} ν_D(m) - (B - A + 1) / (q * G(10, D))| ≤ D^2`. -/
theorem selbergMajorant_Icc_modEq_approx {D q : ℕ} (hD : 1 ≤ D) (hq : 1 ≤ q)
    (hsm : coprime10Part q = 1) {A B : ℕ} (hAB : A ≤ B) (r : ℕ) :
    |(∑ m ∈ (Finset.Icc A B).filter (fun m => m ≡ r [MOD q]), selbergMajorant D m) -
      ((B - A + 1 : ℕ) : ℝ) / ((q : ℝ) * selbergG 10 D)| ≤ (D : ℝ) ^ 2 := by
  set S := selbergSet 10 D
  set P := (Finset.Icc A B).filter (fun m => m ≡ r [MOD q])
  -- Expand ν_D(m) = ∑ d₁ ∈ S, ∑ d₂ ∈ S, if lcm d₁ d₂ ∣ m then λ d₁ * λ d₂ else 0
  have hexpand : ∑ m ∈ P, selbergMajorant D m =
      ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        selbergWeight 10 D d₁ * selbergWeight 10 D d₂ *
          (((Finset.Icc A B).filter (fun m => m ≡ r [MOD q] ∧ Nat.lcm d₁ d₂ ∣ m)).card : ℝ) := by
    have hpt : ∀ m : ℕ, selbergMajorant D m =
        ∑ d₁ ∈ S, ∑ d₂ ∈ S,
          if Nat.lcm d₁ d₂ ∣ m then selbergWeight 10 D d₁ * selbergWeight 10 D d₂ else 0 := by
      intro m
      unfold selbergMajorant
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      by_cases h1 : d₁ ∣ m <;> by_cases h2 : d₂ ∣ m
      · have hlcm : Nat.lcm d₁ d₂ ∣ m := Nat.lcm_dvd h1 h2
        simp [h1, h2, hlcm]
      · have hlcm : ¬ Nat.lcm d₁ d₂ ∣ m := fun h => h2 (dvd_trans (Nat.dvd_lcm_right d₁ d₂) h)
        simp [h1, h2, hlcm]
      · have hlcm : ¬ Nat.lcm d₁ d₂ ∣ m := fun h => h1 (dvd_trans (Nat.dvd_lcm_left d₁ d₂) h)
        simp [h1, h2, hlcm]
      · have hlcm : ¬ Nat.lcm d₁ d₂ ∣ m := fun h => h1 (dvd_trans (Nat.dvd_lcm_left d₁ d₂) h)
        simp [h1, h2, hlcm]
    calc ∑ m ∈ P, selbergMajorant D m
        = ∑ m ∈ P, ∑ d₁ ∈ S, ∑ d₂ ∈ S,
            if Nat.lcm d₁ d₂ ∣ m then selbergWeight 10 D d₁ * selbergWeight 10 D d₂ else 0 :=
          Finset.sum_congr rfl fun m _ => hpt m
      _ = ∑ d₁ ∈ S, ∑ m ∈ P, ∑ d₂ ∈ S,
            if Nat.lcm d₁ d₂ ∣ m then selbergWeight 10 D d₁ * selbergWeight 10 D d₂ else 0 :=
          Finset.sum_comm
      _ = ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ m ∈ P,
            if Nat.lcm d₁ d₂ ∣ m then selbergWeight 10 D d₁ * selbergWeight 10 D d₂ else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ d₁ ∈ S, ∑ d₂ ∈ S,
            selbergWeight 10 D d₁ * selbergWeight 10 D d₂ *
              (((Finset.Icc A B).filter (fun m => m ≡ r [MOD q] ∧ Nat.lcm d₁ d₂ ∣ m)).card : ℝ) := by
          refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          congr 1; congr 1; congr 1
          ext m; simp [P, and_assoc]
  -- Exact main term via selberg_main_term_eq
  have hmain : ((B - A + 1 : ℕ) : ℝ) / ((q : ℝ) * selbergG 10 D) =
      ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        selbergWeight 10 D d₁ * selbergWeight 10 D d₂ *
          (((B - A + 1 : ℕ) : ℝ) / ((q * Nat.lcm d₁ d₂ : ℕ) : ℝ)) := by
    have hsmt := selberg_main_term_eq (q := 10) (D := D) hD
    have hrew : ((B - A + 1 : ℕ) : ℝ) / ((q : ℝ) * selbergG 10 D) =
        (((B - A + 1 : ℕ) : ℝ) / (q : ℝ)) * (1 / selbergG 10 D) := by ring
    rw [hrew, ← hsmt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    push_cast; ring
  rw [hexpand, hmain, ← Finset.sum_sub_distrib]
  have hdiff :
      ∑ d₁ ∈ S,
        ((∑ d₂ ∈ S, selbergWeight 10 D d₁ * selbergWeight 10 D d₂ *
            (((Finset.Icc A B).filter (fun m => m ≡ r [MOD q] ∧ Nat.lcm d₁ d₂ ∣ m)).card : ℝ)) -
         (∑ d₂ ∈ S, selbergWeight 10 D d₁ * selbergWeight 10 D d₂ *
            (((B - A + 1 : ℕ) : ℝ) / ((q * Nat.lcm d₁ d₂ : ℕ) : ℝ)))) =
      ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        selbergWeight 10 D d₁ * selbergWeight 10 D d₂ *
          ((((Finset.Icc A B).filter (fun m => m ≡ r [MOD q] ∧ Nat.lcm d₁ d₂ ∣ m)).card : ℝ) -
            ((B - A + 1 : ℕ) : ℝ) / ((q * Nat.lcm d₁ d₂ : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d₂ _ => by ring
  rw [hdiff]
  calc |∑ d₁ ∈ S, ∑ d₂ ∈ S,
          selbergWeight 10 D d₁ * selbergWeight 10 D d₂ *
            ((((Finset.Icc A B).filter (fun m => m ≡ r [MOD q] ∧ Nat.lcm d₁ d₂ ∣ m)).card : ℝ) -
              ((B - A + 1 : ℕ) : ℝ) / ((q * Nat.lcm d₁ d₂ : ℕ) : ℝ))|
      ≤ ∑ d₁ ∈ S, |∑ d₂ ∈ S,
          selbergWeight 10 D d₁ * selbergWeight 10 D d₂ *
            ((((Finset.Icc A B).filter (fun m => m ≡ r [MOD q] ∧ Nat.lcm d₁ d₂ ∣ m)).card : ℝ) -
              ((B - A + 1 : ℕ) : ℝ) / ((q * Nat.lcm d₁ d₂ : ℕ) : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d₁ ∈ S, ∑ d₂ ∈ S,
          |selbergWeight 10 D d₁ * selbergWeight 10 D d₂ *
            ((((Finset.Icc A B).filter (fun m => m ≡ r [MOD q] ∧ Nat.lcm d₁ d₂ ∣ m)).card : ℝ) -
              ((B - A + 1 : ℕ) : ℝ) / ((q * Nat.lcm d₁ d₂ : ℕ) : ℝ))| :=
        Finset.sum_le_sum fun d₁ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d₁ ∈ S, ∑ _d₂ ∈ S, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ?_
        have hd₁' := mem_selbergSet.mp hd₁
        have hd₂' := mem_selbergSet.mp hd₂
        have hlcm_pos : 1 ≤ Nat.lcm d₁ d₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
        have hlcm_cop10 : Nat.Coprime (Nat.lcm d₁ d₂) 10 := by
          have hdvd : Nat.lcm d₁ d₂ ∣ d₁ * d₂ := Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁)
          exact (hd₁'.2.2.2.mul_left hd₂'.2.2.2).coprime_dvd_left hdvd
        have hlcm_copq : Nat.Coprime (Nat.lcm d₁ d₂) q :=
          coprime_of_coprime_ten_of_smooth10 hq hsm hlcm_cop10
        have hcrt := card_Icc_modEq_dvd_approx hq hlcm_pos hlcm_copq hAB r
        have hw1 := abs_selbergWeight_le_one (q := 10) (D := D) hD d₁
        have hw2 := abs_selbergWeight_le_one (q := 10) (D := D) hD d₂
        rw [abs_mul, abs_mul]
        have hprod1 : |selbergWeight 10 D d₁| * |selbergWeight 10 D d₂| ≤ 1 :=
          (mul_le_mul hw1 hw2 (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
        exact (mul_le_mul hprod1 hcrt (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
    _ = (S.card : ℝ) ^ 2 := by simp [Finset.sum_const, sq]
    _ ≤ (D : ℝ) ^ 2 := by
        have hScard : S.card ≤ D := by
          have hsub : S ⊆ Finset.Icc 1 D := Finset.filter_subset _ _
          calc S.card ≤ (Finset.Icc 1 D).card := Finset.card_le_card hsub
            _ = D := by rw [Nat.card_Icc]; omega
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hScard) 2

/-- Upper bound on the number of `z`-rough integers in `Icc A B` congruent to `r [MOD q]`
with `coprime10Part q = 1`. -/
theorem card_rough_Icc_modEq_le {D z q A B r : ℕ} (hD : 1 ≤ D) (hDz : D < z)
    (hq : 1 ≤ q) (hsm : coprime10Part q = 1) (hAB : A ≤ B)
    (T : Finset ℕ)
    (hT : ∀ n ∈ T, n ∈ Finset.Icc A B ∧ n ≡ r [MOD q] ∧ ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p) :
    (T.card : ℝ) ≤ ((B - A + 1 : ℕ) : ℝ) / ((q : ℝ) * selbergG 10 D) + (D : ℝ) ^ 2 := by
  have hsub : T ⊆ (Finset.Icc A B).filter (fun m => m ≡ r [MOD q]) := fun n hn =>
    Finset.mem_filter.mpr ⟨(hT n hn).1, (hT n hn).2.1⟩
  have hle : (T.card : ℝ) ≤
      ∑ m ∈ (Finset.Icc A B).filter (fun m => m ≡ r [MOD q]), selbergMajorant D m := by
    calc (T.card : ℝ) = ∑ _m ∈ T, (1 : ℝ) := by simp
      _ = ∑ m ∈ T, selbergMajorant D m :=
          Finset.sum_congr rfl fun m hm => (selbergMajorant_eq_one_of_rough hD hDz (hT m hm).2.2).symm
      _ ≤ ∑ m ∈ (Finset.Icc A B).filter (fun m => m ≡ r [MOD q]), selbergMajorant D m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => selbergMajorant_nonneg D m
  have happ := selbergMajorant_Icc_modEq_approx hD hq hsm hAB r
  linarith [(abs_le.mp happ).2]

/-- Specialized `q = 1` version: upper bound on `z`-rough integers in `Icc A B`. -/
theorem card_rough_Icc_le {D z A B : ℕ} (hD : 1 ≤ D) (hDz : D < z) (hAB : A ≤ B)
    (T : Finset ℕ)
    (hT : ∀ n ∈ T, n ∈ Finset.Icc A B ∧ ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p) :
    (T.card : ℝ) ≤ ((B - A + 1 : ℕ) : ℝ) / selbergG 10 D + (D : ℝ) ^ 2 := by
  have hsm1 : coprime10Part 1 = 1 := by simp [coprime10Part, smooth10Part]
  have h := card_rough_Icc_modEq_le hD hDz (le_refl 1) hsm1 hAB (r := 0) T
    (fun n hn => ⟨(hT n hn).1, Nat.modEq_one, (hT n hn).2⟩)
  simpa using h

end SelbergMajorantAP

section AbelSummation

/-- Lipschitz bound on the complex exponential: `‖e θ₁ - e θ₂‖ ≤ 2 * π * |θ₁ - θ₂|`. -/
lemma norm_e_sub_e_le (θ₁ θ₂ : ℝ) : ‖e θ₁ - e θ₂‖ ≤ 2 * Real.pi * |θ₁ - θ₂| := by
  have hfac : e θ₁ - e θ₂ = e θ₂ * (e (θ₁ - θ₂) - 1) := by
    rw [mul_sub, mul_one, ← e_add, add_sub_cancel]
  rw [hfac, norm_mul, norm_e, one_mul]
  unfold e
  set x : ℝ := 2 * Real.pi * (θ₁ - θ₂)
  have harg : (2 : ℂ) * Real.pi * Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ) = (x : ℂ) * Complex.I := by
    dsimp [x]; push_cast; ring
  rw [harg, Complex.exp_mul_I]
  have hnorm_sq : ‖Complex.cos (x : ℂ) + Complex.sin (x : ℂ) * Complex.I - 1‖ ^ 2 =
      (2 * Real.sin (x / 2)) ^ 2 := by
    have hre : (Complex.cos (x : ℂ) + Complex.sin (x : ℂ) * Complex.I - 1).re = Real.cos x - 1 := by
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have him : (Complex.cos (x : ℂ) + Complex.sin (x : ℂ) * Complex.I - 1).im = Real.sin x := by
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hcs : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have h := Real.cos_two_mul' (x / 2)
      rw [show 2 * (x / 2) = x by ring] at h
      have hsc := Real.sin_sq_add_cos_sq (x / 2)
      linarith
    have hsc2 := Real.sin_sq_add_cos_sq x
    nlinarith only [hcs, hsc2]
  have hnorm_eq : ‖Complex.cos (x : ℂ) + Complex.sin (x : ℂ) * Complex.I - 1‖ = 2 * |Real.sin (x / 2)| := by
    have h1 := congrArg Real.sqrt hnorm_sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    exact h1
  rw [hnorm_eq]
  have hsin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  have hx : |x| = 2 * Real.pi * |θ₁ - θ₂| := by
    dsimp [x]; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  linarith

/-- **Abel summation for the Selberg majorant exponential sum**:
For any `1 ≤ D`, `U : ℕ`, `α : ℝ`:
`‖∑ m ∈ Icc 1 U, selbergMajorant D m * e (-α * m)‖ ≤`
`  (1 / selbergG 10 D) * ‖∑ m ∈ Icc 1 U, e (-α * m)‖ + D^2 * (1 + 2 * π * |α| * U)`. -/
theorem selbergMajorant_exp_sum_le {D : ℕ} (hD : 1 ≤ D) (U : ℕ) (α : ℝ) :
    ‖∑ m ∈ Finset.Icc 1 U, (selbergMajorant D m : ℂ) * e (-α * (m : ℝ))‖ ≤
      (1 / selbergG 10 D) * ‖∑ m ∈ Finset.Icc 1 U, e (-α * (m : ℝ))‖ +
        (D : ℝ) ^ 2 * (1 + 2 * Real.pi * |α| * (U : ℝ)) := by
  set G : ℝ := selbergG 10 D
  have hGpos : 0 < G := selbergG_pos hD
  let R : ℕ → ℝ := fun u => (∑ m ∈ Finset.Icc 1 u, selbergMajorant D m) - (u : ℝ) / G
  have hR_zero : R 0 = 0 := by simp [R]
  have hR_bd : ∀ u : ℕ, |R u| ≤ (D : ℝ) ^ 2 := by
    intro u
    cases u with
    | zero => rw [hR_zero, abs_zero]; positivity
    | succ u' =>
      have hsm1 : coprime10Part 1 = 1 := by simp [coprime10Part, smooth10Part]
      have happ := selbergMajorant_Icc_modEq_approx hD (le_refl 1) hsm1 (show 1 ≤ u' + 1 by omega) 0
      have hfilt : (Finset.Icc 1 (u' + 1)).filter (fun m => m ≡ 0 [MOD 1]) = Finset.Icc 1 (u' + 1) := by
        ext m; simp [Nat.modEq_one]
      rw [hfilt] at happ
      simpa [R, G, Nat.add_sub_cancel] using happ
  have hstep : ∀ m : ℕ, 1 ≤ m → selbergMajorant D m = 1 / G + (R m - R (m - 1)) := by
    intro m hm
    dsimp [R]
    have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m ∉ Finset.Icc 1 (m - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot]
    have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm, Nat.cast_one]
    rw [hm_cast]; ring
  -- Exact Abel identity on ∑_{m=1}^U (R m - R (m-1)) * e (-α * m)
  have habel : ∀ N : ℕ,
      ∑ m ∈ Finset.Icc 1 N, ((R m - R (m - 1) : ℝ) : ℂ) * e (-α * (m : ℝ)) =
        ((R N : ℝ) : ℂ) * e (-α * (N : ℝ)) +
          ∑ m ∈ Finset.Icc 1 (N - 1),
            ((R m : ℝ) : ℂ) * (e (-α * (m : ℝ)) - e (-α * ((m + 1 : ℕ) : ℝ))) := by
    intro N
    induction N with
    | zero => simp [hR_zero]
    | succ N ih =>
      have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : N + 1 ∉ Finset.Icc 1 N := by simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnot, ih]
      cases N with
      | zero => simp [hR_zero]
      | succ N' =>
        have hsplit2 : Finset.Icc 1 (N' + 1) = insert (N' + 1) (Finset.Icc 1 N') := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot2 : N' + 1 ∉ Finset.Icc 1 N' := by simp only [Finset.mem_Icc]; omega
        simp only [Nat.add_sub_cancel] at hsplit2 ⊢
        rw [hsplit2, Finset.sum_insert hnot2]
        push_cast; ring
  have hdecomp :
      ∑ m ∈ Finset.Icc 1 U, (selbergMajorant D m : ℂ) * e (-α * (m : ℝ)) =
        (((1 / G : ℝ) : ℂ) * ∑ m ∈ Finset.Icc 1 U, e (-α * (m : ℝ))) +
          ∑ m ∈ Finset.Icc 1 U, ((R m - R (m - 1) : ℝ) : ℂ) * e (-α * (m : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hstep m (Finset.mem_Icc.mp hm).1]
    push_cast; ring
  rw [hdecomp, habel U]
  have h1 : ‖(((1 / G : ℝ) : ℂ) * ∑ m ∈ Finset.Icc 1 U, e (-α * (m : ℝ)))‖ =
      (1 / G) * ‖∑ m ∈ Finset.Icc 1 U, e (-α * (m : ℝ))‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h2 : ‖((R U : ℝ) : ℂ) * e (-α * (U : ℝ))‖ ≤ (D : ℝ) ^ 2 := by
    rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hR_bd U
  have h3 : ‖∑ m ∈ Finset.Icc 1 (U - 1),
        ((R m : ℝ) : ℂ) * (e (-α * (m : ℝ)) - e (-α * ((m + 1 : ℕ) : ℝ)))‖ ≤
      (D : ℝ) ^ 2 * (2 * Real.pi * |α| * (U : ℝ)) := by
    calc ‖∑ m ∈ Finset.Icc 1 (U - 1),
            ((R m : ℝ) : ℂ) * (e (-α * (m : ℝ)) - e (-α * ((m + 1 : ℕ) : ℝ)))‖
        ≤ ∑ m ∈ Finset.Icc 1 (U - 1),
            ‖((R m : ℝ) : ℂ) * (e (-α * (m : ℝ)) - e (-α * ((m + 1 : ℕ) : ℝ)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Icc 1 (U - 1), ((D : ℝ) ^ 2 * (2 * Real.pi * |α|)) := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hlip := norm_e_sub_e_le (-α * (m : ℝ)) (-α * ((m + 1 : ℕ) : ℝ))
          have hsub : |-α * (m : ℝ) - (-α * ((m + 1 : ℕ) : ℝ))| = |α| := by
            push_cast; rw [show -α * (m : ℝ) - -α * ((m : ℝ) + 1) = α by ring]
          rw [hsub] at hlip
          exact mul_le_mul (hR_bd m) hlip (norm_nonneg _) (sq_nonneg _)
      _ = ((Finset.Icc 1 (U - 1)).card : ℝ) * ((D : ℝ) ^ 2 * (2 * Real.pi * |α|)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (U : ℝ) * ((D : ℝ) ^ 2 * (2 * Real.pi * |α|)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : (Finset.Icc 1 (U - 1)).card ≤ U := by rw [Nat.card_Icc]; omega
          exact_mod_cast hcard
      _ = (D : ℝ) ^ 2 * (2 * Real.pi * |α| * (U : ℝ)) := by ring
  have htri1 := norm_add_le
    (((1 / G : ℝ) : ℂ) * ∑ m ∈ Finset.Icc 1 U, e (-α * (m : ℝ)))
    (((R U : ℝ) : ℂ) * e (-α * (U : ℝ)) +
      ∑ m ∈ Finset.Icc 1 (U - 1),
        ((R m : ℝ) : ℂ) * (e (-α * (m : ℝ)) - e (-α * ((m + 1 : ℕ) : ℝ))))
  have htri2 := norm_add_le
    (((R U : ℝ) : ℂ) * e (-α * (U : ℝ)))
    (∑ m ∈ Finset.Icc 1 (U - 1),
      ((R m : ℝ) : ℂ) * (e (-α * (m : ℝ)) - e (-α * ((m + 1 : ℕ) : ℝ))))
  linarith

end AbelSummation

end Maynard2019PrimesMissingDecimalDigit
