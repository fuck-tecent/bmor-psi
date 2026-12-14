import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalBrunCore
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHybridFourier

/-!
# Brun Combinatorial Sieve Coupled with Maynard Type I (`50/77`) Level of Distribution

Couples `DecimalBrunCore` with `typeI_unweighted_error_50_over_77` (`DecimalHybridFourier.lean`)
via exact base-10 coprime-residue reduction to `digitSet10 a₀ (k - 1)`:
1. `digitSet10_coprime10_div_disc`: exact `typeIDisc` bridge for `#{n ∈ digitSet10 a₀ k : q ∣ n ∧ (n, 10) = 1}`.
2. `range_coprime10_div_card_diff`: exact `≤ 4` floor-rounding error for `#{n < 10^k : q ∣ n ∧ (n, 10) = 1}`.
3. `brun_upper_digitSet10_sum_le`: uniform upper bound for `z`-rough `digitSet10` sums up to `D ≤ (10^k)^(6445/10000)`.
4. `brun_harmanWeight_sum_le`: two-sided `≤ 10^(-10) * (9^k / k) * ∑ |c_d|/d + C_w * 9^k / k^3` bound for
   `siftSum (decimalHarmanWeight a₀ k) (10^k) d z₀` at `z₀ = ⌊(10^k)^(1/2000)⌋₊` up to `D ≤ (10^k)^(576/1000)`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators
open Finset

section CoprimeTenDivisorBridge

/-- Canonical residue `-m * 10⁻¹ (mod q)` for `Nat.Coprime q 10` and `q ≥ 1`. -/
noncomputable def modInvNeg10 (m q : ℕ) : ℤ :=
  if h : 1 ≤ q ∧ Nat.Coprime 10 q then
    -((m : ℤ) * ((Classical.choose (exists_mul_modEq_one_of_coprime h.1 h.2) : ℕ) : ℤ))
  else 0

/-- For `k ≥ 2`, `1 ≤ q`, `Nat.Coprime q 10`, and `m ∈ coprimeAllowedDigits10 a₀`, the count of
`n ∈ digitSet10 a₀ k` divisible by `q` with `n % 10 = m` equals the count of
`n' ∈ digitSet10 a₀ (k - 1)` satisfying `(q : ℤ) ∣ (n' : ℤ) - modInvNeg10 m q`. -/
lemma card_digitSet10_div_mod10_eq {a₀ k q m : ℕ} (_ha₀ : a₀ < 10) (hk : 2 ≤ k)
    (hq : 1 ≤ q) (hcop : Nat.Coprime q 10) (hm : m ∈ coprimeAllowedDigits10 a₀) :
    ((digitSet10 a₀ k).filter (fun n : ℕ => q ∣ n ∧ n % 10 = m)).card =
      ((digitSet10 a₀ (k - 1)).filter (fun n' : ℕ => (q : ℤ) ∣ (n' : ℤ) - modInvNeg10 m q)).card := by
  have hm_allow : m ∈ allowedDigits10 a₀ := (Finset.mem_filter.mp hm).1
  have hm_ne : m ≠ a₀ := (mem_allowedDigits10_iff.mp hm_allow).1
  have hm_lt10 : m < 10 := (mem_allowedDigits10_iff.mp hm_allow).2
  have h10_cop : Nat.Coprime 10 q := hcop.symm
  have hcond : 1 ≤ q ∧ Nat.Coprime 10 q := ⟨hq, h10_cop⟩
  set u : ℕ := Classical.choose (exists_mul_modEq_one_of_coprime hq h10_cop)
  have hu_spec := Classical.choose_spec (exists_mul_modEq_one_of_coprime hq h10_cop)
  have hu_mod : 10 * u ≡ 1 [MOD q] := hu_spec.2
  have hb_eq : modInvNeg10 m q = -((m : ℤ) * (u : ℤ)) := by
    unfold modInvNeg10; split_ifs; rfl
  have h10u_dvd : (q : ℤ) ∣ (10 : ℤ) * (u : ℤ) - 1 := by
    have hZ : ((10 * u : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD (q : ℤ)] := Int.natCast_modEq_iff.mpr hu_mod
    have := Int.ModEq.dvd hZ.symm
    simpa [Nat.cast_mul] using this
  have hpow : 10 ^ k = 10 * 10 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), pow_succ']
  refine Finset.card_bij (fun n _ => n / 10) ?_ ?_ ?_
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hdig, hqdvd, hmod⟩
    rcases mem_digitSet10_iff.mp hdig with ⟨hn_lt, hdigits⟩
    have hn_eq : n = 10 * (n / 10) + m := by rw [← hmod]; exact (Nat.div_add_mod n 10).symm
    refine Finset.mem_filter.mpr ⟨mem_digitSet10_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · omega
    · intro j hj
      have hdiv : n / 10 ^ (j + 1) = (n / 10) / 10 ^ j := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
      rw [← hdiv]
      exact hdigits (j + 1) (by omega)
    · rw [hb_eq, sub_neg_eq_add]
      have hqdvdZ : (q : ℤ) ∣ (10 : ℤ) * ((n / 10 : ℕ) : ℤ) + (m : ℤ) := by
        have h1 : (q : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hqdvd
        have h2 : (n : ℤ) = (10 : ℤ) * ((n / 10 : ℕ) : ℤ) + (m : ℤ) := by exact_mod_cast hn_eq
        rwa [← h2]
      have hmul_u : (q : ℤ) ∣ ((10 : ℤ) * (u : ℤ)) * ((n / 10 : ℕ) : ℤ) + (m : ℤ) * (u : ℤ) := by
        have := dvd_mul_of_dvd_right hqdvdZ (u : ℤ)
        have hrew : (u : ℤ) * ((10 : ℤ) * ((n / 10 : ℕ) : ℤ) + (m : ℤ)) =
            ((10 : ℤ) * (u : ℤ)) * ((n / 10 : ℕ) : ℤ) + (m : ℤ) * (u : ℤ) := by ring
        rwa [← hrew]
      have hsub : (q : ℤ) ∣ ((10 : ℤ) * (u : ℤ) - 1) * ((n / 10 : ℕ) : ℤ) :=
        dvd_mul_of_dvd_left h10u_dvd _
      have hdiff := dvd_sub hmul_u hsub
      have hrew2 : ((10 : ℤ) * (u : ℤ)) * ((n / 10 : ℕ) : ℤ) + (m : ℤ) * (u : ℤ) -
          ((10 : ℤ) * (u : ℤ) - 1) * ((n / 10 : ℕ) : ℤ) = ((n / 10 : ℕ) : ℤ) + (m : ℤ) * (u : ℤ) := by ring
      rwa [hrew2] at hdiff
  · intro n₁ hn₁ n₂ hn₂ heq
    have hm1 : n₁ % 10 = m := (Finset.mem_filter.mp hn₁).2.2
    have hm2 : n₂ % 10 = m := (Finset.mem_filter.mp hn₂).2.2
    have h1 := Nat.div_add_mod n₁ 10
    have h2 := Nat.div_add_mod n₂ 10
    omega
  · intro n' hn'
    rcases Finset.mem_filter.mp hn' with ⟨hdig', hqdvd'⟩
    rcases mem_digitSet10_iff.mp hdig' with ⟨hn'_lt, hdigits'⟩
    refine ⟨10 * n' + m, Finset.mem_filter.mpr ⟨mem_digitSet10_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · omega
    · intro j hj
      cases j with
      | zero => simp [Nat.add_mod, Nat.mod_eq_of_lt hm_lt10, hm_ne]
      | succ j =>
        have hdiv : (10 * n' + m) / 10 ^ (j + 1) = n' / 10 ^ j := by
          rw [pow_succ', ← Nat.div_div_eq_div_mul]
          have : (10 * n' + m) / 10 = n' := by omega
          rw [this]
        rw [hdiv]; exact hdigits' j (by omega)
    · rw [hb_eq, sub_neg_eq_add] at hqdvd'
      have hmul10 : (q : ℤ) ∣ (10 : ℤ) * ((n' : ℤ) + (m : ℤ) * (u : ℤ)) := dvd_mul_of_dvd_right hqdvd' 10
      have hm_sub : (q : ℤ) ∣ (m : ℤ) * ((10 : ℤ) * (u : ℤ) - 1) := dvd_mul_of_dvd_right h10u_dvd _
      have hdiff := dvd_sub hmul10 hm_sub
      have hrew : (10 : ℤ) * ((n' : ℤ) + (m : ℤ) * (u : ℤ)) - (m : ℤ) * ((10 : ℤ) * (u : ℤ) - 1) =
          ((10 * n' + m : ℕ) : ℤ) := by push_cast; ring
      rw [hrew] at hdiff
      exact Int.natCast_dvd_natCast.mp hdiff
    · omega
    · omega

/-- Exact `typeIDisc` bridge for `card {n ∈ digitSet10 a₀ k : q ∣ n ∧ Nat.Coprime n 10}`:
`|card - (card (coprimeAllowedDigits10 a₀)) * 9^(k - 1) / q| ≤ ∑ m ∈ coprimeAllowedDigits10 a₀, typeIDisc a₀ (k - 1) q (modInvNeg10 m q)`. -/
lemma digitSet10_coprime10_div_disc {a₀ k q : ℕ} (ha₀ : a₀ < 10) (hk : 2 ≤ k)
    (hq : 1 ≤ q) (hcop : Nat.Coprime q 10) :
    |(((digitSet10 a₀ k).filter (fun n => q ∣ n ∧ Nat.Coprime n 10)).card : ℝ) -
        ((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) / (q : ℝ)| ≤
      ∑ m ∈ coprimeAllowedDigits10 a₀, typeIDisc a₀ (k - 1) q (modInvNeg10 m q) := by
  have hmaps : ∀ n ∈ (digitSet10 a₀ k).filter (fun n => q ∣ n ∧ Nat.Coprime n 10),
      n % 10 ∈ coprimeAllowedDigits10 a₀ := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hdig, _, hncop⟩
    have hmod_ne : n % 10 ≠ a₀ := by
      have := (mem_digitSet10_iff.mp hdig).2 0 (by omega)
      simpa using this
    have hcop_mod : Nat.Coprime (n % 10) 10 := by
      unfold Nat.Coprime at hncop ⊢
      rw [← Nat.gcd_rec 10 n, Nat.gcd_comm]; exact hncop
    have hlt : n % 10 < 10 := Nat.mod_lt n (by norm_num)
    exact Finset.mem_filter.mpr ⟨mem_allowedDigits10_iff.mpr ⟨hmod_ne, hlt⟩, hcop_mod⟩
  have hcard_split :
      (((digitSet10 a₀ k).filter (fun n => q ∣ n ∧ Nat.Coprime n 10)).card : ℝ) =
      ∑ m ∈ coprimeAllowedDigits10 a₀,
        (((digitSet10 a₀ k).filter (fun n => q ∣ n ∧ n % 10 = m)).card : ℝ) := by
    have hnat : ((digitSet10 a₀ k).filter (fun n => q ∣ n ∧ Nat.Coprime n 10)).card =
        ∑ m ∈ coprimeAllowedDigits10 a₀,
          (((digitSet10 a₀ k).filter (fun n => q ∣ n ∧ Nat.Coprime n 10)).filter (fun n => n % 10 = m)).card := by
      rw [← Finset.card_eq_sum_card_fiberwise hmaps]
    rw [hnat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    congr 1; congr 1; ext n; simp only [Finset.mem_filter]
    have hm_cop : Nat.Coprime m 10 := (Finset.mem_filter.mp hm).2
    constructor
    · rintro ⟨⟨h1, h2, _⟩, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2, ?_⟩, h3⟩
      unfold Nat.Coprime; rw [Nat.gcd_comm, Nat.gcd_rec 10 n, h3]; exact hm_cop
  have hmain_split : ((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) / (q : ℝ) =
      ∑ _m ∈ coprimeAllowedDigits10 a₀, (9 : ℝ) ^ (k - 1) / (q : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hcard_split, hmain_split, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [card_digitSet10_div_mod10_eq ha₀ hk hq hcop hm]
  rfl

/-- Floor-rounding error bound for model count `#{n < 10^k : q ∣ n ∧ Nat.Coprime n 10}`:
`|# - 4 * 10^(k - 1) / q| ≤ 4` for `k ≥ 2`, `1 ≤ q`, `Nat.Coprime q 10`. -/
lemma range_coprime10_div_card_diff {k q : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q) (hcop : Nat.Coprime q 10) :
    |(((Finset.range (10 ^ k)).filter (fun n => q ∣ n ∧ Nat.Coprime n 10)).card : ℝ) -
        4 * ((10 ^ (k - 1) : ℕ) : ℝ) / (q : ℝ)| ≤ 4 := by
  set D4 : Finset ℕ := {1, 3, 7, 9}
  have hmaps : ∀ n ∈ (Finset.range (10 ^ k)).filter (fun n => q ∣ n ∧ Nat.Coprime n 10), n % 10 ∈ D4 := by
    intro n hn
    have hncop := (Finset.mem_filter.mp hn).2.2
    have hcop_mod : Nat.Coprime (n % 10) 10 := by
      unfold Nat.Coprime at hncop ⊢; rw [← Nat.gcd_rec 10 n, Nat.gcd_comm]; exact hncop
    have hlt : n % 10 < 10 := Nat.mod_lt n (by norm_num)
    have h4 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9 := by
      revert hcop_mod; generalize n % 10 = r at hlt ⊢; interval_cases r <;> decide
    rcases h4 with h | h | h | h <;> simp [D4, h]
  have hcard_split :
      (((Finset.range (10 ^ k)).filter (fun n => q ∣ n ∧ Nat.Coprime n 10)).card : ℝ) =
      ∑ m ∈ D4, (((Finset.range (10 ^ k)).filter (fun n => q ∣ n ∧ n % 10 = m)).card : ℝ) := by
    have hnat : ((Finset.range (10 ^ k)).filter (fun n => q ∣ n ∧ Nat.Coprime n 10)).card =
        ∑ m ∈ D4, (((Finset.range (10 ^ k)).filter (fun n => q ∣ n ∧ Nat.Coprime n 10)).filter (fun n => n % 10 = m)).card := by
      rw [← Finset.card_eq_sum_card_fiberwise hmaps]
    rw [hnat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    congr 1; congr 1; ext n; simp only [Finset.mem_filter]
    have hm_cop : Nat.Coprime m 10 := by
      rcases Finset.mem_insert.mp hm with rfl | hm
      · decide
      · rcases Finset.mem_insert.mp hm with rfl | hm
        · decide
        · rcases Finset.mem_insert.mp hm with rfl | hm
          · decide
          · rw [Finset.mem_singleton.mp hm]; decide
    exact ⟨fun ⟨⟨h1, h2, _⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ =>
      ⟨⟨h1, h2, by unfold Nat.Coprime; rw [Nat.gcd_comm, Nat.gcd_rec 10 n, h3]; exact hm_cop⟩, h3⟩⟩
  have hmain_split : 4 * ((10 ^ (k - 1) : ℕ) : ℝ) / (q : ℝ) =
      ∑ _m ∈ D4, ((10 ^ (k - 1) : ℕ) : ℝ) / (q : ℝ) := by
    have hc4 : D4.card = 4 := by decide
    rw [Finset.sum_const, hc4, nsmul_eq_mul]; ring
  rw [hcard_split, hmain_split, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpt : ∀ m ∈ D4,
      |(((Finset.range (10 ^ k)).filter (fun n => q ∣ n ∧ n % 10 = m)).card : ℝ) -
        ((10 ^ (k - 1) : ℕ) : ℝ) / (q : ℝ)| ≤ 1 := by
    intro m hm
    have hm_lt : m < 10 := by
      rcases Finset.mem_insert.mp hm with rfl | hm
      · norm_num
      · rcases Finset.mem_insert.mp hm with rfl | hm
        · norm_num
        · rcases Finset.mem_insert.mp hm with rfl | hm
          · norm_num
          · rw [Finset.mem_singleton.mp hm]; norm_num
    have h10_cop : Nat.Coprime 10 q := hcop.symm
    obtain ⟨u, _, hu_mod⟩ := exists_mul_modEq_one_of_coprime hq h10_cop
    set r : ℕ := (q - (m * u) % q) % q
    have hr_lt : r < q := Nat.mod_lt _ (by omega)
    have hpow : 10 ^ k = 10 * 10 ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), pow_succ']
    have hbij : ((Finset.range (10 ^ k)).filter (fun n => q ∣ n ∧ n % 10 = m)).card =
        ((Finset.range (10 ^ (k - 1))).filter (fun n' => n' % q = r)).card := by
      have h10uZ : (q : ℤ) ∣ (10 : ℤ) * (u : ℤ) - 1 := by
        have hZ : ((10 * u : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD (q : ℤ)] := Int.natCast_modEq_iff.mpr hu_mod
        simpa [Nat.cast_mul] using Int.ModEq.dvd hZ.symm
      have hr_mod : (r : ℤ) + (m : ℤ) * (u : ℤ) ≡ 0 [ZMOD (q : ℤ)] := by
        have hltq : (m * u) % q < q := Nat.mod_lt _ (by omega)
        have hnat_mod : r + m * u ≡ 0 [MOD q] := by
          dsimp [r]
          have h1 : (q - (m * u) % q) % q ≡ q - (m * u) % q [MOD q] := Nat.mod_modEq _ _
          have h2 : (q - (m * u) % q) % q + m * u ≡ (q - (m * u) % q) + m * u [MOD q] := h1.add_right _
          have h3 : (q - (m * u) % q) + m * u = (1 + (m * u) / q) * q := by
            have hdiv := Nat.div_add_mod (m * u) q
            have hmul : (1 + (m * u) / q) * q = q + q * ((m * u) / q) := by ring
            omega
          rw [h3] at h2
          exact h2.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left q _))
        have hZ := Int.natCast_modEq_iff.mpr hnat_mod
        simpa [Nat.cast_add, Nat.cast_mul] using hZ
      refine Finset.card_bij (fun n _ => n / 10) ?_ ?_ ?_
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hn_lt, hqdvd, hmod⟩
        rw [Finset.mem_range] at hn_lt
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        have hn_eq : (n : ℤ) = (10 : ℤ) * ((n / 10 : ℕ) : ℤ) + (m : ℤ) := by
          have := Nat.div_add_mod n 10; omega
        have hqdvdZ : (q : ℤ) ∣ (10 : ℤ) * ((n / 10 : ℕ) : ℤ) + (m : ℤ) :=
          hn_eq ▸ Int.natCast_dvd_natCast.mpr hqdvd
        have hsum0 : (q : ℤ) ∣ ((n / 10 : ℕ) : ℤ) + (m : ℤ) * (u : ℤ) := by
          have h1 := dvd_mul_of_dvd_right hqdvdZ (u : ℤ)
          have h2 := dvd_mul_of_dvd_left h10uZ ((n / 10 : ℕ) : ℤ)
          have h3 := dvd_sub h1 h2
          have hrew : (u : ℤ) * ((10 : ℤ) * ((n / 10 : ℕ) : ℤ) + (m : ℤ)) -
              ((10 : ℤ) * (u : ℤ) - 1) * ((n / 10 : ℕ) : ℤ) = ((n / 10 : ℕ) : ℤ) + (m : ℤ) * (u : ℤ) := by ring
          rwa [hrew] at h3
        have hr_dvd : (q : ℤ) ∣ (r : ℤ) + (m : ℤ) * (u : ℤ) := by
          have := Int.ModEq.dvd hr_mod.symm; simpa using this
        have hdiff := dvd_sub hsum0 hr_dvd
        have hrew2 : (((n / 10 : ℕ) : ℤ) + (m : ℤ) * (u : ℤ)) - ((r : ℤ) + (m : ℤ) * (u : ℤ)) =
            ((n / 10 : ℕ) : ℤ) - (r : ℤ) := by ring
        rw [hrew2] at hdiff
        have hme : n / 10 ≡ r [MOD q] := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (by
          have := dvd_neg.mpr hdiff; simpa using this))
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hr_lt] at hme
      · intro n₁ hn₁ n₂ hn₂ heq
        have hm1 := (Finset.mem_filter.mp hn₁).2.2
        have hm2 := (Finset.mem_filter.mp hn₂).2.2
        have := Nat.div_add_mod n₁ 10; have := Nat.div_add_mod n₂ 10; omega
      · intro n' hn'
        rcases Finset.mem_filter.mp hn' with ⟨hn'_lt, hmod⟩
        rw [Finset.mem_range] at hn'_lt
        refine ⟨10 * n' + m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, by omega⟩, by omega⟩
        have hnr : (q : ℤ) ∣ (n' : ℤ) - (r : ℤ) := by
          have hme : n' ≡ r [MOD q] := by rw [Nat.ModEq, hmod, Nat.mod_eq_of_lt hr_lt]
          have := Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hme).symm; simpa using this
        have hr_dvd : (q : ℤ) ∣ (r : ℤ) + (m : ℤ) * (u : ℤ) := by
          have := Int.ModEq.dvd hr_mod.symm; simpa using this
        have hsum := dvd_add hnr hr_dvd
        have hrew1 : ((n' : ℤ) - (r : ℤ)) + ((r : ℤ) + (m : ℤ) * (u : ℤ)) = (n' : ℤ) + (m : ℤ) * (u : ℤ) := by ring
        rw [hrew1] at hsum
        have h1 := dvd_mul_of_dvd_right hsum 10
        have h2 := dvd_mul_of_dvd_right h10uZ (m : ℤ)
        have h3 := dvd_sub h1 h2
        have hrew2 : (10 : ℤ) * ((n' : ℤ) + (m : ℤ) * (u : ℤ)) - (m : ℤ) * ((10 : ℤ) * (u : ℤ) - 1) =
            ((10 * n' + m : ℕ) : ℤ) := by push_cast; ring
        rw [hrew2] at h3
        exact Int.natCast_dvd_natCast.mp h3
    rw [hbij]
    -- Count of n' < N with n' % q = r is either N / q or N / q + 1, so within 1 of N / q!
    set N := 10 ^ (k - 1)
    have hcard_bounds : N / q ≤ ((Finset.range N).filter (fun n' => n' % q = r)).card ∧
        ((Finset.range N).filter (fun n' => n' % q = r)).card ≤ N / q + 1 := by
      have hlo : (Finset.range (N / q)).image (fun t => t * q + r) ⊆ (Finset.range N).filter (fun n' => n' % q = r) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
        rw [Finset.mem_range] at ht
        have hlt : t * q + r < N := by
          have h1 : (t + 1) * q ≤ (N / q) * q := Nat.mul_le_mul_right q (by omega)
          have h2 := Nat.div_mul_le_self N q
          nlinarith
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ?_⟩
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr_lt]
      have hhi : (Finset.range N).filter (fun n' => n' % q = r) ⊆ (Finset.range (N / q + 1)).image (fun t => t * q + r) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxN, hmod⟩
        rw [Finset.mem_range] at hxN
        refine Finset.mem_image.mpr ⟨x / q, Finset.mem_range.mpr ?_, ?_⟩
        · have : x / q ≤ N / q := Nat.div_le_div_right hxN.le; omega
        · rw [mul_comm, ← hmod]; exact Nat.div_add_mod x q
      have hinj : Function.Injective (fun t => t * q + r) := fun t₁ t₂ h => by
        have : t₁ * q = t₂ * q := by linarith
        exact Nat.eq_of_mul_eq_mul_right (by omega) this
      constructor
      · calc N / q = ((Finset.range (N / q)).image (fun t => t * q + r)).card := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
          _ ≤ _ := Finset.card_le_card hlo
      · calc _ ≤ ((Finset.range (N / q + 1)).image (fun t => t * q + r)).card := Finset.card_le_card hhi
          _ = N / q + 1 := by rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hdiv_lo : (N : ℝ) / (q : ℝ) - 1 < ((N / q : ℕ) : ℝ) := by
      have h1 : N < (N / q + 1) * q := by
        have := Nat.div_add_mod N q; have := Nat.mod_lt N (show 0 < q by omega); nlinarith
      have h1R : (N : ℝ) < (((N / q : ℕ) : ℝ) + 1) * (q : ℝ) := by exact_mod_cast h1
      rw [sub_lt_iff_lt_add]; exact (div_lt_iff₀ (by exact_mod_cast hq)).mpr h1R
    have hdiv_hi : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hq)]; exact_mod_cast Nat.div_mul_le_self N q
    have hcl : ((N / q : ℕ) : ℝ) ≤ (((Finset.range N).filter (fun n' => n' % q = r)).card : ℝ) :=
      by exact_mod_cast hcard_bounds.1
    have hch : (((Finset.range N).filter (fun n' => n' % q = r)).card : ℝ) ≤ ((N / q : ℕ) : ℝ) + 1 :=
      by exact_mod_cast hcard_bounds.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc ∑ m ∈ D4, |(((Finset.range (10 ^ k)).filter (fun n => q ∣ n ∧ n % 10 = m)).card : ℝ) -
          ((10 ^ (k - 1) : ℕ) : ℝ) / (q : ℝ)|
      ≤ ∑ _m ∈ D4, (1 : ℝ) := Finset.sum_le_sum hpt
    _ = 4 := by simp [D4]

end CoprimeTenDivisorBridge

section BrunSieveTheorems

/-- Unique factorization of `d * ∏ p ∈ T, p` when `isRough z_sep d` and `T ⊆ primesCoprime10 z_sep`. -/
lemma mul_prod_primes_injOn {z_sep : ℕ} {D_set : Finset ℕ} {T_set : Finset (Finset ℕ)}
    (hD : ∀ d ∈ D_set, 1 ≤ d ∧ isRough z_sep d)
    (hT : ∀ T ∈ T_set, T ⊆ primesCoprime10 z_sep) :
    Set.InjOn (fun x : ℕ × Finset ℕ => x.1 * ∏ p ∈ x.2, p) ((D_set ×ˢ T_set : Finset _) : Set (ℕ × Finset ℕ)) := by
  intro x hx y hy heq
  rcases Finset.mem_product.mp hx with ⟨hxD, hxT⟩
  rcases Finset.mem_product.mp hy with ⟨hyD, hyT⟩
  dsimp only at heq
  have hx1 := (hD x.1 hxD).1; have hxr := (hD x.1 hxD).2
  have hy1 := (hD y.1 hyD).1; have hyr := (hD y.1 hyD).2
  have hxT' := hT x.2 hxT; have hyT' := hT y.2 hyT
  have hpx_pos : 0 < ∏ p ∈ x.2, p := Finset.prod_pos fun p hp => (mem_primesCoprime10.mp (hxT' hp)).2.2.1.pos
  have hpy_pos : 0 < ∏ p ∈ y.2, p := Finset.prod_pos fun p hp => (mem_primesCoprime10.mp (hyT' hp)).2.2.1.pos
  have hcop_x : Nat.Coprime x.1 (∏ p ∈ x.2, p) :=
    Nat.coprime_prod_right_iff.mpr fun p hp => by
      have hp_p := (mem_primesCoprime10.mp (hxT' hp)).2.2.1
      have hp_lt := (mem_primesCoprime10.mp (hxT' hp)).2.1
      exact (hp_p.coprime_iff_not_dvd.mpr fun hdvd => by have := hxr p hp_p hdvd; omega).symm
  have hcop_y : Nat.Coprime y.1 (∏ p ∈ y.2, p) :=
    Nat.coprime_prod_right_iff.mpr fun p hp => by
      have hp_p := (mem_primesCoprime10.mp (hyT' hp)).2.2.1
      have hp_lt := (mem_primesCoprime10.mp (hyT' hp)).2.1
      exact (hp_p.coprime_iff_not_dvd.mpr fun hdvd => by have := hyr p hp_p hdvd; omega).symm
  have hcop_xy : Nat.Coprime x.1 (∏ p ∈ y.2, p) :=
    Nat.coprime_prod_right_iff.mpr fun p hp => by
      have hp_p := (mem_primesCoprime10.mp (hyT' hp)).2.2.1
      have hp_lt := (mem_primesCoprime10.mp (hyT' hp)).2.1
      exact (hp_p.coprime_iff_not_dvd.mpr fun hdvd => by have := hxr p hp_p hdvd; omega).symm
  have hcop_yx : Nat.Coprime y.1 (∏ p ∈ x.2, p) :=
    Nat.coprime_prod_right_iff.mpr fun p hp => by
      have hp_p := (mem_primesCoprime10.mp (hxT' hp)).2.2.1
      have hp_lt := (mem_primesCoprime10.mp (hxT' hp)).2.1
      exact (hp_p.coprime_iff_not_dvd.mpr fun hdvd => by have := hyr p hp_p hdvd; omega).symm
  have hdvd1 : x.1 ∣ y.1 := hcop_xy.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right x.1 _)
  have hdvd2 : y.1 ∣ x.1 := hcop_yx.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right y.1 _)
  have h1 : x.1 = y.1 := Nat.dvd_antisymm hdvd1 hdvd2
  rw [h1] at heq
  have hprod : ∏ p ∈ x.2, p = ∏ p ∈ y.2, p := Nat.eq_of_mul_eq_mul_left (by omega) heq
  have h2 : x.2 = y.2 := prod_primes_injOn (fun p hp => (mem_primesCoprime10.mp hp).2.2.1)
    (Finset.mem_powerset.mpr hxT') (Finset.mem_powerset.mpr hyT') hprod
  exact Prod.ext h1 h2

/-- Rewrite `∑ n ∈ siftSet (10^k) d z, if d * n ∈ digitSet10 a₀ k then 1 else 0` over multiples `m = d * n < 10^k`. -/
lemma sum_siftSet_eq_sum_range_div {Y d z : ℕ} (hd : 1 ≤ d) (f : ℕ → ℝ) :
    ∑ n ∈ siftSet Y d z, f (d * n) =
      ∑ m ∈ (Finset.range Y).filter (fun m => d ∣ m ∧ 1 ≤ m ∧ isRough z (m / d)), f m := by
  refine Finset.sum_bij (fun n _ => d * n) ?_ ?_ ?_ ?_
  · intro n hn
    rcases mem_siftSet.mp hn with ⟨hn1, _, hdn, hr⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hdn, ⟨n, rfl⟩, by nlinarith, ?_⟩
    rwa [Nat.mul_div_cancel_left n (by omega)]
  · intro n₁ _ n₂ _ heq; exact Nat.eq_of_mul_eq_mul_left (by omega) heq
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmY, ⟨n, rfl⟩, h1, hr⟩
    rw [Finset.mem_range] at hmY
    rw [Nat.mul_div_cancel_left n (by omega)] at hr
    have hnY : n < Y := lt_of_le_of_lt (Nat.le_mul_of_pos_left n (by omega)) hmY
    refine ⟨n, mem_siftSet.mpr ⟨by nlinarith, hnY, hmY, hr⟩, rfl⟩
  · intro _ _; rfl

/-- Helper: if `Nat.Coprime q 10`, `1 ≤ d`, `d ∣ m`, `1 ≤ m`, `isRough z (m / d)`, and `11 ≤ z`,
then `Nat.Coprime (m / d) 10` (and if `Nat.Coprime d 10`, then `Nat.Coprime m 10`). -/
lemma coprime10_of_isRough {z n : ℕ} (hz : 11 ≤ z) (hr : isRough z n) : Nat.Coprime n 10 := by
  refine Nat.coprime_of_dvd fun p hpp hpn hp10 => ?_
  have h1 := hr p hpp hpn
  have h2 := Nat.le_of_dvd (by norm_num) hp10
  omega

/-- Helper: bound `∑ d ∈ D_set, ∑ T ∈ T_set, (∑ m ∈ coprimeAllowedDigits10 a₀, typeIDisc a₀ (k-1) (d * ∏ T) (modInvNeg10 m (d * ∏ T)))`
using `typeI_unweighted_error_50_over_77` at `k - 1`. -/
private lemma sum_prod_typeIDisc_le {a₀ k z_sep D_tot : ℕ} (ha₀ : a₀ < 10)
    (_hD_tot : 1 ≤ D_tot) (D_set : Finset ℕ) (T_set : Finset (Finset ℕ))
    (hD : ∀ d ∈ D_set, 1 ≤ d ∧ isRough z_sep d ∧ Nat.Coprime d 10)
    (hT : ∀ T ∈ T_set, T ⊆ primesCoprime10 z_sep)
    (hprod_le : ∀ d ∈ D_set, ∀ T ∈ T_set, d * ∏ p ∈ T, p ≤ D_tot)
    (hTypeI : ∀ b : ℕ → ℤ,
      ∑ q ∈ (Finset.Icc 1 D_tot).filter (fun q => Nat.Coprime q 10),
        typeIDisc a₀ (k - 1) q (b q) ≤ (9 : ℝ) ^ (k - 1) / ((k - 1 : ℕ) : ℝ) ^ 4) :
    ∑ d ∈ D_set, ∑ T ∈ T_set,
      ∑ m ∈ coprimeAllowedDigits10 a₀,
        typeIDisc a₀ (k - 1) (d * ∏ p ∈ T, p) (modInvNeg10 m (d * ∏ p ∈ T, p)) ≤
      4 * ((9 : ℝ) ^ (k - 1) / ((k - 1 : ℕ) : ℝ) ^ 4) := by
  rw [← Finset.sum_product', Finset.sum_comm]
  have hcard4 : ((coprimeAllowedDigits10 a₀).card : ℝ) ≤ 4 :=
    by exact_mod_cast (card_coprimeAllowedDigits10_bounds ha₀).2
  calc ∑ m ∈ coprimeAllowedDigits10 a₀,
        ∑ x ∈ D_set ×ˢ T_set, typeIDisc a₀ (k - 1) (x.1 * ∏ p ∈ x.2, p) (modInvNeg10 m (x.1 * ∏ p ∈ x.2, p))
      ≤ ∑ _m ∈ coprimeAllowedDigits10 a₀, ((9 : ℝ) ^ (k - 1) / ((k - 1 : ℕ) : ℝ) ^ 4) := by
        refine Finset.sum_le_sum fun m _ => ?_
        have hinj := mul_prod_primes_injOn (fun d hd => ⟨(hD d hd).1, (hD d hd).2.1⟩) hT
        have himg : ∑ x ∈ D_set ×ˢ T_set,
              typeIDisc a₀ (k - 1) (x.1 * ∏ p ∈ x.2, p) (modInvNeg10 m (x.1 * ∏ p ∈ x.2, p)) =
            ∑ q ∈ (D_set ×ˢ T_set).image (fun x => x.1 * ∏ p ∈ x.2, p),
              typeIDisc a₀ (k - 1) q (modInvNeg10 m q) :=
          (Finset.sum_image (f := fun q => typeIDisc a₀ (k - 1) q (modInvNeg10 m q)) hinj).symm
        rw [himg]
        have hsub : (D_set ×ˢ T_set).image (fun x => x.1 * ∏ p ∈ x.2, p) ⊆
            (Finset.Icc 1 D_tot).filter (fun q => Nat.Coprime q 10) := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨⟨d, T⟩, hx, rfl⟩
          rcases Finset.mem_product.mp hx with ⟨hd, hTm⟩
          have hd1 := (hD d hd).1
          have hTpos : 1 ≤ ∏ p ∈ T, p := Finset.prod_pos fun p hp => (mem_primesCoprime10.mp (hT T hTm hp)).2.2.1.pos
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hTpos, hprod_le d hd T hTm⟩, ?_⟩
          exact (hD d hd).2.2.mul_left (prod_coprime10_of_subset_primesCoprime10 (hT T hTm))
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _).trans
          (hTypeI (fun q => modInvNeg10 m q))
    _ = ((coprimeAllowedDigits10 a₀).card : ℝ) * ((9 : ℝ) ^ (k - 1) / ((k - 1 : ℕ) : ℝ) ^ 4) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * ((9 : ℝ) ^ (k - 1) / ((k - 1 : ℕ) : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_right hcard4 (by positivity)

/-- **Uniform Brun Upper Bound for `digitSet10` Rough Sums up to `D ≤ (10^k)^(6445/10000)`**:
Used to bound ALL diagonal bucket terms in Type II and Type I cleanly in physical space! -/
theorem brun_upper_digitSet10_sum_le {a₀ : ℕ} (ha₀ : a₀ < 10) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      ∀ (D_max z : ℕ) (C_w : ℝ) (c_d : ℕ → ℝ),
        0 ≤ C_w →
        (D_max : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((6445 : ℝ) / 10000) →
        ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ) →
        (∀ d ∈ Finset.Icc 1 D_max, 0 ≤ c_d d ∧ c_d d ≤ C_w) →
        (∀ d ∈ Finset.Icc 1 D_max, c_d d ≠ 0 → isRough z d) →
        ∑ d ∈ Finset.Icc 1 D_max,
          c_d d * ∑ n ∈ siftSet (10 ^ k) d z, (if d * n ∈ digitSet10 a₀ k then (1 : ℝ) else 0) ≤
          (10 : ℝ) ^ 9 * ((9 : ℝ) ^ k / (k : ℝ)) * (∑ d ∈ Finset.Icc 1 D_max, c_d d / (d : ℝ)) +
            C_w * (9 : ℝ) ^ k / (k : ℝ) ^ 3 := by
  classical
  obtain ⟨C₀, hC₀20, hC₀_blk⟩ := exists_brun_base_cutoff
  obtain ⟨k_tI, hk_tI1, hTypeI⟩ := typeI_unweighted_error_50_over_77 ha₀ 4
  set P₀ : ℕ := ∏ p ∈ primesCoprime10 C₀, p
  obtain ⟨K_z, hK_z⟩ := eventually_poly_le_pow10_rpow ((max C₀ 10000 : ℕ) : ℝ) 0 (show (0 : ℝ) < 1 / 15000 by norm_num)
  obtain ⟨K_D, hK_D⟩ := eventually_poly_le_pow10_rpow (100 * (P₀ : ℝ) + 100) 10
    (show (0 : ℝ) < (50 : ℝ) / 77 - (6445 : ℝ) / 10000 - (40 : ℝ) / 15000 by norm_num)
  refine ⟨max (max (k_tI + 10) K_z) (max K_D 100000), fun k hk D_max z C_w c_d hCw hD_max hz hc_bd hc_rough => ?_⟩
  have hk_tI : k_tI ≤ k - 1 := by have : k_tI + 10 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk; omega
  have hk_z : K_z ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk_D : K_D ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk100k : 100000 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  set z_up : ℕ := ⌊X ^ ((1 : ℝ) / 15000)⌋₊
  have hz_up_ge : max C₀ 10000 ≤ z_up := by
    have h1 : ((max C₀ 10000 : ℕ) : ℝ) ≤ X ^ ((1 : ℝ) / 15000) := by
      have h := hK_z k hk_z; dsimp [X]; simpa using h
    exact Nat.le_floor h1
  have hz_up_geC₀ : C₀ ≤ z_up := le_trans (le_max_left _ _) hz_up_ge
  have hz_up_10k : 10000 ≤ z_up := le_trans (le_max_right _ _) hz_up_ge
  have hz_up_le_z : z_up ≤ z := by
    have h1 : (z_up : ℝ) ≤ X ^ ((1 : ℝ) / 15000) := Nat.floor_le (by positivity)
    have h2 : X ^ ((1 : ℝ) / 15000) ≤ X ^ ((1 : ℝ) / 2500) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    exact_mod_cast (h1.trans h2).trans hz
  set D_set : Finset ℕ := (Finset.Icc 1 D_max).filter (fun d => c_d d ≠ 0)
  have hD_prop : ∀ d ∈ D_set, 1 ≤ d ∧ isRough z_up d ∧ Nat.Coprime d 10 := fun d hd => by
    rcases Finset.mem_filter.mp hd with ⟨hdI, hne⟩
    have hr := hc_rough d hdI hne
    have hrz : isRough z_up d := isRough_of_le hz_up_le_z hr
    exact ⟨(Finset.mem_Icc.mp hdI).1, hrz, coprime10_of_isRough (by omega) hrz⟩
  set U_set := brunUpperSets C₀ z_up 8
  -- Pointwise upper bound for each d ∈ D_set using brun_indicator_sandwich at (C₀, z_up, b = 8)
  have hpt_d : ∀ d ∈ D_set,
      ∑ n ∈ siftSet (10 ^ k) d z, (if d * n ∈ digitSet10 a₀ k then (1 : ℝ) else 0) ≤
        ∑ T ∈ U_set, (-1 : ℝ) ^ T.card *
          (((digitSet10 a₀ k).filter (fun m => (d * ∏ p ∈ T, p) ∣ m ∧ Nat.Coprime m 10)).card : ℝ) := by
    intro d hd
    have hd1 := (hD_prop d hd).1
    have hdcop := (hD_prop d hd).2.2
    rw [sum_siftSet_eq_sum_range_div hd1 (fun m => if m ∈ digitSet10 a₀ k then (1 : ℝ) else 0)]
    have hsub : (Finset.range (10 ^ k)).filter (fun m => d ∣ m ∧ 1 ≤ m ∧ isRough z (m / d)) ⊆
        (digitSet10 a₀ k).filter (fun m => d ∣ m ∧ Nat.Coprime m 10) ∪
          ((Finset.range (10 ^ k)).filter (fun m => ¬ m ∈ digitSet10 a₀ k)) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmR, hdm, _, hrm⟩
      by_cases hdig : m ∈ digitSet10 a₀ k
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hdig, hdm, ?_⟩)
        rcases hdm with ⟨n, rfl⟩
        rw [Nat.mul_div_cancel_left n (by omega)] at hrm
        exact hdcop.mul_left (coprime10_of_isRough (by omega) (isRough_of_le hz_up_le_z hrm))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmR, hdig⟩)
    -- Bound LHS directly by ∑ m ∈ (digitSet10 a₀ k).filter (d ∣ m ∧ Coprime m 10), (if isRough z_up (m/d) then 1 else 0)
    have hstep1 :
        ∑ m ∈ (Finset.range (10 ^ k)).filter (fun m => d ∣ m ∧ 1 ≤ m ∧ isRough z (m / d)),
          (if m ∈ digitSet10 a₀ k then (1 : ℝ) else 0) ≤
        ∑ m ∈ (digitSet10 a₀ k).filter (fun m => d ∣ m ∧ Nat.Coprime m 10),
          (if isRough z_up (m / d) then (1 : ℝ) else 0) := by
      rw [← Finset.sum_filter]
      have hsub2 : ((Finset.range (10 ^ k)).filter (fun m => d ∣ m ∧ 1 ≤ m ∧ isRough z (m / d))).filter
          (fun m => m ∈ digitSet10 a₀ k) ⊆
          ((digitSet10 a₀ k).filter (fun m => d ∣ m ∧ Nat.Coprime m 10)).filter (fun m => isRough z_up (m / d)) := by
        intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hm1, hdig⟩
        rcases Finset.mem_filter.mp hm1 with ⟨_, hdm, _, hrm⟩
        have hrz := isRough_of_le hz_up_le_z hrm
        rcases hdm with ⟨n, rfl⟩
        rw [Nat.mul_div_cancel_left n (by omega)] at hrz
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hdig, ⟨n, rfl⟩,
          hdcop.mul_left (coprime10_of_isRough (by omega) hrz)⟩, ?_⟩
        rwa [Nat.mul_div_cancel_left n (by omega)]
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => by norm_num
    refine hstep1.trans ?_
    have hstep2 :
        ∑ m ∈ (digitSet10 a₀ k).filter (fun m => d ∣ m ∧ Nat.Coprime m 10),
          (if isRough z_up (m / d) then (1 : ℝ) else 0) ≤
        ∑ m ∈ (digitSet10 a₀ k).filter (fun m => d ∣ m ∧ Nat.Coprime m 10),
          ∑ T ∈ U_set, if (∏ p ∈ T, p) ∣ (m / d) then (-1 : ℝ) ^ T.card else 0 := by
      refine Finset.sum_le_sum fun m hm => ?_
      rcases Finset.mem_filter.mp hm with ⟨_, ⟨n, rfl⟩, hcop_dn⟩
      rw [Nat.mul_div_cancel_left n (by omega)]
      exact (brun_indicator_sandwich (C₀ := C₀) (z := z_up) (b := 8) (by omega) (by omega)
        (Nat.coprime_mul_iff_left.mp hcop_dn).2).2
    refine hstep2.trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1; congr 1; congr 1
    ext m; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hdig, ⟨n, rfl⟩, hcop⟩, hdvd⟩
      rw [Nat.mul_div_cancel_left n (by omega)] at hdvd
      rcases hdvd with ⟨r, rfl⟩
      exact ⟨hdig, ⟨r, by ring⟩, hcop⟩
    · rintro ⟨hdig, ⟨r, rfl⟩, hcop⟩
      refine ⟨⟨hdig, ⟨(∏ p ∈ T, p) * r, by ring⟩, hcop⟩, ?_⟩
      have hrew : d * (∏ p ∈ T, p) * r = d * ((∏ p ∈ T, p) * r) := by ring
      rw [hrew, Nat.mul_div_cancel_left _ (by omega)]
      exact dvd_mul_right _ _
  -- Bound the product d * ∏ T ≤ D_tot ≤ (10^(k-1))^(50/77) / (k-1)^10
  set D_tot : ℕ := max 1 (D_max * P₀ * z_up ^ 40)
  have hD_tot_pos : 1 ≤ D_tot := le_max_left 1 _
  have hprod_le : ∀ d ∈ D_set, ∀ T ∈ U_set, d * ∏ p ∈ T, p ≤ D_tot := fun d hd T hT => by
    have hd_le : d ≤ D_max := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
    have hT_mem : T ∈ (primesCoprime10 z_up).powerset ∧ brunUpperPred C₀ z_up 8 T :=
      (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hT
    have hprod_T := prod_le_of_card_blocks_le (C₀ := C₀) (z := z_up) (b := 8) (by omega) (by omega)
      (Finset.mem_powerset.mp hT_mem.1) hT_mem.2
    have hbase_le_P₀ : ∏ p ∈ brunBaseBlock C₀ z_up, p ≤ P₀ := by
      have hsub : brunBaseBlock C₀ z_up ⊆ primesCoprime10 C₀ := fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hpz, hpC⟩
        rcases mem_primesCoprime10.mp hpz with ⟨h1, _, h3, h4, h5⟩
        exact mem_primesCoprime10.mpr ⟨h1, hpC, h3, h4, h5⟩
      exact Nat.le_of_dvd (Finset.prod_pos fun p hp => (mem_primesCoprime10.mp hp).2.2.1.pos)
        (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    have hT_nat : ∏ p ∈ T, p ≤ P₀ * z_up ^ 40 := by
      have hR : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ (P₀ : ℝ) * (z_up : ℝ) ^ 40 :=
        hprod_T.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hbase_le_P₀) (by positivity))
      exact_mod_cast hR
    exact le_trans (Nat.mul_le_mul hd_le hT_nat) (by rw [← mul_assoc]; exact le_max_right 1 _)
  have hD_tot_le : (D_tot : ℝ) ≤ ((10 ^ (k - 1) : ℕ) : ℝ) ^ ((50 : ℝ) / 77) / ((k - 1 : ℕ) : ℝ) ^ (4 + 6) := by
    have h10km1 : X / 10 = ((10 ^ (k - 1) : ℕ) : ℝ) := by
      dsimp [X]; conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), pow_succ]
      push_cast; ring
    have hXkm1_rpow : ((10 ^ (k - 1) : ℕ) : ℝ) ^ ((50 : ℝ) / 77) ≥ X ^ ((50 : ℝ) / 77) / 10 := by
      rw [← h10km1, Real.div_rpow hXpos.le (by norm_num)]
      have h10p : (10 : ℝ) ^ ((50 : ℝ) / 77) ≤ 10 := by
        calc (10 : ℝ) ^ ((50 : ℝ) / 77) ≤ (10 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 10 := Real.rpow_one 10
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) h10p
    have hKD_bd : (100 * (P₀ : ℝ) + 100) * (k : ℝ) ^ 10 ≤
        X ^ ((50 : ℝ) / 77 - (6445 : ℝ) / 10000 - (40 : ℝ) / 15000) := hK_D k hk_D
    have hD_prod_le : (D_tot : ℝ) ≤ ((P₀ : ℝ) + 1) * X ^ ((6445 : ℝ) / 10000 + (40 : ℝ) / 15000) := by
      have hz40 : (z_up : ℝ) ^ 40 ≤ X ^ ((40 : ℝ) / 15000) := by
        have h1 : (z_up : ℝ) ≤ X ^ ((1 : ℝ) / 15000) := Nat.floor_le (by positivity)
        calc (z_up : ℝ) ^ 40 ≤ (X ^ ((1 : ℝ) / 15000)) ^ (40 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 40
          _ = X ^ ((40 : ℝ) / 15000) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; norm_num
      dsimp [D_tot]
      rcases le_total 1 (D_max * P₀ * z_up ^ 40) with hle | hle
      · rw [max_eq_right hle]; push_cast
        calc (D_max : ℝ) * (P₀ : ℝ) * (z_up : ℝ) ^ 40
            ≤ X ^ ((6445 : ℝ) / 10000) * (P₀ : ℝ) * X ^ ((40 : ℝ) / 15000) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hD_max (Nat.cast_nonneg _)) hz40 (by positivity) (by positivity)
          _ = (P₀ : ℝ) * (X ^ ((6445 : ℝ) / 10000) * X ^ ((40 : ℝ) / 15000)) := by ring
          _ ≤ ((P₀ : ℝ) + 1) * X ^ ((6445 : ℝ) / 10000 + (40 : ℝ) / 15000) := by
              rw [← Real.rpow_add hXpos]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · rw [max_eq_left hle, Nat.cast_one]
        have h1 : (1 : ℝ) ≤ ((P₀ : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) P₀]
        have h2 : (1 : ℝ) ≤ X ^ ((6445 : ℝ) / 10000 + (40 : ℝ) / 15000) := Real.one_le_rpow hX1 (by norm_num)
        nlinarith
    rw [le_div_iff₀ (by exact_mod_cast pow_pos (show 0 < k - 1 by omega) 10)]
    have hk_le : ((k - 1 : ℕ) : ℝ) ^ 10 ≤ (k : ℝ) ^ 10 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le k 1) 10
    calc (D_tot : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (4 + 6)
        ≤ (((P₀ : ℝ) + 1) * X ^ ((6445 : ℝ) / 10000 + (40 : ℝ) / 15000)) * (k : ℝ) ^ 10 :=
          mul_le_mul hD_prod_le hk_le (by positivity) (by positivity)
      _ = (((P₀ : ℝ) + 1) * (k : ℝ) ^ 10) * X ^ ((6445 : ℝ) / 10000 + (40 : ℝ) / 15000) := by ring
      _ ≤ (X ^ ((50 : ℝ) / 77 - (6445 : ℝ) / 10000 - (40 : ℝ) / 15000) / 10) *
            X ^ ((6445 : ℝ) / 10000 + (40 : ℝ) / 15000) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h10 : 10 * (((P₀ : ℝ) + 1) * (k : ℝ) ^ 10) ≤ (100 * (P₀ : ℝ) + 100) * (k : ℝ) ^ 10 := by
            nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 10, Nat.cast_nonneg (α := ℝ) P₀]
          linarith
      _ = X ^ ((50 : ℝ) / 77) / 10 := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add hXpos]; congr 2; ring
      _ ≤ ((10 ^ (k - 1) : ℕ) : ℝ) ^ ((50 : ℝ) / 77) := hXkm1_rpow
  -- Split each T-term into main term (card (coprimeAllowedDigits10 a₀)) * 9^(k-1) / (d * ∏ T) + typeIDisc error
  have hmain_U : ∑ T ∈ U_set, (-1 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ)) ≤ 2 * (10 : ℝ) ^ 6 / (k : ℝ) := by
    have h1 := brun_upper_main_sum_le (C₀ := C₀) (z := z_up) (b := 8) (by omega) (by omega) (by omega)
      (hC₀_blk z_up hz_up_geC₀)
    refine h1.trans ?_
    -- Bound Real.log ((z_up - 1) / 10) ≥ k / 30000
    have hlog_ge : (k : ℝ) / 30000 ≤ Real.log (((z_up - 1 : ℕ) : ℝ) / 10) := by
      have hz_ge : X ^ ((1 : ℝ) / 30000) ≤ ((z_up - 1 : ℕ) : ℝ) / 10 := by
        have hfl := Nat.lt_floor_add_one (X ^ ((1 : ℝ) / 15000))
        have hsq : X ^ ((1 : ℝ) / 15000) = X ^ ((1 : ℝ) / 30000) * X ^ ((1 : ℝ) / 30000) := by
          rw [← Real.rpow_add hXpos]; congr 1; norm_num
        have h30k : (100 : ℝ) ≤ X ^ ((1 : ℝ) / 30000) := by
          have h100 : (10000 : ℝ) ≤ X ^ ((1 : ℝ) / 15000) := by
            have h1 : ((max C₀ 10000 : ℕ) : ℝ) ≤ X ^ ((1 : ℝ) / 15000) := by
              have h := hK_z k hk_z; dsimp [X]; simpa using h
            have hle : (10000 : ℝ) ≤ ((max C₀ 10000 : ℕ) : ℝ) := by exact_mod_cast le_max_right C₀ 10000
            linarith
          nlinarith [Real.rpow_nonneg hXpos.le ((1 : ℝ) / 30000)]
        have hmul : 100 * X ^ ((1 : ℝ) / 30000) ≤ X ^ ((1 : ℝ) / 15000) := by
          rw [hsq]; exact mul_le_mul_of_nonneg_right h30k (by positivity)
        have hz1R : ((z_up - 1 : ℕ) : ℝ) = (z_up : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ z_up), Nat.cast_one]
        rw [hz1R]; dsimp [z_up] at *; linarith
      have hlog10 := two_le_log_ten
      have h2 := Real.log_le_log (by positivity) hz_ge
      rw [Real.log_rpow hXpos] at h2
      dsimp [X] at h2; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h2
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    calc 20 / Real.log (((z_up - 1 : ℕ) : ℝ) / 10) ≤ 20 / ((k : ℝ) / 30000) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hlog_ge
      _ = 600000 / (k : ℝ) := by ring
      _ ≤ 2 * (10 : ℝ) ^ 6 / (k : ℝ) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hsum_err :
      ∑ d ∈ D_set, ∑ T ∈ U_set,
        ∑ m ∈ coprimeAllowedDigits10 a₀,
          typeIDisc a₀ (k - 1) (d * ∏ p ∈ T, p) (modInvNeg10 m (d * ∏ p ∈ T, p)) ≤
        4 * ((9 : ℝ) ^ (k - 1) / ((k - 1 : ℕ) : ℝ) ^ 4) :=
    sum_prod_typeIDisc_le ha₀ hD_tot_pos D_set U_set hD_prop
      (fun T hT => Finset.mem_powerset.mp ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hT).1)
      hprod_le (hTypeI (k - 1) D_tot hk_tI hD_tot_pos hD_tot_le)
  -- Assemble the weighted sum over D_set
  have hdrop0 : ∑ d ∈ Finset.Icc 1 D_max,
        c_d d * ∑ n ∈ siftSet (10 ^ k) d z, (if d * n ∈ digitSet10 a₀ k then (1 : ℝ) else 0) =
      ∑ d ∈ D_set, c_d d * ∑ n ∈ siftSet (10 ^ k) d z, (if d * n ∈ digitSet10 a₀ k then (1 : ℝ) else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : c_d d = 0
    · simp [h]
    · simp [h]
  rw [hdrop0]
  have hcard4 : ((coprimeAllowedDigits10 a₀).card : ℝ) ≤ 4 :=
    by exact_mod_cast (card_coprimeAllowedDigits10_bounds ha₀).2
  have hper_d : ∀ d ∈ D_set,
      c_d d * ∑ n ∈ siftSet (10 ^ k) d z, (if d * n ∈ digitSet10 a₀ k then (1 : ℝ) else 0) ≤
        c_d d * (((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) / (d : ℝ) *
          (∑ T ∈ U_set, (-1 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ)))) +
        C_w * ∑ T ∈ U_set, ∑ m ∈ coprimeAllowedDigits10 a₀,
          typeIDisc a₀ (k - 1) (d * ∏ p ∈ T, p) (modInvNeg10 m (d * ∏ p ∈ T, p)) := by
    intro d hd
    have hcd_nn := (hc_bd d (Finset.mem_filter.mp hd).1).1
    have hcd_le := (hc_bd d (Finset.mem_filter.mp hd).1).2
    have h1 := mul_le_mul_of_nonneg_left (hpt_d d hd) hcd_nn
    refine h1.trans ?_
    have hT_bd : ∀ T ∈ U_set,
        (-1 : ℝ) ^ T.card * (((digitSet10 a₀ k).filter (fun m => (d * ∏ p ∈ T, p) ∣ m ∧ Nat.Coprime m 10)).card : ℝ) ≤
        (-1 : ℝ) ^ T.card * (((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) / ((d * ∏ p ∈ T, p : ℕ) : ℝ)) +
        ∑ m ∈ coprimeAllowedDigits10 a₀, typeIDisc a₀ (k - 1) (d * ∏ p ∈ T, p) (modInvNeg10 m (d * ∏ p ∈ T, p)) := by
      intro T hT
      have hTsub : T ⊆ primesCoprime10 z_up :=
        Finset.mem_powerset.mp ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hT).1
      have hq1 : 1 ≤ d * ∏ p ∈ T, p :=
        Nat.mul_pos (hD_prop d hd).1 (Finset.prod_pos fun p hp => (mem_primesCoprime10.mp (hTsub hp)).2.2.1.pos)
      have hqcop : Nat.Coprime (d * ∏ p ∈ T, p) 10 :=
        (hD_prop d hd).2.2.mul_left (prod_coprime10_of_subset_primesCoprime10 hTsub)
      have hdisc := digitSet10_coprime10_div_disc ha₀ (le_trans (by norm_num) hk100k) hq1 hqcop
      have hsign : |(-1 : ℝ) ^ T.card| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
      have hdiff : (-1 : ℝ) ^ T.card *
            ((((digitSet10 a₀ k).filter (fun m => (d * ∏ p ∈ T, p) ∣ m ∧ Nat.Coprime m 10)).card : ℝ) -
              ((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) / ((d * ∏ p ∈ T, p : ℕ) : ℝ)) ≤
          ∑ m ∈ coprimeAllowedDigits10 a₀, typeIDisc a₀ (k - 1) (d * ∏ p ∈ T, p) (modInvNeg10 m (d * ∏ p ∈ T, p)) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, hsign, one_mul]
        exact hdisc
      linarith
    have hsum_T := Finset.sum_le_sum hT_bd
    rw [Finset.sum_add_distrib] at hsum_T
    have hfactor : ∑ T ∈ U_set,
          (-1 : ℝ) ^ T.card * (((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) / ((d * ∏ p ∈ T, p : ℕ) : ℝ)) =
        ((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) / (d : ℝ) *
          ∑ T ∈ U_set, (-1 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Nat.cast_mul, Nat.cast_prod]; ring
    rw [hfactor] at hsum_T
    have hmul := mul_le_mul_of_nonneg_left hsum_T hcd_nn
    rw [mul_add] at hmul
    refine hmul.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcd_le
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  have htot := Finset.sum_le_sum hper_d
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at htot
  refine htot.trans (add_le_add ?_ ?_)
  · have hcoeff : ((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) *
        (∑ T ∈ U_set, (-1 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ))) ≤ (10 : ℝ) ^ 9 * ((9 : ℝ) ^ k / (k : ℝ)) := by
      have h9k : (9 : ℝ) ^ k = 9 * (9 : ℝ) ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), pow_succ']
      calc ((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) *
              (∑ T ∈ U_set, (-1 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ)))
          ≤ 4 * (9 : ℝ) ^ (k - 1) * (2 * (10 : ℝ) ^ 6 / (k : ℝ)) := by
            have h1 : ((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) ≤ 4 * (9 : ℝ) ^ (k - 1) :=
              mul_le_mul_of_nonneg_right hcard4 (by positivity)
            exact (mul_le_mul_of_nonneg_left hmain_U (by positivity)).trans
              (mul_le_mul_of_nonneg_right h1 (by positivity))
        _ = (8 * (10 : ℝ) ^ 6 / 9) * ((9 : ℝ) ^ k / (k : ℝ)) := by rw [h9k]; ring
        _ ≤ (10 : ℝ) ^ 9 * ((9 : ℝ) ^ k / (k : ℝ)) := by
            have hnn : 0 ≤ (9 : ℝ) ^ k / (k : ℝ) := by positivity
            linarith only [hnn]
    have hsum_eq : ∑ d ∈ D_set, c_d d * (((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) / (d : ℝ) *
          (∑ T ∈ U_set, (-1 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ)))) =
        (((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) *
          (∑ T ∈ U_set, (-1 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ)))) * ∑ d ∈ D_set, c_d d / (d : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
    have hD_le_Icc : ∑ d ∈ D_set, c_d d / (d : ℝ) ≤ ∑ d ∈ Finset.Icc 1 D_max, c_d d / (d : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d hd _ =>
        div_nonneg (hc_bd d hd).1 (Nat.cast_nonneg _)
    rw [hsum_eq]
    calc _ ≤ (10 : ℝ) ^ 9 * ((9 : ℝ) ^ k / (k : ℝ)) * ∑ d ∈ D_set, c_d d / (d : ℝ) :=
          mul_le_mul_of_nonneg_right hcoeff (Finset.sum_nonneg fun d hd => div_nonneg (hc_bd d (Finset.mem_filter.mp hd).1).1 (Nat.cast_nonneg _))
      _ ≤ (10 : ℝ) ^ 9 * ((9 : ℝ) ^ k / (k : ℝ)) * ∑ d ∈ Finset.Icc 1 D_max, c_d d / (d : ℝ) :=
          mul_le_mul_of_nonneg_left hD_le_Icc (by positivity)
  · have herr_bd : 4 * ((9 : ℝ) ^ (k - 1) / ((k - 1 : ℕ) : ℝ) ^ 4) ≤ (9 : ℝ) ^ k / (k : ℝ) ^ 3 := by
      have h9k : (9 : ℝ) ^ k = 9 * (9 : ℝ) ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), pow_succ']
      rw [h9k]
      have hk_half : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
        have : (100000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk100k
        linarith
      have hpow4 : (k : ℝ) ^ 4 / 16 ≤ ((k - 1 : ℕ) : ℝ) ^ 4 := by
        calc (k : ℝ) ^ 4 / 16 = ((k : ℝ) / 2) ^ 4 := by ring
          _ ≤ ((k - 1 : ℕ) : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hk_half 4
      calc 4 * ((9 : ℝ) ^ (k - 1) / ((k - 1 : ℕ) : ℝ) ^ 4)
          ≤ 4 * ((9 : ℝ) ^ (k - 1) / ((k : ℝ) ^ 4 / 16)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow4) (by norm_num)
        _ = (64 / (k : ℝ)) * ((9 : ℝ) ^ (k - 1) / (k : ℝ) ^ 3) := by ring
        _ ≤ 9 * ((9 : ℝ) ^ (k - 1) / (k : ℝ) ^ 3) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_iff₀ (by exact_mod_cast (show 0 < k by omega) : (0 : ℝ) < (k : ℝ))]
            have : (100000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk100k
            linarith
        _ = 9 * (9 : ℝ) ^ (k - 1) / (k : ℝ) ^ 3 := by ring
    calc C_w * _ ≤ C_w * (4 * ((9 : ℝ) ^ (k - 1) / ((k - 1 : ℕ) : ℝ) ^ 4)) := mul_le_mul_of_nonneg_left hsum_err hCw
      _ ≤ C_w * ((9 : ℝ) ^ k / (k : ℝ) ^ 3) := mul_le_mul_of_nonneg_left herr_bd hCw
      _ = C_w * (9 : ℝ) ^ k / (k : ℝ) ^ 3 := by ring

/-- Per-`d` Brun two-sided sandwich bound for `siftSum (decimalHarmanWeight a₀ k) (10^k) d z₀`. -/
private lemma brun_harmanWeight_d_le {a₀ k C₀ z₀ d : ℕ} (ha₀ : a₀ < 10) (hk2 : 2 ≤ k)
    (hC₀20 : 20 ≤ C₀) (hz₀_10k : 10000 ≤ z₀) (hd1 : 1 ≤ d) (hdcop : Nat.Coprime d 10)
    (hE_main_bd :
      ∑ j₀ : Fin (brunNumBlocks z₀), ∑ T ∈ brunErrSets C₀ z₀ 33 j₀,
        (-1 : ℝ) ^ ((T \ brunDyadicBlock C₀ z₀ j₀.1).card) / (∏ p ∈ T, (p : ℝ)) ≤
      (1 / (10 : ℝ) ^ 11) / (k : ℝ)) :
    let α : ℝ := kappa10 a₀ * ((9 : ℝ) / 10) ^ k
    let U_set := brunUpperSets C₀ z₀ 33
    let E_union : Finset (Finset ℕ) :=
      (Finset.univ : Finset (Fin (brunNumBlocks z₀))).biUnion (brunErrSets C₀ z₀ 33)
    let err_q : ℕ → ℝ := fun q =>
      (∑ m ∈ coprimeAllowedDigits10 a₀, typeIDisc a₀ (k - 1) q (modInvNeg10 m q)) + 4 * α
    |siftSum (decimalHarmanWeight a₀ k) (10 ^ k) d z₀| ≤
      2 * ((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) / (d : ℝ) *
        ((1 / (10 : ℝ) ^ 11) / (k : ℝ)) +
      (∑ T ∈ U_set, err_q (d * ∏ p ∈ T, p)) +
      (∑ T ∈ E_union, err_q (d * ∏ p ∈ T, p)) := by
  classical
  intro α U_set E_union err_q
  have hα_pos : 0 < α := mul_pos (kappa10_pos ha₀) (by positivity)
  have hα_eq : α * (4 * ((10 ^ (k - 1) : ℕ) : ℝ)) = ((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) := by
    dsimp [α]; unfold kappa10
    have h10k : (10 : ℝ) ^ k = 10 * ((10 ^ (k - 1) : ℕ) : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), pow_succ']
      push_cast; ring
    have h9k : (9 : ℝ) ^ k = 9 * (9 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), pow_succ']
    rw [div_pow, h9k, h10k]
    field_simp [(by positivity : ((10 ^ (k - 1) : ℕ) : ℝ) ≠ 0)]
    ring
  let A_cnt : ℕ → ℝ := fun q => (((digitSet10 a₀ k).filter (fun m => q ∣ m ∧ Nat.Coprime m 10)).card : ℝ)
  let B_cnt : ℕ → ℝ := fun q => (((Finset.range (10 ^ k)).filter (fun m => q ∣ m ∧ Nat.Coprime m 10)).card : ℝ)
  have hT_sub_U : ∀ T ∈ U_set, T ⊆ primesCoprime10 z₀ := fun T hT =>
    Finset.mem_powerset.mp ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hT).1
  have hT_sub_E : ∀ j₀ : Fin (brunNumBlocks z₀), ∀ T ∈ brunErrSets C₀ z₀ 33 j₀, T ⊆ primesCoprime10 z₀ :=
    fun j₀ T hT => Finset.mem_powerset.mp ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hT).1
  set SA := (digitSet10 a₀ k).filter (fun m => d ∣ m ∧ Nat.Coprime m 10)
  set SB := (Finset.range (10 ^ k)).filter (fun m => d ∣ m ∧ Nat.Coprime m 10)
  have hsift_eq : siftSum (decimalHarmanWeight a₀ k) (10 ^ k) d z₀ =
      (∑ m ∈ SA, (if isRough z₀ (m / d) then (1 : ℝ) else 0)) -
      α * (∑ m ∈ SB, (if isRough z₀ (m / d) then (1 : ℝ) else 0)) := by
    unfold siftSum decimalHarmanWeight indSet oneWeight
    have hα_term : ∀ x : ℕ, (if d * x ∈ digitSet10 a₀ k then (1 : ℝ) else 0) -
        kappa10 a₀ * (9 / 10 : ℝ) ^ k * 1 =
        (if d * x ∈ digitSet10 a₀ k then (1 : ℝ) else 0) - α := fun _ => by dsimp [α]; ring
    simp_rw [hα_term]
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [sum_siftSet_eq_sum_range_div hd1 (fun m => if m ∈ digitSet10 a₀ k then (1 : ℝ) else 0)]
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext m; simp only [SA, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, ⟨n, rfl⟩, _, hrm⟩, hdig⟩
        rw [Nat.mul_div_cancel_left n (by omega)] at hrm
        exact ⟨⟨hdig, ⟨n, rfl⟩, hdcop.mul_left (coprime10_of_isRough (by omega) hrm)⟩, by
          rwa [Nat.mul_div_cancel_left n (by omega)]⟩
      · rintro ⟨⟨hdig, ⟨n, rfl⟩, hcop⟩, hrm⟩
        have hn1 : 1 ≤ n := by
          by_contra h0; have : n = 0 := by omega
          rw [this, mul_zero] at hcop; norm_num at hcop
        exact ⟨⟨(mem_digitSet10_iff.mp hdig).1, ⟨n, rfl⟩, by nlinarith, hrm⟩, hdig⟩
    · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      have hcard_SB : (siftSet (10 ^ k) d z₀).card =
          (SB.filter (fun m => isRough z₀ (m / d))).card := by
        have h1 := sum_siftSet_eq_sum_range_div (Y := 10 ^ k) (z := z₀) hd1 (fun _ => (1 : ℝ))
        have h2 : ∑ m ∈ (Finset.range (10 ^ k)).filter (fun m => d ∣ m ∧ 1 ≤ m ∧ isRough z₀ (m / d)), (1 : ℝ) =
            ∑ m ∈ SB.filter (fun m => isRough z₀ (m / d)), (1 : ℝ) := by
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext m; simp only [SB, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hmR, ⟨n, rfl⟩, _, hrm⟩
            rw [Nat.mul_div_cancel_left n (by omega)] at hrm
            exact ⟨⟨hmR, ⟨n, rfl⟩, hdcop.mul_left (coprime10_of_isRough (by omega) hrm)⟩, by
              rwa [Nat.mul_div_cancel_left n (by omega)]⟩
          · rintro ⟨⟨hmR, ⟨n, rfl⟩, hcop⟩, hrm⟩
            have hn1 : 1 ≤ n := by
              by_contra h0; have : n = 0 := by omega
              rw [this, mul_zero] at hcop; norm_num at hcop
            exact ⟨hmR, ⟨n, rfl⟩, by nlinarith, hrm⟩
        have h3 := h1.trans h2
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h3
        exact_mod_cast h3
      rw [hcard_SB, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hexp_U : ∀ (S : Finset ℕ), (∀ m ∈ S, d ∣ m ∧ Nat.Coprime m 10) →
      ∑ m ∈ S, ∑ T ∈ U_set, (if (∏ p ∈ T, p) ∣ (m / d) then (-1 : ℝ) ^ T.card else 0) =
      ∑ T ∈ U_set, (-1 : ℝ) ^ T.card * ((S.filter (fun m => (d * ∏ p ∈ T, p) ∣ m)).card : ℝ) := by
    intro S hS; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1; congr 1; congr 1; ext m; simp only [Finset.mem_filter]
    refine and_congr_right fun hm => ?_
    rcases (hS m hm).1 with ⟨n, rfl⟩
    rw [Nat.mul_div_cancel_left n (by omega)]
    exact ⟨fun ⟨r, hr⟩ => ⟨r, by rw [hr]; ring⟩, fun ⟨r, hr⟩ => ⟨r, by
      have : d * n = d * ((∏ p ∈ T, p) * r) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by omega) this⟩⟩
  have hexp_E : ∀ (S : Finset ℕ), (∀ m ∈ S, d ∣ m ∧ Nat.Coprime m 10) →
      ∑ m ∈ S, ∑ j₀ : Fin (brunNumBlocks z₀), ∑ T ∈ brunErrSets C₀ z₀ 33 j₀,
        (if (∏ p ∈ T, p) ∣ (m / d) then (-1 : ℝ) ^ ((T \ brunDyadicBlock C₀ z₀ j₀.1).card) else 0) =
      ∑ j₀ : Fin (brunNumBlocks z₀), ∑ T ∈ brunErrSets C₀ z₀ 33 j₀,
        (-1 : ℝ) ^ ((T \ brunDyadicBlock C₀ z₀ j₀.1).card) * ((S.filter (fun m => (d * ∏ p ∈ T, p) ∣ m)).card : ℝ) := by
    intro S hS; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₀ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1; congr 1; congr 1; ext m; simp only [Finset.mem_filter]
    refine and_congr_right fun hm => ?_
    rcases (hS m hm).1 with ⟨n, rfl⟩
    rw [Nat.mul_div_cancel_left n (by omega)]
    exact ⟨fun ⟨r, hr⟩ => ⟨r, by rw [hr]; ring⟩, fun ⟨r, hr⟩ => ⟨r, by
      have : d * n = d * ((∏ p ∈ T, p) * r) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by omega) this⟩⟩
  have hSA_filt : ∀ q : ℕ, d ∣ q → (SA.filter (fun m => q ∣ m)).card =
      ((digitSet10 a₀ k).filter (fun m => q ∣ m ∧ Nat.Coprime m 10)).card := fun q hqd => by
    congr 1; ext m; simp only [SA, Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, _, h3⟩, h4⟩ => ⟨h1, h4, h3⟩, fun ⟨h1, h4, h3⟩ => ⟨⟨h1, dvd_trans hqd h4, h3⟩, h4⟩⟩
  have hSB_filt : ∀ q : ℕ, d ∣ q → (SB.filter (fun m => q ∣ m)).card =
      ((Finset.range (10 ^ k)).filter (fun m => q ∣ m ∧ Nat.Coprime m 10)).card := fun q hqd => by
    congr 1; ext m; simp only [SB, Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, _, h3⟩, h4⟩ => ⟨h1, h4, h3⟩, fun ⟨h1, h4, h3⟩ => ⟨⟨h1, dvd_trans hqd h4, h3⟩, h4⟩⟩
  set UA : ℝ := ∑ T ∈ U_set, (-1 : ℝ) ^ T.card * A_cnt (d * ∏ p ∈ T, p)
  set UB : ℝ := ∑ T ∈ U_set, (-1 : ℝ) ^ T.card * B_cnt (d * ∏ p ∈ T, p)
  set EA : ℝ := ∑ j₀ : Fin (brunNumBlocks z₀), ∑ T ∈ brunErrSets C₀ z₀ 33 j₀,
    (-1 : ℝ) ^ ((T \ brunDyadicBlock C₀ z₀ j₀.1).card) * A_cnt (d * ∏ p ∈ T, p)
  set EB : ℝ := ∑ j₀ : Fin (brunNumBlocks z₀), ∑ T ∈ brunErrSets C₀ z₀ 33 j₀,
    (-1 : ℝ) ^ ((T \ brunDyadicBlock C₀ z₀ j₀.1).card) * B_cnt (d * ∏ p ∈ T, p)
  have hS_sand : ∀ (S : Finset ℕ), (∀ m ∈ S, d ∣ m ∧ Nat.Coprime m 10) →
      (∑ T ∈ U_set, (-1 : ℝ) ^ T.card * ((S.filter (fun m => (d * ∏ p ∈ T, p) ∣ m)).card : ℝ)) -
      (∑ j₀ : Fin (brunNumBlocks z₀), ∑ T ∈ brunErrSets C₀ z₀ 33 j₀,
        (-1 : ℝ) ^ ((T \ brunDyadicBlock C₀ z₀ j₀.1).card) * ((S.filter (fun m => (d * ∏ p ∈ T, p) ∣ m)).card : ℝ)) ≤
      (∑ m ∈ S, if isRough z₀ (m / d) then (1 : ℝ) else 0) ∧
      (∑ m ∈ S, if isRough z₀ (m / d) then (1 : ℝ) else 0) ≤
      (∑ T ∈ U_set, (-1 : ℝ) ^ T.card * ((S.filter (fun m => (d * ∏ p ∈ T, p) ∣ m)).card : ℝ)) := by
    intro S hS
    have hpt : ∀ m ∈ S,
        (∑ T ∈ U_set, if (∏ p ∈ T, p) ∣ (m / d) then (-1 : ℝ) ^ T.card else 0) -
        (∑ j₀ : Fin (brunNumBlocks z₀), ∑ T ∈ brunErrSets C₀ z₀ 33 j₀,
          if (∏ p ∈ T, p) ∣ (m / d) then (-1 : ℝ) ^ ((T \ brunDyadicBlock C₀ z₀ j₀.1).card) else 0) ≤
        (if isRough z₀ (m / d) then (1 : ℝ) else 0) ∧
        (if isRough z₀ (m / d) then (1 : ℝ) else 0) ≤
        (∑ T ∈ U_set, if (∏ p ∈ T, p) ∣ (m / d) then (-1 : ℝ) ^ T.card else 0) := fun m hm => by
      rcases (hS m hm).1 with ⟨n, hmn⟩
      rw [hmn, Nat.mul_div_cancel_left n (by omega)]
      have hcop_dn : Nat.Coprime (d * n) 10 := hmn ▸ (hS m hm).2
      exact brun_indicator_sandwich (C₀ := C₀) (z := z₀) (b := 33) (by omega) (by omega)
        (Nat.coprime_mul_iff_left.mp hcop_dn).2
    have hlo := Finset.sum_le_sum fun m hm => (hpt m hm).1
    have hhi := Finset.sum_le_sum fun m hm => (hpt m hm).2
    rw [Finset.sum_sub_distrib, hexp_U S hS, hexp_E S hS] at hlo
    rw [hexp_U S hS] at hhi
    exact ⟨hlo, hhi⟩
  have hA_sand : UA - EA ≤ ∑ m ∈ SA, (if isRough z₀ (m / d) then (1 : ℝ) else 0) ∧
      ∑ m ∈ SA, (if isRough z₀ (m / d) then (1 : ℝ) else 0) ≤ UA := by
    have h := hS_sand SA (fun m hm => (Finset.mem_filter.mp hm).2)
    have hUA_eq : ∑ T ∈ U_set, (-1 : ℝ) ^ T.card * ((SA.filter (fun m => (d * ∏ p ∈ T, p) ∣ m)).card : ℝ) = UA :=
      Finset.sum_congr rfl fun T _ => by rw [hSA_filt _ (dvd_mul_right d _)]
    have hEA_eq : ∑ j₀ : Fin (brunNumBlocks z₀), ∑ T ∈ brunErrSets C₀ z₀ 33 j₀,
          (-1 : ℝ) ^ ((T \ brunDyadicBlock C₀ z₀ j₀.1).card) * ((SA.filter (fun m => (d * ∏ p ∈ T, p) ∣ m)).card : ℝ) = EA :=
      Finset.sum_congr rfl fun j₀ _ => Finset.sum_congr rfl fun T _ => by rw [hSA_filt _ (dvd_mul_right d _)]
    rwa [hUA_eq, hEA_eq] at h
  have hB_sand : UB - EB ≤ ∑ m ∈ SB, (if isRough z₀ (m / d) then (1 : ℝ) else 0) ∧
      ∑ m ∈ SB, (if isRough z₀ (m / d) then (1 : ℝ) else 0) ≤ UB := by
    have h := hS_sand SB (fun m hm => (Finset.mem_filter.mp hm).2)
    have hUB_eq : ∑ T ∈ U_set, (-1 : ℝ) ^ T.card * ((SB.filter (fun m => (d * ∏ p ∈ T, p) ∣ m)).card : ℝ) = UB :=
      Finset.sum_congr rfl fun T _ => by rw [hSB_filt _ (dvd_mul_right d _)]
    have hEB_eq : ∑ j₀ : Fin (brunNumBlocks z₀), ∑ T ∈ brunErrSets C₀ z₀ 33 j₀,
          (-1 : ℝ) ^ ((T \ brunDyadicBlock C₀ z₀ j₀.1).card) * ((SB.filter (fun m => (d * ∏ p ∈ T, p) ∣ m)).card : ℝ) = EB :=
      Finset.sum_congr rfl fun j₀ _ => Finset.sum_congr rfl fun T _ => by rw [hSB_filt _ (dvd_mul_right d _)]
    rwa [hUB_eq, hEB_eq] at h
  have hEA_nn : 0 ≤ EA := by linarith [hA_sand.1, hA_sand.2]
  have hEB_nn : 0 ≤ EB := by linarith [hB_sand.1, hB_sand.2]
  have habs_sand : |siftSum (decimalHarmanWeight a₀ k) (10 ^ k) d z₀| ≤ |UA - α * UB| + EA + α * EB := by
    rw [hsift_eq, abs_le]
    have hU_lo := (abs_le.mp (le_refl |UA - α * UB|)).1
    have hU_hi := (abs_le.mp (le_refl |UA - α * UB|)).2
    have h1 := hA_sand.1; have h2 := hA_sand.2
    have h3 := mul_le_mul_of_nonneg_left hB_sand.1 hα_pos.le
    have h4 := mul_le_mul_of_nonneg_left hB_sand.2 hα_pos.le
    have hEB_mul_nn : 0 ≤ α * EB := mul_nonneg hα_pos.le hEB_nn
    constructor <;> linarith
  have hU_diff : |UA - α * UB| ≤ ∑ T ∈ U_set, err_q (d * ∏ p ∈ T, p) := by
    dsimp [UA, UB]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T hT => ?_)
    have hTsub := hT_sub_U T hT
    have hq1 : 1 ≤ d * ∏ p ∈ T, p :=
      Nat.mul_pos hd1 (Finset.prod_pos fun p hp => (mem_primesCoprime10.mp (hTsub hp)).2.2.1.pos)
    have hqcop : Nat.Coprime (d * ∏ p ∈ T, p) 10 :=
      hdcop.mul_left (prod_coprime10_of_subset_primesCoprime10 hTsub)
    set q := d * ∏ p ∈ T, p
    have hmain_cancel : α * (4 * ((10 ^ (k - 1) : ℕ) : ℝ) / (q : ℝ)) =
        ((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) / (q : ℝ) := by
      rw [← mul_div_assoc, hα_eq]
    have hrew : (-1 : ℝ) ^ T.card * A_cnt q - α * ((-1 : ℝ) ^ T.card * B_cnt q) =
        (-1 : ℝ) ^ T.card * ((A_cnt q - ((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) / (q : ℝ)) -
          α * (B_cnt q - 4 * ((10 ^ (k - 1) : ℕ) : ℝ) / (q : ℝ))) := by
      rw [← hmain_cancel]; ring
    rw [hrew, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hA_d := digitSet10_coprime10_div_disc ha₀ hk2 hq1 hqcop
    have hB_d := range_coprime10_div_card_diff hk2 hq1 hqcop
    calc |(A_cnt q - _) - α * (B_cnt q - _)|
        ≤ |A_cnt q - _| + |α * (B_cnt q - _)| := abs_sub _ _
      _ = |A_cnt q - _| + α * |B_cnt q - _| := by rw [abs_mul, abs_of_pos hα_pos]
      _ ≤ (∑ m ∈ coprimeAllowedDigits10 a₀, typeIDisc a₀ (k - 1) q (modInvNeg10 m q)) + α * 4 := by
          exact add_le_add hA_d (mul_le_mul_of_nonneg_left hB_d hα_pos.le)
      _ = err_q q := by dsimp [err_q]; ring
  set M_E : ℝ := ∑ j₀ : Fin (brunNumBlocks z₀), ∑ T ∈ brunErrSets C₀ z₀ 33 j₀,
    (-1 : ℝ) ^ ((T \ brunDyadicBlock C₀ z₀ j₀.1).card) / (∏ p ∈ T, (p : ℝ))
  have hEA_bd : EA ≤ ((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) / (d : ℝ) * M_E +
      ∑ T ∈ E_union, ∑ m ∈ coprimeAllowedDigits10 a₀,
        typeIDisc a₀ (k - 1) (d * ∏ p ∈ T, p) (modInvNeg10 m (d * ∏ p ∈ T, p)) := by
    have hmain_eq : ((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) / (d : ℝ) * M_E =
        ∑ j₀ : Fin (brunNumBlocks z₀), ∑ T ∈ brunErrSets C₀ z₀ 33 j₀,
          (-1 : ℝ) ^ ((T \ brunDyadicBlock C₀ z₀ j₀.1).card) *
            (((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) / ((d * ∏ p ∈ T, p : ℕ) : ℝ)) := by
      dsimp [M_E]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₀ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => ?_
      rw [Nat.cast_mul, Nat.cast_prod]; ring
    have hdiff_le : |EA - ((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) / (d : ℝ) * M_E| ≤
        ∑ T ∈ E_union, ∑ m ∈ coprimeAllowedDigits10 a₀,
          typeIDisc a₀ (k - 1) (d * ∏ p ∈ T, p) (modInvNeg10 m (d * ∏ p ∈ T, p)) := by
      rw [hmain_eq]; dsimp [EA]
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_biUnion (brunErrSets_pairwiseDisjoint C₀ z₀ 33)]
      refine Finset.sum_le_sum fun j₀ _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T hT => ?_)
      have hTsub := hT_sub_E j₀ T hT
      have hq1 : 1 ≤ d * ∏ p ∈ T, p :=
        Nat.mul_pos hd1 (Finset.prod_pos fun p hp => (mem_primesCoprime10.mp (hTsub hp)).2.2.1.pos)
      have hqcop : Nat.Coprime (d * ∏ p ∈ T, p) 10 :=
        hdcop.mul_left (prod_coprime10_of_subset_primesCoprime10 hTsub)
      rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact digitSet10_coprime10_div_disc ha₀ hk2 hq1 hqcop
    have hle := le_abs_self (EA - ((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) / (d : ℝ) * M_E)
    linarith only [hle, hdiff_le]
  have hEB_bd : α * EB ≤ ((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) / (d : ℝ) * M_E +
      ∑ _T ∈ E_union, (4 * α) := by
    have hmain_eq : 4 * ((10 ^ (k - 1) : ℕ) : ℝ) / (d : ℝ) * M_E =
        ∑ j₀ : Fin (brunNumBlocks z₀), ∑ T ∈ brunErrSets C₀ z₀ 33 j₀,
          (-1 : ℝ) ^ ((T \ brunDyadicBlock C₀ z₀ j₀.1).card) *
            (4 * ((10 ^ (k - 1) : ℕ) : ℝ) / ((d * ∏ p ∈ T, p : ℕ) : ℝ)) := by
      dsimp [M_E]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₀ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => ?_
      rw [Nat.cast_mul, Nat.cast_prod]; ring
    have hdiff_le : |EB - 4 * ((10 ^ (k - 1) : ℕ) : ℝ) / (d : ℝ) * M_E| ≤ ∑ _T ∈ E_union, (4 : ℝ) := by
      rw [hmain_eq]; dsimp [EB]
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_biUnion (brunErrSets_pairwiseDisjoint C₀ z₀ 33)]
      refine Finset.sum_le_sum fun j₀ _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T hT => ?_)
      have hTsub := hT_sub_E j₀ T hT
      have hq1 : 1 ≤ d * ∏ p ∈ T, p :=
        Nat.mul_pos hd1 (Finset.prod_pos fun p hp => (mem_primesCoprime10.mp (hTsub hp)).2.2.1.pos)
      have hqcop : Nat.Coprime (d * ∏ p ∈ T, p) 10 :=
        hdcop.mul_left (prod_coprime10_of_subset_primesCoprime10 hTsub)
      rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact range_coprime10_div_card_diff hk2 hq1 hqcop
    have hle := le_abs_self (EB - 4 * ((10 ^ (k - 1) : ℕ) : ℝ) / (d : ℝ) * M_E)
    have hEB_le : EB ≤ (∑ _T ∈ E_union, (4 : ℝ)) + 4 * ((10 ^ (k - 1) : ℕ) : ℝ) / (d : ℝ) * M_E := by
      linarith only [hle, hdiff_le]
    have hmul := mul_le_mul_of_nonneg_left hEB_le hα_pos.le
    rw [mul_add] at hmul
    have hαm : α * (4 * ((10 ^ (k - 1) : ℕ) : ℝ) / (d : ℝ) * M_E) =
        ((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) / (d : ℝ) * M_E := by
      have : α * (4 * ((10 ^ (k - 1) : ℕ) : ℝ) / (d : ℝ) * M_E) =
          (α * (4 * ((10 ^ (k - 1) : ℕ) : ℝ))) / (d : ℝ) * M_E := by ring
      rw [this, hα_eq]
    have hsum4 : α * (∑ _T ∈ E_union, (4 : ℝ)) = ∑ _T ∈ E_union, (4 * α) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hαm, hsum4] at hmul; linarith only [hmul]
  have hsum_err_E :
      (∑ T ∈ E_union, ∑ m ∈ coprimeAllowedDigits10 a₀,
        typeIDisc a₀ (k - 1) (d * ∏ p ∈ T, p) (modInvNeg10 m (d * ∏ p ∈ T, p))) +
      (∑ _T ∈ E_union, (4 * α)) = ∑ T ∈ E_union, err_q (d * ∏ p ∈ T, p) := by
    rw [← Finset.sum_add_distrib]
  have hME_scale : 2 * (((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) / (d : ℝ) * M_E) ≤
      2 * ((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) / (d : ℝ) * ((1 / (10 : ℝ) ^ 11) / (k : ℝ)) := by
    have hrew : 2 * (((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) / (d : ℝ) * M_E) =
        (2 * ((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) / (d : ℝ)) * M_E := by ring
    rw [hrew]; exact mul_le_mul_of_nonneg_left hE_main_bd (by positivity)
  linarith only [habs_sand, hU_diff, hEA_bd, hEB_bd, hsum_err_E, hME_scale]

/-- **Two-Sided Brun Combinatorial Sieve for `decimalHarmanWeight` at `z₀ = ⌊(10^k)^(1/2000)⌋₊`**:
Closes ALL Type I surviving terms (`d ≤ (10^k)^(576/1000)`) with error `10^(-10) * (9^k / k) * ∑ |c_d|/d + C_w * 9^k / k^3`! -/
theorem brun_harmanWeight_sum_le {a₀ : ℕ} (ha₀ : a₀ < 10) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      let z₀ : ℕ := ⌊((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2000)⌋₊
      ∀ (D_max : ℕ) (C_w : ℝ) (c_d : ℕ → ℝ),
        0 ≤ C_w →
        (D_max : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((576 : ℝ) / 1000) →
        (∀ d ∈ Finset.Icc 1 D_max, |c_d d| ≤ C_w) →
        (∀ d ∈ Finset.Icc 1 D_max, c_d d ≠ 0 → isRough z₀ d) →
        |∑ d ∈ Finset.Icc 1 D_max, c_d d * siftSum (decimalHarmanWeight a₀ k) (10 ^ k) d z₀| ≤
          (1 / (10 : ℝ) ^ 10) * ((9 : ℝ) ^ k / (k : ℝ)) * (∑ d ∈ Finset.Icc 1 D_max, |c_d d| / (d : ℝ)) +
            C_w * (9 : ℝ) ^ k / (k : ℝ) ^ 3 := by
  classical
  obtain ⟨C₀, hC₀20, hC₀_blk⟩ := exists_brun_base_cutoff
  obtain ⟨k_tI, _, hTypeI⟩ := typeI_unweighted_error_50_over_77 ha₀ 4
  set P₀ : ℕ := ∏ p ∈ primesCoprime10 C₀, p
  obtain ⟨K_z, hK_z⟩ := eventually_poly_le_pow10_rpow ((max C₀ 10000 : ℕ) : ℝ) 0 (show (0 : ℝ) < 1 / 2000 by norm_num)
  obtain ⟨K_D, hK_D⟩ := eventually_poly_le_pow10_rpow (100 * (P₀ : ℝ) + 100) 10
    (show (0 : ℝ) < (50 : ℝ) / 77 - (576 : ℝ) / 1000 - (140 : ℝ) / 2000 by norm_num)
  obtain ⟨K_fl, hK_fl⟩ := eventually_poly_le_pow10_rpow (1000 * ((P₀ : ℝ) + 1)) 4
    (show (0 : ℝ) < 1 - (576 : ℝ) / 1000 - (140 : ℝ) / 2000 by norm_num)
  refine ⟨max (max (k_tI + 10) K_z) (max (max K_D K_fl) 100000), fun k hk => ?_⟩
  intro z₀ D_max C_w c_d hCw hD_max hc_bd hc_rough
  have hk_tI : k_tI ≤ k - 1 := by have : k_tI + 10 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk; omega
  have hk_z : K_z ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk_D : K_D ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hk)
  have hk_fl : K_fl ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hk)
  have hk100k : 100000 ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  have hz₀_ge : max C₀ 10000 ≤ z₀ := by
    have h1 : ((max C₀ 10000 : ℕ) : ℝ) ≤ X ^ ((1 : ℝ) / 2000) := by
      have h := hK_z k hk_z; dsimp [X]; simpa using h
    exact Nat.le_floor h1
  have hz₀_geC₀ : C₀ ≤ z₀ := le_trans (le_max_left _ _) hz₀_ge
  have hz₀_10k : 10000 ≤ z₀ := le_trans (le_max_right _ _) hz₀_ge
  set D_set : Finset ℕ := (Finset.Icc 1 D_max).filter (fun d => c_d d ≠ 0)
  have hD_prop : ∀ d ∈ D_set, 1 ≤ d ∧ isRough z₀ d ∧ Nat.Coprime d 10 := fun d hd => by
    rcases Finset.mem_filter.mp hd with ⟨hdI, hne⟩
    have hrz := hc_rough d hdI hne
    exact ⟨(Finset.mem_Icc.mp hdI).1, hrz, coprime10_of_isRough (by omega) hrz⟩
  set U_set := brunUpperSets C₀ z₀ 33
  set E_union : Finset (Finset ℕ) := (Finset.univ : Finset (Fin (brunNumBlocks z₀))).biUnion (brunErrSets C₀ z₀ 33)
  set α : ℝ := kappa10 a₀ * ((9 : ℝ) / 10) ^ k
  have hα_pos : 0 < α := mul_pos (kappa10_pos ha₀) (by positivity)
  have hcard4 : ((coprimeAllowedDigits10 a₀).card : ℝ) ≤ 4 :=
    by exact_mod_cast (card_coprimeAllowedDigits10_bounds ha₀).2
  have hα_le : α ≤ 2 * ((9 : ℝ) / 10) ^ k := by
    dsimp [α]; unfold kappa10
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10) k]
  set D_tot : ℕ := max 1 (D_max * P₀ * z₀ ^ 140)
  have hD_tot_pos : 1 ≤ D_tot := le_max_left 1 _
  have hT_prod_le : ∀ T ∈ U_set ∪ E_union, T ⊆ primesCoprime10 z₀ ∧ ∏ p ∈ T, p ≤ P₀ * z₀ ^ 140 := by
    intro T hT
    have hbase_le_P₀ : ∏ p ∈ brunBaseBlock C₀ z₀, p ≤ P₀ := by
      have hsub : brunBaseBlock C₀ z₀ ⊆ primesCoprime10 C₀ := fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hpz, hpC⟩
        rcases mem_primesCoprime10.mp hpz with ⟨h1, _, h3, h4, h5⟩
        exact mem_primesCoprime10.mpr ⟨h1, hpC, h3, h4, h5⟩
      exact Nat.le_of_dvd (Finset.prod_pos fun p hp => (mem_primesCoprime10.mp hp).2.2.1.pos)
        (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    have hsub_and_card : T ⊆ primesCoprime10 z₀ ∧
        ∀ j : Fin (brunNumBlocks z₀), (T ∩ brunDyadicBlock C₀ z₀ j.1).card ≤ 2 * (33 + j.1 + 1) := by
      rcases Finset.mem_union.mp hT with hU | hE
      · have h := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hU
        exact ⟨Finset.mem_powerset.mp h.1, h.2⟩
      · rcases Finset.mem_biUnion.mp hE with ⟨j₀, _, hj₀⟩
        have h := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hj₀
        refine ⟨Finset.mem_powerset.mp h.1, fun j => ?_⟩
        rcases lt_trichotomy j j₀ with hlt | rfl | hgt
        · rw [h.2.1 j hlt, Finset.card_empty]; omega
        · exact h.2.2.1.le
        · exact h.2.2.2 j hgt
    refine ⟨hsub_and_card.1, ?_⟩
    have hprod_T := prod_le_of_card_blocks_le (C₀ := C₀) (z := z₀) (b := 33) (by omega) (by omega)
      hsub_and_card.1 hsub_and_card.2
    have hR : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ (P₀ : ℝ) * (z₀ : ℝ) ^ 140 :=
      hprod_T.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hbase_le_P₀) (by positivity))
    exact_mod_cast hR
  have hprod_le_tot : ∀ d ∈ D_set, ∀ T ∈ U_set ∪ E_union, d * ∏ p ∈ T, p ≤ D_tot := fun d hd T hT => by
    have hd_le : d ≤ D_max := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
    exact le_trans (Nat.mul_le_mul hd_le (hT_prod_le T hT).2) (by rw [← mul_assoc]; exact le_max_right 1 _)
  have hD_prod_rpow : (D_tot : ℝ) ≤ ((P₀ : ℝ) + 1) * X ^ ((576 : ℝ) / 1000 + (140 : ℝ) / 2000) := by
    have hz140 : (z₀ : ℝ) ^ 140 ≤ X ^ ((140 : ℝ) / 2000) := by
      have h1 : (z₀ : ℝ) ≤ X ^ ((1 : ℝ) / 2000) := Nat.floor_le (by positivity)
      calc (z₀ : ℝ) ^ 140 ≤ (X ^ ((1 : ℝ) / 2000)) ^ (140 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 140
        _ = X ^ ((140 : ℝ) / 2000) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; norm_num
    dsimp [D_tot]
    rcases le_total 1 (D_max * P₀ * z₀ ^ 140) with hle | hle
    · rw [max_eq_right hle]; push_cast
      calc (D_max : ℝ) * (P₀ : ℝ) * (z₀ : ℝ) ^ 140
          ≤ X ^ ((576 : ℝ) / 1000) * (P₀ : ℝ) * X ^ ((140 : ℝ) / 2000) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hD_max (Nat.cast_nonneg _)) hz140 (by positivity) (by positivity)
        _ = (P₀ : ℝ) * (X ^ ((576 : ℝ) / 1000) * X ^ ((140 : ℝ) / 2000)) := by ring
        _ ≤ ((P₀ : ℝ) + 1) * X ^ ((576 : ℝ) / 1000 + (140 : ℝ) / 2000) := by
            rw [← Real.rpow_add hXpos]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · rw [max_eq_left hle, Nat.cast_one]
      have h1 : (1 : ℝ) ≤ (P₀ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) P₀]
      have h2 : (1 : ℝ) ≤ X ^ ((576 : ℝ) / 1000 + (140 : ℝ) / 2000) := Real.one_le_rpow hX1 (by norm_num)
      exact one_le_mul_of_one_le_of_one_le h1 h2
  have hD_tot_le : (D_tot : ℝ) ≤ ((10 ^ (k - 1) : ℕ) : ℝ) ^ ((50 : ℝ) / 77) / ((k - 1 : ℕ) : ℝ) ^ (4 + 6) := by
    have h10km1 : X / 10 = ((10 ^ (k - 1) : ℕ) : ℝ) := by
      dsimp [X]; conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), pow_succ']
      push_cast; ring
    have hXkm1_rpow : ((10 ^ (k - 1) : ℕ) : ℝ) ^ ((50 : ℝ) / 77) ≥ X ^ ((50 : ℝ) / 77) / 10 := by
      rw [← h10km1, Real.div_rpow hXpos.le (by norm_num)]
      have h10p : (10 : ℝ) ^ ((50 : ℝ) / 77) ≤ 10 := by
        calc (10 : ℝ) ^ ((50 : ℝ) / 77) ≤ (10 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 10 := Real.rpow_one 10
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) h10p
    have hKD_bd : (100 * (P₀ : ℝ) + 100) * (k : ℝ) ^ 10 ≤
        X ^ ((50 : ℝ) / 77 - (576 : ℝ) / 1000 - (140 : ℝ) / 2000) := hK_D k hk_D
    rw [le_div_iff₀ (by exact_mod_cast pow_pos (show 0 < k - 1 by omega) 10)]
    have hk_le : ((k - 1 : ℕ) : ℝ) ^ 10 ≤ (k : ℝ) ^ 10 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le k 1) 10
    calc (D_tot : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (4 + 6)
        ≤ (((P₀ : ℝ) + 1) * X ^ ((576 : ℝ) / 1000 + (140 : ℝ) / 2000)) * (k : ℝ) ^ 10 :=
          mul_le_mul hD_prod_rpow hk_le (by positivity) (by positivity)
      _ = (((P₀ : ℝ) + 1) * (k : ℝ) ^ 10) * X ^ ((576 : ℝ) / 1000 + (140 : ℝ) / 2000) := by ring
      _ ≤ (X ^ ((50 : ℝ) / 77 - (576 : ℝ) / 1000 - (140 : ℝ) / 2000) / 10) *
            X ^ ((576 : ℝ) / 1000 + (140 : ℝ) / 2000) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h10 : 10 * (((P₀ : ℝ) + 1) * (k : ℝ) ^ 10) ≤ (100 * (P₀ : ℝ) + 100) * (k : ℝ) ^ 10 := by
            nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 10, Nat.cast_nonneg (α := ℝ) P₀]
          linarith
      _ = X ^ ((50 : ℝ) / 77) / 10 := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add hXpos]; congr 2; ring
      _ ≤ ((10 ^ (k - 1) : ℕ) : ℝ) ^ ((50 : ℝ) / 77) := hXkm1_rpow
  have hE_main_bd :
      ∑ j₀ : Fin (brunNumBlocks z₀), ∑ T ∈ brunErrSets C₀ z₀ 33 j₀,
        (-1 : ℝ) ^ ((T \ brunDyadicBlock C₀ z₀ j₀.1).card) / (∏ p ∈ T, (p : ℝ)) ≤
      (1 / (10 : ℝ) ^ 11) / (k : ℝ) := by
    have h1 := brun_err_main_sum_le (C₀ := C₀) (z := z₀) (b := 33) hC₀20 hz₀_10k hz₀_geC₀ (by omega)
      (hC₀_blk z₀ hz₀_geC₀)
    refine h1.trans ?_
    have hlog_ge : (k : ℝ) / 2000 ≤ Real.log (z₀ : ℝ) := by
      have hz_ge : X ^ ((1 : ℝ) / 2000) / 2 ≤ (z₀ : ℝ) := by
        have hfl := Nat.lt_floor_add_one (X ^ ((1 : ℝ) / 2000))
        have h2 : (2 : ℝ) ≤ X ^ ((1 : ℝ) / 2000) := by
          have h1' : ((max C₀ 10000 : ℕ) : ℝ) ≤ X ^ ((1 : ℝ) / 2000) := by
            have h := hK_z k hk_z; dsimp [X]; simpa using h
          have hle : (2 : ℝ) ≤ ((max C₀ 10000 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ max C₀ 10000 by omega)
          linarith
        dsimp [z₀] at *; linarith
      have hlog10 := two_le_log_ten
      have h2 := Real.log_le_log (by positivity) hz_ge
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hXpos] at h2
      dsimp [X] at h2; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h2
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)])
        rwa [Real.log_exp] at this
      have hkR : (100000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk100k
      nlinarith
    calc (10 : ℝ) ^ 4 * ((1 : ℝ) / 4) ^ 33 / Real.log (z₀ : ℝ)
        ≤ (10 : ℝ) ^ 4 * ((1 : ℝ) / 4) ^ 33 / ((k : ℝ) / 2000) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_ge
      _ = (2000 * (10 : ℝ) ^ 4 * ((1 : ℝ) / 4) ^ 33) / (k : ℝ) := by ring
      _ ≤ (1 / (10 : ℝ) ^ 11) / (k : ℝ) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  let err_q : ℕ → ℝ := fun q =>
    (∑ m ∈ coprimeAllowedDigits10 a₀, typeIDisc a₀ (k - 1) q (modInvNeg10 m q)) + 4 * α
  have hdrop0 : ∑ d ∈ Finset.Icc 1 D_max, c_d d * siftSum (decimalHarmanWeight a₀ k) (10 ^ k) d z₀ =
      ∑ d ∈ D_set, c_d d * siftSum (decimalHarmanWeight a₀ k) (10 ^ k) d z₀ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : c_d d = 0
    · simp [h]
    · simp [h]
  rw [hdrop0]
  have hsum_abs : |∑ d ∈ D_set, c_d d * siftSum (decimalHarmanWeight a₀ k) (10 ^ k) d z₀| ≤
      ∑ d ∈ D_set, |c_d d| * |siftSum (decimalHarmanWeight a₀ k) (10 ^ k) d z₀| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => by rw [abs_mul])
  refine hsum_abs.trans ?_
  have hterm_d : ∀ d ∈ D_set,
      |c_d d| * |siftSum (decimalHarmanWeight a₀ k) (10 ^ k) d z₀| ≤
      (1 / (10 : ℝ) ^ 10) * ((9 : ℝ) ^ k / (k : ℝ)) * (|c_d d| / (d : ℝ)) +
      C_w * ((∑ T ∈ U_set, err_q (d * ∏ p ∈ T, p)) + (∑ T ∈ E_union, err_q (d * ∏ p ∈ T, p))) := by
    intro d hd
    have hcd_le : |c_d d| ≤ C_w := hc_bd d (Finset.mem_filter.mp hd).1
    have hpt_d := brun_harmanWeight_d_le ha₀ (le_trans (by norm_num) hk100k) hC₀20 hz₀_10k
      (hD_prop d hd).1 (hD_prop d hd).2.2 hE_main_bd
    have h1 := mul_le_mul_of_nonneg_left hpt_d (abs_nonneg (c_d d))
    refine h1.trans ?_
    have h9k : (9 : ℝ) ^ k = 9 * (9 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), pow_succ']
    have hmain_coeff :
        |c_d d| * (2 * ((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) / (d : ℝ) * ((1 / (10 : ℝ) ^ 11) / (k : ℝ))) ≤
        (1 / (10 : ℝ) ^ 10) * ((9 : ℝ) ^ k / (k : ℝ)) * (|c_d d| / (d : ℝ)) := by
      have hrew1 : |c_d d| * (2 * ((coprimeAllowedDigits10 a₀).card : ℝ) * (9 : ℝ) ^ (k - 1) / (d : ℝ) * ((1 / (10 : ℝ) ^ 11) / (k : ℝ))) =
          (2 * ((coprimeAllowedDigits10 a₀).card : ℝ) / (9 * (10 : ℝ) ^ 11)) * (((9 : ℝ) ^ k / (k : ℝ)) * (|c_d d| / (d : ℝ))) := by
        rw [h9k]; ring
      have hrew2 : (1 / (10 : ℝ) ^ 10) * ((9 : ℝ) ^ k / (k : ℝ)) * (|c_d d| / (d : ℝ)) =
          (1 / (10 : ℝ) ^ 10) * (((9 : ℝ) ^ k / (k : ℝ)) * (|c_d d| / (d : ℝ))) := by ring
      rw [hrew1, hrew2]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith
    have herr_nn : 0 ≤ (∑ T ∈ U_set, err_q (d * ∏ p ∈ T, p)) + (∑ T ∈ E_union, err_q (d * ∏ p ∈ T, p)) := by
      exact add_nonneg (Finset.sum_nonneg fun _ _ => add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
        (Finset.sum_nonneg fun _ _ => add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
    have herr_mul := mul_le_mul_of_nonneg_right hcd_le herr_nn
    linarith
  refine (Finset.sum_le_sum hterm_d).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine add_le_add ?_ ?_
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  · have herr_family : ∀ (T_fam : Finset (Finset ℕ)), T_fam ⊆ U_set ∪ E_union →
        ∑ d ∈ D_set, ∑ T ∈ T_fam, err_q (d * ∏ p ∈ T, p) ≤ ((9 : ℝ) ^ k / (k : ℝ) ^ 3) / 2 := by
      intro T_fam hT_fam
      dsimp [err_q]
      have hsplit : ∑ d ∈ D_set, ∑ T ∈ T_fam,
            ((∑ m ∈ coprimeAllowedDigits10 a₀, typeIDisc a₀ (k - 1) (d * ∏ p ∈ T, p) (modInvNeg10 m (d * ∏ p ∈ T, p))) + 4 * α) =
          (∑ d ∈ D_set, ∑ T ∈ T_fam, ∑ m ∈ coprimeAllowedDigits10 a₀,
            typeIDisc a₀ (k - 1) (d * ∏ p ∈ T, p) (modInvNeg10 m (d * ∏ p ∈ T, p))) +
          ((D_set ×ˢ T_fam).card : ℝ) * (4 * α) := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        rw [Finset.card_product, Nat.cast_mul]
        ring
      rw [hsplit]
      have hpart1 : ∑ d ∈ D_set, ∑ T ∈ T_fam, ∑ m ∈ coprimeAllowedDigits10 a₀,
            typeIDisc a₀ (k - 1) (d * ∏ p ∈ T, p) (modInvNeg10 m (d * ∏ p ∈ T, p)) ≤
          4 * ((9 : ℝ) ^ (k - 1) / ((k - 1 : ℕ) : ℝ) ^ 4) :=
        sum_prod_typeIDisc_le ha₀ hD_tot_pos D_set T_fam hD_prop
          (fun T hT => (hT_prod_le T (hT_fam hT)).1)
          (fun d hd T hT => hprod_le_tot d hd T (hT_fam hT))
          (hTypeI (k - 1) D_tot hk_tI hD_tot_pos hD_tot_le)
      have hpart1_bd : 4 * ((9 : ℝ) ^ (k - 1) / ((k - 1 : ℕ) : ℝ) ^ 4) ≤ ((9 : ℝ) ^ k / (k : ℝ) ^ 3) / 4 := by
        have h9k : (9 : ℝ) ^ k = 9 * (9 : ℝ) ^ (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), pow_succ']
        rw [h9k]
        have hk_half : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
          have h100kR : (100000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk100k
          linarith
        have hpow4 : (k : ℝ) ^ 4 / 16 ≤ ((k - 1 : ℕ) : ℝ) ^ 4 := by
          calc (k : ℝ) ^ 4 / 16 = ((k : ℝ) / 2) ^ 4 := by ring
            _ ≤ ((k - 1 : ℕ) : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hk_half 4
        calc 4 * ((9 : ℝ) ^ (k - 1) / ((k - 1 : ℕ) : ℝ) ^ 4)
            ≤ 4 * ((9 : ℝ) ^ (k - 1) / ((k : ℝ) ^ 4 / 16)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow4) (by norm_num)
          _ = (64 / (k : ℝ)) * ((9 : ℝ) ^ (k - 1) / (k : ℝ) ^ 3) := by ring
          _ ≤ (9 / 4) * ((9 : ℝ) ^ (k - 1) / (k : ℝ) ^ 3) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [div_le_iff₀ (by exact_mod_cast (show 0 < k by omega) : (0 : ℝ) < (k : ℝ))]
              have h100kR : (100000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk100k
              linarith
          _ = (9 * (9 : ℝ) ^ (k - 1) / (k : ℝ) ^ 3) / 4 := by ring
      have hcard_le : ((D_set ×ˢ T_fam).card : ℝ) ≤ (D_tot : ℝ) := by
        have hinj := mul_prod_primes_injOn (fun d hd => ⟨(hD_prop d hd).1, (hD_prop d hd).2.1⟩)
          (fun T hT => (hT_prod_le T (hT_fam hT)).1)
        have hsub : (D_set ×ˢ T_fam).image (fun x => x.1 * ∏ p ∈ x.2, p) ⊆ Finset.Icc 1 D_tot := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨⟨d, T⟩, hx, rfl⟩
          rcases Finset.mem_product.mp hx with ⟨hd, hTm⟩
          have hTpos : 1 ≤ ∏ p ∈ T, p :=
            Finset.prod_pos fun p hp => (mem_primesCoprime10.mp ((hT_prod_le T (hT_fam hTm)).1 hp)).2.2.1.pos
          exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (hD_prop d hd).1 hTpos, hprod_le_tot d hd T (hT_fam hTm)⟩
        have hnat : (D_set ×ˢ T_fam).card ≤ D_tot := by
          calc (D_set ×ˢ T_fam).card = ((D_set ×ˢ T_fam).image (fun x => x.1 * ∏ p ∈ x.2, p)).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.Icc 1 D_tot).card := Finset.card_le_card hsub
            _ = D_tot := by rw [Nat.card_Icc]; omega
        exact_mod_cast hnat
      have hpart2_bd : ((D_set ×ˢ T_fam).card : ℝ) * (4 * α) ≤ ((9 : ℝ) ^ k / (k : ℝ) ^ 3) / 4 := by
        have hfl_bd : 1000 * ((P₀ : ℝ) + 1) * (k : ℝ) ^ 4 ≤ X ^ (1 - (576 : ℝ) / 1000 - (140 : ℝ) / 2000) := hK_fl k hk_fl
        have hD_small : 8 * (D_tot : ℝ) ≤ X / (4 * (k : ℝ) ^ 3) := by
          rw [le_div_iff₀ (by positivity)]
          calc 8 * (D_tot : ℝ) * (4 * (k : ℝ) ^ 3)
              ≤ 32 * (((P₀ : ℝ) + 1) * X ^ ((576 : ℝ) / 1000 + (140 : ℝ) / 2000)) * (k : ℝ) ^ 3 := by
                have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD_prod_rpow (by norm_num : (0 : ℝ) ≤ 8))
                  (show (0 : ℝ) ≤ 4 * (k : ℝ) ^ 3 by positivity)
                linarith
            _ = (32 * ((P₀ : ℝ) + 1) * (k : ℝ) ^ 3) * X ^ ((576 : ℝ) / 1000 + (140 : ℝ) / 2000) := by ring
            _ ≤ X ^ (1 - (576 : ℝ) / 1000 - (140 : ℝ) / 2000) * X ^ ((576 : ℝ) / 1000 + (140 : ℝ) / 2000) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
                have hpow3 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by
                  rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hk1
                have : 32 * ((P₀ : ℝ) + 1) * (k : ℝ) ^ 3 ≤ 1000 * ((P₀ : ℝ) + 1) * (k : ℝ) ^ 4 := by
                  have hP : 0 ≤ (P₀ : ℝ) + 1 := by positivity
                  have hk3 : 0 ≤ (k : ℝ) ^ 3 := by positivity
                  nlinarith
                linarith
            _ = X := by rw [← Real.rpow_add hXpos]; norm_num
        have h9X : ((9 : ℝ) / 10) ^ k * X = (9 : ℝ) ^ k := by
          dsimp [X]; rw [div_pow, Nat.cast_pow, Nat.cast_ofNat, div_mul_cancel₀ _ (pow_ne_zero k (by norm_num))]
        calc ((D_set ×ˢ T_fam).card : ℝ) * (4 * α)
            ≤ (D_tot : ℝ) * (4 * (2 * ((9 : ℝ) / 10) ^ k)) :=
              mul_le_mul hcard_le (mul_le_mul_of_nonneg_left hα_le (by norm_num)) (by positivity) (by positivity)
          _ = ((9 : ℝ) / 10) ^ k * (8 * (D_tot : ℝ)) := by ring
          _ ≤ ((9 : ℝ) / 10) ^ k * (X / (4 * (k : ℝ) ^ 3)) := mul_le_mul_of_nonneg_left hD_small (by positivity)
          _ = (((9 : ℝ) / 10) ^ k * X) / (4 * (k : ℝ) ^ 3) := by ring
          _ = ((9 : ℝ) ^ k / (k : ℝ) ^ 3) / 4 := by rw [h9X]; ring
      linarith only [hpart1, hpart1_bd, hpart2_bd]
    have hU_tot := herr_family U_set Finset.subset_union_left
    have hE_tot := herr_family E_union Finset.subset_union_right
    have hsum_add : ∑ d ∈ D_set, ((∑ T ∈ U_set, err_q (d * ∏ p ∈ T, p)) + (∑ T ∈ E_union, err_q (d * ∏ p ∈ T, p))) ≤
        (9 : ℝ) ^ k / (k : ℝ) ^ 3 := by
      rw [Finset.sum_add_distrib]; linarith only [hU_tot, hE_tot]
    calc C_w * _ ≤ C_w * ((9 : ℝ) ^ k / (k : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hsum_add hCw
      _ = C_w * (9 : ℝ) ^ k / (k : ℝ) ^ 3 := by ring

end BrunSieveTheorems

end Maynard2019PrimesMissingDecimalDigit
