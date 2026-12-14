import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalRoughSetScale
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalTypeIISmoothF10

/-!
# Fixed Smooth Major-Arc and `u10` Equidistribution Bounds on `siftSet`

Establishes:
1. `u10_siftSet_le`: cancellation of the mod-10 local weight `u10 a₀` on `siftSet (10^k) d z`.
2. `fixed_smooth_major_siftSet_le`: cancellation of `e(-(a * d * n / 10^k))` on `siftSet (10^k) d z`
   for every fixed smooth major-arc frequency `a ∈ majorArcFreqsSmooth10 k Q₀` whenever `d * z * k ≤ 10^k`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators Topology
open Filter

section ExponentialAndU10Cancellation

/-- Helper: `e θ = 1 → ∃ z : ℤ, θ = z`. -/
private lemma exists_int_of_e_eq_one {θ : ℝ} (h : e θ = 1) : ∃ z : ℤ, θ = (z : ℝ) := by
  unfold e at h
  rcases Complex.exp_eq_one_iff.mp h with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  have hne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hC : (θ : ℂ) = (z : ℂ) := mul_left_cancel₀ hne (by rw [hz]; ring)
  exact_mod_cast hC

/-- Elementary geometric-sum cancellation: `∑ j ∈ range L, e(-(h * j / L)) = 0` when `0 < |h| < L`. -/
private lemma sum_e_range_eq_zero {L : ℕ} {h : ℤ} (hpos : 0 < h.natAbs) (hlt : h.natAbs < L) :
    ∑ j ∈ Finset.range L, e (-((h : ℝ) * (j : ℝ) / (L : ℝ))) = 0 := by
  set S : ℂ := ∑ j ∈ Finset.range L, e (-((h : ℝ) * (j : ℝ) / (L : ℝ)))
  set ω : ℂ := e (-((h : ℝ) / (L : ℝ)))
  have hω_ne1 : ω ≠ 1 := by
    intro heq
    rcases exists_int_of_e_eq_one heq with ⟨z, hz⟩
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have habs_eq : |(z : ℝ)| = |(h : ℝ) / (L : ℝ)| := by rw [← hz, abs_neg]
    have hlt1 : |(z : ℝ)| < 1 := by
      rw [habs_eq, abs_div, abs_of_pos hLpos, div_lt_one hLpos, ← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast hlt
    have hgt0 : 0 < |(z : ℝ)| := by
      rw [habs_eq, abs_div, abs_of_pos hLpos, div_pos_iff_of_pos_right hLpos, ← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast hpos
    have hz0 : z = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hlt1)
    subst hz0; simp at hgt0
  have hmul : ω * S = S := by
    dsimp [S, ω]
    rw [Finset.mul_sum]
    have hstep : ∀ j ∈ Finset.range L,
        e (-((h : ℝ) / (L : ℝ))) * e (-((h : ℝ) * (j : ℝ) / (L : ℝ))) =
          e (-((h : ℝ) * (((j + 1) % L : ℕ) : ℝ) / (L : ℝ))) := by
      intro j hj
      have hjL : j < L := Finset.mem_range.mp hj
      rw [← e_add]
      by_cases hlast : j + 1 < L
      · rw [Nat.mod_eq_of_lt hlast]; congr 1; push_cast; ring
      · have heqL : j + 1 = L := by omega
        rw [heqL, Nat.mod_self, Nat.cast_zero, mul_zero, zero_div, neg_zero]
        have harg : -((h : ℝ) / (L : ℝ)) + -((h : ℝ) * (j : ℝ) / (L : ℝ)) = 0 + ((-h : ℤ) : ℝ) := by
          have hLne : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
          have hjR : (j : ℝ) + 1 = (L : ℝ) := by exact_mod_cast heqL
          push_cast; field_simp [hLne]
          have h1 : (h : ℝ) * (-1 + -(j : ℝ)) = -(h : ℝ) * ((j : ℝ) + 1) := by ring
          rw [h1, hjR]; ring
        rw [harg, e_add_int]
    rw [Finset.sum_congr rfl hstep]
    refine Finset.sum_bij (fun j _ => (j + 1) % L) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := Finset.mem_range.mp hj₁; have h2 := Finset.mem_range.mp hj₂
      by_cases c1 : j₁ + 1 < L <;> by_cases c2 : j₂ + 1 < L
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at heq; omega
      · rw [Nat.mod_eq_of_lt c1, show j₂ + 1 = L by omega, Nat.mod_self] at heq; omega
      · rw [show j₁ + 1 = L by omega, Nat.mod_self, Nat.mod_eq_of_lt c2] at heq; omega
      · omega
    · intro r hr
      have hrL := Finset.mem_range.mp hr
      by_cases hr0 : r = 0
      · subst hr0; refine ⟨L - 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      · refine ⟨r - 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hrL]
    · intro _ _; rfl
  have : (ω - 1) * S = 0 := by rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hω_ne1)

/-- Elementary Ramanujan-sum vanishing: when `q = 2^u * 5^v` satisfies `4 ∣ q ∨ 25 ∣ q` and
`Nat.Coprime b q`, we have `∑ r ∈ (Finset.range q).filter (·.Coprime q), e(-(b * r / q)) = 0`. -/
private lemma ramanujan_sum_smooth10_eq_zero {q b : ℕ} (hq : 1 ≤ q)
    (hdiv : 4 ∣ q ∨ 25 ∣ q) (hcop : Nat.Coprime b q) :
    ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), e (-(((b * r : ℕ) : ℝ) / (q : ℝ))) = 0 := by
  have hshift : ∃ p : ℕ, p.Prime ∧ p * p ∣ q := by
    rcases hdiv with h4 | h25
    · exact ⟨2, Nat.prime_two, h4⟩
    · exact ⟨5, Nat.prime_five, h25⟩
  rcases hshift with ⟨p, hpp, hp2q⟩
  set s : ℕ := q / p
  have hps : p * s = q := Nat.mul_div_cancel' (dvd_trans (dvd_mul_left p p) hp2q)
  have hps_dvd : p ∣ s := by
    rcases hp2q with ⟨t, ht⟩
    have : s = p * t := Nat.eq_of_mul_eq_mul_left hpp.pos (by rw [hps, ht]; ring)
    exact ⟨t, this⟩
  have hcop_shift : ∀ r : ℕ, Nat.Coprime ((r + s) % q) q ↔ Nat.Coprime r q := by
    intro r
    have h1 : Nat.Coprime ((r + s) % q) q ↔ Nat.Coprime (r + s) q := by
      unfold Nat.Coprime
      rw [show ((r + s) % q).gcd q = q.gcd (r + s) from (Nat.gcd_rec q (r + s)).symm, Nat.gcd_comm]
    rw [h1]
    constructor <;> intro h
    · refine Nat.coprime_of_dvd fun ℓ hℓp hℓr hℓq => ?_
      have hℓs : ℓ ∣ s := by
        rcases hℓp.dvd_mul.mp (hps.symm ▸ hℓq) with hℓp' | hℓs'
        · rw [(Nat.prime_dvd_prime_iff_eq hℓp hpp).mp hℓp']; exact hps_dvd
        · exact hℓs'
      have hdvd1 : ℓ ∣ 1 := by
        have hd := Nat.dvd_gcd (dvd_add hℓr hℓs) hℓq
        rwa [h] at hd
      exact hℓp.not_dvd_one hdvd1
    · refine Nat.coprime_of_dvd fun ℓ hℓp hℓrs hℓq => ?_
      have hℓs : ℓ ∣ s := by
        rcases hℓp.dvd_mul.mp (hps.symm ▸ hℓq) with hℓp' | hℓs'
        · rw [(Nat.prime_dvd_prime_iff_eq hℓp hpp).mp hℓp']; exact hps_dvd
        · exact hℓs'
      have hℓr : ℓ ∣ r := (Nat.dvd_add_left hℓs).mp hℓrs
      have hdvd1 : ℓ ∣ 1 := by
        have hd := Nat.dvd_gcd hℓr hℓq
        rwa [h] at hd
      exact hℓp.not_dvd_one hdvd1
  set S : ℂ := ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), e (-(((b * r : ℕ) : ℝ) / (q : ℝ)))
  set ω : ℂ := e (-((b : ℝ) / (p : ℝ)))
  have hω_ne1 : ω ≠ 1 := by
    intro heq
    rcases exists_int_of_e_eq_one heq with ⟨z, hz⟩
    have hpne : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
    have h1 : -(b : ℝ) = (z : ℝ) * (p : ℝ) := by
      have hz' : (-(b : ℝ)) / (p : ℝ) = (z : ℝ) := by rw [neg_div]; exact hz
      exact (div_eq_iff hpne).mp hz'
    have h2 : -(b : ℤ) = z * (p : ℤ) := by exact_mod_cast h1
    have hbpN : p ∣ b := Int.natCast_dvd_natCast.mp ⟨-z, by linarith⟩
    have hdvd1 : p ∣ 1 := by
      have hd := Nat.dvd_gcd hbpN (dvd_trans (dvd_mul_left p p) hp2q)
      rwa [hcop] at hd
    exact hpp.not_dvd_one hdvd1
  have hmul : ω * S = S := by
    dsimp [S, ω]
    rw [Finset.mul_sum]
    have hstep : ∀ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        e (-((b : ℝ) / (p : ℝ))) * e (-(((b * r : ℕ) : ℝ) / (q : ℝ))) =
          e (-(((b * ((r + s) % q) : ℕ) : ℝ) / (q : ℝ))) := by
      intro r _
      rw [← e_add]
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hdiv_eq : (b : ℝ) / (p : ℝ) = (b : ℝ) * (s : ℝ) / (q : ℝ) := by
        have hpsR : (p : ℝ) * (s : ℝ) = (q : ℝ) := by exact_mod_cast hps
        have hsne : (s : ℝ) ≠ 0 := by
          have : 0 < s := Nat.div_pos (Nat.le_of_dvd (by omega) (dvd_trans (dvd_mul_left p p) hp2q)) hpp.pos
          exact_mod_cast this.ne'
        rw [← hpsR, mul_div_mul_right _ _ hsne]
      have hmod : ∃ t : ℕ, r + s = (r + s) % q + t * q := ⟨(r + s) / q, by rw [mul_comm, Nat.mod_add_div]⟩
      rcases hmod with ⟨t, ht⟩
      have htR : (r : ℝ) + (s : ℝ) = (((r + s) % q : ℕ) : ℝ) + (t : ℝ) * (q : ℝ) := by exact_mod_cast ht
      have harg : -((b : ℝ) / (p : ℝ)) + -(((b * r : ℕ) : ℝ) / (q : ℝ)) =
          -(((b * ((r + s) % q) : ℕ) : ℝ) / (q : ℝ)) + ((-(b * t : ℕ) : ℤ) : ℝ) := by
        rw [hdiv_eq]; push_cast
        have h2 : -((b : ℝ) * (s : ℝ) / (q : ℝ)) + -((b : ℝ) * (r : ℝ) / (q : ℝ)) =
            -((b : ℝ) * ((r : ℝ) + (s : ℝ)) / (q : ℝ)) := by ring
        rw [h2, htR]; field_simp [hqpos.ne']; ring
      rw [harg, e_add_int]
    rw [Finset.sum_congr rfl hstep]
    refine Finset.sum_bij (fun r _ => (r + s) % q) ?_ ?_ ?_ ?_
    · intro r hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),
        (hcop_shift r).mpr (Finset.mem_filter.mp hr).2⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
      have hs_lt : s < q := Nat.div_lt_self (by omega) hpp.one_lt
      by_cases c1 : r₁ + s < q <;> by_cases c2 : r₂ + s < q
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at heq; omega
      · rw [Nat.mod_eq_of_lt c1, show (r₂ + s) % q = r₂ + s - q by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at heq; omega
      · rw [show (r₁ + s) % q = r₁ + s - q by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)], Nat.mod_eq_of_lt c2] at heq; omega
      · rw [show (r₁ + s) % q = r₁ + s - q by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)],
          show (r₂ + s) % q = r₂ + s - q by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at heq; omega
    · intro r hr
      have hrq := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hs_le : s ≤ q := Nat.div_le_self q p
      set r₀ : ℕ := (r + q - s) % q
      have hr₀_eq : (r₀ + s) % q = r := by
        dsimp [r₀]
        rw [Nat.mod_add_mod, show r + q - s + s = r + q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hrq]
      refine ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩, hr₀_eq⟩
      exact (hcop_shift r₀).mp (hr₀_eq.symm ▸ (Finset.mem_filter.mp hr).2)
    · intro _ _; rfl
  have : (ω - 1) * S = 0 := by rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hω_ne1)

/-- `u10` cancellation on any `siftSet (10 ^ k) d z` with `z ≥ (10^k)^(6/100)` and `d` `z`-rough. -/
theorem u10_siftSet_le {a₀ : ℕ} (ha₀ : a₀ < 10) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
      ∀ d z : ℕ, 1 ≤ d → d < 10 ^ k →
        ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ) →
        Nat.Coprime d 10 →
        |∑ n ∈ siftSet (10 ^ k) d z, u10 a₀ (d * n)| ≤
          10 + ε * (((10 ^ k : ℕ) : ℝ) / (d : ℝ)) / (k : ℝ) := by
  obtain ⟨K_ap, hK_ap300, hK_ap⟩ := roughSet_modEq_asymp (q := 10) (by norm_num) (show 0 < ε / 4 by positivity)
  obtain ⟨K_z, hK_z⟩ := eventually_poly_le_pow10_rpow (11 : ℝ) 0 (show (0 : ℝ) < 1 / 2500 by norm_num)
  refine ⟨max K_ap K_z, le_trans hK_ap300 (le_max_left _ _), fun k hk d z hd1 hdlt hz hd_cop10 => ?_⟩
  have hk_ap : K_ap ≤ k := le_trans (le_max_left _ _) hk
  have hk_z : K_z ≤ k := le_trans (le_max_right _ _) hk
  have hz11 : 11 ≤ z := by
    have h1 : (11 : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) := by simpa using hK_z k hk_z
    exact_mod_cast h1.trans hz
  have h10k_pos : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
  rw [siftSet_eq_roughSet h10k_pos hd1]
  set N : ℕ := (10 ^ k - 1) / d
  have hN_le : N ≤ 10 ^ k := (Nat.div_le_self _ d).trans (Nat.sub_le _ 1)
  have hN_leR : (N : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hd1 : (0 : ℝ) < (d : ℝ))]
    have : N * d ≤ 10 ^ k := (Nat.div_mul_le_self _ d).trans (Nat.sub_le _ 1)
    exact_mod_cast this
  have hfib : ∑ n ∈ roughSet N z, u10 a₀ (d * n) =
      ∑ r ∈ ({1, 3, 7, 9} : Finset ℕ),
        u10 a₀ r * (((roughSet N z).filter (fun n => d * n ≡ r [MOD 10])).card : ℝ) := by
    have hmaps : ∀ n ∈ roughSet N z, (d * n) % 10 ∈ ({1, 3, 7, 9} : Finset ℕ) := by
      intro n hn
      have hn_cop10 : Nat.Coprime n 10 := by
        refine Nat.coprime_of_dvd fun p hpp hpn hp10 => ?_
        have hpz := (mem_roughSet.mp hn).2.2 p hpp hpn
        have hp_le := Nat.le_of_dvd (by norm_num) hp10
        omega
      have hdn_cop10 : Nat.Coprime (d * n) 10 := hd_cop10.mul_left hn_cop10
      have hcop_mod : Nat.Coprime ((d * n) % 10) 10 := by
        unfold Nat.Coprime
        rw [show ((d * n) % 10).gcd 10 = (10 : ℕ).gcd (d * n) from (Nat.gcd_rec 10 (d * n)).symm, Nat.gcd_comm]
        exact hdn_cop10
      have hlt : (d * n) % 10 < 10 := Nat.mod_lt _ (by norm_num)
      interval_cases h : (d * n) % 10 <;> simp_all [Nat.Coprime]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr10 : r % 10 = r := by fin_cases hr <;> rfl
    have hfeq : (roughSet N z).filter (fun n => (d * n) % 10 = r) =
        (roughSet N z).filter (fun n => d * n ≡ r [MOD 10]) := by
      ext n; simp only [Finset.mem_filter, Nat.ModEq, hr10]
    rw [hfeq]
    calc ∑ n ∈ (roughSet N z).filter (fun n => d * n ≡ r [MOD 10]), u10 a₀ (d * n)
        = ∑ _n ∈ (roughSet N z).filter (fun n => d * n ≡ r [MOD 10]), u10 a₀ r := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [← u10_mod10 a₀ (d * n), ← u10_mod10 a₀ r]
          exact congrArg (u10 a₀) (Finset.mem_filter.mp hn).2
      _ = u10 a₀ r * (((roughSet N z).filter (fun n => d * n ≡ r [MOD 10])).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hfib]
  have hzero : ∑ r ∈ ({1, 3, 7, 9} : Finset ℕ), u10 a₀ r * ((1 / (Nat.totient 10 : ℝ)) * ((roughSet N z).card : ℝ)) = 0 := by
    rw [← Finset.sum_mul]
    have hsum0 : ∑ r ∈ ({1, 3, 7, 9} : Finset ℕ), u10 a₀ r = 0 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      linarith [sum_u10_coprime10 ha₀]
    rw [hsum0, zero_mul]
  rw [← sub_zero (∑ r ∈ ({1, 3, 7, 9} : Finset ℕ), _), ← hzero, ← Finset.sum_sub_distrib]
  obtain ⟨u, hu_cop, hdu1⟩ := exists_mul_modEq_one_of_coprime (by norm_num : 1 ≤ 10) hd_cop10
  have hpt : ∀ r ∈ ({1, 3, 7, 9} : Finset ℕ),
      |u10 a₀ r * (((roughSet N z).filter (fun n => d * n ≡ r [MOD 10])).card : ℝ) -
        u10 a₀ r * ((1 / (Nat.totient 10 : ℝ)) * ((roughSet N z).card : ℝ))| ≤
      1 + (ε / 4) * (N : ℝ) / (k : ℝ) := by
    intro r hr
    have hrcop : Nat.Coprime r 10 := by fin_cases hr <;> decide
    have hfilt : (roughSet N z).filter (fun n => d * n ≡ r [MOD 10]) =
        (roughSet N z).filter (fun n => n ≡ r * u [MOD 10]) := by
      ext n; simp only [Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      constructor
      · intro hdn
        have h1 : (d * u) * n ≡ u * r [MOD 10] := by simpa [mul_assoc, mul_left_comm, mul_comm] using hdn.mul_left u
        have h2 : (d * u) * n ≡ 1 * n [MOD 10] := hdu1.mul_right n
        simpa [one_mul, mul_comm] using h2.symm.trans h1
      · intro hnr
        have h1 : d * n ≡ d * (r * u) [MOD 10] := hnr.mul_left d
        have h2 : r * (d * u) ≡ r * 1 [MOD 10] := hdu1.mul_left r
        rw [show d * (r * u) = r * (d * u) by ring] at h1
        simpa [mul_one] using h1.trans h2
    rw [hfilt, ← mul_sub, abs_mul]
    have hap := hK_ap k hk_ap z N (r * u) hz hN_le (hrcop.mul_left hu_cop)
    have hu1 := abs_u10_le_one ha₀ r
    calc |u10 a₀ r| * |_| ≤ 1 * (1 + (ε / 4) * (N : ℝ) / (k : ℝ)) :=
          mul_le_mul hu1 hap (abs_nonneg _) (by norm_num)
      _ = 1 + (ε / 4) * (N : ℝ) / (k : ℝ) := one_mul _
  calc |∑ r ∈ ({1, 3, 7, 9} : Finset ℕ), _|
      ≤ ∑ r ∈ ({1, 3, 7, 9} : Finset ℕ), |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ ({1, 3, 7, 9} : Finset ℕ), (1 + (ε / 4) * (N : ℝ) / (k : ℝ)) := Finset.sum_le_sum hpt
    _ = 4 * (1 + (ε / 4) * (N : ℝ) / (k : ℝ)) := by simp; ring
    _ = 4 + ε * (N : ℝ) / (k : ℝ) := by ring
    _ ≤ 10 + ε * (((10 ^ k : ℕ) : ℝ) / (d : ℝ)) / (k : ℝ) := by
        have hdiv : ε * (N : ℝ) / (k : ℝ) ≤ ε * (((10 ^ k : ℕ) : ℝ) / (d : ℝ)) / (k : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN_leR hε.le) (by positivity)
        linarith

/-- Helper: extract reduced smooth major-arc representation for `a ∈ majorArcFreqsSmooth10 k Q₀`. -/
private lemma smooth_major_reduced_rep {k Q₀ a : ℕ} (hkQ₀ : Q₀ ≤ k)
    (ha : a ∈ majorArcFreqsSmooth10 k Q₀) :
    ∃ (q b : ℕ) (h : ℤ),
      1 ≤ q ∧ q ≤ Q₀ ∧ coprime10Part q = 1 ∧ Nat.Coprime b q ∧ h.natAbs ≤ Q₀ ∧
      (q ∣ 10 → h ≠ 0) ∧
      ∀ n : ℕ, e (-(((a * n : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ))) =
        e (-(((b * n : ℕ) : ℝ) / (q : ℝ))) * e (-((h : ℝ) * (n : ℝ) / ((10 ^ k : ℕ) : ℝ))) := by
  classical
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  have hXpos : 0 < X := by dsimp [X]; positivity
  rcases Finset.mem_filter.mp ha with ⟨ha_nt, q₁, b₁, hq₁_1, hq₁_le, hsm₁, hdist₁⟩
  set g : ℕ := Nat.gcd b₁.natAbs q₁
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right _ (by omega)
  set q : ℕ := q₁ / g
  have hq_pos : 1 ≤ q := (Nat.le_div_iff_mul_le hg_pos).mpr
    (by rw [one_mul]; exact Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _))
  have hq_le : q ≤ Q₀ := (Nat.div_le_self q₁ g).trans hq₁_le
  have hq_dvd_q₁ : q ∣ q₁ := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
  have hsm : coprime10Part q = 1 := by
    have hdvd_q : coprime10Part q ∣ q :=
      ⟨smooth10Part q, by rw [mul_comm]; exact (smooth10Part_mul_coprime10Part hq_pos).symm⟩
    have hdvd : coprime10Part q ∣ coprime10Part q₁ := by
      have h1 : coprime10Part q ∣ q₁ := dvd_trans hdvd_q hq_dvd_q₁
      have hcop : Nat.Coprime (coprime10Part q) (smooth10Part q₁) := by
        have h10 := coprime10Part_coprime_ten hq_pos
        unfold smooth10Part
        exact ((h10.coprime_dvd_right (by norm_num)).pow_right _).mul_right
          ((h10.coprime_dvd_right (by norm_num)).pow_right _)
      rw [← smooth10Part_mul_coprime10Part hq₁_1] at h1
      exact hcop.dvd_of_dvd_mul_left h1
    rw [hsm₁] at hdvd; exact Nat.dvd_one.mp hdvd
  have hq_dvd_10k : q ∣ 10 ^ k :=
    smooth10_dvd_pow10 hq_pos hsm (hq_le.trans (hkQ₀.trans Nat.lt_two_pow_self.le))
  set b_int : ℤ := b₁ / (g : ℤ)
  have hbq_eq : (b_int : ℝ) / (q : ℝ) = (b₁ : ℝ) / (q₁ : ℝ) := by
    have hg_dvd_b : (g : ℤ) ∣ b₁ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hg_dvd_q : g ∣ q₁ := Nat.gcd_dvd_right _ _
    have hb_eq : (b₁ : ℝ) = (g : ℝ) * (b_int : ℝ) := by exact_mod_cast (Int.mul_ediv_cancel' hg_dvd_b).symm
    have hq_eq : (q₁ : ℝ) = (g : ℝ) * (q : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hg_dvd_q).symm
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
    rw [hb_eq, hq_eq]; field_simp [hgR]
  have hqZ_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast (show 0 < q by omega)
  set b : ℕ := Int.toNat ((b_int % (q : ℤ) + (q : ℤ)) % (q : ℤ))
  have hb_nn : 0 ≤ (b_int % (q : ℤ) + (q : ℤ)) % (q : ℤ) := Int.emod_nonneg _ hqZ_pos.ne'
  have hmod_b : (b : ℤ) ≡ b_int [ZMOD (q : ℤ)] := by
    dsimp [b]; rw [Int.toNat_of_nonneg hb_nn]
    change ((b_int % (q : ℤ) + (q : ℤ)) % (q : ℤ)) % (q : ℤ) = b_int % (q : ℤ)
    rw [Int.emod_emod, Int.add_emod_right, Int.emod_emod]
  have hcop_bq : Nat.Coprime b q := by
    have hcop_bi : Nat.Coprime b_int.natAbs q := by
      have hnatAbs : b_int.natAbs = b₁.natAbs / g := by
        have := congrArg Int.natAbs (Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_left b₁.natAbs q₁)))
        rw [Int.natAbs_mul, Int.natAbs_natCast] at this
        exact (Nat.div_eq_of_eq_mul_right (by omega) this.symm).symm
      rw [hnatAbs]; exact Nat.coprime_div_gcd_div_gcd hg_pos
    have hgcd_eq : Int.gcd (b : ℤ) (q : ℤ) = Int.gcd b_int (q : ℤ) := by
      rcases Int.ModEq.dvd hmod_b.symm with ⟨t, ht⟩
      have hb_eq : (b : ℤ) = b_int + t * (q : ℤ) := by linarith
      rw [hb_eq, Int.gcd_comm, Int.gcd_add_mul_right_right, Int.gcd_comm]
    simpa [Nat.Coprime, Int.gcd] using hgcd_eq.trans hcop_bi
  set h : ℤ := (a : ℤ) - b_int * ((10 ^ k / q : ℕ) : ℤ)
  have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have h_eq : (a : ℝ) / X - (b_int : ℝ) / (q : ℝ) = (h : ℝ) / X := by
    have hmul : (q : ℝ) * ((10 ^ k / q : ℕ) : ℝ) = X := by dsimp [X]; exact_mod_cast Nat.mul_div_cancel' hq_dvd_10k
    have h0 : ((10 ^ k / q : ℕ) : ℝ) ≠ 0 := by
      have := Nat.div_pos (Nat.le_of_dvd (by positivity) hq_dvd_10k) hq_pos; exact_mod_cast this.ne'
    have hdiv_eq : (b_int : ℝ) / (q : ℝ) = (b_int : ℝ) * ((10 ^ k / q : ℕ) : ℝ) / X := by
      rw [← hmul, mul_div_mul_right _ _ h0]
    rw [hdiv_eq, ← sub_div]; dsimp [h]; push_cast; rfl
  have hh_le_Q₀ : h.natAbs ≤ Q₀ := by
    have habs : |(h : ℝ)| / X ≤ (Q₀ : ℝ) / ((q : ℝ) * X) := by
      rw [← abs_of_pos hXpos, ← abs_div, ← h_eq, hbq_eq, abs_of_pos hXpos]
      have hdist₁' : |(a : ℝ) / X - (b₁ : ℝ) / (q₁ : ℝ)| ≤ (Q₀ : ℝ) / ((q₁ : ℝ) * X) := hdist₁
      refine hdist₁'.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_le_self q₁ g) hXpos.le
    have h1 : |(h : ℝ)| ≤ (Q₀ : ℝ) / (q : ℝ) :=
      (div_le_div_iff_of_pos_right hXpos).mp (by simpa [div_div] using habs)
    have h2 : (h.natAbs : ℝ) ≤ (Q₀ : ℝ) := by
      have : (Q₀ : ℝ) / (q : ℝ) ≤ (Q₀ : ℝ) := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hq_pos)
      have hcast : |(h : ℝ)| = (h.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
      linarith
    exact_mod_cast h2
  refine ⟨q, b, h, hq_pos, hq_le, hsm, hcop_bq, hh_le_Q₀, ?_, ?_⟩
  · intro hq10 hh0
    have ha_nt' := Finset.mem_filter.mp ha_nt
    have h10k_div : 10 ^ (k - 1) ∣ 10 ^ k / q := by
      rcases hq10 with ⟨m, hm⟩
      have h10k : 10 ^ k = 10 * 10 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      have hdiv : 10 ^ k / q = m * 10 ^ (k - 1) :=
        Nat.div_eq_of_eq_mul_right (by omega) (by rw [h10k, hm]; ring)
      rw [hdiv]; exact dvd_mul_left _ _
    have ha_eqZ : (a : ℤ) = b_int * ((10 ^ k / q : ℕ) : ℤ) := sub_eq_zero.mp hh0
    have h10k1_dvd_a : 10 ^ (k - 1) ∣ a := Int.natCast_dvd_natCast.mp (by
      rw [ha_eqZ]; exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr h10k_div) _)
    exact ha_nt'.2 h10k1_dvd_a
  · intro n
    rcases Int.ModEq.dvd hmod_b with ⟨z₀, hz₀⟩
    have hz₀R : (b_int : ℝ) = (b : ℝ) + (q : ℝ) * (z₀ : ℝ) := by
      have := congrArg (fun x : ℤ => (x : ℝ)) hz₀; push_cast at this; linarith
    have ha_rep : (a : ℝ) / X = (b : ℝ) / (q : ℝ) + (h : ℝ) / X + (z₀ : ℝ) := by
      have h1 : (a : ℝ) / X = (b_int : ℝ) / (q : ℝ) + (h : ℝ) / X := by linarith
      rw [h1, hz₀R, add_div, mul_div_cancel_left₀ _ hq_posR.ne']; ring
    rw [← e_add]
    have harg : -(((a * n : ℕ) : ℝ) / X) =
        (-(((b * n : ℕ) : ℝ) / (q : ℝ)) + -((h : ℝ) * (n : ℝ) / X)) +
          ((-(z₀ * (n : ℤ)) : ℤ) : ℝ) := by
      have h1 : ((a * n : ℕ) : ℝ) / X = ((a : ℝ) / X) * (n : ℝ) := by push_cast; ring
      rw [h1, ha_rep]; push_cast; ring
    rw [harg, e_add_int]

/-- Helper: freezing error on `L` slices `cut j = ⌊(j / L) * N₁⌋₊`. -/
private lemma smooth_major_freeze_le {k Q₀ L q b d z N₁ a : ℕ} {h : ℤ}
    (hL_pos : 1 ≤ L) (hd1 : 1 ≤ d) (hh_le_Q₀ : h.natAbs ≤ Q₀)
    (hN1_hi : (d : ℝ) * (N₁ : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) + (d : ℝ))
    (hN1_lo : ((10 ^ k : ℕ) : ℝ) ≤ (d : ℝ) * (N₁ : ℝ))
    (he_rew : ∀ n : ℕ, e (-(((a * (d * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ))) =
      e (-(((b * (d * n) : ℕ) : ℝ) / (q : ℝ))) * e (-((h : ℝ) * ((d * n : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))) :
    let cut : ℕ → ℕ := fun j => if j = 0 then 0 else ⌊((j : ℝ) / (L : ℝ)) * (N₁ : ℝ)⌋₊
    let slice : ℕ → Finset ℕ := fun j => roughSet (cut (j + 1)) z \ roughSet (cut j) z
    ‖(∑ n ∈ roughSet N₁ z, e (-(((a * (d * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))) -
      ∑ j ∈ Finset.range L, e (-((h : ℝ) * (j : ℝ) / (L : ℝ))) *
        ∑ n ∈ slice j, e (-(((b * (d * n) : ℕ) : ℝ) / (q : ℝ)))‖ ≤
      (2 * Real.pi * (Q₀ : ℝ) / (L : ℝ)) * ((roughSet N₁ z).card : ℝ) +
      (4 * Real.pi * (Q₀ : ℝ) * (d : ℝ) / ((10 ^ k : ℕ) : ℝ)) * ((roughSet N₁ z).card : ℝ) := by
  intro cut slice
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hcut_mono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → cut j₁ ≤ cut j₂ := fun j₁ j₂ hle => by
    dsimp [cut]; split_ifs with h1 h2 h2
    · omega
    · omega
    · omega
    · exact Nat.floor_mono (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)) (Nat.cast_nonneg _))
  have hcut_L : cut L = N₁ := by
    dsimp [cut]; simp only [show L ≠ 0 by omega, ↓reduceIte,
      div_self (by exact_mod_cast (show L ≠ 0 by omega) : (L : ℝ) ≠ 0), one_mul, Nat.floor_natCast]
  have hcut_0 : cut 0 = 0 := by simp [cut]
  have hdisj : ∀ j₁ j₂ : ℕ, j₁ ≠ j₂ → Disjoint (slice j₁) (slice j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]; intro n hn1 hn2
    rcases Finset.mem_sdiff.mp hn1 with ⟨h1a, h1b⟩
    rcases Finset.mem_sdiff.mp hn2 with ⟨h2a, h2b⟩
    have hn1_le := (mem_roughSet.mp h1a).2.1; have hn2_le := (mem_roughSet.mp h2a).2.1
    have hn1_gt : cut j₁ < n := by
      by_contra hle; push Not at hle
      exact h1b (mem_roughSet.mpr ⟨(mem_roughSet.mp h1a).1, hle, (mem_roughSet.mp h1a).2.2⟩)
    have hn2_gt : cut j₂ < n := by
      by_contra hle; push Not at hle
      exact h2b (mem_roughSet.mpr ⟨(mem_roughSet.mp h2a).1, hle, (mem_roughSet.mp h2a).2.2⟩)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hcut_mono (j₁ + 1) j₂ (by omega); omega
    · have := hcut_mono (j₂ + 1) j₁ (by omega); omega
  have hunion : (Finset.range L).biUnion slice = roughSet N₁ z := by
    ext n; simp only [Finset.mem_biUnion, Finset.mem_range, slice, Finset.mem_sdiff]
    constructor
    · rintro ⟨j, hjL, hna, _⟩
      exact mem_roughSet.mpr ⟨(mem_roughSet.mp hna).1,
        (mem_roughSet.mp hna).2.1.trans (hcut_L ▸ hcut_mono (j + 1) L (by omega)), (mem_roughSet.mp hna).2.2⟩
    · intro hn
      have hnN₁ := (mem_roughSet.mp hn).2.1
      have hex : ∃ j, j < L ∧ n ≤ cut (j + 1) :=
        ⟨L - 1, by omega, by rw [Nat.sub_add_cancel hL_pos, hcut_L]; exact hnN₁⟩
      set j₀ := Nat.find hex
      have hj₀ := Nat.find_spec hex
      refine ⟨j₀, hj₀.1, mem_roughSet.mpr ⟨(mem_roughSet.mp hn).1, hj₀.2, (mem_roughSet.mp hn).2.2⟩, ?_⟩
      intro hmem
      have hle := (mem_roughSet.mp hmem).2.1
      by_cases hj0 : j₀ = 0
      · rw [hj0, hcut_0] at hle; have := (mem_roughSet.mp hn).1; omega
      · exact Nat.find_min hex (show j₀ - 1 < j₀ by omega) ⟨by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
  conv_lhs => rw [← hunion]
  rw [Finset.sum_biUnion (fun j₁ _ j₂ _ hne => hdisj j₁ j₂ hne), ← Finset.sum_sub_distrib]
  have hslice_err : ∀ j ∈ Finset.range L,
      ‖(∑ n ∈ slice j, e (-(((a * (d * n) : ℕ) : ℝ) / X))) -
        e (-((h : ℝ) * (j : ℝ) / (L : ℝ))) * ∑ n ∈ slice j, e (-(((b * (d * n) : ℕ) : ℝ) / (q : ℝ)))‖ ≤
      (2 * Real.pi * (Q₀ : ℝ) / (L : ℝ) + 4 * Real.pi * (Q₀ : ℝ) * (d : ℝ) / X) * ((slice j).card : ℝ) := by
    intro j hj
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun n _ => he_rew n), ← Finset.sum_sub_distrib]
    calc ‖∑ n ∈ slice j, (e (-(((b * (d * n) : ℕ) : ℝ) / (q : ℝ))) * e (-((h : ℝ) * ((d * n : ℕ) : ℝ) / X)) -
            e (-((h : ℝ) * (j : ℝ) / (L : ℝ))) * e (-(((b * (d * n) : ℕ) : ℝ) / (q : ℝ))))‖
        ≤ ∑ n ∈ slice j, ‖e (-(((b * (d * n) : ℕ) : ℝ) / (q : ℝ))) *
            (e (-((h : ℝ) * ((d * n : ℕ) : ℝ) / X)) - e (-((h : ℝ) * (j : ℝ) / (L : ℝ))))‖ := by
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ => by congr 1; ring)
      _ ≤ ∑ _n ∈ slice j, (2 * Real.pi * (Q₀ : ℝ) / (L : ℝ) + 4 * Real.pi * (Q₀ : ℝ) * (d : ℝ) / X) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [norm_mul, norm_e, one_mul]
          refine (norm_e_sub_e_le _ _).trans ?_
          rcases Finset.mem_sdiff.mp hn with ⟨hna, hnb⟩
          have hn_hi : n ≤ cut (j + 1) := (mem_roughSet.mp hna).2.1
          have hn_lo : cut j < n := by
            by_contra hle; push Not at hle
            exact hnb (mem_roughSet.mpr ⟨(mem_roughSet.mp hna).1, hle, (mem_roughSet.mp hna).2.2⟩)
          have hdn_hi : ((d * n : ℕ) : ℝ) / X ≤ ((j : ℝ) + 1) / (L : ℝ) + (d : ℝ) / X := by
            have h1 : (n : ℝ) ≤ (((j : ℝ) + 1) / (L : ℝ)) * (N₁ : ℝ) := by
              have hfl : (cut (j + 1) : ℝ) ≤ (((j + 1 : ℕ) : ℝ) / (L : ℝ)) * (N₁ : ℝ) := by
                have hceq : cut (j + 1) = ⌊(((j + 1 : ℕ) : ℝ) / (L : ℝ)) * (N₁ : ℝ)⌋₊ := by
                  simp [cut]
                rw [hceq]; exact Nat.floor_le (by positivity)
              push_cast at hfl
              exact (by exact_mod_cast hn_hi : (n : ℝ) ≤ (cut (j + 1) : ℝ)).trans hfl
            have h3 : ((j : ℝ) + 1) / (L : ℝ) ≤ 1 := by
              rw [div_le_one (by exact_mod_cast hL_pos)]
              have hjL : j + 1 ≤ L := by have := Finset.mem_range.mp hj; omega
              have hR : ((j + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hjL
              push_cast at hR; exact hR
            have h4 : (d : ℝ) * (n : ℝ) ≤ (((j : ℝ) + 1) / (L : ℝ)) * (X + (d : ℝ)) := by
              calc (d : ℝ) * (n : ℝ) ≤ (d : ℝ) * ((((j : ℝ) + 1) / (L : ℝ)) * (N₁ : ℝ)) :=
                    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)
                _ = (((j : ℝ) + 1) / (L : ℝ)) * ((d : ℝ) * (N₁ : ℝ)) := by ring
                _ ≤ (((j : ℝ) + 1) / (L : ℝ)) * (X + (d : ℝ)) := mul_le_mul_of_nonneg_left hN1_hi (by positivity)
            have h5 : ((d * n : ℕ) : ℝ) / X ≤ (((j : ℝ) + 1) / (L : ℝ)) * (1 + (d : ℝ) / X) := by
              rw [Nat.cast_mul, div_le_iff₀ hXpos]
              calc (d : ℝ) * (n : ℝ) ≤ (((j : ℝ) + 1) / (L : ℝ)) * (X + (d : ℝ)) := h4
                _ = (((j : ℝ) + 1) / (L : ℝ)) * (1 + (d : ℝ) / X) * X := by field_simp [hXpos.ne']
            have h6 : (((j : ℝ) + 1) / (L : ℝ)) * ((d : ℝ) / X) ≤ (d : ℝ) / X := by
              nlinarith [div_nonneg (Nat.cast_nonneg (α := ℝ) d) hXpos.le]
            have h5' : (((j : ℝ) + 1) / (L : ℝ)) * (1 + (d : ℝ) / X) =
                ((j : ℝ) + 1) / (L : ℝ) + (((j : ℝ) + 1) / (L : ℝ)) * ((d : ℝ) / X) := by ring
            linarith only [h5, h6, h5']
          have hdn_lo : (j : ℝ) / (L : ℝ) - (d : ℝ) / X ≤ ((d * n : ℕ) : ℝ) / X := by
            by_cases hj0 : j = 0
            · subst hj0; simp only [Nat.cast_zero, zero_div]
              have hnn : 0 ≤ ((d * n : ℕ) : ℝ) / X := by positivity
              have hdn_nn : 0 ≤ (d : ℝ) / X := by positivity
              linarith only [hnn, hdn_nn]
            · have h1 : ((j : ℝ) / (L : ℝ)) * (N₁ : ℝ) < (n : ℝ) := by
                have hlt := Nat.lt_floor_add_one (((j : ℝ) / (L : ℝ)) * (N₁ : ℝ))
                have hcutj : cut j = ⌊((j : ℝ) / (L : ℝ)) * (N₁ : ℝ)⌋₊ := by simp [cut, hj0]
                have hn1 : (cut j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_lo
                rw [hcutj] at hn1; linarith
              have h3 : (j : ℝ) / (L : ℝ) * X ≤ (d : ℝ) * (n : ℝ) := by
                calc (j : ℝ) / (L : ℝ) * X ≤ (j : ℝ) / (L : ℝ) * ((d : ℝ) * (N₁ : ℝ)) :=
                      mul_le_mul_of_nonneg_left hN1_lo (by positivity)
                  _ = (d : ℝ) * (((j : ℝ) / (L : ℝ)) * (N₁ : ℝ)) := by ring
                  _ ≤ (d : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg d)
              have h4 : (j : ℝ) / (L : ℝ) ≤ ((d * n : ℕ) : ℝ) / X := by
                rw [le_div_iff₀ hXpos, Nat.cast_mul]; exact h3
              have hdn_nn : 0 ≤ (d : ℝ) / X := by positivity
              linarith only [h4, hdn_nn]
          have hdiff_abs : |((d * n : ℕ) : ℝ) / X - (j : ℝ) / (L : ℝ)| ≤ 1 / (L : ℝ) + 2 * (d : ℝ) / X := by
            rw [abs_le]
            have h1L : ((j : ℝ) + 1) / (L : ℝ) = (j : ℝ) / (L : ℝ) + 1 / (L : ℝ) := add_div _ _ _
            have hdn_nn : 0 ≤ (d : ℝ) / X := by positivity
            have hL_nn : 0 ≤ 1 / (L : ℝ) := by positivity
            have h2d : 2 * (d : ℝ) / X = (d : ℝ) / X + (d : ℝ) / X := by ring
            constructor <;> linarith only [hdn_hi, hdn_lo, h1L, hdn_nn, hL_nn, h2d]
          have habs_arg : |-((h : ℝ) * ((d * n : ℕ) : ℝ) / X) - -((h : ℝ) * (j : ℝ) / (L : ℝ))| ≤
              (Q₀ : ℝ) * (1 / (L : ℝ) + 2 * (d : ℝ) / X) := by
            have hrew : -((h : ℝ) * ((d * n : ℕ) : ℝ) / X) - -((h : ℝ) * (j : ℝ) / (L : ℝ)) =
                -(h : ℝ) * (((d * n : ℕ) : ℝ) / X - (j : ℝ) / (L : ℝ)) := by ring
            rw [hrew, abs_mul, abs_neg]
            have hhR : |(h : ℝ)| ≤ (Q₀ : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hh_le_Q₀
            exact mul_le_mul hhR hdiff_abs (abs_nonneg _) (Nat.cast_nonneg Q₀)
          have hmul := mul_le_mul_of_nonneg_left habs_arg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
          have hrew2 : 2 * Real.pi * ((Q₀ : ℝ) * (1 / (L : ℝ) + 2 * (d : ℝ) / X)) =
              2 * Real.pi * (Q₀ : ℝ) / (L : ℝ) + 4 * Real.pi * (Q₀ : ℝ) * (d : ℝ) / X := by ring
          linarith only [hmul, hrew2]
      _ = (2 * Real.pi * (Q₀ : ℝ) / (L : ℝ) + 4 * Real.pi * (Q₀ : ℝ) * (d : ℝ) / X) * ((slice j).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc ‖∑ j ∈ Finset.range L, _‖ ≤ ∑ j ∈ Finset.range L, ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range L, (2 * Real.pi * (Q₀ : ℝ) / (L : ℝ) + 4 * Real.pi * (Q₀ : ℝ) * (d : ℝ) / X) * ((slice j).card : ℝ) :=
        Finset.sum_le_sum hslice_err
    _ = (2 * Real.pi * (Q₀ : ℝ) / (L : ℝ) + 4 * Real.pi * (Q₀ : ℝ) * (d : ℝ) / X) * ∑ j ∈ Finset.range L, ((slice j).card : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ = (2 * Real.pi * (Q₀ : ℝ) / (L : ℝ) + 4 * Real.pi * (Q₀ : ℝ) * (d : ℝ) / X) * ((roughSet N₁ z).card : ℝ) := by
        congr 1; rw [← hunion, Finset.card_biUnion (fun j₁ _ j₂ _ hne => hdisj j₁ j₂ hne), Nat.cast_sum]
    _ = _ := by ring

/-- Helper: cancellation of the frozen slice sum via Ramanujan sum (`4 ∣ q ∨ 25 ∣ q`) or
geometric sum (`q ∣ 10 ∧ h ≠ 0`). -/
private lemma smooth_major_main_le {k Q₀ L q b d z N₁ : ℕ} {h : ℤ} {ε : ℝ}
    (hε : 0 < ε) (hL_pos : 1 ≤ L) (hL_gt_Q₀ : Q₀ < L) (hd1 : 1 ≤ d)
    (hq_pos : 1 ≤ q) (hq_le : q ≤ Q₀) (hsm : coprime10Part q = 1) (hcop_bq : Nat.Coprime b q)
    (hh_le_Q₀ : h.natAbs ≤ Q₀) (hq10_ne0 : q ∣ 10 → h ≠ 0)
    (hz_gt_Q₀ : Q₀ + 10 ≤ z) (hz_big_eps : 100 * (L : ℝ) * (Q₀ : ℝ) / ε ≤ (z : ℝ))
    (hd_cop10 : Nat.Coprime d 10)
    (hXd_ge_zk : (z : ℝ) * (k : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) / (d : ℝ))
    (hN₁_le_10k : N₁ ≤ 10 ^ k) (hN₁_le_2Xd : (N₁ : ℝ) ≤ 2 * (((10 ^ k : ℕ) : ℝ) / (d : ℝ)))
    (hk_pos : 1 ≤ k)
    (hAP : ∀ M : ℕ, M ≤ 10 ^ k → ∀ r : ℕ, Nat.Coprime r q →
      |(((roughSet M z).filter (fun n => n ≡ r [MOD q])).card : ℝ) -
          (1 / (Nat.totient q : ℝ)) * ((roughSet M z).card : ℝ)| ≤
        1 + (ε / (32 * (L : ℝ) * (Q₀ : ℝ))) * (M : ℝ) / (k : ℝ))
    (hSC : ∀ j ∈ Finset.Icc 1 L,
      |((roughSet ⌊((j : ℝ) / (L : ℝ)) * (N₁ : ℝ)⌋₊ z).card : ℝ) -
          ((j : ℝ) / (L : ℝ)) * ((roughSet N₁ z).card : ℝ)| ≤
        (ε / (16 * (L : ℝ))) * (N₁ : ℝ) / (k : ℝ)) :
    let cut : ℕ → ℕ := fun j => if j = 0 then 0 else ⌊((j : ℝ) / (L : ℝ)) * (N₁ : ℝ)⌋₊
    let slice : ℕ → Finset ℕ := fun j => roughSet (cut (j + 1)) z \ roughSet (cut j) z
    ‖∑ j ∈ Finset.range L, e (-((h : ℝ) * (j : ℝ) / (L : ℝ))) *
        ∑ n ∈ slice j, e (-(((b * (d * n) : ℕ) : ℝ) / (q : ℝ)))‖ ≤
      (ε / 2) * (((10 ^ k : ℕ) : ℝ) / (d : ℝ)) / (k : ℝ) := by
  intro cut slice
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  set ε_ap : ℝ := ε / (32 * (L : ℝ) * (Q₀ : ℝ))
  set ε_sc : ℝ := ε / (16 * (L : ℝ))
  have hQ₀_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast (show 0 < Q₀ by omega)
  have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hε_ap : 0 < ε_ap := by dsimp [ε_ap]; positivity
  have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hcut_mono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → cut j₁ ≤ cut j₂ := fun j₁ j₂ hle => by
    dsimp [cut]; split_ifs with h1 h2 h2
    · omega
    · omega
    · omega
    · exact Nat.floor_mono (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)) (Nat.cast_nonneg _))
  have hcut_L : cut L = N₁ := by
    dsimp [cut]; simp only [show L ≠ 0 by omega, ↓reduceIte,
      div_self hL_posR.ne', one_mul, Nat.floor_natCast]
  have hcut_0 : cut 0 = 0 := by simp [cut]
  have hd_cop_q : Nat.Coprime d q := by
    have hq_uv : q = 2 ^ q.factorization 2 * 5 ^ q.factorization 5 := by
      have := smooth10Part_mul_coprime10Part hq_pos
      rw [hsm, mul_one] at this; simpa [smooth10Part] using this.symm
    rw [hq_uv]
    exact ((hd_cop10.coprime_dvd_right (by norm_num : 2 ∣ 10)).pow_right _).mul_right
      ((hd_cop10.coprime_dvd_right (by norm_num : 5 ∣ 10)).pow_right _)
  obtain ⟨u_d, hud_cop, hdu1⟩ := exists_mul_modEq_one_of_coprime hq_pos hd_cop_q
  set R_q : ℂ := ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), e (-(((b * r : ℕ) : ℝ) / (q : ℝ)))
  have hrough_mod_exp : ∀ M : ℕ, M ≤ 10 ^ k →
      ‖(∑ n ∈ roughSet M z, e (-(((b * (d * n) : ℕ) : ℝ) / (q : ℝ)))) -
        (R_q / (Nat.totient q : ℂ)) * ((roughSet M z).card : ℂ)‖ ≤
        (q : ℝ) * (1 + ε_ap * (M : ℝ) / (k : ℝ)) := by
    intro M hM
    have hmaps : ∀ n ∈ roughSet M z, (d * n) % q ∈ (Finset.range q).filter (fun r => Nat.Coprime r q) := by
      intro n hn
      have hn_cop : Nat.Coprime n q := by
        refine Nat.coprime_of_dvd fun p hpp hpn hpq => ?_
        have hpz := (mem_roughSet.mp hn).2.2 p hpp hpn
        have hp_le := Nat.le_of_dvd (by omega) hpq; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
      unfold Nat.Coprime
      rw [show ((d * n) % q).gcd q = q.gcd (d * n) from (Nat.gcd_rec q (d * n)).symm, Nat.gcd_comm]
      exact hd_cop_q.mul_left hn_cop
    have hfib : ∑ n ∈ roughSet M z, e (-(((b * (d * n) : ℕ) : ℝ) / (q : ℝ))) =
        ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          e (-(((b * r : ℕ) : ℝ) / (q : ℝ))) * (((roughSet M z).filter (fun n => d * n ≡ r [MOD q])).card : ℂ) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrq : r < q := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hfeq : (roughSet M z).filter (fun n => (d * n) % q = r) =
          (roughSet M z).filter (fun n => d * n ≡ r [MOD q]) := by
        ext n; simp only [Finset.mem_filter, Nat.ModEq, Nat.mod_eq_of_lt hrq]
      rw [hfeq]
      calc ∑ n ∈ (roughSet M z).filter (fun n => d * n ≡ r [MOD q]), e (-(((b * (d * n) : ℕ) : ℝ) / (q : ℝ)))
          = ∑ _n ∈ (roughSet M z).filter (fun n => d * n ≡ r [MOD q]), e (-(((b * r : ℕ) : ℝ) / (q : ℝ))) := by
            refine Finset.sum_congr rfl fun n hn => ?_
            have hmod : (d * n) % q = r := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hrq] using (Finset.mem_filter.mp hn).2
            have hdiv : ∃ t : ℕ, d * n = r + t * q :=
              ⟨(d * n) / q, by rw [← hmod, mul_comm ((d * n) / q) q, Nat.mod_add_div]⟩
            rcases hdiv with ⟨t, ht⟩
            have htR : ((d * n : ℕ) : ℝ) = (r : ℝ) + (t : ℝ) * (q : ℝ) := by exact_mod_cast ht
            have harg : -(((b * (d * n) : ℕ) : ℝ) / (q : ℝ)) =
                -(((b * r : ℕ) : ℝ) / (q : ℝ)) + ((-(b * t : ℕ) : ℤ) : ℝ) := by
              rw [Nat.cast_mul, htR, Nat.cast_mul, Int.cast_neg, Int.cast_natCast, Nat.cast_mul]
              field_simp [hq_posR.ne']; ring
            rw [harg, e_add_int]
        _ = e (-(((b * r : ℕ) : ℝ) / (q : ℝ))) * (((roughSet M z).filter (fun n => d * n ≡ r [MOD q])).card : ℂ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hRrew : (R_q / (Nat.totient q : ℂ)) * ((roughSet M z).card : ℂ) =
        ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          e (-(((b * r : ℕ) : ℝ) / (q : ℝ))) * (((1 / (Nat.totient q : ℝ)) * ((roughSet M z).card : ℝ) : ℝ) : ℂ) := by
      dsimp [R_q]; rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by push_cast; ring
    rw [hfib, hRrew, ← Finset.sum_sub_distrib]
    calc ‖∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), _‖
        ≤ ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            ‖e (-(((b * r : ℕ) : ℝ) / (q : ℝ))) *
              ((((roughSet M z).filter (fun n => d * n ≡ r [MOD q])).card : ℝ) -
                (1 / (Nat.totient q : ℝ)) * ((roughSet M z).card : ℝ) : ℝ)‖ := by
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun r _ => by congr 1; push_cast; ring)
      _ ≤ ∑ _r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), (1 + ε_ap * (M : ℝ) / (k : ℝ)) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [norm_mul, norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs]
          have hrcop : Nat.Coprime r q := (Finset.mem_filter.mp hr).2
          have hfilt : (roughSet M z).filter (fun n => d * n ≡ r [MOD q]) =
              (roughSet M z).filter (fun n => n ≡ r * u_d [MOD q]) := by
            ext n; simp only [Finset.mem_filter]
            refine and_congr_right fun _ => ?_
            constructor
            · intro hdn
              have h1 : (d * u_d) * n ≡ u_d * r [MOD q] := by simpa [mul_assoc, mul_left_comm, mul_comm] using hdn.mul_left u_d
              have h2 : (d * u_d) * n ≡ 1 * n [MOD q] := hdu1.mul_right n
              simpa [one_mul, mul_comm] using h2.symm.trans h1
            · intro hnr
              have h1 : d * n ≡ d * (r * u_d) [MOD q] := hnr.mul_left d
              have h2 : r * (d * u_d) ≡ r * 1 [MOD q] := hdu1.mul_left r
              rw [show d * (r * u_d) = r * (d * u_d) by ring] at h1
              simpa [mul_one] using h1.trans h2
          rw [hfilt]; exact hAP M hM (r * u_d) (hrcop.mul_left hud_cop)
      _ ≤ (q : ℝ) * (1 + ε_ap * (M : ℝ) / (k : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  have hslice_exp : ∀ j ∈ Finset.range L,
      ‖(∑ n ∈ slice j, e (-(((b * (d * n) : ℕ) : ℝ) / (q : ℝ)))) -
        (R_q / (Nat.totient q : ℂ)) * ((slice j).card : ℂ)‖ ≤
        2 * (q : ℝ) * (1 + ε_ap * (N₁ : ℝ) / (k : ℝ)) := by
    intro j hj
    have hsub : roughSet (cut j) z ⊆ roughSet (cut (j + 1)) z := fun n hn =>
      mem_roughSet.mpr ⟨(mem_roughSet.mp hn).1, (mem_roughSet.mp hn).2.1.trans (hcut_mono j (j + 1) (by omega)), (mem_roughSet.mp hn).2.2⟩
    have hsum_sdiff : ∑ n ∈ slice j, e (-(((b * (d * n) : ℕ) : ℝ) / (q : ℝ))) =
        (∑ n ∈ roughSet (cut (j + 1)) z, e (-(((b * (d * n) : ℕ) : ℝ) / (q : ℝ)))) -
        (∑ n ∈ roughSet (cut j) z, e (-(((b * (d * n) : ℕ) : ℝ) / (q : ℝ)))) := by
      dsimp [slice]; exact eq_sub_of_add_eq (Finset.sum_sdiff hsub)
    have hcard_sdiff : ((slice j).card : ℂ) =
        ((roughSet (cut (j + 1)) z).card : ℂ) - ((roughSet (cut j) z).card : ℂ) := by
      dsimp [slice]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    rw [hsum_sdiff, hcard_sdiff]
    have hrew : (∑ n ∈ roughSet (cut (j + 1)) z, e (-(((b * (d * n) : ℕ) : ℝ) / (q : ℝ)))) -
          (∑ n ∈ roughSet (cut j) z, e (-(((b * (d * n) : ℕ) : ℝ) / (q : ℝ)))) -
          (R_q / (Nat.totient q : ℂ)) * (((roughSet (cut (j + 1)) z).card : ℂ) - ((roughSet (cut j) z).card : ℂ)) =
        ((∑ n ∈ roughSet (cut (j + 1)) z, e (-(((b * (d * n) : ℕ) : ℝ) / (q : ℝ)))) -
          (R_q / (Nat.totient q : ℂ)) * ((roughSet (cut (j + 1)) z).card : ℂ)) -
        ((∑ n ∈ roughSet (cut j) z, e (-(((b * (d * n) : ℕ) : ℝ) / (q : ℝ)))) -
          (R_q / (Nat.totient q : ℂ)) * ((roughSet (cut j) z).card : ℂ)) := by ring
    rw [hrew]
    have hc1 : cut (j + 1) ≤ N₁ := hcut_L ▸ hcut_mono (j + 1) L (by have := Finset.mem_range.mp hj; omega)
    have hc0 : cut j ≤ N₁ := (hcut_mono j (j + 1) (by omega)).trans hc1
    have hb1 := hrough_mod_exp (cut (j + 1)) (hc1.trans hN₁_le_10k)
    have hb0 := hrough_mod_exp (cut j) (hc0.trans hN₁_le_10k)
    have hm1 : (q : ℝ) * (1 + ε_ap * (cut (j + 1) : ℝ) / (k : ℝ)) ≤ (q : ℝ) * (1 + ε_ap * (N₁ : ℝ) / (k : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hc1) hε_ap.le) (by positivity))) (Nat.cast_nonneg q)
    have hm0 : (q : ℝ) * (1 + ε_ap * (cut j : ℝ) / (k : ℝ)) ≤ (q : ℝ) * (1 + ε_ap * (N₁ : ℝ) / (k : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hc0) hε_ap.le) (by positivity))) (Nat.cast_nonneg q)
    exact (norm_sub_le _ _).trans (by linarith only [hb1, hb0, hm1, hm0])
  have hq_dichot : (4 ∣ q ∨ 25 ∣ q) ∨ q ∣ 10 := by
    have hq_uv : q = 2 ^ q.factorization 2 * 5 ^ q.factorization 5 := by
      have := smooth10Part_mul_coprime10Part hq_pos
      rw [hsm, mul_one] at this; simpa [smooth10Part] using this.symm
    set u := q.factorization 2; set v := q.factorization 5
    by_cases hu : 2 ≤ u
    · left; left; rw [hq_uv]; exact dvd_mul_of_dvd_left (by simpa using Nat.pow_dvd_pow 2 hu) _
    · by_cases hv : 2 ≤ v
      · left; right; rw [hq_uv]; exact dvd_mul_of_dvd_right (by simpa using Nat.pow_dvd_pow 5 hv) _
      · right; rw [hq_uv]
        have h2 : 2 ^ u ∣ 2 := by interval_cases u <;> norm_num
        have h5 : 5 ^ v ∣ 5 := by interval_cases v <;> norm_num
        exact mul_dvd_mul h2 h5
  have hL_q_err : 2 * (L : ℝ) * (q : ℝ) * (1 + ε_ap * (N₁ : ℝ) / (k : ℝ)) ≤ (ε / 4) * (X / (d : ℝ)) / (k : ℝ) := by
    have hqQ : (q : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hq_le
    have hterm1 : 2 * (L : ℝ) * (q : ℝ) ≤ (ε / 8) * (X / (d : ℝ)) / (k : ℝ) := by
      have h1 : 2 * (L : ℝ) * (q : ℝ) ≤ 2 * (L : ℝ) * (Q₀ : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) L]
      have h2 : 100 * (L : ℝ) * (Q₀ : ℝ) ≤ (z : ℝ) * ε := (div_le_iff₀ hε).mp hz_big_eps
      have h3 : (z : ℝ) ≤ (X / (d : ℝ)) / (k : ℝ) :=
        (le_div_iff₀ (by exact_mod_cast hk_pos : (0 : ℝ) < (k : ℝ))).mpr hXd_ge_zk
      have h4 : 100 * (L : ℝ) * (Q₀ : ℝ) ≤ ((X / (d : ℝ)) / (k : ℝ)) * ε :=
        h2.trans (mul_le_mul_of_nonneg_right h3 hε.le)
      have h5 : (ε / 8) * (X / (d : ℝ)) / (k : ℝ) = ((X / (d : ℝ)) / (k : ℝ)) * ε / 8 := by ring
      have hnn : 0 ≤ (L : ℝ) * (Q₀ : ℝ) := by positivity
      linarith only [h1, h4, h5, hnn]
    have hterm2 : 2 * (L : ℝ) * (q : ℝ) * (ε_ap * (N₁ : ℝ) / (k : ℝ)) ≤ (ε / 8) * (X / (d : ℝ)) / (k : ℝ) := by
      calc 2 * (L : ℝ) * (q : ℝ) * (ε_ap * (N₁ : ℝ) / (k : ℝ))
          ≤ 2 * (L : ℝ) * (Q₀ : ℝ) * (ε_ap * (2 * (X / (d : ℝ))) / (k : ℝ)) := by
            refine mul_le_mul (by nlinarith [Nat.cast_nonneg (α := ℝ) L])
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN₁_le_2Xd hε_ap.le) (by positivity))
              (by positivity) (by positivity)
        _ = (4 * (L : ℝ) * (Q₀ : ℝ) * ε_ap) * ((X / (d : ℝ)) / (k : ℝ)) := by ring
        _ = (ε / 8) * (X / (d : ℝ)) / (k : ℝ) := by
            have hQ₀_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast (show 0 < Q₀ by omega)
            dsimp [ε_ap]; field_simp [(show (L : ℝ) ≠ 0 by positivity), hQ₀_pos.ne']; ring
    have hdist : 2 * (L : ℝ) * (q : ℝ) * (1 + ε_ap * (N₁ : ℝ) / (k : ℝ)) =
        2 * (L : ℝ) * (q : ℝ) + 2 * (L : ℝ) * (q : ℝ) * (ε_ap * (N₁ : ℝ) / (k : ℝ)) := by ring
    have hqtr : (ε / 8) * (X / (d : ℝ)) / (k : ℝ) + (ε / 8) * (X / (d : ℝ)) / (k : ℝ) =
        (ε / 4) * (X / (d : ℝ)) / (k : ℝ) := by ring
    linarith only [hterm1, hterm2, hdist, hqtr]
  rcases hq_dichot with h4_25 | hq10
  · have hRq0 : R_q = 0 := ramanujan_sum_smooth10_eq_zero hq_pos h4_25 hcop_bq
    calc ‖∑ j ∈ Finset.range L, e (-((h : ℝ) * (j : ℝ) / (L : ℝ))) *
            ∑ n ∈ slice j, e (-(((b * (d * n) : ℕ) : ℝ) / (q : ℝ)))‖
        ≤ ∑ j ∈ Finset.range L, ‖e (-((h : ℝ) * (j : ℝ) / (L : ℝ))) *
            ∑ n ∈ slice j, e (-(((b * (d * n) : ℕ) : ℝ) / (q : ℝ)))‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range L, (2 * (q : ℝ) * (1 + ε_ap * (N₁ : ℝ) / (k : ℝ))) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_mul, norm_e, one_mul]
          have hs := hslice_exp j hj; rw [hRq0, zero_div, zero_mul, sub_zero] at hs; exact hs
      _ = 2 * (L : ℝ) * (q : ℝ) * (1 + ε_ap * (N₁ : ℝ) / (k : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (ε / 2) * (X / (d : ℝ)) / (k : ℝ) := by
          have hnn : 0 ≤ (ε / 4) * (X / (d : ℝ)) / (k : ℝ) := by positivity
          have h2q : (ε / 4) * (X / (d : ℝ)) / (k : ℝ) + (ε / 4) * (X / (d : ℝ)) / (k : ℝ) =
              (ε / 2) * (X / (d : ℝ)) / (k : ℝ) := by ring
          linarith only [hL_q_err, hnn, h2q]
  · have hh_pos : 0 < h.natAbs := Int.natAbs_pos.mpr (hq10_ne0 hq10)
    have hh_lt_L : h.natAbs < L := lt_of_le_of_lt hh_le_Q₀ hL_gt_Q₀
    have hgeom0 : ∑ j ∈ Finset.range L, e (-((h : ℝ) * (j : ℝ) / (L : ℝ))) *
        ((R_q / (Nat.totient q : ℂ)) * (((roughSet N₁ z).card : ℂ) / (L : ℂ))) = 0 := by
      rw [← Finset.sum_mul, sum_e_range_eq_zero hh_pos hh_lt_L, zero_mul]
    rw [← sub_zero (∑ j ∈ Finset.range L, _), ← hgeom0, ← Finset.sum_sub_distrib]
    have hRq_norm : ‖R_q / (Nat.totient q : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_natCast]
      have hφ_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      rw [div_le_one hφ_pos]
      calc ‖R_q‖ ≤ ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), ‖e (-(((b * r : ℕ) : ℝ) / (q : ℝ)))‖ := norm_sum_le _ _
        _ = (((Finset.range q).filter (fun r => Nat.Coprime r q)).card : ℝ) := by simp [norm_e]
        _ = (Nat.totient q : ℝ) := by rw [Nat.totient_eq_card_coprime]; congr 2; ext r; simp [Nat.coprime_comm]
    have hslice_card : ∀ j ∈ Finset.range L,
        |((slice j).card : ℝ) - ((roughSet N₁ z).card : ℝ) / (L : ℝ)| ≤ 2 * ε_sc * (N₁ : ℝ) / (k : ℝ) := by
      intro j hj
      have hsub : roughSet (cut j) z ⊆ roughSet (cut (j + 1)) z := fun n hn =>
        mem_roughSet.mpr ⟨(mem_roughSet.mp hn).1, (mem_roughSet.mp hn).2.1.trans (hcut_mono j (j + 1) (by omega)), (mem_roughSet.mp hn).2.2⟩
      have hcs : ((slice j).card : ℝ) = ((roughSet (cut (j + 1)) z).card : ℝ) - ((roughSet (cut j) z).card : ℝ) := by
        dsimp [slice]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.cast_sub (Finset.card_le_card hsub)]
      rw [hcs]
      have h1 : |((roughSet (cut (j + 1)) z).card : ℝ) - (((j + 1 : ℕ) : ℝ) / (L : ℝ)) * ((roughSet N₁ z).card : ℝ)| ≤
          ε_sc * (N₁ : ℝ) / (k : ℝ) := by
        have hj1_mem : j + 1 ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
        have hcut1 : cut (j + 1) = ⌊(((j + 1 : ℕ) : ℝ) / (L : ℝ)) * (N₁ : ℝ)⌋₊ := by simp [cut]
        rw [hcut1]; exact hSC (j + 1) hj1_mem
      have h0 : |((roughSet (cut j) z).card : ℝ) - ((j : ℝ) / (L : ℝ)) * ((roughSet N₁ z).card : ℝ)| ≤
          ε_sc * (N₁ : ℝ) / (k : ℝ) := by
        by_cases hj0 : j = 0
        · subst hj0; simp only [hcut_0, Nat.cast_zero, zero_div, zero_mul, sub_zero]
          have hemp : roughSet 0 z = ∅ := by ext n; simp only [mem_roughSet, Finset.notMem_empty, iff_false]; omega
          rw [hemp, Finset.card_empty, Nat.cast_zero, abs_zero]; positivity
        · have hj_mem : j ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
          have hcut0 : cut j = ⌊((j : ℝ) / (L : ℝ)) * (N₁ : ℝ)⌋₊ := by simp [cut, hj0]
          rw [hcut0]; exact hSC j hj_mem
      have hrew : ((roughSet (cut (j + 1)) z).card : ℝ) - ((roughSet (cut j) z).card : ℝ) -
            ((roughSet N₁ z).card : ℝ) / (L : ℝ) =
          (((roughSet (cut (j + 1)) z).card : ℝ) - (((j + 1 : ℕ) : ℝ) / (L : ℝ)) * ((roughSet N₁ z).card : ℝ)) -
          (((roughSet (cut j) z).card : ℝ) - ((j : ℝ) / (L : ℝ)) * ((roughSet N₁ z).card : ℝ)) := by
        push_cast; ring
      rw [hrew]
      have htri := (abs_sub _ _).trans (add_le_add h1 h0)
      have h2e : ε_sc * (N₁ : ℝ) / (k : ℝ) + ε_sc * (N₁ : ℝ) / (k : ℝ) = 2 * ε_sc * (N₁ : ℝ) / (k : ℝ) := by ring
      linarith only [htri, h2e]
    have hterm_bd : ∀ j ∈ Finset.range L,
        ‖e (-((h : ℝ) * (j : ℝ) / (L : ℝ))) * (∑ n ∈ slice j, e (-(((b * (d * n) : ℕ) : ℝ) / (q : ℝ)))) -
          e (-((h : ℝ) * (j : ℝ) / (L : ℝ))) * ((R_q / (Nat.totient q : ℂ)) * (((roughSet N₁ z).card : ℂ) / (L : ℂ)))‖ ≤
        2 * (q : ℝ) * (1 + ε_ap * (N₁ : ℝ) / (k : ℝ)) + 2 * ε_sc * (N₁ : ℝ) / (k : ℝ) := by
      intro j hj
      rw [← mul_sub, norm_mul, norm_e, one_mul]
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (∑ n ∈ slice j, e (-(((b * (d * n) : ℕ) : ℝ) / (q : ℝ))))
        ((R_q / (Nat.totient q : ℂ)) * ((slice j).card : ℂ))
        ((R_q / (Nat.totient q : ℂ)) * (((roughSet N₁ z).card : ℂ) / (L : ℂ)))
      refine htri.trans (add_le_add (hslice_exp j hj) ?_)
      rw [← mul_sub, norm_mul]
      have hcast : ‖((slice j).card : ℂ) - ((roughSet N₁ z).card : ℂ) / (L : ℂ)‖ =
          |((slice j).card : ℝ) - ((roughSet N₁ z).card : ℝ) / (L : ℝ)| := by
        have : ((slice j).card : ℂ) - ((roughSet N₁ z).card : ℂ) / (L : ℂ) =
            ((((slice j).card : ℝ) - ((roughSet N₁ z).card : ℝ) / (L : ℝ) : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_eq_abs]
      rw [hcast]
      exact (mul_le_mul hRq_norm (hslice_card j hj) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
    calc ‖∑ j ∈ Finset.range L, _‖ ≤ ∑ j ∈ Finset.range L, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range L, (2 * (q : ℝ) * (1 + ε_ap * (N₁ : ℝ) / (k : ℝ)) + 2 * ε_sc * (N₁ : ℝ) / (k : ℝ)) :=
          Finset.sum_le_sum hterm_bd
      _ = 2 * (L : ℝ) * (q : ℝ) * (1 + ε_ap * (N₁ : ℝ) / (k : ℝ)) + 2 * (L : ℝ) * ε_sc * (N₁ : ℝ) / (k : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (ε / 2) * (X / (d : ℝ)) / (k : ℝ) := by
          have h2 : 2 * (L : ℝ) * ε_sc * (N₁ : ℝ) / (k : ℝ) ≤ (ε / 4) * (X / (d : ℝ)) / (k : ℝ) := by
            calc 2 * (L : ℝ) * ε_sc * (N₁ : ℝ) / (k : ℝ)
                ≤ 2 * (L : ℝ) * ε_sc * (2 * (X / (d : ℝ))) / (k : ℝ) :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN₁_le_2Xd (by positivity)) (by positivity)
              _ = (4 * (L : ℝ) * ε_sc) * ((X / (d : ℝ)) / (k : ℝ)) := by ring
              _ = (ε / 4) * (X / (d : ℝ)) / (k : ℝ) := by dsimp [ε_sc]; field_simp [(show (L : ℝ) ≠ 0 by positivity)]; ring
          have h2q : (ε / 4) * (X / (d : ℝ)) / (k : ℝ) + (ε / 4) * (X / (d : ℝ)) / (k : ℝ) =
              (ε / 2) * (X / (d : ℝ)) / (k : ℝ) := by ring
          linarith only [hL_q_err, h2, h2q]

/-- Fixed smooth major-arc exponential sum cancellation on `siftSet (10 ^ k) d z`:
for any fixed `Q₀ ≥ 1` and `ε > 0`, eventually for all `k ≥ K₀`, EVERY `a ∈ majorArcFreqsSmooth10 k Q₀`,
EVERY `d ≥ 1` with `d * z * k ≤ 10^k`, `z ≥ (10^k)^(6/100)`, and `d` `z`-rough:
`‖∑ n ∈ siftSet (10^k) d z, e(-(a * (d * n) / 10^k))‖ ≤ ε * (10^k / d) / k`. -/
theorem fixed_smooth_major_siftSet_le {Q₀ : ℕ} (hQ₀ : 1 ≤ Q₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
      ∀ a ∈ majorArcFreqsSmooth10 k Q₀,
        ∀ d z : ℕ, 1 ≤ d → d * z * k ≤ 10 ^ k →
          ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ) →
          Nat.Coprime d 10 →
          ‖∑ n ∈ siftSet (10 ^ k) d z,
              e (-(((a * (d * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ ≤
            ε * (((10 ^ k : ℕ) : ℝ) / (d : ℝ)) / (k : ℝ) := by
  set L : ℕ := Nat.ceil (10000000 * (Q₀ : ℝ) / ε) + Q₀ + 2
  have hL_gt_Q₀ : Q₀ < L := by dsimp [L]; omega
  have hL_pos : 1 ≤ L := by omega
  have hL_bd : (2 * Real.pi * (Q₀ : ℝ) / (L : ℝ)) * 100002 ≤ ε / 4 := by
    have hL_ge : 10000000 * (Q₀ : ℝ) / ε ≤ (L : ℝ) := by
      dsimp [L]; push_cast; linarith [Nat.le_ceil (10000000 * (Q₀ : ℝ) / ε)]
    have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
    have h2 : 10000000 * (Q₀ : ℝ) ≤ (L : ℝ) * ε := (div_le_iff₀ hε).mp hL_ge
    have h1 : 2 * Real.pi * (Q₀ : ℝ) * 100002 ≤ (ε / 4) * (L : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) Q₀]
    rw [div_mul_eq_mul_div, div_le_iff₀ hLposR]; exact h1
  set ε_ap : ℝ := ε / (32 * (L : ℝ) * (Q₀ : ℝ))
  have hε_ap : 0 < ε_ap := by dsimp [ε_ap]; positivity
  have hK_ap_all : ∃ K_ap : ℕ, 500000 ≤ K_ap ∧ ∀ q ∈ Finset.Icc 1 Q₀, ∀ k : ℕ, K_ap ≤ k →
      ∀ z N r : ℕ, ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ) → N ≤ 10 ^ k → Nat.Coprime r q →
        |(((roughSet N z).filter (fun n => n ≡ r [MOD q])).card : ℝ) -
            (1 / (Nat.totient q : ℝ)) * ((roughSet N z).card : ℝ)| ≤
          1 + ε_ap * (N : ℝ) / (k : ℝ) := by
    have hex : ∀ q ∈ Finset.Icc 1 Q₀, ∃ Kq : ℕ, 500000 ≤ Kq ∧ ∀ k : ℕ, Kq ≤ k →
        ∀ z N r : ℕ, ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ) → N ≤ 10 ^ k → Nat.Coprime r q →
          |(((roughSet N z).filter (fun n => n ≡ r [MOD q])).card : ℝ) -
              (1 / (Nat.totient q : ℝ)) * ((roughSet N z).card : ℝ)| ≤
            1 + ε_ap * (N : ℝ) / (k : ℝ) :=
      fun q hq => roughSet_modEq_asymp (Finset.mem_Icc.mp hq).1 hε_ap
    choose Kf hKf using hex
    refine ⟨max 500000 ((Finset.Icc 1 Q₀).sup fun q => if hq : q ∈ Finset.Icc 1 Q₀ then Kf q hq else 0),
      le_max_left _ _, fun q hq k hk => ?_⟩
    have hsup := Finset.le_sup (f := fun q => if hq : q ∈ Finset.Icc 1 Q₀ then Kf q hq else 0) hq
    simp only [hq, ↓reduceDIte] at hsup
    exact (hKf q hq).2 k (le_trans (hsup.trans (le_max_right 500000 _)) hk)
  rcases hK_ap_all with ⟨K_ap, _, hK_ap⟩
  set ε_sc : ℝ := ε / (16 * (L : ℝ))
  have hε_sc : 0 < ε_sc := by dsimp [ε_sc]; positivity
  have hK_sc_all : ∃ K_sc : ℕ, 500000 ≤ K_sc ∧ ∀ j ∈ Finset.Icc 1 L, ∀ k : ℕ, K_sc ≤ k →
      ∀ z N : ℕ, ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ) → z * k ≤ N → N ≤ 10 ^ k →
        |((roughSet ⌊((j : ℝ) / (L : ℝ)) * (N : ℝ)⌋₊ z).card : ℝ) -
            ((j : ℝ) / (L : ℝ)) * ((roughSet N z).card : ℝ)| ≤
          ε_sc * (N : ℝ) / (k : ℝ) := by
    have hex : ∀ j ∈ Finset.Icc 1 L, ∃ Kj : ℕ, 500000 ≤ Kj ∧ ∀ k : ℕ, Kj ≤ k →
        ∀ z N : ℕ, ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ) → z * k ≤ N → N ≤ 10 ^ k →
          |((roughSet ⌊((j : ℝ) / (L : ℝ)) * (N : ℝ)⌋₊ z).card : ℝ) -
              ((j : ℝ) / (L : ℝ)) * ((roughSet N z).card : ℝ)| ≤
            ε_sc * (N : ℝ) / (k : ℝ) := fun j hj => by
      have hj1 := (Finset.mem_Icc.mp hj).1; have hjL := (Finset.mem_Icc.mp hj).2
      exact roughSet_card_scaled_asymp (div_pos (by exact_mod_cast hj1) (by exact_mod_cast hL_pos))
        ((div_le_one (by exact_mod_cast hL_pos)).mpr (by exact_mod_cast hjL)) hε_sc
    choose Kf hKf using hex
    refine ⟨max 500000 ((Finset.Icc 1 L).sup fun j => if hj : j ∈ Finset.Icc 1 L then Kf j hj else 0),
      le_max_left _ _, fun j hj k hk => ?_⟩
    have hsup := Finset.le_sup (f := fun j => if hj : j ∈ Finset.Icc 1 L then Kf j hj else 0) hj
    simp only [hj, ↓reduceDIte] at hsup
    exact (hKf j hj).2 k (le_trans (hsup.trans (le_max_right 500000 _)) hk)
  rcases hK_sc_all with ⟨K_sc, _, hK_sc⟩
  set C_big : ℝ := max ((Q₀ : ℝ) + 10) (1000 * (L : ℝ) * (Q₀ : ℝ) / ε + 10)
  obtain ⟨K_big, hK_big⟩ := eventually_poly_le_pow10_rpow C_big 0 (show (0 : ℝ) < 1 / 2500 by norm_num)
  refine ⟨max (max K_ap K_sc) (max K_big (Q₀ + 500000)),
    le_trans (by omega) (le_trans (le_max_right _ _) (le_max_right _ _)), fun k hk a ha d z hd1 hdzk hz hd_r => ?_⟩
  have hk_ap : K_ap ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk_sc : K_sc ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk_big : K_big ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk300 : 500000 ≤ k := le_trans (by omega : 500000 ≤ Q₀ + 500000) (le_trans (le_max_right _ _) (le_max_right _ _)) |>.trans hk
  have hkQ₀ : Q₀ ≤ k := le_trans (by omega : Q₀ ≤ Q₀ + 500000) (le_trans (le_max_right _ _) (le_max_right _ _)) |>.trans hk
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hz_Cbig : C_big ≤ (z : ℝ) := by
    have h1 : C_big ≤ X ^ ((1 : ℝ) / 2500) := by
      have h := hK_big k hk_big; dsimp [X]; simpa using h
    exact h1.trans hz
  have hz_gt_Q₀ : Q₀ + 10 ≤ z := by exact_mod_cast (le_max_left _ _ : (Q₀ : ℝ) + 10 ≤ C_big).trans hz_Cbig
  have hz_big_eps1000 : 1000 * (L : ℝ) * (Q₀ : ℝ) / ε ≤ (z : ℝ) := by
    have := (le_max_right _ _ : 1000 * (L : ℝ) * (Q₀ : ℝ) / ε + 10 ≤ C_big).trans hz_Cbig; linarith
  have hz_big_eps : 100 * (L : ℝ) * (Q₀ : ℝ) / ε ≤ (z : ℝ) := by
    have hnn : 0 ≤ (L : ℝ) * (Q₀ : ℝ) / ε := by positivity
    have hA : 100 * (L : ℝ) * (Q₀ : ℝ) / ε = 100 * ((L : ℝ) * (Q₀ : ℝ) / ε) := by ring
    have hB : 1000 * (L : ℝ) * (Q₀ : ℝ) / ε = 1000 * ((L : ℝ) * (Q₀ : ℝ) / ε) := by ring
    linarith only [hz_big_eps1000, hnn, hA, hB]
  obtain ⟨q, b, h, hq_pos, hq_le, hsm, hcop_bq, hh_le_Q₀, hq10_ne0, he_rew_all⟩ :=
    smooth_major_reduced_rep hkQ₀ ha
  have he_rew : ∀ n : ℕ, e (-(((a * (d * n) : ℕ) : ℝ) / X)) =
      e (-(((b * (d * n) : ℕ) : ℝ) / (q : ℝ))) * e (-((h : ℝ) * ((d * n : ℕ) : ℝ) / X)) :=
    fun n => he_rew_all (d * n)
  have h10k_pos : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
  rw [siftSet_eq_roughSet h10k_pos hd1]
  set N : ℕ := (10 ^ k - 1) / d
  set N₁ : ℕ := N + 1
  have hN_leR : (N : ℝ) ≤ X / (d : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hd1 : (0 : ℝ) < (d : ℝ))]
    have : N * d ≤ 10 ^ k := (Nat.div_mul_le_self _ d).trans (Nat.sub_le _ 1)
    dsimp [X]; exact_mod_cast this
  have hN1_hi : (d : ℝ) * (N₁ : ℝ) ≤ X + (d : ℝ) := by
    have : d * N ≤ 10 ^ k := by rw [mul_comm]; exact (Nat.div_mul_le_self _ d).trans (Nat.sub_le _ 1)
    have hR : (d : ℝ) * (N : ℝ) ≤ X := by dsimp [X]; exact_mod_cast this
    dsimp [N₁]; push_cast; linarith
  have hN1_lo : X ≤ (d : ℝ) * (N₁ : ℝ) := by
    have := Nat.lt_mul_div_succ (10 ^ k - 1) hd1
    have : 10 ^ k ≤ d * N₁ := by dsimp [N₁, N]; omega
    dsimp [X]; exact_mod_cast this
  have hN₁_ge_zk : z * k ≤ N₁ := by
    have h2 : 10 ^ k ≤ d * N₁ := by have := Nat.lt_mul_div_succ (10 ^ k - 1) hd1; dsimp [N₁, N]; omega
    exact Nat.le_of_mul_le_mul_left (by linarith : d * (z * k) ≤ d * N₁) hd1
  have hN₁_le_10k : N₁ ≤ 10 ^ k := by have : N ≤ 10 ^ k - 1 := Nat.div_le_self _ d; omega
  have hN₁_leR : (N₁ : ℝ) ≤ X / (d : ℝ) + 1 := by dsimp [N₁]; push_cast; linarith
  have hXd_ge_zk : (z : ℝ) * (k : ℝ) ≤ X / (d : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hd1 : (0 : ℝ) < (d : ℝ))]
    have hR : (d : ℝ) * (z : ℝ) * (k : ℝ) ≤ X := by dsimp [X]; exact_mod_cast hdzk
    linarith
  have hN₁_le_2Xd : (N₁ : ℝ) ≤ 2 * (X / (d : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (z : ℝ) * (k : ℝ) := by exact_mod_cast Nat.mul_pos (by omega : 0 < z) (by omega : 0 < k)
    linarith only [hN₁_leR, hXd_ge_zk, h1]
  have hdiff_N1 : ‖(∑ n ∈ roughSet N z, e (-(((a * (d * n) : ℕ) : ℝ) / X))) -
      (∑ n ∈ roughSet N₁ z, e (-(((a * (d * n) : ℕ) : ℝ) / X)))‖ ≤ 1 := by
    have hsub : roughSet N z ⊆ roughSet N₁ z := fun n hn =>
      mem_roughSet.mpr ⟨(mem_roughSet.mp hn).1, (mem_roughSet.mp hn).2.1.trans (Nat.le_succ N), (mem_roughSet.mp hn).2.2⟩
    have hsdiff : roughSet N₁ z \ roughSet N z ⊆ {N₁} := fun n hn => by
      rcases Finset.mem_sdiff.mp hn with ⟨h1, h2⟩
      rw [Finset.mem_singleton]; have hle := (mem_roughSet.mp h1).2.1
      by_contra hne
      exact h2 (mem_roughSet.mpr ⟨(mem_roughSet.mp h1).1, by omega, (mem_roughSet.mp h1).2.2⟩)
    rw [← Finset.sum_sdiff hsub]
    have hrew : (∑ n ∈ roughSet N z, e (-(((a * (d * n) : ℕ) : ℝ) / X))) -
        ((∑ x ∈ roughSet N₁ z \ roughSet N z, e (-(((a * (d * x) : ℕ) : ℝ) / X))) +
          (∑ x ∈ roughSet N z, e (-(((a * (d * x) : ℕ) : ℝ) / X)))) =
        -(∑ n ∈ roughSet N₁ z \ roughSet N z, e (-(((a * (d * n) : ℕ) : ℝ) / X))) := by ring
    rw [hrew, norm_neg]
    calc ‖∑ n ∈ roughSet N₁ z \ roughSet N z, e (-(((a * (d * n) : ℕ) : ℝ) / X))‖
        ≤ ∑ n ∈ roughSet N₁ z \ roughSet N z, ‖e (-(((a * (d * n) : ℕ) : ℝ) / X))‖ := norm_sum_le _ _
      _ = ((roughSet N₁ z \ roughSet N z).card : ℝ) := by simp [norm_e]
      _ ≤ 1 := by exact_mod_cast (Finset.card_le_card hsdiff).trans (by simp)
  have hfreeze := smooth_major_freeze_le (k := k) (Q₀ := Q₀) (L := L) (q := q) (b := b) (d := d) (z := z) (N₁ := N₁) (a := a) (h := h)
    hL_pos hd1 hh_le_Q₀ hN1_hi hN1_lo he_rew
  have hmain := smooth_major_main_le (k := k) (Q₀ := Q₀) (L := L) (q := q) (b := b) (d := d) (z := z) (N₁ := N₁) (h := h)
    hε hL_pos hL_gt_Q₀ hd1 hq_pos hq_le hsm hcop_bq hh_le_Q₀ hq10_ne0 hz_gt_Q₀ hz_big_eps hd_r
    hXd_ge_zk hN₁_le_10k hN₁_le_2Xd (by omega)
    (fun M hM r hr => hK_ap q (Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩) k hk_ap z M r hz hM hr)
    (fun j hj => hK_sc j hj k hk_sc z N₁ hz hN₁_ge_zk hN₁_le_10k)
  have htri : ‖∑ n ∈ roughSet N z, e (-(((a * (d * n) : ℕ) : ℝ) / X))‖ ≤
      1 + (2 * Real.pi * (Q₀ : ℝ) / (L : ℝ)) * ((roughSet N₁ z).card : ℝ) +
      (4 * Real.pi * (Q₀ : ℝ) * (d : ℝ) / X) * ((roughSet N₁ z).card : ℝ) +
      (ε / 2) * (X / (d : ℝ)) / (k : ℝ) := by
    dsimp only at hfreeze hmain
    set S₀ : ℂ := ∑ n ∈ roughSet N z, e (-(((a * (d * n) : ℕ) : ℝ) / X))
    set S₁ : ℂ := ∑ n ∈ roughSet N₁ z, e (-(((a * (d * n) : ℕ) : ℝ) / X))
    set S₂ : ℂ := ∑ j ∈ Finset.range L, e (-((h : ℝ) * (j : ℝ) / (L : ℝ))) *
      ∑ n ∈ roughSet (if j + 1 = 0 then 0 else ⌊(((j + 1 : ℕ) : ℝ) / (L : ℝ)) * (N₁ : ℝ)⌋₊) z \
            roughSet (if j = 0 then 0 else ⌊((j : ℝ) / (L : ℝ)) * (N₁ : ℝ)⌋₊) z,
        e (-(((b * (d * n) : ℕ) : ℝ) / (q : ℝ)))
    have h1 : ‖S₀‖ ≤ ‖S₀ - S₁‖ + ‖S₁‖ := by simpa [sub_add_cancel] using norm_add_le (S₀ - S₁) S₁
    have h2 : ‖S₁‖ ≤ ‖S₁ - S₂‖ + ‖S₂‖ := by simpa [sub_add_cancel] using norm_add_le (S₁ - S₂) S₂
    linarith only [h1, h2, hdiff_N1, hfreeze, hmain]
  refine htri.trans ?_
  have hcard_N1 : ((roughSet N₁ z).card : ℝ) ≤ 100002 * (X / (d : ℝ)) / (k : ℝ) := by
    have hc := card_roughSet_le (N := N₁) hk300 hz
    have h1_le : (1 : ℝ) + 100001 / (k : ℝ) ≤ (X / (d : ℝ)) / (k : ℝ) := by
      have hk300R : (500000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk300
      have hz10 : (10 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 10 ≤ z by omega)
      have hz_le : (z : ℝ) ≤ (X / (d : ℝ)) / (k : ℝ) :=
        (le_div_iff₀ (by exact_mod_cast (show 0 < k by omega) : (0 : ℝ) < (k : ℝ))).mpr hXd_ge_zk
      have h4 : 100001 / (k : ℝ) ≤ 4 := by
        rw [div_le_iff₀ (by exact_mod_cast (show 0 < k by omega) : (0 : ℝ) < (k : ℝ))]; linarith only [hk300R]
      linarith only [hz10, hz_le, h4]
    have hN1_div : 100001 * (N₁ : ℝ) / (k : ℝ) ≤ 100001 * (X / (d : ℝ)) / (k : ℝ) + 100001 / (k : ℝ) := by
      have : 100001 * (X / (d : ℝ) + 1) / (k : ℝ) = 100001 * (X / (d : ℝ)) / (k : ℝ) + 100001 / (k : ℝ) := by ring
      calc 100001 * (N₁ : ℝ) / (k : ℝ) ≤ 100001 * (X / (d : ℝ) + 1) / (k : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN₁_leR (by norm_num)) (by positivity)
        _ = _ := this
    have h1002 : 100001 * (X / (d : ℝ)) / (k : ℝ) + (X / (d : ℝ)) / (k : ℝ) = 100002 * (X / (d : ℝ)) / (k : ℝ) := by ring
    linarith only [hc, h1_le, hN1_div, h1002]
  have he1 : (1 : ℝ) ≤ (ε / 8) * (X / (d : ℝ)) / (k : ℝ) := by
    have h1 : 100 * (L : ℝ) * (Q₀ : ℝ) ≤ (z : ℝ) * ε := (div_le_iff₀ hε).mp hz_big_eps
    have hLQ : (1 : ℝ) ≤ (L : ℝ) * (Q₀ : ℝ) := by exact_mod_cast Nat.mul_pos hL_pos hQ₀
    have hz_le : (z : ℝ) ≤ (X / (d : ℝ)) / (k : ℝ) :=
      (le_div_iff₀ (by exact_mod_cast (show 0 < k by omega) : (0 : ℝ) < (k : ℝ))).mpr hXd_ge_zk
    have h2 : 100 ≤ ((X / (d : ℝ)) / (k : ℝ)) * ε := by nlinarith only [h1, hLQ, hz_le, hε]
    have h3 : (ε / 8) * (X / (d : ℝ)) / (k : ℝ) = ((X / (d : ℝ)) / (k : ℝ)) * ε / 8 := by ring
    linarith only [h2, h3]
  have he2 : (2 * Real.pi * (Q₀ : ℝ) / (L : ℝ)) * ((roughSet N₁ z).card : ℝ) ≤ (ε / 4) * (X / (d : ℝ)) / (k : ℝ) := by
    calc _ ≤ (2 * Real.pi * (Q₀ : ℝ) / (L : ℝ)) * (100002 * (X / (d : ℝ)) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hcard_N1 (by positivity)
      _ = ((2 * Real.pi * (Q₀ : ℝ) / (L : ℝ)) * 100002) * ((X / (d : ℝ)) / (k : ℝ)) := by ring
      _ ≤ (ε / 4) * ((X / (d : ℝ)) / (k : ℝ)) := mul_le_mul_of_nonneg_right hL_bd (by positivity)
      _ = (ε / 4) * (X / (d : ℝ)) / (k : ℝ) := by ring
  have he3 : (4 * Real.pi * (Q₀ : ℝ) * (d : ℝ) / X) * ((roughSet N₁ z).card : ℝ) ≤ (ε / 8) * (X / (d : ℝ)) / (k : ℝ) := by
    have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
    have hzpos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hdX_le : (d : ℝ) / X ≤ 1 / ((z : ℝ) * (k : ℝ)) := by
      rw [div_le_div_iff₀ hXpos (mul_pos hzpos hkpos), one_mul]
      have hR : (d : ℝ) * (z : ℝ) * (k : ℝ) ≤ X := by dsimp [X]; exact_mod_cast hdzk
      linarith
    have hcoeff : 4 * Real.pi * (Q₀ : ℝ) * (d : ℝ) / X * 100002 ≤ ε / 8 := by
      have h1 : 1000 * (Q₀ : ℝ) ≤ (z : ℝ) * ε := by
        have h2 : 1000 * (L : ℝ) * (Q₀ : ℝ) ≤ (z : ℝ) * ε := (div_le_iff₀ hε).mp hz_big_eps1000
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
        nlinarith only [h2, hL1, Nat.cast_nonneg (α := ℝ) Q₀]
      have h2 : 4 * Real.pi * (Q₀ : ℝ) * 100002 / ((z : ℝ) * (k : ℝ)) ≤ ε / 8 := by
        rw [div_le_iff₀ (mul_pos hzpos hkpos)]
        have hk300R : (500000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk300
        have h3 : 4 * Real.pi * (Q₀ : ℝ) * 100002 ≤ 1600032 * (Q₀ : ℝ) := by nlinarith only [hpi, Nat.cast_nonneg (α := ℝ) Q₀]
        have h4 : 1600032 * (Q₀ : ℝ) ≤ (ε / 8) * ((z : ℝ) * (k : ℝ)) := by
          have hrew : (ε / 8) * ((z : ℝ) * (k : ℝ)) = ((z : ℝ) * ε) * ((k : ℝ) / 8) := by ring
          rw [hrew]; nlinarith only [h1, hk300R, Nat.cast_nonneg (α := ℝ) Q₀]
        linarith only [h3, h4]
      calc 4 * Real.pi * (Q₀ : ℝ) * (d : ℝ) / X * 100002 = (4 * Real.pi * (Q₀ : ℝ) * 100002) * ((d : ℝ) / X) := by ring
        _ ≤ (4 * Real.pi * (Q₀ : ℝ) * 100002) * (1 / ((z : ℝ) * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hdX_le (by positivity)
        _ = 4 * Real.pi * (Q₀ : ℝ) * 100002 / ((z : ℝ) * (k : ℝ)) := by ring
        _ ≤ ε / 8 := h2
    calc _ ≤ (4 * Real.pi * (Q₀ : ℝ) * (d : ℝ) / X) * (100002 * (X / (d : ℝ)) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hcard_N1 (by positivity)
      _ = (4 * Real.pi * (Q₀ : ℝ) * (d : ℝ) / X * 100002) * ((X / (d : ℝ)) / (k : ℝ)) := by ring
      _ ≤ (ε / 8) * ((X / (d : ℝ)) / (k : ℝ)) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (ε / 8) * (X / (d : ℝ)) / (k : ℝ) := by ring
  have hsum_eps : (ε / 8) * (X / (d : ℝ)) / (k : ℝ) + (ε / 4) * (X / (d : ℝ)) / (k : ℝ) +
      (ε / 8) * (X / (d : ℝ)) / (k : ℝ) + (ε / 2) * (X / (d : ℝ)) / (k : ℝ) =
      ε * (X / (d : ℝ)) / (k : ℝ) := by ring
  linarith only [he1, he2, he3, hsum_eps]

end ExponentialAndU10Cancellation

end Maynard2019PrimesMissingDecimalDigit
