import Mathlib
import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d
import Conjectures.Cuts.Task08dc0ebd61425ffb63ee7960
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473
import Conjectures.Cuts.Taska524b481c147274b52d61807

private lemma sum_even_vonMangoldt_le_log (x : ℕ) (hx : 1 ≤ x) :
    ∑ n ∈ (Finset.range (x + 1)).filter (fun n => Even n),
      ArithmeticFunction.vonMangoldt n ≤ Real.log (x : ℝ) := by
  have hsub :
      (Finset.range (x + 1)).filter (fun n => Even n ∧ ArithmeticFunction.vonMangoldt n ≠ 0) ⊆
        (Finset.Icc 1 (Nat.log 2 x)).image (fun k => 2 ^ k) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnx, hev, hne⟩ := hn
    have hpp : IsPrimePow n := by
      by_contra h
      exact hne (by simp [ArithmeticFunction.vonMangoldt_apply, h])
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hk, rfl⟩ := hpp
    have h2dvd : 2 ∣ p ^ k := even_iff_two_dvd.mp hev
    have hp2 : p = 2 :=
      (hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd)
    subst hp2
    rw [Finset.mem_image]
    refine ⟨k, Finset.mem_Icc.mpr ⟨hk, ?_⟩, rfl⟩
    exact Nat.le_log_of_pow_le (by decide) (by omega)
  have h1' :
      ∑ n ∈ (Finset.range (x + 1)).filter (fun n => Even n), ArithmeticFunction.vonMangoldt n ≤
      ∑ n ∈ (Finset.Icc 1 (Nat.log 2 x)).image (fun k => 2 ^ k),
        ArithmeticFunction.vonMangoldt n := by
    calc
      ∑ n ∈ (Finset.range (x + 1)).filter (fun n => Even n), ArithmeticFunction.vonMangoldt n
          = ∑ n ∈ (Finset.range (x + 1)).filter (fun n => Even n ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
              ArithmeticFunction.vonMangoldt n := by
            rw [Finset.sum_filter, Finset.sum_filter]
            refine Finset.sum_congr rfl fun n _ => ?_
            by_cases h : Even n <;> by_cases h0 : ArithmeticFunction.vonMangoldt n = 0 <;> simp [h, h0]
      _ ≤ ∑ n ∈ (Finset.Icc 1 (Nat.log 2 x)).image (fun k => 2 ^ k),
            ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have h2 :
      ∑ n ∈ (Finset.Icc 1 (Nat.log 2 x)).image (fun k => 2 ^ k),
        ArithmeticFunction.vonMangoldt n =
      ∑ k ∈ Finset.Icc 1 (Nat.log 2 x), ArithmeticFunction.vonMangoldt (2 ^ k) := by
    refine Finset.sum_image (fun a _ b _ hab => ?_)
    exact Nat.pow_right_injective (by decide : 1 < 2) hab
  have h3 :
      ∑ k ∈ Finset.Icc 1 (Nat.log 2 x), ArithmeticFunction.vonMangoldt (2 ^ k) =
        (Nat.log 2 x : ℝ) * Real.log 2 := by
    have hterm : ∀ k ∈ Finset.Icc 1 (Nat.log 2 x),
        ArithmeticFunction.vonMangoldt (2 ^ k) = Real.log 2 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : k ≠ 0),
          ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]
    simp
  have hpow : ((2 : ℕ) ^ Nat.log 2 x : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : x ≠ 0)
  have hlog : (Nat.log 2 x : ℝ) * Real.log 2 ≤ Real.log (x : ℝ) := by
    have h2pos : (0 : ℝ) < ((2 : ℕ) ^ Nat.log 2 x : ℝ) := by positivity
    have hl := Real.log_le_log h2pos hpow
    simpa [Real.log_pow] using hl
  linarith [h1', h2, h3, hlog]

private lemma odd_two_mul_diff (m a x : ℕ) (hm : Odd m) (hcop : a.Coprime (2 * m)) (hx : 1 ≤ x) :
    |∑ n ∈ (Finset.range (x + 1)).filter (fun n => n % (2 * m) = a % (2 * m)),
        ArithmeticFunction.vonMangoldt n -
     ∑ n ∈ (Finset.range (x + 1)).filter (fun n => n % m = (a % m) % m),
        ArithmeticFunction.vonMangoldt n| ≤ Real.log (x : ℝ) := by
  have ha_odd : a % 2 = 1 := by
    have h2 : a.Coprime 2 := hcop.coprime_dvd_right (dvd_mul_right 2 m)
    have hndvd : ¬ 2 ∣ a := fun h => by
      have := Nat.dvd_gcd h (dvd_refl 2)
      rw [h2.gcd_eq_one] at this
      omega
    omega
  have hsub :
      (Finset.range (x + 1)).filter (fun n => n % (2 * m) = a % (2 * m)) ⊆
      (Finset.range (x + 1)).filter (fun n => n % m = (a % m) % m) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    refine ⟨hn.1, ?_⟩
    rw [Nat.mod_mod]
    have h1 := congrArg (· % m) hn.2
    simpa [Nat.mod_mul_left_mod] using h1
  have hdiff_sub :
      ((Finset.range (x + 1)).filter (fun n => n % m = (a % m) % m)) \
      ((Finset.range (x + 1)).filter (fun n => n % (2 * m) = a % (2 * m))) ⊆
      (Finset.range (x + 1)).filter (fun n => Even n) := by
    intro n hn
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range] at hn ⊢
    refine ⟨hn.1.1, ?_⟩
    rw [Nat.even_iff]
    by_contra hne
    have hn_odd : n % 2 = 1 := by omega
    have hnm : n % m = a % m := by simpa [Nat.mod_mod] using hn.1.2
    have hcop2m : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro h; obtain ⟨k, rfl⟩ := hm; omega)
    have hmod2 : n ≡ a [MOD 2] := by change n % 2 = a % 2; omega
    have hmodm : n ≡ a [MOD m] := hnm
    have hmod2m : n ≡ a [MOD 2 * m] := (Nat.modEq_and_modEq_iff_modEq_mul hcop2m).mp ⟨hmod2, hmodm⟩
    exact hn.2 ⟨hn.1.1, hmod2m⟩
  have hsum_eq :
      ∑ n ∈ (Finset.range (x + 1)).filter (fun n => n % m = (a % m) % m),
        ArithmeticFunction.vonMangoldt n -
      ∑ n ∈ (Finset.range (x + 1)).filter (fun n => n % (2 * m) = a % (2 * m)),
        ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ ((Finset.range (x + 1)).filter (fun n => n % m = (a % m) % m)) \
            ((Finset.range (x + 1)).filter (fun n => n % (2 * m) = a % (2 * m))),
        ArithmeticFunction.vonMangoldt n := by
    rw [Finset.sum_sdiff_eq_sub hsub]
  have hnn : 0 ≤ ∑ n ∈ ((Finset.range (x + 1)).filter (fun n => n % m = (a % m) % m)) \
            ((Finset.range (x + 1)).filter (fun n => n % (2 * m) = a % (2 * m))),
        ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hle :
      ∑ n ∈ ((Finset.range (x + 1)).filter (fun n => n % m = (a % m) % m)) \
            ((Finset.range (x + 1)).filter (fun n => n % (2 * m) = a % (2 * m))),
        ArithmeticFunction.vonMangoldt n ≤ Real.log (x : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hdiff_sub
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans (sum_even_vonMangoldt_le_log x hx)
  rw [abs_sub_comm, abs_of_nonneg (by linarith [hsum_eq, hnn])]
  linarith [hsum_eq, hle]

theorem Conjectures.Cuts.Task2151d33a3e5e4c787ae85cb5 :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → x3 ≤ (100000000000 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3 := by
  intro x1 x2 x3 h3 h105 hlt hcop h10 h12 h11
  have h11' : x3 ≤ (10 : ℕ) ^ (11 : ℕ) := by norm_num at h11 ⊢; exact h11
  rcases Nat.even_or_odd x1 with hev | hodd
  · by_cases hhalf : Odd (x1 / 2)
    · set m := x1 / 2
      have hx1_eq : x1 = 2 * m := by obtain ⟨k, hk⟩ := hev; omega
      have hm3 : 3 ≤ m := by obtain ⟨k, hk⟩ := hhalf; omega
      have hm52 : m ≤ 52 := by omega
      have hcopm : (x2 % m).Coprime m := by
        have hcm : x2.Coprime m := hcop.coprime_dvd_right (by rw [hx1_eq]; exact dvd_mul_left m 2)
        rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]; exact hcm
      have htot : x1.totient = m.totient := by
        rw [hx1_eq, Nat.totient_mul]
        · simp [Nat.totient_two]
        · exact Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by obtain ⟨k, hk⟩ := hhalf; omega)
      have hbase :
          |∑ n ∈ Finset.range (x3 + 1) with n % m = (x2 % m) % m,
              ArithmeticFunction.vonMangoldt n - (x3 : ℝ) / (m.totient : ℝ)| ≤ 4 * √(x3 : ℝ) := by
        by_cases hp : Nat.Prime m
        · exact Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473 m (x2 % m) x3
            hm3 hm52 hhalf hp (Nat.mod_lt x2 (by omega)) hcopm h10 h11'
        · exact Conjectures.Cuts.Taska524b481c147274b52d61807 m (x2 % m) x3
            hm3 hm52 hhalf hp (Nat.mod_lt x2 (by omega)) hcopm h10 h11'
      have hdiff := odd_two_mul_diff m x2 x3 hhalf (by rwa [← hx1_eq]) (by norm_num at h10; omega)
      rw [htot, hx1_eq]
      have htri := abs_add_le
        (∑ n ∈ Finset.range (x3 + 1) with n % (2 * m) = x2 % (2 * m), ArithmeticFunction.vonMangoldt n -
         ∑ n ∈ Finset.range (x3 + 1) with n % m = (x2 % m) % m, ArithmeticFunction.vonMangoldt n)
        (∑ n ∈ Finset.range (x3 + 1) with n % m = (x2 % m) % m, ArithmeticFunction.vonMangoldt n -
         (x3 : ℝ) / (m.totient : ℝ))
      have heq :
          (∑ n ∈ Finset.range (x3 + 1) with n % (2 * m) = x2 % (2 * m), ArithmeticFunction.vonMangoldt n -
           ∑ n ∈ Finset.range (x3 + 1) with n % m = (x2 % m) % m, ArithmeticFunction.vonMangoldt n) +
          (∑ n ∈ Finset.range (x3 + 1) with n % m = (x2 % m) % m, ArithmeticFunction.vonMangoldt n -
           (x3 : ℝ) / (m.totient : ℝ)) =
          ∑ n ∈ Finset.range (x3 + 1) with n % (2 * m) = x2 % (2 * m), ArithmeticFunction.vonMangoldt n -
          (x3 : ℝ) / (m.totient : ℝ) := by ring
      rw [heq] at htri
      linarith
    · exact Conjectures.Cuts.Taska27ac046d59fdce26986bd25 x1 x2 x3 h3 h105 hev hhalf hlt hcop h10 h12 h11'
  · by_cases hp : Nat.Prime x1
    · exact Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d x1 x2 x3 h3 h105 hodd hp hlt hcop h10 h12 h11'
    · exact Conjectures.Cuts.Task08dc0ebd61425ffb63ee7960 x1 x2 x3 h3 h105 hodd hp hlt hcop h10 h12 h11'
