import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P075
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P098
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P057

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.ErrA.
Source SHA256 cf5a66439d459ec4e5cffa1c6fcdbdf0b3b9329d11cb4ea271f97f401199b474; Git blob b38664c3d9e3bd2b829dd7c7b50501b731b5867d.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
# Elementary bounds for the remainders of Steps 2 and 3

The first lemmas (`le_card_divisors_mul_totient` to `sum_tau_div_le`) are copied from KTc2's
draft of Lemma 8.4 (scratch/KTc2/W.lean, kc-target), namespace changed.
-/

namespace KcShiftP71.TypeI

open Finset

theorem le_card_divisors_mul_totient (d : ℕ) : d ≤ d.divisors.card * d.totient := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  calc d = ∑ k ∈ d.divisors, k.totient := (Nat.sum_totient d).symm
    _ ≤ ∑ _k ∈ d.divisors, d.totient := by
        apply Finset.sum_le_sum
        intro k hk
        exact Nat.le_of_dvd (Nat.totient_pos.mpr hd)
          (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hk))
    _ = d.divisors.card * d.totient := by rw [Finset.sum_const, smul_eq_mul]

theorem inv_totient_le (d : ℕ) (hd : 1 ≤ d) :
    1 / (d.totient : ℝ) ≤ (d.divisors.card : ℝ) / (d : ℝ) := by
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_div_iff₀ hφ hd', one_mul]
  exact_mod_cast le_card_divisors_mul_totient d

theorem harmonic_cast (n : ℕ) : ∑ m ∈ Icc 1 n, (1 : ℝ) / (m : ℝ) = (harmonic n : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  simp [one_div]

theorem sum_inv_Icc_le (n : ℕ) : ∑ m ∈ Icc 1 n, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log n := by
  rw [harmonic_cast]; exact harmonic_le_one_add_log n

theorem sum_tau_div_le (n : ℕ) :
    ∑ d ∈ Icc 1 n, (d.divisors.card : ℝ) / (d : ℝ) ≤ (1 + Real.log n) ^ 2 := by
  have hH := sum_inv_Icc_le n
  have hH0 : 0 ≤ ∑ m ∈ Icc 1 n, (1 : ℝ) / (m : ℝ) :=
    Finset.sum_nonneg (fun m _ => by positivity)
  have h1 : ∑ d ∈ Icc 1 n, (d.divisors.card : ℝ) / (d : ℝ) =
      ∑ d ∈ Icc 1 n, ∑ k ∈ d.divisors, (1 : ℝ) / (d : ℝ) := by
    apply Finset.sum_congr rfl; intro d _
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have h2 : ∑ d ∈ Icc 1 n, ∑ k ∈ d.divisors, (1 : ℝ) / (d : ℝ) =
      ∑ k ∈ Icc 1 n, ∑ d ∈ (Icc 1 n).filter (fun d => k ∣ d), (1 : ℝ) / (d : ℝ) := by
    apply Finset.sum_comm'
    intro d k
    simp only [Finset.mem_Icc, Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hd1, hdn⟩, hkd, -⟩
      have hk : 1 ≤ k := Nat.pos_of_dvd_of_pos hkd hd1
      exact ⟨⟨⟨hd1, hdn⟩, hkd⟩, hk, (Nat.le_of_dvd hd1 hkd).trans hdn⟩
    · rintro ⟨⟨⟨hd1, hdn⟩, hkd⟩, -, -⟩
      exact ⟨⟨hd1, hdn⟩, hkd, by omega⟩
  have h3 : ∀ k ∈ Icc 1 n, ∑ d ∈ (Icc 1 n).filter (fun d => k ∣ d), (1 : ℝ) / (d : ℝ) ≤
      (1 / (k : ℝ)) * ∑ m ∈ Icc 1 n, (1 : ℝ) / (m : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hsub : (Icc 1 n).filter (fun d => k ∣ d) ⊆ (Icc 1 n).image (fun m => k * m) := by
      intro d hd
      rw [Finset.mem_filter, Finset.mem_Icc] at hd
      obtain ⟨⟨hd1, hdn⟩, m, rfl⟩ := hd
      rw [Finset.mem_image]
      refine ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp at hd1
        · exact hm
      · exact le_trans (Nat.le_mul_of_pos_left m (by omega)) hdn
    calc ∑ d ∈ (Icc 1 n).filter (fun d => k ∣ d), (1 : ℝ) / (d : ℝ)
        ≤ ∑ d ∈ (Icc 1 n).image (fun m => k * m), (1 : ℝ) / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ m ∈ Icc 1 n, (1 : ℝ) / ((k * m : ℕ) : ℝ) := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          exact Nat.eq_of_mul_eq_mul_left (by omega) hab
      _ = (1 / (k : ℝ)) * ∑ m ∈ Icc 1 n, (1 : ℝ) / (m : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m _
          push_cast
          rw [one_div_mul_one_div]
  rw [h1, h2]
  calc ∑ k ∈ Icc 1 n, ∑ d ∈ (Icc 1 n).filter (fun d => k ∣ d), (1 : ℝ) / (d : ℝ)
      ≤ ∑ k ∈ Icc 1 n, (1 / (k : ℝ)) * ∑ m ∈ Icc 1 n, (1 : ℝ) / (m : ℝ) :=
        Finset.sum_le_sum h3
    _ = (∑ m ∈ Icc 1 n, (1 : ℝ) / (m : ℝ)) ^ 2 := by rw [← Finset.sum_mul, sq]
    _ ≤ (1 + Real.log n) ^ 2 := pow_le_pow_left₀ hH0 hH 2


theorem sum_inv_totient_le (n : ℕ) :
    ∑ d ∈ Icc 1 n, (1 : ℝ) / (d.totient : ℝ) ≤ (1 + Real.log n) ^ 2 :=
  le_trans (Finset.sum_le_sum fun d hd => inv_totient_le d (Finset.mem_Icc.mp hd).1)
    (sum_tau_div_le n)

/-- `Σ_i 1/φ(h_i)` over the Type I moduli. -/
theorem sum_I12_inv_totient_le (U : ℝ) :
    ∑ i ∈ I12 U, (1 : ℝ) / ((hS i).totient : ℝ) ≤
      (1 + Real.log (Nat.floor U)) ^ 2 + ((1 + Real.log (Nat.floor U)) ^ 2) ^ 2 := by
  unfold I12
  rw [Finset.sum_disjSum, Finset.sum_product]
  apply add_le_add
  · simpa [hS] using sum_inv_totient_le (Nat.floor U)
  · have h1 : ∀ d ∈ Icc 1 (Nat.floor U), ∀ ℓ ∈ Icc 1 (Nat.floor U),
        (1 : ℝ) / ((hS (Sum.inr (d, ℓ))).totient : ℝ) ≤
          (1 / (d.totient : ℝ)) * (1 / (ℓ.totient : ℝ)) := by
      intro d hd ℓ hℓ
      simp only [hS, Sum.elim_inr]
      have hd1 : 0 < d.totient := Nat.totient_pos.mpr (Finset.mem_Icc.mp hd).1
      have hl1 : 0 < ℓ.totient := Nat.totient_pos.mpr (Finset.mem_Icc.mp hℓ).1
      rw [one_div_mul_one_div]
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.totient_super_multiplicative d ℓ
    calc ∑ d ∈ Icc 1 (Nat.floor U), ∑ ℓ ∈ Icc 1 (Nat.floor U),
          (1 : ℝ) / ((hS (Sum.inr (d, ℓ))).totient : ℝ)
        ≤ ∑ d ∈ Icc 1 (Nat.floor U), ∑ ℓ ∈ Icc 1 (Nat.floor U),
          (1 / (d.totient : ℝ)) * (1 / (ℓ.totient : ℝ)) :=
          Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun ℓ hℓ => h1 d hd ℓ hℓ
      _ = (∑ d ∈ Icc 1 (Nat.floor U), (1 : ℝ) / (d.totient : ℝ)) ^ 2 := by
          rw [sq, Finset.sum_mul_sum]
      _ ≤ ((1 + Real.log (Nat.floor U)) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
            (sum_inv_totient_le _) 2

theorem inv_le_inv_totient (m : ℕ) (hm : 1 ≤ m) : (1 : ℝ) / (m : ℝ) ≤ 1 / (m.totient : ℝ) := by
  have h0 : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  apply one_div_le_one_div_of_le h0
  exact_mod_cast Nat.totient_le m

/-- The prime factors of `Π_a`. -/
theorem primeFactors_Pia (z : ℝ) (N : ℤ) (a : ℕ) :
    (Pia z N a).primeFactors =
      (Icc 1 (Nat.floor z)).filter (fun p => p.Prime ∧ ¬ p ∣ a * N.natAbs) := by
  classical
  unfold Pia
  exact Nat.primeFactors_prod (fun p hp => (Finset.mem_filter.mp hp).2.1)

theorem primeFactors_Pia_sub (z : ℝ) (N : ℤ) (a : ℕ) :
    (Pia z N a).primeFactors ⊆ (Icc 1 (Nat.floor z)).filter Nat.Prime := by
  rw [primeFactors_Pia]
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1⟩

/-- `1/e` on the divisors of `Π_a` is multiplicative. -/
theorem inv_prod (s : Finset ℕ) : (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) = ∏ p ∈ s, (1 : ℝ) / (p : ℝ) := by
  push_cast
  rw [Finset.prod_div_distrib, Finset.prod_const_one]

theorem totient_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsa : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hpa : a.Prime := hs a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := Nat.Coprime.prod_right (fun p hp =>
      (Nat.coprime_primes hpa (hsa p hp)).mpr (fun h => ha (h ▸ hp)))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.totient_mul hcop,
      Nat.totient_prime hpa, ih hsa]

theorem moebius_div_totient_prod {g : ℕ} {s : Finset ℕ} (hs : s ⊆ g.primeFactors) :
    (ArithmeticFunction.moebius (∏ p ∈ s, p) : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ) =
      ∏ p ∈ s, (ArithmeticFunction.moebius p : ℝ) / ((p.totient : ℕ) : ℝ) := by
  have hpr : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hs hp)
  have h1 : (ArithmeticFunction.moebius (∏ p ∈ s, p) : ℝ) = ∏ p ∈ s,
      (ArithmeticFunction.moebius p : ℝ) := by
    have e1 : (ArithmeticFunction.moebius (∏ p ∈ s, p) : ℝ) = (-1 : ℝ) ^ s.card := by
      have := moebius_prod_of_subset hs
      exact_mod_cast this
    have e2 : ∏ p ∈ s, (ArithmeticFunction.moebius p : ℝ) = (-1 : ℝ) ^ s.card := by
      rw [Finset.prod_congr rfl (g := fun _ => (-1 : ℝ)) (fun p hp => by
        rw [ArithmeticFunction.moebius_apply_prime (hpr p hp)]; norm_num), Finset.prod_const]
    rw [e1, e2]
  have h2 : (((∏ p ∈ s, p).totient : ℕ) : ℝ) = ∏ p ∈ s, ((p.totient : ℕ) : ℝ) := by
    rw [totient_prod_primes s hpr]
    push_cast
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.totient_prime (hpr p hp)]
  rw [h1, h2, Finset.prod_div_distrib]

end KcShiftP71.TypeI

end SourcePart001

