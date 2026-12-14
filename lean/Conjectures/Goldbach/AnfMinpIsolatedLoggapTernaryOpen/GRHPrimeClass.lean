import Conjectures.Goldbach.GrhProgressionError
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.GCongr

namespace Goldbach.IsolatedLoggap

open Finset


def primeClass (d a L U : ℕ) : Finset ℕ :=
  (Ioc L U).filter (fun p => p % d = a % d ∧ p.Prime)

private noncomputable def mangoldtPrefix (d a X : ℕ) : ℝ :=
  ∑ n ∈ (range (X + 1)).filter (fun n => n % d = a % d), ArithmeticFunction.vonMangoldt n

private noncomputable def progressionErrorScale (d X : ℕ) : ℝ :=
  Real.sqrt (X : ℝ) * Real.log (2 * (d : ℝ) * (X : ℝ)) ^ 2

private theorem mangoldtPrefix_sub_eq_sum (d a : ℕ) {L U : ℕ} (hLU : L ≤ U) :
    mangoldtPrefix d a U - mangoldtPrefix d a L =
      ∑ n ∈ (Ioc L U).filter (fun n => n % d = a % d), ArithmeticFunction.vonMangoldt n := by
  let intervalClass := (Ioc L U).filter (fun n => n % d = a % d)
  have hpartition :
      ((range (U + 1)).filter (fun n => n % d = a % d)) =
        ((range (L + 1)).filter (fun n => n % d = a % d)) ∪ intervalClass := by
    ext n
    simp only [intervalClass, mem_filter, mem_range, mem_union, mem_Ioc]
    omega
  have hdisjoint : Disjoint ((range (L + 1)).filter (fun n => n % d = a % d))
      intervalClass := by
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    have hleft := mem_range.mp (mem_filter.mp hn₁).1
    have hright := (mem_Ioc.mp (mem_filter.mp hn₂).1).1
    omega
  unfold mangoldtPrefix
  rw [hpartition, Finset.sum_union hdisjoint]
  abel

private theorem primeClass_card_mul_log_le_sub_prefix (d a : ℕ) {L U : ℕ}
    (hL : 0 < L) (hLU : L ≤ U) :
    ((primeClass d a L U).card : ℝ) * Real.log (L : ℝ) ≤
      mangoldtPrefix d a U - mangoldtPrefix d a L := by
  rw [mangoldtPrefix_sub_eq_sum d a hLU]
  calc
    _ = ∑ _p ∈ primeClass d a L U, Real.log (L : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ primeClass d a L U, ArithmeticFunction.vonMangoldt p := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := mem_filter.mp hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp'.2.2]
      exact Real.log_le_log (by exact_mod_cast hL) (by exact_mod_cast (mem_Ioc.mp hp'.1).1.le)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
      · exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg

private theorem progressionErrorScale_mono {d D L U : ℕ} (hd : 0 < d) (hL : 2 ≤ L)
    (hdD : d ≤ D) (hLU : L ≤ U) : progressionErrorScale d L ≤ progressionErrorScale D U := by
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hL' : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLU' : (L : ℝ) ≤ (U : ℝ) := by exact_mod_cast hLU
  have hdD' : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast hdD
  have harg : 1 ≤ 2 * (d : ℝ) * (L : ℝ) := by
    calc
      1 ≤ (2 : ℝ) * 1 * 2 := by norm_num
      _ ≤ _ := by gcongr
  have harg' : 2 * (d : ℝ) * (L : ℝ) ≤ 2 * (D : ℝ) * (U : ℝ) := by
    gcongr
  have hlog := Real.log_le_log (zero_lt_one.trans_le harg) harg'
  unfold progressionErrorScale
  exact mul_le_mul (Real.sqrt_le_sqrt hLU')
    (pow_le_pow_left₀ (Real.log_nonneg harg) hlog 2) (sq_nonneg _) (Real.sqrt_nonneg _)

private theorem exists_grhIntervalDiscrepancy
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ d a L U : ℕ, 0 < d → Nat.Coprime a d → 2 ≤ L → L ≤ U →
      |mangoldtPrefix d a U - mangoldtPrefix d a L - ((U : ℝ) - (L : ℝ)) / d.totient| ≤
        2 * C * progressionErrorScale d U := by
  obtain ⟨C, hC, hbound⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  refine ⟨C, hC, ?_⟩
  intro d a L U hd ha hL hLU
  have hlow : |mangoldtPrefix d a L - (L : ℝ) / d.totient| ≤
      C * progressionErrorScale d L := by
    simpa only [mangoldtPrefix, progressionErrorScale, mul_assoc] using hbound d a L hd ha hL
  have hhigh : |mangoldtPrefix d a U - (U : ℝ) / d.totient| ≤
      C * progressionErrorScale d U := by
    simpa only [mangoldtPrefix, progressionErrorScale, mul_assoc] using
      hbound d a U hd ha (hL.trans hLU)
  have hscale := mul_le_mul_of_nonneg_left (progressionErrorScale_mono hd hL le_rfl hLU) hC.le
  rw [abs_le, sub_div]
  constructor <;> linarith [(abs_le.mp hlow).1, (abs_le.mp hlow).2,
    (abs_le.mp hhigh).1, (abs_le.mp hhigh).2]


theorem exists_grhPrimeClassUpper
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ d a L U : ℕ, 0 < d → Nat.Coprime a d → 2 ≤ L → L ≤ U →
      ((primeClass d a L U).card : ℝ) * Real.log (L : ℝ) ≤
        ((U : ℝ) - (L : ℝ)) / (d.totient : ℝ) +
          2 * C * Real.sqrt (U : ℝ) * Real.log (2 * (d : ℝ) * (U : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_grhIntervalDiscrepancy hGRH
  refine ⟨C, hC, ?_⟩
  intro d a L U hd ha hL hLU
  refine (primeClass_card_mul_log_le_sub_prefix d a (by omega) hLU).trans ?_
  have hdiff : mangoldtPrefix d a U - mangoldtPrefix d a L ≤
      ((U : ℝ) - (L : ℝ)) / d.totient + 2 * C * progressionErrorScale d U := by
    linarith [(abs_le.mp (hbound d a L U hd ha hL hLU)).2]
  simpa only [progressionErrorScale, mul_assoc] using hdiff

private theorem eq_gcd_of_mem_primeClass {d a L U p : ℕ} (ha : ¬Nat.Coprime a d)
    (hp : p ∈ primeClass d a L U) : p = a.gcd d := by
  have ⟨_, hcong, hprime⟩ := mem_filter.mp hp
  have hcong' : Nat.ModEq d p a := hcong
  have hdiv := (hcong'.dvd_iff (Nat.gcd_dvd_right a d)).mpr (Nat.gcd_dvd_left a d)
  exact (((Nat.dvd_prime hprime).mp hdiv).resolve_left ha).symm


theorem primeClass_eq_empty_of_not_coprime {d a L U : ℕ} (hd : 0 < d) (hdL : d ≤ L)
    (ha : ¬Nat.Coprime a d) : primeClass d a L U = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hbelow : p ≤ d := (eq_gcd_of_mem_primeClass ha hp).trans_le
    (Nat.le_of_dvd hd (Nat.gcd_dvd_right a d))
  exact ((mem_Ioc.mp (mem_filter.mp hp).1).1.not_ge) (hbelow.trans hdL)


theorem exists_grhPrimeClassUpper_small
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ d D a L U : ℕ, 0 < d → d ≤ D → D ≤ L → 2 ≤ L → L ≤ U →
      ((primeClass d a L U).card : ℝ) ≤
        (((U : ℝ) - (L : ℝ)) / Real.log (L : ℝ)) / (d.totient : ℝ) +
          (2 * C * Real.sqrt (U : ℝ) * Real.log (2 * (D : ℝ) * (U : ℝ)) ^ 2) /
            Real.log (L : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := exists_grhPrimeClassUpper hGRH
  refine ⟨C, hC, ?_⟩
  intro d D a L U hd hdD hDL hL hLU
  have hlog : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  by_cases ha : Nat.Coprime a d
  · have hmonotone := mul_le_mul_of_nonneg_left (progressionErrorScale_mono hd (hL.trans hLU)
      hdD le_rfl) (show 0 ≤ 2 * C by positivity)
    simp only [progressionErrorScale, ← mul_assoc] at hmonotone
    have h := (hbound d a L U hd ha hL hLU).trans (add_le_add (le_refl _) hmonotone)
    have hdiv := (le_div_iff₀ hlog).2 h
    rwa [add_div, div_right_comm ((U : ℝ) - (L : ℝ))] at hdiv
  · rw [primeClass_eq_empty_of_not_coprime hd (hdD.trans hDL) ha]
    have hdiff : (0 : ℝ) ≤ (U : ℝ) - (L : ℝ) := sub_nonneg.mpr (by exact_mod_cast hLU)
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

private theorem sub_prefix_le_primeClass_card_mul_log_add {d a L U : ℕ}
    (hL : 2 ≤ L) (hLU : L ≤ U) :
    mangoldtPrefix d a U - mangoldtPrefix d a L ≤
      ((primeClass d a L U).card : ℝ) * Real.log (U : ℝ) +
        2 * Real.sqrt (U : ℝ) * Real.log (U : ℝ) := by
  classical
  let intervalClass := (Ioc L U).filter (fun n => n % d = a % d)
  have hprimeFilter : intervalClass.filter Nat.Prime = primeClass d a L U := by
    ext p
    simp only [intervalClass, primeClass, mem_filter, and_assoc]
  have hprimeSum : (∑ p ∈ primeClass d a L U, ArithmeticFunction.vonMangoldt p) ≤
      ((primeClass d a L U).card : ℝ) * Real.log (U : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hp
    have hp' := mem_filter.mp hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp'.2.2]
    exact Real.log_le_log (by exact_mod_cast hp'.2.2.pos) (by exact_mod_cast (mem_Ioc.mp hp'.1).2)
  have hpowers : (∑ n ∈ intervalClass.filter (fun n => ¬n.Prime), ArithmeticFunction.vonMangoldt n) ≤
      Chebyshev.psi (U : ℝ) - Chebyshev.theta (U : ℝ) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      have hn' := mem_filter.mp hn
      have hLn := mem_Ioc.mp (mem_filter.mp hn'.1).1
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hLn.2⟩, hn'.2⟩
    · exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
  rw [mangoldtPrefix_sub_eq_sum d a hLU]
  change (∑ n ∈ intervalClass, ArithmeticFunction.vonMangoldt n) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not intervalClass Nat.Prime, hprimeFilter]
  exact add_le_add hprimeSum (hpowers.trans (Chebyshev.psi_sub_theta_le
    (by exact_mod_cast (show 1 ≤ U by omega))))



theorem exists_grhPrimeClassLower
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ d a L U : ℕ, 0 < d → Nat.Coprime a d → 2 ≤ L → L ≤ U →
      (((U : ℝ) - (L : ℝ)) / (d.totient : ℝ) -
        2 * C * Real.sqrt (U : ℝ) * Real.log (2 * (d : ℝ) * (U : ℝ)) ^ 2 -
        2 * Real.sqrt (U : ℝ) * Real.log (U : ℝ)) / Real.log (U : ℝ) ≤
      ((primeClass d a L U).card : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := exists_grhIntervalDiscrepancy hGRH
  refine ⟨C, hC, ?_⟩
  intro d a L U hd ha hL hLU
  have hlog : 0 < Real.log (U : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < U by omega))
  apply (div_le_iff₀ hlog).2
  have hinterval := (abs_le.mp (hbound d a L U hd ha hL hLU)).1
  have hprime := sub_prefix_le_primeClass_card_mul_log_add (d := d) (a := a) hL hLU
  simp only [progressionErrorScale, ← mul_assoc] at hinterval
  linarith

end Goldbach.IsolatedLoggap
