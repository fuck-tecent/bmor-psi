import Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMass

namespace Conjectures.QuadraticPrimes.SeparatedSemiprimeConicBudgetAux

open Finset Filter Dyadic2k.RI
open Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMassAux
open Conjectures.QuadraticPrimes.RedAForcedClass
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open scoped BigOperators Classical
noncomputable section

theorem conic_prime_support_mul {P Q : Finset ℕ} {f g : ArithmeticFunction ℝ}
    (hf : HasPrimeSupport P f) (hg : HasPrimeSupport Q g) : HasPrimeSupport (P ∪ Q) (f*g) := by
  intro n hn p hp
  rw [ArithmeticFunction.mul_apply] at hn
  obtain ⟨d,hd,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hprod,hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hd
  subst n
  rw [Nat.primeFactors_mul (left_ne_zero_of_mul hn0) (right_ne_zero_of_mul hn0)] at hp
  exact Finset.mem_union.mpr ((Finset.mem_union.mp hp).imp
    (fun h => hf _ (left_ne_zero_of_mul hne) h) (fun h => hg _ (right_ne_zero_of_mul hne) h))

theorem conic_support_lower {P Q : Finset ℕ} {a b c d : ArithmeticFunction ℝ}
    (ha : HasPrimeSupport P a) (hb : HasPrimeSupport P b)
    (hc : HasPrimeSupport Q c) (hd : HasPrimeSupport Q d) :
    HasPrimeSupport (P ∪ Q) (presievedLower a b c d) := by
  have hsub : HasPrimeSupport P (a-b) := by
    intro n hn
    by_cases h : a n = 0
    · exact hb n (fun e => hn (by simp [sub_apply,h,e]))
    · exact ha n h
  intro n hn
  by_cases h : (b*c) n = 0
  · exact conic_prime_support_mul hsub hd n (fun e => hn (by simp [presievedLower,add_apply,h,e]))
  · exact conic_prime_support_mul hb hc n h

theorem conic_odd_support_mul {S T D : ℕ} {f g : ArithmeticFunction ℝ}
    (h : S*T ≤ D) (hf : ∀ n, ¬(Odd n ∧ n ≤ S) → f n = 0)
    (hg : ∀ n, ¬(Odd n ∧ n ≤ T) → g n = 0) :
    ∀ n, ¬(Odd n ∧ n ≤ D) → (f*g) n = 0 := by
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro d hd
  have he := (Nat.mem_divisorsAntidiagonal.mp hd).1
  by_cases hs : Odd d.1 ∧ d.1 ≤ S
  · have ht : ¬(Odd d.2 ∧ d.2 ≤ T) := fun ht =>
      hn ⟨he ▸ hs.1.mul ht.1, he ▸ (Nat.mul_le_mul hs.2 ht.2).trans h⟩
    rw [hg _ ht,mul_zero]
  · rw [hf _ hs,zero_mul]

theorem conic_marker_support {P : Finset ℕ} {U : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ Odd p ∧ p ≤ U) :
    ∀ n, ¬(Odd n ∧ n ≤ U) → primeBinIndicator P n = 0 := by
  intro n hn
  by_cases h : n = 0
  · simp [h]
  rw [primeBinIndicator_apply h, ite_eq_right]
  exact fun hp => hn (hP n hp).2

theorem conic_seed_bound (P : Finset ℕ) (s : ArithmeticFunction ℝ) (hs : ∀ n, |s n| ≤ 1)
    (n : ℕ) : |(primeBinIndicator P * s) n| ≤ (n.divisors.card : ℝ) ^ (1 : ℕ) := by
  rw [pow_one, ArithmeticFunction.mul_apply]
  calc _ ≤ ∑ d ∈ n.divisorsAntidiagonal, |primeBinIndicator P d.1 * s d.2| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ _d ∈ n.divisorsAntidiagonal, (1:ℝ) := by
         apply Finset.sum_le_sum
         intro d _
         rw [abs_mul]
         have h1 : |primeBinIndicator P d.1| ≤ 1 := by unfold primeBinIndicator; dsimp; split_ifs <;> norm_num
         exact (mul_le_mul h1 (hs _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
       _ = (n.divisors.card : ℝ) := by
         simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
         exact_mod_cast (Finset.card_bij (fun d _ => d.1)
           (fun d hd => Nat.mem_divisors.mpr ⟨⟨d.2, (Nat.mem_divisorsAntidiagonal.mp hd).1.symm⟩, (Nat.mem_divisorsAntidiagonal.mp hd).2⟩)
           (fun d1 hd1 d2 hd2 heq => Prod.ext heq (Nat.eq_of_mul_eq_mul_left
             (Nat.pos_of_ne_zero (left_ne_zero_of_mul ((Nat.mem_divisorsAntidiagonal.mp hd1).1.symm ▸ (Nat.mem_divisorsAntidiagonal.mp hd1).2)))
             (heq ▸ (Nat.mem_divisorsAntidiagonal.mp hd1).1.trans (Nat.mem_divisorsAntidiagonal.mp hd2).1.symm)))
           (fun d hd => ⟨(d, n / d), Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1, (Nat.mem_divisors.mp hd).2⟩, rfl⟩))

def conicAlpha : ℝ := 4001/10000
def conicBeta : ℝ := 4002/10000
def conicGamma : ℝ := 4003/10000
def conicTheta : ℝ := 803/1000
def conicMarkers (x : ℕ) := (Finset.Ioc ⌊(x:ℝ)^conicBeta⌋₊ ⌊(x:ℝ)^conicGamma⌋₊).filter
  (fun p => p.Prime ∧ 2 < p ∧ 0 < rho p)

theorem conic_marker_mass : ∀ᶠ x : ℕ in atTop,
    1/10000 ≤ ∑ p ∈ conicMarkers x, quadEvenDensity p := by
  obtain ⟨C,hC,hM⟩ := quadEvenDensity_mertens_interval
  have hc := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht := (tendsto_rpow_atTop (by norm_num [conicBeta] : 0 < conicBeta)).comp hc
  filter_upwards [eventually_ge_atTop (3 : ℕ),ht.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop (100000*C)] with x hx hx2 he
  change 2 ≤ (x:ℝ)^conicBeta at hx2
  change 100000*C ≤ Real.log ((x:ℝ)^conicBeta) at he
  have hx1 : 1 < (x:ℝ) := by exact_mod_cast (show 1<x by omega)
  have hl := Real.log_pos hx1
  have hp := hM ((x:ℝ)^conicBeta) ((x:ℝ)^conicGamma) hx2
    (Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num [conicBeta,conicGamma]))
  have hlog : 0 < Real.log ((x:ℝ)^conicBeta) := Real.log_pos (by linarith)
  have hsmall : C / Real.log ((x:ℝ)^conicBeta) ≤ 1/100000 := (div_le_iff₀ hlog).mpr (by linarith only [he])
  rw [Real.log_rpow (by positivity : 0<(x:ℝ)),Real.log_rpow (by positivity : 0<(x:ℝ)),
    mul_div_mul_right _ _ hl.ne'] at hp
  have hh := Real.log_le_sub_one_of_pos (by norm_num : 0 < ((4003/4002 : ℝ))⁻¹)
  rw [Real.log_inv] at hh
  have hb : conicGamma/conicBeta = (4003/4002 : ℝ) := by norm_num [conicGamma,conicBeta]
  rw [Real.log_rpow (by positivity : 0<(x:ℝ))] at hsmall
  rw [hb] at hp
  change 1/10000 ≤ ∑ p ∈ (Finset.Ioc ⌊(x:ℝ)^conicBeta⌋₊ ⌊(x:ℝ)^conicGamma⌋₊).filter _, _
  linarith only [neg_le_of_abs_le hp,hsmall,hh]

theorem conic_level (R_rosser : ℕ) : ∀ᶠ x : ℕ in atTop,
      ((2 : ℝ) ^ (R_rosser + 2) * (x : ℝ) ^ (12083 / 10000 : ℝ) * 2) ≤
        ((⌊(2 * (x : ℝ)) ^ (97 / 100 : ℝ)⌋₊ : ℝ) * (⌊(2 * (x : ℝ)) ^ (24 / 100 : ℝ)⌋₊ : ℝ)) := by
    have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
    filter_upwards [eventually_ge_atTop (100 : ℕ),
      hcast.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < 17 / 10000 by norm_num)).eventually_ge_atTop (8 * (2 : ℝ) ^ (R_rosser + 2)))]
      with x hx100 hgap
    have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have h2x200 : (200 : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast (show 200 ≤ 2 * x by omega)
    have hA : (2 * (x : ℝ)) ^ (97 / 100 : ℝ) / 2 ≤ (⌊(2 * (x : ℝ)) ^ (97 / 100 : ℝ)⌋₊ : ℝ) := by
      have h2 : (2 : ℝ) ≤ (2 * (x : ℝ)) ^ (97 / 100 : ℝ) := by
        calc (2 : ℝ) ≤ (4 : ℝ) ^ (97 / 100 : ℝ) := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
              conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ ≤ (2 * (x : ℝ)) ^ (97 / 100 : ℝ) := Real.rpow_le_rpow (by norm_num) (by linarith only [h2x200]) (by norm_num)
      linarith only [Nat.lt_floor_add_one ((2 * (x : ℝ)) ^ (97 / 100 : ℝ)), h2]
    have hB : (2 * (x : ℝ)) ^ (24 / 100 : ℝ) / 2 ≤ (⌊(2 * (x : ℝ)) ^ (24 / 100 : ℝ)⌋₊ : ℝ) := by
      have h2 : (2 : ℝ) ≤ (2 * (x : ℝ)) ^ (24 / 100 : ℝ) := by
        calc (2 : ℝ) ≤ (32 : ℝ) ^ (24 / 100 : ℝ) := by
              rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
              conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ ≤ (2 * (x : ℝ)) ^ (24 / 100 : ℝ) := Real.rpow_le_rpow (by norm_num) (by linarith only [h2x200]) (by norm_num)
      linarith only [Nat.lt_floor_add_one ((2 * (x : ℝ)) ^ (24 / 100 : ℝ)), h2]
    calc (2 : ℝ) ^ (R_rosser + 2) * (x : ℝ) ^ (12083 / 10000 : ℝ) * 2
        = ((8 * (2 : ℝ) ^ (R_rosser + 2)) * (x : ℝ) ^ (12083 / 10000 : ℝ)) / 4 := by ring
      _ ≤ ((x : ℝ) ^ (17 / 10000 : ℝ) * (x : ℝ) ^ (12083 / 10000 : ℝ)) / 4 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hgap (by positivity)) (by norm_num)
      _ = (x : ℝ) ^ (121 / 100 : ℝ) / 4 := by rw [← Real.rpow_add hx0]; congr 2; norm_num
      _ ≤ (2 * (x : ℝ)) ^ (121 / 100 : ℝ) / 4 :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow hx0.le (by linarith only [hx0]) (by norm_num)) (by norm_num)
      _ = ((2 * (x : ℝ)) ^ (97 / 100 : ℝ) / 2) * ((2 * (x : ℝ)) ^ (24 / 100 : ℝ) / 2) := by
          rw [div_mul_div_comm, ← Real.rpow_add (by positivity)]; norm_num
      _ ≤ _ := mul_le_mul hA hB (by positivity) (by positivity)

/-- Count incidences of marker primes with rough quadratic values in the dyadic interval. -/
def markedTally (x : ℕ) : ℝ :=
  ∑ k ∈ Ioc (x/2) x, if ∀ p : ℕ, p.Prime → p ∣ Fq k → ⌊(x:ℝ)^conicAlpha⌋₊ ≤ p then
    (((conicMarkers x).filter fun p => p ∣ Fq k).card : ℝ) else 0

end
end Conjectures.QuadraticPrimes.SeparatedSemiprimeConicBudgetAux
