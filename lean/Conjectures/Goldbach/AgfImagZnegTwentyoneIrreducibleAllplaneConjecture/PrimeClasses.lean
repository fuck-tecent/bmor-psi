import Conjectures.Goldbach.AgfImagZnegTwentyoneIrreducibleAllplaneConjecture.Distribution
import Mathlib
import Conjectures.Goldbach.AgocImagZnegFortyoneAllplaneIrreducibleConjecture.Discrete
import Conjectures.Goldbach.AgocImagZnegFortyoneAllplaneIrreducibleConjecture.Abel
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYClassPrimeTheorem

-- Adapted for the field of discriminant -84 from andrewli06, ed5f9ad1f, PrimeClasses.lean.
open Finset Filter Topology
noncomputable section
namespace AllIdealPrimes

open NumberField CMGold MaynardClassOrbit MaynardHeckeBoundary MaynardClassChar
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

-- Apache-2.0. The character average and inversion follow the argument of ji-jia
-- in MAYClassPrimeTheorem, based on sudaoer. Here all prime ideals are retained.

def pr (K : Type) [Field K] [NumberField K] (x : ℝ) :=
  (idealBall K ⌊x⌋₊).filter Prime

theorem char_theta (χ : Character K) :
    Tendsto (fun x : ℝ =>
      (∑ J ∈ pr K x, (Real.log (J.absNorm:ℝ):ℂ) * χ (idealClass J)) / (x:ℂ))
        atTop (𝓝 (mainValue χ)) := by
  have h := weighted_prime_average (norm_idealTwist χ) Prime
    (fun _ h => (Ideal.prime_iff_isPrime (by
      intro he
      rw [he,← Ideal.zero_eq_bot,map_zero] at h
      exact Nat.not_prime_zero h)).mpr (Ideal.isPrime_of_irreducible_absNorm h))
    (fun _ h => h) (class_weighted_average χ)
  apply h.congr
  intro x
  congr 1
  refine sum_congr rfl fun J hJ => ?_
  rw [idealTwist_apply _ (mem_filter.mp hJ).2.ne_zero]

def theta (C : ClassGroup (𝓞 K)) (x : ℝ) :=
  ∑ J ∈ pr K x with idealClass J = C, Real.log (J.absNorm:ℝ)

theorem fourier (C : ClassGroup (𝓞 K)) (x : ℝ) :
    (∑ D, dual K D C⁻¹ *
      ∑ J ∈ pr K x, (Real.log (J.absNorm:ℝ):ℂ) * dual K D (idealClass J)) =
      (classNumber K:ℂ) * theta C x := by
  simp only [mul_sum]
  rw [sum_comm,theta,Complex.ofReal_sum,sum_filter,mul_sum]
  refine sum_congr rfl fun J hJ => ?_
  have hh (D : ClassGroup (𝓞 K)) :
      dual K D C⁻¹ * ((Real.log (J.absNorm:ℝ):ℂ) * dual K D (idealClass J)) =
        (Real.log (J.absNorm:ℝ):ℂ) * dual K D (C⁻¹ * idealClass J) := by
    rw [map_mul,mul_left_comm]
  simp_rw [hh]
  rw [← mul_sum,sum_dual,inv_mul_eq_one]
  by_cases hj : idealClass J = C
  · simp [hj,mul_comm]
  simp [hj,Ne.symm hj]

end AllIdealPrimes
end

open Finset Filter Topology
noncomputable section
namespace AllIdealPrimes

open NumberField CMGold MaynardClassOrbit MaynardHeckeBoundary MaynardClassChar
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

theorem complex_limit (C : ClassGroup (𝓞 K)) :
    Tendsto (fun x : ℝ => (theta C x:ℂ) / (x:ℂ)) atTop (𝓝 (classMain C)) := by
  have h := (tendsto_finsetSum univ (fun D _ =>
    (char_theta (dual K D)).const_mul (dual K D C⁻¹))).div_const (classNumber K:ℂ)
  apply h.congr
  intro x
  have hn : (classNumber K:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (classNumber_ne_zero K)
  simp_rw [← mul_div_assoc,← sum_div,fourier]
  rw [div_right_comm,mul_div_cancel_left₀ _ hn]

theorem theta_limit (C : ClassGroup (𝓞 K)) :
    Tendsto (fun x : ℝ => theta C x / x)
      atTop (𝓝 ((classNumber K:ℝ)⁻¹)) := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp (complex_limit C)
  rw [main_without_exception C no_class_exception] at h
  rw [← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.one_re,one_div] at h
  simpa only [Function.comp_def,Complex.div_ofReal_re,Complex.ofReal_re] using h

end AllIdealPrimes
end

open Finset Filter Topology
noncomputable section
namespace Irred21

open NumberField
open scoped Classical nonZeroDivisors

open Real SumEstimate

abbrev Cl := ClassGroup O
def oneClass (C : Cl) (x : ℝ) :=
  (ball x).filter (fun J => Prime J ∧ cl J = C)

def classPrimes (C : Cl) (L : ℝ) :=
  (primes L).filter (fun J => cl J = C)

theorem mem_classPrimes {C : Cl} {I : Idl} {L : ℝ} :
    I ∈ classPrimes C L ↔ Prime I ∧ ell I ≤ L ∧ cl I = C := by
  rw [classPrimes,mem_filter,mem_primes,and_assoc]

theorem oneClass_nested (C : Cl) : Nested (oneClass C) mass := by
  intro x y hx hxy
  ext J
  simp only [oneClass,mem_filter,mem_ball hx.le,mem_ball (hx.le.trans hxy)]
  exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩,
    fun h => ⟨⟨⟨h.1.1,h.1.2.trans hxy⟩,h.2⟩,h.1.2⟩⟩

theorem class_nested (C : Cl) : Nested (classPrimes C) ell := by
  intro x y hx hxy
  ext J
  rw [mem_filter,mem_classPrimes,mem_classPrimes]
  exact ⟨fun h => ⟨h.1.1,h.2,h.1.2.2⟩,fun h => ⟨⟨h.1,h.2.1.trans hxy,h.2.2⟩,h.2.1⟩⟩

theorem oneClass_eq (C : Cl) (L : ℝ) : oneClass C (exp L) = classPrimes C L := by
  ext J
  rw [oneClass,mem_filter,mem_ball (exp_pos _).le,mem_classPrimes]
  exact ⟨fun h => ⟨h.2.1,(ell_le h.1.1).mpr h.1.2,h.2.2⟩,
    fun h => ⟨⟨h.1.ne_zero,(ell_le h.1.ne_zero).mp h.2.1⟩,h.1,h.2.2⟩⟩

def density : ℝ := (classNumber K:ℝ)⁻¹

theorem class_theta (C : Cl) :
    Tendsto (fun x => total (oneClass C) ell x / x) atTop (𝓝 density) := by
  apply (AllIdealPrimes.theta_limit C).congr
  intro x
  rw [AllIdealPrimes.theta,AllIdealPrimes.pr,filter_filter]
  rfl

theorem class_weighted (C : Cl) :
    Tendsto (fun L => total (classPrimes C) (fun p => ell p * invN p) L / L)
      atTop (𝓝 density) := by
  apply ((oneClass_nested C).log_limit (class_theta C)).congr
  intro L
  rw [recip,oneClass_eq,total]
  simp only [invN,div_eq_mul_inv]

end Irred21
end

open Finset Filter Topology
noncomputable section
namespace Irred21

open NumberField
open scoped Classical nonZeroDivisors

open Real SumEstimate

theorem class_interval (C : Cl) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    recip (classPrimes C) ell (fun p => ell p * invN p) y -
        recip (classPrimes C) ell (fun p => ell p * invN p) x =
      ∑ p ∈ band x y with cl p = C, invN p := by
  have he (r : ℝ) : recip (classPrimes C) ell (fun p => ell p * invN p) r =
      ∑ p ∈ classPrimes C r, invN p :=
    sum_congr rfl fun p hp =>
      mul_div_cancel_left₀ _ (ell_pos (mem_classPrimes.mp hp).1).ne'
  rw [he,he,sub_eq_iff_eq_add',← class_nested C hx hxy]
  have hh : (band x y).filter (fun p => cl p = C) =
      (classPrimes C y).filter (fun p => ¬ell p ≤ x) := by
    ext p
    rw [mem_filter,mem_band,mem_filter,mem_classPrimes,not_le]
    tauto
  rw [hh,sum_filter_add_sum_filter_not]

theorem class_band (C : Cl) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L => ∑ p ∈ band (a*L) (b*L) with cl p = C, invN p)
      atTop (𝓝 (density * log (b/a))) := by
  apply ((class_nested C).local_limit (class_weighted C) ha hab).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hl
  exact class_interval C (mul_pos ha hl) (mul_le_mul_of_nonneg_right hab hl.le)

theorem density_pos : 0 < density := by
  unfold density
  exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (classNumber_ne_zero K)))

theorem density_le : density ≤ 1/4 := by
  rw [density,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast class_lower)

theorem total_density : (∑ _C : Cl, density) = 1 := by
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (classNumber_ne_zero K))

theorem total_by_class (s : Finset Idl) (f : Idl → ℝ) :
    (∑ C : Cl, ∑ p ∈ s with cl p = C, f p) = ∑ p ∈ s, f p :=
  Mine41.sum_fibers_eq s univ cl f (fun _ _ => mem_univ _)

theorem prime_weighted :
    Tendsto (fun L => (∑ p ∈ primes L, ell p * invN p) / L) atTop (𝓝 1) := by
  have h := tendsto_finsetSum univ (fun C _ => class_weighted C)
  rw [total_density] at h
  apply h.congr
  intro L
  simp only [total,classPrimes,← sum_div,total_by_class]

theorem prime_band {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L => ∑ p ∈ band (a*L) (b*L), invN p) atTop (𝓝 (log (b/a))) := by
  have h := tendsto_finsetSum univ (fun C _ => class_band C ha hab)
  rw [← sum_mul,total_density,one_mul] at h
  exact h.congr fun L => total_by_class _ _

end Irred21
end
