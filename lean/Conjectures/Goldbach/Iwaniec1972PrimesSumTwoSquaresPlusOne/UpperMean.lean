import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Buchstab
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.EulerFactor

open Finset Real
namespace IwaniecShift

noncomputable def sieveEuler (z : ℕ) : ℝ := ∏ p ∈ inertPrimes z, (1 - 1/((p:ℝ)-1))

private noncomputable def densityMean (z : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ d ∈ (modulus z).divisors, f d / (d.totient:ℝ)

private theorem euler_pos (z : ℕ) : 0 < sieveEuler z := by
  apply prod_pos
  intro p hp
  have hp3 := (mem_filter.mp hp).2.2
  have hpr : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  apply sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))

private theorem euler_antitone : Antitone sieveEuler := by
  apply antitone_nat_of_succ_le
  intro p
  by_cases h : p.Prime ∧ p % 4 = 3
  · have hh : sieveEuler (p+1) = (1-1/((p:ℝ)-1))*sieveEuler p := by
      simp [sieveEuler,inertPrimes,range_add_one,filter_insert,h]
    rw [hh]; apply mul_le_of_le_one_left (euler_pos p).le
    have hp3 := h.2
    have hp1 : (1:ℝ)<p := by exact_mod_cast h.1.one_lt
    linarith [show 0 ≤ 1/((p:ℝ)-1) by positivity]
  · simp [sieveEuler,inertPrimes,range_add_one,filter_insert,h]

/-- Average a pointwise divisor inequality against independent local densities. -/
private theorem density_lower (z : ℕ) (f : ℕ → ℝ) (c : ℝ)
    (hf : ∀ m : ℕ, m ∣ modulus z → (if m=1 then c else 0) ≤ ∑ d ∈ m.divisors, f d) :
    c * sieveEuler z ≤ densityMean z f := by
  induction z generalizing f c with
  | zero => simpa [sieveEuler,inertPrimes,densityMean,modulus] using hf 1 (one_dvd _)
  | succ p ih =>
    by_cases h : p.Prime ∧ p % 4 = 3
    · have hp0 : (1:ℝ)<p := by exact_mod_cast h.1.one_lt
      have h3 := h.2
      have hmod := modulus_step h.1 h.2
      have hc := coprime_cutoff_modulus h.1
      have hE : sieveEuler (p+1) = (1-1/((p:ℝ)-1))*sieveEuler p := by
        simp [sieveEuler,inertPrimes,range_add_one,filter_insert,h]
      rw [hmod] at hf
      have hfirst := ih f c (fun m hm => hf m (hm.trans (dvd_mul_left ..)))
      let g (d : ℕ) := f d + f (p*d)
      have hg (m : ℕ) (hm : m ∣ modulus p) : (if m=1 then (0:ℝ) else 0) ≤ ∑ d ∈ m.divisors, g d := by
        have hm0 := ne_zero_of_dvd_ne_zero (modulus_ne_zero p) hm
        have hpm : p*m ≠ 1 := by
          intro hh; exact h.1.not_dvd_one (hh ▸ (dvd_mul_right p m))
        have H := hf (p*m) (mul_dvd_mul_left p hm)
        simpa only [ite_self,hpm,ite_false,sum_divisors_prime_mul h.1 (hc.coprime_dvd_right hm),
          g,sum_add_distrib] using H
      have hsecond : 0 ≤ densityMean p g := by simpa using ih g 0 hg
      let w := 1/((p:ℝ)-1)
      have hw : 0 ≤ w := by dsimp [w]; positivity
      have hw' : 0 ≤ 1-w := by
        have h3' : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
        dsimp [w]; apply sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
      have hfold : densityMean (p+1) f = (1-w)*densityMean p f + w*densityMean p g := by
        unfold densityMean
        rw [hmod,sum_divisors_prime_mul h.1 hc,mul_sum,mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro d hd
        have hc' := hc.coprime_dvd_right (Nat.mem_divisors.mp hd).1
        rw [Nat.totient_mul hc',Nat.totient_prime h.1,Nat.cast_mul,Nat.cast_sub h.1.one_le,Nat.cast_one]
        dsimp only [g,w]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
      rw [hfold,hE]
      change c * ((1-w)*_) ≤ _
      nlinarith only [mul_le_mul_of_nonneg_left hfirst hw',mul_nonneg hw hsecond]
    · rw [show sieveEuler (p+1) = sieveEuler p by simp [sieveEuler,inertPrimes,range_add_one,filter_insert,h]]
      rw [modulus_step_skip h] at hf
      simpa only [densityMean,modulus_step_skip h] using ih f c hf

theorem euler_le_upperMain (y : ℝ) (z : ℕ) : sieveEuler z ≤ upperMain y z := by
  simpa only [one_mul,densityMean,upperMain] using density_lower z (Rosser.betaSieveUpper 1 y) 1
    (fun m _ => Rosser.betaSieveUpper_isUpperSieveWeights 1 y m)

private theorem upper_cutoff {y : ℝ} {T p : ℕ} (hy : 1 < y) (hyT : y ≤ T) (hTp : T ≤ p) :
    upperMain y p = upperMain y T := by
  induction p, hTp using Nat.le_induction with
  | base => rfl
  | succ p hp ih =>
    by_cases h : p.Prime ∧ p % 4 = 3
    · rw [← ih]; unfold upperMain
      rw [modulus_step h.1 h.2,sum_divisors_prime_mul h.1 (coprime_cutoff_modulus h.1),add_eq_left]
      apply sum_eq_zero
      intro d hd
      have hd1 := Nat.pos_of_mem_divisors hd
      have hy' := hyT.trans (by exact_mod_cast hp : (T:ℝ) ≤ p)
      have hd' : y ≤ (p*d:ℕ) := hy'.trans (by exact_mod_cast Nat.le_mul_of_pos_right p hd1)
      rw [Rosser.betaSieveUpper_eq_zero_of_le (le_refl 1) hy hd',zero_div]
    · simpa only [upperMain,modulus_step_skip h] using ih

private theorem product_cancel {T : ℕ} :
    inverseSieveProduct 2 T * sieveEuler (T+1) = 1 := by
  have hs : (Ioc 2 T).filter (fun p => p.Prime ∧ p % 4 = 3) = inertPrimes (T+1) := by
    ext p
    simp only [inertPrimes,mem_filter,mem_Ioc,mem_range]
    constructor
    · rintro ⟨⟨_,hp⟩,h⟩; exact ⟨by omega,h⟩
    · rintro ⟨hp,hp',h3⟩
      exact ⟨⟨by omega,by omega⟩,hp',h3⟩
  unfold inverseSieveProduct sieveEuler
  rw [hs,← prod_mul_distrib]
  apply prod_eq_one
  intro p hp
  have hp3 := (mem_filter.mp hp).2.2
  have h : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  field_simp [show (p:ℝ)-2 ≠ 0 by linarith,show (p:ℝ)-1 ≠ 0 by linarith]
  ring

/-- Only primes up to the residual level enter the upper sum. -/
theorem upper_residual_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (T p : ℕ) (y : ℝ), 2 ≤ T → 1 < y → y ≤ T →
      C / Real.sqrt (Real.log T) ≤ upperMain y p := by
  obtain ⟨_,U,_,hU,hs⟩ := inert_product_size
  refine ⟨1/U,by positivity,?_⟩
  intro T p y hT hy hyT
  have hlog : 0 < Real.log T := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  have hE : (1/U) / Real.sqrt (Real.log T) ≤ sieveEuler (T+1) := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hlog)).mpr
    apply (div_le_iff₀ hU).mpr
    have h := mul_le_mul_of_nonneg_right (hs T hT).2 (euler_pos (T+1)).le
    rw [product_cancel] at h; linarith only [h]
  by_cases hTp : T ≤ p
  · rw [upper_cutoff hy hyT hTp]
    exact (hE.trans (euler_antitone (Nat.le_succ T))).trans (euler_le_upperMain y T)
  · exact (hE.trans (euler_antitone (by omega : p ≤ T+1))).trans (euler_le_upperMain y p)

end IwaniecShift
