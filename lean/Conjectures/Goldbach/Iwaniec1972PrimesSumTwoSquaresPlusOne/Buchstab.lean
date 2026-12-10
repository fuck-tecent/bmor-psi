import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Semilinear

open Finset
open scoped ArithmeticFunction.Moebius
namespace IwaniecShift

/-- The upper sum with the real level produced by a Buchstab step. -/
noncomputable def upperMain (y : ℝ) (z : ℕ) : ℝ :=
  ∑ d ∈ (modulus z).divisors, Rosser.betaSieveUpper 1 y d / (d.totient:ℝ)

private theorem lower_unfiltered {D z : ℕ} (hD : 1 < D) (hz : z ≤ D) :
    lowerMain D z = ∑ d ∈ (modulus z).divisors, Rosser.betaSieveLower 1 D d / (d.totient:ℝ) := by
  apply sum_subset (filter_subset ..)
  intro d hd hnot
  have hgt : D < d := by simpa [hd] using hnot
  rw [Rosser.betaSieveLower_eq_zero_of_le (le_refl 1) (by exact_mod_cast hD) _ (by exact_mod_cast hgt.le),zero_div]
  intro q hq
  have hdq := (Nat.dvd_of_mem_primeFactors hq).trans (Nat.mem_divisors.mp hd).1
  exact_mod_cast ((prime_dvd_modulus (Nat.prime_of_mem_primeFactors hq)).mp hdq).1.trans_le hz

private theorem lower_prime_mul {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0) (y : ℝ)
    (hlt : ∀ q ∈ d.primeFactors, q < p) :
    Rosser.betaSieveLower 1 y (p*d) = -Rosser.betaSieveUpper 1 (y/p) d := by
  have hc : p.Coprime d := hp.coprime_iff_not_dvd.mpr (fun h =>
    (hlt p (Nat.mem_primeFactors.mpr ⟨hp,h,hd⟩)).false)
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hcond (L : List ℕ) :
      Rosser.rosserCondMinus (fun t => Rosser.rosserTruncationFactor 1 t < y) (p :: L) ↔
      Rosser.rosserCondPlus (fun t => Rosser.rosserTruncationFactor 1 t < y/p) L := by
    rw [Rosser.rosserCondMinus,(Rosser.rosserCond_iff_prefixes L _).1,(Rosser.rosserCond_iff_prefixes L _).1]
    have hiff (j : ℕ) (hj : Odd j) (hjL : j ≤ L.length) :
        Rosser.rosserTruncationFactor 1 (p :: L.take j) < y ↔
        Rosser.rosserTruncationFactor 1 (L.take j) < y/p := by
      have hn : L.take j ≠ [] := List.ne_nil_of_length_pos (by
        rw [List.length_take]; have := hj.pos; omega)
      generalize L.take j = t at hn ⊢
      cases t with
      | nil => exact (hn rfl).elim
      | cons a t =>
        rw [lt_div_iff₀ hp0]
        simp only [Rosser.rosserTruncationFactor,List.prod_cons,Nat.cast_mul,Real.rpow_one]
        have hlast : (p :: a :: t).getLastD 1 = (a :: t).getLastD 1 := rfl
        rw [hlast]; ring_nf
    exact ⟨fun h j hj hL => (hiff j hj hL).mp (h j hj hL),
      fun h j hj hL => (hiff j hj hL).mpr (h j hj hL)⟩
  let c := Rosser.rosserCondPlus (fun L => Rosser.rosserTruncationFactor 1 L < y/p) (Rosser.descPrimeList d)
  have iff' : (Squarefree (p*d) ∧ p*d ≠ 0 ∧
      Rosser.rosserCondMinus (fun L => Rosser.rosserTruncationFactor 1 L < y) (Rosser.descPrimeList (p*d))) ↔
      Squarefree d ∧ d ≠ 0 ∧ c := by
    rw [Rosser.descPrimeList_mul_of_gt hp hd hlt,hcond,Nat.squarefree_mul_iff]
    exact ⟨fun h => ⟨h.1.2.2,hd,h.2.2⟩,
      fun h => ⟨⟨hc,hp.squarefree,h.1⟩,Nat.mul_ne_zero hp.ne_zero hd,h.2.2⟩⟩
  unfold Rosser.betaSieveLower Rosser.betaSieveUpper Rosser.rosserWeightsMinus Rosser.rosserWeightsPlus
  by_cases h : Squarefree d ∧ d ≠ 0 ∧ c
  · rw [ite_eq_left (iff'.mpr h),ite_eq_left h,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
      ArithmeticFunction.moebius_apply_prime hp]; push_cast; ring
  · rw [ite_eq_right (fun hh => h (iff'.mp hh)),ite_eq_right h,neg_zero]

theorem modulus_step {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) :
    modulus (p+1) = p * modulus p := by
  simp [modulus,inertPrimes,range_add_one,filter_insert,hp,hp3]

theorem modulus_step_skip {p : ℕ} (h : ¬(p.Prime ∧ p % 4 = 3)) :
    modulus (p+1) = modulus p := by
  simp [modulus,inertPrimes,range_add_one,filter_insert,h]

theorem sum_divisors_prime_mul {p m : ℕ} (hp : p.Prime) (hc : p.Coprime m) (f : ℕ → ℝ) :
    (∑ d ∈ (p*m).divisors, f d) =
      (∑ d ∈ m.divisors, f d) + ∑ d ∈ m.divisors, f (p*d) := by
  have hs : (∑ d ∈ (p*m).divisors, f d) = ∑ e ∈ p.divisors, ∑ d ∈ m.divisors, f (e*d) := by
    rw [hc.divisors_mul]
    simp only [sum_map]
    exact (sum_attach (p.divisors ×ˢ m.divisors)
      (fun v : ℕ × ℕ => f (v.1*v.2))).trans (sum_product ..)
  rw [hs,hp.divisors]
  simp only [sum_insert (show 1 ∉ ({p}:Finset ℕ) by simpa using hp.ne_one.symm),sum_singleton,one_mul]

theorem coprime_cutoff_modulus {p : ℕ} (hp : p.Prime) : p.Coprime (modulus p) :=
  hp.coprime_iff_not_dvd.mpr (fun h => ((prime_dvd_modulus hp).mp h).1.false)

/-- The exact decrement in the lower sum when its cutoff passes an inert prime. -/
theorem lower_buchstab_step {D p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) (hpD : p < D) :
    lowerMain D (p+1) = lowerMain D p - upperMain ((D:ℝ)/p) p / ((p:ℝ)-1) := by
  have hD : 1 < D := hp.one_lt.trans hpD
  have hc := coprime_cutoff_modulus hp
  rw [lower_unfiltered hD hpD, lower_unfiltered hD hpD.le,modulus_step hp hp3,
    sum_divisors_prime_mul hp hc]
  rw [sub_eq_add_neg]; congr 1
  unfold upperMain; rw [sum_div,← sum_neg_distrib]
  apply sum_congr rfl
  intro d hd
  have hd' := (Nat.mem_divisors.mp hd).1
  have hd0 := ne_zero_of_dvd_ne_zero (modulus_ne_zero p) hd'
  have hsmall (q : ℕ) (hq : q ∈ d.primeFactors) := ((prime_dvd_modulus
      (Nat.prime_of_mem_primeFactors hq)).mp ((Nat.dvd_of_mem_primeFactors hq).trans hd')).1
  change Rosser.betaSieveLower 1 D (p*d) / _ = _
  rw [lower_prime_mul hp hd0 _ hsmall,Nat.totient_mul (hc.coprime_dvd_right hd'),Nat.cast_mul,
    Nat.totient_prime hp,Nat.cast_sub hp.one_le]
  simp only [Nat.cast_one, div_eq_mul_inv, mul_inv_rev,neg_mul]; ring

theorem lower_buchstab_skip {D p : ℕ} (h : ¬(p.Prime ∧ p % 4 = 3)) :
    lowerMain D (p+1) = lowerMain D p := by
  change (∑ d ∈ (modulus (p+1)).divisors.filter (· ≤ D), _) = _
  rw [modulus_step_skip h]; rfl

end IwaniecShift
