import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Buchstab

open Finset
open scoped ArithmeticFunction.Moebius
namespace IwaniecShift

noncomputable def lowerReal (y : ℝ) (z : ℕ) : ℝ :=
  ∑ d ∈ (modulus z).divisors, Rosser.betaSieveLower 1 y d / (d.totient : ℝ)

private theorem upper_prime_mul {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0) (y : ℝ)
    (hlt : ∀ q ∈ d.primeFactors, q < p) :
    Rosser.betaSieveUpper 1 y (p*d) =
      if (p:ℝ)^2 < y then -Rosser.betaSieveLower 1 (y/p) d else 0 := by
  have hc : p.Coprime d := hp.coprime_iff_not_dvd.mpr (fun h =>
    (hlt p (Nat.mem_primeFactors.mpr ⟨hp,h,hd⟩)).false)
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  by_cases hs : (p:ℝ)^2 < y
  case neg =>
    rw [ite_eq_right hs]
    unfold Rosser.betaSieveUpper Rosser.rosserWeightsPlus
    apply ite_eq_right
    rintro ⟨_,_,h⟩
    rw [Rosser.descPrimeList_mul_of_gt hp hd hlt,Rosser.rosserCondPlus] at h
    apply hs
    simpa [Rosser.rosserTruncationFactor,pow_two] using h.1
  rw [ite_eq_left hs]
  have hcond (L : List ℕ) :
      Rosser.rosserCondPlus (fun t => Rosser.rosserTruncationFactor 1 t < y) (p :: L) ↔
      Rosser.rosserCondMinus (fun t => Rosser.rosserTruncationFactor 1 t < y/p) L := by
    rw [Rosser.rosserCondPlus,(Rosser.rosserCond_iff_prefixes L _).2,(Rosser.rosserCond_iff_prefixes L _).2]
    have hfirst : Rosser.rosserTruncationFactor 1 [p] < y := by
      simpa [Rosser.rosserTruncationFactor,pow_two] using hs
    rw [and_iff_right hfirst]
    have hiff (j : ℕ) (hj : 2 ≤ j) (hjL : j ≤ L.length) :
        Rosser.rosserTruncationFactor 1 (p :: L.take j) < y ↔
        Rosser.rosserTruncationFactor 1 (L.take j) < y/p := by
      have hn : L.take j ≠ [] := List.ne_nil_of_length_pos (by
        rw [List.length_take]; omega)
      generalize L.take j = t at hn ⊢
      cases t with
      | nil => exact (hn rfl).elim
      | cons a t =>
        rw [lt_div_iff₀ hp0]
        simp only [Rosser.rosserTruncationFactor,List.prod_cons,Nat.cast_mul,Real.rpow_one]
        have hlast : (p :: a :: t).getLastD 1 = (a :: t).getLastD 1 := rfl
        rw [hlast]; ring_nf
    exact ⟨fun h j he hj hL => (hiff j hj hL).mp (h j he hj hL),
      fun h j he hj hL => (hiff j hj hL).mpr (h j he hj hL)⟩
  let c := Rosser.rosserCondMinus (fun L => Rosser.rosserTruncationFactor 1 L < y/p) (Rosser.descPrimeList d)
  have iff' : (Squarefree (p*d) ∧ p*d ≠ 0 ∧
      Rosser.rosserCondPlus (fun L => Rosser.rosserTruncationFactor 1 L < y) (Rosser.descPrimeList (p*d))) ↔
      Squarefree d ∧ d ≠ 0 ∧ c := by
    rw [Rosser.descPrimeList_mul_of_gt hp hd hlt,hcond,Nat.squarefree_mul_iff]
    exact ⟨fun h => ⟨h.1.2.2,hd,h.2.2⟩,
      fun h => ⟨⟨hc,hp.squarefree,h.1⟩,Nat.mul_ne_zero hp.ne_zero hd,h.2.2⟩⟩
  unfold Rosser.betaSieveLower Rosser.betaSieveUpper Rosser.rosserWeightsMinus Rosser.rosserWeightsPlus
  by_cases h : Squarefree d ∧ d ≠ 0 ∧ c
  · rw [ite_eq_left (iff'.mpr h),ite_eq_left h,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
      ArithmeticFunction.moebius_apply_prime hp]; push_cast; ring
  · rw [ite_eq_right (fun hh => h (iff'.mp hh)),ite_eq_right h,neg_zero]

/-- Crossing one prime in the upper sum uses the lower sum at the residual level. -/
theorem upper_buchstab_step {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) (y : ℝ) :
    upperMain y (p+1) = upperMain y p -
      (if (p:ℝ)^2 < y then lowerReal (y/p) p / ((p:ℝ)-1) else 0) := by
  have hc := coprime_cutoff_modulus hp
  unfold upperMain
  rw [modulus_step hp hp3, sum_divisors_prime_mul hp hc, sub_eq_add_neg]
  congr 1
  have hs (d : ℕ) (hd : d ∈ (modulus p).divisors) :=
    let hd' := (Nat.mem_divisors.mp hd).1
    upper_prime_mul hp (ne_zero_of_dvd_ne_zero (modulus_ne_zero p) hd') y
      (fun q hq => ((prime_dvd_modulus (Nat.prime_of_mem_primeFactors hq)).mp
        ((Nat.dvd_of_mem_primeFactors hq).trans hd')).1)
  split_ifs with h
  · unfold lowerReal
    rw [sum_div,← sum_neg_distrib]
    apply sum_congr rfl
    intro d hd
    rw [hs d hd, ite_eq_left h, Nat.totient_mul (hc.coprime_dvd_right (Nat.mem_divisors.mp hd).1),
      Nat.cast_mul,Nat.totient_prime hp,Nat.cast_sub hp.one_le]
    simp only [Nat.cast_one, div_eq_mul_inv, mul_inv_rev, neg_mul]
    ring
  · rw [neg_zero]
    exact sum_eq_zero (fun d hd => by rw [hs d hd,ite_eq_right h,zero_div])

theorem upper_square_cutoff {y : ℝ} {w z : ℕ} (hw : y ≤ (w:ℝ)^2) (hz : w ≤ z) :
    upperMain y z = upperMain y w := by
  induction z, hz using Nat.le_induction with
  | base => rfl
  | succ p hp ih =>
    by_cases h : p.Prime ∧ p % 4 = 3
    · have hp' : (w:ℝ) ≤ p := by exact_mod_cast hp
      rw [upper_buchstab_step h.1 h.2, ite_eq_right (not_lt.mpr (hw.trans (by gcongr))), sub_zero, ih]
    · simpa only [upperMain,modulus_step_skip h] using ih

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

theorem lower_real_step {p : ℕ} (D : ℝ) (hp : p.Prime) (hp3 : p % 4 = 3) :
    lowerReal D (p+1) = lowerReal D p - upperMain ((D:ℝ)/p) p / ((p:ℝ)-1) := by
  have hc := coprime_cutoff_modulus hp
  unfold lowerReal
  rw [modulus_step hp hp3,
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

theorem lower_eq_lowerReal {D z : ℕ} (hD : 1 < D) (hz : z ≤ D) :
    lowerMain D z = lowerReal D z := by
  apply sum_subset (filter_subset ..)
  intro d hd hnot
  have hgt : D < d := by simpa [hd] using hnot
  rw [Rosser.betaSieveLower_eq_zero_of_le (le_refl 1) (by exact_mod_cast hD) _ (by exact_mod_cast hgt.le),zero_div]
  intro q hq
  have hdq := (Nat.dvd_of_mem_primeFactors hq).trans (Nat.mem_divisors.mp hd).1
  exact_mod_cast ((prime_dvd_modulus (Nat.prime_of_mem_primeFactors hq)).mp hdq).1.trans_le hz

end IwaniecShift
