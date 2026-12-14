import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.CorrUnion
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.MonAP

/- Derived from FixedDiameterClusterPowerExceptions.Corr in the same project. -/

/-!
Correlation of up to four sparse Ramanujan polynomials on a progression.
The parameter V may vanish, allowing repeated shifts in moment bounds.
-/

namespace FixedCluster
open Finset

namespace Corr

variable {ι : Type} [Fintype ι] {D V L U b : ℕ} {Z d : ι → ℕ}
    {A : ι → Finset ℤ} {C : ℝ}

private theorem term_bound {F : ι → ℤ → ℝ} (hk : Fintype.card ι ≤ 4)
    (hZ : ∀ i, 1 ≤ Z i) (hC : 1 ≤ C) (hD : C ≤ D)
    (hd : ∀ i, d i ∈ den D (Z i))
    (hF : ∀ i, Atomic (d i) (A i) (2 * C ^ (d i).primeFactors.card) (F i))
    (hV : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, (a - b).natAbs ∣ V) :
    let S := (Ioc L U).filter fun n => n % primorial D = b
    let M := ∏ i, Z i
    |∑ n ∈ S, ∏ i, F i n| ≤
      (S.card : ℝ) * (charge C d * ∏ p ∈ primes d, localBound V p) + 32 * (M : ℝ)^2 := by
  intro S M
  have hprime : 0 ≤ ∏ p ∈ primes d, localBound V p :=
    prod_nonneg fun _ hp => localBound_nonneg V (primes_ok hp).two_le
  have hm : (∏ i, (d i : ℝ)) ≤ (M : ℝ) := by
    dsimp [M]
    rw [Nat.cast_prod]
    exact prod_le_prod₀ (fun _ _ => by positivity)
      fun i _ => Nat.cast_le.mpr (den_bounds (hZ i) (hd i)).2
  have hc := (charge_den hk hC hD hd).trans (mul_le_mul_of_nonneg_left hm (by norm_num))
  have hcd : charge C d * (2 * ∏ i, (d i : ℝ)) ≤ 32 * (M : ℝ)^2 := by
    calc
      _ ≤ (16 * (M : ℝ)) * (2 * (M : ℝ)) :=
        mul_le_mul hc (mul_le_mul_of_nonneg_left hm (by norm_num)) (by positivity) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ charge C d * ((S.card : ℝ) * (∏ p ∈ primes d, localBound V p) +
        2 * ∏ i, (d i : ℝ)) := by
      refine atomic_bound (by positivity) hF ?_
      intro h hh
      refine abs_sum_mon_le (d := d) (h := h) (primorial_pos D)
        (fun i _ => den_good (hd i)) ?_
      intro i _ j _ hij p hi hj hp
      exact (Int.ofNat_dvd_left.mp hp).trans (hV i j hij _ (hh i p hi) _ (hh j p hj))
    _ ≤ _ := by
      rw [mul_add, mul_left_comm (charge C d) (S.card : ℝ)]
      exact add_le_add le_rfl hcd

private theorem remaining_bound {s : Finset (ι → ℕ)} {F : ι → ℕ → ℤ → ℝ}
    (hk : Fintype.card ι ≤ 4) (hZ : ∀ i, 1 ≤ Z i) (hC : 1 ≤ C) (hD : C ≤ D)
    (hs : ∀ d ∈ s, ∀ i, d i ∈ den D (Z i)) (hne : ∀ d ∈ s, d ≠ fun _ => 1)
    (hcard : s.card ≤ ∏ i, Z i)
    (hF : ∀ i, ∀ d ∈ den D (Z i), Atomic d (A i) (2 * C ^ d.primeFactors.card) (F i d))
    (hV : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, (a - b).natAbs ∣ V) :
    let S := (Ioc L U).filter fun n => n % primorial D = b
    let M := ∏ i, Z i
    |∑ d ∈ s, ∑ n ∈ S, ∏ i, F i (d i) n| ≤
      (S.card : ℝ) * (16 * (corrEuler D M V (48 * C^4) - 1)) + 32 * (M : ℝ)^4 := by
  intro S M
  have hM : (1 : ℝ) ≤ M := by
    exact_mod_cast (one_le_prod fun i _ => hZ i : 1 ≤ ∏ i, Z i)
  calc
    _ ≤ ∑ d ∈ s, ((S.card : ℝ) * (charge C d * ∏ p ∈ primes d, localBound V p) +
        32 * (M : ℝ)^2) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
      exact term_bound (L := L) (U := U) (b := b) hk hZ hC hD (hs d hd)
        (fun i => hF i _ (hs d hd i)) hV
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      refine add_le_add (mul_le_mul_of_nonneg_left (sum_charges hk hC hZ hs hne V)
        (by positivity)) ?_
      calc
        _ ≤ (M : ℝ) * (32 * (M : ℝ)^2) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
        _ = 32 * (M : ℝ)^3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (by decide)) (by norm_num)

end Corr

open Corr

theorem corr4 {ι : Type} [Fintype ι] {D V L U b : ℕ}
    {Z : ι → ℕ} {A : ι → Finset ℤ} {f : ι → ℤ → ℝ} {C ε : ℝ}
    (hk : Fintype.card ι ≤ 4) (hZ : ∀ i, 1 ≤ Z i) (hC : 1 ≤ C) (hD : C ≤ D)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hP : ∀ i, Poly D (Z i) (A i) C ε (f i))
    (hV : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, (a - b).natAbs ∣ V) :
    let S := (Ioc L U).filter fun n => n % primorial D = b
    let M := ∏ i, Z i
    |(∑ n ∈ S, ∏ i, f i n) - (S.card : ℝ)| ≤
      (S.card : ℝ) * (16 * ε + 16 * (corrEuler D M V (48 * C^4) - 1)) +
        32 * (M : ℝ)^4 := by
  classical
  intro S M
  choose F hc hF hf using fun i => den_expand he' (hP i)
  let T := Fintype.piFinset fun i => den D (Z i)
  let o : ι → ℕ := fun _ => 1
  have ho : o ∈ T := Fintype.mem_piFinset.mpr fun _ => mem_insert_self _ _
  have hs : ∀ d ∈ T.erase o, ∀ i, d i ∈ den D (Z i) :=
    fun _ hd => Fintype.mem_piFinset.mp (mem_erase.mp hd).2
  have hne : ∀ d ∈ T.erase o, d ≠ fun _ => 1 := fun _ hd => (mem_erase.mp hd).1
  have hcard : (T.erase o).card ≤ M := by
    refine (card_le_card (erase_subset _ _)).trans ?_
    dsimp [T]
    rw [Fintype.card_piFinset]
    exact prod_le_prod fun i _ => den_card D (hZ i)
  have hprod (n : ℕ) : (∏ i, f i n) = ∑ d ∈ T, ∏ i, F i (d i) n := by
    simp_rw [hf]
    exact prod_univ_sum (fun i => den D (Z i)) (fun i d => F i d n)
  have hr := remaining_bound (L := L) (U := U) (b := b) hk hZ hC hD hs hne hcard hF hV
  have h₀ := constant_error (F := fun i => F i (o i)) hk he he' hc S
  simp_rw [hprod]
  rw [sum_comm, ← add_sum_erase _ _ ho, add_sub_right_comm]
  refine (abs_add_le _ _).trans ?_
  rw [mul_add (S.card : ℝ), add_assoc]
  exact add_le_add h₀ hr

end FixedCluster
