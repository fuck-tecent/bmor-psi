import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.EnergyFour
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.EnergyProject

/-! Bound the exact reciprocal coincidences separately. Off that locus,
each of the three moduli belongs to the divisor set of a fixed integer. -/

open Finset
namespace Slope

private theorem four_diff_size {X : ℝ} (hX : 1000000 ≤ X)
    {S : Finset ℕ} (hs : ∀ s ∈ S, s.Prime ∧ 4 < s ∧ (s:ℝ) ≤ 2*X^10080)
    {z w : Fin 4 → ℕ} (hz : z ∈ vec 4 S) (hw : w ∈ vec 4 S) :
    ((diff z w).natAbs : ℝ) ≤ X^200000 := by
  have h1 : 1 ≤ X := by linarith
  have h0 := zero_le_one.trans h1
  let B : ℝ := 2*X^10080
  have hB : 0 ≤ B := by unfold B; positivity
  have small {u : Fin 4 → ℕ} (hu : u ∈ vec 4 S) (s : Finset (Fin 4)) :
      ((∏ i ∈ s, u i : ℕ) : ℝ) ≤ B^s.card := by
    rw [Nat.cast_prod, ← prod_const]
    exact prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ =>
      (hs _ (Fintype.mem_piFinset.mp hu i)).2.2
  have hp {u v : Fin 4 → ℕ} (hu : u ∈ vec 4 S) (hv : v ∈ vec 4 S) :
      (num u : ℝ) * den v ≤ (4*B^3)*B^4 := by
    have hn : (num u : ℝ) ≤ 4*B^3 := by
      rw [num, Nat.cast_sum]
      have hle : ∀ i ∈ (univ : Finset (Fin 4)),
          ((∏ j ∈ univ.erase i, u j : ℕ) : ℝ) ≤ B^3 := by
        intro i hi
        simpa [card_erase_of_mem hi] using small hu (univ.erase i)
      simpa using sum_le_sum hle
    have hd : (den v : ℝ) ≤ B^4 := by simpa [den] using small hv univ
    exact mul_le_mul hn hd (Nat.cast_nonneg _) (by positivity)
  rw [Nat.cast_natAbs, Int.cast_abs, diff, Int.cast_sub, Int.cast_mul, Int.cast_mul,
    Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]
  calc
    _ ≤ |(num z : ℝ)*den w| + |(num w : ℝ)*den z| := abs_sub _ _
    _ ≤ (4*B^3)*B^4 + (4*B^3)*B^4 := by
      rw [abs_of_nonneg (by positivity : 0 ≤ (num z : ℝ)*den w),
        abs_of_nonneg (by positivity : 0 ≤ (num w : ℝ)*den z)]
      exact add_le_add (hp hz hw) (hp hw hz)
    _ = 1024*X^70560 := by unfold B; ring
    _ ≤ X*X^70560 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h0 _)
    _ = X^70561 := (pow_succ' _ _).symm
    _ ≤ X^200000 := pow_le_pow_right₀ h1 (by decide)

private theorem positive_divisor_sum (Y : Finset ℕ) {m : ℕ} (hm : 0 < m) :
    (∑ y ∈ Y, if 0 < y ∧ y ∣ m then (1:ℝ) else 0) ≤ (m.divisors.card:ℝ) := by
  rw [sum_boole]
  exact Nat.cast_le.mpr (card_le_card fun _ hy =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hy).2.2, hm.ne'⟩)

private theorem modulus_count {X : ℝ} (h0 : 0 ≤ X) {m : ℤ}
    (hm : m ≠ 0 → (m.natAbs.divisors.card : ℝ) ≤ X)
    {Y S : Finset ℕ} (hy : ∀ y ∈ Y, 0 < y) (hs : ∀ s ∈ S, 0 < s) :
    (∑ y ∈ Y, ∑ s ∈ S, ∑ r ∈ S,
      if ((y*s*r : ℕ) : ℤ) ∣ m then (1:ℝ) else 0) ≤
      (Y.card:ℝ) * S.card * S.card * (if m = 0 then (1:ℝ) else 0) + X^3 := by
  by_cases he : m = 0
  · simp [he]
    nlinarith [pow_nonneg h0 3]
  rw [ite_eq_right he,mul_zero,zero_add]
  let F : ℕ → ℝ := fun d => if 0 < d ∧ d ∣ m.natAbs then 1 else 0
  have hF (y : ℕ) : 0 ≤ F y := by unfold F; split <;> norm_num
  have hcount (A : Finset ℕ) : (∑ u ∈ A, F u) ≤ X :=
    (positive_divisor_sum A (Int.natAbs_pos.mpr he)).trans (hm he)
  calc
    _ ≤ ∑ y ∈ Y, ∑ s ∈ S, ∑ r ∈ S, F y * F s * F r := by
      refine sum_le_sum fun y hY => sum_le_sum fun s hS => sum_le_sum fun r hr => ?_
      split_ifs with hd
      · have h := Int.natCast_dvd.mp hd
        have hys : y*s ∣ m.natAbs := (dvd_mul_right (y*s) r).trans h
        have hy' := (dvd_mul_right y s).trans hys
        have hs' := (dvd_mul_left s y).trans hys
        have hr' := (dvd_mul_left r (y*s)).trans h
        simp [F,hy y hY,hs s hS,hs r hr,hy',hs',hr']
      · exact mul_nonneg (mul_nonneg (hF y) (hF s)) (hF r)
    _ = (∑ y ∈ Y, F y) * (∑ s ∈ S, F s) * (∑ r ∈ S, F r) := by
      rw [sum_mul_sum Y S]
      simp only [sum_mul]
      simp only [mul_sum]
    _ ≤ X*X*X := mul_le_mul (mul_le_mul (hcount Y) (hcount S)
      (sum_nonneg fun i _ => hF i) h0) (hcount S)
        (sum_nonneg fun i _ => hF i) (mul_nonneg h0 h0)
    _ = X^3 := by ring

private theorem swap_three {ι : Type} (Y S : Finset ℕ) (A : Finset ι)
    (f : ℕ → ℕ → ℕ → ι → ℝ) :
    (∑ y ∈ Y, ∑ s ∈ S, ∑ r ∈ S, ∑ i ∈ A, f y s r i) =
    ∑ i ∈ A, ∑ y ∈ Y, ∑ s ∈ S, ∑ r ∈ S, f y s r i := by
  conv_lhs => enter [2,y,2,s]; rw [sum_comm]
  conv_lhs => enter [2,y]; rw [sum_comm]
  rw [sum_comm]

theorem avg_hits_four {X : ℝ} (hX : 1000000 ≤ X)
    (hτ : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ X^200000 → (m.divisors.card:ℝ) ≤ X)
    (Y S : Finset ℕ)
    (hy : ∀ y ∈ Y, 0 < y) (hY : (Y.card:ℝ) ≤ 2*X^20000)
    (hs : ∀ s ∈ S, s.Prime ∧ 4 < s ∧ (s:ℝ) ≤ 2*X^10080)
    (hS : (S.card:ℝ) ≤ 2*X^10080) :
    (∑ y ∈ Y, ∑ s ∈ S, ∑ r ∈ S.erase s, hits 4 S (y*s*r) 1) ≤ X^80647 := by
  have h1 : 1 ≤ X := by linarith
  have h0 := zero_le_one.trans h1
  let C : ℝ := (Y.card : ℝ) * S.card * S.card
  have hcard : (vec 4 S).card = S.card ^ 4 := by simp [vec,Fintype.card_piFinset]
  have hsum : (∑ y ∈ Y, ∑ s ∈ S, ∑ r ∈ S, hits 4 S (y*s*r) 1) ≤
      C * exactCount 4 S + (S.card:ℝ)^8 * X^3 := by
    unfold hits
    simp only [one_mul]
    rw [swap_three]
    conv_lhs => enter [2,z]; rw [swap_three]
    calc
      _ ≤ ∑ z ∈ vec 4 S, ∑ w ∈ vec 4 S,
          (C * (if diff z w = 0 then (1 : ℝ) else 0) + X^3) := by
        refine sum_le_sum fun z hz => sum_le_sum fun w hw => ?_
        exact modulus_count h0
          (fun he => hτ _ (Int.natAbs_pos.mpr he) (four_diff_size hX hs hz hw)) hy
          (fun s hs' => (hs s hs').1.pos)
      _ = _ := by
        simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hcard, Nat.cast_pow,
          exactCount]
        ring
  calc
    _ ≤ ∑ y ∈ Y, ∑ s ∈ S, ∑ r ∈ S, hits 4 S (y*s*r) 1 := by
      exact sum_le_sum fun y _ => sum_le_sum fun s _ =>
        sum_le_sum_of_subset_of_nonneg (erase_subset s S) fun _ _ _ => hits_nonneg _ _ _ _
    _ ≤ _ := hsum
    _ ≤ C * (256 * (S.card:ℝ)^4) + (S.card:ℝ)^8 * X^3 := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (exact_four S (fun s h => ⟨(hs s h).1,(hs s h).2.1⟩)) (by unfold C; positivity)) _
    _ ≤ (2*X^20000)*(2*X^10080)*(2*X^10080)*(256*(2*X^10080)^4) +
        (2*X^10080)^8*X^3 := by
      unfold C
      gcongr
    _ = 32768*X^80480 + 256*X^80643 := by ring
    _ ≤ 32768*X^80643 + 256*X^80643 := by gcongr; norm_num
    _ = 33024*X^80643 := by ring
    _ ≤ X*X^80643 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h0 _)
    _ = X^80644 := (pow_succ' _ _).symm
    _ ≤ X^80647 := pow_le_pow_right₀ h1 (by decide)

end Slope
