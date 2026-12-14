import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Comparison
import Conjectures.Goldbach.Ogp05DiskAll.Moduli
import Conjectures.Goldbach.Ogp05DiskAll.Disk

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations Real
open scoped Classical
noncomputable section

theorem mean_fiber_bound {α β : Type} [Fintype β] [DecidableEq β] (S : Finset α) (f : α → β)
    (D : ℝ) (h : ∀ b, |((S.filter fun a => f a = b).card : ℝ) / S.card -
      1 / (Fintype.card β : ℝ)| ≤ D) (F : β → ℝ) (hF : ∀ b, |F b| ≤ 1) :
    |uniformAverage (fun x : S => F (f x)) - uniformAverage F| ≤ (Fintype.card β : ℝ) * D := by
  have he : ∑ x : S, F (f x) =
      ∑ b : β, ((S.filter fun a => f a = b).card : ℝ) * F b := by
    rw [sum_coe_sort S (fun x => F (f x))]
    rw [← sum_fiberwise_of_maps_to (fun a (_ : a ∈ S) => mem_univ (f a))]
    apply sum_congr rfl
    intro b _
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl (fun a ha => congrArg F (mem_filter.mp ha).2)
  rw [uniformAverage, uniformAverage, Fintype.card_coe, he, sum_div, sum_div, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : β, D := by
      apply sum_le_sum
      intro b _
      rw [show ((S.filter fun a => f a = b).card : ℝ) * F b / S.card -
          F b / (Fintype.card β : ℝ) =
          (((S.filter fun a => f a = b).card : ℝ) / S.card -
            1 / (Fintype.card β : ℝ)) * F b by ring, abs_mul]
      exact (mul_le_mul (h b) (hF b) (abs_nonneg _) ((abs_nonneg _).trans (h b))).trans_eq
        (mul_one _)
    _ = _ := by simp

theorem joint_code_fiber {ι : Type} [Fintype ι] (p : ι → G) (hp : ∀ i, p i ≠ 0)
    (hcop : Pairwise fun i j => IsCoprime (p i) (p j)) (b : G)
    (r : ∀ i, ZMod (gnorm (p i))) :
    ∃ w : G, ∀ x : G, ((fun i => gcode (p i) (x+b)) = r ↔ (∏ i, p i) ∣ x-w) := by
  obtain ⟨w, hw⟩ := exists_common_integer_residue p hcop
    (fun i => resDigit (p i) (r i).val)
  have hwr (i : ι) : gcode (p i) w = r i := by
    letI : NeZero (gnorm (p i)) := ⟨Nat.ne_of_gt ((gnorm_pos_iff _).mpr (hp i))⟩
    rw [gcode, hw, code_digit (hp i), ZMod.natCast_zmod_val]
  refine ⟨w-b, fun x => ?_⟩
  rw [show x - (w - b) = x + b - w by ring]
  constructor
  · intro h
    exact Fintype.prod_dvd_of_coprime hcop fun i =>
      (gcode_eq_iff (hp i) _ _).mp ((congrFun h i).trans (hwr i).symm)
  · intro h
    funext i
    exact ((gcode_eq_iff (hp i) _ _).mpr ((dvd_prod_of_mem p (mem_univ i)).trans h)).trans (hwr i)

theorem disk_density {X : ℝ} {D : ℕ} (hD : 0 < D)
    (hX : 100 * (D : ℝ) ≤ √X) (X0 : 0 ≤ X) {q : G} (hq : q ≠ 0) (w : G) :
    |((GaussDisk.coset X q w).card : ℝ) / (GaussDisk.disk X).card -
        1 / (gnorm q : ℝ)| ≤ 1 / D := by
  have hp := GaussDisk.N_pos hq
  have h1 := GaussDisk.N_ge hq
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hs : 100 ≤ √X := by linarith
  have cx := GaussDisk.disk_count X0
  have cl : X ≤ ((GaussDisk.disk X).card : ℝ) := by
    nlinarith [sq_sqrt X0, (abs_le.mp cx).1, mul_le_mul_of_nonneg_right pi_gt_three.le X0]
  have cpos : (0:ℝ) < (GaussDisk.disk X).card := by nlinarith [sq_sqrt X0]
  have c1 : |((GaussDisk.coset X q w).card : ℝ) - π * X / GaussDisk.N q| ≤
      10 * √X + 33 :=
    (GaussDisk.coset_count X0 hq w).trans (by gcongr; exact div_le_self X0 h1)
  have c2 : |π * X / GaussDisk.N q - ((GaussDisk.disk X).card : ℝ) / GaussDisk.N q| ≤
      10 * √X + 33 := by
    rw [← sub_div, abs_div, abs_of_pos hp, abs_sub_comm]
    exact (div_le_self (abs_nonneg _) h1).trans cx
  rw [← GaussDisk.N_nat, show 1 / GaussDisk.N q =
      ((GaussDisk.disk X).card : ℝ) / GaussDisk.N q / (GaussDisk.disk X).card by
        field_simp, ← sub_div, abs_div, abs_of_pos cpos, div_le_div_iff₀ cpos (by positivity)]
  have cb := (abs_sub_le _ _ _).trans (add_le_add c1 c2)
  apply (mul_le_mul_of_nonneg_right (cb.trans (show _ ≤ 100 * √X by linarith))
    (Nat.cast_nonneg D)).trans
  nlinarith [mul_le_mul_of_nonneg_left hX (Real.sqrt_nonneg X), sq_sqrt X0]

set_option maxHeartbeats 260000 in
theorem disk_spread {X : ℝ} {D : ℕ} (hD : 0 < D)
    (hX : 100 * (D : ℝ) ≤ √X) (X0 : 0 ≤ X) (P : Finset G)
    (hP : ∀ p ∈ P, IsPrimaryPrime p)
    [∀ i, NeZero (primeResidueModuli P i)] (b : G) :
    WellSpread (primeResidueModuli P) (fun x : GaussDisk.disk X => primeCode P (x.val + b)) D := by
  intro C F hF
  let p (i : C) := primeAt P i.val
  have hp : ∀ i, p i ≠ 0 := fun i => (primeAt_prime P hP _).ne_zero
  have hcop : Pairwise fun i j => IsCoprime (p i) (p j) :=
    fun i j hij => primeAt_coprime P hP (fun h => hij (Subtype.ext h))
  let B := ∀ i : C, ZMod (primeResidueModuli P i.val)
  have hcard : Fintype.card B = ∏ i : C, primeResidueModuli P i.val := by
    simp only [B, Fintype.card_pi, ZMod.card]
  have hd (r : B) : |(((GaussDisk.disk X).filter fun x =>
      (fun i : C => primeCode P (x+b) i) = r).card : ℝ) / (GaussDisk.disk X).card -
      1 / (Fintype.card B : ℝ)| ≤ 1 / D := by
    obtain ⟨w, hw⟩ := joint_code_fiber p hp hcop b r
    have hf : ((GaussDisk.disk X).filter fun x =>
        (fun i : C => primeCode P (x+b) i) = r) = GaussDisk.coset X (∏ i, p i) w := by
      exact filter_congr (fun x _ => hw x)
    rw [hf, hcard]
    have h := disk_density (q := ∏ i, p i) hD hX X0 (prod_ne_zero_iff.mpr (fun i _ => hp i)) w
    rw [gnorm_prod] at h
    exact h
  have h := mean_fiber_bound (β := B) (GaussDisk.disk X)
    (fun x (i : C) => primeCode P (x+b) i.val) (1 / D) hd F hF
  rw [hcard, ← mul_div_assoc, mul_one] at h
  exact h
