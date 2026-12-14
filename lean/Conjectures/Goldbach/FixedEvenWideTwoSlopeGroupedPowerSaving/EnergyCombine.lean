import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.EnergyProject

/-! Averaging the bilinear moment estimate over the two energy families.
All inequalities are homogeneous and do not require a positive lower bound
for any energy or index-set cardinality. -/

open Finset
namespace Slope

private theorem avg_eighth {ι : Type} (I : Finset ι) (v : ι → ℝ) :
    (∑ i ∈ I, v i) ^ 8 ≤ (I.card : ℝ) ^ 7 * ∑ i ∈ I, v i ^ 8 := by
  have h₁ : (∑ i ∈ I, v i) ^ 2 ≤ (I.card : ℝ) * ∑ i ∈ I, v i ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have step (n : ℕ) : (∑ i ∈ I, v i ^ n) ^ 2 ≤
      (I.card : ℝ) * ∑ i ∈ I, v i ^ (n * 2) := by
    refine (sq_sum_le_card_mul_sum_sq (s := I) (f := fun i => v i ^ n)).trans_eq ?_
    congr 1
    exact sum_congr rfl fun i _ => (pow_mul (v i) n 2).symm
  have h₂ : (∑ i ∈ I, v i ^ 2) ^ 2 ≤ (I.card : ℝ) * ∑ i ∈ I, v i ^ 4 := step 2
  have h₃ : (∑ i ∈ I, v i ^ 4) ^ 2 ≤ (I.card : ℝ) * ∑ i ∈ I, v i ^ 8 := step 4
  rw [show 8 = 2 * 4 from rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h₁ 4).trans ?_
  rw [mul_pow, pow_mul (∑ i ∈ I, v i ^ 2) 2 2]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h₂ 2)
    (by positivity)).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ (by positivity))
    (by positivity)).trans_eq ?_
  ring

private theorem avg_sixteenth {ι : Type} (I : Finset ι) (v A B : ι → ℝ)
    (hA : ∀ i ∈ I, 0 ≤ A i) (hB : ∀ i ∈ I, 0 ≤ B i)
    (hv : ∀ i ∈ I, v i ^ 16 ≤ A i * B i) :
    (∑ i ∈ I, v i) ^ 16 ≤ (I.card : ℝ) ^ 14 * ((∑ i ∈ I, A i) * ∑ i ∈ I, B i) := by
  have hs : (∑ i ∈ I, v i ^ 8) ^ 2 ≤ (∑ i ∈ I, A i) * ∑ i ∈ I, B i := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul I hA hB fun i hi => ?_
    rw [← pow_mul]
    exact hv i hi
  rw [show 16 = 8 * 2 from rfl, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) (avg_eighth I v) 2).trans ?_
  rw [mul_pow, ← pow_mul]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

private theorem avg_size {X : ℝ} (hX : 1000000 ≤ X) (Y S : Finset ℕ)
    (hY : (Y.card : ℝ) ≤ 2 * X ^ 20000) (hS : (S.card : ℝ) ≤ 2 * X ^ 10080) :
    ((Y ×ˢ (S.sigma fun s => S.erase s)).card : ℝ) ≤ X ^ 40161 := by
  have h : 8 ≤ X := by linarith
  have hx : 0 ≤ X := by linarith
  have hc : (S.sigma fun s => S.erase s).card ≤ S.card * S.card := by
    rw [card_sigma]
    simpa only [smul_eq_mul] using
      sum_le_card_nsmul S (fun s => (S.erase s).card) S.card fun _ _ => card_erase_le
  rw [card_product, Nat.cast_mul]
  calc
    _ ≤ (Y.card : ℝ) * (S.card * (S.card : ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)
    _ ≤ (2 * X ^ 20000) * (2 * X ^ 10080 * (2 * X ^ 10080)) := by gcongr
    _ = 8 * X ^ (20000 + (10080 + 10080) : ℕ) := by
      rw [pow_add, pow_add]
      ring
    _ ≤ X * X ^ (20000 + (10080 + 10080) : ℕ) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = X ^ 40161 := by rw [← pow_succ']

theorem bilinear_avg {X : ℝ} (hX : 1000000 ≤ X)
    (Y S U : Finset ℕ) (c : ℕ → ℕ → ℤ)
    (hY : (Y.card:ℝ) ≤ 2*X^20000) (hS : (S.card:ℝ) ≤ 2*X^10080)
    (h2 : (∑ y ∈ Y, ∑ s ∈ S, ∑ r ∈ S.erase s, hits 2 U y (c s r)) ≤ X^63857)
    (h4 : (∑ y ∈ Y, ∑ s ∈ S, ∑ r ∈ S.erase s, hits 4 S (y*s*r) 1) ≤ X^80647)
    (v : ℕ → ℕ → ℕ → ℂ)
    (hv : ∀ y ∈ Y, ∀ s ∈ S, ∀ r ∈ S.erase s,
      ‖v y s r‖^16 ≤ X^260879 * hits 2 U y (c s r) * hits 4 S (y*s*r) 1) :
    (∑ y ∈ Y, ∑ s ∈ S, ∑ r ∈ S.erase s, ‖v y s r‖) ≤ X^60480 := by
  have hx : 1 ≤ X := by linarith
  have hx₀ : 0 ≤ X := zero_le_one.trans hx
  have h := avg_sixteenth (Y ×ˢ (S.sigma fun s => S.erase s))
    (fun i => ‖v i.1 i.2.1 i.2.2‖)
    (fun i => X ^ 260879 * hits 2 U i.1 (c i.2.1 i.2.2))
    (fun i => hits 4 S (i.1 * i.2.1 * i.2.2) 1)
    (fun _ _ => mul_nonneg (by positivity) (hits_nonneg _ _ _ _))
    (fun _ _ => hits_nonneg _ _ _ _) (by
      intro i hi
      obtain ⟨hy, hsr⟩ := mem_product.mp hi
      obtain ⟨hs, hr⟩ := mem_sigma.mp hsr
      exact hv _ hy _ hs _ hr)
  rw [← mul_sum] at h
  simp only [sum_product, sum_sigma] at h
  have h20 : 0 ≤ ∑ y ∈ Y, ∑ s ∈ S, ∑ r ∈ S.erase s, hits 2 U y (c s r) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hits_nonneg _ _ _ _
  have h40 : 0 ≤ ∑ y ∈ Y, ∑ s ∈ S, ∑ r ∈ S.erase s, hits 4 S (y*s*r) 1 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hits_nonneg _ _ _ _
  have hcard := avg_size hX Y S hY hS
  apply le_of_pow_le_pow_left₀ (n := 16) (by decide) (by positivity)
  refine h.trans ?_
  calc
    _ ≤ (X ^ 40161) ^ 14 * (X ^ 260879 * X ^ 63857 * X ^ 80647) := by gcongr
    _ ≤ (X ^ 60480) ^ 16 := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ hx (by decide)

end Slope
