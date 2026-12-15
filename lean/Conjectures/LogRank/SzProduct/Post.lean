import Conjectures.LogRank.SzProduct.PostKL
import Conjectures.LogRank.SzProduct.PostBasis

/- Monochromatic recovery after (47) of Song–Zhang, Lemma 3.11. -/
namespace SZC.Post
open Finset

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

lemma averaged {d : ℕ} {p : X → ℝ} (hd : 0 < d) (hp : Law p)
    (G : Finset X) (w : Z → ℝ) (e : Z → X → ℝ)
    (he : ∀ i ∈ G, (∑ z, w z * e z i) ≤ ((d:ℝ)+1)/(16*(d:ℝ))^2) :
    128 * (d:ℝ) * (∑ z, w z * ∑ i ∈ G, p i * e z i) ≤ 1 := by
  have hG : ∑ i ∈ G, p i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ G) (fun i _ _ => hp.1 i)).trans_eq hp.2
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hsum : (∑ z, w z * ∑ i ∈ G, p i * e z i) ≤ ((d:ℝ)+1)/(16*(d:ℝ))^2 := by
    calc
      _ = ∑ i ∈ G, p i * ∑ z, w z * e z i := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ ≤ ∑ i ∈ G, p i * (((d:ℝ)+1)/(16*(d:ℝ))^2) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (he i hi) (hp.1 i)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left (by positivity) hG
  refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 128 * (d:ℝ))).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (α := ℝ) d)]

lemma mass_loss (I : ℝ) :
    Real.exp (-(4*I+7)) ≤ 1/8 * Real.exp (-(4*(I+1))) := by
  have h : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
  have h3 : (8:ℝ) ≤ Real.exp 3 := by
    rw [show (3:ℝ) = 1+1+1 by norm_num, Real.exp_add, Real.exp_add]
    have h' := mul_le_mul h h (by norm_num) (Real.exp_pos _).le
    calc
      (8:ℝ) = 2*2*2 := by norm_num
      _ ≤ _ := mul_le_mul h' h (by norm_num) (by positivity)
  rw [show -(4*I+7) = -(3:ℝ) + -(4*(I+1)) by ring, Real.exp_add, Real.exp_neg]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) h3

theorem recover (S : Matrix X Y ℝ) (d : ℕ) (p : X → ℝ) (q : Y → ℝ)
    (w : Z → ℝ) (ρ : Z → Y → ℝ) (b : Z → X → ℝ) (G : Finset X) (I : ℝ)
    (hs : ∀ i j, S i j ^ 2 = 1) (hd : 0 < d) (hr : S.rank ≤ d)
    (hp : Law p) (hq : Full q) (hw : Law w) (hρ : ∀ z, Law (ρ z))
    (hG : 1/2 ≤ ∑ i ∈ G, p i) (hI : ∑ z, w z * KL (ρ z) q ≤ I)
    (he : ∀ i ∈ G, (∑ z, w z * ∑ j, ρ z j * (S i j - b z i)^2) ≤
      ((d:ℝ)+1)/(16*(d:ℝ))^2) :
    HasRect S p q (Real.exp (-(4*I+7))) := by
  let e (z : Z) (i : X) := ∑ j, ρ z j * (S i j - b z i)^2
  let R (z : Z) := ∑ i ∈ G, p i * e z i
  have hr0 (z : Z) : 0 ≤ R z :=
    sum_nonneg fun i _ => mul_nonneg (hp.1 i)
      (sum_nonneg fun j _ => mul_nonneg ((hρ z).1 j) (sq_nonneg _))
  obtain ⟨hI0,z,hkl,herr⟩ := select hq hw hρ (Nat.cast_nonneg d) hI hr0 (averaged hd hp G w e he)
  obtain ⟨A,B,hA,hB,hmono⟩ := clean hs hd hr hp (hρ z) G (b z) hG herr
  have hqB := event_mass (hρ z) hq B hB (I+1) (by linarith) hkl
  exact ⟨A,B,(mass_loss I).trans (mul_le_mul hA hqB (Real.exp_pos _).le
    (sum_nonneg fun i _ => hp.1 i)),hmono⟩

end SZC.Post
