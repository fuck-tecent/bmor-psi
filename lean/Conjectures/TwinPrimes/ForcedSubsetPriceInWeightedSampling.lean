import Mathlib

namespace TwPrice
open Finset

/-- Delete one marked member, retaining its weight and an arbitrary extra factor. -/
theorem exchange {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    (s : Finset ι) (w g : ι → R) (k : ℕ) :
    (∑ A ∈ s.powersetCard (k+1), (∏ i ∈ A, w i) * ∑ i ∈ A, g i) =
      ∑ A ∈ s.powersetCard k, (∏ i ∈ A, w i) * ∑ i ∈ s \ A, w i * g i := by
  simp only [mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.1.erase p.2, p.2⟩)
    (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A, i⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
    exact ⟨⟨(erase_subset _ _).trans h.1.1, by
      rw [card_erase_of_mem h.2, h.1.2, Nat.add_sub_cancel]⟩,
      h.1.1 h.2, notMem_erase _ _⟩
  · rintro ⟨A, i⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
    exact ⟨⟨insert_subset h.2.1 h.1.1, by
      rw [card_insert_of_notMem h.2.2, h.1.2]⟩, mem_insert_self _ _⟩
  · rintro ⟨A, i⟩ h
    simp only [mem_sigma] at h
    simp only [insert_erase h.2]
  · rintro ⟨A, i⟩ h
    simp only [mem_sigma, mem_sdiff] at h
    simp only [erase_insert h.2.2]
  · rintro ⟨A, i⟩ h
    simp only
    rw [← mul_assoc, prod_erase_mul A w (mem_sigma.mp h).2]

theorem recurrence {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * (∑ A ∈ s.powersetCard (k+1), ∏ i ∈ A, w i) =
      ∑ A ∈ s.powersetCard k, (∏ i ∈ A, w i) * ∑ i ∈ s \ A, w i := by
  have h := exchange s w (fun _ => 1) k
  simp only [mul_one] at h
  rw [← h, mul_sum]
  refine sum_congr rfl fun A ha => ?_
  rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp ha).2, Nat.cast_add, Nat.cast_one,
    mul_one, mul_comm]

end TwPrice

private theorem priceCollision : (by
  classical
  exact
    ∀ (n : ℕ) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
      let S := ∑ i, w i
      let sets := fun k : ℕ => (Finset.univ : Finset (Fin n)).powersetCard k
      let mass := fun k : ℕ => ∑ A ∈ sets k, ∏ i ∈ A, w i

      ∀ k : ℕ,
        0 ≤ S^k - (k.factorial:ℝ) * mass k ∧
        S^k - (k.factorial:ℝ) * mass k ≤ (Nat.choose k 2:ℝ) * (∑ i, (w i)^2) * S^(k-2)) := by
  classical
  intro n w hw S sets mass
  let Q := ∑ i, (w i)^2
  let D (k : ℕ) := S^k - (k.factorial:ℝ) * mass k
  let cost (k : ℕ) := ∑ A ∈ sets k, (∏ i ∈ A, w i) * ∑ i ∈ A, w i
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => hw i)
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hcost (k : ℕ) : 0 ≤ cost k := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => hw i) (Finset.sum_nonneg fun i _ => hw i)
  have split (k : ℕ) : ((k:ℝ)+1) * mass (k+1) + cost k = mass k * S := by
    unfold cost mass sets
    rw [TwPrice.recurrence, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← mul_add, Finset.sum_sdiff (Finset.subset_univ A)]
  have step (k : ℕ) : D (k+1) = D k * S + (k.factorial:ℝ) * cost k := by
    unfold D
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    linear_combination -(k.factorial:ℝ) * split k
  have hpos (k : ℕ) : 0 ≤ D k := by
    induction k with
    | zero => simp [D, mass, sets]
    | succ k ih =>
      rw [step]
      exact add_nonneg (mul_nonneg ih hS) (mul_nonneg (Nat.cast_nonneg _) (hcost k))
  have diag (k : ℕ) : cost (k+1) ≤ mass k * Q := by
    unfold cost mass sets
    rw [TwPrice.exchange, Finset.sum_mul]
    refine Finset.sum_le_sum fun A _ => ?_
    simp only [← sq]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg (fun i => sq_nonneg (w i)))
      (Finset.prod_nonneg fun i _ => hw i)
  intro k
  refine ⟨hpos k, ?_⟩
  change D k ≤ (Nat.choose k 2:ℝ) * Q * S^(k-2)
  induction k with
  | zero => simp [D, mass, sets]
  | succ k ih =>
    cases k with
    | zero => simp [D, mass, sets, S, Finset.powersetCard_one, Finset.sum_map]
    | succ k =>
      have h₁ : D (k+1) * S ≤ (Nat.choose (k+1) 2:ℝ) * Q * S^k := by
        cases k with
        | zero => simp [D, mass, sets, S, Finset.powersetCard_one, Finset.sum_map]
        | succ k =>
          rw [pow_succ, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right ih hS
      have h₂ : ((k+1).factorial:ℝ) * cost (k+1) ≤ ((k:ℝ)+1) * Q * S^k := by
        calc
          _ ≤ ((k+1).factorial:ℝ) * (mass k * Q) :=
            mul_le_mul_of_nonneg_left (diag k) (Nat.cast_nonneg _)
          _ = ((k:ℝ)+1) * Q * ((k.factorial:ℝ) * mass k) := by
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (sub_nonneg.mp (hpos k))
            (mul_nonneg (by positivity) hQ)
      rw [step, Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, Nat.cast_add,
        Nat.cast_one, show k + 1 + 1 - 2 = k by omega, show Nat.succ 1 = 2 by rfl]
      linarith only [h₁, h₂]

namespace TwForce

open Finset

/-- Removing the prescribed subset injects the allowed sets into all sets
of the remaining size. The omitted terms have nonnegative weights. -/
theorem erase_bound {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (k : ℕ) (J : Finset (Fin n)) :
    (∑ A ∈ (univ.powersetCard k).filter (fun A => J ⊆ A), ∏ i ∈ A, w i) ≤
      (∏ i ∈ J, w i) * ∑ A ∈ univ.powersetCard (k-J.card), ∏ i ∈ A, w i := by
  rw [mul_sum]
  refine sum_le_sum_of_injOn (fun A => A \ J) ?_ ?_ ?_ ?_
  · exact (superset_injOn_sdiff J).mono fun _ h => (mem_filter.mp h).2
  · intro B hB
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    obtain ⟨hk, hJ⟩ := mem_filter.mp hA
    exact mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_sdiff_of_subset hJ, (mem_powersetCard.mp hk).2]⟩
  · intro A hA
    rw [mul_comm, prod_sdiff (mem_filter.mp hA).2]
  · intro A _ _
    exact mul_nonneg (prod_nonneg fun i _ => hw i) (prod_nonneg fun i _ => hw i)

end TwForce

theorem Conjectures.TwinPrimes.ForcedSubsetPriceInWeightedSampling : (by
  classical
  exact
    ∀ (n : ℕ) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
      let S := ∑ i, w i
      let sets := fun k : ℕ => (Finset.univ : Finset (Fin n)).powersetCard k
      let mass := fun k : ℕ => ∑ A ∈ sets k, ∏ i ∈ A, w i

      ∀ (k : ℕ) (J : Finset (Fin n)), J.card ≤ k → 0 < S →
        2 * (Nat.choose k 2:ℝ) * (∑ i, (w i)^2) * S^(k-2) ≤ S^k →
        0 < mass k ∧
        (∑ A ∈ (sets k).filter (fun A => J ⊆ A), ∏ i ∈ A, w i) / mass k ≤
          2 * ((k:ℝ)/S)^J.card * ∏ i ∈ J, w i) := by
  classical
  intro n w hw S sets mass k J hj hS hsmall
  have hb : ∀ t : ℕ, 0 ≤ S^t - (t.factorial:ℝ) * mass t ∧
      S^t - (t.factorial:ℝ) * mass t ≤ (Nat.choose t 2:ℝ) * (∑ i, (w i)^2) * S^(t-2) :=
    priceCollision n w hw
  have hlow : S^k ≤ 2 * ((k.factorial:ℝ) * mass k) := by
    linarith only [hsmall, (hb k).2]
  have hfac : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hm : 0 < mass k := by
    by_contra! hn
    have h := mul_nonpos_of_nonneg_of_nonpos hfac.le hn
    linarith only [hlow, h, pow_pos hS k]
  let j := J.card
  have heq : (((k-j).factorial:ℝ) * k.descFactorial j) = k.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hj
  have hdesc : (k.descFactorial j:ℝ) ≤ (k:ℝ)^j := by
    exact_mod_cast Nat.descFactorial_le_pow k j
  have hs : mass (k-j) * S^j ≤ 2 * (k:ℝ)^j * mass k := by
    apply (mul_le_mul_iff_right₀ hfac).mp
    calc
      _ = (((k-j).factorial:ℝ) * mass (k-j)) * S^j * (k.descFactorial j:ℝ) := by
        rw [← heq]
        ring
      _ ≤ S^(k-j) * S^j * (k.descFactorial j:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (sub_nonneg.mp (hb (k-j)).1) (pow_pos hS j).le) (Nat.cast_nonneg _)
      _ = S^k * (k.descFactorial j:ℝ) := by rw [← pow_add, Nat.sub_add_cancel hj]
      _ ≤ S^k * (k:ℝ)^j := mul_le_mul_of_nonneg_left hdesc (pow_pos hS k).le
      _ ≤ (2 * ((k.factorial:ℝ) * mass k)) * (k:ℝ)^j :=
        mul_le_mul_of_nonneg_right hlow (by positivity)
      _ = _ := by ring
  refine ⟨hm, (div_le_iff₀ hm).mpr ((TwForce.erase_bound w hw k J).trans ?_)⟩
  have hprod := Finset.prod_nonneg (s := J) (fun i _ => hw i)
  rw [div_pow]
  apply (mul_le_mul_iff_left₀ (pow_pos hS J.card)).mp
  calc
    _ = (∏ i ∈ J, w i) * (mass (k-j) * S^j) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hs hprod
    _ = _ := by
      change _ = 2 * ((k:ℝ)^j / S^j) * (∏ i ∈ J, w i) * mass k * S^j
      field_simp
