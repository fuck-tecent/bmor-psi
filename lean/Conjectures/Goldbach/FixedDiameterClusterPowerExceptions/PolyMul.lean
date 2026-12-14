import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.PolyExpand
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.PolyPowerset

/-! Multiplication of a normalized sieve polynomial by a single-root
Ramanujan model. The empty support is separated before applying the bound
for the nonconstant coefficients. -/
namespace FixedCluster
open Finset

namespace ModelMul

variable {U s t v : Finset ℕ} {A : Finset ℤ} {b : ℤ} {D Z Y X : ℕ} {C ε δ : ℝ}

private theorem vanish {F : ℤ → ℝ} (hf : AtomSet s A 0 F) (n : ℤ) : F n = 0 := by
  obtain ⟨ι, u, c, _, _, hc, he⟩ := hf
  rw [he]
  apply sum_eq_zero
  intro i hi
  have h : |c i| ≤ 0 := (single_le_sum (f := fun j => |c j|)
    (fun j _ => abs_nonneg _) hi).trans hc
  rw [abs_nonpos_iff.mp h, zero_mul]

private theorem level (hu : ∀ p ∈ U, Nat.Prime p) (hs : s ⊆ U) (ht : t ⊆ U)
    (hv : v ⊆ U) (h : cost U s t v ≠ 0) :
    (∏ p ∈ v, p) ≤ (∏ p ∈ s, p)*(∏ p ∈ t, p) := by
  have hs' : s ∪ t ⊆ U := union_subset hs ht
  have h1 : (∏ p ∈ v, p) ≤ ∏ p ∈ s ∪ t, p :=
    prod_le_prod_of_subset_of_one_le₀ (cost_support hv h) (fun _ _ => Nat.zero_le _)
      (fun p hp _ => (hu p (hs' hp)).pos)
  have h2 : 0 < ∏ p ∈ s ∩ t, p := prod_pos fun p hp => (hu p (hs (mem_inter.mp hp).1)).pos
  exact (h1.trans (Nat.le_mul_of_pos_right _ h2)).trans_eq prod_union_inter

private theorem one_pair {F G : ℤ → ℝ}
    (hu : ∀ p ∈ U, Nat.Prime p) (hs : s ⊆ U) (ht : t ⊆ U) (hC : 0 ≤ C)
    (hsep : ∀ p ∈ U, ∀ a ∈ A, ¬ (p : ℤ) ∣ a-b)
    (hf : AtomSet s A (2 * C^s.card) F) (hg : AtomSet t {b} 1 G)
    (hz : Z < (∏ p ∈ s, p) → ∀ n, F n = 0)
    (hy : Y < (∏ p ∈ t, p) → ∀ n, G n = 0) :
    ∃ H : Finset ℕ → ℤ → ℝ,
      (∀ v ⊆ U, AtomSet v (insert b A) (2*price U C v (s,t)) (H v)) ∧
      (∀ v ⊆ U, Z*Y < (∏ p ∈ v, p) → ∀ n, H v n = 0) ∧
      ∀ n, F n * G n = ∑ v ∈ U.powerset, H v n := by
  by_cases h : Z < (∏ p ∈ s, p) ∨ Y < (∏ p ∈ t, p)
  · refine ⟨fun _ _ => 0, fun v _ => AtomSet.zero _ _ ?_, by simp, ?_⟩
    · exact mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hC _) (cost_nonneg _ _ _ _))
    · intro n
      rcases h with h|h
      · simp [hz h n]
      · simp [hy h n]
  obtain ⟨H, ha, hsum⟩ := expand hu hs ht hsep hf hg
  refine ⟨H, ?_, ?_, hsum⟩
  · intro v hv
    simpa only [price, mul_one, mul_assoc] using ha v hv
  · intro v hv hbig n
    have e : cost U s t v = 0 := by
      by_contra hn
      obtain ⟨h₁,h₂⟩ := not_or.mp h
      exact hbig.not_ge ((level hu hs ht hv hn).trans
        (Nat.mul_le_mul (not_lt.mp h₁) (not_lt.mp h₂)))
    have a := ha v hv
    rw [e, mul_zero] at a
    exact vanish a n

private theorem const_term (hc : corrEuler D X 1 C ≤ 1 + δ)
    (H : Finset ℕ × Finset ℕ → Finset ℕ → ℤ → ℝ)
    (ha : ∀ i ∈ slots ((Nat.primesLE X).filter (D < ·)),
      ∀ v ⊆ (Nat.primesLE X).filter (D < ·),
      AtomSet v A (2*price ((Nat.primesLE X).filter (D < ·)) C v i) (H i v))
    (h₀ : ∀ n, |(∑ v ∈ ((Nat.primesLE X).filter (D < ·)).powerset, H (∅,∅) v n)-1| ≤ ε)
    (n : ℤ) :
    |(∑ i ∈ slots ((Nat.primesLE X).filter (D < ·)), H i ∅ n)-1| ≤ ε + 2*δ := by
  let U := (Nat.primesLE X).filter (D < ·)
  let i₀ : Finset ℕ × Finset ℕ := (∅,∅)
  have hi : i₀ ∈ slots U := by simp [slots, i₀]
  have hmain : |H i₀ ∅ n-1| ≤ ε := by
    have hsum : (∑ v ∈ U.powerset, H i₀ v n) = H i₀ ∅ n := by
      apply sum_eq_single_of_mem ∅ (by simp)
      intro v hv hne
      have hzero : cost U ∅ ∅ v = 0 := by
        by_contra he
        exact hne (by simpa using cost_support (mem_powerset.mp hv) he)
      have a := ha i₀ hi v (mem_powerset.mp hv)
      have a' : AtomSet v A 0 (H i₀ v) := by
        unfold U at hzero
        simpa only [price, i₀, hzero, mul_zero] using a
      exact vanish a' n
    rw [← hsum]
    exact h₀ n
  have hprice : (∑ i ∈ (slots U).erase i₀, price U C ∅ i) ≤ δ := by
    have he : price U C ∅ i₀ + ∑ i ∈ (slots U).erase i₀, price U C ∅ i =
        corrEuler D X 1 C :=
      (add_sum_erase _ _ hi).trans (price_sum_empty C)
    have h1 : price U C ∅ i₀ = 1 := price_empty _ _
    linarith only [he, h1, hc]
  have htail : |∑ i ∈ (slots U).erase i₀, H i ∅ n| ≤ 2*δ := by
    apply (abs_sum_le_sum_abs _ _).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hprice (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum]
    apply sum_le_sum
    intro i h
    obtain ⟨c, hc', e⟩ :=
      AtomSet.empty_iff.mp (ha i (mem_of_mem_erase h) ∅ (empty_subset U))
    rw [e n]
    exact hc'
  change |(∑ i ∈ slots U, H i ∅ n)-1| ≤ _
  rw [← add_sum_erase _ _ hi, add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add hmain htail)

private theorem coefficient (hC : 0 ≤ C) (hd : δ ≤ 1)
    (hc : corrEuler D X 1 C ≤ 1 + δ)
    (hv : v ⊆ (Nat.primesLE X).filter (D < ·)) (hne : v.Nonempty) :
    (∑ i ∈ slots ((Nat.primesLE X).filter (D < ·)),
      2 * price ((Nat.primesLE X).filter (D < ·)) C v i) ≤ (4*(1+3*C))^v.card := by
  rw [← mul_sum, mul_pow]
  have hp : 4 ≤ (4:ℝ)^v.card := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (card_pos.mpr hne)
  have h2 : corrEuler D X 1 C ≤ 2 := by linarith
  have hp' := (price_bound hC hv).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  refine (mul_le_mul_of_nonneg_left hp' (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  calc
    _ = 4 * (1+3*C)^v.card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)

end ModelMul

open ModelMul

theorem Poly.mul_model {D Z Y : ℕ} {A : Finset ℤ} {b : ℤ} {C ε δ : ℝ} {f g : ℤ → ℝ}
    (hf : Poly D Z A C ε f) (hg : Poly D Y {b} 1 0 g)
    (hZ : 1 ≤ Z) (hY : 1 ≤ Y) (hC : 0 ≤ C) (he : ε ≤ 1) (hd : δ ≤ 1)
    (hsep : ∀ p : ℕ, p.Prime → D < p → ∀ a ∈ A, ¬ (p : ℤ) ∣ a-b)
    (hc : corrEuler D (Z*Y) 1 C ≤ 1 + δ) :
    Poly D (Z*Y) (insert b A) (4 * (1+3*C)) (ε + 2*δ) (fun n => f n * g n) := by
  let U := (Nat.primesLE (Z*Y)).filter (D < ·)
  have hu : ∀ p ∈ U, Nat.Prime p ∧ D < p :=
    fun _ hp => ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  obtain ⟨F, f₀, fa, fz, fs⟩ := hf.powerset hZ (Nat.le_mul_of_pos_right Z hY) hC
  obtain ⟨G, g₀, ga, gz, gs⟩ := hg.powerset hY (Nat.le_mul_of_pos_left Y hZ) (by norm_num)
  have hpair : ∀ i ∈ slots U, ∃ H : Finset ℕ → ℤ → ℝ,
      (∀ v ⊆ U, AtomSet v (insert b A) (2*price U C v i) (H v)) ∧
      (∀ v ⊆ U, Z*Y < (∏ p ∈ v, p) → ∀ n, H v n = 0) ∧
      ∀ n, F i.1 n * G i.2 n = ∑ v ∈ U.powerset, H v n := by
    intro i hi
    obtain ⟨hs, ht⟩ := mem_product.mp hi
    have hs' := mem_powerset.mp hs
    have ht' := mem_powerset.mp ht
    have hF : AtomSet i.1 A (2 * C^i.1.card) (F i.1) := by
      apply (fa i.1 hs').mono
      split_ifs with e
      · rw [e, card_empty, pow_zero]
        linarith
      · linarith [pow_nonneg hC i.1.card]
    have hG : AtomSet i.2 {b} 1 (G i.2) := by simpa using ga i.2 ht'
    exact one_pair (fun p hp => (hu p hp).1) hs' ht' hC
      (fun p hp => hsep p (hu p hp).1 (hu p hp).2) hF hG (fz i.1 hs') (gz i.2 ht')
  choose! H ha hz hsum using hpair
  let R := fun v n => ∑ i ∈ slots U, H i v n
  have hatom (v : Finset ℕ) (hv : v ⊆ U) :
      AtomSet v (insert b A) (∑ i ∈ slots U, 2 * price U C v i) (R v) :=
    AtomSet.sum (slots U) (f := fun i => H i v) (b := fun i => 2 * price U C v i)
      fun i hi => ha i hi v hv
  refine poly_of_powerset_nonempty (F := R) (by positivity) hu ?_ ?_ ?_ ?_
  · obtain ⟨c, _, e⟩ := AtomSet.empty_iff.mp (hatom ∅ (empty_subset U))
    refine ⟨c, ?_, e⟩
    rw [← e 0]
    apply const_term hc H ha _ 0
    intro n
    have h1 : G ∅ n = 1 := sub_eq_zero.mp (abs_nonpos_iff.mp (g₀ n))
    rw [← hsum (∅,∅) (by simp [slots])]
    simpa only [h1, mul_one] using f₀ n
  · exact fun v hv hne => (hatom _ hv).mono (coefficient hC hd hc hv hne)
  · exact fun v hv hlarge n => sum_eq_zero fun i hi => hz i hi v hv hlarge n
  · intro n
    dsimp only [R]
    rw [fs, gs, sum_comm (s := U.powerset)]
    calc
      _ = ∑ i ∈ slots U, F i.1 n * G i.2 n := by
        rw [sum_product, sum_mul]
        exact sum_congr rfl fun _ _ => mul_sum _ _ _
      _ = _ := sum_congr rfl fun i hi => hsum i hi n

end FixedCluster
