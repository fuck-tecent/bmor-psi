import Conjectures.Goldbach.TernaryPrimeVertexFootprintDispersion.Defs
import Conjectures.Goldbach.TernaryPrimeVertexFootprintDispersion.SourceFourierDiscrepancy

open scoped BigOperators

noncomputable section

namespace TernaryFootprint

def oddFactors (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

def oddPrimesTo (T : ℕ) : Finset ℕ := (Finset.Icc 3 T).filter Nat.Prime

lemma oddFactors_nonneg (n : ℕ) : 0 ≤ oddFactors n := by
  apply Finset.prod_nonneg
  intro p hp
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (show 3 ≤ p by have := (Finset.mem_filter.mp hp).2; omega)
  exact div_nonneg (by linarith) (by linarith)

lemma twin_nonneg (p : ℕ) : 0 ≤ twin p := by
  unfold twin
  split_ifs with hp
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have hd : 1 ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hi : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 :=
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hd).trans_eq (by norm_num)
    linarith
  · norm_num

lemma twin_le_one (p : ℕ) : twin p ≤ 1 := by
  unfold twin
  split_ifs with hp
  · have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    linarith
  · rfl

lemma partial_twin_nonneg (T : ℕ) : 0 ≤ ∏ p ∈ Finset.range (T + 1), twin p :=
  Finset.prod_nonneg fun p _ => twin_nonneg p

lemma partial_twin_le_one (T : ℕ) : (∏ p ∈ Finset.range (T + 1), twin p) ≤ 1 := by
  calc
    (∏ p ∈ Finset.range (T + 1), twin p) ≤ ∏ _p ∈ Finset.range (T + 1), (1 : ℝ) :=
      Finset.prod_le_prod₀ (fun p _ => twin_nonneg p) (fun p _ => twin_le_one p)
    _ = 1 := by simp

lemma total_twin_nonneg : 0 ≤ ∏' p : ℕ, twin p := tprod_nonneg twin_nonneg

lemma partial_twin_error (T : ℕ) (hT : 2 ≤ T) :
    0 ≤ (∏ p ∈ Finset.range (T + 1), twin p) - (∏' p : ℕ, twin p) ∧
    (∏ p ∈ Finset.range (T + 1), twin p) - (∏' p : ℕ, twin p) ≤ 2 / (T : ℝ) := by
  simpa only [KcDeviation.twinFactor, KcDeviation.twinConst, twin] using
    KcDeviation.footprint_finite_prod_sub_tprod_twin T hT

lemma total_twin_le_one : (∏' p : ℕ, twin p) ≤ 1 := by
  have h := (partial_twin_error 2 (by omega)).1
  linarith [partial_twin_le_one 2]

lemma series_nonneg (n : ℕ) : 0 ≤ series n := by
  change 0 ≤ 2 * (∏' p : ℕ, twin p) * oddFactors n
  exact mul_nonneg (mul_nonneg (by norm_num) total_twin_nonneg) (oddFactors_nonneg n)

lemma series_le_oddFactors (n : ℕ) : series n ≤ 2 * oddFactors n := by
  change 2 * (∏' p : ℕ, twin p) * oddFactors n ≤ 2 * oddFactors n
  nlinarith only [total_twin_le_one,
    mul_le_mul_of_nonneg_right total_twin_le_one (oddFactors_nonneg n)]

lemma oddFactors_rpow_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → oddFactors n ≤ C * (n : ℝ) ^ ε := by
  simpa only [oddFactors] using KcDeviation.footprint_odd_prime_factor_prod_le hε

lemma W_card_le (X S : ℕ) : (W X S).card ≤ X := by
  have h := Finset.card_le_card (show W X S ⊆ Finset.Ioc X (2 * X) from Finset.filter_subset _ _)
  rw [Nat.card_Ioc] at h
  omega

lemma W_card_real_le (X S : ℕ) : ((W X S).card : ℝ) ≤ (X : ℝ) := by
  exact_mod_cast W_card_le X S

lemma P_card_le (H : ℕ) : (P H).card ≤ H := by
  have h := Finset.card_le_card (show P H ⊆ Finset.Ioc H (2 * H) from Finset.filter_subset _ _)
  rw [Nat.card_Ioc] at h
  omega

lemma odd_twin_product (T : ℕ) :
    (∏ p ∈ oddPrimesTo T, (1 - 1 / ((p : ℝ) - 1) ^ 2)) =
      ∏ p ∈ Finset.range (T + 1), twin p := by
  have hsub : oddPrimesTo T ⊆ Finset.range (T + 1) := by
    intro p hp
    exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2; omega)
  calc
    (∏ p ∈ oddPrimesTo T, (1 - 1 / ((p : ℝ) - 1) ^ 2)) =
        ∏ p ∈ oddPrimesTo T, twin p := by
      apply Finset.prod_congr rfl
      intro p hp
      have hm := Finset.mem_filter.mp hp
      exact (if_pos ⟨hm.2, by have := (Finset.mem_Icc.mp hm.1).1; omega⟩).symm
    _ = ∏ p ∈ Finset.range (T + 1), twin p := by
      apply Finset.prod_subset hsub
      intro p hp hnot
      unfold twin
      rw [if_neg]
      intro h
      apply hnot
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,
        by have := Finset.mem_range.mp hp; omega⟩, h.1⟩

lemma odd_correction_product (T S : ℕ) (hS : 0 < S) (hST : S ≤ T) :
    (∏ p ∈ oddPrimesTo T, if p ∣ S then 1 + 1 / ((p : ℝ) - 2) else 1) = oddFactors S := by
  have hset : (oddPrimesTo T).filter (fun p => p ∣ S) =
      S.primeFactors.filter (fun p => 2 < p) := by
    ext p
    simp only [Finset.mem_filter, oddPrimesTo, Finset.mem_Icc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨⟨hp3, hpT⟩, hp⟩, hd⟩
      exact ⟨⟨hp, hd, hS.ne'⟩, by omega⟩
    · rintro ⟨⟨hp, hd, hn⟩, hp2⟩
      exact ⟨⟨⟨by omega, (Nat.le_of_dvd hS hd).trans hST⟩, hp⟩, hd⟩
  rw [← Finset.prod_filter, hset]
  unfold oddFactors
  apply Finset.prod_congr rfl
  intro p hp
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (show 3 ≤ p by have := (Finset.mem_filter.mp hp).2; omega)
  field_simp [show (p : ℝ) - 2 ≠ 0 by linarith] <;> ring

lemma K_factorization (X S : ℕ) (hS : 0 < S) (hS4 : S ≤ 4 * X) :
    K X S = 2 * ((W X S).card : ℝ) *
      (∏ p ∈ Finset.range (4 * X + 1), twin p) * oddFactors S := by
  unfold K
  change 2 * ((W X S).card : ℝ) *
    (∏ p ∈ oddPrimesTo (4 * X),
      (1 - 1 / ((p : ℝ) - 1) ^ 2) *
        (if p ∣ S then 1 + 1 / ((p : ℝ) - 2) else 1)) = _
  rw [Finset.prod_mul_distrib, odd_twin_product,
    odd_correction_product (4 * X) S hS hS4]
  ring

lemma K_nonneg (X S : ℕ) (hS : 0 < S) (hS4 : S ≤ 4 * X) : 0 ≤ K X S := by
  rw [K_factorization X S hS hS4]
  exact mul_nonneg (mul_nonneg (by positivity) (partial_twin_nonneg _)) (oddFactors_nonneg S)

lemma K_le_oddFactors (X S : ℕ) (hS : 0 < S) (hS4 : S ≤ 4 * X) :
    K X S ≤ 2 * (X : ℝ) * oddFactors S := by
  rw [K_factorization X S hS hS4]
  have hc := W_card_real_le X S
  have hp := partial_twin_le_one (4 * X)
  have hw : 0 ≤ ((W X S).card : ℝ) := by positivity
  calc
    2 * ((W X S).card : ℝ) * (∏ p ∈ Finset.range (4 * X + 1), twin p) * oddFactors S ≤
        2 * ((W X S).card : ℝ) * 1 * oddFactors S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (oddFactors_nonneg S)
    _ ≤ 2 * (X : ℝ) * oddFactors S := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2)) (oddFactors_nonneg S)

lemma K_series_error (X S : ℕ) (hX : 1 ≤ X) (hS : 0 < S) (hS4 : S ≤ 4 * X) :
    |K X S - ((W X S).card : ℝ) * series S| ≤ oddFactors S := by
  have h := partial_twin_error (4 * X) (by omega)
  have hx : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hi : K X S - ((W X S).card : ℝ) * series S =
      2 * ((W X S).card : ℝ) *
        ((∏ p ∈ Finset.range (4 * X + 1), twin p) - (∏' p : ℕ, twin p)) * oddFactors S := by
    rw [K_factorization X S hS hS4]
    change _ - ((W X S).card : ℝ) * (2 * (∏' p : ℕ, twin p) * oddFactors S) = _
    ring
  have hdiff := h.1
  have hwhole : 0 ≤ 2 * ((W X S).card : ℝ) *
      ((∏ p ∈ Finset.range (4 * X + 1), twin p) - (∏' p : ℕ, twin p)) * oddFactors S :=
    mul_nonneg (mul_nonneg (by positivity) hdiff) (oddFactors_nonneg S)
  rw [hi, abs_of_nonneg hwhole]
  calc
    2 * ((W X S).card : ℝ) *
        ((∏ p ∈ Finset.range (4 * X + 1), twin p) - (∏' p : ℕ, twin p)) * oddFactors S ≤
        2 * (X : ℝ) *
        ((∏ p ∈ Finset.range (4 * X + 1), twin p) - (∏' p : ℕ, twin p)) * oddFactors S :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (W_card_real_le X S)
          (by norm_num : (0 : ℝ) ≤ 2)) h.1) (oddFactors_nonneg S)
    _ ≤ 2 * (X : ℝ) * (2 / ((4 * X : ℕ) : ℝ)) * oddFactors S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.2 (by positivity)) (oddFactors_nonneg S)
    _ = oddFactors S := by push_cast; field_simp [ne_of_gt hx] <;> ring

lemma R_bounds (X S : ℕ) (hX : 1 ≤ X) :
    0 ≤ R X S ∧ R X S ≤ (X : ℝ) * Real.log (3 * (X : ℝ)) ^ 2 := by
  let s := (W X S).filter (fun a => a.Prime ∧ (S - a).Prime)
  let L : ℝ := Real.log (3 * (X : ℝ))
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * X by omega))
  have hterm : ∀ a ∈ s, 0 ≤ Real.log (a : ℝ) * Real.log ((S - a : ℕ) : ℝ) ∧
      Real.log (a : ℝ) * Real.log ((S - a : ℕ) : ℝ) ≤ L ^ 2 := by
    intro a ha
    have hw : a ∈ W X S := (Finset.mem_filter.mp ha).1
    have hmem := Finset.mem_filter.mp hw
    have haX := Finset.mem_Ioc.mp hmem.1
    have hbX := hmem.2
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
    have hb1 : (1 : ℝ) ≤ ((S - a : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ S - a by omega)
    have haL : Real.log (a : ℝ) ≤ L := Real.log_le_log (by positivity)
      (by exact_mod_cast (show a ≤ 3 * X by omega))
    have hbL : Real.log ((S - a : ℕ) : ℝ) ≤ L := Real.log_le_log (by positivity)
      (by exact_mod_cast (show S - a ≤ 3 * X by omega))
    exact ⟨mul_nonneg (Real.log_nonneg ha1) (Real.log_nonneg hb1),
      (by simpa only [pow_two] using mul_le_mul haL hbL (Real.log_nonneg hb1) hL)⟩
  constructor
  · exact Finset.sum_nonneg (fun a ha => (hterm a ha).1)
  · calc
      R X S ≤ ∑ _a ∈ s, L ^ 2 := Finset.sum_le_sum (fun a ha => (hterm a ha).2)
      _ = (s.card : ℝ) * L ^ 2 := by simp
      _ ≤ (X : ℝ) * L ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg L)
        exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (W_card_le X S)

end TernaryFootprint
