import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Counting
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Progressions
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Survivors

namespace IwaniecShift

open Finset Filter
open scoped BigOperators

private def base (N : ℕ) : Finset ℕ :=
  (Icc 2 N).filter fun p => p.Prime ∧ p % 8 = 3

private lemma primeMass_eq (N d : ℕ) : primeMass N d =
    ∑ p ∈ base N, if d ∣ (p-1)/2 then Real.log p else 0 := by
  classical
  rw [← sum_filter]
  unfold primeMass base
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [mem_filter]
  tauto

/-- A signed lower-sieve weight loses at most the absolute progression errors
when its divisor masses are replaced by their GRH main terms. -/
theorem weighted_lower_transfer (N z : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ d ∈ S, |w d| ≤ 1)
    (hminor : ∀ p : ℕ, p.Prime → 2 ≤ p → p ≤ N → p % 8 = 3 →
      (∑ d ∈ S, if d ∣ (p-1)/2 then w d else 0) ≤
        (if p ∈ survivors N z then (1:ℝ) else 0)) :
    (N:ℝ)/4 * (∑ d ∈ S, w d / d.totient) -
      ∑ d ∈ S, |primeMass N d - (N:ℝ)/(4*d.totient)| ≤ weighted (survivors N z) := by
  classical
  have hsub : survivors N z ⊆ base N := by
    intro p hp
    simp only [survivors, mem_filter] at hp
    exact mem_filter.mpr ⟨hp.1,hp.2.1,hp.2.2.1⟩
  have hterm (d : ℕ) (hd : d ∈ S) :
      (N:ℝ)/4 * (w d / d.totient) -
        |primeMass N d - (N:ℝ)/(4*d.totient)| ≤ w d * primeMass N d := by
    let err := primeMass N d - (N:ℝ)/(4*d.totient)
    have hb : -(w d * err) ≤ |err| := calc
      _ ≤ |w d * err| := neg_le_abs _
      _ = |w d| * |err| := abs_mul .. 
      _ ≤ |err| := mul_le_of_le_one_left (abs_nonneg _) (hw d hd)
    dsimp only [err] at hb
    rw [div_mul_eq_div_div] at hb ⊢
    ring_nf at hb ⊢
    linarith only [hb]
  have hex : (∑ d ∈ S, w d * primeMass N d) =
      ∑ p ∈ base N, (∑ d ∈ S, if d ∣ (p-1)/2 then w d else 0) * Real.log p := by
    simp_rw [primeMass_eq, mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro d hd
    split_ifs <;> simp
  rw [mul_sum, ← sum_sub_distrib]
  refine (sum_le_sum hterm).trans ?_
  rw [hex]
  calc
    _ ≤ ∑ p ∈ base N, ((if p ∈ survivors N z then (1 : ℝ) else 0) * Real.log p) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hI,hp',h8⟩ := mem_filter.mp hp
      obtain ⟨h2,hn⟩ := mem_Icc.mp hI
      exact mul_le_mul_of_nonneg_right (hminor p hp' h2 hn h8)
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega)))
    _ = weighted (survivors N z) := by simp [ite_mul, inter_eq_right.mpr hsub, weighted]

def affinePairs (N z k q : ℕ) : Finset ℕ := by
  classical
  exact (Icc (q+1) (N / (2*k*q))).filter fun r =>
    k*z^2 ≤ N/2 ∧ (∀ t ∈ k.primeFactors, t % 4 = 1) ∧
    q.Prime ∧ q % 4 = 3 ∧ r.Prime ∧ r % 4 = 3 ∧ (2*k*q*r+1).Prime

/-- The cofactor and the smaller prime index the affine prime pairs covering
every exceptional prime. -/
theorem exceptional_cover (N z : ℕ) (hbound : N/2 < z^4) :
    exceptions N z ⊆
      ((Icc 1 (N/2)).product (Icc z N)).biUnion (fun kq =>
        (affinePairs N z kq.1 kq.2).image fun r => 2*kq.1*kq.2*r+1) := by
  classical
  intro p hp
  simp only [exceptions, survivors, mem_filter, mem_Icc] at hp
  obtain ⟨⟨⟨_,hpN⟩,hpp,h8,hz⟩,hnrep⟩ := hp
  rcases sifted_cases hpN h8 hz hbound with h | ⟨k,q,r,hq,hr,hq3,hr3,hzq,hqr,hk,hp,hkz⟩
  · exact False.elim (hnrep h)
  have hk0 : 0 < k := by
    by_contra! he
    have := Nat.eq_zero_of_le_zero he
    subst k
    simp at hp
    omega
  have hqr1 : 1 ≤ q*r := Nat.succ_le_of_lt (Nat.mul_pos hq.pos hr.pos)
  have hkN : k ≤ N/2 := by
    have hh : k ≤ k*(q*r) := Nat.le_mul_of_pos_right _ hqr1
    have hprod : 2*(k*(q*r)) + 1 = p := by rw [hp]; ring
    omega
  have hd : 0 < 2*k*q := Nat.mul_pos (Nat.mul_pos (by decide) hk0) hq.pos
  have hrN : r ≤ N / (2*k*q) := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.mul_comm]
    omega
  have hqN : q ≤ N := hqr.le.trans (hrN.trans (Nat.div_le_self ..))
  apply mem_biUnion.mpr
  refine ⟨(k,q), mem_product.mpr ⟨mem_Icc.mpr ⟨hk0,hkN⟩,mem_Icc.mpr ⟨hzq,hqN⟩⟩, ?_⟩
  exact mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_Icc.mpr ⟨hqr,hrN⟩,hkz,hk,hq,hq3,hr,hr3,hp ▸ hpp⟩,hp.symm⟩

theorem exceptional_weight_le_pairs (N z : ℕ) (hN : 4 ≤ N) (hbound : N/2 < z^4) :
    weighted (exceptions N z) ≤
      (∑ kq ∈ (Icc 1 (N/2)).product (Icc z N), ((affinePairs N z kq.1 kq.2).card : ℝ)) *
        Real.log N := by
  classical
  have hl : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hcard := (card_le_card (exceptional_cover N z hbound)).trans (card_biUnion_le)
  have hle := hcard.trans (sum_le_sum fun kq _ => card_image_le)
  calc
    _ ≤ ∑ _p ∈ exceptions N z, Real.log N := by
      apply sum_le_sum
      intro p hp
      simp only [exceptions, survivors, mem_filter, mem_Icc] at hp
      apply Real.log_le_log
      · exact_mod_cast (show 0 < p from lt_of_lt_of_le (by decide : 0 < 2) hp.1.1.1)
      · exact_mod_cast hp.1.1.2
    _ = ((exceptions N z).card : ℝ) * Real.log N := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hl

end IwaniecShift
