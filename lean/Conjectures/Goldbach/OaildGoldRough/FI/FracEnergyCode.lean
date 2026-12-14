import Conjectures.Goldbach.OaildGoldRough.FI.FracEnergyDen

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/FracEnergyCode.lean, Apache-2.0. -/

/-!
# Counting admissible numerators

For fixed denominators, one numerator at a time is constrained modulo
the part of its denominator missing from the remaining common denominator.
The product of these moduli is exactly the least common multiple.
-/

open Finset
namespace FIGold.Fraction

variable {ι : Type*}

private theorem integral_sum (S : Finset ι) (d : ι → ℕ) (h : ι → ℤ)
    (hd : ∀ i ∈ S, 0 < d i) :
    ∃ z : ℤ, ((S.lcm d : ℕ) : ℚ) * (∑ i ∈ S, (h i : ℚ) / (d i : ℚ)) = z := by
  refine ⟨∑ i ∈ S, ((S.lcm d / d i : ℕ) : ℤ) * h i, ?_⟩
  rw [mul_sum]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  refine sum_congr rfl fun i hi => ?_
  have he : (((S.lcm d / d i : ℕ) : ℚ) * (d i : ℚ)) = ((S.lcm d : ℕ) : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel (dvd_lcm (f:=d) hi)
  have hp : (0:ℚ) < d i := by exact_mod_cast hd i hi
  rw [mul_div_assoc',div_eq_iff hp.ne',mul_right_comm,he]

private theorem congruence (S : Finset ι) (d : ι → ℕ) (h g : ι → ℤ)
    (hd : ∀ i ∈ S, 0 < d i) {j : ι} (hj : 0 < d j)
    (he : (h j : ℚ) / d j + ∑ i ∈ S, (h i : ℚ) / d i =
      (g j : ℚ) / d j + ∑ i ∈ S, (g i : ℚ) / d i) :
    h j ≡ g j [ZMOD ((d j / (d j).gcd (S.lcm d) : ℕ) : ℤ)] := by
  obtain ⟨x,hx⟩ := integral_sum S d h hd
  obtain ⟨y,hy⟩ := integral_sum S d g hd
  have hp : (0:ℚ) < d j := by exact_mod_cast hj
  have hh : ((g j : ℚ) - h j) / d j =
      (∑ i ∈ S, (h i : ℚ) / d i) - ∑ i ∈ S, (g i : ℚ) / d i := by
    rw [sub_div]
    linarith
  have he' : (g j - h j) * ((S.lcm d : ℕ) : ℤ) = (d j : ℤ) * (x-y) := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [← hx,← hy,← mul_sub,← hh]
    field_simp
  have hdv : (d j : ℤ) ∣ (g j - h j) * ((S.lcm d : ℕ) : ℤ) := ⟨x-y,he'⟩
  have hdv' : d j ∣ (g j - h j).natAbs * S.lcm d := by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdv
  rw [Int.modEq_iff_dvd,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  exact remove_gcd hj hdv'

private theorem equal_quotient {h g : ℤ} {B m : ℕ}
    (hc : h ≡ g [ZMOD (m:ℤ)]) (he : (h+B)/m = (g+B)/m) : h = g := by
  have hm : (h+B) % (m:ℤ) = (g+B) % (m:ℤ) := hc.add_right (B:ℤ)
  have hh := Int.ediv_mul_add_emod (h+B) m
  rw [he,hm,Int.ediv_mul_add_emod] at hh
  exact add_right_cancel hh.symm

theorem code_exists (S : Finset ι) (d : ι → ℕ) (B : ℕ) (hd : ∀ i ∈ S, 0 < d i) :
    ∃ M : ι → ℕ, (∀ i ∈ S, 0 < M i ∧ M i ≤ d i) ∧ (∏ i ∈ S, M i) = S.lcm d ∧
      ∀ h g : ι → ℤ, (∑ i ∈ S, (h i : ℚ) / d i) = (∑ i ∈ S, (g i : ℚ) / d i) →
       (∀ i ∈ S, (h i + B) / M i = (g i + B) / M i) → ∀ i ∈ S, h i = g i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,by simp⟩
  | @insert j S hj ih =>
    have hjp := hd j (mem_insert_self _ _)
    have hd' (i) (hi : i ∈ S) := hd i (mem_insert_of_mem hi)
    obtain ⟨M,hM,hL,hI⟩ := ih hd'
    let m := d j / (d j).gcd (S.lcm d)
    have hc := Nat.gcd_pos_of_pos_left (S.lcm d) hjp
    have ht : m * S.lcm d = (d j).lcm (S.lcm d) := by
      apply Nat.eq_of_mul_eq_mul_left hc
      rw [Nat.gcd_mul_lcm,← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hjp (Nat.gcd_dvd_left _ _)) hc
    refine ⟨Function.update M j m,?_,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hs
      · rw [Function.update_self]
        exact ⟨hm,Nat.div_le_self _ _⟩
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hs hj)]
        exact hM i hs
    · rw [prod_insert hj,Function.update_self,prod_update_of_notMem hj,hL,lcm_insert,
        lcm_eq_nat_lcm]
      exact ht
    · intro h g he hq
      rw [sum_insert hj,sum_insert hj] at he
      have hc' := hq j (mem_insert_self _ _)
      rw [Function.update_self] at hc'
      have hu := equal_quotient (congruence S d h g hd' hjp he) hc'
      rw [hu] at he
      have hr (i) (hi : i ∈ S) := hq i (mem_insert_of_mem hi)
      intro i hi
      rcases mem_insert.mp hi with rfl|hs
      · exact hu
      refine hI h g (add_left_cancel he) ?_ i hs
      intro z hz
      have hb := hr z hz
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hz hj)] at hb
      exact hb

end FIGold.Fraction
