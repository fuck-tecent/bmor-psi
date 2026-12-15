import Conjectures.OddPerfect.RedASoleHubAndWindow.RedACapture

/-! Count all rows once and the short rows again. Only valuations still
available after division by s can pay for these incidences. -/
namespace RedAMulti
open Finset RedAOneStep
open scoped Classical
noncomputable section
variable {j n r s m p q B : ℕ}

def lowRows (B m : ℕ) := m.primeFactors.filter fun q => m.factorization q ≤ B

/-- The part of the residual multiplicity coming from large final exponents. -/
def highLoad (B s m : ℕ) :=
  ∑ q ∈ m.primeFactors, if B < m.factorization q then (m/s).factorization q else 0

/-- Overruns on columns actually caught by a short edge inside m. -/
def capExcess (j B s m : ℕ) :=
  ∑ q ∈ caught j m, ((m/s).factorization q - B)

theorem residual_val (hd : s ∣ m) (q : ℕ) :
    (m/s).factorization q = m.factorization q - s.factorization q := by
  rw [Nat.factorization_div hd,Finsupp.tsub_apply]

theorem excess_le (hd : s ∣ m) (j B : ℕ) :
    capExcess j B s m ≤ highLoad B s m := by
  refine le_trans ?_ (sum_le_sum_of_subset (show caught j m ⊆ m.primeFactors from
    filter_subset _ _))
  refine sum_le_sum fun q _ => ?_
  rw [residual_val hd]
  split <;> omega

theorem low_count (d : Seed j n r s) (a : Completion n m)
    (hj : B < j) (budget : capBudget j n m) :
    (lowRows B m).card ≤ 1 + (B * ((caught j n).card + 1) + capExcess j B s m) := by
  have hsub : lowRows B m ⊆ m.primeFactors := filter_subset _ _
  have ht : caught j m ⊆ m.primeFactors := filter_subset _ _
  have h := ticket_bound d a hsub ht (fun _ hp _ hq hdiv =>
    row_capture (hsub hp) hq (lt_of_le_of_lt (mem_filter.mp hp).2 hj) hdiv)
  refine h.trans (Nat.add_le_add_left ?_ _)
  calc
    _ ≤ ∑ q ∈ caught j m, (B + ((m/s).factorization q - B)) :=
      sum_le_sum fun _ _ => by omega
    _ = B * (caught j m).card + capExcess j B s m := by
      rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm]
      rfl
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left B (caught_budget d.hn a budget)) _

theorem old_count (d : Seed j n r s) (a : Completion n m) (hB : 1 ≤ B) :
    s.primeFactors.card ≤
      1 + (B-1) * (lowRows B m).card + highLoad B s m := by
  have hs := s_dvd d a
  have hsub := Nat.primeFactors_mono hs a.pos.ne'
  have ht := ticket_bound d a (Subset.refl m.primeFactors) (Subset.refl m.primeFactors)
    (fun _ _ _ hq _ => hq)
  have old : s.primeFactors.card =
      ∑ q ∈ m.primeFactors, if q ∈ s.primeFactors then 1 else 0 := by
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub]
  have he : (∑ q ∈ m.primeFactors, (m/s).factorization q) + s.primeFactors.card ≤
      m.primeFactors.card + (B-1) * (lowRows B m).card + highLoad B s m := by
    rw [old,lowRows,card_filter,mul_sum,highLoad,
      show m.primeFactors.card = ∑ _ ∈ m.primeFactors, (1 : ℕ) by simp,
      ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    rw [residual_val hs]
    have hval : q ∈ s.primeFactors → 0 < s.factorization q := fun h =>
      (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd d.hs.ne'
        (Nat.dvd_of_mem_primeFactors h)
    by_cases ho : q ∈ s.primeFactors
    · have := hval ho
      rw [ite_eq_left ho]
      split_ifs <;> simp only [mul_one,mul_zero] <;> omega
    · rw [ite_eq_right ho]
      split_ifs <;> simp only [mul_one,mul_zero] <;> omega
  omega

/-- Main cut. Each captured overrun costs B-1 extra in the two counts. -/
theorem two_counts (d : Seed j n r s) (a : Completion n m)
    (hB : 1 ≤ B) (hj : B < j) (budget : capBudget j n m) :
    s.primeFactors.card ≤ B + B*(B-1)*((caught j n).card + 1) +
      highLoad B s m + (B-1)*capExcess j B s m := by
  have hs := old_count d a hB
  have hl := Nat.mul_le_mul_left (B-1) (low_count d a hj budget)
  have he : 1 + (B-1) = B := by omega
  calc
    _ ≤ 1 + (B-1)*(1+(B*((caught j n).card + 1)+capExcess j B s m)) +
        highLoad B s m := by omega
    _ = 1 + (B-1) + B*(B-1)*((caught j n).card + 1) +
        highLoad B s m + (B-1)*capExcess j B s m := by ring
    _ = _ := by rw [he]

theorem high_cost (d : Seed j n r s) (a : Completion n m)
    (hB : 1 ≤ B) (hj : B < j) (budget : capBudget j n m) :
    s.primeFactors.card ≤ B + B*(B-1)*((caught j n).card + 1) + B*highLoad B s m := by
  have h := two_counts d a hB hj budget
  have he := Nat.mul_le_mul_left (B-1) (excess_le (s_dvd d a) j B)
  have heq : highLoad B s m + (B-1)*highLoad B s m = B*highLoad B s m := by
    rw [← one_add_mul,show 1 + (B-1) = B by omega]
  omega

theorem high_witness (h : 0 < highLoad B s m) (hd : s ∣ m) :
    ∃ q ∈ m.primeFactors, B < m.factorization q ∧ s.factorization q < m.factorization q := by
  obtain ⟨q,hq,hne⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  refine ⟨q,hq,?_⟩
  rw [residual_val hd] at hne
  split at hne <;> omega

/-- In the thin case a high active column is either new or lifted
strictly beyond its exponent in the least square multiple. -/
theorem past_four (a : Completion n m) (thin : Thin s) (hd : s ∣ m)
    (h : 0 < highLoad 4 s m) :
    (∃ q ∈ freshSet s m, 6 ≤ m.factorization q) ∨
    ∃ q ∈ s.primeFactors, 6 ≤ m.factorization q ∧
      (sqCover s).factorization q < m.factorization q := by
  obtain ⟨q,hq,h4,hlt⟩ := high_witness h hd
  obtain ⟨k,hk⟩ := a.even q
  by_cases hs : q ∈ s.primeFactors
  · refine Or.inr ⟨q,hs,by omega,?_⟩
    rw [cover_val hs]
    by_cases ho : Odd (s.factorization q)
    · have := thin q hs ho
      omega
    obtain ⟨t,ht⟩ := Nat.not_odd_iff_even.mp ho
    omega
  · exact Or.inl ⟨q,mem_sdiff.mpr ⟨hq,hs⟩,by omega⟩

end
end RedAMulti

