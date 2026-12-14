import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Sieve034

-- Fixed-residue adaptation of HighRows.
namespace DistributionSieve.High

open Finset TwinSwitch.ETwo
open scoped Classical

noncomputable section

def exactMain (q t m i : ℕ) : ℝ :=
  if (m*i).Coprime (q*t) then (1:ℝ)/((q*t).totient:ℝ) else 0

def rowMain (q t m i : ℕ) : ℝ :=
  if m.Coprime q ∧ i.Coprime q ∧ i.Coprime t then
    (1:ℝ)/((q.totient:ℝ)*t) else 0

def rowKernel (q t m i : ℕ) : ℝ :=
  (if q*t ∣ m*i+2 then 1 else 0) - rowMain q t m i

theorem aux_pos {E e : ℕ} (he : e ∈ aux E) : 0 < e := by
  unfold aux at he
  split_ifs at he with h
  · rw [mem_singleton.mp he]
    decide
  · exact (mem_filter.mp he).2.pos

private theorem sum_rows {N e : ℕ} (he : 0<e) (g : ℕ → ℂ) :
    (∑ v ∈ range e, ∑ i ∈ row N e v, g i) =
      ∑ i ∈ (Ioc N (2*N)).filter (fun i => i.Coprime e), g i := by
  let I := (Ioc N (2*N)).filter (fun i => i.Coprime e)
  have hEq (v : ℕ) : row N e v = I.filter (fun i => i % e = v) := by
    simp [row,I,filter_filter]
  simp_rw [hEq]
  exact sum_fiberwise_of_maps_to
    (fun i (_hi : i ∈ I) => mem_range.mpr (Nat.mod_lt i he)) g

theorem sum_count_rows {N e q m : ℕ} {T : Finset ℕ} {β : ℕ → ℂ} {F : ℕ → ℝ}
    (he : 0<e) :
    (∑ v ∈ range e, count N T β F e q v m) =
      ∑ i ∈ (Ioc N (2*N)).filter (fun i => i.Coprime e), ∑ t ∈ inner T e,
        (F i:ℂ)*β t*(if q*t ∣ m*i+2 then 1 else 0) := by
  unfold count
  rw [sum_rows he]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro t _
  split_ifs <;> simp

theorem sum_center_rows {N e q m : ℕ} {T : Finset ℕ} {β : ℕ → ℂ} {F : ℕ → ℝ}
    (he : 0<e) :
    (∑ v ∈ range e, center N T β F e q v m) =
      ∑ i ∈ (Ioc N (2*N)).filter (fun i => i.Coprime e), ∑ t ∈ inner T e,
        (F i:ℂ)*β t*(rowMain q t m i:ℂ) := by
  unfold center
  by_cases hm : m.Coprime q
  · simp only [ite_eq_left hm]
    have heq (v : ℕ) : expected N T β F e q v =
        ∑ i ∈ row N e v, (if i.Coprime q then link T β F e i else 0)/(q.totient:ℂ) := by
      rw [expected, Finset.sum_div, Finset.sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hi : i.Coprime q
      · simp only [ite_eq_left hi]
      · simp [hi]
    simp_rw [heq]
    rw [sum_rows he]
    apply sum_congr rfl
    intro i _
    by_cases hi : i.Coprime q
    · rw [ite_eq_left hi,link,Finset.sum_div]
      apply sum_congr rfl
      intro t _
      unfold rowMain
      by_cases ht : i.Coprime t
      · rw [ite_eq_left ht,ite_eq_left (⟨hm,hi,ht⟩ : m.Coprime q ∧ i.Coprime q ∧ i.Coprime t)]
        push_cast
        ring
      · rw [ite_eq_right ht,ite_eq_right (fun h : m.Coprime q ∧ i.Coprime q ∧ i.Coprime t => ht h.2.2)]
        simp
    · rw [ite_eq_right hi,zero_div]
      symm
      exact sum_eq_zero fun t _ => by simp [rowMain,hi]
  · simp only [ite_eq_right hm,sum_const_zero]
    symm
    refine sum_eq_zero fun i _ => sum_eq_zero fun t _ => ?_
    simp [rowMain,hm]

theorem sum_centered_rows {N e q m : ℕ} {T : Finset ℕ} {β : ℕ → ℂ} {F : ℕ → ℝ}
    (he : 0<e) :
    (∑ v ∈ range e, (count N T β F e q v m - center N T β F e q v m)) =
      ∑ i ∈ (Ioc N (2*N)).filter (fun i => i.Coprime e), ∑ t ∈ inner T e,
        (F i:ℂ)*β t*(rowKernel q t m i:ℂ) := by
  rw [sum_sub_distrib,sum_count_rows he,sum_center_rows he,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  unfold rowKernel
  rw [Complex.ofReal_sub, mul_sub]
  by_cases h : q*t ∣ m*i+2 <;> simp [h]

theorem coprime_conditions_iff {e q t i : ℕ} (he : e.Prime) :
    (q.Coprime e ∧ i.Coprime e ∧ t.Coprime e) ↔ ¬e ∣ q*t*i := by
  calc
    _ ↔ (¬e ∣ q) ∧ (¬e ∣ i) ∧ (¬e ∣ t) :=
      and_congr (Nat.coprime_comm.trans he.coprime_iff_not_dvd)
        (and_congr (Nat.coprime_comm.trans he.coprime_iff_not_dvd)
          (Nat.coprime_comm.trans he.coprime_iff_not_dvd))
    _ ↔ _ := by simp only [he.dvd_mul]; tauto

end
end DistributionSieve.High
