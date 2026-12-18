import Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointMarkedRows.MidpointDebit
import Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointMarkedSharp.MidpointProgressions
import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Profile

namespace SignedDebit
open Finset MidpointRows MidpointWindow MidpointDebit
open scoped Classical
noncomputable section

def outer (N q : ℕ) [Fact q.Prime] : Finset ℕ := (range (N+1)).filter fun r =>
  r.Prime ∧ r.Coprime (N*q) ∧ (N:ℝ)^x₀ ≤ (r:ℝ) ∧
  ((r:ℝ) < (N:ℝ)^k ∨
    (quadraticChar (ZMod q) (r : ZMod q) = -1 ∧ (r:ℝ) < (N:ℝ)^yStar))

theorem outer_of_mark {N q n r : ℕ} [Fact q.Prime] (hN : 2 ≤ N)
    (hn : n ∈ pool N q) (hr : r ∈ outerMarks N q n) : r ∈ outer N q := by
  obtain ⟨h₁,h₂,h₃,_,h₄⟩ := mem_filter.mp hn
  obtain ⟨hp,ht⟩ := mem_filter.mp hr
  have hs : n ∈ MidpointSeed.sample N q := mem_filter.mpr ⟨h₁,h₂,h₃,h₄⟩
  exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_mem_primeFactors hp).trans_lt
    (mem_range.mp h₁)),Nat.prime_of_mem_primeFactors hp,
    (MidpointSeed.sample_coprime hN hs).of_dvd_left (Nat.dvd_of_mem_primeFactors hp),ht⟩

theorem outer_bounds {N q r : ℕ} [Fact q.Prime] (hN : 2 ≤ N) (hr : r ∈ outer N q) :
    x₀ ≤ exponent N r ∧ exponent N r < yStar := by
  obtain ⟨_,hp,_,hl,ht⟩ := mem_filter.mp hr
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hn₀ : (0:ℝ) < N := by linarith
  have hr₀ : (0:ℝ) < r := by exact_mod_cast hp.pos
  have hu : (r:ℝ) < (N:ℝ)^yStar := ht.elim (fun h => h.trans_le
    (Real.rpow_le_rpow_of_exponent_le hn.le (by norm_num [k,yStar]))) And.right
  have h₁ := Real.log_le_log (Real.rpow_pos_of_pos hn₀ _) hl
  have h₂ := Real.log_lt_log hr₀ hu
  rw [Real.log_rpow hn₀] at h₁ h₂
  exact ⟨(le_div_iff₀ (Real.log_pos hn)).mpr h₁,(div_lt_iff₀ (Real.log_pos hn)).mpr h₂⟩

theorem row_zero {N q r : ℕ} [Fact q.Prime] (hN : 2 ≤ N) (hr : r ∉ outer N q) :
    rowCost N q r = 0 := by
  have he : rowBase N q r = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro n hn
    exact hr (outer_of_mark hN (mem_filter.mp hn).1 (mem_filter.mp hn).2.1)
  have hp : plainBase N q r = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro n hn
    exact hr (outer_of_mark hN (mem_filter.mp hn).1 (mem_filter.mp hn).2.1)
  rw [rowCost,← triple_fibers_eq]
  simp [he,hp]

theorem outer_eq {N : ℕ} (q : ℕ) [Fact q.Prime] (hN : 2 ≤ N) :
    (debit N q:ℝ) = ∑ r ∈ outer N q, (weight N r:ℝ)*rowCost N q r := by
  rw [debit_eq_row_costs]
  symm
  apply sum_subset (filter_subset _ _)
  intro r _ hr
  rw [row_zero hN hr,mul_zero]

def oneFiber (N q r t : ℕ) [Fact q.Prime] :=
  (rowBase N q r).filter fun n => t ∈ auxiliary N n r

def credit (N q r : ℕ) [Fact q.Prime] : ℝ :=
  ∑ t ∈ markRange N r, ((oneFiber N q r t).card:ℝ)

theorem credit_eq (N q r : ℕ) [Fact q.Prime] :
    credit N q r = ∑ n ∈ rowBase N q r, ((auxiliary N n r).card:ℝ) := by
  have hs (n : ℕ) (hn : n ∈ rowBase N q r) :
      (markRange N r).filter (fun t => t ∈ auxiliary N n r) = auxiliary N n r := by
    rw [filter_mem_eq_inter]
    apply inter_eq_right.mpr
    intro t ht
    obtain ⟨he,h₁,h₂⟩ := mem_filter.mp ht
    have hp : t ∈ n.primeFactors := mem_of_mem_erase he
    have hN := mem_range.mp (mem_filter.mp (mem_filter.mp hn).1).1
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_mem_primeFactors hp).trans_lt hN),
      Nat.prime_of_mem_primeFactors hp,h₁,h₂⟩
  calc
    _ = ∑ t ∈ markRange N r, ∑ n ∈ rowBase N q r,
        if t ∈ auxiliary N n r then (1:ℝ) else 0 := by
      simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,oneFiber,credit]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro n hn
      rw [← sum_filter,hs n hn]
      simp

def cubeCount (N q r : ℕ) [Fact q.Prime] : ℝ :=
  ∑ n ∈ rowBase N q r, ((auxiliary N n r).card.choose 3:ℝ)

theorem modified_cost {N q r : ℕ} [Fact q.Prime] (hm : modified N r) :
    rowCost N q r = 2*((rowBase N q r).card:ℝ) - credit N q r + cubeCount N q r := by
  rw [rowCost,ite_eq_left hm,credit_eq,← triple_fibers_eq]
  rfl

end
end SignedDebit
