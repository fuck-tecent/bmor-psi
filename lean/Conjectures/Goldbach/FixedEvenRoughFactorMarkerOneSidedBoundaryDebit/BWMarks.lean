import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BWInterval
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Boundary
open Debit
variable {x p q d k : ℕ} {H : ℝ → Prop}

def mark (x k : ℕ) (H : ℝ → Prop) (n : ℕ) :=
  ∑ A ∈ n.primeFactors.powerset,
    if A.card = k ∧ H (∑ p ∈ A, t x p) then (1:ℝ) else 0

def added (x d k : ℕ) (H : ℝ → Prop) (A : Finset ℕ) (q : ℕ) :=
  q ∉ d.primeFactors ∧ A.card+1=k ∧ H (t x q + ∑ p ∈ A, t x p)

lemma mark_card (x k : ℕ) (H : ℝ → Prop) (n : ℕ) :
    mark x k H n = (((n.primeFactors.powersetCard k).filter
      (fun A => H (∑ p ∈ A, t x p))).card:ℝ) := by
  rw [mark,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 2
  ext A
  simp only [mem_filter,mem_powerset,mem_powersetCard,and_assoc]

lemma mark_mul (hd : 0 < d) (hp : q.Prime) :
    mark x k H (d*q) = mark x k H d + ∑ A ∈ d.primeFactors.powerset,
      if added x d k H A q then (1:ℝ) else 0 := by
  unfold mark
  rw [factor_prime hd hp]
  by_cases h : q ∈ d.primeFactors
  · simp [insert_eq_of_mem h,added,h]
  rw [sum_powerset_insert h]
  congr 1
  apply sum_congr rfl
  intro A hA
  have hv : q ∉ A := fun hh => h (mem_powerset.mp hA hh)
  simp only [added,h,not_false_eq_true,true_and,card_insert_of_notMem hv,sum_insert hv]

def Band (H : ℝ → Prop) : Prop :=
  ∀ {a b c : ℝ}, H a → H b → a ≤ c → c ≤ b → H c

lemma interval_added (hx : Good x) (hd : 0 < d) (hh : Band H) (A : Finset ℕ) :
    Interval ((row x d).filter (added x d k H A)) := by
  intro a ha b hb p hp ha' hb'
  obtain ⟨hra,he,hk,h₁⟩ := mem_filter.mp ha
  obtain ⟨hrb,_,_,h₂⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨row_convex hx.hx hd hra hrb hp ha' hb',?_,hk,hh h₁ h₂ ?_ ?_⟩
  · intro h
    have hle := ((entry hd hra).2.2.2.2 p h).2
    exact he ((le_antisymm hle ha') ▸ h)
  · exact add_le_add_left (t_mono hx.hx (entry hd hra).1.pos ha') _
  · exact add_le_add_left (t_mono hx.hx hp.pos hb') _

lemma mark_upper (x k : ℕ) (H : ℝ → Prop) (d : ℕ) :
    |mark x k H d| ≤ (d.primeFactors.powerset.card:ℝ) := by
  rw [mark_card,abs_of_nonneg (by positivity)]
  exact Nat.cast_le.mpr (card_le_card (fun A h =>
    mem_powerset.mpr (mem_powersetCard.mp (mem_filter.mp h).1).1))

lemma cost_nonneg (hx : Good x) (d : ℕ) : 0 ≤ cost x d := by
  have hh := hx.hl
  unfold cost
  positivity

lemma row_residue (hx : Good x) (hd : 0 < d) :
    |∑ q ∈ row x d, residue x (d*q)| ≤ cost x d :=
  interval_residue hx hd (Subset.refl _) (fun _ ha _ hb _ hp h₁ h₂ =>
    row_convex hx.hx hd ha hb hp h₁ h₂)

lemma mark_residue (hx : Good x) (hd : 0 < d) (hh : Band H) (k : ℕ) :
    |∑ q ∈ row x d, residue x (d*q)*mark x k H (d*q)| ≤ 128*cost x d := by
  rcases (row x d).eq_empty_or_nonempty with he|⟨q,hq⟩
  · rw [he,sum_empty,abs_zero]
    exact mul_nonneg (by norm_num) (cost_nonneg hx d)
  have hcard : (d.primeFactors.powerset.card:ℝ) ≤ 64 := by
    rw [card_powerset]
    exact_mod_cast (show 2^d.primeFactors.card ≤ 64 from
      (Nat.pow_le_pow_right (by norm_num : 0 < 2) (row_count hx.hx hd hq)))
  have he : (∑ q ∈ row x d, residue x (d*q)*mark x k H (d*q)) =
      (∑ q ∈ row x d, residue x (d*q))*mark x k H d +
      ∑ A ∈ d.primeFactors.powerset,
        ∑ q ∈ (row x d).filter (added x d k H A), residue x (d*q) := by
    simp_rw [sum_filter]
    rw [sum_comm (s:=d.primeFactors.powerset),sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    rw [mark_mul hd (entry hd hp).1,mul_add,mul_sum]
    simp only [mul_ite,mul_one,mul_zero]
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have h₁ := mul_le_mul (row_residue hx hd)
    ((mark_upper x k H d).trans hcard) (abs_nonneg _) (cost_nonneg hx d)
  have h₂ : |∑ A ∈ d.primeFactors.powerset,
      ∑ q ∈ (row x d).filter (added x d k H A), residue x (d*q)| ≤ 64*cost x d := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_card_nsmul _ _ (cost x d) (fun A _ =>
      interval_residue hx hd (filter_subset _ _) (interval_added hx hd hh A))).trans
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (cost_nonneg hx d)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end Boundary
end
