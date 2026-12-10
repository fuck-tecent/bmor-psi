import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

open Finset
namespace PositiveDivisors
noncomputable section

def Good (p : ℕ) : Prop := p.Prime ∧ 2 < p
instance (p : ℕ) : Decidable (Good p) := inferInstanceAs (Decidable (_ ∧ _))
def b (p : ℕ) : ℝ := if Good p then 2/((p:ℝ)-2) else 0
def f (p : ℕ) : ℝ := b p / (p:ℝ)
def r (s : Finset ℕ) : ℕ := ∏ p ∈ s, p
def B (s : Finset ℕ) : ℝ := ∏ p ∈ s, b p
def a (d : ℕ) : ℝ := if Odd d ∧ Squarefree d then ∏ p ∈ d.primeFactors, (1:ℝ)/((p:ℝ)-2) else 0

theorem b_nonneg (p : ℕ) : 0 ≤ b p := by
  unfold b
  split_ifs with hp
  · have h : (2:ℝ)<p := by exact_mod_cast hp.2
    positivity
  · rfl

theorem f_nonneg (p : ℕ) : 0 ≤ f p := div_nonneg (b_nonneg p) (Nat.cast_nonneg p)
theorem B_nonneg (s : Finset ℕ) : 0 ≤ B s := prod_nonneg fun p _ => b_nonneg p

theorem good_of_odd {d p : ℕ} (ho : Odd d) (hp : p ∈ d.primeFactors) : Good p := by
  obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
  refine ⟨hp',lt_of_le_of_ne hp'.two_le ?_⟩
  rintro rfl
  obtain ⟨k,hk⟩ := ho
  omega

theorem a_nonneg (d : ℕ) : 0 ≤ a d := by
  unfold a
  split_ifs with hd
  · apply prod_nonneg
    intro p hp
    have hr : (2:ℝ)<p := by exact_mod_cast (good_of_odd hd.1 hp).2
    positivity
  · rfl

theorem B_div (s : Finset ℕ) : B s/(r s:ℝ) = ∏ p ∈ s, f p := by
  simp only [B,r,Nat.cast_prod,f,prod_div_distrib]

private def level (n : ℕ) := 2*((n-2)/2)+1
private def cap (n : ℕ) : ℝ := 1/(level n:ℝ)
private theorem level_pos (n : ℕ) : 0 < level n := by unfold level; omega
private theorem cap_nonneg (n : ℕ) : 0 ≤ cap n := by unfold cap; positivity

private theorem step (p : ℕ) : f p ≤ cap p-cap (p+1) := by
  by_cases h : Good p
  · have ho := h.1.odd_of_ne_two (by have := h.2; omega)
    obtain ⟨k,hk⟩ := ho
    have hg := h.2
    have he : level (p+1)=p := by unfold level; omega
    have hb : level p+2=p := by unfold level; omega
    have hp : (2:ℝ)<p := by exact_mod_cast hg
    have hr : (level p:ℝ)=(p:ℝ)-2 := by
      have hh : (level p:ℝ)+2=p := by exact_mod_cast hb
      linarith
    rw [f,b,if_pos h,cap,cap,he,hr]
    apply le_of_eq
    field_simp [show (p:ℝ)-2 ≠ 0 by linarith, show (p:ℝ)≠0 by linarith]
    <;> ring
  · rw [f,b,if_neg h,zero_div]
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le
    · exact_mod_cast level_pos p
    · exact_mod_cast (show level p ≤ level (p+1) by unfold level; omega)

theorem sum_f (s : Finset ℕ) : ∑ p ∈ s, f p ≤ 1 := by
  have hh (n : ℕ) : ∑ p ∈ range n, f p ≤ 1-cap n := by
    induction n with
    | zero => norm_num [cap,level]
    | succ n ih =>
      rw [sum_range_succ]
      linarith only [ih,step n]
  let n := s.sup id + 1
  have hsub : s ⊆ range n := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hi))
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => f_nonneg p)).trans
    ((hh n).trans (by linarith only [cap_nonneg n]))

theorem mass (P : Finset ℕ) : (∑ s ∈ P.powerset, B s/(r s:ℝ)) ≤ 3 := by
  simp_rw [B_div]
  rw [← Finset.prod_one_add]
  exact (Real.prod_one_add_le_exp_sum _ f_nonneg).trans
    ((Real.exp_le_exp.mpr (sum_f P)).trans (by linarith [Real.exp_one_lt_d9]))

end
end PositiveDivisors

