import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Allowed

open Finset Filter Topology
noncomputable section
namespace Disc47
open NumberField Real
open scoped Classical nonZeroDivisors


namespace Sums
open Mine41

/- With the first factor in class A, reject the two forbidden classes
and their translates by the inverse of A. The two translates do not
always cost two full classes. In particular for A = u⁻¹ one is already
missing. This saves a full ordered pair out of the twenty-five. -/
def mates (u A : Cl) := ((clear u).erase A⁻¹).erase (A⁻¹*u)
def credit (u A : Cl) := ∑ _B ∈ mates u A, density

lemma mem_mates {u A B : Cl} (h : B ∈ mates u A) :
    B ∈ clear u ∧ A*B ∈ clear u := by
  obtain ⟨h₁,h₂⟩ := mem_erase.mp h
  obtain ⟨h₂,h₃⟩ := mem_erase.mp h₂
  refine ⟨h₃,mem_clear.mpr ⟨fun e => h₁ ?_, fun e => h₂ (eq_inv_of_mul_eq_one_right e)⟩⟩
  rw [← e,inv_mul_cancel_left]

lemma erase_loss (s : Finset Cl) (A : Cl) :
    (∑ _B ∈ s, density) ≤ 1/5 + ∑ _B ∈ s.erase A, density := by
  by_cases h : A ∈ s
  · exact le_of_eq ((add_sum_erase s (fun _ => density) h).symm.trans
      (congrArg (· + ∑ _B ∈ s.erase A, density) density_eq))
  rw [erase_eq_of_notMem h]
  linarith

lemma baseline (u A : Cl) : 1/5 ≤ credit u A := by
  unfold credit mates
  linarith [clear_mass u,erase_loss (clear u) A⁻¹,erase_loss ((clear u).erase A⁻¹) (A⁻¹*u)]

lemma extra (u : Cl) : 2/5 ≤ credit u u⁻¹ := by
  have hn : u ∉ clear u := fun h => (mem_clear.mp h).1 rfl
  rw [credit,mates,inv_inv,erase_eq_of_notMem hn]
  linarith [clear_mass u,erase_loss (clear u) (u*u)]

lemma opposite {u : Cl} (hu : u ≠ 1) : u⁻¹ ∈ clear u := by
  refine mem_clear.mpr ⟨?_,inv_ne_one.mpr hu⟩
  intro h
  have h₂ : u^2 = 1 := by simpa only [sq,h] using (inv_mul_cancel u)
  have h₅ : u^5 = 1 := by
    rw [← class_five]
    exact pow_card_eq_one
  rw [show 5 = 2*2+1 by decide,pow_succ,pow_mul,h₂,one_pow,one_mul] at h₅
  exact hu h₅

lemma pair_density (u : Cl) : 4/25 ≤ ∑ A ∈ clear u, density * credit u A := by
  have main (s : Finset Cl) :
      (∑ _A ∈ s, density) * (1/5) ≤ ∑ A ∈ s, density * credit u A := by
    rw [sum_mul]
    exact sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (baseline u A) density_pos.le
  by_cases he : u = 1
  · apply le_trans _ (main _)
    rw [he]
    linarith [clear_one]
  have h := add_sum_erase (clear u) (fun _ => density) (opposite he)
  have ht := main ((clear u).erase u⁻¹)
  rw [← add_sum_erase _ _ (opposite he)]
  have hb := clear_mass u
  simp only [density_eq] at h ht hb ⊢
  linarith [extra u,density_eq]

variable {L : ℝ} {U : Finset Cl} {N : Finset ℕ}

lemma Sound.weighted (h : Sound L) (hN : N ⊆ Icc 100 694)
    (f : ℕ → ℝ) (hf : ∀ i ∈ N, 0 ≤ f i)
    (d : Cl → ℝ) (hd : ∀ A, 0 ≤ d A) :
    (∑ A ∈ U, density * d A) * (∑ i ∈ N, share i * f i) ≤
       ∑ p ∈ choiceSet L U N, invN p * f (bucket L p) * d (cl p) := by
  rw [sum_mul,← sum_fibers_eq _ U cl _ (fun _ hp => (mem_choice.mp hp).2.2)]
  refine sum_le_sum fun A ha => ?_
  have hv := h.choice (U:={A}) hN (b:=density) (by simp) f hf
  rw [mul_right_comm]
  apply le_trans (mul_le_mul_of_nonneg_right hv (hd A))
  have he : ((choiceSet L U N).filter fun p => cl p = A) = choiceSet L {A} N := by
    ext p
    simp only [mem_filter,mem_choice,mem_singleton]
    exact ⟨fun ⟨⟨a,b,_⟩,c⟩ => ⟨a,b,c⟩,fun ⟨a,b,c⟩ => ⟨⟨a,b,c.symm ▸ ha⟩,c⟩⟩
  rw [he,sum_mul]
  exact sum_le_sum fun p hp => by rw [mem_singleton.mp (mem_choice.mp hp).2.2]

end Sums
end Disc47
end
