import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.FirstWeightMoments

namespace Goldbach.IsolatedLoggap

open Finset
open scoped BigOperators Classical

variable {α β ι : Type*} [Fintype α] [Fintype β]

noncomputable abbrev mean₂ (f : α → β → ℝ) : ℝ :=
  mean (fun a => mean (f a))

theorem mean₂_mono {f g : α → β → ℝ} (h : ∀ a b, f a b ≤ g a b) :
    mean₂ f ≤ mean₂ g :=
  mean_mono (fun a => mean_mono (h a))

theorem mean₂_const [Nonempty α] [Nonempty β] (c : ℝ) :
    mean₂ (fun (_ : α) (_ : β) => c) = c := by
  simp only [mean₂, mean_const]

theorem mean₂_sub (f g : α → β → ℝ) :
    mean₂ (fun a b => f a b - g a b) = mean₂ f - mean₂ g := by
  simp only [mean₂, mean_sub]

theorem mean₂_add (f g : α → β → ℝ) :
    mean₂ (fun a b => f a b + g a b) = mean₂ f + mean₂ g := by
  simp only [mean₂, mean, sum_add_distrib, add_div]

theorem mean₂_mul (c : ℝ) (f : α → β → ℝ) :
    mean₂ (fun a b => c * f a b) = c * mean₂ f := by
  simp only [mean₂, mean_mul]

theorem mean₂_sum (S : Finset ι) (f : α → β → ι → ℝ) :
    mean₂ (fun a b => ∑ i ∈ S, f a b i) = ∑ i ∈ S, mean₂ (fun a b => f a b i) := by
  simp only [mean₂, mean_sum]



theorem mean₂_centered_sq_le (S : Finset ι) (g : α → β → ι → Prop)
    (f : α → β → ι → ℝ) {c d e₁ e₂ : ℝ} (hc : 0 ≤ c)
    (hz : ∀ a b i, i ∈ S → ¬ g a b i → f a b i = 0)
    (hg : mean₂ (fun a b => ∑ i ∈ S, if g a b i then (1:ℝ) else 0) = d)
    (h₁ : c*d - e₁*(c*d) ≤ mean₂ (fun a b => ∑ i ∈ S, f a b i))
    (h₂ : mean₂ (fun a b => ∑ i ∈ S, (f a b i)^2) ≤ c^2*d + e₂*(c^2*d)) :
    mean₂ (fun a b => ∑ i ∈ S, if g a b i then (f a b i-c)^2 else 0) ≤
      (2*e₁+e₂)*(c^2*d) := by
  classical
  have heq (a : α) (b : β) :
      (∑ i ∈ S, if g a b i then (f a b i-c)^2 else 0) =
        (∑ i ∈ S, (f a b i)^2) - (2*c)*(∑ i ∈ S, f a b i) +
          c^2*(∑ i ∈ S, if g a b i then (1:ℝ) else 0) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    by_cases h : g a b i
    · rw [ite_eq_left h, ite_eq_left h]
      ring
    · simp [h, hz a b i hi h]
  simp_rw [heq]
  rw [mean₂_add, mean₂_sub, mean₂_mul, mean₂_mul, hg]
  nlinarith only [h₂, mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*c by positivity)]

noncomputable def badDeviations (S : Finset ι) (g : α → β → ι → Prop)
    (f : α → β → ι → ℝ) (c t : ℝ) (a : α) (b : β) : Finset ι :=
  S.filter (fun i => g a b i ∧ t < |f a b i-c|)

omit [Fintype α] [Fintype β] in
@[simp] theorem mem_badDeviations {S : Finset ι} {g : α → β → ι → Prop}
    {f : α → β → ι → ℝ} {c t : ℝ} {a : α} {b : β} {i : ι} :
    i ∈ badDeviations S g f c t a b ↔ i ∈ S ∧ g a b i ∧ t < |f a b i-c| := by
  simp [badDeviations]


theorem mean₂_bad_count_le (S : Finset ι) (g : α → β → ι → Prop)
    (f : α → β → ι → ℝ) {c t V : ℝ} (ht : 0 < t)
    (hV : mean₂ (fun a b => ∑ i ∈ S, if g a b i then (f a b i-c)^2 else 0) ≤ V) :
    mean₂ (fun a b => ((badDeviations S g f c t a b).card:ℝ)) ≤ V/t^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos ht)).2
  rw [mul_comm, ← mean₂_mul]
  refine (mean₂_mono (fun a b => ?_)).trans hV
  classical
  calc
    t^2 * ((badDeviations S g f c t a b).card:ℝ) =
        ∑ i ∈ S, if g a b i ∧ t < |f a b i-c| then t^2 else 0 := by
      rw [← sum_filter]
      simp [badDeviations, mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      by_cases h : g a b i ∧ t < |f a b i-c|
      · rw [ite_eq_left h, ite_eq_left h.1, ← sq_abs (f a b i-c)]
        gcongr
        exact h.2.le
      · rw [ite_eq_right h]
        split_ifs <;> positivity



theorem mean₂_bad_mass_le (S : Finset ι) (g : α → β → ι → Prop)
    (f : α → β → ι → ℝ) {c t V : ℝ} (hc : 0 ≤ c) (ht : 0 < t)
    (hV : mean₂ (fun a b => ∑ i ∈ S, if g a b i then (f a b i-c)^2 else 0) ≤ V) :
    mean₂ (fun a b => ∑ i ∈ badDeviations S g f c t a b, f a b i) ≤
      (c/t^2+1/t)*V := by
  have hc' : 0 ≤ c/t^2+1/t := by positivity
  refine (mean₂_mono (g := fun a b =>
    (c/t^2+1/t)*(∑ i ∈ S, if g a b i then (f a b i-c)^2 else 0))
    (fun a b => ?_)).trans ?_
  swap
  · rw [mean₂_mul]
    exact mul_le_mul_of_nonneg_left hV hc'
  classical
  rw [badDeviations, sum_filter, mul_sum]
  apply sum_le_sum
  intro i _
  by_cases h : g a b i ∧ t < |f a b i-c|
  · rw [ite_eq_left h, ite_eq_left h.1, ← sq_abs (f a b i-c)]
    let x := |f a b i-c|
    have hx : t ≤ x := h.2.le
    have hx₀ : 0 ≤ x := ht.le.trans hx
    have hsq : t^2 ≤ x^2 := by gcongr
    calc
      f a b i ≤ c+x := by linarith [le_abs_self (f a b i-c)]
      _ ≤ (c/t^2)*x^2+(1/t)*x^2 := by
        apply add_le_add
        · calc
            c = (c/t^2)*t^2 := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
        · calc
            x = (1/t)*(t*x) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left
              (by simpa [pow_two] using mul_le_mul_of_nonneg_right hx hx₀) (by positivity)
      _ = _ := by ring
  · rw [ite_eq_right h]
    split_ifs <;> positivity


theorem mean₂_bad_event_le (f : α → β → ℝ) (hf : ∀ a b, 0 ≤ f a b) {t : ℝ}
    (ht : 0 < t) :
    mean₂ (fun a b => if t < f a b then (1:ℝ) else 0) ≤ mean₂ f / t := by
  rw [le_div_iff₀ ht, mul_comm, ← mean₂_mul]
  refine mean₂_mono (fun a b => ?_)
  split_ifs with h
  · simpa using h.le
  · simpa using hf a b

theorem mean₂_reindex (e₁ : α ≃ α) (e₂ : β ≃ β) (f : α → β → ℝ) :
    mean₂ (fun a b => f (e₁ a) (e₂ b)) = mean₂ f := by
  unfold mean₂ mean
  simp_rw [e₂.sum_comp]
  exact congrArg (fun s : ℝ => s / Fintype.card α)
    (e₁.sum_comp (fun a => (∑ b, f a b) / Fintype.card β))




theorem exists_common_sieve_configuration [Nonempty α] [Nonempty β]
    (S : Finset ι) (left : ι → α ≃ α) (right : ι → β ≃ β) (bad : ι → α → β → Prop)
    (bound : ι → ℝ)
    (hbound : ∀ i ∈ S, mean₂ (fun a b => if bad i a b then (1:ℝ) else 0) ≤ bound i)
    (htotal : (∑ i ∈ S, bound i) < 1) :
    ∃ a b, ∀ i ∈ S, ¬ bad i (left i a) (right i b) := by
  classical
  by_contra! h
  have hpoint (a : α) (b : β) :
      1 ≤ ∑ i ∈ S, if bad i (left i a) (right i b) then (1:ℝ) else 0 := by
    obtain ⟨i, hi, hb⟩ := h a b
    have hnonneg (j : ι) (_ : j ∈ S) :
        0 ≤ if bad j (left j a) (right j b) then (1:ℝ) else 0 := by split_ifs <;> norm_num
    calc
      1 = if bad i (left i a) (right i b) then (1:ℝ) else 0 := by simp [hb]
      _ ≤ _ := single_le_sum hnonneg hi
  have hmean := mean₂_mono hpoint
  rw [mean₂_const, mean₂_sum] at hmean
  refine (not_le_of_gt htotal) (hmean.trans (sum_le_sum (fun i hi => ?_)))
  exact (mean₂_reindex (left i) (right i) (fun a b => if bad i a b then (1:ℝ) else 0)).le.trans
    (hbound i hi)



def reflectResidues (P : Finset ℕ) (m : ℤ) : ResidueChoices P ≃ ResidueChoices P where
  toFun a p := (m : ZMod (p : ℕ))-a p
  invFun a p := (m : ZMod (p : ℕ))-a p
  left_inv a := by ext p; exact sub_sub_cancel _ _
  right_inv a := by ext p; exact sub_sub_cancel _ _

end Goldbach.IsolatedLoggap
