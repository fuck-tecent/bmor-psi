import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.MomentCount

/-! Centering a new slot is a difference of two uncentered expansions. -/

noncomputable section
namespace ShortAP
open Filter Finset
open scoped BigOperators Topology Asymptotics ComplexConjugate


namespace Patterns
variable {ι β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] {q : ℕ} [NeZero q]
    {M C ε δ : ℝ} {Ω : Finset ι} {w : ι → ZMod q → ℝ} {g : γ → β → ZMod q}

def mixed (Ω : Finset ι) (w : ι → ZMod q → ℝ) (g : γ → β → ZMod q) (s t : Finset β) : ℝ :=
  𝔼 i ∈ Ω, 𝔼 x, (∏ j ∈ s, Δ (w i) (g x j)) * (∏ j ∈ t, w i (g x j))

omit [Fintype β] [NeZero q] in
theorem mixed_insert {s t : Finset β} {b : β} (hs : b ∉ s) (ht : b ∉ t) :
    mixed Ω w g (insert b s) t = mixed Ω w g s (insert b t) - mixed Ω w g s t := by
  unfold mixed
  simp only [← expect_sub_distrib]
  refine expect_congr rfl fun i _ => expect_congr rfl fun x _ => ?_
  rw [prod_insert hs, prod_insert ht, Δ]
  ring

omit [Fintype β] [NeZero q] in
theorem centered_bound
    (h : ∀ t : Finset β, |(𝔼 i ∈ Ω, 𝔼 x, ∏ j ∈ t, w i (g x j)) - 1| ≤ δ)
    (s t : Finset β) (hst : Disjoint s t) :
    |mixed Ω w g s t - (if s = ∅ then 1 else 0)| ≤ 2 ^ s.card * δ := by
  induction s using Finset.induction_on generalizing t with
  | empty => simpa [mixed] using h t
  | @insert b s hb ih =>
    obtain ⟨ht,hd⟩ := disjoint_insert_left.mp hst
    have hst' : Disjoint s (insert b t) := disjoint_insert_right.mpr ⟨hb,hd⟩
    rw [mixed_insert hb ht, ite_eq_right (insert_ne_empty _ _), sub_zero, card_insert_of_notMem hb,
      pow_succ]
    have h₁ := abs_le.mp (ih (insert b t) hst')
    have h₂ := abs_le.mp (ih t hd)
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem assemble [Nonempty γ] (hM : 1 ≤ M) (hw : ∀ i ∈ Ω, ∀ z, 0 ≤ w i z ∧ w i z ≤ M)
    (hm : ∀ s : Finset (ZMod q), s.card ≤ 12 → |(𝔼 i ∈ Ω, ∏ z ∈ s, w i z) - 1| ≤ δ)
    (h0 : 0 ≤ δ) (hδ : δ ≤ 1) (hβ : Fintype.card β ≤ 12) (hc : Sparse g C)
    (hbu : (∑ m ∈ Icc 1 12, (3*M^m)*(C/(q:ℝ)^(m/3+1))) ≤ δ) :
    Flat Ω w g (8192*δ) ∧ ∀ s, collisionCost Ω w g s ≤ δ := by
  have hcharge := charge_le hM hβ g hc hbu
  refine ⟨?_,collision_bound hM hw hm hδ hβ g hcharge⟩
  intro s t hd
  have hh := full_bound hM hw hm h0 hδ hβ g hcharge
  refine (centered_bound hh s t hd).trans ?_
  have hs : (2:ℝ)^s.card ≤ 2^12 := pow_le_pow_right₀ (by norm_num) ((card_le_univ _).trans hβ)
  linarith [mul_le_mul_of_nonneg_right hs h0]

end Patterns

end ShortAP
