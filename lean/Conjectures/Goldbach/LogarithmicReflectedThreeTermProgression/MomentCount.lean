import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.MomentRepeat
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.MomentSignedDefs

/-! The distribution of collisions controls every subproduct and each discarded diagonal. -/

noncomputable section
namespace ShortAP
open Filter Finset
open scoped BigOperators Topology Asymptotics ComplexConjugate


namespace Patterns
variable {ι β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [Nonempty γ]
    {q : ℕ} [NeZero q] {M C ε δ : ℝ} {Ω : Finset ι} {w : ι → ZMod q → ℝ}

def charge (g : γ → β → ZMod q) (M : ℝ) (x : γ) : ℝ :=
  if 0 < loss g x then 3 * M^(loss g x) else 0

def Sparse (g : γ → β → ZMod q) (C : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m →
    (𝔼 x, if m ≤ loss g x then (1:ℝ) else 0) ≤ C / (q:ℝ)^(m/3+1)

omit [DecidableEq β] [Nonempty γ] [NeZero q] in
theorem charge_le (hM : 1 ≤ M) (hβ : Fintype.card β ≤ 12) (g : γ → β → ZMod q)
    (hc : Sparse g C)
    (hbu : (∑ m ∈ Icc 1 12, (3*M^m)*(C/(q:ℝ)^(m/3+1))) ≤ ε) :
    (𝔼 x, charge g M x) ≤ ε := by
  have hp : 0 ≤ M := by linarith
  let R (x : γ) (m : ℕ) : ℝ := 3*M^m * if m ≤ loss g x then 1 else 0
  have hr (x : γ) (m : ℕ) : 0 ≤ R x m := by unfold R; split <;> positivity
  refine le_trans ?_ hbu
  calc
    _ ≤ 𝔼 x, ∑ m ∈ Icc 1 12, R x m := by
      refine expect_le_expect fun x _ => ?_
      unfold charge
      split
      next h =>
        have hx : loss g x ≤ 12 := (Nat.sub_le _ _).trans hβ
        have he : R x (loss g x) = 3*M^(loss g x) := by simp [R]
        rw [← he]
        exact single_le_sum (fun m _ => hr x m) (mem_Icc.mpr ⟨h,hx⟩)
      next => exact sum_nonneg fun m _ => hr x m
    _ ≤ _ := by
      rw [expect_sum_comm]
      refine sum_le_sum fun m hm => ?_
      dsimp only [R]
      rw [← mul_expect]
      exact mul_le_mul_of_nonneg_left (hc m (mem_Icc.mp hm).1) (by positivity)

omit [Nonempty γ] [NeZero q] in
theorem collision_bound (hM : 1 ≤ M) (hw : ∀ i ∈ Ω, ∀ z, 0 ≤ w i z ∧ w i z ≤ M)
    (hm : ∀ s : Finset (ZMod q), s.card ≤ 12 → |(𝔼 i ∈ Ω, ∏ z ∈ s, w i z) - 1| ≤ δ)
    (hδ : δ ≤ 1) (hβ : Fintype.card β ≤ 12) (g : γ → β → ZMod q)
    (hc : (𝔼 x, charge g M x) ≤ ε) (s : Finset β) :
    collisionCost Ω w g s ≤ ε := by
  have hp : 0 ≤ M := by linarith
  rw [collisionCost, expect_comm]
  refine le_trans (expect_le_expect fun x _ => ?_) hc
  by_cases h : 0 < loss g x
  · simp only [charge, ite_eq_left h]
    exact (product_upper hM hw hm hδ hβ g x s).trans (by nlinarith [pow_nonneg hp (loss g x)])
  · simp [charge,h]

omit [NeZero q] in
theorem full_bound (hM : 1 ≤ M) (hw : ∀ i ∈ Ω, ∀ z, 0 ≤ w i z ∧ w i z ≤ M)
    (hm : ∀ s : Finset (ZMod q), s.card ≤ 12 → |(𝔼 i ∈ Ω, ∏ z ∈ s, w i z) - 1| ≤ δ)
    (h0 : 0 ≤ δ) (hδ : δ ≤ 1) (hβ : Fintype.card β ≤ 12) (g : γ → β → ZMod q)
    (hc : (𝔼 x, charge g M x) ≤ ε) (s : Finset β) :
    |(𝔼 i ∈ Ω, 𝔼 x, ∏ j ∈ s, w i (g x j)) - 1| ≤ δ + ε := by
  rw [expect_comm]
  have hr (x : γ) :
      |(𝔼 i ∈ Ω, ∏ j ∈ s, w i (g x j)) - 1| ≤ δ + charge g M x := by
    unfold charge
    split
    next h =>
      have h1 := one_le_pow₀ (n:=loss g x) hM
      have hl : 0 ≤ 𝔼 i ∈ Ω, ∏ j ∈ s, w i (g x j) :=
        expect_nonneg fun i hi => prod_nonneg fun _ _ => (hw i hi _).1
      have hu := product_upper hM hw hm hδ hβ g x s
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    next h =>
      have hi := (loss_eq_zero_iff_injective g x).mp (Nat.eq_zero_of_not_pos h)
      have hcard := (card_image_le (f:=g x) (s:=s)).trans ((card_le_univ _).trans hβ)
      have he := hm _ hcard
      simp_rw [prod_image (s := s) (g := g x) hi.injOn] at he
      exact he.trans_eq (add_zero _).symm
  calc
    _ = |𝔼 x, ((𝔼 i ∈ Ω, ∏ j ∈ s, w i (g x j)) - 1)| := by
      rw [expect_sub_distrib,expect_const univ_nonempty]
    _ ≤ 𝔼 x, (δ + charge g M x) :=
      (abs_expect_le _ _).trans (expect_le_expect fun x _ => hr x)
    _ ≤ δ + ε := by rw [expect_add_distrib,expect_const univ_nonempty];gcongr

end Patterns

end ShortAP
