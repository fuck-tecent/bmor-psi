import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.DirectionalLoss
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.LiftDefs

/-! The finite loss distribution pays for both directional squares. -/
noncomputable section
namespace ShortAP.Directional
open Finset Filter
open scoped BigOperators

private theorem lossCost_bound {R : ℝ} (hR : 0 ≤ R) (t : ℕ) (ht : t ≤ 16) :
    lossCost R t ≤ ∑ m ∈ Icc 1 16, R^m * (if m ≤ t then (1 : ℝ) else 0) := by
  unfold lossCost
  have hn (m : ℕ) (_ : m ∈ Icc 1 16) : 0 ≤ R^m * (if m ≤ t then (1 : ℝ) else 0) :=
    mul_nonneg (pow_nonneg hR _) (by split <;> norm_num)
  split
  · exact sum_nonneg hn
  · simpa only [le_refl, ite_true, mul_one] using
      single_le_sum hn (show t ∈ Icc 1 16 from mem_Icc.mpr ⟨by omega,ht⟩)

private theorem cost_if {R : ℝ} (hR : 0 ≤ R) (h₁ h₂ : ℤ) (t : ℕ) (ht : t ≤ 16) :
    (if h₁ = h₂ then 0 else lossCost R t) ≤
      ∑ m ∈ Icc 1 16, R^m * (if h₁ ≠ h₂ ∧ m ≤ t then (1 : ℝ) else 0) := by
  by_cases h : h₁ = h₂
  · simp [h]
  · simpa only [h, ite_false, ne_eq, not_false_eq_true, true_and] using lossCost_bound hR t ht

private theorem reorder_one {d q : ℕ} (g : Vec d → ℤ → ℝ) :
    (𝔼 h₁ ∈ segment q, 𝔼 h₂ ∈ segment q, 𝔼 l ∈ box d q, g l (h₂-h₁)) =
      𝔼 l ∈ box d q, 𝔼 h₁ ∈ segment q, 𝔼 h₂ ∈ segment q, g l (h₁-h₂) := by
  rw [expect_comm]
  simp_rw [expect_comm (segment q) (box d q)]

private theorem reorder_two {d q : ℕ} (g : Vec d → ℤ → ℤ → ℝ) :
    (𝔼 h₁ ∈ segment q, 𝔼 h₂ ∈ segment q, 𝔼 k₁ ∈ segment q, 𝔼 k₂ ∈ segment q,
      𝔼 l ∈ box d q, if h₁ = h₂ then 0 else g l (h₂-h₁) (k₂-k₁)) =
      𝔼 l ∈ box d q, 𝔼 h₁ ∈ segment q, 𝔼 h₂ ∈ segment q, 𝔼 k₁ ∈ segment q, 𝔼 k₂ ∈ segment q,
        if h₁ = h₂ then 0 else g l (h₁-h₂) (k₁-k₂) := by
  rw [expect_comm]
  conv_lhs =>
    enter [2,h₁,2,h₂]
    rw [expect_comm]
    enter [2,k₁,2,k₂,2,l]
    simp only [show h₂ = h₁ ↔ h₁ = h₂ from eq_comm]
  simp_rw [expect_comm (segment q) (box d q)]

private def tail (q : ℕ) (R C : ℝ) : ℝ :=
  ∑ m ∈ Icc 1 16, R^m * (C / (q:ℝ)^(m/6+1))

private theorem loss_cost_le {d a b q : ℕ} {R C : ℝ} {A : Vec d → Fin a → ℤ}
    {B : Vec d → Fin b → ℤ} {r s : ℤ} (hR : 0 ≤ R) (ha : a ≤ 2) (hb : b ≤ 4)
    (hl : LiftEstimate q A B r s C) :
    lossOne q R A B r s ≤ tail q R C ∧ lossTwo q R A B r s ≤ tail q R C := by
  constructor
  · unfold lossOne
    rw [reorder_one (fun l h => lossCost R (loss (formsS1 A B r s l) h))]
    refine le_trans (b := 𝔼 l ∈ box d q, 𝔼 u ∈ segment q, 𝔼 v ∈ segment q,
      ∑ m ∈ Icc 1 16, R^m * (if m ≤ loss (formsS1 A B r s l) (u-v) then (1:ℝ) else 0)) ?_ ?_
    · apply expect_le_expect; intro l _
      apply expect_le_expect; intro u _
      apply expect_le_expect; intro v _
      apply lossCost_bound hR
      apply le_trans (Nat.sub_le _ _)
      simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod]
      omega
    · simp only [expect_sum_comm, ← mul_expect]
      apply sum_le_sum
      intro m hm
      exact mul_le_mul_of_nonneg_left (hl m (mem_Icc.mp hm).1).1 (pow_nonneg hR _)
  · unfold lossTwo
    rw [reorder_two (fun l h k => lossCost R (loss (formsS2 A B r s l h) k))]
    refine le_trans (b := 𝔼 l ∈ box d q, 𝔼 u ∈ segment q, 𝔼 v ∈ segment q,
      𝔼 y ∈ segment q, 𝔼 z ∈ segment q,
        ∑ m ∈ Icc 1 16, R^m * (if u ≠ v ∧ m ≤ loss (formsS2 A B r s l (u-v)) (y-z)
          then (1:ℝ) else 0)) ?_ ?_
    · apply expect_le_expect; intro l _
      apply expect_le_expect; intro u _
      apply expect_le_expect; intro v _
      apply expect_le_expect; intro y _
      apply expect_le_expect; intro z _
      apply cost_if hR
      apply le_trans (Nat.sub_le _ _)
      simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod]
      omega
    · simp only [expect_sum_comm, ← mul_expect]
      apply sum_le_sum
      intro m hm
      exact mul_le_mul_of_nonneg_left (hl m (mem_Icc.mp hm).1).2 (pow_nonneg hR _)

/-- One power at a time. The exponents after taking tenth powers leave
at least a factor of n for all sixteen possible losses. -/
private theorem tail_small (D C ε : ℝ) (hD : 0 < D) (hC : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q.Prime → n^59 ≤ q^10 → tail q (D*n) C ≤ ε := by
  let E := (max 1 D)^16 * C / (ε/16)
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (E^10))]
    with n hn hnE
  intro q hp hq
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp' : (0:ℝ) < q := by exact_mod_cast hp.pos
  have hq' : (n:ℝ)^59 ≤ (q:ℝ)^10 := by exact_mod_cast hq
  unfold tail
  calc
    _ ≤ ∑ _m ∈ Icc (1:ℕ) 16, ε/16 := by
      apply sum_le_sum
      intro m hm
      have hm' := (mem_Icc.mp hm).2
      have hb : E * (n:ℝ)^m ≤ (q:ℝ)^(m/6+1) := by
        apply le_of_pow_le_pow_left₀ (n := 10) (by decide) (by positivity)
        calc
          _ = E^10 * ((n:ℝ)^m)^10 := by rw [mul_pow]
          _ ≤ (n:ℝ) * ((n:ℝ)^m)^10 := mul_le_mul_of_nonneg_right hnE (by positivity)
          _ = (n:ℝ)^(m*10+1) := by rw [pow_succ (n:ℝ) (m*10), pow_mul, mul_comm]
          _ ≤ (n:ℝ)^(59*(m/6+1)) := pow_le_pow_right₀ hn' (by omega)
          _ = ((n:ℝ)^59)^(m/6+1) := by rw [pow_mul]
          _ ≤ ((q:ℝ)^10)^(m/6+1) := pow_le_pow_left₀ (by positivity) hq' _
          _ = ((q:ℝ)^(m/6+1))^10 := by rw [← pow_mul, ← pow_mul, mul_comm 10]
      have hd : D^m ≤ (max 1 D)^16 :=
        (pow_le_pow_left₀ hD.le (le_max_right 1 D) m).trans (pow_le_pow_right₀ (le_max_left _ _) hm')
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_pow]
      calc
        _ ≤ (max 1 D)^16 * (n:ℝ)^m * C := by gcongr
        _ = ε/16 * (E * (n:ℝ)^m) := by unfold E; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ε := by norm_num [Nat.card_Icc]; ring

theorem loss_small_of_estimate {d a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 4)
    (L : ℕ → (Vec d → Fin a → ℤ) → (Vec d → Fin b → ℤ) → ℤ → ℤ → Prop)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], q.Prime →
      ∀ A B r s, L q A B r s → LiftEstimate q A B r s C)
    (D ε : ℝ) (hD : 0 < D) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q.Prime → n^59 ≤ q^10 →
    ∀ A B r s, L q A B r s →
      lossOne q (D*n) A B r s ≤ ε ∧ lossTwo q (D*n) A B r s ≤ ε := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨Q,hQ⟩ := eventually_atTop.1 h
  filter_upwards [tail_small D C ε hD hC he, eventually_ge_atTop Q,
    eventually_ge_atTop 1] with n hsmall hn hn'
  intro q hp hq A B r s hL
  have hnq : n ≤ q :=
    le_of_pow_le_pow_left₀ (n := 10) (by decide) (Nat.zero_le _)
      ((pow_le_pow_right₀ hn' (by decide : (10 : ℕ) ≤ 59)).trans hq)
  let : NeZero q := ⟨hp.ne_zero⟩
  have hl := hQ q (hn.trans hnq) hp A B r s hL
  obtain ⟨h₁,h₂⟩ := loss_cost_le (show 0 ≤ D*n by positivity) ha hb hl
  exact ⟨h₁.trans (hsmall q hp hq), h₂.trans (hsmall q hp hq)⟩

end ShortAP.Directional
