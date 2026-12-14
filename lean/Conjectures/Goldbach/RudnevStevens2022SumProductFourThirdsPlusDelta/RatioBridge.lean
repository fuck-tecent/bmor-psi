import Conjectures.Goldbach.RudnevStevens2022SumProductFourThirdsPlusDelta.Closure
import Conjectures.Goldbach.RudnevStevens2022SumProductFourThirdsPlusDelta.Elimination

namespace RudnevStevens

open Finset
open scoped Pointwise

/-- A dyadic form of the represented-product estimate, on a large regular subset. -/
def RegularizedProductEstimate : Prop :=
  ∃ loss : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (A P Q : Finset ℝ) (t : ℕ),
    A.Nonempty → (∀ a ∈ A, 0 < a) → (∀ p ∈ P, 0 < p) → (∀ q ∈ Q, 0 < q) →
    A.card ≤ P.card → Q.card=P.card → 1 ≤ t →
    (∀ a ∈ A, t ≤ ((P ×ˢ Q).filter (fun z => z.1*z.2=a)).card) →
    ∃ B ⊆ A, A.card ≤ 2*B.card ∧
      (B.card:ℝ)^41*(t:ℝ)^33 ≤ C*((B+B).card:ℝ)^19*(P.card:ℝ)^44*
        ((Nat.log 2 A.card+3:ℕ):ℝ)^loss

private theorem levels_le_log {n : ℕ} (hn : 0 < n) :
    ((Nat.log 2 n+3:ℕ):ℝ) ≤ 5*max 1 (Real.log (n:ℝ)) := by
  have hp : (2:ℝ)^(Nat.log 2 n) ≤ (n:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have h := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at h
  have h2 : (1:ℝ)/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hnn : 0 ≤ (Nat.log 2 n : ℝ) := by positivity
  push_cast
  have hm := le_max_right 1 (Real.log (n:ℝ))
  have hm' := le_max_left 1 (Real.log (n:ℝ))
  nlinarith only [h,hm,hm',mul_le_mul_of_nonneg_left h2 hnn]

theorem ratio_estimate_of_regularized_products (h : RegularizedProductEstimate) :
    RatioRepresentationEstimate := by
  classical
  obtain ⟨loss,C,hC,H⟩ := h
  refine ⟨loss,2^41*C*5^loss,by positivity,?_⟩
  intro A P T hA hpos hp hsize hT hrep
  let Q := P.image Inv.inv
  have hq : ∀ q ∈ Q, 0 < q := by
    rintro q hq
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hq
    exact inv_pos.mpr (hp p hp')
  have hqcard : Q.card=P.card := card_image_of_injective _ inv_injective
  have hceil : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
  have ht : 1 ≤ ⌈T⌉₊ := by exact_mod_cast hT.trans hceil
  have hprd : ∀ a ∈ A, ⌈T⌉₊ ≤ ((P ×ˢ Q).filter (fun z => z.1*z.2=a)).card := by
    intro a ha
    apply (Nat.ceil_le.mpr (hrep a ha)).trans
    exact ratio_to_product P a
  obtain ⟨B,hBA,hcard,hm⟩ := H A P Q ⌈T⌉₊ hA hpos hp hq hsize hqcard ht hprd
  have hn : (A.card:ℝ) ≤ 2*(B.card:ℝ) := by exact_mod_cast hcard
  have hsets : (B+B).card ≤ (Slopes.sums A).card := by
    apply card_le_card
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨hBA ha,hBA hb⟩,rfl⟩
  have hs : ((B+B).card:ℝ) ≤ ((Slopes.sums A).card:ℝ) := by exact_mod_cast hsets
  have hm' := levels_le_log hA.card_pos
  calc (A.card:ℝ)^41*T^33 ≤ (2*(B.card:ℝ))^41*(⌈T⌉₊:ℝ)^33 := by gcongr
       _ = 2^41*((B.card:ℝ)^41*(⌈T⌉₊:ℝ)^33) := by ring
       _ ≤ 2^41*(C*((B+B).card:ℝ)^19*(P.card:ℝ)^44*((Nat.log 2 A.card+3:ℕ):ℝ)^loss) := by gcongr
       _ ≤ 2^41*(C*((Slopes.sums A).card:ℝ)^19*(P.card:ℝ)^44*(5*max 1 (Real.log (A.card:ℝ)))^loss) := by gcongr
       _ = _ := by rw [mul_pow]; ring

end RudnevStevens
