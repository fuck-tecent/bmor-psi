import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailMeasure

/-! A triangular first moment from interval mass, including the contribution
from atoms exactly on an endpoint. -/

open Finset
open scoped Classical
noncomputable section
namespace Wang2.Tail

variable {P S : Finset ℕ} {x w : ℕ → ℝ} {Z : ℝ}

private theorem ordered_pairs (S : Finset ℕ) (x m : ℕ → ℝ) (hp : ∀ p ∈ S, 0 ≤ m p) :
    (∑ p ∈ S, m p)^2 ≤ 2 * ∑ p ∈ S, m p * ∑ q ∈ S with x q ≤ x p, m q := by
  simp_rw [sum_filter]
  conv_rhs => enter [2]; arg 2; ext; rw [mul_sum]
  rw [sq, sum_mul, two_mul]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_le_sum fun p hp' => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have hpq := mul_nonneg (hp p hp') (hp q hq)
  rcases le_total (x q) (x p) with h | h
  · rw [ite_eq_left h]
    split <;> nlinarith
  · rw [ite_eq_left h]
    split <;> nlinarith

private theorem submoment (hm : Measure P x w Z) (hS : S ⊆ P) {a b : ℝ}
    (hab : a ≤ b) (hb : b ≤ 1)
    (h : ∀ p ∈ S, 0.01 ≤ x p ∧ a ≤ x p ∧ x p ≤ b) :
    (∑ p ∈ S, w p * x p) ≤ b - a + 1/10^10 := by
  rcases S.eq_empty_or_nonempty with he | ⟨p,hp⟩
  · rw [he, sum_empty]; linarith
  let a' := max 0.01 a
  have ha' : 0.01 ≤ a' := le_max_left _ _
  have h' := hm.moment a' b ha' (max_le ((h p hp).1.trans (h p hp).2.2)
    ((h p hp).2.1.trans (h p hp).2.2)) hb
  refine le_trans ?_ (h'.trans (by dsimp [a']; linarith [le_max_right (0.01:ℝ) a]))
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · exact fun i hi => mem_filter.mpr
      ⟨hS hi, max_le (h i hi).1 (h i hi).2.1, (h i hi).2.2⟩
  · intro i hi _
    obtain ⟨hP, hax,_⟩ := mem_filter.mp hi
    exact mul_nonneg (hm.nn i hP) (by linarith)

private theorem triangle (hm : Measure P x w Z) (hS : S ⊆ P) {a b : ℝ}
    (hb : b ≤ 1)
    (h : ∀ p ∈ S, 0.01 ≤ x p ∧ a ≤ x p ∧ x p ≤ b) :
    (∑ p ∈ S, w p * x p * (b - x p)) ≤ (b - a + 1/10^10)^2 / 2 := by
  let m p := w p * x p
  have hp : ∀ p ∈ S, 0 ≤ m p := fun p hs =>
    mul_nonneg (hm.nn p (hS hs)) (le_trans (by norm_num) (h p hs).1)
  have h1 := ordered_pairs S x m hp
  have h2 : (∑ p ∈ S, m p * (b - x p)) +
      (∑ p ∈ S, m p * ∑ q ∈ S with x q ≤ x p, m q) ≤
      (∑ p ∈ S, m p) * (b - a + 1/10^10) := by
    rw [← sum_add_distrib, sum_mul]
    refine sum_le_sum fun p hs => ?_
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hp p hs)
    have hc : (∑ q ∈ S with x q ≤ x p, m q) ≤ x p - a + 1/10^10 := by
      apply submoment hm ((filter_subset _ S).trans hS) (h p hs).2.1 ((h p hs).2.2.trans hb)
      intro q hq
      obtain ⟨hq',hqp⟩ := mem_filter.mp hq
      exact ⟨(h q hq').1, (h q hq').2.1, hqp⟩
    linarith
  change (∑ p ∈ S, m p * (b - x p)) ≤ _
  linarith only [h1, h2, sq_nonneg ((∑ p ∈ S, m p) - (b-a+1/10^10))]

def fee (t u : ℝ) : ℝ := (4.01 * (u/t) + 0.009)/(2*t)

theorem fee_nonneg {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) : 0 ≤ fee t u := by
  unfold fee
  positivity

def width (τ t : ℝ) : ℝ := (t-τ)/(2*t) + 1/10^6

def charge (y : ℝ) : ℝ := (2006*y+9)*y/2000

theorem width_nonneg {τ t : ℝ} (ht : 0 ≤ t) (hτ : τ ≤ t) : 0 ≤ width τ t := by
  unfold width
  have := sub_nonneg.mpr hτ
  positivity

theorem charge_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : charge x ≤ charge y := by
  unfold charge
  gcongr
  linarith

theorem charge_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ charge y := by
  unfold charge
  positivity

theorem marked_fee (hm : Measure P x w Z) (hS : S ⊆ P) {τ t b : ℝ}
    (ht : 0.01 ≤ t) (hτ : τ ≤ t) (hb : b ≤ 1)
    (h : ∀ p ∈ S, t ≤ x p ∧ 0 ≤ b - x p ∧ 2*(b - x p) ≤ t - τ) :
    (∑ p ∈ S, w p * x p * fee t (b - x p)) ≤ charge (width τ t) := by
  have ht' : 0 < t := by linarith
  let a := b - (t-τ)/2
  let D := b - a + 1/10^10
  have hD : 0 ≤ D := by dsimp [D, a]; linarith
  have ha : ∀ p ∈ S, 0.01 ≤ x p ∧ a ≤ x p ∧ x p ≤ b := by
    intro p hp
    obtain ⟨h₁, h₂, h₃⟩ := h p hp
    exact ⟨ht.trans h₁, by dsimp [a]; linarith, by linarith⟩
  have hD' : D / t ≤ width τ t := by
    unfold width
    rw [div_le_iff₀ ht']
    dsimp [D, a]
    field_simp
    nlinarith
  calc
    _ = 4.01 / (2*t^2) * (∑ p ∈ S, w p * x p * (b - x p)) +
        0.009 / (2*t) * (∑ p ∈ S, w p * x p) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      unfold fee
      ring
    _ ≤ 4.01 / (2*t^2) * (D^2/2) + 0.009 / (2*t) * D := by
      gcongr
      · exact triangle hm hS hb ha
      · exact submoment hm hS (by dsimp [a]; linarith) hb ha
    _ ≤ charge (D/t) := by
      unfold charge
      field_simp
      nlinarith [sq_nonneg D]
    _ ≤ _ := charge_mono (by positivity) hD'

end Wang2.Tail
