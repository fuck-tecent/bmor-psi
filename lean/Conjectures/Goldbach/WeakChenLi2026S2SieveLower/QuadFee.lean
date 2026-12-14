import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.FeeBad

/-! Integrating the fee over the least of four labels.  The terminal
interval has height b/3, and its width divided by its lower endpoint is
at most y/3.  The atomic error is divided by a label of size at least 0.01. -/
open Finset
noncomputable section
namespace Wang2.Tail

open private Wang2.Tail.submoment Wang2.Tail.triangle from Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailMoment

variable {P S : Finset ℕ} {x w : ℕ → ℝ} {Z : ℝ}

private theorem quad_affine (hm : Measure P x w Z) (hS : S ⊆ P)
    {a c : ℝ} (ha : 0.01 ≤ a) (hac : a ≤ c) (hc : c ≤ 1)
    (h : ∀ p ∈ S, a ≤ x p ∧ x p ≤ c) :
    let L := c-a+1/10^10
    (∑ p ∈ S, w p * fee (x p) (3*c-3*x p)) ≤
      (6.015*L^2 + 0.009*a*L)/(2*a^3) := by
  have ha0 : 0 < a := by linarith
  have hx : ∀ p ∈ S, 0.01 ≤ x p ∧ a ≤ x p ∧ x p ≤ c := fun p hp =>
    ⟨ha.trans (h p hp).1,h p hp⟩
  have h1 := Wang2.Tail.submoment hm hS hac hc hx
  have h2 := Wang2.Tail.triangle hm hS hc hx
  dsimp only
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ ∑ p ∈ S, w p * x p * (4.01*(3*c-3*x p) + 0.009*a) := by
      rw [sum_mul]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hax,hxc⟩ := h p hp
      have hw := hm.nn p (hS hp)
      have hxp := ha0.trans_le hax
      have hD : 0 ≤ 3*c-3*x p := by linarith
      calc
        _ = w p * fee (x p) (3*c-3*x p) * (2 * a * a^2) := by ring
        _ ≤ w p * fee a (3*c-3*x p) * (2 * x p * a^2) := by
          unfold fee
          gcongr
        _ = _ := by unfold fee; field_simp
    _ = 12.03 * (∑ p ∈ S, w p * x p * (c-x p)) +
        0.009*a*(∑ p ∈ S, w p * x p) := by
          simp only [mul_sum,← sum_add_distrib]
          exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by linarith only [h2, mul_le_mul_of_nonneg_left h1 ha0.le]

def quadFee (b y : ℝ) :=
  let z := y/3 + 1/10^8
  (3+y)/(2*b)*(6.015*z^2 + 0.009*z)

theorem quadFee_nonneg {b y : ℝ} (hb : 0 ≤ b) (hy : 0 ≤ y) : 0 ≤ quadFee b y := by
  unfold quadFee
  positivity

theorem quad_fee (hm : Measure P x w Z) (hS : S ⊆ P) {b₀ b y : ℝ}
    (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (hb' : b ≤ 1) (hy : 0 ≤ y) (ha : 0.01 ≤ b/(3+y))
    (h : ∀ p ∈ S, 0 ≤ b-3*x p ∧ b-3*x p ≤ y*x p) :
    (∑ p ∈ S, w p * fee (x p) (b-3*x p)) ≤ quadFee b₀ y := by
  let a := b/(3+y)
  let c := b/3
  let L := c-a+1/10^10
  have hbp := hb₀.trans_le hb
  have hap : 0 < a := by unfold a; positivity
  have hac : a ≤ c :=
    div_le_div_of_nonneg_left hbp.le (by norm_num) (by linarith)
  have hL : 0 ≤ L := by unfold L; linarith
  have hi : ∀ p ∈ S, a ≤ x p ∧ x p ≤ c := by
    intro p hp
    obtain ⟨h1,h2⟩ := h p hp
    constructor
    · exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    · unfold c; linarith
  have he : a*(3+y) = b := div_mul_cancel₀ _ (by positivity)
  have hw : L/a ≤ y/3 + 1/10^8 := by
    rw [div_le_iff₀ hap]
    change 0.01 ≤ a at ha
    unfold L c
    linarith only [he,ha]
  have hf := quad_affine hm hS ha hac (by unfold c; linarith) hi
  rw [show 3*c = b by unfold c; ring] at hf
  refine hf.trans ?_
  calc
    _ = (3+y)/(2*b)*(6.015*(L/a)^2 + 0.009*(L/a)) := by
      change (6.015*L^2+0.009*a*L)/(2*a^3) = _
      rw [show (3+y)/(2*b)=1/(2*a) by unfold a; field_simp]
      field_simp
    _ ≤ _ := by
      simp only [quadFee]
      gcongr

end Wang2.Tail
