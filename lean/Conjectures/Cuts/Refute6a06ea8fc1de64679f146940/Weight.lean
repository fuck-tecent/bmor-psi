import Mathlib

namespace GU
noncomputable section
open Finset
variable {p : ℕ} [Fact p.Prime]

private def win (m p : ℕ) : Finset (ZMod p) :=
  (Icc (-((2*p/m : ℕ) : ℤ)) ((2*p/m : ℕ) : ℤ)).image (fun z : ℤ => (z : ZMod p))

def weight (m : ℕ) (b : ZMod p) : ℝ :=
  if b ∈ win m p then 1 else 1/(m:ℝ)

omit [Fact p.Prime] in
theorem weight_ge (m : ℕ) (hm : 2 ≤ m) (b : ZMod p) : 1/(m:ℝ) ≤ weight m b := by
  unfold weight
  split
  · exact div_le_self (by norm_num) (by exact_mod_cast (show 1 ≤ m by omega))
  · exact le_rfl

theorem weight_sum (m : ℕ) (hm : 2 ≤ m) (hp : 100*m^3 ≤ p) :
    (∑ b : ZMod p, weight m b) ≤ (p:ℝ) * (10 / (m:ℝ)) := by
  have hmp : m ≤ p := by
    have := Nat.pow_le_pow_right (by omega : 0 < m) (show 1 ≤ 3 by decide)
    rw [pow_one] at this
    omega
  have hc : (win m p).card ≤ 2*(2*p/m) + 1 := by
    unfold win
    apply card_image_le.trans
    rw [Int.card_Icc]
    omega
  have hb : (win m p).card*m ≤ 5*p := by
    have h := Nat.div_mul_le_self (2*p) m
    refine (Nat.mul_le_mul_right m hc).trans ?_
    rw [Nat.add_mul, one_mul, Nat.mul_assoc]
    omega
  have hb' : ((win m p).card : ℝ)*m ≤ 5*(p:ℝ) := by exact_mod_cast hb
  have hm0 : 0 < (m:ℝ) := by positivity
  calc
    _ ≤ ∑ b : ZMod p, ((if b ∈ win m p then (1:ℝ) else 0) + 1/(m:ℝ)) := by
      apply sum_le_sum
      intro b _
      unfold weight
      split <;> simp
    _ = ((win m p).card : ℝ) + p*(1/(m:ℝ)) := by
      rw [sum_add_distrib, ← sum_filter]
      simp [ZMod.card]
    _ ≤ _ := by
      field_simp
      linarith [show 0 ≤ (p:ℝ) by positivity]

private theorem in_win (m : ℕ) (hm : 2 ≤ m) (z : ℤ)
    (h : |(z:ℝ)| * (m:ℝ) ≤ 2*(p:ℝ)) : (z : ZMod p) ∈ win m p := by
  have h' : z.natAbs * m ≤ 2*p := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs] at h
    exact_mod_cast h
  have hb := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr h'
  exact mem_image.mpr ⟨z,mem_Icc.mpr (by omega),rfl⟩

theorem weight_near (m : ℕ) (hm : 2 ≤ m) (hp : 100*m^3 ≤ p)
    (h b : ZMod p) (H k : ℤ) (he : (H : ZMod p) = h) (hH : |H| ≤ (p:ℤ))
    (hk : |(((H:ℝ)/m - b.val)/p) - k| < (m:ℝ)/p) :
    1 ≤ weight m b ∧ 1 ≤ weight m ((m : ZMod p)*b - h) := by
  let z : ℤ := b.val + (p:ℤ)*k
  have ez : (z : ZMod p) = b := by simp [z]
  have hm0 : 0 < (m:ℝ) := by positivity
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hmp : (m:ℝ)^3 ≤ p := by exact_mod_cast (show m^3 ≤ p by omega)
  have hm2 : (m:ℝ)^2 ≤ p := (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ m by omega) : (1:ℝ) ≤ m)
    (show 2 ≤ 3 by decide)).trans hmp
  have herr : |(H:ℝ) - (m:ℝ)*z| < (m:ℝ)^2 := by
    rw [abs_lt] at hk ⊢
    unfold z
    push_cast
    constructor
    · have h₁ := hk.1
      field_simp at h₁
      linarith
    · have h₂ := hk.2
      field_simp at h₂
      linarith
  have h1 : (z : ZMod p) ∈ win m p := by
    apply in_win m hm
    have hH' : |(H:ℝ)| ≤ p := by exact_mod_cast hH
    rw [← abs_of_pos hm0, ← abs_mul, abs_le]
    rw [abs_lt] at herr
    rw [abs_le] at hH'
    constructor <;> nlinarith
  have h2 : (((m:ℤ)*z-H : ℤ) : ZMod p) ∈ win m p := by
    apply in_win m hm
    push_cast
    rw [abs_sub_comm]
    have h3 := mul_le_mul_of_nonneg_right herr.le hm0.le
    nlinarith
  rw [ez] at h1
  rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ez, he] at h2
  simp [weight, h1, h2]
end
end GU
