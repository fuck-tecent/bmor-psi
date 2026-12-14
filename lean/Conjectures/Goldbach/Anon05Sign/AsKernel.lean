import Conjectures.Goldbach.Anon05Sign.AsTwist
import Conjectures.Goldbach.Anon05Sign.AsSBilin
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical ComplexConjugate
noncomputable section
namespace As05


open Conjectures.Goldbach.Anon05Sign_aux

abbrev AxisIndex := ℤ × ℤ
def axes (a : ℕ) : Finset AxisIndex := Icc 1 (a:ℤ) ×ˢ Icc 1 (a:ℤ)
def offset (k : G) (p : AxisIndex) : G := k * p.1 * p.2

lemma card_axes (a : ℕ) : (↑(axes a).card : ℝ) = (a:ℝ)^2 := by
  simp [axes,card_product,Int.card_Icc,sq]

lemma offset_norm {a : ℕ} (k : G) {p : AxisIndex} (hp : p ∈ axes a) :
    ‖ι (offset k p)‖ ≤ ‖ι k‖ * (a:ℝ)^2 := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  have h {n : ℤ} (hn : n ∈ Icc 1 (a:ℤ)) : |(n:ℝ)| ≤ (a:ℝ) := by
    obtain ⟨hn,ha⟩ := mem_Icc.mp hn
    rw [abs_of_nonneg (by exact_mod_cast (show 0 ≤ n by omega) : (0:ℝ) ≤ n)]
    exact_mod_cast ha
  rw [offset,map_mul,map_mul,map_intCast,map_intCast,norm_mul,norm_mul,
    Complex.norm_intCast,Complex.norm_intCast,mul_assoc,sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (h h₁) (h h₂) (abs_nonneg _) (by positivity))
    (norm_nonneg _)

lemma offset_eq (z k : G) (p : AxisIndex) (hz : z ≠ 0) (hk : k ≠ 0) :
    ι (offset k p + z) = ι z * (1 + (p.1:ℂ)*p.2 / (ι z / ι k)) := by
  rw [offset,map_add,map_mul,map_mul,map_intCast,map_intCast]
  have hz' := map_nz hz
  have hk' := map_nz hk
  field_simp
  ring

lemma wave_offset {q : G} {χ : Fn} {m : ℤ} (h : Twist q χ m) (t : ℝ)
    {z k : G} (hz : z ≠ 0) (hk : k ≠ 0) (hq : q ∣ k) (p : AxisIndex)
    (hp : ‖ι (offset k p)‖ < ‖ι z‖) :
    wave χ m t (offset k p + z) = wave χ m t z *
      rot (freq m t) (1 + (p.1:ℂ)*p.2 / (ι z / ι k)) := by
  have hn : offset k p + z ≠ 0 := by
    intro he
    rw [eq_neg_of_add_eq_zero_left he,map_neg,norm_neg] at hp
    exact (lt_irrefl _) hp
  have hd : q ∣ offset k p + z - z := by
    rw [add_sub_cancel_right,offset]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hq _) _
  have hy := map_nz hn
  rw [offset_eq z k p hz hk] at hy
  rw [wave,ite_eq_right hn,wave,ite_eq_right hz,h.periodic _ _ hd,offset_eq z k p hz hk,
    rot_mul m t (map_nz hz) (right_ne_zero_of_mul hy),mul_assoc]

def KernelAt (D : ℝ) : Prop := ∀ (ξ w : ℂ) (a : ℕ),
    D^18 ≤ ‖ξ‖ → ‖ξ‖ ≤ Real.exp ((Real.log D)^(1.01:ℝ)) →
    D ≤ ‖w‖ → ‖w‖ ≤ 2*D → ‖w‖/2 ≤ |w.im| →
    D^(1/3:ℝ) ≤ (a:ℝ) → (a:ℝ) ≤ D^(0.375:ℝ) →
    ‖∑ p ∈ axes a, rot ξ (1 + (p.1:ℂ)*p.2 / w)‖ ≤
      (a:ℝ)^2 * Real.exp (-Real.sqrt (Real.log D))

theorem kernels : ∀ᶠ D : ℝ in atTop, KernelAt D := as_bilin

lemma single_shift {q : G} {χ : Fn} {m : ℤ} (h : Twist q χ m) (t : ℝ)
    {z k : G} (hz : z ≠ 0) (hk : k ≠ 0) (hq : q ∣ k) {a : ℕ}
    (hd : ‖ι k‖*(a:ℝ)^2 < ‖ι z‖) {E : ℝ}
    (hs : ‖∑ p ∈ axes a, rot (freq m t) (1 + (p.1:ℂ)*p.2 / (ι z / ι k))‖ ≤ E) :
    ‖∑ p ∈ axes a, wave χ m t (offset k p + z)‖ ≤ E := by
  have he := sum_congr (s₁ := axes a) rfl (fun p hp =>
    wave_offset h t hz hk hq p ((offset_norm k hp).trans_lt hd))
  rw [he, ← mul_sum,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (wave_bound h t z)).trans hs

end As05
