import Mathlib

namespace Convex52
open Finset Filter Topology
noncomputable section
variable {n : ℕ} (a w : Fin n → ℝ)

def S (x : ℝ) := ∑ i, a i * Real.cosh (2*w i*x)
def D (x : ℝ) := ∑ i, a i * (Real.sinh (2*w i*x) * (2*w i))
def E (x : ℝ) := ∑ i, a i * ((Real.cosh (2*w i*x) * (2*w i)) * (2*w i))

lemma dS (x : ℝ) : HasDerivAt (S a w) (D a w x) x := by
  unfold S D
  apply HasDerivAt.fun_sum
  intro i _
  simpa only [mul_one] using (((hasDerivAt_id' x).const_mul (2*w i)).cosh.const_mul (a i))

lemma dD (x : ℝ) : HasDerivAt (D a w) (E a w x) x := by
  unfold D E
  apply HasDerivAt.fun_sum
  intro i _
  simpa only [mul_one] using
    ((((hasDerivAt_id' x).const_mul (2*w i)).sinh.mul_const (2*w i)).const_mul (a i))

lemma pos (ha : ∀ i, 0 ≤ a i) (hq : 0 < ∑ i, a i * (w i)^2)
    (x : ℝ) (hx : 0 < x) : ∑ i, a i < S a w x := by
  apply sum_lt_sum
  · intro i _
    exact le_mul_of_one_le_right (ha i) (Real.one_le_cosh _)
  obtain ⟨i,hp⟩ : ∃ i, 0 < a i * w i ^ 2 := by
    by_contra! hh
    exact (not_le_of_gt hq) (sum_nonpos (fun i _ => hh i))
  have hwi : w i ≠ 0 := by intro e;simp [e] at hp
  have hai : 0 < a i := lt_of_le_of_ne (ha i) (by intro e;simp [← e] at hp)
  exact ⟨i,mem_univ _,lt_mul_of_one_lt_right hai (Real.one_lt_cosh.mpr (by positivity))⟩

lemma cauchy (ha : ∀ i, 0 ≤ a i) (x : ℝ) (hs : 0 < S a w x) :
    (D a w x)^2*S a w x ≤ E a w x*((S a w x)^2-(∑ i,a i)^2) := by
  let r := ∑ i, a i / Real.cosh (2*w i*x)
  have h₁ : (∑ i, a i)^2 ≤ S a w x * r := by
    unfold S r
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro i _;exact mul_nonneg (ha i) (Real.cosh_pos _).le
    · intro i _;exact div_nonneg (ha i) (Real.cosh_pos _).le
    · intro i _
      apply le_of_eq
      have hc := Real.cosh_pos (2*w i*x)
      field_simp
  have e0 (i) : 0 ≤ a i * (Real.cosh (2*w i*x) * (2*w i) * (2*w i)) := by
    rw [mul_assoc _ (2*w i),← sq]
    exact mul_nonneg (ha i) (mul_nonneg (Real.cosh_pos _).le (sq_nonneg _))
  have he : 0 ≤ E a w x := sum_nonneg (fun i _ => e0 i)
  have h₂ : (D a w x)^2 ≤ E a w x * (S a w x - r) := by
    unfold D E S r
    rw [← sum_sub_distrib]
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun i _ => e0 i
    · intro i _
      exact sub_nonneg.mpr ((div_le_self (ha i) (Real.one_le_cosh _)).trans
        (le_mul_of_one_le_right (ha i) (Real.one_le_cosh _)))
    · intro i _
      apply le_of_eq
      have hc := Real.cosh_pos (2*w i*x)
      field_simp
      rw [Real.cosh_sq]
      ring
  calc
    _ ≤ E a w x * (S a w x - r) * S a w x := mul_le_mul_of_nonneg_right h₂ hs.le
    _ = E a w x * ((S a w x)^2 - S a w x*r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left h₁ _) he

lemma first {f : ℝ → ℝ} {x d m : ℝ} (hf : HasDerivAt f d x)
    (hf0 : 0 < f x) (hr : 0 < (f x)^2-m^2) :
    HasDerivAt (fun y => Real.log (f y+Real.sqrt ((f y)^2-m^2))/2)
      (d / Real.sqrt ((f x)^2-m^2) / 2) x := by
  have hr' := Real.sqrt_pos.mpr hr
  have hd := (((hf.pow 2).sub_const (m^2)).sqrt hr.ne')
  have hb := ((hf.add hd).log (by exact (add_pos hf0 hr').ne')).div_const 2
  convert hb using 1
  norm_num
  field_simp
  ring

lemma second {f g : ℝ → ℝ} {x e m : ℝ} (hf : HasDerivAt f (g x) x)
    (hg : HasDerivAt g e x) (hr : 0 < (f x)^2-m^2)
    (hb : (g x)^2*f x ≤ e*((f x)^2-m^2)) :
    0 ≤ deriv (fun y => g y / Real.sqrt ((f y)^2-m^2) / 2) x := by
  have hr' := Real.sqrt_pos.mpr hr
  have hd := (((hf.pow 2).sub_const (m^2)).sqrt hr.ne')
  have hq := ((hg.div hd hr'.ne').div_const 2).deriv
  simp only [Pi.pow_apply,Pi.div_apply,Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one] at hq
  rw [hq]
  apply div_nonneg _ (by norm_num)
  apply div_nonneg _ (sq_nonneg _)
  apply sub_nonneg.mpr
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ = 2*((g x)^2*f x) := by ring
    _ ≤ 2*(e*((f x)^2-m^2)) := by gcongr
    _ = e * Real.sqrt ((f x)^2-m^2) * (2 * Real.sqrt ((f x)^2-m^2)) := by
      conv_lhs => rw [← Real.sq_sqrt hr.le]
      ring

end
end Convex52

open Convex52 Filter Topology in
theorem Conjectures.TriangleLogSaving.Am52b : (open MeasureTheory in
open scoped Classical in
∀ (n : ℕ) (a w : Fin n → ℝ), (∀ i, 0 ≤ a i) →
let M := ∑ i, a i
let Q := ∑ i, a i*(w i)^2
0 < M → 0 < Q →
let S := fun y => ∑ i, a i*Real.cosh (2*w i*y)
let L := fun y => Real.log (S y+Real.sqrt ((S y)^2-M^2))/2
ContDiffOn ℝ 2 L (Set.Ioi 0) ∧ ∀ y : ℝ, 0 < y → 0 ≤ deriv (deriv L) y) := by
  intro n a w ha M Q hm hq S L
  have hpos (x : ℝ) (hx : 0 < x) : 0 < S x ∧ 0 < (S x)^2-M^2 := by
    have h : M < S x := Convex52.pos a w ha hq x hx
    exact ⟨hm.trans h, sub_pos.mpr (pow_lt_pow_left₀ h hm.le (by decide))⟩
  constructor
  · have hc : ContDiffOn ℝ 2 S (Set.Ioi 0) := by unfold S;fun_prop
    refine ((hc.add (((hc.pow 2).sub contDiffOn_const).sqrt ?_)).log ?_).div_const 2
    · exact fun x hx => (hpos x hx).2.ne'
    · exact fun x hx => (add_pos (hpos x hx).1 (Real.sqrt_pos.mpr (hpos x hx).2)).ne'
  intro x hx
  have hh : deriv L =ᶠ[𝓝 x] fun y => D a w y / Real.sqrt ((S y)^2-M^2) / 2 := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact (Convex52.first (dS a w y) (hpos y hy).1 (hpos y hy).2).deriv
  rw [hh.deriv_eq]
  exact second (dS a w x) (dD a w x) (hpos x hx).2 (cauchy a w ha x (hpos x hx).1)
