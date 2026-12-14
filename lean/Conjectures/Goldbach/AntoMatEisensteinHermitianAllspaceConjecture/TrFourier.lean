import Mathlib

namespace Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness

open Finset
open scoped ComplexConjugate BigOperators

noncomputable section

variable {N : ℕ} [NeZero N]

abbrev G (N : ℕ) := ZMod N

def E (f : G N → ℝ) : ℝ := (∑ x, f x) / (N : ℝ)

def C (f : G N → ℂ) : ℂ := (∑ x, f x) / (N : ℂ)

def ch (r x : G N) : ℂ := ZMod.stdAddChar (-(r * x))

def F (f : G N → ℝ) (r : G N) : ℂ := C (fun x => (f x : ℂ) * ch r x)

def P (a : G N → ℂ) (x : G N) : ℂ := ∑ r, a r * ch r x

lemma Enonneg {f : G N → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ E f :=
  div_nonneg (sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

lemma Emono {f g : G N → ℝ} (h : ∀ x, f x ≤ g x) : E f ≤ E g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

lemma Eadd (f g : G N → ℝ) : E (fun x => f x + g x) = E f + E g := by
  simp [E, sum_add_distrib, add_div]

lemma Esub (f g : G N → ℝ) : E (fun x => f x - g x) = E f - E g := by
  simp [E, sum_sub_distrib, sub_div]

lemma Emul (a : ℝ) (f : G N → ℝ) : E (fun x => a * f x) = a * E f := by
  simp [E, ← mul_sum]; ring

lemma Econst (a : ℝ) : E (fun _ : G N => a) = a := by
  simp [E, ZMod.card, NeZero.ne (N : ℝ)]

lemma Eshift (g : G N → ℝ) (n : G N) : E (fun x => g (n - x)) = E g := by
  unfold E
  congr 1
  exact Fintype.sum_equiv ((Equiv.neg (G N)).trans (Equiv.addLeft n)) _ _ (fun x => by simp [sub_eq_add_neg])

lemma Cof (f : G N → ℝ) : C (fun x => (f x : ℂ)) = (E f : ℂ) := by
  simp [C, E]

lemma Csum {ι : Type*} (s : Finset ι) (f : ι → G N → ℂ) :
    C (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, C (f i) := by
  simp only [C, ← sum_div]
  rw [sum_comm]

lemma Cmul (a : ℂ) (f : G N → ℂ) : C (fun x => a * f x) = a * C f := by
  simp [C, ← mul_sum]; ring

lemma Csub (f g : G N → ℂ) : C (fun x => f x - g x) = C f - C g := by
  simp [C, sum_sub_distrib, sub_div]

lemma cn (r x : G N) : ‖ch r x‖ = 1 := by
  simp [ch, ZMod.stdAddChar_apply]

lemma cconj (r x : G N) : conj (ch r x) = ch (-r) x := by
  unfold ch
  rw [show -(-r * x) = -(-(r * x)) by ring, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply,
    AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  simp

lemma csub (r s x : G N) : ch r x * conj (ch s x) = ch (r - s) x := by
  rw [cconj]
  unfold ch
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ring

lemma cflip (r x : G N) : ch r (-x) = conj (ch r x) := by
  rw [cconj]
  simp [ch]

lemma Fzero (f : G N → ℝ) : F f 0 = (E f : ℂ) := by
  simp [F, ch, C, E]

lemma Fone (r : G N) : F (fun _ => 1) r = if r = 0 then 1 else 0 := by
  classical
  by_cases h : r = 0
  · subst r; simp [Fzero, Econst]
  · simp only [F, C, ch, Complex.ofReal_one, one_mul, ← neg_mul]
    have z := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N (neg_ne_zero.mpr h))
    simp only [AddChar.mulShift_apply] at z
    rw [z, zero_div]
    simp [h]

lemma inversion (f : G N → ℝ) (x : G N) : P (F f) (-x) = (f x : ℂ) := by
  have hf (r : G N) : F f r = ZMod.dft (fun j => (f j : ℂ)) r / (N : ℂ) := by
    simp only [F, C, ch, ZMod.dft_apply, smul_eq_mul]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [mul_comm r j, mul_comm]
  simp only [P, hf, div_mul_eq_mul_div, ← sum_div]
  have e := congrFun (ZMod.dft_dft (fun j => (f j : ℂ))) (-x)
  rw [ZMod.dft_apply] at e
  simpa only [smul_eq_mul, neg_neg] using
    (show (∑ r, ZMod.dft (fun j => (f j : ℂ)) r * ch r (-x)) / (N : ℂ) = (f x : ℂ) by
      apply (div_eq_iff (NeZero.ne (N : ℂ))).2
      simpa only [ch, smul_eq_mul, neg_neg, mul_comm] using e)

lemma parseP (a : G N → ℂ) : E (fun x => ‖P a x‖ ^ 2) = ∑ r, ‖a r‖ ^ 2 := by
  classical
  have hgram : (E (fun x => ‖P a x‖ ^ 2) : ℂ) = ∑ r, ∑ s, a r * conj (a s) * F (fun _ => 1) (r - s) := by
    rw [← Cof]
    simp only [Complex.ofReal_pow, ← Complex.mul_conj', P, map_sum, map_mul, Finset.sum_mul_sum]
    calc C (fun x => ∑ r, ∑ s, a r * ch r x * (conj (a s) * conj (ch s x)))
        = C (fun x => ∑ r, ∑ s, (a r * conj (a s)) * ((1 : ℂ) * ch (r - s) x)) := by
          congr 1; funext x; refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
          rw [← csub]; ring
      _ = ∑ r, ∑ s, a r * conj (a s) * F (fun _ => 1) (r - s) := by
          rw [Csum]
          refine sum_congr rfl fun r _ => ?_
          rw [Csum]
          simp only [Cmul, F, Complex.ofReal_one]
  simp only [Fone, sub_eq_zero, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true,
    Complex.mul_conj'] at hgram
  exact_mod_cast hgram

lemma parseF (f : G N → ℝ) : (∑ r, ‖F f r‖ ^ 2) = E (fun x => (f x) ^ 2) := by
  rw [← parseP]
  unfold E
  congr 1
  rw [← Equiv.sum_comp (Equiv.neg (G N)) (fun x => ‖P (F f) x‖ ^ 2)]
  simp [inversion, Real.norm_eq_abs]

lemma boundF (f : G N → ℝ) (hf : ∀ x, 0 ≤ f x) (r : G N) : ‖F f r‖ ≤ E f := by
  unfold F C E
  rw [norm_div]
  simp only [Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact (norm_sum_le _ _).trans (sum_le_sum fun x _ => by
    simp [cn, Real.norm_eq_abs, abs_of_nonneg (hf x)])

end
end Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness
