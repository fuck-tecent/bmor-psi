import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace FiCircleParam
open Finset
variable {K : Type} [Field K]

def norm (z : K × K) := z.1 ^ 2 + z.2 ^ 2
def dot (w z : K × K) := w.1 * z.1 + w.2 * z.2
def det (w z : K × K) := w.1 * z.2 - w.2 * z.1
def pt (w : K × K) (t : K) : K × K :=
  ((w.1*(1-t^2) - 2*w.2*t)/(1+t^2),
   (w.2*(1-t^2) + 2*w.1*t)/(1+t^2))

lemma onCircle (w : K × K) {t : K} (ht : 1 + t^2 ≠ 0) :
    norm (pt w t) = norm w := by
  simp only [norm, pt]
  field_simp
  ring

lemma sep {w : K × K} (hw : norm w ≠ 0) (h2 : (2:K) ≠ 0) {t : K}
    (ht : 1 + t^2 ≠ 0) :
    norm w + dot w (pt w t) ≠ 0 := by
  have he : norm w + dot w (pt w t) = 2 * norm w / (1+t^2) := by
    simp only [norm, dot, pt]
    field_simp
    ring
  rw [he]
  exact div_ne_zero (mul_ne_zero h2 hw) ht

lemma recover {w : K × K} (hw : norm w ≠ 0) (h2 : (2:K) ≠ 0) {t : K}
    (ht : 1 + t^2 ≠ 0) :
    det w (pt w t) / (norm w + dot w (pt w t)) = t := by
  apply (div_eq_iff (sep hw h2 ht)).2
  simp only [norm, dot, det, pt]
  field_simp
  ring

lemma notAntipode {w : K × K} (hw : norm w ≠ 0) (h2 : (2:K) ≠ 0) {t : K}
    (ht : 1 + t^2 ≠ 0) : pt w t ≠ -w := by
  intro h
  apply sep hw h2 ht
  rw [h]
  simp only [norm, dot, Prod.fst_neg, Prod.snd_neg]
  ring

lemma onto {w z : K × K} (hw : norm w ≠ 0) (h2 : (2:K) ≠ 0)
    (hz : norm z = norm w) (hne : z ≠ -w) :
    ∃ t : K, 1+t^2 ≠ 0 ∧ pt w t = z := by
  let d := norm w + dot w z
  let e := det w z
  have hd : d^2 + e^2 = 2 * norm w * d := by
    unfold d e dot det
    unfold norm at hz ⊢
    linear_combination (w.1^2 + w.2^2) * hz
  have hx : norm w * z.1 = w.1 * (d - norm w) - w.2 * e := by
    unfold d e dot det norm
    ring
  have hy : norm w * z.2 = w.2 * (d - norm w) + w.1 * e := by
    unfold d e dot det norm
    ring
  have hd0 : d ≠ 0 := by
    intro h
    have he : e = 0 := by
      rw [h] at hd
      simpa using hd
    rw [h, he] at hx hy
    apply hne
    apply Prod.ext
    · apply mul_left_cancel₀ hw
      rw [hx, Prod.fst_neg]
      ring
    · apply mul_left_cancel₀ hw
      rw [hy, Prod.snd_neg]
      ring
  have hval : 1+(e/d)^2 = 2 * norm w / d := by
    field_simp
    linear_combination hd
  refine ⟨e/d, ?_, ?_⟩
  · rw [hval]
    exact div_ne_zero (mul_ne_zero h2 hw) hd0
  · apply Prod.ext
    · change (w.1*(1-(e/d)^2) - 2*w.2*(e/d))/(1+(e/d)^2) = z.1
      rw [hval, div_eq_iff (div_ne_zero (mul_ne_zero h2 hw) hd0)]
      have hsub : 1-(e/d)^2 = 2 - 2 * norm w / d := by
        linear_combination -hval
      rw [hsub]
      field_simp
      linear_combination -hx
    · change (w.2*(1-(e/d)^2) + 2*w.1*(e/d))/(1+(e/d)^2) = z.2
      rw [hval, div_eq_iff (div_ne_zero (mul_ne_zero h2 hw) hd0)]
      have hsub : 1-(e/d)^2 = 2 - 2 * norm w / d := by
        linear_combination -hval
      rw [hsub]
      field_simp
      linear_combination -hy


variable [Fintype K] [DecidableEq K]

lemma poleCard :
    (univ.filter fun t : K => ¬ (1 + t^2 ≠ 0)).card ≤ 2 := by
  let U := univ.filter fun t : K => ¬ (1 + t^2 ≠ 0)
  change U.card ≤ 2
  by_cases h : U.Nonempty
  · obtain ⟨a, ha⟩ := h
    have ha' : 1 + a^2 = 0 := not_not.mp (mem_filter.mp ha).2
    have sub : U ⊆ {a, -a} := by
      intro b hb
      have hb' : 1 + b^2 = 0 := not_not.mp (mem_filter.mp hb).2
      have he : b^2 = a^2 := add_left_cancel (hb'.trans ha'.symm)
      simpa only [mem_insert, mem_singleton] using (sq_eq_sq_iff_eq_or_eq_neg.mp he)
    exact (card_le_card sub).trans card_le_two
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp

lemma charBound (a : K) : |quadraticChar K a| ≤ (1 : ℤ) := by
  by_cases h : a = 0
  · simp [h]
  rcases quadraticChar_dichotomy h with hp | hn
  · simp [hp]
  · simp [hn]

lemma compareSums (h2 : (2:K) ≠ 0) (s : K) (w : K × K) (hs : s ≠ 0) (hw : norm w = s)
    (f : K × K → ℤ) (g : K → ℤ)
    (hf : ∀ z, |f z| ≤ 1) (hg : ∀ t, |g t| ≤ 1)
    (he : ∀ t : K, 1 + t^2 ≠ 0 → g t = f (pt w t)) :
    |(∑ z ∈ univ.filter (fun z => norm z = s), f z) - ∑ t, g t| ≤ 3 := by
  let C := univ.filter fun z : K × K => norm z = s
  let A := univ.filter fun t : K => 1 + t^2 ≠ 0
  let B := univ.filter fun t : K => ¬ (1 + t^2 ≠ 0)
  have hw0 : norm w ≠ 0 := hw.trans_ne hs
  have hw' : -w ∈ C := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simpa [norm] using hw
  have bij : ∑ t ∈ A, g t = ∑ z ∈ C.erase (-w), f z := by
    refine sum_bij (fun t _ => pt w t) ?_ ?_ ?_ ?_
    · intro t ht
      have hn : 1 + t^2 ≠ 0 := (mem_filter.mp ht).2
      exact mem_erase.mpr ⟨notAntipode hw0 h2 hn,
        mem_filter.mpr ⟨mem_univ _, (onCircle w hn).trans hw⟩⟩
    · intro u hu v hv huv
      have eu := recover hw0 h2 ((mem_filter.mp hu).2)
      have ev := recover hw0 h2 ((mem_filter.mp hv).2)
      rw [huv] at eu
      exact eu.symm.trans ev
    · intro z hz
      obtain ⟨hne, hmem⟩ := mem_erase.mp hz
      have hn : norm z = s := (mem_filter.mp hmem).2
      obtain ⟨t, ht, e⟩ := onto hw0 h2 (hn.trans hw.symm) hne
      exact ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩, e⟩
    · intro t ht
      exact he t (mem_filter.mp ht).2
  have split : ∑ t ∈ A, g t + ∑ t ∈ B, g t = ∑ t, g t :=
    sum_filter_add_sum_filter_not univ (fun t => 1 + t^2 ≠ 0) g
  have hb : |∑ t ∈ B, g t| ≤ 2 := by
    calc
      _ ≤ ∑ t ∈ B, |g t| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ B, (1:ℤ) := sum_le_sum fun t _ => hg t
      _ = (B.card : ℤ) := by simp
      _ ≤ 2 := by exact_mod_cast (poleCard (K := K))
  have ha := hf (-w)
  have hC := sum_erase_add C f hw'
  change |(∑ z ∈ C, f z) - ∑ t, g t| ≤ 3
  rw [abs_le] at ha hb ⊢
  omega

end FiCircleParam

open FiCircleParam in
theorem Conjectures.QuadraticPrimes.FiE1CircleParametrization : (∀ (p : ℕ) [Fact p.Prime], 2 < p →
let V := ZMod p × ZMod p
let N := fun x : V => x.1^2 + x.2^2
∀ a : ZMod p, a ≠ 0 →
let b := fun x : V => a / N x
let T : Polynomial (ZMod p) := Polynomial.X
let H := 1 + T^2
let R := fun (w : V) => Polynomial.C w.1 * (1-T^2) - Polynomial.C (2*w.2)*T
let S := fun (w : V) => Polynomial.C w.2 * (1-T^2) + Polynomial.C (2*w.1)*T
let G := fun (s : ZMod p) (w x : V) =>
  Polynomial.C (4*b x*a/s) * H^2 -
    (Polynomial.C (N x+s-b x-a/s)*H - Polynomial.C (2*x.1)*R w - Polynomial.C (2*x.2)*S w)^2
let D := fun (x z : V) => 4*b x*b z - (N (x-z)-b x-b z)^2
let χ := quadraticChar (ZMod p)
∀ s : ZMod p, s ≠ 0 → ∃ w : V, N w = s ∧ ∀ x y : V, N x ≠ 0 → N y ≠ 0 →
  |(∑ z ∈ Finset.univ.filter (fun z : V => N z = s), χ (D x z * D y z)) -
    (∑ t : ZMod p, χ ((G s w x * G s w y).eval t))| ≤ (3 : ℤ)) := by
  intro p hp hp2 V N a _ha b T H R S G D χ s hs
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h : ((2 : ℕ) : ZMod p).val = 2 := ZMod.val_natCast_of_lt hp2
    norm_num at h
    intro h0
    rw [h0, ZMod.val_zero] at h
    contradiction
  obtain ⟨c,d,hcd⟩ := ZMod.sq_add_sq p s
  let w : V := (c,d)
  have hw : norm w = s := hcd
  refine ⟨w, hw, ?_⟩
  intro x y _hx _hy
  refine compareSums h2 s w hs hw (fun z => χ (D x z * D y z))
    (fun t => χ ((G s w x * G s w y).eval t))
    (fun _ => charBound _) (fun _ => charBound _) ?_
  intro t ht
  let z := pt w t
  have hz : N z = s := (onCircle w ht).trans hw
  have hb : b z = a/s := by change a / N z = a/s; rw [hz]
  have hn (u : V) : N (u-z) = N u + s - 2*u.1*z.1 - 2*u.2*z.2 := by
    rw [← hz]
    change (u.1-z.1)^2+(u.2-z.2)^2 = u.1^2+u.2^2+(z.1^2+z.2^2) -
      2*u.1*z.1 - 2*u.2*z.2
    ring
  have hr : (1+t^2)*z.1 = w.1*(1-t^2) - 2*w.2*t := by
    simp only [z, pt]
    field_simp
  have hq : (1+t^2)*z.2 = w.2*(1-t^2) + 2*w.1*t := by
    simp only [z, pt]
    field_simp
  have hev (u : V) : (G s w u).eval t = (1+t^2)^2 * D u z := by
    simp only [G, R, S, T, H, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_X, D, hn, hb]
    rw [← hr, ← hq]
    simp only [div_eq_mul_inv]
    ring
  rw [Polynomial.eval_mul, hev, hev, mul_mul_mul_comm]
  change quadraticChar (ZMod p) (((1+t^2)^2 * (1+t^2)^2) * (D x z * D y z)) =
    quadraticChar (ZMod p) (D x z * D y z)
  rw [map_mul, map_mul, quadraticChar_sq_one' ht, one_mul, one_mul]
