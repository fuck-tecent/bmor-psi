import Conjectures.Goldbach.Anon07Local.Base333

noncomputable section
open Finset Filter Real MeasureTheory AllScalesEPSElliott
open scoped Classical SchwartzMap FourierTransform ComplexConjugate
namespace Sq333

namespace MinorGram

def wave (a b : ℝ) (n : ℕ) := P a n * additiveChar b (n:ℤ)

lemma unit (a b : ℝ) (n : ℕ) : ‖wave a b n‖ = 1 := by
  simp [wave,P,norm_additiveChar]

lemma twist (a b : ℝ) (X h : ℕ) :
    ‖∑ n ∈ Icc 1 X, wave a b n * conj (wave a b (n+h))‖ =
    ‖∑ n ∈ Icc 1 X, P a n * conj (P a (n+h))‖ := by
  have he (n : ℕ) : additiveChar b (↑(n+h:ℕ)) =
      additiveChar b n * additiveChar b h := by
    unfold additiveChar
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hc (n : ℕ) : additiveChar b n * conj (additiveChar b n) = 1 := by
    rw [Complex.mul_conj,← Complex.sq_norm,norm_additiveChar]
    norm_num
  have hsum :
      ∑ n ∈ Icc 1 X, wave a b n * conj (wave a b (n+h)) =
      (∑ n ∈ Icc 1 X, P a n * conj (P a (n+h))) * conj (additiveChar b h) := by
    rw [sum_mul]
    refine sum_congr rfl (fun n _ => ?_)
    unfold wave
    rw [he, map_mul, map_mul]
    calc
      _ = P a n * conj (P a (n+h)) * conj (additiveChar b h) *
          (additiveChar b n * conj (additiveChar b n)) := by ring
      _ = _ := by rw [hc,mul_one]
  rw [hsum,norm_mul,Complex.norm_conj,norm_additiveChar,mul_one]

theorem shift_cost (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ = 1) (X h : ℕ) :
    ‖(∑ n ∈ Icc 1 X, f (n+h)) - ∑ n ∈ Icc 1 X, f n‖ ≤ 2*(h:ℝ) := by
  let g := fun i => f (1+i)
  have e : (∑ n ∈ Icc 1 X, f (n+h)) - ∑ n ∈ Icc 1 X, f n =
      (∑ n ∈ range h, g (X+n)) - ∑ n ∈ range h, g n := by
    have eq : (∑ n ∈ range X, g n) + (∑ n ∈ range h, g (X+n)) =
        (∑ n ∈ range h, g n) + ∑ n ∈ range X, g (h+n) := by
      rw [← sum_range_add,← sum_range_add,Nat.add_comm X h]
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, sum_Ico_eq_sum_range,
      Nat.add_sub_cancel]
    have he (n : ℕ) : f (1+n+h) = g (h+n) := by unfold g; congr 1; omega
    simp only [he]
    change (∑ n ∈ range X, g (h+n)) - ∑ n ∈ range X, g n = _
    linear_combination -eq
  rw [e]
  refine (norm_sub_le ..).trans ?_
  have hg (n : ℕ) : ‖g n‖ = 1 := hf _
  calc
    _ ≤ ∑ n ∈ range h, ‖g (X+n)‖ + ∑ n ∈ range h, ‖g n‖ := by
      exact add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ = _ := by simp [hg,two_mul]

variable {X H : ℕ} {f : ℕ → ℂ}

def pair (f : ℕ → ℂ) (X i j : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 X, (f (n+i) * conj (f (n+j))).re

lemma pair_swap (i j : ℕ) : pair f X i j = pair f X j i := by
  refine sum_congr rfl fun n _ => ?_
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

lemma pair_off (hf : ∀ n, ‖f n‖ = 1)
    (hc : ∀ h : ℕ, 1 ≤ h → h ≤ H →
      ‖∑ n ∈ Icc 1 X, f n * conj (f (n+h))‖ ≤ (X:ℝ)/H)
    (hX : 2*(H:ℝ)^2 ≤ X) (hH : 0 < H) {i j : ℕ} (hij : i < j) (hj : j < H) :
    pair f X i j ≤ 2*((X:ℝ)/H) := by
  let g (n : ℕ) := f n * conj (f (n+(j-i)))
  have hg (n : ℕ) : ‖g n‖ = 1 := by simp [g,hf]
  have he : pair f X i j = (∑ n ∈ Icc 1 X, g (n+i)).re := by
    rw [Complex.re_sum]
    refine sum_congr rfl fun n _ => ?_
    unfold g
    rw [show n+i+(j-i)=n+j by omega]
  have hi : (i:ℝ) ≤ H := by exact_mod_cast (hij.trans hj).le
  have hb : 2*(i:ℝ) ≤ (X:ℝ)/H := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg H (α:=ℝ))]
  rw [he]
  refine (Complex.re_le_norm _).trans ?_
  have ht := norm_sub_norm_le (∑ n ∈ Icc 1 X, g (n+i)) (∑ n ∈ Icc 1 X, g n)
  have hh : ‖∑ n ∈ Icc 1 X, g n‖ ≤ (X:ℝ)/H := hc (j-i) (by omega) (by omega)
  linarith [shift_cost g hg X i]

lemma pair_sum (hf : ∀ n, ‖f n‖ = 1)
    (hc : ∀ h : ℕ, 1 ≤ h → h ≤ H →
      ‖∑ n ∈ Icc 1 X, f n * conj (f (n+h))‖ ≤ (X:ℝ)/H)
    (hX : 2*(H:ℝ)^2 ≤ X) (hH : 0 < H) (i : ℕ) (hi : i ∈ range H) :
    ∑ j ∈ range H, pair f X i j ≤ 3*(X:ℝ) := by
  have hd : pair f X i i = X := by
    simp [pair,Complex.mul_conj,← Complex.sq_norm,hf,Nat.card_Icc]
  calc
    _ ≤ ∑ j ∈ range H, ((if i = j then (X:ℝ) else 0) + 2*((X:ℝ)/H)) := by
      refine sum_le_sum fun j hj => ?_
      split
      · next e => subst j; rw [hd]; exact le_add_of_nonneg_right (by positivity)
      · next e =>
        rw [zero_add]
        rcases lt_or_gt_of_ne e with h | h
        · exact pair_off hf hc hX hH h (mem_range.mp hj)
        · rw [pair_swap]; exact pair_off hf hc hX hH h (mem_range.mp hi)
    _ = _ := by
      rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
      simp only [sum_ite_eq,hi, ↓reduceIte]
      have hH' : (H:ℝ) ≠ 0 := by positivity
      field_simp
      ring


def groupSum (f : ℕ → ℂ) (H n : ℕ) := ∑ i ∈ range H, f (n+i)

lemma group_energy (hf : ∀ n, ‖f n‖ = 1)
    (hc : ∀ h : ℕ, 1 ≤ h → h ≤ H →
      ‖∑ n ∈ Icc 1 X, f n * conj (f (n+h))‖ ≤ (X:ℝ)/H)
    (hX : 2*(H:ℝ)^2 ≤ X) (hH : 0 < H) :
    ∑ n ∈ Icc 1 X, ‖groupSum f H n‖^2 ≤ (H:ℝ) * (3*X) := by
  have row (n : ℕ) : ‖groupSum f H n‖^2 =
      ∑ i ∈ range H, ∑ j ∈ range H, (f (n+i) * conj (f (n+j))).re := by
    have eq : ‖groupSum f H n‖^2 = (groupSum f H n * conj (groupSum f H n)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    rw [eq,groupSum,map_sum,sum_mul,Complex.re_sum]
    exact sum_congr rfl fun i _ => by rw [mul_sum,Complex.re_sum]
  simp_rw [row]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ range H, 3*(X:ℝ) := by
      refine sum_le_sum (fun i hi => ?_)
      rw [sum_comm]
      exact pair_sum hf hc hX hH i hi
    _ = _ := by simp

lemma grouped (hf : ∀ n, ‖f n‖ = 1)
    (hc : ∀ h : ℕ, 1 ≤ h → h ≤ H →
      ‖∑ n ∈ Icc 1 X, f n * conj (f (n+h))‖ ≤ (X:ℝ)/H)
    (hX : 2*(H:ℝ)^2 ≤ X) (hH : 0 < H) :
    ‖∑ n ∈ Icc 1 X, groupSum f H n‖^2 ≤ 3 * (H:ℝ) * (X:ℝ)^2 := by
  have hcs := sum_mul_sq_le_sq_mul_sq (Icc 1 X) (fun _ => (1:ℝ))
    (fun n => ‖groupSum f H n‖)
  simp only [one_mul, one_pow, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    mul_one] at hcs
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (hcs.trans ?_)
  exact (mul_le_mul_of_nonneg_left (group_energy hf hc hX hH)
    (Nat.cast_nonneg X (α:=ℝ))).trans_eq (by ring)

lemma compare (hf : ∀ n, ‖f n‖ = 1) (X H : ℕ) :
    (H:ℝ) * ‖∑ n ∈ Icc 1 X, f n‖ ≤
      ‖∑ n ∈ Icc 1 X, groupSum f H n‖ + 2*(H:ℝ)^2 := by
  let S := ∑ n ∈ Icc 1 X, f n
  let G := ∑ n ∈ Icc 1 X, groupSum f H n
  have hs : G - H • S =
      ∑ i ∈ range H, ((∑ n ∈ Icc 1 X, f (n+i)) - S) := by
    unfold G groupSum
    rw [sum_comm,sum_sub_distrib,sum_const,card_range]
  have he : ‖G - H • S‖ ≤ 2*(H:ℝ)^2 := by
    rw [hs]
    refine (norm_sum_le ..).trans ?_
    calc
      _ ≤ ∑ _i ∈ range H, 2*(H:ℝ) := by
        refine sum_le_sum fun i hi => (shift_cost f hf X i).trans ?_
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_range.mp hi).le) (by norm_num)
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring
  have hh := norm_sub_norm_le (H • S) G
  have hn : ‖H • S‖ = (H:ℝ)*‖S‖ := by rw [nsmul_eq_mul,norm_mul,Complex.norm_natCast]
  rw [hn,norm_sub_rev] at hh
  exact (sub_le_iff_le_add'.mp (hh.trans he))

lemma finish {Y : ℝ} (hy : 1 ≤ Y) (hwide : 12*Y^2 ≤ (H:ℝ))
    (hf : ∀ n, ‖f n‖ = 1)
    (hc : ∀ h : ℕ, 1 ≤ h → h ≤ H →
      ‖∑ n ∈ Icc 1 X, f n * conj (f (n+h))‖ ≤ (X:ℝ)/H)
    (hX : 2*(H:ℝ)^2 ≤ X) (hH : 0 < H) :
    ‖∑ n ∈ Icc 1 X, f n‖ ≤ (X:ℝ) / Y := by
  let G := ∑ n ∈ Icc 1 X, groupSum f H n
  have hYp : 0 < Y := by linarith
  have hG : ‖G‖ * (2*Y) ≤ (H:ℝ)*X := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    calc
      _ ≤ 3 * (H:ℝ) * (X:ℝ)^2 * (2*Y)^2 :=
        mul_le_mul_of_nonneg_right (grouped hf hc hX hH) (sq_nonneg _)
      _ = 12*Y^2 * ((H:ℝ) * (X:ℝ)^2) := by ring
      _ ≤ (H:ℝ) * ((H:ℝ) * (X:ℝ)^2) :=
        mul_le_mul_of_nonneg_right hwide (by positivity)
      _ = _ := by ring
  have hs : 2 * Y ≤ (H:ℝ) := by nlinarith
  have he : (2*(H:ℝ)^2)*(2*Y) ≤ (H:ℝ)*X :=
    (mul_le_mul hX hs (by positivity) (by positivity)).trans_eq (mul_comm _ _)
  have hu := mul_le_mul_of_nonneg_right (compare hf X H) (by positivity : 0 ≤ 2*Y)
  change (H:ℝ) * ‖∑ n ∈ Icc 1 X, f n‖ * (2*Y) ≤ (‖G‖ + 2*(H:ℝ)^2) * (2*Y) at hu
  rw [le_div_iff₀ hYp]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (H:ℝ))
  linarith only [hu,he,hG]

end MinorGram
end Sq333
end
