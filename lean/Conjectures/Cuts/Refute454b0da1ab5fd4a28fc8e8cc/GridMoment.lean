import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.Base
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.LowerDefs
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.PrimeCounts

/-!
A small frequency has a large real part for a nonnegative prime measure.
At a fixed prime denominator the sum over all translates is supported only
at that prime, so deleting the zero translate forces large first moment.
-/
noncomputable section
namespace TFI
open Finset ZMod

namespace GridMoment

variable {J t : ℕ} [NeZero J]

private lemma nat_char (m : ℕ) :
    stdAddChar (m : ZMod J) =
      Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (m:ℂ) / J) := by
  simpa only [Int.cast_natCast] using (stdAddChar_coe (N := J) (m:ℤ))

private lemma re_char {m : ℕ} (hm : 6*m ≤ J) :
    1/2 ≤ (stdAddChar (m : ZMod J)).re := by
  have hJ := NeZero.pos J
  have he : 2 * (Real.pi:ℂ) * Complex.I * (m:ℂ) / J =
      ((2 * Real.pi * (m:ℝ) / J : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [nat_char, he, Complex.exp_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Real.exp_zero, one_mul]
  rw [← Real.cos_pi_div_three]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have hm' : 6 * (m:ℝ) ≤ J := by exact_mod_cast hm
  linarith [mul_le_mul_of_nonneg_left hm' Real.pi_pos.le]

private lemma char_lift (ht : 0 < t) (hd : t ∣ J) (u x : ℕ) :
    letI : NeZero t := ⟨ht.ne'⟩
    stdAddChar ((u:ZMod J) * ((J/t:ℕ):ZMod J) * (x:ZMod J)) =
      stdAddChar ((u:ZMod t) * (x:ZMod t)) := by
  let : NeZero t := ⟨ht.ne'⟩
  have hJ := NeZero.pos J
  rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, nat_char, nat_char]
  congr 1
  push_cast [Nat.cast_div hd (by exact_mod_cast ht.ne' : (t:ℂ) ≠ 0)]
  field_simp [show (J:ℂ) ≠ 0 by exact_mod_cast hJ.ne', show (t:ℂ) ≠ 0 by exact_mod_cast ht.ne']

private lemma sum_range_cast [NeZero t] (f : ZMod t → ℂ) :
    (∑ u ∈ range t, f u) = ∑ a : ZMod t, f a := by
  symm
  apply sum_bij' (fun (a : ZMod t) _ => a.val) (fun (u:ℕ) _ => (u:ZMod t))
  · exact fun a _ => mem_range.mpr a.val_lt
  · exact fun _ _ => mem_univ _
  · exact fun a _ => natCast_zmod_val a
  · intro u hu
    rw [val_natCast, Nat.mod_eq_of_lt (mem_range.mp hu)]
  · intro a _
    rw [natCast_zmod_val]

private lemma char_orth (ht : 0 < t) (hd : t ∣ J) (x : ℕ) :
    (∑ u ∈ range t, stdAddChar ((u:ZMod J) * ((J/t:ℕ):ZMod J) * (x:ZMod J))) =
      if t ∣ x then (t:ℂ) else 0 := by
  let : NeZero t := ⟨ht.ne'⟩
  simp_rw [char_lift ht hd]
  rw [sum_range_cast (fun a : ZMod t => stdAddChar (a * (x:ZMod t))),
    AddChar.sum_mulShift _ (isPrimitive_stdAddChar t), ZMod.card]
  simp only [natCast_eq_zero_iff]
  split <;> simp

variable {K q n : ℕ}

private lemma amp_upper (K x : ℕ) : wt K x ≤ 1 := by
  rw [wt, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)

private lemma amp_lower (hK : 0 < K) {x : ℕ} (hx : x ≤ K^78) : 1/4 ≤ wt K x := by
  calc
    1/4 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
    _ ≤ wt K x := by
      rw [wt, Real.exp_le_exp, le_div_iff₀ (by positivity), neg_one_mul, neg_le_neg_iff]
      exact_mod_cast hx

private lemma expanded (K x n : ℕ) (ht : 0 < t) (hd : t ∣ J) :
    (∑ u ∈ range t, (wt K x : ℂ) *
      stdAddChar (arcPoint J ⟨t,u,n⟩ * (x:ZMod J))) =
      ((wt K x : ℂ) * stdAddChar ((n:ZMod J) * (x:ZMod J))) *
        (if t ∣ x then (t:ℂ) else 0) := by
  rw [← char_orth ht hd, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  simp only [arcPoint, Nat.cast_add, Nat.cast_mul, add_mul, AddChar.map_add_eq_mul]
  ring

private lemma all_u (K q n : ℕ) (ht : t.Prime) (hd : t ∣ J) :
    ‖∑ u ∈ range t, F K q (arcPoint J ⟨t,u,n⟩)‖ ≤ (t:ℝ) := by
  unfold F
  rw [sum_comm]
  simp_rw [expanded K _ n ht.pos hd]
  have kill (x : ℕ) (hx : x ∈ P K q) (he : x ≠ t) : ¬t ∣ x :=
    mt ((Nat.prime_dvd_prime_iff_eq ht (mem_filter.mp hx).2.1).mp) (Ne.symm he)
  by_cases h : t ∈ P K q
  · rw [sum_eq_single_of_mem t h (fun x hx he => by rw [ite_eq_right (kill x hx he), mul_zero])]
    rw [ite_eq_left (dvd_refl t), norm_mul, norm_mul,
      Complex.norm_of_nonneg (show 0 ≤ wt K t from (Real.exp_pos _).le),
      stdAddChar_apply, Circle.norm_coe, mul_one, Complex.norm_natCast]
    exact mul_le_of_le_one_left (by positivity) (amp_upper _ _)
  · rw [sum_eq_zero, norm_zero]
    · exact Nat.cast_nonneg _
    intro x hx
    rw [ite_eq_right (kill x hx (fun he => h (he ▸ hx))), mul_zero]

private lemma small_phase (hn : n ∈ range (width K J)) {x : ℕ} (hx : x ∈ P K q) :
    1/2 ≤ (stdAddChar ((n:ZMod J) * (x:ZMod J))).re := by
  rw [← Nat.cast_mul]
  apply re_char
  have hxn := (mem_Icc.mp (mem_filter.mp hx).1).2
  calc
    6*(n*x) = n*(6*x) := by ring
    _ ≤ (J / (16*K^80))*(16*K^80) := Nat.mul_le_mul (mem_range.mp hn).le (by omega)
    _ ≤ J := Nat.div_mul_le_self _ _

private lemma zero_u (hK : 0 < K) (hn : n ∈ range (width K J)) (q : ℕ) :
    (((P K q).filter (fun x => x ≤ K^78)).card:ℝ) * (1/8) ≤
      ‖F K q (n:ZMod J)‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [F, Complex.re_sum, ← nsmul_eq_mul, ← sum_const]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun x : ℕ => x ≤ K^78) (P K q)) ?_)
  · apply sum_le_sum
    intro x hx
    have h₁ := amp_lower hK (mem_filter.mp hx).2
    have h₂ := small_phase hn (mem_filter.mp hx).1
    exact le_trans (by norm_num) (mul_le_mul h₁ h₂ (by norm_num)
      (show 0 ≤ wt K x from (Real.exp_pos _).le))
  · intro x hx _
    exact mul_nonneg (Real.exp_pos _).le (le_trans (by norm_num) (small_phase hn hx))

private lemma triangle (K q n : ℕ) (ht : t.Prime) (hd : t ∣ J) :
    ‖F K q (n:ZMod J)‖ ≤ (t:ℝ) + ∑ u ∈ Ico 1 t, ‖F K q (arcPoint J ⟨t,u,n⟩)‖ := by
  let g := fun u : ℕ => F K q (arcPoint J ⟨t,u,n⟩)
  have he : F K q (n:ZMod J) = (∑ u ∈ range t, g u) - ∑ u ∈ Ico 1 t, g u := by
    rw [sum_range_eq_add_Ico g ht.pos, add_sub_cancel_right]
    simp only [g, arcPoint, zero_mul, zero_add]
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add (all_u K q n ht hd) (norm_sum_le _ _))

private lemma t_small (hK : 10000 ≤ K) (ht : t ∈ Ts K) :
    (t:ℝ) ≤ (K:ℝ)^78 / (5000 * Real.log K) := by
  have hk : (10000:ℝ) ≤ K := by exact_mod_cast hK
  have hk' : (1:ℝ) < K := by linarith
  have hlog := Real.log_pos hk'
  have ht' : (t:ℝ) ≤ 2*(K:ℝ)^35 := by exact_mod_cast (mem_Icc.mp (mem_filter.mp ht).1).2
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ 2*(K:ℝ)^35 * (5000*K) := by
      gcongr
      linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hk')]
    _ = 10000*(K:ℝ)^36 := by ring
    _ ≤ (K:ℝ)*(K:ℝ)^36 := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = (K:ℝ)^37 := by ring
    _ ≤ (K:ℝ)^78 := pow_le_pow_right₀ hk'.le (by decide)

end GridMoment
open GridMoment Filter

theorem arc_row : ∀ᶠ K : ℕ in atTop, ∀ (q J:ℕ) [Fact q.Prime] [NeZero J],
    K^20 ≤ q → q ≤ 2*K^20 → ∀ t∈Ts K, t ∣ J → ∀ n∈range (width K J),
    (K:ℝ)^78 / (5000 * Real.log K) ≤ ∑ u ∈ Ico 1 t, ‖F K q (arcPoint J ⟨t,u,n⟩)‖ := by
  filter_upwards [card_P_small, eventually_ge_atTop 10000] with K hcard hK
  intro q J _ _ _ _ t ht hd n hn
  have h₁ := zero_u (by omega : 0 < K) hn q
  have h₂ := triangle K q n (mem_filter.mp ht).2 hd
  have h₃ := t_small hK ht
  have h₄ := hcard q
  rw [← div_div, div_right_comm] at h₃ h₄ ⊢
  linarith only [h₁, h₂, h₃, h₄, Nat.cast_nonneg (α := ℝ) t]

end TFI
