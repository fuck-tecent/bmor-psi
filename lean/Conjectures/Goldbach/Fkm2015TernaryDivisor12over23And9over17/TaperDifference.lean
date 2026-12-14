import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.TaperDecay

/-!
Differences of consecutive Fourier samples of a modulated trapezoid.
The relevant scale is the quotient of the modulus by the physical width.
We estimate the same difference both trivially and after two differences
in the physical variable.
-/
noncomputable section
namespace Dwork.FKM.Taper
open Finset Dwork.Tau

private lemma expo_scale (ξ ζ x : ℝ) : ‖expo (ξ*x) - expo (ζ*x)‖ ≤ 8 * |x| * |ξ-ζ| := by
  apply (expo_diff _ _).trans_eq
  rw [← sub_mul, abs_mul]
  ring

theorem hat_lip {T : ℝ} (hT : 1/2 ≤ T) (ξ ζ : ℝ) :
    ‖hat T ξ - hat T ζ‖ ≤ 96*T^2*|ξ-ζ| := by
  have ht : 0 < T := by linarith
  rw [hat,hat, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ band T, 16*T*|ξ-ζ| := by
      refine sum_le_sum fun x hx => ?_
      rw [← mul_sub, norm_mul,Complex.norm_real,Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (norm_nonneg _) (chi_abs_le_one ht x)).trans
        ((expo_scale _ _ _).trans ?_)
      have h := (mem_band ht).mp hx
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (band_card_le hT) (by positivity)).trans_eq (by ring)

private lemma second_lip {T : ℝ} (hT : 1/2 ≤ T) (ξ ζ : ℝ) :
    ‖(dist ξ:ℂ)^2 * hat T ξ - (dist ζ:ℂ)^2 * hat T ζ‖ ≤ 256*|ξ-ζ| := by
  have ht : 0 < T := by linarith
  rw [← transform_second ht, ← transform_second ht, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x ∈ ext T, |second T x| * (32*T*|ξ-ζ|) := by
      refine sum_le_sum fun x hx => ?_
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((expo_scale _ _ _).trans ?_) (abs_nonneg _)
      have h := ext_bound hT hx
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      apply (mul_le_mul_of_nonneg_right (second_le ht _) (by positivity)).trans_eq
      field_simp
      ring

private lemma symbol_lip {T ξ ζ : ℝ} (hT : 1/2 ≤ T) (hd : |ξ-ζ| *T ≤ 1) :
    ‖((dist ζ:ℂ)^2 - (dist ξ:ℂ)^2)*hat T ζ‖ ≤ 512*|ξ-ζ| := by
  have ht : 0 < T := by linarith
  have hdif := dist_diff ξ ζ
  have hm : dist ξ + dist ζ ≤ 2*dist ζ + 8*|ξ-ζ| := by
    linarith [(abs_le.mp hdif).2]
  have hh : (dist ξ + dist ζ) * ‖hat T ζ‖ ≤ 64 := by
    refine (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans ?_
    have hb := mul_le_mul_of_nonneg_left (norm_hat_le hT ζ) (abs_nonneg (ξ-ζ))
    linarith [decay_lin hT ζ]
  rw [norm_mul, norm_sub_rev, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_sub_sq,
    abs_mul, abs_of_nonneg (add_nonneg (dist_nonneg ξ) (dist_nonneg ζ)),
    mul_comm (dist ξ+dist ζ),mul_assoc]
  exact (mul_le_mul hdif hh (mul_nonneg (add_nonneg (dist_nonneg _) (dist_nonneg _))
    (norm_nonneg _)) (by positivity)).trans_eq (by ring)

theorem hat_weighted_lip {T ξ ζ : ℝ} (hT : 1/2 ≤ T) (hd : |ξ-ζ| *T ≤ 1) :
    dist ξ^2 * ‖hat T ξ - hat T ζ‖ ≤ 768*|ξ-ζ| := by
  have e : ((dist ξ:ℂ)^2) * (hat T ξ - hat T ζ) =
      ((dist ξ:ℂ)^2 * hat T ξ - (dist ζ:ℂ)^2 * hat T ζ) +
      ((dist ζ:ℂ)^2 - (dist ξ:ℂ)^2)*hat T ζ := by ring
  have h := (norm_add_le _ _).trans (add_le_add (second_lip hT ξ ζ) (symbol_lip hT hd))
  rw [← e, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (dist_nonneg _)] at h
  exact h.trans_eq (by ring)

private lemma max_lip (x y : ℝ) : |max x 0 - max y 0| ≤ |x-y| := by
  rw [abs_le]
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  all_goals simp only [max_eq_left, max_eq_right, hx, hy]
  all_goals constructor <;> linarith [le_abs_self (x-y),neg_le_abs (x-y)]

private lemma chi_step {Q : ℝ} (hQ : 0<Q) {u v : ℤ}
    (hd : |(v:ℝ)| = |(u:ℝ)|+1) :
    |chi (Q/3) u - chi (Q/3) v| ≤ 6/Q := by
  have h (A : ℝ) : |max (A-|(u:ℝ)|) 0 - max (A-|(v:ℝ)|) 0| ≤ 1 := by
    refine (max_lip _ _).trans ?_
    rw [hd,show A-|(u:ℝ)|-(A-(|(u:ℝ)|+1))=1 by ring, abs_one]
  rw [chi,chi, ← sub_div, abs_div, abs_of_pos (by positivity : 0<Q/3),
    show 6/Q = 2/(Q/3) by ring]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [abs_le]
  have h₁ := abs_le.mp (h (2*(Q/3)))
  have h₂ := abs_le.mp (h (Q/3))
  constructor <;> linarith

private lemma split_step {Q T α : ℝ} (hQ : 0<Q) {u v : ℤ}
    (hd : |(v:ℝ)| = |(u:ℝ)|+1) :
    ‖twHat Q T α u - twHat Q T α v‖ ≤
      6/Q * ‖hat T (α+u/Q)‖ + ‖hat T (α+u/Q) - hat T (α+v/Q)‖ := by
  rw [twHat,twHat]
  rw [show (chi (Q/3) u:ℂ)*hat T (α+u/Q) - (chi (Q/3) v:ℂ)*hat T (α+v/Q) =
      ((chi (Q/3) u:ℂ) - chi (Q/3) v)*hat T (α+u/Q) +
      (chi (Q/3) v:ℂ)*(hat T (α+u/Q) - hat T (α+v/Q)) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (chi_step hQ hd) (norm_nonneg _)
  rw [norm_mul, Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (chi_abs_le_one (by positivity) _)

private lemma consecutive {Q T : ℝ} (hQ : 0<Q) (hT : 1/2 ≤ T) (hTQ : T≤Q)
    (α : ℝ) {u v : ℤ} (hd : |(v:ℝ)| = |(u:ℝ)|+1)
    (hstep : |(u:ℝ)-v| = 1) :
    ‖twHat Q T α u - twHat Q T α v‖ * Q ≤ 168*T^2 ∧
    ‖twHat Q T α u - twHat Q T α v‖ * Q * dist (α+u/Q)^2 ≤ 864 := by
  let ξ := α+u/Q
  let ζ := α+v/Q
  have ht : 0 < T := by linarith
  have heq : |ξ-ζ| = 1/Q := by
    rw [show ξ-ζ = ((u:ℝ)-v)/Q by unfold ξ ζ; ring, abs_div, abs_of_pos hQ,hstep]
  have hs : |ξ-ζ| * T ≤ 1 := by
    rw [heq,div_mul_eq_mul_div,one_mul,div_le_one hQ]; exact hTQ
  have h := split_step (T:=T) (α:=α) hQ hd
  constructor
  · have hdif := hat_lip hT ξ ζ
    rw [heq] at hdif
    have h₀ := h.trans (add_le_add
      (mul_le_mul_of_nonneg_left (norm_hat_le hT ξ) (by positivity : 0 ≤ 6/Q)) hdif)
    refine (mul_le_mul_of_nonneg_right h₀ hQ.le).trans ?_
    field_simp
    nlinarith
  · have hdif := hat_weighted_lip hT hs
    rw [heq] at hdif
    have h₀ : dist ξ ^ 2 * ‖twHat Q T α u - twHat Q T α v‖ ≤
        6/Q * (8/T) + 768*(1/Q) := by
      refine (mul_le_mul_of_nonneg_left h (sq_nonneg (dist ξ))).trans ?_
      rw [mul_add, mul_left_comm (dist ξ ^ 2) (6/Q)]
      exact add_le_add (mul_le_mul_of_nonneg_left (decay_quad ht _) (by positivity)) hdif
    have h₁ : 8/T ≤ 16 := (div_le_iff₀ ht).mpr (by linarith)
    rw [mul_comm _ (dist _ ^ 2), ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right
      (h₀.trans (add_le_add_left (mul_le_mul_of_nonneg_left h₁
        (by positivity : 0 ≤ 6/Q)) _)) hQ.le).trans ?_
    field_simp
    norm_num

private lemma combine_step {T B Q j d a : ℝ} (hT : 0<T) (hB : 1≤B) (hQ : 0<Q)
    (hj : 0≤j) (ha : 0≤a) (h1 : a*Q ≤ 168*T^2) (h2 : a*Q*d^2 ≤ 864)
    (h3 : j*T ≤ Q*(d*T+8*B)) :
    j*a ≤ 10^6*B*T ∧ j^2*a ≤ 10^6*B^2*Q := by
  have hB₂ : 1 ≤ B^2 := one_le_pow₀ hB
  have h4 : j^2*a ≤ 10^6*B^2*Q := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hT)
    calc
      _ = (j*T)^2 * a := by ring
      _ ≤ (Q*(d*T+8*B))^2 * a :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h3 _) ha
      _ ≤ (Q^2*(2*(d*T)^2+128*B^2)) * a := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) ha
        nlinarith [sq_nonneg (d*T-8*B)]
      _ = 2*Q*T^2*(a*Q*d^2) + 128*B^2*Q*(a*Q) := by ring
      _ ≤ 2*Q*T^2*864 + 128*B^2*Q*(168*T^2) := add_le_add
        (mul_le_mul_of_nonneg_left h2 (by positivity))
          (mul_le_mul_of_nonneg_left h1 (by positivity))
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hB₂ (by positivity : 0 ≤ Q*T^2)
        linarith [show 0 ≤ Q*T^2 by positivity]
  refine ⟨?_,h4⟩
  have ha' : a ≤ 168*T^2/Q := (le_div_iff₀ hQ).mpr h1
  have h5 : (j*a)^2 ≤ (10^6*B*T)^2 := by
    rw [mul_pow, sq a, ← mul_assoc]
    refine (mul_le_mul h4 ha' ha (by positivity)).trans ?_
    field_simp
    norm_num
  exact le_of_sq_le_sq h5 (by positivity)

theorem twHat_diff {Q T α B : ℝ} (hQ : 0<Q) (hT : 1/2 ≤ T) (hTQ : T≤Q)
    (hB : 1≤B) (hα : |α| * T ≤ B) {u v : ℤ}
    (hd : |(v:ℝ)| = |(u:ℝ)|+1) (hstep : |(u:ℝ)-v| = 1) :
    |(u:ℝ)| * ‖twHat Q T α u - twHat Q T α v‖ ≤ 10^6*B*T ∧
    |(u:ℝ)|^2 * ‖twHat Q T α u - twHat Q T α v‖ ≤ 10^6*B^2*Q := by
  have ht : 0<T := by linarith
  by_cases hu : 2*(Q/3) ≤ |(u:ℝ)|
  · have hv : 2*(Q/3) ≤ |(v:ℝ)| := by linarith
    rw [twHat,twHat,chi_vanish hu,chi_vanish hv,Complex.ofReal_zero,zero_mul,zero_mul,
      sub_zero,norm_zero,mul_zero,mul_zero]
    exact ⟨by positivity,by positivity⟩
  obtain ⟨h1,h2⟩ := consecutive hQ hT hTQ α hd hstep
  refine combine_step ht hB hQ (abs_nonneg _) (norm_nonneg _) h1 h2 ?_
  have hh := dist_lower (x := (u:ℝ)/Q) (by
    rw [abs_div,abs_of_pos hQ,div_le_iff₀ hQ];linarith)
  have hm := (abs_le.mp (dist_diff ((u:ℝ)/Q) (α+u/Q))).2
  rw [show (u:ℝ)/Q-(α+u/Q) = -α by ring,abs_neg] at hm
  have ha : |(u:ℝ)/Q| ≤ dist (α+u/Q) + 8*|α| := by
    linarith [abs_nonneg ((u:ℝ)/Q)]
  rw [abs_div,abs_of_pos hQ] at ha
  have hb := mul_le_mul_of_nonneg_right ha ht.le
  rw [div_mul_eq_mul_div, div_le_iff₀ hQ] at hb
  linarith [mul_le_mul_of_nonneg_right hα hQ.le]

end Dwork.FKM.Taper
