import Mathlib
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle001

section
section
open Finset

namespace SmoothPred.L5

private theorem complex_summation_by_parts (a b : ℕ → ℂ) (n : ℕ) :
    (∑ j ∈ range (n+1), b j * (a (j+1)-a j)) =
      b n * a (n+1) - b 0 * a 0 +
        ∑ j ∈ range n, (b j-b (j+1))*a (j+1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
      rw [sum_range_succ (f := fun j => b j * (a (j+1)-a j)), ih,
        sum_range_succ (f := fun j => (b j-b (j+1))*a (j+1))]
      ring

private theorem norm_diff_on_vertical {z w : ℂ} (hr : z.re = w.re) :
    ‖z-w‖ = |z.im-w.im| := by
  have he : z-w = ((z.im-w.im : ℝ) : ℂ)*Complex.I := by
    apply Complex.ext
    · simp [Complex.mul_re, hr]
    · simp [Complex.mul_im]
  rw [he, Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private theorem telescope_real_differences (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (f i-f (i+1))) = f 0-f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

private theorem vertical_variation (b : ℕ → ℂ) (n : ℕ)
    (hre : ∀ j<n, (b j).re = (b (j+1)).re)
    (hmono : (∀ j<n, (b (j+1)).im ≤ (b j).im) ∨
      (∀ j<n, (b j).im ≤ (b (j+1)).im)) :
    (∑ j ∈ range n, ‖b j-b (j+1)‖) ≤ ‖b 0‖ + ‖b n‖ := by
  rcases hmono with h | h
  · calc
      _ = ∑ j ∈ range n, ((b j).im-(b (j+1)).im) := by
        apply sum_congr rfl
        intro j hj
        rw [norm_diff_on_vertical (hre _ (mem_range.mp hj)), abs_of_nonneg (sub_nonneg.mpr (h _ (mem_range.mp hj)))]
      _ = _ := telescope_real_differences (fun j => (b j).im) n
      _ ≤ _ := by
        linarith only [Complex.abs_im_le_norm (b 0), Complex.abs_im_le_norm (b n),
          le_abs_self (b 0).im, neg_le_abs (b n).im]
  · calc
      _ = ∑ j ∈ range n, (-(b j).im-(-(b (j+1)).im)) := by
        apply sum_congr rfl
        intro j hj
        rw [norm_diff_on_vertical (hre _ (mem_range.mp hj)), abs_of_nonpos (sub_nonpos.mpr (h _ (mem_range.mp hj)))]
        ring
      _ = _ := telescope_real_differences (fun j => -(b j).im) n
      _ ≤ _ := by
        linarith only [Complex.abs_im_le_norm (b 0), Complex.abs_im_le_norm (b n),
          neg_le_abs (b 0).im, le_abs_self (b n).im]





theorem monotone_reciprocal_increment_sum (a b : ℕ → ℂ) (n : ℕ) {M : ℝ}
    (ha : ∀ j ≤ n+1, ‖a j‖ = 1)
    (hrel : ∀ j ≤ n, b j * (a (j+1)-a j) = a j)
    (hb0 : ‖b 0‖ ≤ M) (hbn : ‖b n‖ ≤ M)
    (hre : ∀ j<n, (b j).re = (b (j+1)).re)
    (hmono : (∀ j<n, (b (j+1)).im ≤ (b j).im) ∨
      (∀ j<n, (b j).im ≤ (b (j+1)).im)) :
    ‖∑ j ∈ range (n+1), a j‖ ≤ 4*M := by
  have hsub : ‖b n * a (n+1) - b 0 * a 0‖ ≤ ‖b n‖ + ‖b 0‖ := by
    have h := norm_sub_le (b n * a (n+1)) (b 0 * a 0)
    simpa [Complex.norm_mul,ha _ le_rfl,ha _ (Nat.zero_le _)] using h
  have hsum : ‖∑ j ∈ range n, (b j-b (j+1))*a (j+1)‖ ≤ ‖b 0‖ + ‖b n‖ := by
    calc
      _ ≤ ∑ j ∈ range n, ‖(b j-b (j+1))*a (j+1)‖ := norm_sum_le _ _
      _ = ∑ j ∈ range n, ‖b j-b (j+1)‖ := by
        apply sum_congr rfl
        intro j hj
        have hh := mem_range.mp hj
        rw [Complex.norm_mul,ha _ (by omega),mul_one]
      _ ≤ _ := vertical_variation b n hre hmono
  have hf : (∑ j ∈ range (n+1), a j) =
      b n * a (n+1) - b 0 * a 0 + ∑ j ∈ range n, (b j-b (j+1))*a (j+1) := by
    rw [← complex_summation_by_parts a b n]
    exact sum_congr rfl (fun j hj => (hrel j (Nat.lt_succ_iff.mp (mem_range.mp hj))).symm)
  rw [hf]
  exact (norm_add_le _ _).trans (by linarith only [hsub,hsum,hb0,hbn])

end SmoothPred.L5
end


section
open Finset Real
open scoped Real
noncomputable section
namespace SmoothPred.D8



theorem jordan {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : t ≤ sin (π/2 * t) := by
  let f : ℝ → ℝ := fun u => sin (π/2 * u) - u
  have hc : Continuous f := (continuous_sin.comp (continuous_const.mul continuous_id)).sub continuous_id
  obtain ⟨x, ⟨hx,hx'⟩, hm⟩ := isCompact_Icc.exists_isMinOn
    (s := Set.Icc (0 : ℝ) 1) ⟨t,ht,ht'⟩ hc.continuousOn
  have he : ∀ y ∈ Set.Icc (0 : ℝ) 1, f x ≤ f y := fun _ h => hm h
  have hs : 0 ≤ sin (π/2 * x) :=
    sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_div_two_pos.le hx)
      ((mul_le_mul_of_nonneg_left hx' pi_div_two_pos.le).trans (by linarith [pi_pos]))
  have hmid : ∀ a b : ℝ, a+b = 2*x → f a + f b ≤ 2*f x := by
    intro a b hab
    have hsum : π/2 * a / 2 + π/2 * b / 2 = π/2 * x := by
      linear_combination (π/4) * hab
    have hangle : (π/2 * a + π/2 * b) / 2 = π/2 * x := by linarith
    have hm' := Real.sin_add_sin (π / 2 * a) (π / 2 * b)
    rw [hangle] at hm'
    have hineq := mul_le_mul_of_nonneg_left
      (Real.cos_le_one ((π / 2 * a - π / 2 * b) / 2)) (mul_nonneg zero_le_two hs)
    dsimp [f]
    linarith
  have h0 : f 0 = 0 := by simp [f]
  have h1 : f 1 = 0 := by simp [f]
  have hmin : 0 ≤ f x := by
    by_cases h : 2*x ≤ 1
    · have hv := he (2*x) ⟨by linarith, h⟩
      linarith [hmid 0 (2*x) (by ring)]
    · have hv := he (2*x-1) ⟨by linarith, by linarith⟩
      linarith [hmid 1 (2*x-1) (by ring)]
  exact sub_nonneg.mp (hmin.trans (he t ⟨ht,ht'⟩))


def root (Q : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (Complex.I * ((-2 * π * (k : ℝ) / Q : ℝ) : ℂ))

def coeff (Q a b : ℕ) (k : ℤ) : ℂ :=
  (∑ z ∈ Ico a b, (root Q k)^z) / (Q : ℂ)

theorem root_norm (Q : ℕ) (k : ℤ) : ‖root Q k‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem root_separation {Q : ℕ} {k : ℤ} (hQ : 0 < Q)
    (hk : 2 * |(k : ℝ)| ≤ Q) :
    4 * |(k : ℝ)| / Q ≤ ‖root Q k - 1‖ := by
  have hp : 0 < (Q : ℝ) := by exact_mod_cast hQ
  let t : ℝ := 2 * |(k : ℝ)| / Q
  have ht : 0 ≤ t := div_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) hp.le
  have ht' : t ≤ 1 := (div_le_one hp).mpr hk
  have ha : |(-2 * π * (k : ℝ) / Q) / 2| = π/2 * t := by
    rw [abs_div, abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos pi_pos,
      abs_of_pos hp, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    dsimp [t]
    ring
  have hb : |(-2 * π * (k : ℝ) / Q) / 2| ≤ π := by
    rw [ha]
    exact (mul_le_mul_of_nonneg_left ht' pi_div_two_pos.le).trans (by linarith [pi_pos])
  rw [root, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (show (0:ℝ) < 2 by norm_num), abs_sin_eq_sin_abs_of_abs_le_pi hb, ha]
  calc
    _ = 2 * t := by dsimp [t]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (jordan ht ht') zero_le_two

theorem coeff_bound {Q a b : ℕ} {k : ℤ} (hQ : 0 < Q) (hab : a ≤ b)
    (hk : 2 * |(k : ℝ)| ≤ Q) (hk' : 0 < |(k : ℝ)|) :
    ‖coeff Q a b k‖ ≤ 1 / (2 * |(k : ℝ)|) := by
  have hp : 0 < (Q : ℝ) := by exact_mod_cast hQ
  let z := root Q k
  let s := ∑ i ∈ Ico a b, z^i
  have hgeom : s * (z - 1) = z^b - z^a := geom_sum_Ico_mul z hab
  have hz : ‖z‖ = 1 := root_norm Q k
  have hnum : ‖s‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, hgeom]
    apply (norm_sub_le _ _).trans
    rw [norm_pow, norm_pow, hz, one_pow, one_pow]
    norm_num
  have h := (mul_le_mul_of_nonneg_left (root_separation hQ hk) (norm_nonneg s)).trans hnum
  rw [← mul_div_assoc, div_le_iff₀ hp] at h
  rw [coeff, norm_div, Complex.norm_natCast]
  change ‖s‖ / (Q : ℝ) ≤ 1 / (2 * |(k : ℝ)|)
  rw [div_le_div_iff₀ hp (mul_pos two_pos hk')]
  linarith

theorem coeff_zero {Q a b : ℕ} (hQ : 0 < Q) (hb : b ≤ Q) :
    ‖coeff Q a b 0‖ ≤ 1 := by
  have hp : 0 < (Q : ℝ) := by exact_mod_cast hQ
  rw [coeff, norm_div, Complex.norm_natCast, div_le_one hp]
  apply (norm_sum_le _ _).trans
  simp only [norm_pow, root_norm, one_pow, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico]
  exact_mod_cast (Nat.sub_le b a).trans hb

theorem harmonic_bound (n : ℕ) :
    (∑ j ∈ Icc 1 n, 1 / (j : ℝ)) ≤ 1 + log n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    by_cases h : n = 0
    · simp [h]
    have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    have hp' : 0 < (n : ℝ) + 1 := by linarith
    have hl := one_sub_inv_le_log_of_pos (div_pos hp' hp)
    rw [log_div hp'.ne' hp.ne', inv_div] at hl
    have hstep : 1 - (n : ℝ) / (n + 1) = 1 / ((n : ℝ) + 1) := by
      field_simp
      ring
    rw [hstep] at hl
    push_cast
    linarith

private theorem norm_union_le {F : ℤ → ℂ} {s t : Finset ℤ} :
    (∑ k ∈ s ∪ t, ‖F k‖) ≤ (∑ k ∈ s, ‖F k‖) + ∑ k ∈ t, ‖F k‖ := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _)



theorem interval_fourier_l1 {Q a b : ℕ} (hQ : 0 < Q) (hab : a ≤ b) (hb : b ≤ Q)
    (K : Finset ℤ) (hK : ∀ k ∈ K, -(↑(Q/2 : ℕ) : ℤ) ≤ k ∧ k ≤ ↑(Q/2 : ℕ)) :
    ∑ k ∈ K, ‖coeff Q a b k‖ ≤ 2 + log Q := by
  let T := Icc 1 (Q/2)
  let p : ℕ → ℤ := fun j => j
  let m : ℕ → ℤ := fun j => -(j : ℤ)
  let f : ℤ → ℂ := coeff Q a b
  have hsub : K ⊆ ({0} : Finset ℤ) ∪ (T.image p ∪ T.image m) := by
    intro k hk
    obtain ⟨hlo,hhi⟩ := hK k hk
    rcases lt_trichotomy k 0 with h|h|h
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr (mem_image.mpr
        ⟨(-k).toNat,mem_Icc.mpr ⟨by omega, by omega⟩,by dsimp [m]; omega⟩))))
    · exact mem_union.mpr (Or.inl (mem_singleton.mpr h))
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl (mem_image.mpr
        ⟨k.toNat,mem_Icc.mpr ⟨by omega, by omega⟩,by dsimp [p]; omega⟩))))
  have hpair : ∀ j ∈ T, ‖f (p j)‖ + ‖f (m j)‖ ≤ 1 / (j : ℝ) := by
    intro j hj
    obtain ⟨h1,h2⟩ := mem_Icc.mp hj
    have hpos : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hr : 2 * (j : ℝ) ≤ Q := by exact_mod_cast (show 2*j ≤ Q by omega)
    have hp : |(p j : ℝ)| = (j : ℝ) := by simp [p, abs_of_pos hpos]
    have hm : |(m j : ℝ)| = (j : ℝ) := by simp [m, abs_of_pos hpos]
    have hplus := coeff_bound (k := p j) hQ hab (by rwa [hp]) (by rwa [hp])
    have hminus := coeff_bound (k := m j) hQ hab (by rwa [hm]) (by rwa [hm])
    rw [hp] at hplus
    rw [hm] at hminus
    apply (add_le_add hplus hminus).trans
    rw [← add_div, one_add_one_eq_two, div_le_div_iff₀ (mul_pos two_pos hpos) hpos]
    rw [one_mul]
  have hinjp : Set.InjOn p ↑T := by
    intro i _ j _ h
    dsimp [p] at h
    omega
  have hinjm : Set.InjOn m ↑T := by
    intro i _ j _ h
    dsimp [m] at h
    omega
  have hh : (∑ j ∈ T, 1 / (j : ℝ)) ≤ 1 + log Q := by
    apply le_trans _ (harmonic_bound Q)
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans (Nat.div_le_self _ _)⟩
    · intro i _ _
      exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ k ∈ ({0} : Finset ℤ) ∪ (T.image p ∪ T.image m), ‖f k‖ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
    _ ≤ (∑ k ∈ ({0} : Finset ℤ), ‖f k‖) +
          ((∑ k ∈ T.image p, ‖f k‖) + ∑ k ∈ T.image m, ‖f k‖) :=
      norm_union_le.trans (add_le_add le_rfl norm_union_le)
    _ = ‖f 0‖ + ∑ j ∈ T, (‖f (p j)‖ + ‖f (m j)‖) := by
      rw [sum_singleton, sum_image hinjp, sum_image hinjm, sum_add_distrib]
    _ ≤ 1 + (1 + log Q) := add_le_add (coeff_zero hQ hb) ((sum_le_sum hpair).trans hh)
    _ = 2 + log Q := by ring

def representatives (Q : ℕ) : Finset ℤ :=
  Icc (-(↑((Q-1)/2 : ℕ) : ℤ)) (↑(Q/2 : ℕ))

theorem interval_fourier_reps {Q a b : ℕ} (hQ : 0 < Q) (hab : a ≤ b) (hb : b ≤ Q) :
    ∑ k ∈ representatives Q, ‖coeff Q a b k‖ ≤ 2 + log Q := by
  apply interval_fourier_l1 hQ hab hb
  intro k hk
  obtain ⟨h1,h2⟩ := mem_Icc.mp hk
  exact ⟨by omega,h2⟩

theorem log_101_le : log 101 ≤ 6 := by
  have h : log 101 ≤ log (((3:ℝ)/2)^12) := log_le_log (by norm_num) (by norm_num)
  rw [log_pow] at h
  have h' := log_le_sub_one_of_pos (x := (3:ℝ)/2) (by norm_num)
  norm_num at h h'
  linarith


theorem interval_fourier_ten_log {Q a b : ℕ} {x : ℝ}
    (hQ : 0 < Q) (hab : a ≤ b) (hb : b ≤ Q)
    (hx : 0 < x) (hL : 1 ≤ log x) (hq : (Q:ℝ) ≤ 101 * x^2 * log x) :
    ∑ k ∈ representatives Q, ‖coeff Q a b k‖ ≤ 10 * log x := by
  have hp : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hl : 0 < log x := by linarith
  have h := Real.log_le_log hp hq
  have h101 : (101:ℝ) ≠ 0 := by norm_num
  have hs : x^2 ≠ 0 := pow_ne_zero _ hx.ne'
  rw [log_mul (mul_ne_zero h101 hs) hl.ne', log_mul h101 hs, log_pow] at h
  norm_num at h
  apply (interval_fourier_reps hQ hab hb).trans
  linarith [log_101_le, log_le_sub_one_of_pos hl]



theorem root_pow (Q : ℕ) (k : ℤ) (z : ℕ) :
    (root Q k)^z =
      Complex.exp (((2 * π * (-(k : ℝ) * z / Q) : ℝ) : ℂ) * Complex.I) := by
  rw [root, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem coeff_eq_exp (Q a b : ℕ) (k : ℤ) :
    coeff Q a b k = (Q : ℂ)⁻¹ *
      ∑ z ∈ Ico a b, Complex.exp (((2 * π * (-(k : ℝ) * z / Q) : ℝ) : ℂ) * Complex.I) := by
  rw [coeff, div_eq_inv_mul]
  simp only [root_pow]


theorem modulus_bounds {x : ℝ} (hx : 0 < x) (hL : 1 ≤ log x) :
    0 < ⌈100 * x^2 * log x⌉₊ ∧
    (⌈100 * x^2 * log x⌉₊ : ℝ) ≤ 101 * x^2 * log x := by
  have hx1 : 1 ≤ x := by linarith [log_le_sub_one_of_pos hx]
  have hx2 : 1 ≤ x^2 := by nlinarith
  have hxl : 1 ≤ x^2 * log x := by
    simpa only [one_mul] using mul_le_mul hx2 hL zero_le_one (sq_nonneg x)
  have hpos : 0 < 100 * x^2 * log x := by linarith
  exact ⟨Nat.ceil_pos.mpr hpos, by linarith [Nat.ceil_lt_add_one hpos.le]⟩

theorem interval_fourier_ceil {a b : ℕ} {x : ℝ} (hx : 0 < x) (hL : 1 ≤ log x)
    (hab : a ≤ b) (hb : b ≤ ⌈100 * x^2 * log x⌉₊) :
    let Q := ⌈100 * x^2 * log x⌉₊
    ∑ k ∈ representatives Q,
      ‖(Q : ℂ)⁻¹ * ∑ z ∈ Ico a b,
        Complex.exp (((2 * π * (-(k : ℝ) * z / Q) : ℝ) : ℂ) * Complex.I)‖ ≤ 10 * log x := by
  obtain ⟨hQ, hq⟩ := modulus_bounds hx hL
  simpa only [coeff_eq_exp] using interval_fourier_ten_log hQ hab hb hx hL hq

end SmoothPred.D8
end
end


section
open Finset Real
open scoped Real ComplexConjugate
noncomputable section
namespace SmoothPred.D5





def e (t : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * π * t : ℝ) : ℂ))

def angleDist (t : ℝ) : ℝ := |t - round t|

def kernel (N : ℕ) (t : ℝ) : ℝ :=
  if angleDist t = 0 then (N : ℝ) else min (N : ℝ) (1 / (2 * angleDist t))

theorem e_norm (t : ℝ) : ‖e t‖ = 1 := Complex.norm_exp_I_mul_ofReal _

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, mul_add, Complex.ofReal_add, Complex.exp_add]

theorem e_sub (x y : ℝ) : e (x - y) = e x * conj (e y) := by
  rw [sub_eq_add_neg, e_add]
  simp only [e, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  simp

theorem e_int (k : ℤ) : e k = 1 := by
  rw [e]
  convert Complex.exp_int_mul_two_pi_mul_I k using 2
  push_cast
  ring

theorem e_mul (t : ℝ) (i : ℕ) : e (t * i) = (e t)^i := by
  rw [e,e, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem e_round (t : ℝ) : e (t - round t) = e t := by
  rw [e_sub, e_int, map_one, mul_one]

theorem chord (t : ℝ) : 4 * angleDist t ≤ ‖e t - 1‖ := by
  let v := t - (round t : ℝ)
  have hv : |v| ≤ 1/2 := abs_sub_round t
  have ha : |2 * π * v / 2| = π / 2 * (2 * |v|) := by
    rw [show 2 * π * v / 2 = π * v by ring, abs_mul, abs_of_pos pi_pos]
    ring
  have hb : |2 * π * v / 2| ≤ π := by
    rw [ha]
    exact (mul_le_mul_of_nonneg_left (show 2 * |v| ≤ 1 by linarith)
      pi_div_two_pos.le).trans (by linarith [pi_pos])
  have h := D8.jordan (mul_nonneg zero_le_two (abs_nonneg v)) (by linarith)
  rw [← e_round t]
  change 4 * |v| ≤ ‖e v - 1‖
  rw [e, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (show (0:ℝ) < 2 by norm_num), abs_sin_eq_sin_abs_of_abs_le_pi hb, ha]
  linarith

theorem geometric (N : ℕ) (t : ℝ) :
    ‖∑ i ∈ range N, (e t)^i‖ ≤ kernel N t := by
  have htriv : ‖∑ i ∈ range N, (e t)^i‖ ≤ (N:ℝ) := by
    apply (norm_sum_le _ _).trans
    simp [norm_pow, e_norm]
  unfold kernel
  split
  · exact htriv
  · rename_i h
    have hd : 0 < angleDist t := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h)
    refine le_min htriv ?_
    have hu : ‖∑ i ∈ range N, (e t)^i‖ * ‖e t - 1‖ ≤ 2 := by
      rw [← norm_mul, geom_sum_mul]
      apply (norm_sub_le _ _).trans
      simp [norm_pow, e_norm, one_add_one_eq_two]
    have hm := (mul_le_mul_of_nonneg_left (chord t)
      (norm_nonneg (∑ i ∈ range N, (e t)^i))).trans hu
    rw [le_div_iff₀ (mul_pos two_pos hd)]
    linarith

theorem linear_interval (N : ℕ) (t c : ℝ) :
    ‖∑ i ∈ range N, e (t * i + c)‖ ≤ kernel N t := by
  simp only [e_add, e_mul, ← sum_mul, norm_mul, e_norm, mul_one]
  exact geometric N t


private theorem triangle (N : ℕ) (f : ℕ → ℂ) :
    ‖∑ j ∈ range N, f j‖^2 =
      (∑ j ∈ range N, ‖f j‖^2) +
        2 * (∑ j ∈ range N, ∑ i ∈ range j, f j * conj (f i)).re := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_comm (∑ j ∈ range n, f j), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      ih, sum_range_succ, sum_range_succ, Complex.add_re, map_sum, mul_sum]
    ring



private theorem triangle_reindex (N : ℕ) (g : ℕ → ℕ → ℂ) :
    (∑ j ∈ range N, ∑ i ∈ range j, g j i) =
      ∑ l ∈ Icc 1 N, ∑ i ∈ range (N-l), g (i+l) i := by
  let s : Finset (Σ _ : ℕ, ℕ) := (range N).sigma fun j => range j
  let u : Finset (Σ _ : ℕ, ℕ) := (Icc 1 N).sigma fun l => range (N-l)
  have ht : (∑ p ∈ s, g p.1 p.2) = ∑ p ∈ u, g (p.2+p.1) p.2 := by
    refine sum_bij (fun p _ => ⟨p.1-p.2,p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨j,i⟩ hp
      simp only [s,u,mem_sigma,mem_range,mem_Icc] at hp ⊢
      omega
    · rintro ⟨j,i⟩ hp ⟨j',i'⟩ hp' he
      have h1 := congrArg Sigma.fst he
      have h2 := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) he
      simp only [s,mem_sigma,mem_range] at hp hp'
      change j-i = j'-i' at h1
      change i = i' at h2
      have : j = j' := by omega
      rw [this,h2]
    · rintro ⟨l,i⟩ hp
      simp only [u,mem_sigma,mem_range,mem_Icc] at hp
      refine ⟨⟨i+l,i⟩,?_,?_⟩
      · simp only [s,mem_sigma,mem_range]; omega
      · simp
    · rintro ⟨j,i⟩ hp
      simp only [s,mem_sigma,mem_range] at hp
      change g j i = g (i+(j-i)) i
      rw [Nat.add_sub_of_le hp.2.le]
  simpa only [s,u,sum_sigma] using ht

theorem lag_identity (N : ℕ) (f : ℕ → ℂ) :
    ‖∑ j ∈ range N, f j‖^2 =
      (∑ j ∈ range N, ‖f j‖^2) +
        2 * (∑ l ∈ Icc 1 N, ∑ i ∈ range (N-l), f (i+l) * conj (f i)).re := by
  rw [triangle, triangle_reindex N (fun j i => f j * conj (f i))]

def quadratic (A B C : ℝ) (i : ℕ) : ℂ := e (A * i^2 + B * i + C)

theorem lag_linear (A B C : ℝ) (l i : ℕ) :
    quadratic A B C (i+l) * conj (quadratic A B C i) =
      e ((2*A*l) * i + (A*l^2 + B*l)) := by
  rw [quadratic,quadratic, ← e_sub]
  congr 1
  push_cast
  ring

theorem quadratic_weyl (N : ℕ) (A B C : ℝ) :
    ‖∑ j ∈ range N, quadratic A B C j‖^2 ≤
      (N : ℝ) + 2 * ∑ l ∈ Icc 1 N, kernel (N-l) (2*A*l) := by
  rw [lag_identity, Complex.re_sum]
  have hdiag : (∑ j ∈ range N, ‖quadratic A B C j‖^2) = (N:ℝ) := by
    simp [quadratic, e_norm]
  rw [hdiag]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum ?_) zero_le_two)
  intro l _
  refine (Complex.re_le_norm _).trans ?_
  simp only [lag_linear]
  apply linear_interval


theorem angleDist_mul (q : ℕ) (t : ℝ) : angleDist (q*t) ≤ q * angleDist t := by
  apply (round_le ((q:ℝ)*t) ((q:ℤ)*round t)).trans
  push_cast
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
  exact le_rfl

theorem kernel_le (N : ℕ) (t : ℝ) : kernel N t ≤ (N:ℝ) := by
  unfold kernel
  split
  · exact le_rfl
  · exact min_le_left _ _

theorem kernel_nonneg (N : ℕ) (t : ℝ) : 0 ≤ kernel N t := by
  unfold kernel
  split
  · exact Nat.cast_nonneg _
  · exact le_min (Nat.cast_nonneg _) (div_nonneg zero_le_one
      (mul_nonneg zero_le_two (abs_nonneg _)))


theorem clear_denominator {N M q : ℕ} (hN : N ≤ M) (hq : 0 < q) (t : ℝ) :
    kernel N t ≤ q * kernel M (q*t) := by
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hqp : 0 < (q:ℝ) := by linarith
  have htr : kernel N t ≤ q * (M:ℝ) := by
    apply (kernel_le N t).trans
    apply (show (N:ℝ) ≤ M by exact_mod_cast hN).trans
    simpa using mul_le_mul_of_nonneg_right hq1 (Nat.cast_nonneg (α:=ℝ) M)
  have hd := angleDist_mul q t
  by_cases hv : angleDist (q*t) = 0
  · simpa only [kernel, hv, ↓reduceIte] using htr
  have hp : 0 < angleDist (q*t) := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hv)
  have hp' : 0 < angleDist t := pos_of_mul_pos_right (hp.trans_le hd) hqp.le
  conv_rhs => rw [kernel, ite_eq_right hv, mul_min_of_nonneg _ _ hqp.le]
  refine le_min htr ?_
  rw [kernel, ite_eq_right hp'.ne']
  refine (min_le_right _ _).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos two_pos hp') (mul_pos two_pos hp)]
  linarith



theorem rational_weyl {q : ℕ} {b : ℤ} {A α : ℝ}
    (hq : 0 < q) (hA : (q:ℝ) * (2*A) = b*α) (N h : ℕ) (B C : ℝ) :
    ‖∑ j ∈ range N, quadratic (h*A) (h*B) (h*C) j‖^2 ≤
      (N : ℝ) + 2 * q * ∑ l ∈ Icc 1 N, kernel N (α * b * h * l) := by
  apply (quadratic_weyl _ _ _ _).trans
  rw [mul_assoc (2:ℝ) (q:ℝ)]
  conv_rhs => rw [Finset.mul_sum _ _ (q:ℝ)]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum ?_) zero_le_two)
  intro l _
  have ht : (q:ℝ) * (2 * ((h:ℝ)*A) * l) = α * b * h * l := by
    calc
      _ = (q * (2*A)) * h * l := by ring
      _ = _ := by rw [hA]; ring
  exact (clear_denominator (Nat.sub_le N l) hq _).trans_eq (by rw [ht])



theorem rational_separation {r k : ℕ} {a : ℤ} {α : ℝ}
    (hr : 0 < r) (hcop : IsCoprime (r:ℤ) a) (hk : 0 < k) (hkr : 2*k ≤ r)
    (herr : |α - (a:ℝ) / r| ≤ 1 / (r:ℝ)^2) :
    1 / (2 * (r:ℝ)) ≤ angleDist (α * k) := by
  let z := round (α * k)
  have hz : a * (k:ℤ) - (r:ℤ)*z ≠ 0 := by
    intro hh
    have hd : (r:ℤ) ∣ a * (k:ℤ) := ⟨z,sub_eq_zero.mp hh⟩
    have hdk := hcop.dvd_of_dvd_mul_left hd
    have hle := Int.natAbs_le_of_dvd_ne_zero hdk (by omega)
    simp at hle
    omega
  have hnum : (1:ℝ) ≤ |(a:ℝ) * k - r*z| := by
    have hi : (1:ℤ) ≤ |a*(k:ℤ) - (r:ℤ)*z| := by
      have hh := abs_pos.mpr hz
      omega
    exact_mod_cast hi
  have hrp : 0 < (r:ℝ) := by exact_mod_cast hr
  have hkr' : (2:ℝ) * k ≤ r := by exact_mod_cast hkr
  have hsmall : |((α - (a:ℝ) / r) * r) * k| ≤ (1:ℝ) / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hrp, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right herr hrp.le)
      (Nat.cast_nonneg _)).trans
    rw [show 1 / (r:ℝ)^2 * r * k = (k:ℝ) / r by field_simp]
    rw [div_le_div_iff₀ hrp two_pos]
    linarith
  have heq : (a:ℝ) * k - r*z =
      r * (α * k - z) - ((α - (a:ℝ)/r)*r)*k := by
    field_simp
    ring
  rw [heq] at hnum
  have hf := hnum.trans (abs_sub _ _)
  rw [abs_mul, abs_of_pos hrp] at hf
  change 1 / (2 * (r:ℝ)) ≤ |α * k - z|
  rw [div_le_iff₀ (mul_pos two_pos hrp)]
  linarith


private theorem small_dist {v : ℝ} (hv : |v| ≤ 1/2) : angleDist v = |v| := by
  obtain ⟨hm,hp⟩ := abs_le.mp hv
  rcases lt_or_eq_of_le hp with h|h
  · have hr : round v = 0 := round_eq_zero_iff.mpr ⟨hm,h⟩
    simp [angleDist,hr]
  · rw [h,angleDist]
    norm_num [round_eq_iff]

private theorem sin_upper {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x := by
  rcases lt_or_ge 1 x with h|h
  · exact (sin_le_one x).trans h.le
  have hs := le_of_abs_le (Real.sin_bound (x := x) (by rwa [abs_of_nonneg hx]))
  rw [abs_of_nonneg hx] at hs
  have h5 : x^5 ≤ x^3 := by
    calc
      x^5 = x^2 * x^3 := by ring
      _ ≤ 1 * x^3 := mul_le_mul_of_nonneg_right (pow_le_one₀ hx h) (pow_nonneg hx 3)
      _ = _ := one_mul _
  linarith [pow_nonneg hx 3]

private theorem chord_upper (t : ℝ) : ‖e t - 1‖ ≤ 8 * angleDist t := by
  let v := t - (round t : ℝ)
  have hv : |v| ≤ 1/2 := abs_sub_round t
  have ha : |2 * π * v / 2| = π * |v| := by
    rw [show 2 * π * v / 2 = π * v by ring, abs_mul, abs_of_pos pi_pos]
  have hb : |2 * π * v / 2| ≤ π := by
    rw [ha]
    exact (mul_le_mul_of_nonneg_left hv pi_pos.le).trans (by linarith [pi_pos])
  rw [← e_round t]
  change ‖e v - 1‖ ≤ 8 * |v|
  rw [e, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (show (0:ℝ) < 2 by norm_num), abs_sin_eq_sin_abs_of_abs_le_pi hb, ha]
  have hs := sin_upper (mul_nonneg pi_pos.le (abs_nonneg v))
  linarith [mul_le_mul_of_nonneg_right pi_le_four (abs_nonneg v)]



theorem fejer_lower (H : ℕ) (t : ℝ) (ht : H * angleDist t ≤ 1/2) :
    (H:ℝ) / 2 ≤ ‖∑ j ∈ range H, (e t)^j‖ := by
  let v := t - (round t : ℝ)
  by_cases hv : v = 0
  · have he : e t = 1 := by
      rw [← e_round t, show t - (round t : ℝ) = 0 from hv]
      simp [e]
    simp only [he, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, Complex.norm_natCast]
    linarith [Nat.cast_nonneg (α:=ℝ) H]
  have hd : 0 < angleDist t := abs_pos.mpr hv
  have hprod : |v * H| = H * angleDist t := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) H), mul_comm]
    rfl
  have hchord := chord (v * H)
  rw [small_dist (hprod.trans_le ht), hprod, e_mul, show e v = e t from e_round t,
      ← geom_sum_mul, norm_mul] at hchord
  have hupper := hchord.trans (mul_le_mul_of_nonneg_left (chord_upper t)
    (norm_nonneg _))
  apply le_of_mul_le_mul_right _ (show 0 < 8 * angleDist t by linarith)
  linarith

theorem fejer_identity (H : ℕ) (t : ℝ) :
    ‖∑ j ∈ range H, (e t)^j‖^2 =
      (H:ℝ) + 2 * ∑ l ∈ Icc 1 H, ((H-l:ℕ):ℝ) * (e (t*l)).re := by
  rw [lag_identity]
  have hd : (∑ j ∈ range H, ‖(e t)^j‖^2) = (H:ℝ) := by simp [norm_pow,e_norm]
  rw [hd, Complex.re_sum]
  congr 2
  apply sum_congr rfl
  intro l _
  have hdif : ∀ i : ℕ, (e t)^(i+l) * conj ((e t)^i) = e (t*l) := by
    intro i
    rw [← e_mul, ← e_mul, ← e_sub, Nat.cast_add]
    congr 1
    ring
  simp only [hdif, sum_const, card_range, nsmul_eq_mul,
    Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]

theorem fejer_detector (H : ℕ) (t : ℝ) :
    (if H * angleDist t ≤ 1/2 then (H:ℝ)^2 else 0) ≤
      4 * ((H:ℝ) + 2 * ∑ l ∈ Icc 1 H, ((H-l:ℕ):ℝ) * (e (t*l)).re) := by
  rw [← fejer_identity]
  split
  · rename_i ht
    have h := fejer_lower H t ht
    have hs := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg H) zero_le_two) h 2
    linarith
  · exact mul_nonneg (by norm_num) (sq_nonneg _)


def resonant (H N : ℕ) (f : ℕ → ℝ) : Finset ℕ :=
  (range N).filter (fun i => H * angleDist (f i) ≤ 1/2)


theorem fejer_card {H : ℕ} (hH : 0 < H) (N : ℕ) (f : ℕ → ℝ) :
    ((resonant H N f).card:ℝ) * H ≤
      4 * ((N:ℝ) + 2 * ∑ h ∈ Icc 1 H, ‖∑ i ∈ range N, e (f i * h)‖) := by
  have hdet := sum_le_sum (s := range N) (fun i _ => fejer_detector H (f i))
  have hleft : (∑ i ∈ range N, if H * angleDist (f i) ≤ 1/2 then (H:ℝ)^2 else 0) =
      ((resonant H N f).card:ℝ) * H^2 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, resonant]
  rw [hleft, ← Finset.mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      ← Finset.mul_sum, sum_comm (s:=range N)] at hdet
  have hfreq : (∑ h ∈ Icc 1 H, ∑ i ∈ range N,
      ((H-h:ℕ):ℝ) * (e (f i*h)).re) ≤
      H * ∑ h ∈ Icc 1 H, ‖∑ i ∈ range N, e (f i*h)‖ := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro h _
    rw [← Finset.mul_sum, ← Complex.re_sum]
    have hle : ((H-h:ℕ):ℝ) ≤ (H:ℝ) := by exact_mod_cast Nat.sub_le H h
    exact (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  apply le_of_mul_le_mul_right _ (show 0 < (H:ℝ) by exact_mod_cast hH)
  linarith




theorem quadratic_resonant_count {q H : ℕ} {b : ℤ} {A α : ℝ}
    (hH : 0 < H) (hq : 0 < q) (hA : (q:ℝ) * (2*A) = b*α)
    (N : ℕ) (B C : ℝ) :
    let f : ℕ → ℝ := fun j => A * j^2 + B * j + C
    (((resonant H N f).card:ℝ) * H)^2 ≤
      32 * (N:ℝ)^2 + 128 * H * (H * (N:ℝ) + 2 * q *
        ∑ h ∈ Icc 1 H, ∑ l ∈ Icc 1 N, kernel N (α * b * h * l)) := by
  intro f
  let S : ℕ → ℝ := fun h => ‖∑ j ∈ range N, e (f j * h)‖
  have hw : ∀ h : ℕ, (S h)^2 ≤
      (N:ℝ) + 2 * q * ∑ l ∈ Icc 1 N, kernel N (α * b * h * l) := by
    intro h
    have heq : ∀ j : ℕ, e (f j * h) = quadratic (h*A) (h*B) (h*C) j := by
      intro j
      rw [quadratic]
      dsimp [f]
      congr 1
      ring
    simpa only [S, heq] using (rational_weyl hq hA N h B C)
  have hm : (∑ h ∈ Icc 1 H, S h ^ 2) ≤
      H * (N:ℝ) + 2 * q * ∑ h ∈ Icc 1 H, ∑ l ∈ Icc 1 N, kernel N (α * b * h * l) := by
    have ht := sum_le_sum (s := Icc 1 H) (fun h _ => hw h)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel,
        ← Finset.mul_sum] at ht
    exact ht
  have hcs : (∑ h ∈ Icc 1 H, S h)^2 ≤ (H:ℝ) * ∑ h ∈ Icc 1 H, S h^2 := by
    simpa [Nat.card_Icc] using sum_mul_sq_le_sq_mul_sq (Icc 1 H) (fun _ => (1:ℝ)) S
  have hcombined := hcs.trans (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))
  have hc : ((resonant H N f).card:ℝ) * H ≤
      4 * ((N:ℝ) + 2 * ∑ h ∈ Icc 1 H, S h) := fejer_card hH N f
  have hc2 := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hc 2
  linarith [sq_nonneg ((N:ℝ) - 2 * ∑ h ∈ Icc 1 H, S h)]





theorem divisor_reindex {H N b Z : ℕ} (hb : 0 < b) (hZ : b*H*N ≤ Z)
    (K : ℕ → ℝ) (hK : ∀ i, 0 ≤ K i) :
    (∑ h ∈ Icc 1 H, ∑ l ∈ Icc 1 N, K (b*h*l)) ≤
      ∑ k ∈ Icc 1 Z, (k.divisors.card : ℝ) * K k := by
  let S := Icc 1 H ×ˢ Icc 1 N
  let T : Finset (Σ _ : ℕ, ℕ) := (Icc 1 Z).sigma Nat.divisors
  let φ : ℕ × ℕ → (Σ _ : ℕ, ℕ) := fun x => ⟨b*x.1*x.2, x.1⟩
  have hs : S.image φ ⊆ T := by
    intro p hp
    obtain ⟨⟨h,l⟩, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨hu,hv⟩ := mem_product.mp hx
    obtain ⟨h1,h2⟩ := mem_Icc.mp hu
    obtain ⟨l1,l2⟩ := mem_Icc.mp hv
    have hp' : 0 < b*h*l := Nat.mul_pos (Nat.mul_pos hb h1) l1
    have hu' : b*h*l ≤ Z := (Nat.mul_le_mul (Nat.mul_le_mul_left b h2) l2).trans hZ
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp',hu'⟩, Nat.mem_divisors.mpr
      ⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) _,hp'.ne'⟩⟩
  have hinj : Set.InjOn φ ↑S := by
    rintro ⟨h,l⟩ hx ⟨h',l'⟩ _ he
    have h1 : b*h*l = b*h'*l' := congrArg Sigma.fst he
    have h2 : h = h' := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) he
    have hh : 0 < h := (mem_Icc.mp (mem_product.mp hx).1).1
    rw [← h2] at h1
    have hl := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hb hh) h1
    rw [h2,hl]
  have ht := sum_le_sum_of_subset_of_nonneg
    (f := fun p : Σ _ : ℕ, ℕ => K p.1) hs (fun _ _ _ => hK _)
  rw [sum_image hinj] at ht
  simpa only [S,φ,T,sum_product,sum_sigma,sum_const,nsmul_eq_mul] using ht

theorem kernel_even (N : ℕ) (t : ℝ) : kernel N (-t) = kernel N t := by
  have hle : ∀ x : ℝ, angleDist (-x) ≤ angleDist x := by
    intro x
    apply (round_le (-x) (-(round x))).trans
    rw [Int.cast_neg, show -x - -(↑(round x) : ℝ) = -(x - ↑(round x)) by ring, abs_neg]
    exact le_rfl
  have hd : angleDist (-t) = angleDist t := le_antisymm (hle t) (by simpa using hle (-t))
  simp only [kernel,hd]

theorem kernel_divisor_reindex {H N Z : ℕ} {b : ℤ} (hb : b ≠ 0)
    (hZ : b.natAbs*H*N ≤ Z) (α : ℝ) :
    (∑ h ∈ Icc 1 H, ∑ l ∈ Icc 1 N, kernel N (α * b * h * l)) ≤
      ∑ k ∈ Icc 1 Z, (k.divisors.card : ℝ) * kernel N (α*k) := by
  have hmul : ∀ h l : ℕ, kernel N (α * b * h * l) = kernel N (α * ↑(b.natAbs*h*l)) := by
    intro h l
    have hab : (b.natAbs : ℝ) = |(b : ℝ)| := by
      have hh := congrArg (fun i : ℤ => (i : ℝ)) (Int.natCast_natAbs b)
      simpa only [Int.cast_natCast, Int.cast_abs] using hh
    rw [Nat.cast_mul, Nat.cast_mul,hab]
    rcases le_total 0 (b:ℝ) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      congr 1
      ring
    · rw [abs_of_nonpos hneg, show α * (-(b:ℝ) * h * l) = -(α * b * h * l) by ring,
        kernel_even]
  simp_rw [hmul]
  exact divisor_reindex (Int.natAbs_pos.mpr hb) hZ
    (fun k => kernel N (α*k)) (fun _ => kernel_nonneg _ _)


theorem kernel_cauchy {H N Z : ℕ} {b : ℤ} (hb : b ≠ 0)
    (hZ : b.natAbs*H*N ≤ Z) (α : ℝ) :
    (∑ h ∈ Icc 1 H, ∑ l ∈ Icc 1 N, kernel N (α * b * h * l))^2 ≤
      (∑ k ∈ Icc 1 Z, (k.divisors.card : ℝ)^2) *
      ∑ k ∈ Icc 1 Z, kernel N (α*k)^2 := by
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => kernel_nonneg _ _)
    (kernel_divisor_reindex hb hZ α) 2).trans ?_
  exact sum_mul_sq_le_sq_mul_sq (Icc 1 Z) (fun k => (k.divisors.card : ℝ))
    (fun k => kernel N (α*k))



def radial (r : ℕ) (t : ℝ) : ℕ := ⌊2 * (r:ℝ) * angleDist t⌋₊

def potential (r N j : ℕ) : ℝ :=
  8 * N * ((r:ℝ)+N)^2 / ((r:ℝ) + N * ((j:ℝ)+1))

theorem radial_le (r : ℕ) (t : ℝ) : radial r t ≤ r := by
  have h : 0 ≤ 2 * (r:ℝ) * angleDist t :=
    mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (abs_nonneg _)
  have hf := Nat.floor_le h
  have hu := mul_le_mul_of_nonneg_left (abs_sub_round t)
    (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (Nat.cast_nonneg (α:=ℝ) r))
  change 2 * (r:ℝ) * angleDist t ≤ 2 * (r:ℝ) * (1/2) at hu
  unfold radial
  exact_mod_cast (show (⌊2 * (r:ℝ) * angleDist t⌋₊:ℝ) ≤ r by linarith)

theorem radial_weight (r N : ℕ) (t : ℝ) :
    kernel N t * radial r t ≤ (r:ℝ) := by
  by_cases h : angleDist t = 0
  · simp [radial,h]
  have hd : 0 < angleDist t := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h)
  have hf : (radial r t:ℝ) ≤ 2 * (r:ℝ) * angleDist t :=
    Nat.floor_le (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hd.le)
  have hker : kernel N t ≤ 1 / (2 * angleDist t) := by
    rw [kernel, ite_eq_right h]
    exact min_le_right _ _
  apply (mul_le_mul hker hf (Nat.cast_nonneg _) (div_nonneg zero_le_one
    (mul_nonneg zero_le_two hd.le))).trans
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos two_pos hd)]
  linarith

private theorem potential_mono {r : ℕ} (hr : 0 < r) (N j : ℕ) :
    0 ≤ potential r N j - potential r N (j+1) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have hd : 0 < (r:ℝ)+ N * ((j:ℝ)+1) := add_pos_of_pos_of_nonneg hr'
    (mul_nonneg hN (by linarith))
  rw [sub_nonneg, potential, potential, Nat.cast_add, Nat.cast_one]
  exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) hN) (sq_nonneg _))
    hd (by linarith)

theorem kernel_telescope {r : ℕ} (hr : 0 < r) (N : ℕ) (t : ℝ) :
    kernel N t ^ 2 ≤ potential r N (radial r t) - potential r N (radial r t + 1) := by
  let j := radial r t
  let d : ℝ := (r:ℝ) + N * ((j:ℝ) + 1)
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have hd : 0 < d := add_pos_of_pos_of_nonneg hr' (mul_nonneg hN (by linarith))
  have hNd : (N:ℝ) ≤ d := by
    dsimp [d]
    linarith [mul_nonneg hN hj]
  have hdN : 0 < d + N := by linarith
  have hkd : kernel N t * d ≤ 2 * N * ((r:ℝ)+N) := by
    have h1 := mul_le_mul_of_nonneg_right (kernel_le N t) (show 0 ≤ (r:ℝ)+N by linarith)
    have h2 := mul_le_mul_of_nonneg_right (radial_weight r N t) hN
    change kernel N t * (j:ℝ) * N ≤ (r:ℝ)*N at h2
    dsimp [d]
    linarith [sq_nonneg (N:ℝ)]
  have hs := pow_le_pow_left₀ (mul_nonneg (kernel_nonneg N t) hd.le) hkd 2
  have hsq : kernel N t ^ 2 * (d * (d+N)) ≤ 8 * N * ((r:ℝ)+N)^2 * N := by
    have hu := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hNd hd.le) (sq_nonneg (kernel N t))
    linarith
  have hnext : (r:ℝ) + N * ((↑(j+1:ℕ):ℝ)+1) = d + N := by dsimp [d]; push_cast; ring
  change _ ≤ 8 * N * ((r:ℝ)+N)^2 / d -
    8 * N * ((r:ℝ)+N)^2 / ((r:ℝ) + N * ((↑(j+1:ℕ):ℝ)+1))
  rw [hnext,div_sub_div _ _ hd.ne' hdN.ne', le_div_iff₀ (mul_pos hd hdN)]
  linarith

theorem sum_potential {r : ℕ} (hr : 0 < r) (N M : ℕ) :
    ∑ j ∈ range M, (potential r N j - potential r N (j+1)) ≤
      8 * N * ((r:ℝ)+N) := by
  have ht : (∑ j ∈ range M, (potential r N j - potential r N (j+1))) =
      potential r N 0 - potential r N M := by
    induction M with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; ring
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have hM : (0:ℝ) ≤ M := Nat.cast_nonneg _
  have hd : 0 < (r:ℝ)+N := by linarith
  have h0 : potential r N 0 = 8*N*((r:ℝ)+N) := by
    rw [potential, Nat.cast_zero, zero_add, mul_one, div_eq_iff hd.ne']
    ring
  have hpos : 0 ≤ potential r N M := div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hN) (sq_nonneg _))
    (add_nonneg hr'.le (mul_nonneg hN (by linarith)))
  rw [ht,h0]
  exact sub_le_self _ hpos


def centered (t : ℝ) : ℝ := t - round t
def side (t : ℝ) : Bool := decide (0 ≤ centered t)

private theorem radial_close {r : ℕ} (hr : 0 < r) {x y : ℝ}
    (hs : side x = side y) (hj : radial r x = radial r y) :
    |centered x - centered y| < 1 / (2 * (r:ℝ)) := by
  have hrp : (0:ℝ) < r := by exact_mod_cast hr
  have hr2 : 0 < 2 * (r:ℝ) := by linarith
  have hlo : ∀ t : ℝ, (radial r t:ℝ) ≤ 2 * (r:ℝ) * angleDist t :=
    fun _ => Nat.floor_le (mul_nonneg hr2.le (abs_nonneg _))
  have hhi : ∀ t : ℝ, 2 * (r:ℝ) * angleDist t < (radial r t:ℝ) + 1 :=
    fun _ => Nat.lt_floor_add_one _
  have hloX := hlo x
  have hhiX := hhi x
  rw [hj] at hloX hhiX
  have hdiff : |angleDist x - angleDist y| < 1 / (2 * (r:ℝ)) := by
    rw [abs_lt, ← neg_div, div_lt_iff₀ hr2, lt_div_iff₀ hr2]
    constructor <;> linarith [hlo y,hhi y]
  change |(|centered x| - |centered y|)| < _ at hdiff
  by_cases h : 0 ≤ centered x
  · have hy : 0 ≤ centered y := by simpa [side,h] using hs.symm
    rwa [abs_of_nonneg h,abs_of_nonneg hy] at hdiff
  · have hy : ¬ 0 ≤ centered y := by simpa [side,h] using hs.symm
    rw [abs_of_neg (lt_of_not_ge h), abs_of_neg (lt_of_not_ge hy),
      show -centered x - -centered y = -(centered x - centered y) by ring, abs_neg] at hdiff
    exact hdiff

def cell (r : ℕ) (α : ℝ) (k : ℕ) : ℕ × Bool × ℕ :=
  (k / (r/2+1), side (α*k), radial r (α*k))

theorem cell_injective {r : ℕ} {a : ℤ} {α : ℝ}
    (hr : 0 < r) (hcop : IsCoprime (r:ℤ) a)
    (herr : |α - (a:ℝ) / r| ≤ 1 / (r:ℝ)^2) :
    Function.Injective (cell r α) := by
  have noclash : ∀ k l : ℕ, k < l → cell r α k = cell r α l → False := by
    intro k l hkl hc
    have hblock : k / (r/2+1) = l / (r/2+1) := congrArg Prod.fst hc
    have hs : side (α*k) = side (α*l) := congrArg (fun p => p.2.1) hc
    have hj : radial r (α*k) = radial r (α*l) := congrArg (fun p => p.2.2) hc
    have hk := Nat.div_add_mod k (r/2+1)
    have hl := Nat.div_add_mod l (r/2+1)
    rw [hblock] at hk
    have hd : 2 * (l-k) ≤ r := by
      have hm := Nat.mod_lt l (show 0 < r/2+1 by omega)
      omega
    have hsep := rational_separation hr hcop (show 0 < l-k by omega) hd herr
    have hclose := radial_close hr hs.symm hj.symm
    have hub : angleDist (α * ↑(l-k)) ≤ |centered (α*l) - centered (α*k)| := by
      apply (round_le (α * ↑(l-k)) (round (α*l)-round (α*k))).trans
      rw [Nat.cast_sub hkl.le, Int.cast_sub]
      apply le_of_eq
      congr 1
      unfold centered
      ring
    exact (not_lt.mpr (hsep.trans hub)) hclose
  intro k l hk
  rcases lt_trichotomy k l with h|h|h
  · exact (noclash k l h hk).elim
  · exact h
  · exact (noclash l k h hk.symm).elim



theorem kernel_square_sum {r : ℕ} {a : ℤ} {α : ℝ}
    (hr : 0 < r) (hcop : IsCoprime (r:ℤ) a)
    (herr : |α - (a:ℝ) / r| ≤ 1 / (r:ℝ)^2) (N Z : ℕ) :
    (∑ k ∈ Icc 1 Z, kernel N (α*k)^2) ≤
      16 * ((↑(Z / (r/2+1) + 1:ℕ):ℝ)) * N * ((r:ℝ)+N) := by
  let B := Z / (r/2+1) + 1
  let T : Finset (ℕ × Bool × ℕ) := range B ×ˢ (univ ×ˢ range (r+1))
  let w : ℕ → ℝ := fun j => potential r N j - potential r N (j+1)
  let F : ℕ × Bool × ℕ → ℝ := fun p => w p.2.2
  have hs : (Icc 1 Z).image (cell r α) ⊆ T := by
    intro p hp
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp hk).2)),
       mem_product.mpr ⟨mem_univ _, mem_range.mpr (Nat.lt_succ_of_le (radial_le r _))⟩⟩
  have himg := sum_le_sum_of_subset_of_nonneg (f:=F) hs
    (fun _ _ _ => potential_mono hr N _)
  rw [sum_image (cell_injective hr hcop herr).injOn] at himg
  have ht : (∑ p ∈ T, F p) = B * ((2:ℝ) * ∑ j ∈ range (r+1), w j) := by
    simp [T,F,sum_product,sum_const,nsmul_eq_mul]
  calc
    _ ≤ ∑ k ∈ Icc 1 Z, F (cell r α k) :=
      sum_le_sum fun _ _ => kernel_telescope hr N _
    _ ≤ ∑ p ∈ T, F p := himg
    _ = _ := ht
    _ ≤ (B:ℝ) * (2 * (8 * N * ((r:ℝ)+N))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_potential hr N (r+1))
        zero_le_two) (Nat.cast_nonneg B)
    _ = _ := by dsimp [B]; ring

end SmoothPred.D5
end
end

end


section
section
open Finset Real
noncomputable section
namespace SmoothPred.D5

private theorem shift_sum (Z : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Icc 1 (Z+1), f i = f 1 + ∑ i ∈ Icc 1 Z, f (i+1) := by
  induction Z with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, sum_Icc_succ_top (by omega)]
    ring



theorem divisor_square_log {Z : ℕ} (hZ : 8 ≤ Z) :
    (∑ k ∈ Icc 1 Z, (k.divisors.card:ℝ)^2) ≤
      9 * (Z:ℝ) * (1 + log Z)^3 := by
  have hpow : (Z+1)^3 ≤ Z^4 := by
    calc
      _ ≤ (2*Z)^3 := Nat.pow_le_pow_left (by omega) _
      _ = 8 * Z^3 := by ring
      _ ≤ Z * Z^3 := Nat.mul_le_mul_right _ hZ
      _ = Z^4 := by ring
  have h := D1.progression_divisors_sq_harmonic (𝕜:=ℝ) (A:=1) (H:=Z)
    (by omega : 1*Z+1 ≤ Z+1) hpow le_rfl
  simp only [one_mul] at h
  have hsum : 0 ≤ ∑ j ∈ Icc 1 Z, (1:ℝ)/j :=
    sum_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hupper := h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hsum (D8.harmonic_bound Z) 3)
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
  have hZ1 : (1:ℝ) ≤ Z := by exact_mod_cast (show 1 ≤ Z by omega)
  have hlog : (1:ℝ) ≤ 1 + log Z := by linarith [Real.log_natCast_nonneg Z]
  have hlarge : (1:ℝ) ≤ Z * (1 + log Z)^3 := by
    exact one_le_mul_of_one_le_of_one_le hZ1 (one_le_pow₀ hlog)
  calc
    _ ≤ ∑ k ∈ Icc 1 (Z+1), (k.divisors.card:ℝ)^2 := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi; exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans (by omega)⟩
      · exact fun _ _ _ => sq_nonneg _
    _ ≤ _ := by
      rw [shift_sum Z (fun i => (i.divisors.card:ℝ)^2)]
      simp only [Nat.divisors_one,card_singleton,Nat.cast_one,one_pow]
      linarith

theorem block_count {r : ℕ} (hr : 0 < r) (Z : ℕ) :
    (↑(Z / (r/2+1) + 1:ℕ):ℝ) ≤ 2 * ((Z:ℝ) / r + 1) := by
  have hrp : 0 < (r:ℝ) := by exact_mod_cast hr
  have hq : Z / (r/2+1) * r ≤ 2*Z := by
    calc
      _ ≤ Z / (r/2+1) * (2*(r/2+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (Z / (r/2+1) * (r/2+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self Z _)
  have ht : (↑(Z / (r/2+1):ℕ):ℝ) ≤ 2 * ((Z:ℝ) / r) := by
    rw [← mul_div_assoc, le_div_iff₀ hrp]
    exact_mod_cast hq
  rw [Nat.cast_succ]
  linarith

def loss (r Z N : ℕ) : ℝ := (1 + log Z)^3 *
    (1/(r:ℝ) + 1/(Z:ℝ) + 1/(N:ℝ) + (r:ℝ)/(Z*N:ℝ))

theorem loss_nonneg (r Z N : ℕ) : 0 ≤ loss r Z N :=
  mul_nonneg (pow_nonneg (add_nonneg zero_le_one (log_natCast_nonneg _)) _)
    (add_nonneg (add_nonneg (add_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
      (div_nonneg zero_le_one (Nat.cast_nonneg _))) (div_nonneg zero_le_one (Nat.cast_nonneg _)))
      (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))


theorem product_frequency_bound {r H N Z : ℕ} {a b : ℤ} {α : ℝ}
    (hr : 0 < r) (hcop : IsCoprime (r:ℤ) a)
    (herr : |α - (a:ℝ) / r| ≤ 1 / (r:ℝ)^2)
    (hN : 0 < N) (hb : b ≠ 0) (hZ : 8 ≤ Z) (hle : b.natAbs*H*N ≤ Z) :
    (∑ h ∈ Icc 1 H, ∑ l ∈ Icc 1 N, kernel N (α * b * h * l)) ≤
      18 * (Z:ℝ) * N * √(loss r Z N) := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hz : 0 < (Z:ℝ) := by exact_mod_cast (show 0 < Z by omega)
  have hblock := block_count hr Z
  have hker := kernel_square_sum hr hcop herr N Z
  have hker' : (∑ k ∈ Icc 1 Z, kernel N (α*k)^2) ≤
      32 * ((Z:ℝ)/r + 1) * N * ((r:ℝ)+N) := by
    refine hker.trans ?_
    apply mul_le_mul_of_nonneg_right _ (add_nonneg hp.le hn.le)
    apply mul_le_mul_of_nonneg_right _ hn.le
    linarith
  have hdiv := divisor_square_log hZ
  have hdiv0 : 0 ≤ 9 * (Z:ℝ) * (1 + log Z)^3 :=
    le_trans (sum_nonneg fun _ _ => sq_nonneg _) hdiv
  have hsq := (kernel_cauchy hb hle α).trans
    (mul_le_mul hdiv hker' (sum_nonneg fun _ _ => sq_nonneg _) hdiv0)
  have hrewrite :
      9 * (Z:ℝ) * (1 + log Z)^3 * (32 * ((Z:ℝ)/r + 1) * N * ((r:ℝ)+N)) =
        288 * ((Z:ℝ)*N)^2 * loss r Z N := by
    unfold loss
    field_simp
    ring
  rw [hrewrite] at hsq
  have hl := loss_nonneg r Z N
  have hn0 : 0 ≤ 18 * (Z:ℝ) * N * √(loss r Z N) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hz.le) hn.le) (sqrt_nonneg _)
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) hn0
  rw [mul_pow, Real.sq_sqrt hl]
  refine hsq.trans ?_
  apply mul_le_mul_of_nonneg_right _ hl
  nlinarith only [sq_nonneg ((Z:ℝ)*N)]





theorem resonance_fraction {q H r N : ℕ} {a b : ℤ} {A α : ℝ}
    (hH : 0 < H) (hq : 0 < q) (hA : (q:ℝ) * (2*A) = b*α)
    (hr : 0 < r) (hcop : IsCoprime (r:ℤ) a)
    (herr : |α - (a:ℝ) / r| ≤ 1 / (r:ℝ)^2)
    (hN : 0 < N) (hb : b ≠ 0) (hZ : 8 ≤ b.natAbs*H*N) (B C : ℝ) :
    let f : ℕ → ℝ := fun j => A * j^2 + B * j + C
    (((resonant H N f).card:ℝ) / N)^2 ≤
      32 / (H:ℝ)^2 + 128 / (N:ℝ) +
        4608 * q * (b.natAbs:ℝ) * √(loss r (b.natAbs*H*N) N) := by
  intro f
  have hh : (0:ℝ) < H := by exact_mod_cast hH
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hw := quadratic_resonant_count hH hq hA N B C
  have hu := product_frequency_bound hr hcop herr hN hb hZ (le_refl (b.natAbs*H*N))
  have hcard :=
    hw.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (mul_nonneg zero_le_two hq'.le)))
      (mul_nonneg (by norm_num) hh.le)))
  apply le_of_mul_le_mul_right _ (show 0 < ((N:ℝ)*H)^2 from pow_pos (mul_pos hn hh) 2)
  rw [← mul_pow, show ((resonant H N f).card:ℝ) / N * ((N:ℝ)*H) =
    ((resonant H N f).card:ℝ) * H by rw [← mul_assoc, div_mul_cancel₀ _ hn.ne']]
  refine hcard.trans_eq ?_
  rw [Nat.cast_mul, Nat.cast_mul]
  field_simp
  ring



theorem nonresonant_interval {H : ℕ} {t : ℝ} (h : 1/2 < H * angleDist t)
    (M : ℕ) (c : ℝ) :
    ‖∑ i ∈ range M, e (t*i+c)‖ ≤ (H:ℝ) := by
  apply (linear_interval _ _ _).trans
  have hd : 0 < angleDist t :=
    pos_of_mul_pos_right (show 0 < (H:ℝ) * angleDist t by linarith) (Nat.cast_nonneg _)
  rw [kernel, ite_eq_right hd.ne']
  apply (min_le_right _ _).trans
  rw [div_le_iff₀ (mul_pos two_pos hd)]
  linarith




theorem sum_line_bounds {H N T : ℕ} (f c : ℕ → ℝ) (M : ℕ → ℕ)
    (w : ℕ → ℂ) (hM : ∀ j ∈ range N, M j ≤ T) (hw : ∀ j ∈ range N, ‖w j‖ ≤ 1) :
    ‖∑ j ∈ range N, w j * ∑ i ∈ range (M j), e (f j*i+c j)‖ ≤
      (N:ℝ) * H + (resonant H N f).card * (T:ℝ) := by
  calc
    _ ≤ ∑ j ∈ range N, ‖w j * ∑ i ∈ range (M j), e (f j*i+c j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range N, ((H:ℝ) + if H * angleDist (f j) ≤ 1/2 then (T:ℝ) else 0) := by
      apply sum_le_sum
      intro j hj
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_right (hw j hj) (norm_nonneg _)).trans
      rw [one_mul]
      split
      · apply (linear_interval _ _ _).trans
        apply (kernel_le _ _).trans
        exact (Nat.cast_le.mpr (hM j hj)).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
      · rename_i h
        rw [add_zero]
        exact nonresonant_interval (lt_of_not_ge h) _ _
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_range, nsmul_eq_mul,
        nsmul_eq_mul, resonant]



theorem quadratic_line_sum {q H r N T : ℕ} {a b : ℤ} {A α : ℝ}
    (hH : 0 < H) (hq : 0 < q) (hA : (q:ℝ) * (2*A) = b*α)
    (hr : 0 < r) (hcop : IsCoprime (r:ℤ) a)
    (herr : |α - (a:ℝ) / r| ≤ 1 / (r:ℝ)^2)
    (hN : 0 < N) (hb : b ≠ 0) (hZ : 8 ≤ b.natAbs*H*N) (B C : ℝ)
    (c : ℕ → ℝ) (M : ℕ → ℕ) (w : ℕ → ℂ)
    (hM : ∀ j ∈ range N, M j ≤ T) (hw : ∀ j ∈ range N, ‖w j‖ ≤ 1) :
    let f : ℕ → ℝ := fun j => A * j^2 + B * j + C
    ‖∑ j ∈ range N, w j * ∑ i ∈ range (M j), e (f j*i+c j)‖ ≤
      (N:ℝ)*H + (N:ℝ)*T * √(32/(H:ℝ)^2 + 128/(N:ℝ) +
       4608 * q * (b.natAbs:ℝ) * √(loss r (b.natAbs*H*N) N)) := by
  intro f
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hres := resonance_fraction hH hq hA hr hcop herr hN hb hZ B C
  have hs := Real.sqrt_le_sqrt hres
  rw [Real.sqrt_sq (div_nonneg (Nat.cast_nonneg _) hn.le), div_le_iff₀ hn] at hs
  refine (sum_line_bounds (H:=H) f c M w hM hw).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg T)).trans_eq ?_
  ring

end SmoothPred.D5
end
end


section
open Finset Real
noncomputable section
namespace SmoothPred.D5





inductive Dir where
  | first
  | second
  | both

abbrev Point := ℤ × ℤ

def lead (d : Dir) (u v w : ℤ) : ℤ :=
  match d with
  | .first => u
  | .second => w
  | .both => u+v+w

def leadingNumerator (d : Dir) (u v w : ℤ) : ℤ := 2 * lead d u v w

theorem choose_direction {u v w : ℤ} (hne : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) :
    ∃ d : Dir, leadingNumerator d u v w ≠ 0 := by
  by_cases hu : u = 0
  · by_cases hw : w = 0
    · exact ⟨.both, by simp only [leadingNumerator,lead]; omega⟩
    · exact ⟨.second, by simp only [leadingNumerator,lead]; omega⟩
  · exact ⟨.first, by simp only [leadingNumerator,lead]; omega⟩

theorem numerator_bound (d : Dir) (u v w : ℤ) :
    (leadingNumerator d u v w).natAbs ≤ 2 * (u.natAbs + v.natAbs + w.natAbs) := by
  cases d <;> simp only [leadingNumerator,lead] <;> omega

def decode (d : Dir) (s : ℤ × ℕ) : Point :=
  match d with
  | .first => (s.2,s.1)
  | .second => (s.1,s.2)
  | .both => (s.2,(s.2:ℤ)+s.1)

def encode (d : Dir) (p : Point) : ℤ × ℕ :=
  match d with
  | .first => (p.2,p.1.toNat)
  | .second => (p.1,p.2.toNat)
  | .both => (p.2-p.1,p.1.toNat)

theorem encode_decode (d : Dir) (s : ℤ × ℕ) : encode d (decode d s) = s := by
  cases d <;> simp [decode,encode]

theorem decode_encode (d : Dir) (p : Point) (h1 : 0 ≤ p.1) (h2 : 0 ≤ p.2) :
    decode d (encode d p) = p := by
  cases d <;> simp [decode,encode,Int.toNat_of_nonneg h1,Int.toNat_of_nonneg h2]

def rows (N : ℕ) : Finset ℤ := Icc (-(N:ℤ)) (N:ℤ)
def InBox (N : ℕ) (p : Point) : Prop :=
  0 ≤ p.1 ∧ p.1 < (N:ℤ) ∧ 0 ≤ p.2 ∧ p.2 < (N:ℤ)

theorem encode_in_box {N : ℕ} {p : Point} (d : Dir) (hp : InBox N p) :
    encode d p ∈ rows N ×ˢ range N := by
  unfold InBox at hp
  cases d <;> simp only [rows,encode,mem_product,mem_Icc,mem_range] <;> omega

theorem count_rows (N : ℕ) : (rows N).card = 2*N+1 := by
  rw [rows,Int.card_Icc]
  omega



theorem pad_box {N : ℕ} {S : Finset Point} (d : Dir)
    (hS : ∀ p ∈ S, InBox N p) (F : Point → ℂ) :
    ∑ p ∈ S, F p =
      ∑ z ∈ rows N, ∑ j ∈ range N, if decode d (z,j) ∈ S then F (decode d (z,j)) else 0 := by
  let T := rows N ×ˢ range N
  let G : Point → ℂ := fun p => if p ∈ S then F p else 0
  have hsub : S ⊆ T.image (decode d) := by
    intro p hp
    have hi := hS p hp
    exact mem_image.mpr ⟨encode d p,encode_in_box d hi,decode_encode d p hi.1 hi.2.2.1⟩
  have hinj : Set.InjOn (decode d) ↑T := by
    intro p _ q _ he
    simpa only [encode_decode] using congrArg (encode d) he
  calc
    _ = ∑ p ∈ S, G p := sum_congr rfl fun p hp => by simp [G,hp]
    _ = ∑ p ∈ T.image (decode d), G p :=
      sum_subset hsub (fun p _ hp => by simp [G,hp])
    _ = _ := by rw [sum_image hinj]; simp only [T,G,sum_product]

def form (u v w : ℤ) (p : Point) : ℝ :=
  (u:ℝ) * (p.1:ℝ)^2 + (v:ℝ) * p.1 * p.2 + (w:ℝ) * (p.2:ℝ)^2

def linearCoeff (d : Dir) (v w z : ℤ) : ℝ :=
  match d with
  | .first => (v:ℝ)*z
  | .second => (v:ℝ)*z
  | .both => ((v:ℝ)+2*w)*z

def constantCoeff (d : Dir) (u w z : ℤ) : ℝ :=
  match d with
  | .first => (w:ℝ)*(z:ℝ)^2
  | .second => (u:ℝ)*(z:ℝ)^2
  | .both => (w:ℝ)*(z:ℝ)^2

theorem direction_expansion (d : Dir) (u v w z : ℤ) (j : ℕ) :
    form u v w (decode d (z,j)) =
      lead d u v w * (j:ℝ)^2 + linearCoeff d v w z * j + constantCoeff d u w z := by
  cases d <;> simp only [form,decode,lead,linearCoeff,constantCoeff] <;> push_cast <;> ring


def rowCost (q H r N T : ℕ) (b : ℤ) : ℝ :=
  (N:ℝ)*H + (N:ℝ)*T * √(32/(H:ℝ)^2 + 128/(N:ℝ) +
       4608 * q * (b.natAbs:ℝ) * √(loss r (b.natAbs*H*N) N))

theorem direction_row_bound {q H r N T : ℕ} {a u v w : ℤ} {α : ℝ}
    (hH : 0 < H) (hq : 0 < q) (hr : 0 < r) (hcop : IsCoprime (r:ℤ) a)
    (herr : |α - (a:ℝ) / r| ≤ 1 / (r:ℝ)^2)
    (hN : 0 < N) (hbig : 8 ≤ H*N)
    (d : Dir) (hb : leadingNumerator d u v w ≠ 0) (z : ℤ)
    (S : Finset Point) (c : Point → ℝ) (M : Point → ℕ) (W : Point → ℂ)
    (hM : ∀ p ∈ S, M p ≤ T) (hW : ∀ p ∈ S, ‖W p‖ ≤ 1) :
    ‖∑ j ∈ range N,
      if decode d (z,j) ∈ S then W (decode d (z,j)) *
        ∑ i ∈ range (M (decode d (z,j))),
          e (α / q * form u v w (decode d (z,j)) * i + c (decode d (z,j)))
      else 0‖ ≤ rowCost q H r N T (leadingNumerator d u v w) := by
  let b := leadingNumerator d u v w
  let A := α / q * lead d u v w
  let B := α / q * linearCoeff d v w z
  let C := α / q * constantCoeff d u w z
  let p : ℕ → Point := fun j => decode d (z,j)
  let M' : ℕ → ℕ := fun j => if p j ∈ S then M (p j) else 0
  let W' : ℕ → ℂ := fun j => if p j ∈ S then W (p j) else 0
  have hM' : ∀ j ∈ range N, M' j ≤ T := by
    intro j _
    unfold M'
    split
    · exact hM _ ‹_›
    · exact Nat.zero_le _
  have hW' : ∀ j ∈ range N, ‖W' j‖ ≤ 1 := by
    intro j _
    unfold W'
    split
    · exact hW _ ‹_›
    · simp
  have hA : (q:ℝ)*(2*A) = b*α := by
    have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    dsimp [A,b,leadingNumerator]
    push_cast
    field_simp
  have hZ : 8 ≤ b.natAbs*H*N := by
    have hp : 1 ≤ b.natAbs := Int.natAbs_pos.mpr hb
    have hm := Nat.mul_le_mul_right (H*N) hp
    rw [one_mul, ← mul_assoc] at hm
    exact hbig.trans hm
  have he := quadratic_line_sum hH hq hA hr hcop herr hN hb hZ B C
    (fun j => c (p j)) M' W' hM' hW'
  refine le_trans (le_of_eq ?_) he
  congr 1
  apply sum_congr rfl
  intro j _
  have heq : α / q * form u v w (decode d (z,j)) = A * (j:ℝ)^2 + B*j + C := by
    rw [direction_expansion]
    dsimp [A,B,C]
    ring
  rw [heq]
  by_cases hj : decode d (z,j) ∈ S <;> simp [M',W',p,hj]





theorem nonzero_form_bound {q H r N T : ℕ} {a u v w : ℤ} {α : ℝ}
    (hH : 0 < H) (hq : 0 < q) (hr : 0 < r) (hcop : IsCoprime (r:ℤ) a)
    (herr : |α - (a:ℝ) / r| ≤ 1 / (r:ℝ)^2)
    (hN : 0 < N) (hbig : 8 ≤ H*N)
    (hne : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0)
    (S : Finset Point) (hS : ∀ p ∈ S, InBox N p)
    (k₀ : Point → ℤ) (c : Point → ℝ) (M : Point → ℕ) (W : Point → ℂ)
    (hM : ∀ p ∈ S, M p ≤ T) (hW : ∀ p ∈ S, ‖W p‖ ≤ 1) :
    ∃ b : ℤ, b ≠ 0 ∧ b.natAbs ≤ 2*(u.natAbs+v.natAbs+w.natAbs) ∧
      ‖∑ p ∈ S, W p * ∑ i ∈ range (M p),
        e (α / q * form u v w p * ((k₀ p:ℝ)+i) + c p)‖ ≤
          (2*(N:ℝ)+1) * rowCost q H r N T b := by
  obtain ⟨d,hb⟩ := choose_direction hne
  refine ⟨leadingNumerator d u v w, hb, numerator_bound _ _ _ _, ?_⟩
  let c' : Point → ℝ := fun p => α / q * form u v w p * k₀ p + c p
  let F : Point → ℂ := fun p => W p * ∑ i ∈ range (M p),
    e (α / q * form u v w p * i + c' p)
  have he : (∑ p ∈ S, W p * ∑ i ∈ range (M p),
      e (α / q * form u v w p * ((k₀ p:ℝ)+i) + c p)) = ∑ p ∈ S, F p := by
    apply sum_congr rfl
    intro p _
    unfold F
    apply congrArg (fun val : ℂ => W p * val)
    apply sum_congr rfl
    intro i _
    apply congrArg e
    dsimp [c']
    ring
  rw [he,pad_box d hS F]
  apply (norm_sum_le _ _).trans
  have hz := sum_le_card_nsmul (rows N)
    (fun z => ‖∑ j ∈ range N, if decode d (z,j) ∈ S then F (decode d (z,j)) else 0‖)
    (rowCost q H r N T (leadingNumerator d u v w))
    (fun z _ => direction_row_bound hH hq hr hcop herr hN hbig d hb z S c' M W hM hW)
  simpa only [nsmul_eq_mul,count_rows,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using hz

end SmoothPred.D5
end
end


section
open Finset Real
noncomputable section
namespace SmoothPred.D5





structure PathEdge where
  left : Point
  right : Point
  g : ℕ
  g' : ℕ

def BoundedEdge (q W : ℕ) (e : PathEdge) : Prop :=
  e.g ∣ q ∧ e.g' ∣ q ∧
  e.left.1.natAbs ≤ W ∧ e.left.2.natAbs ≤ W ∧
  e.right.1.natAbs ≤ W ∧ e.right.2.natAbs ≤ W

def scale (q : ℕ) (d : PathEdge) : ℤ :=
  (↑(q / d.g) : ℤ) - (↑(q / d.g') : ℤ)

def coeffX (q : ℕ) (d : PathEdge) : ℤ := scale q d * (d.left.1 * d.right.1)
def coeffY (q : ℕ) (d : PathEdge) : ℤ :=
  scale q d * (d.left.1*d.right.2 + d.left.2*d.right.1)
def coeffZ (q : ℕ) (d : PathEdge) : ℤ := scale q d * (d.left.2 * d.right.2)

theorem scale_height (q : ℕ) (d : PathEdge) : (scale q d).natAbs ≤ q := by
  have h1 := Nat.div_le_self q d.g
  have h2 := Nat.div_le_self q d.g'
  have hb : ∀ x y n : ℕ, x ≤ n → y ≤ n → ((x:ℤ)-(y:ℤ)).natAbs ≤ n := by
    intro x y n hx hy
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs,abs_le]
    omega
  exact hb _ _ _ h1 h2

theorem edge_height {q W : ℕ} {d : PathEdge} (hd : BoundedEdge q W d) :
    (coeffX q d).natAbs + (coeffY q d).natAbs + (coeffZ q d).natAbs ≤ 4*q*W^2 := by
  obtain ⟨_,_,h1,h2,h3,h4⟩ := hd
  have hx := Nat.mul_le_mul (scale_height q d) (Nat.mul_le_mul h1 h3)
  have hz := Nat.mul_le_mul (scale_height q d) (Nat.mul_le_mul h2 h4)
  have hm : (d.left.1*d.right.2 + d.left.2*d.right.1).natAbs ≤ W*W + W*W := by
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul,Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul h1 h4) (Nat.mul_le_mul h2 h3)
  have hy := Nat.mul_le_mul (scale_height q d) hm
  unfold coeffX coeffY coeffZ
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]
  exact (Nat.add_le_add (Nat.add_le_add hx hy) hz).trans_eq (by ring)

variable {ι : Type*}

theorem path_height {q W : ℕ} (J : Finset ι) (D : ι → PathEdge)
    (hD : ∀ i ∈ J, BoundedEdge q W (D i)) :
    (∑ i ∈ J, coeffX q (D i)).natAbs + (∑ i ∈ J, coeffY q (D i)).natAbs +
      (∑ i ∈ J, coeffZ q (D i)).natAbs ≤ J.card * (4*q*W^2) := by
  apply (Nat.add_le_add (Nat.add_le_add (Int.natAbs_sum_le J _) (Int.natAbs_sum_le J _))
    (Int.natAbs_sum_le J _)).trans
  rw [← sum_add_distrib, ← sum_add_distrib]
  simpa only [smul_eq_mul] using
    sum_le_card_nsmul J (fun i => (coeffX q (D i)).natAbs + (coeffY q (D i)).natAbs +
      (coeffZ q (D i)).natAbs) (4*q*W^2) (fun i hi => edge_height (hD i hi))

def dotV (p z : Point) : ℝ := (p.1:ℝ)*z.1 + (p.2:ℝ)*z.2

def edgeSlope (d : PathEdge) (p : Point) : ℝ :=
  (1/(d.g:ℝ) - 1/(d.g':ℝ)) * dotV p d.left * dotV p d.right

def edgePhase (d : PathEdge) (p s : Point) (k : ℝ) : ℝ :=
  dotV p d.left * (dotV s d.right + k * dotV p d.right) / d.g -
  dotV p d.right * (dotV s d.left + k * dotV p d.left) / d.g'

theorem edge_affine (d : PathEdge) (p s : Point) (k : ℝ) :
    edgePhase d p s k = edgeSlope d p * k + edgePhase d p s 0 := by
  unfold edgePhase edgeSlope
  ring

private theorem div_cast {g q : ℕ} (hq : 0 < q) (hg : g ∣ q) :
    (↑(q/g:ℕ):ℝ) = (q:ℝ) / g := by
  have hp : 0 < g := Nat.pos_of_dvd_of_pos hg hq
  rw [eq_div_iff (show (g:ℝ) ≠ 0 by exact_mod_cast hp.ne')]
  exact_mod_cast Nat.div_mul_cancel hg

theorem edge_clear {q W : ℕ} (hq : 0 < q) {d : PathEdge}
    (hd : BoundedEdge q W d) (p : Point) :
    (q:ℝ) * edgeSlope d p = form (coeffX q d) (coeffY q d) (coeffZ q d) p := by
  have hs : (scale q d : ℝ) = (q:ℝ)/d.g - (q:ℝ)/d.g' := by
    rw [scale, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      div_cast hq hd.1, div_cast hq hd.2.1]
  unfold edgeSlope form coeffX coeffY coeffZ dotV
  simp only [Int.cast_mul,Int.cast_add,hs]
  ring

def pathSlope (J : Finset ι) (D : ι → PathEdge) (p : Point) : ℝ :=
  ∑ i ∈ J, edgeSlope (D i) p

def pathPhase (J : Finset ι) (D : ι → PathEdge) (p s : Point) (k : ℝ) : ℝ :=
  ∑ i ∈ J, edgePhase (D i) p s k

theorem path_clear {q W : ℕ} (hq : 0 < q) (J : Finset ι) (D : ι → PathEdge)
    (hD : ∀ i ∈ J, BoundedEdge q W (D i)) (p : Point) :
    (q:ℝ) * pathSlope J D p =
      form (∑ i ∈ J, coeffX q (D i)) (∑ i ∈ J, coeffY q (D i))
        (∑ i ∈ J, coeffZ q (D i)) p := by
  unfold pathSlope
  rw [Finset.mul_sum]
  calc
    _ = ∑ i ∈ J, form (coeffX q (D i)) (coeffY q (D i)) (coeffZ q (D i)) p :=
      sum_congr rfl fun i hi => edge_clear hq (hD i hi) p
    _ = _ := by simp only [form, Int.cast_sum, sum_add_distrib, Finset.sum_mul]

theorem path_affine (J : Finset ι) (D : ι → PathEdge) (p s : Point) (k : ℝ) :
    pathPhase J D p s k = pathSlope J D p * k + pathPhase J D p s 0 := by
  unfold pathPhase pathSlope
  rw [Finset.sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => edge_affine _ _ _ _

theorem path_nonzero {q W : ℕ} (hq : 0 < q) (J : Finset ι) (D : ι → PathEdge)
    (hD : ∀ i ∈ J, BoundedEdge q W (D i)) (hne : ∃ p, pathSlope J D p ≠ 0) :
    (∑ i ∈ J, coeffX q (D i)) ≠ 0 ∨ (∑ i ∈ J, coeffY q (D i)) ≠ 0 ∨
      (∑ i ∈ J, coeffZ q (D i)) ≠ 0 := by
  obtain ⟨p,hp⟩ := hne
  by_contra! hz
  obtain ⟨hu,hv,hw⟩ := hz
  have h := path_clear hq J D hD p
  rw [hu,hv,hw] at h
  have hf : form 0 0 0 p = 0 := by simp [form]
  rw [hf] at h
  exact (mul_ne_zero (show (q:ℝ) ≠ 0 by exact_mod_cast hq.ne') hp) h





theorem nonzero_path_bound {q H r N T W : ℕ} {a : ℤ} {α : ℝ}
    (J : Finset ι) (D : ι → PathEdge) (hD : ∀ i ∈ J, BoundedEdge q W (D i))
    (hne : ∃ p, pathSlope J D p ≠ 0)
    (hH : 0 < H) (hq : 0 < q) (hr : 0 < r) (hcop : IsCoprime (r:ℤ) a)
    (herr : |α - (a:ℝ) / r| ≤ 1 / (r:ℝ)^2)
    (hN : 0 < N) (hbig : 8 ≤ H*N)
    (S : Finset Point) (hS : ∀ p ∈ S, InBox N p)
    (s : Point → Point) (k₀ : Point → ℤ) (M : Point → ℕ) (w : Point → ℂ)
    (hM : ∀ p ∈ S, M p ≤ T) (hw : ∀ p ∈ S, ‖w p‖ ≤ 1) :
    ∃ b : ℤ, b ≠ 0 ∧ b.natAbs ≤ 8*J.card*q*W^2 ∧
      ‖∑ p ∈ S, w p * ∑ j ∈ range (M p),
        e (α * pathPhase J D p (s p) ((k₀ p:ℝ)+j))‖ ≤
          (2*(N:ℝ)+1) * rowCost q H r N T b := by
  let A := ∑ i ∈ J, coeffX q (D i)
  let B := ∑ i ∈ J, coeffY q (D i)
  let C := ∑ i ∈ J, coeffZ q (D i)
  let c : Point → ℝ := fun p => α * pathPhase J D p (s p) 0
  have hn : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 := path_nonzero hq J D hD hne
  obtain ⟨b,hb,hb',hbound⟩ := nonzero_form_bound hH hq hr hcop herr hN hbig hn S hS
    k₀ c M w hM hw
  refine ⟨b,hb,?_,?_⟩
  · exact hb'.trans ((Nat.mul_le_mul_left 2 (path_height J D hD)).trans_eq (by ring))
  · have hqp : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have heq : ∀ p : Point, ∀ t : ℝ, α * pathPhase J D p (s p) t =
        α / q * form A B C p * t + c p := by
      intro p t
      have hc : (q:ℝ) * pathSlope J D p = form A B C p := path_clear hq J D hD p
      rw [path_affine, ← hc]
      dsimp [c]
      field_simp
    have hrewrite : (∑ p ∈ S, w p * ∑ j ∈ range (M p),
        e (α * pathPhase J D p (s p) ((k₀ p:ℝ)+j))) =
        ∑ p ∈ S, w p * ∑ j ∈ range (M p),
          e (α / q * form A B C p * ((k₀ p:ℝ)+j) + c p) := by
      apply sum_congr rfl
      intro p _
      apply congrArg (fun z : ℂ => w p * z)
      apply sum_congr rfl
      intro j _
      exact congrArg e (heq p _)
    rw [hrewrite]
    exact hbound

end SmoothPred.D5
end
end


section
open Real Finset
noncomputable section
namespace SmoothPred.D5


structure Budget (B : ℝ) (P q H r N T : ℕ) : Prop where
  base : 1 ≤ B
  hcut : B * H ≤ (T : ℝ)
  hlarge : B^8 ≤ (H : ℝ)
  nlarge : B^8 ≤ (N : ℝ)
  rlarge : B^8 ≤ (r : ℝ)
  rsmall : B^8 * r ≤ (H : ℝ)*N^2
  height : (q : ℝ)*P ≤ B
  logcost : (1 + log (P*H*N : ℕ))^3 ≤ B^2

variable {B : ℝ} {P q H r N T : ℕ}

theorem Budget.loss_bound (h : Budget B P q H r N T) {m : ℕ} (hm : 0 < m) (hm' : m ≤ P) :
    loss r (m*H*N) N ≤ (2/B^3)^2 := by
  have hB : 0 < B := by linarith [h.base]
  have hH : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) h.hlarge
  have hN : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) h.nlarge
  have hZ : (H:ℝ)*N ≤ ((m*H*N:ℕ):ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right N (Nat.le_mul_of_pos_left H hm))
  have hZ' : (N:ℝ) ≤ ((m*H*N:ℕ):ℝ) := by
    refine le_trans ?_ hZ
    have : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by exact_mod_cast hH)
    exact le_mul_of_one_le_left hN.le this
  have hZp := lt_of_lt_of_le hN hZ'
  have hrZ : (r:ℝ)/(((m*H*N:ℕ):ℝ)*N) ≤ 1/B^8 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (r:ℝ)]
    exact h.rsmall.trans ((show (H:ℝ)*N^2 = H*N*(N:ℝ) by ring).le.trans
      (mul_le_mul_of_nonneg_right hZ hN.le))
  have hlog : (1 + log (m*H*N:ℕ))^3 ≤ B^2 := by
    apply le_trans _ h.logcost
    apply pow_le_pow_left₀ (add_nonneg zero_le_one (log_natCast_nonneg _))
    have hle := Nat.mul_le_mul_right N (Nat.mul_le_mul_right H hm')
    exact add_le_add_right (Real.log_le_log hZp (Nat.cast_le.mpr hle)) _
  unfold loss
  calc
    _ ≤ B^2 * (1/B^8+1/B^8+1/B^8+1/B^8) := by
      apply mul_le_mul hlog _ (by positivity) (by positivity)
      exact add_le_add (add_le_add (add_le_add (one_div_le_one_div_of_le (by positivity) h.rlarge)
        (one_div_le_one_div_of_le (by positivity) (h.nlarge.trans hZ')))
        (one_div_le_one_div_of_le (by positivity) h.nlarge)) hrZ
    _ = _ := by field_simp; ring

theorem Budget.row_bound (h : Budget B P q H r N T) {b : ℤ} (hb : b ≠ 0) (hb' : b.natAbs ≤ P) :
    (2*(N:ℝ)+1)*rowCost q H r N T b ≤ 300 * (N:ℝ)^2*T/B := by
  have hB : 0 < B := by linarith [h.base]
  have hB8 : B^2 ≤ B^8 := pow_le_pow_right₀ h.base (by decide)
  have hH : B ≤ (H:ℝ) := (show B ≤ B^8 from le_self_pow₀ h.base (by decide)).trans h.hlarge
  have hn : 1 ≤ (N:ℝ) := (one_le_pow₀ h.base).trans h.nlarge
  have hsq := Real.sqrt_le_iff.mpr ⟨ (show 0 ≤ 2/B^3 by positivity),
    (h.loss_bound (Int.natAbs_pos.mpr hb) hb')⟩
  have hnum : (q:ℝ)*b.natAbs ≤ B :=
    le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hb') (Nat.cast_nonneg q)) h.height
  have hs : 32/(H:ℝ)^2 + 128/(N:ℝ) +
      4608 * q * (b.natAbs:ℝ) * √(loss r (b.natAbs*H*N) N) ≤ (99/B)^2 := by
    calc
      _ ≤ 32/B^2 + 128/B^2 + 4608*B*(2/B^3) := by
        apply add_le_add (add_le_add
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hB.le hH 2))
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) (hB8.trans h.nlarge)))
        rw [mul_assoc (4608:ℝ) (q:ℝ)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hnum (by norm_num)) hsq (by positivity) (by positivity)
      _ ≤ _ := by field_simp; norm_num
  have hsum := Real.sqrt_le_iff.mpr ⟨ (show 0 ≤ 99/B by positivity), hs⟩
  have hc : (H:ℝ) ≤ T/B := (le_div_iff₀ hB).mpr (by rw [mul_comm]; exact h.hcut)
  unfold rowCost
  calc
    _ ≤ (3*(N:ℝ))*((N:ℝ)*(T/B)+(N:ℝ)*T*(99/B)) := by
      apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
      exact add_le_add (mul_le_mul_of_nonneg_left hc (by positivity))
        (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = _ := by ring


theorem uniform_path_bound {ι : Type*} {W : ℕ} {a : ℤ} {α : ℝ}
    (J : Finset ι) (D : ι → PathEdge) (hD : ∀ i ∈ J, BoundedEdge q W (D i))
    (hne : ∃ p, pathSlope J D p ≠ 0)
    (h : Budget B (8*J.card*q*W^2) q H r N T)
    (hq : 0 < q) (hcop : IsCoprime (r:ℤ) a)
    (herr : |α - (a:ℝ) / r| ≤ 1 / (r:ℝ)^2)
    (hbig : 8 ≤ H*N)
    (S : Finset Point) (hS : ∀ p ∈ S, InBox N p)
    (s : Point → Point) (k₀ : Point → ℤ) (M : Point → ℕ) (w : Point → ℂ)
    (hM : ∀ p ∈ S, M p ≤ T) (hw : ∀ p ∈ S, ‖w p‖ ≤ 1) :
    ‖∑ p ∈ S, w p * ∑ j ∈ range (M p),
      e (α * pathPhase J D p (s p) ((k₀ p:ℝ)+j))‖ ≤ 300 * (N:ℝ)^2*T/B := by
  have h8 : 0 < B^8 := lt_of_lt_of_le zero_lt_one (one_le_pow₀ h.base)
  have hr : 0 < r := by exact_mod_cast h8.trans_le h.rlarge
  have hH : 0 < H := by exact_mod_cast h8.trans_le h.hlarge
  have hN : 0 < N := by exact_mod_cast h8.trans_le h.nlarge
  obtain ⟨b,hb,hb',hv⟩ := nonzero_path_bound J D hD hne hH hq hr hcop herr hN hbig S hS
    s k₀ M w hM hw
  exact hv.trans (h.row_bound hb hb')



theorem aggregate_paths {ι : Type*} (J : Finset ι) (ω F : ι → ℂ) {A D₀ C : ℝ}
    (hB : 0 < B) (hD : 0 < D₀)
    (hsize : (N:ℝ)^2*T ≤ C * D₀) (hweight : ∑ i ∈ J, ‖ω i‖ ≤ A)
    (hF : ∀ i ∈ J, ‖F i‖ ≤ 300 * (N:ℝ)^2*T/B) :
    ‖(∑ i ∈ J, ω i * F i) / (D₀:ℂ)‖ ≤ 300 * A * C/B := by
  have ha : 0 ≤ A := le_trans (sum_nonneg fun _ _ => norm_nonneg _) hweight
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs,abs_of_pos hD,div_le_iff₀ hD]
  calc
    _ ≤ ∑ i ∈ J, ‖ω i * F i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ J, ‖ω i‖ * (300*(N:ℝ)^2*T/B) := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hF i hi) (norm_nonneg _)
    _ ≤ A * (300*(N:ℝ)^2*T/B) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hweight (by positivity)
    _ = (300*A/B) * ((N:ℝ)^2*T) := by ring
    _ ≤ (300*A/B) * (C*D₀) := mul_le_mul_of_nonneg_left hsize (by positivity)
    _ = _ := by ring

end SmoothPred.D5
end
end


section
open Real Finset
noncomputable section
namespace SmoothPred.D5

def slide (p s : Point) (k : ℤ) : Point := (s.1+k*p.1,s.2+k*p.2)
def unitRow (p s : Point) : Prop := p.1*s.2-p.2*s.1=1

theorem slide_iff {p s t : Point} (hs : unitRow p s) :
    unitRow p t ↔ ∃ k, t = slide p s k := by
  unfold unitRow at *
  rw [SmoothPred.D3.second_row_iff hs]
  simp only [Prod.ext_iff,slide]

theorem slide_dot (p s z : Point) (k : ℤ) :
    dotV (slide p s k) z = dotV s z + k * dotV p z := by
  simp only [dotV,slide,Int.cast_add,Int.cast_mul]
  ring

theorem slide_phase {ι : Type*} (J : Finset ι) (D : ι → PathEdge) (p s : Point) (k : ℤ) :
    pathPhase J D p (slide p s k) 0 = pathPhase J D p s k := by
  unfold pathPhase
  apply sum_congr rfl
  intro i _
  simp only [edgePhase,slide_dot,zero_mul,add_zero]

def vertical (Z : Finset Point) (V : ℝ) (s : Point) : Prop :=
    V ≤ s.1 ∧ (s.1:ℝ) ≤ 2*V ∧ ∀ z ∈ Z, V ≤ dotV s z ∧ dotV s z ≤ 2*V



theorem whole_interval {p : Point} {U V : ℝ} {T : ℕ} {Z R : Finset Point}
    (hU : 0 < U) (hp : U ≤ p.1) (hT : V < U*T)
    (hz : ∀ z ∈ Z, 0 ≤ dotV p z)
    (hR : ∀ t, t ∈ R ↔ unitRow p t ∧ vertical Z V t) :
    ∃ s : Point, ∃ M : ℕ, M ≤ T ∧ ∀ f : Point → ℂ,
      ∑ t ∈ R, f t = ∑ j ∈ range M, f (slide p s j) := by
  by_cases hne : R.Nonempty
  · obtain ⟨s,hs,hmin⟩ := R.exists_min_image Prod.fst hne
    obtain ⟨t,ht,hmax⟩ := R.exists_max_image Prod.fst hne
    obtain ⟨hsu,hsv⟩ := (hR s).mp hs
    obtain ⟨htu,htv⟩ := (hR t).mp ht
    obtain ⟨k,rfl⟩ := (slide_iff hsu).mp htu
    have hu : 0 < p.1 := by exact_mod_cast hU.trans_le hp
    have hmono : StrictMono (fun l : ℤ => (slide p s l).1) :=
      fun a b hab => add_lt_add_right (mul_lt_mul_of_pos_right hab hu) _
    have hk : 0 ≤ k := hmono.le_iff_le.mp (by simpa [slide] using hmin _ ht)
    have hkT : (k:ℝ) < T := by
      have h := htv.2.1
      simp only [slide,Int.cast_add,Int.cast_mul] at h
      apply lt_of_mul_lt_mul_right _ hU.le
      have hk' : 0 ≤ (k:ℝ) := by exact_mod_cast hk
      nlinarith [mul_le_mul_of_nonneg_left hp hk',hsv.1]
    refine ⟨s,k.toNat+1,?_,?_⟩
    · have : k < (T:ℤ) := by exact_mod_cast hkT
      omega
    intro f
    symm
    apply sum_bij (fun (j : ℕ) _ => slide p s j)
    · intro j hj
      have hj' : (j:ℤ) ≤ k := by rw [mem_range] at hj; omega
      apply (hR _).mpr
      refine ⟨(slide_iff hsu).mpr ⟨_, rfl⟩, ?_, ?_, ?_⟩
      · apply hsv.1.trans
        exact_mod_cast (show s.1 ≤ (slide p s j).1 by
          simpa [slide] using hmono.monotone (Int.natCast_nonneg j))
      · exact le_trans (by exact_mod_cast hmono.monotone hj') htv.2.1
      · intro z hzz
        rw [slide_dot]
        have htop := (htv.2.2 z hzz).2
        rw [slide_dot] at htop
        exact ⟨(hsv.2.2 z hzz).1.trans (le_add_of_nonneg_right
          (mul_nonneg (by positivity) (hz z hzz))),le_trans
            (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hj') (hz z hzz)) _) htop⟩
    · intro i _ j _ heq
      exact_mod_cast hmono.injective (congrArg Prod.fst heq)
    · intro v hv
      obtain ⟨l,rfl⟩ := (slide_iff hsu).mp ((hR v).mp hv).1
      have hl : 0 ≤ l := hmono.le_iff_le.mp (by simpa [slide] using hmin _ hv)
      have hl' := hmono.le_iff_le.mp (hmax _ hv)
      exact ⟨l.toNat, mem_range.mpr (by omega), by rw [Int.toNat_of_nonneg hl]⟩
    · intro i _
      rfl
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨(0,0),0,Nat.zero_le _,fun f => by simp [hne]⟩



theorem rectangular_path_bound {ι : Type*} {U V α B : ℝ} {q W H r N T : ℕ} {a : ℤ}
    (J : Finset ι) (D : ι → PathEdge) (hD : ∀ i ∈ J, BoundedEdge q W (D i))
    (hne : ∃ p, pathSlope J D p ≠ 0)
    (h : Budget B (8*J.card*q*W^2) q H r N T)
    (hq : 0 < q) (hcop : IsCoprime (r:ℤ) a)
    (herr : |α - (a:ℝ) / r| ≤ 1 / (r:ℝ)^2)
    (hbig : 8 ≤ H*N)
    (S Z : Finset Point) (R : Point → Finset Point)
    (hS : ∀ p ∈ S, InBox N p)
    (hU : 0 < U) (hp : ∀ p ∈ S, U ≤ p.1) (hT : V < U*T)
    (hz : ∀ p ∈ S, ∀ z ∈ Z, 0 ≤ dotV p z)
    (hR : ∀ p ∈ S, ∀ t, t ∈ R p ↔ unitRow p t ∧ vertical Z V t)
    (w : Point → ℂ) (hw : ∀ p ∈ S, ‖w p‖ ≤ 1) :
    ‖∑ p ∈ S, w p * ∑ t ∈ R p, e (α * pathPhase J D p t 0)‖ ≤ 300 * (N:ℝ)^2*T/B := by
  have hint := fun p (hps : p ∈ S) => whole_interval hU (hp p hps) hT (hz p hps) (hR p hps)
  choose! s M hM hsum using hint
  have hb := uniform_path_bound J D hD hne h hq hcop herr hbig S hS s (fun _ => 0) M w hM hw
  simp only [Int.cast_zero,zero_add] at hb
  apply le_trans _ hb
  apply le_of_eq
  apply congrArg norm
  apply sum_congr rfl
  intro p hps
  rw [hsum p hps]
  simp only [slide_phase,Int.cast_natCast]

end SmoothPred.D5
end
end

end
