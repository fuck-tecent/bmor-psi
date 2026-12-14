import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev001
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev002
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev003
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev005
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev006
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.RingTheory.Algebraic.Denominator
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Noetherian.Basic

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.SmallCircle -/
section
open Finset Real

namespace Matveev

namespace SmallCircle

lemma prod_range_split {M : Type*} [CommMonoid M] (f : ℕ → M) {X k : ℕ} (hk : k < X) :
    ∏ j ∈ range X, f j =
      (∏ m ∈ range k, f (k - 1 - m)) * f k * ∏ m ∈ range (X - 1 - k), f (k + 1 + m) := by
  rw [← prod_range_mul_prod_Ico f (show k + 1 ≤ X by omega), prod_range_succ,
    ← prod_range_reflect f k, prod_Ico_eq_prod_range, show X - (k + 1) = X - 1 - k by omega]

lemma apPt_sub (X : ℕ) (δ : ℝ) (i j : ℕ) :
    apPt X δ i - apPt X δ j = ((i : ℝ) - j) * δ := by unfold apPt; ring

lemma lo_le_prod_of_le {p q : ℕ} (hpq : p ≤ q) {τ ρ : ℝ} (hτ : |τ| ≤ ρ) (hρ : ρ < 1) :
    lo p q ρ ≤ (∏ m ∈ range p, |τ + ((m : ℝ) + 1)|) * ∏ m ∈ range q, |τ - ((m : ℝ) + 1)| := by
  unfold lo
  rw [← prod_range_mul_prod_Ico _ hpq, ← mul_assoc, ← prod_mul_distrib]
  have hρ0 : 0 ≤ ρ := (abs_nonneg τ).trans hτ
  have hτ' := abs_le.mp hτ
  refine mul_le_mul (prod_le_prod₀ (fun m _ ↦ ?_) fun m _ ↦ ?_)
    (prod_le_prod₀ (fun m _ ↦ ?_) fun m _ ↦ ?_) (prod_nonneg fun m _ ↦ ?_)
    (prod_nonneg fun m _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
  · have : (0 : ℝ) ≤ m := m.cast_nonneg; nlinarith
  · rw [← abs_mul]
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    rw [show (τ + ((m : ℝ) + 1)) * (τ - ((m : ℝ) + 1)) = -(((m : ℝ) + 1) ^ 2 - τ ^ 2) by ring,
      abs_neg, abs_of_nonneg (by nlinarith)]
    nlinarith
  · have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith
  · rw [abs_sub_comm, abs_of_nonneg (by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith)]
    linarith
  · have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith

lemma lo_le_prod {p q : ℕ} {τ ρ : ℝ} (hτ : |τ| ≤ ρ) (hρ : ρ < 1) :
    lo (min p q) (max p q) ρ ≤
      (∏ m ∈ range p, |τ + ((m : ℝ) + 1)|) * ∏ m ∈ range q, |τ - ((m : ℝ) + 1)| := by
  rcases le_total p q with h | h
  · rw [min_eq_left h, max_eq_right h]; exact lo_le_prod_of_le h hτ hρ
  · rw [min_eq_right h, max_eq_left h, mul_comm]
    have := lo_le_prod_of_le h (τ := -τ) (by rwa [abs_neg]) hρ
    convert this using 2 <;> refine prod_congr rfl fun m _ ↦ ?_
    · rw [← abs_neg]; congr 1; ring
    · rw [← abs_neg]; congr 1; ring

theorem lo_le_norm_apPc (X : ℕ) {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : k < X) {ξ : ℂ} {r : ℝ}
    (hrδ : r ≤ δ / 2) (hξ : ‖ξ - (apPt X δ k : ℂ)‖ = r) :
    r * δ ^ (X - 1) * lo (min k (X - 1 - k)) (max k (X - 1 - k)) (r / δ) ≤ ‖apPc X δ ξ‖ := by
  set t := ξ.re - apPt X δ k with ht
  have hr0 : 0 ≤ r := hξ ▸ norm_nonneg _
  have htr : |t| ≤ r := by
    rw [← hξ, ht]
    have := Complex.abs_re_le_norm (ξ - (apPt X δ k : ℂ))
    simpa using this
  have hre : ∀ j, |t + (apPt X δ k - apPt X δ j)| ≤ ‖ξ - (apPt X δ j : ℂ)‖ := fun j ↦ by
    have := Complex.abs_re_le_norm (ξ - (apPt X δ j : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    rw [ht]; convert this using 2; ring
  unfold apPc
  rw [norm_prod, prod_range_split _ hk, hξ]
  
  have hlow : ∀ m ∈ range k, δ * |t / δ + ((m : ℝ) + 1)| ≤ ‖ξ - (apPt X δ (k - 1 - m) : ℂ)‖ :=
    fun m hm ↦ by
      have hmk : m < k := mem_range.mp hm
      refine le_trans (le_of_eq ?_) (hre _)
      have hc : ((k - 1 - m : ℕ) : ℝ) = (k : ℝ) - 1 - m := by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
      rw [apPt_sub, hc, ← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ]
      congr 1; field_simp; ring
  have hhigh : ∀ m ∈ range (X - 1 - k),
      δ * |t / δ - ((m : ℝ) + 1)| ≤ ‖ξ - (apPt X δ (k + 1 + m) : ℂ)‖ := fun m _ ↦ by
    refine le_trans (le_of_eq ?_) (hre _)
    rw [apPt_sub, ← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ]
    congr 1; push_cast; field_simp; ring
  have hP := lo_le_prod (p := k) (q := X - 1 - k) (τ := t / δ) (ρ := r / δ)
    (by rw [abs_div, abs_of_pos hδ]; exact div_le_div_of_nonneg_right htr hδ.le)
    (by rw [div_lt_one hδ]; linarith)
  have hL := prod_le_prod₀ (fun m _ ↦ by positivity) hlow
  have hH := prod_le_prod₀ (fun m _ ↦ by positivity) hhigh
  rw [prod_mul_distrib, prod_const, card_range] at hL hH
  have hX : X - 1 = k + (X - 1 - k) := by omega
  calc r * δ ^ (X - 1) * lo (min k (X - 1 - k)) (max k (X - 1 - k)) (r / δ)
      ≤ r * δ ^ (X - 1) * ((∏ m ∈ range k, |t / δ + ((m : ℝ) + 1)|) *
          ∏ m ∈ range (X - 1 - k), |t / δ - ((m : ℝ) + 1)|) := by gcongr
    _ = (δ ^ k * ∏ m ∈ range k, |t / δ + ((m : ℝ) + 1)|) * r *
          (δ ^ (X - 1 - k) * ∏ m ∈ range (X - 1 - k), |t / δ - ((m : ℝ) + 1)|) := by
        rw [hX, pow_add]; ring_nf; rw [← hX]
    _ ≤ _ := by
        gcongr

theorem norm_apPc_le_near (X : ℕ) {δ : ℝ} (hδ : 0 < δ) {j₀ : ℕ} (hj : j₀ < X) (z : ℂ) :
    ‖apPc X δ z‖ ≤ ‖z - (apPt X δ j₀ : ℂ)‖ * δ ^ (X - 1) *
      ∏ m ∈ range (X - 1), ((m : ℝ) + 1 + ‖z - (apPt X δ j₀ : ℂ)‖ / δ) := by
  set d := ‖z - (apPt X δ j₀ : ℂ)‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have hfac : ∀ j, ‖z - (apPt X δ j : ℂ)‖ ≤ d + |apPt X δ j₀ - apPt X δ j| := fun j ↦ by
    calc ‖z - (apPt X δ j : ℂ)‖ = ‖(z - (apPt X δ j₀ : ℂ)) + ((apPt X δ j₀ - apPt X δ j : ℝ) : ℂ)‖ := by
          push_cast; ring_nf
      _ ≤ d + ‖((apPt X δ j₀ - apPt X δ j : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs]
  unfold apPc
  rw [norm_prod, prod_range_split _ hj]
  set e := d / δ
  have hlow : ∀ m ∈ range j₀, ‖z - (apPt X δ (j₀ - 1 - m) : ℂ)‖ ≤ δ * ((m : ℝ) + 1 + e) :=
    fun m hm ↦ by
      have hm' : m < j₀ := mem_range.mp hm
      refine (hfac _).trans (le_of_eq ?_)
      have hc : ((j₀ - 1 - m : ℕ) : ℝ) = (j₀ : ℝ) - 1 - m := by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
      rw [apPt_sub, hc, abs_mul, abs_of_pos hδ,
        show (j₀ : ℝ) - ((j₀ : ℝ) - 1 - m) = m + 1 by ring,
        abs_of_nonneg (by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith)]
      simp only [e]; field_simp; ring
  have hhigh : ∀ m ∈ range (X - 1 - j₀),
      ‖z - (apPt X δ (j₀ + 1 + m) : ℂ)‖ ≤ δ * ((m : ℝ) + 1 + e) := fun m _ ↦ by
    refine (hfac _).trans (le_of_eq ?_)
    rw [apPt_sub, abs_mul, abs_of_pos hδ]
    push_cast
    rw [show (j₀ : ℝ) - (j₀ + 1 + m) = -(m + 1) by ring, abs_neg,
      abs_of_nonneg (by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith)]
    simp only [e]; field_simp; ring
  have he0 : 0 ≤ e := by positivity
  have hL := prod_le_prod₀ (fun m _ ↦ norm_nonneg _) hlow
  have hH := prod_le_prod₀ (fun m _ ↦ norm_nonneg _) hhigh
  rw [prod_mul_distrib, prod_const, card_range] at hL hH
  
  set p := j₀
  set q := X - 1 - j₀
  have hshift : ∏ m ∈ range q, ((m : ℝ) + 1 + e) ≤ ∏ m ∈ Ico p (p + q), ((m : ℝ) + 1 + e) := by
    rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
    refine prod_le_prod₀ (fun m _ ↦ by positivity) fun m _ ↦ ?_
    push_cast; have : (0 : ℝ) ≤ p := p.cast_nonneg; linarith
  have hX : X - 1 = p + q := by omega
  rw [hX, ← prod_range_mul_prod_Ico _ (Nat.le_add_right p q), pow_add]
  calc (∏ m ∈ range p, ‖z - (apPt X δ (p - 1 - m) : ℂ)‖) * d *
        ∏ m ∈ range q, ‖z - (apPt X δ (p + 1 + m) : ℂ)‖
      ≤ (δ ^ p * ∏ m ∈ range p, ((m : ℝ) + 1 + e)) * d *
          (δ ^ q * ∏ m ∈ range q, ((m : ℝ) + 1 + e)) := by
        gcongr
    _ ≤ (δ ^ p * ∏ m ∈ range p, ((m : ℝ) + 1 + e)) * d *
          (δ ^ q * ∏ m ∈ Ico p (p + q), ((m : ℝ) + 1 + e)) := by
        gcongr
    _ = _ := by ring

theorem norm_apPc_le_pow (X : ℕ) {δ : ℝ} (hδ : 0 < δ) {z z₀ : ℝ} (hz : |z| ≤ z₀)
    (hz₀ : (X : ℝ) / 2 * δ ≤ z₀) : ‖apPc X δ (z : ℂ)‖ ≤ z₀ ^ X := by
  have hreal : ‖apPc X δ (z : ℂ)‖ = |apP X δ z| := by
    unfold apPc apP
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast; rfl
  rw [hreal]
  refine (abs_apP_le X hδ hz₀ hz).trans ?_
  have hz0 : 0 ≤ z₀ := (abs_nonneg z).trans hz
  have hP0 : 0 ≤ apP X δ z₀ := prod_nonneg fun k hk ↦ by
    have := apPt_le_max X hδ (mem_range.mp hk); nlinarith
  refine (mul_self_le_mul_self_iff hP0 (pow_nonneg hz0 X)).mpr ?_
  rw [apP_mul_apP_neg_sq, ← mul_pow,
    show (z₀ * z₀) ^ X = ∏ _k ∈ range X, z₀ ^ 2 by rw [prod_const, card_range]; ring]
  refine prod_le_prod₀ (fun k hk ↦ ?_) fun k _ ↦ by nlinarith [sq_nonneg (apPt X δ k)]
  have h1 := apPt_le_max X hδ (mem_range.mp hk)
  have h2 := neg_le_apPt X hδ (mem_range.mp hk)
  nlinarith

lemma x2_poly {s : ℝ} (h1 : 1 / 4 < s) (h2 : s ≤ 1 / 2) :
    2 * (1 + 2 * s) ≤ 7.29 * (1 / 2 + 2 * s) ^ 2 * (1 - s) := by
  nlinarith [mul_nonneg (sub_pos.2 h1).le (sub_nonneg.2 h2), mul_pos (sub_pos.2 h1) (sub_pos.2 h1)]

lemma x2_key {δ s z₀ E : ℝ} (hδ : 0 < δ) (_hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) (hz : δ ≤ z₀)
    (hcase : s ≤ 1 / 4 ∨ δ * (1 / 2 + 2 * s) ≤ z₀) (hE : 7.29 ≤ E) :
    2 * (1 + 2 * s) * δ ^ 2 ≤ E * z₀ ^ 2 * (1 - s) := by
  have hzz : δ ^ 2 ≤ z₀ ^ 2 := pow_le_pow_left₀ hδ.le hz 2
  have hE0 : 0 ≤ E := by linarith
  rcases le_or_gt s (1 / 4) with h4 | h4
  · have h3 : 2 * (1 + 2 * s) ≤ 7.29 * (3 / 4) := by linarith
    have h34 : (3 / 4 : ℝ) ≤ 1 - s := by linarith
    calc 2 * (1 + 2 * s) * δ ^ 2 ≤ (7.29 * (3 / 4)) * δ ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (sq_nonneg δ)
      _ ≤ (E * (1 - s)) * z₀ ^ 2 :=
          mul_le_mul (mul_le_mul hE h34 (by norm_num) hE0) hzz (sq_nonneg _)
            (mul_nonneg hE0 (by linarith))
      _ = _ := by ring
  · have hfar : δ * (1 / 2 + 2 * s) ≤ z₀ := hcase.resolve_left (by linarith)
    have hsq : (δ * (1 / 2 + 2 * s)) ^ 2 ≤ z₀ ^ 2 := pow_le_pow_left₀ (by positivity) hfar 2
    calc 2 * (1 + 2 * s) * δ ^ 2 ≤ 7.29 * (1 / 2 + 2 * s) ^ 2 * (1 - s) * δ ^ 2 :=
          mul_le_mul_of_nonneg_right (x2_poly h4 hs1) (sq_nonneg δ)
      _ = 7.29 * (1 - s) * (δ * (1 / 2 + 2 * s)) ^ 2 := by ring
      _ ≤ E * (1 - s) * z₀ ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hE (by linarith)) hsq (sq_nonneg _)
            (mul_nonneg hE0 (by linarith))
      _ = _ := by ring

theorem small_circle (X : ℕ) (hX : 1 ≤ X) {δ : ℝ} (hδ : 0 < δ) {z : ℝ}
    (hz : ∀ k < X, z ≠ apPt X δ k) (k : ℕ) (hk : k < X) {ξ : ℂ}
    (hξ : ‖ξ - (apPt X δ k : ℂ)‖ =
      1 / 2 * min δ ((range X).inf' (nonempty_range_iff.mpr (by omega)) fun j ↦ |z - apPt X δ j|)) :
    ‖apPc X δ (z : ℂ)‖ ≤
      (2 * Real.exp 1 * max |z| ((X : ℝ) / 2 * δ) / (δ * X)) ^ X * ‖apPc X δ ξ‖ := by
  set d := (range X).inf' (nonempty_range_iff.mpr (by omega)) fun j ↦ |z - apPt X δ j| with hd
  obtain ⟨j₀, hj₀, hdj⟩ := exists_mem_eq_inf' (nonempty_range_iff.mpr (by omega : X ≠ 0))
    fun j ↦ |z - apPt X δ j|
  rw [← hd] at hdj
  have hj₀X : j₀ < X := mem_range.mp hj₀
  have hdle : ∀ j < X, d ≤ |z - apPt X δ j| := fun j hj ↦ inf'_le _ (mem_range.mpr hj)
  have hd0 : 0 < d := by rw [hdj]; exact abs_pos.mpr (sub_ne_zero.mpr (hz j₀ hj₀X))
  set z₀ := max |z| ((X : ℝ) / 2 * δ) with hz₀def
  have hz₀ : (X : ℝ) / 2 * δ ≤ z₀ := le_max_right _ _
  have hzz : |z| ≤ z₀ := le_max_left _ _
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hz₀0 : 0 < z₀ := lt_of_lt_of_le (by positivity) hz₀
  set r := 1 / 2 * min δ d with hr
  have hrδ : r ≤ δ / 2 := by rw [hr]; have := min_le_left δ d; linarith
  have hD := lo_le_norm_apPc X hδ hk hrδ hξ
  set a := min k (X - 1 - k)
  set b := max k (X - 1 - k)
  have hab : a ≤ b := min_le_max
  have hab1 : a + b + 1 = X := by
    have := min_add_max k (X - 1 - k); omega
  
  set T := (2 * exp 1 * z₀ / (δ * X)) ^ X with hT
  have hTe : exp 1 ^ X ≤ T := by
    rw [hT]
    gcongr
    rw [le_div_iff₀ (by positivity)]
    nlinarith [exp_pos 1]
  have hPξ0 : 0 ≤ ‖apPc X δ ξ‖ := norm_nonneg _
  have hz_c : ‖(z : ℂ) - (apPt X δ j₀ : ℂ)‖ = d := by
    rw [hdj, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rcases lt_or_ge d δ with hdδ | hdδ
  · 
    have hrd : r = d / 2 := by rw [hr, min_eq_right hdδ.le]; ring
    set s := r / δ with hs
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 1 / 2 := by rw [hs, div_le_iff₀ hδ]; linarith
    have hds : d / δ = 2 * s := by rw [hs, hrd]; field_simp
    have hN := norm_apPc_le_near X hδ hj₀X (z : ℂ)
    rw [hz_c, hds] at hN
    have hXab : X - 1 = a + b := by omega
    rw [hXab] at hN hD
    by_cases h01 : a = 0 ∧ b = 1
    · 
      obtain ⟨ha0, hb1⟩ := h01
      have hX2 : X = 2 := by omega
      rw [ha0, hb1] at hN hD
      subst hX2
      simp only [zero_add, range_one, prod_singleton, Nat.cast_zero, pow_one] at hN
      have hlo : lo 0 1 s = 1 - s := by simp [lo]
      rw [hlo] at hD
      simp only [zero_add, pow_one] at hD
      
      have hc0 : apPt 2 δ 0 = -(δ / 2) := by unfold apPt; norm_num; ring
      have hc1 : apPt 2 δ 1 = δ / 2 := by unfold apPt; norm_num; ring
      have hd0' := hdle 0 (by norm_num)
      have hd1' := hdle 1 (by norm_num)
      rw [hc0] at hd0'
      rw [hc1] at hd1'
      have hcase : s ≤ 1 / 4 ∨ δ / 2 + d ≤ z₀ := by
        rcases le_or_gt (δ / 2) |z| with hzδ | hzδ
        · right
          rcases le_or_gt 0 z with hz0 | hz0
          · rw [abs_of_nonneg hz0] at hzδ
            rw [abs_of_nonneg (by linarith)] at hd1'
            have := le_abs_self z; linarith
          · rw [abs_of_neg hz0] at hzδ
            rw [abs_of_nonpos (by linarith)] at hd0'
            have := neg_abs_le z; linarith [neg_le_abs z]
        · left
          rw [hs, hrd, div_div, div_le_iff₀ (by positivity)]
          have := abs_lt.mp hzδ
          rcases le_or_gt 0 z with hz0 | hz0
          · rw [abs_of_nonpos (by linarith)] at hd1'; linarith
          · rw [abs_of_nonneg (by linarith)] at hd0'; linarith
      have hz₀δ : δ ≤ z₀ := by
        have : (2 : ℝ) / 2 * δ = δ := by ring
        push_cast at hz₀; linarith
      have he := exp_one_gt
      have he2 : (7.29 : ℝ) ≤ exp 1 ^ 2 := by nlinarith
      have hcase' : s ≤ 1 / 4 ∨ δ * (1 / 2 + 2 * s) ≤ z₀ := by
        have hd2 : d = 2 * s * δ := by rw [← hds]; field_simp
        rcases hcase with h | h
        · exact Or.inl h
        · right; rw [hd2] at h; linarith
      have hkey := x2_key hδ hs0 hs1 hz₀δ hcase' he2
      have hT2 : T = exp 1 ^ 2 * z₀ ^ 2 / δ ^ 2 := by
        rw [hT]; push_cast; field_simp
      rw [hT2]
      have hrds : r = s * δ := by rw [hs]; field_simp
      calc ‖apPc 2 δ (z : ℂ)‖ ≤ d * δ * (1 + 2 * s) := hN
        _ = s * (2 * (1 + 2 * s) * δ ^ 2) := by
            rw [show d = 2 * s * δ by rw [← hds]; field_simp]; ring
        _ ≤ s * (exp 1 ^ 2 * z₀ ^ 2 * (1 - s)) := mul_le_mul_of_nonneg_left hkey hs0
        _ = exp 1 ^ 2 * z₀ ^ 2 / δ ^ 2 * (s * δ * δ * (1 - s)) := by field_simp
        _ ≤ exp 1 ^ 2 * z₀ ^ 2 / δ ^ 2 * ‖apPc 2 δ ξ‖ := by
            gcongr
            rw [← hrds]; exact hD
    · have hF := F_le hab h01 hs0 hs1
      rw [hab1] at hF
      have hlo0 : 0 ≤ lo a b s := lo_nonneg hs0 (by linarith)
      calc ‖apPc X δ (z : ℂ)‖
          ≤ d * δ ^ (a + b) * ∏ m ∈ range (a + b), ((m : ℝ) + 1 + 2 * s) := hN
        _ = r * δ ^ (a + b) * (2 * ∏ m ∈ range (a + b), ((m : ℝ) + 1 + 2 * s)) := by
            rw [hrd]; ring
        _ ≤ r * δ ^ (a + b) * (exp 1 ^ X * lo a b s) := by gcongr
        _ = exp 1 ^ X * (r * δ ^ (a + b) * lo a b s) := by ring
        _ ≤ T * ‖apPc X δ ξ‖ := by
            gcongr
  · 
    have hrd : r = δ / 2 := by rw [hr, min_eq_left hdδ]; ring
    have hs : r / δ = 1 / 2 := by rw [hrd]; field_simp
    rw [hs] at hD
    have hG := G_le hab
    rw [hab1] at hG
    have hN := norm_apPc_le_pow X hδ hzz hz₀
    have hlo0 : 0 ≤ lo a b (1 / 2) := lo_nonneg (by norm_num) (by norm_num)
    have hXab : X - 1 + 1 = X := by omega
    
    have hTg : T * (δ ^ X * g X) = z₀ ^ X := by
      rw [hT, g, ← mul_pow, ← mul_pow]
      congr 1
      field_simp
    calc ‖apPc X δ (z : ℂ)‖ ≤ z₀ ^ X := hN
      _ = T * (δ ^ X * g X) := hTg.symm
      _ ≤ T * (δ ^ X * (lo a b (1 / 2) / 2)) := by
          have := g_pos (u := X) (by omega)
          gcongr
          linarith
      _ = T * (r * δ ^ (X - 1) * lo a b (1 / 2)) := by
          have hpow : δ ^ X = δ * δ ^ (X - 1) := by rw [← pow_succ', hXab]
          rw [hrd, hpow]; ring
      _ ≤ T * ‖apPc X δ ξ‖ := by gcongr

end SmallCircle

end Matveev
end

/- Matveev.WLenBaseChange -/
section
open Height AdmissibleAbsValues Real Finset Function NumberField

namespace Matveev

namespace HeightBaseChange

variable {J : Type*} [Fintype J]

lemma wArch_smul {K : Type*} [Field K] (w : J → ℝ) (v : AbsoluteValue K ℝ) (c : K) (a : J → K) :
    wArch w v (fun j ↦ c * a j) = v c * wArch w v a := by
  unfold wArch
  rw [← sqrt_sq (v.nonneg c), ← sqrt_mul (sq_nonneg _), mul_sum]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [map_mul]; ring

lemma wLen_smul {K : Type*} [Field K] [AdmissibleAbsValues K] (w : J → ℝ) {c : K} (hc : c ≠ 0)
    (a : J → K) : wLen w (fun j ↦ c * a j) = wLen w a := by
  rcases eq_or_ne a 0 with rfl | ha
  · congr 1; funext j; simp
  unfold wLen
  have hA : archAbsVal.map (fun v ↦ wArch w v fun j ↦ c * a j) =
      archAbsVal.map (fun v ↦ v c * wArch w v a) :=
    Multiset.map_congr rfl fun v _ ↦ wArch_smul w v c a
  have hF : (fun v : nonarchAbsVal ↦ ⨆ j, v.val (c * a j)) =
      fun v ↦ v.val c * ⨆ j, v.val (a j) := by
    funext v
    simp_rw [map_mul]
    rw [Real.mul_iSup_of_nonneg (v.val.nonneg c)]
  rw [hA, Multiset.prod_map_mul, hF,
    finprod_mul_distrib (hasFiniteMulSupport hc) (hasFiniteMulSupport_iSup ha)]
  have hpf := product_formula hc
  calc (archAbsVal.map fun v ↦ v c).prod * (archAbsVal.map fun v ↦ wArch w v a).prod *
        ((∏ᶠ v : nonarchAbsVal, v.val c) * ∏ᶠ v : nonarchAbsVal, ⨆ j, v.val (a j))
      = ((archAbsVal.map fun v ↦ v c).prod * ∏ᶠ v : nonarchAbsVal, v.val c) *
        ((archAbsVal.map fun v ↦ wArch w v a).prod *
          ∏ᶠ v : nonarchAbsVal, ⨆ j, v.val (a j)) := by ring
    _ = _ := by rw [hpf, one_mul]

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]

lemma wLen_algebraMap_int (w : J → ℝ) (t : J → 𝓞 K) (ht : t ≠ 0) :
    wLen w (fun j ↦ ((algebraMap (𝓞 K) (𝓞 L) (t j) : 𝓞 L) : L)) =
      wLen w (fun j ↦ (t j : K)) ^ Module.finrank K L := by
  classical
  set t' : J → 𝓞 L := fun j ↦ algebraMap (𝓞 K) (𝓞 L) (t j) with ht'
  have ht'0 : t' ≠ 0 := by
    intro h; apply ht; funext j
    have := congrFun h j
    simp only [t', Pi.zero_apply] at this
    exact (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)) (by rw [this, Pi.zero_apply, map_zero])
  unfold wLen
  rw [NumberField.prod_archAbsVal_eq, NumberField.prod_archAbsVal_eq]
  
  have hinf : ∏ v : InfinitePlace L, wArch w v.val (fun j ↦ (t' j : L)) ^ v.mult =
      (∏ v : InfinitePlace K, wArch w v.val (fun j ↦ (t j : K)) ^ v.mult) ^
        Module.finrank K L := by
    rw [← prod_infinitePlace_comap (L := L) fun v : InfinitePlace K ↦
      wArch w v.val (fun j ↦ (t j : K))]
    rfl
  
  have hfK := absNorm_mul_finprod_finitePlace_eq_one (x := t) ht
  have hfL := absNorm_mul_finprod_finitePlace_eq_one (x := t') ht'0
  have hspan : Ideal.span (Set.range t') =
      (Ideal.span (Set.range t)).map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  rw [hspan, Ideal.absNorm_algebraMap, finrank_ringOfIntegers] at hfL
  set N := (Ideal.span (Set.range t)).absNorm with hN
  have hFK : ∏ᶠ v : nonarchAbsVal, ⨆ j, v.val ((t j : K)) = (N : ℝ)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by exact_mod_cast hfK)
  have hFL : ∏ᶠ v : nonarchAbsVal, ⨆ j, v.val ((t' j : L)) = ((N : ℝ) ^ Module.finrank K L)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by exact_mod_cast hfL)
  rw [hinf, hFK, hFL, mul_pow, inv_pow]

omit [Algebra K L] in
 
theorem wLen_ringHom' (f : K →+* L) (w : J → ℝ) (p : J → K) :
    wLen w (fun j ↦ f (p j)) ^ Module.finrank ℚ K = wLen w p ^ Module.finrank ℚ L := by
  classical
  let := f.toAlgebra
  have hd : 0 < Module.finrank K L := Module.finrank_pos
  have hdeg : Module.finrank ℚ L = Module.finrank ℚ K * Module.finrank K L :=
    (Module.finrank_mul_finrank ℚ K L).symm
  suffices h : wLen w (fun j ↦ f (p j)) = wLen w p ^ Module.finrank K L by
    rw [h, ← pow_mul, mul_comm, hdeg]
  rcases eq_or_ne p 0 with rfl | hp
  · have : (fun j ↦ f ((0 : J → K) j)) = 0 := by funext j; simp
    rw [this, wLen_zero w (archAbsVal_ne_zero L), wLen_zero w (archAbsVal_ne_zero K),
      zero_pow hd.ne']
  
  set n : ℕ := ∏ j, Algebra.natDenominator (p j) with hndef
  have hn : n ≠ 0 := prod_ne_zero_iff.mpr fun j _ ↦
    IsAlgebraic.natDenominator_ne_zero
      ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (.of_finite ℚ (p j)))
  have hint : ∀ j, IsIntegral ℤ ((n : K) * p j) := fun j ↦ by
    have := (Algebra.natDenominator_dvd_iff (x := p j) (n := n)).mp
      (by rw [hndef]; exact dvd_prod_of_mem (fun i ↦ Algebra.natDenominator (p i)) (mem_univ j))
    rwa [nsmul_eq_mul] at this
  set t : J → 𝓞 K := fun j ↦ ⟨(n : K) * p j, hint j⟩ with htdef
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnL : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have ht : t ≠ 0 := by
    intro h
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hp
    have := congrArg (fun x : 𝓞 K ↦ (x : K)) (congrFun h j)
    change (n : K) * p j = 0 at this
    exact hj ((mul_eq_zero.mp this).resolve_left hnK)
  have hK : wLen w p = wLen w (fun j ↦ (t j : K)) := (wLen_smul w hnK p).symm
  have hL : wLen w (fun j ↦ f (p j)) =
      wLen w (fun j ↦ ((algebraMap (𝓞 K) (𝓞 L) (t j) : 𝓞 L) : L)) := by
    rw [← wLen_smul w hnL]
    congr 1; funext j
    change _ = f ((n : K) * p j)
    rw [map_mul, map_natCast]
  rw [hL, hK, wLen_algebraMap_int w t ht]

end HeightBaseChange

end Matveev
end

/- Matveev.ZeroChar -/
section
open MvPolynomial Finset

namespace Matveev.Zero

variable {ι : Type*}

def add (g : G ι) : ℂ := Multiplicative.toAdd g.1

@[simp] lemma add_mul' (g h : G ι) : add (g * h) = add g + add h := rfl
@[simp] lemma add_one' : add (1 : G ι) = 0 := rfl
lemma add_pow' (g : G ι) (n : ℕ) : add (g ^ n) = n * add g := by
  simp [add]

variable [Fintype ι]

noncomputable def chi' (l : ι → ℤ) : G ι →* ℂˣ where
  toFun g := ∏ j, g.2 j ^ l j
  map_one' := by simp
  map_mul' g h := by
    simp only [Prod.snd_mul, Pi.mul_apply, mul_zpow, prod_mul_distrib]

lemma chi'_apply (l : ι → ℤ) (g : G ι) : chi' l g = ∏ j, g.2 j ^ l j := rfl

lemma chi'_add (l l' : ι → ℤ) (g : G ι) : chi' (l + l') g = chi' l g * chi' l' g := by
  simp only [chi'_apply, Pi.add_apply, zpow_add, prod_mul_distrib]

lemma chi'_sub (l l' : ι → ℤ) (g : G ι) : chi' (l - l') g = chi' l g / chi' l' g := by
  simp only [chi'_apply, Pi.sub_apply, zpow_sub, prod_mul_distrib, prod_inv_distrib, div_eq_mul_inv]

lemma chi'_smul (k : ℤ) (l : ι → ℤ) (g : G ι) : chi' (k • l) g = chi' l g ^ k := by
  simp only [chi'_apply, Pi.smul_apply, smul_eq_mul, ← prod_zpow]
  exact prod_congr rfl fun j _ ↦ by rw [mul_comm, zpow_mul]

def ex (m : Option ι →₀ ℕ) : ι → ℤ := fun j ↦ m (some j)

lemma ev_eq_sum (g : G ι) (f : R ι) :
    ev g f = ∑ m ∈ f.support, f.coeff m * add g ^ m none * (chi' (ex m) g : ℂ) := by
  classical
  rw [ev, MvPolynomial.eval_eq']
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Fintype.prod_option, mul_assoc]
  congr 1
  simp [chi'_apply, ex, add]

noncomputable def res (A : Subgroup (G ι)) (l : ι → ℤ) : A → ℂ := fun x ↦ (chi' l (x : G ι) : ℂ)

lemma res_eq_iff {A : Subgroup (G ι)} {l l' : ι → ℤ} :
    res A l = res A l' ↔ ∀ x ∈ A, chi' (l - l') x = 1 := by
  rw [funext_iff]
  constructor
  · intro h x hx
    have := Units.ext (h ⟨x, hx⟩)
    rw [chi'_sub, this, div_self']
  · rintro h ⟨x, hx⟩
    have := h x hx
    rw [chi'_sub, div_eq_one] at this
    simp only [res, this]

noncomputable def classPoly (A : Subgroup (G ι)) (f : R ι) (φ : A → ℂ) : Polynomial ℂ := by
  classical
  exact ∑ m ∈ f.support with res A (ex m) = φ, Polynomial.C (f.coeff m) * Polynomial.X ^ m none

noncomputable def shift (A : Subgroup (G ι)) (x : A) : Module.End ℂ (A → ℂ) where
  toFun F := fun y ↦ F (x * y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
lemma shift_comm (A : Subgroup (G ι)) (x y : A) : Commute (shift A x) (shift A y) := by
  refine LinearMap.ext fun F ↦ funext fun z ↦ ?_
  exact congrArg F (by
    show y * (x * z) = x * (y * z)
    rw [mul_left_comm])

noncomputable def polyFun (A : Subgroup (G ι)) (p : Polynomial ℂ) (l : ι → ℤ) : A → ℂ :=
  fun x ↦ p.eval (add (x : G ι)) * res A l x

lemma polyFun_mem (A : Subgroup (G ι)) (l : ι → ℤ) (x : A) (n : ℕ) :
    ∀ p : Polynomial ℂ, p.degree < n →
      ((shift A x - res A l x • (1 : Module.End ℂ (A → ℂ))) ^ n) (polyFun A p l) = 0 := by
  induction n with
  | zero =>
    intro p hp
    have : p = 0 := by
      rw [← Polynomial.degree_eq_bot]
      exact Nat.WithBot.lt_zero_iff.mp (by simpa using hp)
    subst this
    rw [pow_zero, one_apply_eq_self]
    funext y
    simp [polyFun]
  | succ n ih =>
    intro p hp
    set q : Polynomial ℂ := Polynomial.C (res A l x) * (Polynomial.taylor (add (x : G ι)) p - p) with hq
    have hstep : (shift A x - res A l x • (1 : Module.End ℂ (A → ℂ))) (polyFun A p l) = polyFun A q l := by
      funext y
      show polyFun A p l (x * y) - res A l x * polyFun A p l y = polyFun A q l y
      have hr : res A l (x * y) = res A l x * res A l y := by
        simp [res]
      have ha : add ((x * y : A) : G ι) = add (y : G ι) + add (x : G ι) := by
        rw [Subgroup.coe_mul, add_mul', add_comm]
      simp only [polyFun, hq, hr, ha, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.taylor_eval]
      ring
    rw [pow_succ, mul_apply_eq_comp, hstep]
    refine ih q ?_
    have hdeg : (Polynomial.taylor (add (x : G ι)) p - p).degree < n := by
      rcases eq_or_ne p 0 with rfl | hp0
      · simp
      · have h1 := Polynomial.degree_sub_lt_right (Polynomial.degree_taylor p (add (x : G ι))) hp0
          (Polynomial.leadingCoeff_taylor _ _)
        have h2 : p.degree ≤ n := by
          rw [Polynomial.degree_eq_natDegree hp0] at hp ⊢
          have h3 : p.natDegree < n + 1 := by exact_mod_cast hp
          exact_mod_cast Nat.lt_succ_iff.mp h3
        exact h1.trans_le h2
    refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add_left Polynomial.degree_C_le _) ?_
    rwa [zero_add]

lemma eq_zero_of_sum {M κ : Type*} [AddCommGroup M] [Module ℂ M] {W : κ → Submodule ℂ M}
    (hW : iSupIndep W) (s : Finset κ) (F : κ → M) (hF : ∀ i ∈ s, F i ∈ W i) (h : ∑ i ∈ s, F i = 0) :
    ∀ i ∈ s, F i = 0 := by
  classical
  intro i hi
  have h1 : F i = -∑ j ∈ s.erase i, F j := by
    rw [eq_neg_iff_add_eq_zero, add_sum_erase s F hi, h]
  have h2 : F i ∈ ⨆ j, ⨆ (_ : j ≠ i), W j := by
    rw [h1]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj ↦ ?_)
    exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (ne_of_mem_erase hj)
      (hF j (mem_of_mem_erase hj)))
  exact (Submodule.disjoint_def.mp (hW i)) _ (hF i hi) h2

lemma ev_eq_classes (A : Subgroup (G ι)) (f : R ι) (φs : Finset (A → ℂ))
    (hφ : ∀ m ∈ f.support, res A (ex m) ∈ φs) {g : G ι} (w : (A → ℂ) → ℂ)
    (hw : ∀ m ∈ f.support, (chi' (ex m) g : ℂ) = w (res A (ex m))) :
    ev g f = ∑ φ ∈ φs, (classPoly A f φ).eval (add g) * w φ := by
  classical
  rw [ev_eq_sum, ← sum_fiberwise_of_maps_to hφ]
  refine sum_congr rfl fun φ _ ↦ ?_
  rw [classPoly, Polynomial.eval_finsetSum, sum_mul]
  refine sum_congr (by ext; simp) fun m hm ↦ ?_
  have hm1 : m ∈ f.support := (mem_filter.mp hm).1
  have hm2 : res A (ex m) = φ := (mem_filter.mp hm).2
  rw [hw m hm1, hm2]
  simp

theorem classPoly_eval {A : Subgroup (G ι)} {f : R ι} (hf : f ∈ I (A : Set (G ι))) (φ : A → ℂ) :
    ∀ x ∈ A, (classPoly A f φ).eval (add x) = 0 := by
  classical
  by_cases hφ : ∃ m ∈ f.support, res A (ex m) = φ
  swap
  · intro x _
    have : classPoly A f φ = 0 := by
      rw [classPoly]
      refine sum_eq_zero fun m hm ↦ ?_
      have := mem_filter.mp hm
      exact absurd ⟨m, this.1, this.2⟩ hφ
    rw [this, Polynomial.eval_zero]
  obtain ⟨m₀, hm₀, hmφ⟩ := hφ
  set φs : Finset (A → ℂ) := f.support.image fun m ↦ res A (ex m) with hφs
  set W : (A → ℂ) → Submodule ℂ (A → ℂ) := fun χ ↦ ⨅ x, (shift A x).maxGenEigenspace (χ x) with hW
  have hind : iSupIndep W := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (shift A)
    fun x y μ ↦ Module.End.mapsTo_maxGenEigenspace_of_comm (shift_comm A y x) μ
  set F : (A → ℂ) → (A → ℂ) := fun χ x ↦ (classPoly A f χ).eval (add (x : G ι)) * χ x with hF
  have hFW : ∀ χ ∈ φs, F χ ∈ W χ := by
    intro χ hχ
    obtain ⟨m, -, rfl⟩ := mem_image.mp hχ
    rw [hW]
    simp only
    rw [Module.End.mem_iInf_maxGenEigenspace_iff]
    intro x
    refine ⟨(classPoly A f (res A (ex m))).natDegree + 1, ?_⟩
    exact polyFun_mem A (ex m) x _ _ (lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by exact_mod_cast Nat.lt_succ_self _))
  have hsum : ∑ χ ∈ φs, F χ = 0 := by
    funext x
    rw [Finset.sum_apply, Pi.zero_apply, ← hf (x : G ι) x.2]
    rw [ev_eq_classes A f φs (fun m hm ↦ mem_image_of_mem _ hm) (g := (x : G ι)) (fun χ ↦ χ x)
      fun m _ ↦ rfl]
  intro x hx
  have h1 := congrFun (eq_zero_of_sum hind φs F hFW hsum φ
    (mem_image.mpr ⟨m₀, hm₀, hmφ⟩)) ⟨x, hx⟩
  have h2 : φ ⟨x, hx⟩ ≠ 0 := by
    rw [← hmφ]
    exact (chi' (ex m₀) x).ne_zero
  exact (mul_eq_zero.mp h1).resolve_right h2

theorem classPoly_eq_zero {A : Subgroup (G ι)} {f : R ι} (hf : f ∈ I (A : Set (G ι)))
    (hA : ∃ x ∈ A, add x ≠ 0) (φ : A → ℂ) : classPoly A f φ = 0 := by
  obtain ⟨x, hx, hx0⟩ := hA
  refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
  refine Set.Infinite.mono (s := Set.range fun n : ℕ ↦ (n : ℂ) * add x) ?_ ?_
  · rintro _ ⟨n, rfl⟩
    have h := classPoly_eval hf φ (x ^ n) (A.pow_mem hx n)
    rw [add_pow'] at h
    exact h
  · refine Set.infinite_range_of_injective fun n m hnm ↦ ?_
    exact_mod_cast mul_right_cancel₀ hx0 hnm

theorem ev_eq_zero_of_mem_I {A : Subgroup (G ι)} {f : R ι} (hf : f ∈ I (A : Set (G ι))) {g : G ι}
    (hχ : ∀ l, (∀ x ∈ A, chi' l x = 1) → chi' l g = 1) (hadd : (∀ x ∈ A, add x = 0) → add g = 0) :
    ev g f = 0 := by
  classical
  set φs : Finset (A → ℂ) := f.support.image fun m ↦ res A (ex m) with hφs
  
  set w : (A → ℂ) → ℂ := fun φ ↦
    if h : ∃ l : ι → ℤ, res A l = φ then (chi' h.choose g : ℂ) else 0 with hw
  have hwl : ∀ l : ι → ℤ, (chi' l g : ℂ) = w (res A l) := by
    intro l
    have h : ∃ l' : ι → ℤ, res A l' = res A l := ⟨l, rfl⟩
    rw [hw]
    simp only
    rw [dite_eq_left h]
    have h1 := hχ _ (res_eq_iff.mp h.choose_spec)
    rw [chi'_sub, div_eq_one] at h1
    rw [h1]
  rw [ev_eq_classes A f φs (fun m hm ↦ mem_image_of_mem _ hm) w fun m _ ↦ hwl (ex m)]
  refine sum_eq_zero fun φ _ ↦ ?_
  by_cases hA : ∃ x ∈ A, add x ≠ 0
  · rw [classPoly_eq_zero hf hA, Polynomial.eval_zero, zero_mul]
  · push Not at hA
    have h1 := classPoly_eval hf φ 1 A.one_mem
    rw [add_one'] at h1
    rw [hadd hA, h1, zero_mul]

end Matveev.Zero
end

/- Matveev.ZeroReg -/
section
open RingTheory.Sequence IsLocalRing

namespace Matveev.Zero

variable {R : Type*} [CommRing R] [IsNoetherianRing R]

structure Chain (h : Ideal R) (r : ℕ) (a : ℕ → Ideal R) (y : ℕ → R) : Prop where
  prime : ∀ k ≤ r, (a k).IsPrime
  le : ∀ k ≤ r, a k ≤ h
  last : a r = h
  notMem : ∀ k < r, y k ∉ a k
  mem : ∀ k ≤ r, ∀ j < k, y j ∈ a k
  gen : ∀ k ≤ r, ∀ b ∈ a k, ∃ s ∉ h, s * b ∈ Ideal.span (y '' {j | j < k})

namespace Chain

variable {h : Ideal R} {r : ℕ} {a : ℕ → Ideal R} {y : ℕ → R}

omit [IsNoetherianRing R] in
lemma isPrime (c : Chain h r a y) : h.IsPrime := c.last ▸ c.prime r le_rfl

omit [IsNoetherianRing R] in
lemma lt_succ (c : Chain h r a y) {k : ℕ} (hk : k < r) : a k < a (k + 1) := by
  have hp := c.prime (k + 1) hk
  refine lt_of_le_of_ne (fun b hb ↦ ?_) fun heq ↦ c.notMem k hk ?_
  · obtain ⟨s, hs, hsb⟩ := c.gen k hk.le b hb
    have h1 : s * b ∈ a (k + 1) := by
      refine Ideal.span_le.mpr ?_ hsb
      rintro _ ⟨j, hj, rfl⟩
      have hj' : j < k := hj
      exact c.mem (k + 1) hk j (by omega)
    exact (hp.mem_or_mem h1).resolve_left fun hsa ↦ hs (c.le (k + 1) hk hsa)
  · rw [heq]
    exact c.mem (k + 1) hk k (by omega)

theorem height (c : Chain h r a y) : h.height = r := by
  classical
  have hp := c.isPrime
  apply le_antisymm
  · set s : Finset R := (Finset.range r).image y with hs

    have hcoe : (s : Set R) = y '' {j | j < r} := by
      ext x
      simp [hs]
    have hmin : h ∈ (Ideal.span (s : Set R)).minimalPrimes := by
      refine ⟨⟨hp, Ideal.span_le.mpr ?_⟩, ?_⟩
      · rw [hcoe]
        rintro _ ⟨j, hj, rfl⟩
        rw [← c.last]
        exact c.mem r le_rfl j hj
      · rintro q ⟨hq, hsq⟩ hqh b hb
        rw [← c.last] at hb
        obtain ⟨t, ht, htb⟩ := c.gen r le_rfl b hb
        rw [← hcoe] at htb
        exact (hq.mem_or_mem (hsq htb)).resolve_left fun h1 ↦ ht (hqh h1)
    have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
    refine h1.trans ?_
    exact_mod_cast Finset.card_image_le.trans (Finset.card_range r).le
  · have key : ∀ k ≤ r, (k : ℕ∞) ≤ (a k).height := by
      intro k
      induction k with
      | zero => intro _; exact zero_le
      | succ k ih =>
        intro hk
        have hp1 := c.prime k (by omega)
        have hp2 := c.prime (k + 1) hk
        have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (c.lt_succ (by omega : k < r))
        have h2 := ih (by omega)
        push_cast
        exact (add_le_add_left h2 1).trans h1
    have := key r le_rfl
    rwa [c.last] at this

omit [IsNoetherianRing R] in
 
theorem hasDepth (c : Chain h r a y) [hp : h.IsPrime] :
    CohenMacaulay.HasDepth (A := Localization.AtPrime h) (Localization.AtPrime h) r := by
  set A := Localization.AtPrime h with hA
  set φ : R →+* A := algebraMap R A with hφ
  refine ⟨(List.range r).map fun k ↦ φ (y k), by simp, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hk
    have h1 : y k ∈ h := by
      rw [← c.last]
      exact c.mem r le_rfl k hk
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ h1
  · rw [isWeaklyRegular_iff]
    intro i hi
    have hir : i < r := by simpa using hi
    have htake : ((List.range r).map fun k ↦ φ (y k)).take i = (List.range i).map fun k ↦ φ (y k) := by
      rw [← List.map_take, List.take_range, min_eq_left hir.le]
    have hget : ((List.range r).map fun k ↦ φ (y k))[i] = φ (y i) := by simp
    rw [hget, htake, isSMulRegular_quotient_iff_mem_of_smul_mem]
    set J : Ideal A := Ideal.ofList ((List.range i).map fun k ↦ φ (y k)) with hJ
    have hJtop : (J • (⊤ : Submodule A A)) = J := by
      rw [smul_eq_mul, Ideal.mul_top]
    rw [hJtop]
    have hpi := c.prime i hir.le
    have hJle : J ≤ (a i).map φ := by
      rw [hJ, Ideal.ofList, Ideal.span_le]
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      rw [List.mem_range] at hk
      exact Ideal.mem_map_of_mem _ (c.mem i hir.le k hk)
    have hJge : ∀ b ∈ a i, φ b ∈ J := by
      intro b hb
      obtain ⟨s, hs, hsb⟩ := c.gen i hir.le b hb
      have h1 : φ (s * b) ∈ J := by
        have h2 : Ideal.span (y '' {j | j < i}) ≤ J.comap φ := by
          rw [Ideal.span_le]
          rintro _ ⟨j, hj, rfl⟩
          refine Ideal.subset_span (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
        exact h2 hsb
      rw [map_mul] at h1
      have hu : IsUnit (φ s) := IsLocalization.map_units A (⟨s, hs⟩ : h.primeCompl)
      exact (Ideal.unit_mul_mem_iff_mem J hu).mp h1
    have hdis : Disjoint (h.primeCompl : Set R) (a i : Set R) := by
      rw [Set.disjoint_left]
      intro x hx hxa
      exact hx (c.le i hir.le hxa)
    have hcm := IsLocalization.under_map_of_isPrime_disjoint h.primeCompl A hpi hdis
    intro x hx
    obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq h.primeCompl x
    have h1 : φ (y i * b) ∈ (a i).map φ := by
      have h2 : φ (y i) • IsLocalization.mk' A b s ∈ (a i).map φ := hJle hx
      have h3 : φ (y i * b) = φ s * (φ (y i) • IsLocalization.mk' A b s) := by
        rw [smul_eq_mul, map_mul, mul_left_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, hφ,
          IsLocalization.mk'_mul_cancel_left]
      rw [h3]
      exact Ideal.mul_mem_left _ _ h2
    have h4 : y i * b ∈ a i := by
      rw [← hcm]
      exact h1
    have h5 : b ∈ a i := (hpi.mem_or_mem h4).resolve_left (c.notMem i hir)
    have h6 := hJge b h5
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    exact Ideal.mul_mem_right _ _ h6

theorem regular (c : Chain h r a y) (fs : List R) (hlen : fs.length = r) (hfs : ∀ f ∈ fs, f ∈ h)
    (hmin : ∀ q : Ideal R, q.IsPrime → q ≤ h → (∀ f ∈ fs, f ∈ q) → q = h) (i : ℕ) (hi : i < fs.length)
    (g : R) (hg : ∃ s ∉ h, s * (fs[i] * g) ∈ Ideal.ofList (fs.take i)) :
    ∃ s ∉ h, s * g ∈ Ideal.ofList (fs.take i) := by
  classical
  have hp := c.isPrime
  set A := Localization.AtPrime h with hA
  set φ : R →+* A := algebraMap R A with hφ
  have hreg : IsWeaklyRegular A (fs.map φ) := by
    refine CohenMacaulay.isWeaklyRegular_of_parameters (fs.map φ) A ?_ ?_ ?_
    · rw [List.length_map, hlen]
      exact c.hasDepth
    · intro x hx
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ (hfs f hf)
    · intro q hq _ hfq
      have h1 : (q.comap φ).IsPrime := Ideal.comap_isPrime φ q
      have h2 : q.comap φ ≤ h := by
        have h3 : q ≤ maximalIdeal A := le_maximalIdeal hq.ne_top
        have h4 := Ideal.comap_mono (f := φ) h3
        have h5 : (maximalIdeal A).comap φ = h := Localization.AtPrime.under_maximalIdeal
        rwa [h5] at h4
      have h3 := hmin _ h1 h2 fun f hf ↦ hfq _ (List.mem_map.mpr ⟨f, hf, rfl⟩)
      have h4 : (q.comap φ).map φ = q := IsLocalization.map_under h.primeCompl A q
      rw [← h4, h3, Localization.AtPrime.map_eq_maximalIdeal]
  rw [isWeaklyRegular_iff] at hreg
  have h1 := hreg i (by simpa using hi)
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at h1
  have htake : Ideal.ofList ((fs.map φ).take i) = (Ideal.ofList (fs.take i)).map φ := by
    rw [← List.map_take, Ideal.map_ofList]
  have hJtop : (Ideal.ofList ((fs.map φ).take i) • (⊤ : Submodule A A)) =
      (Ideal.ofList (fs.take i)).map φ := by
    rw [smul_eq_mul, Ideal.mul_top, htake]
  rw [hJtop] at h1
  obtain ⟨s, hs, hsg⟩ := hg
  have h2 : φ g ∈ (Ideal.ofList (fs.take i)).map φ := by
    refine h1 _ ?_
    have h3 := Ideal.mem_map_of_mem φ hsg
    rw [map_mul] at h3
    have hu : IsUnit (φ s) := IsLocalization.map_units A (⟨s, hs⟩ : h.primeCompl)
    have h4 := (Ideal.unit_mul_mem_iff_mem _ hu).mp h3
    rw [map_mul] at h4
    simpa using h4
  rw [hφ, IsLocalization.algebraMap_mem_map_algebraMap_iff h.primeCompl A] at h2
  obtain ⟨t, ht, htg⟩ := h2
  exact ⟨t, ht, htg⟩

end Chain

end Matveev.Zero
end
