import Mathlib

/-!
Core definitions and basic analytic/combinatorial helpers for
`Conjectures.Goldbach.FiniteCircleMixedPrimeMajorFloor`.
-/

open scoped BigOperators ComplexConjugate
open Finset MeasureTheory

namespace Conjectures.Goldbach.FiniteCircleMixedPrimeMajorFloorAux

abbrev H : ℕ := 10 ^ 18
abbrev L : ℕ := 13 * 2 ^ 58
abbrev C : ℕ := 4 * 10 ^ 18

abbrev I : Finset ℕ := Finset.Ioc (H / 2) H
abbrev J : Finset ℕ := Finset.Icc (L - H) (C - H / 2 - 1)

noncomputable def e (u : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I)

noncomputable def S (W : Finset ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ W.filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * e ((p : ℝ) * t)

noncomputable def V (W : Finset ℕ) (β : ℝ) : ℂ :=
  ∑ k ∈ W, e ((k : ℝ) * β)

def arcs (B : ℕ) : Set ℝ :=
  {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧
    ∃ d ∈ Finset.Icc 1 B, ∃ a ∈ Finset.Icc 0 d, a.Coprime d ∧
      |t - (a : ℝ) / (d : ℝ)| ≤ (B : ℝ) / ((d : ℝ) * (H : ℝ))}

noncomputable def coeff (U : Set ℝ) (n : ℕ) : ℝ :=
  (∫ t in U, S I t * S J t * e (-(n : ℝ) * t)).re

def unitsBelow (d : ℕ) : Finset ℕ :=
  (Finset.range d).filter (fun a => Nat.Coprime a d)

noncomputable def ram (d h : ℕ) : ℂ :=
  ∑ a ∈ unitsBelow d, e ((h : ℝ) * (a : ℝ) / (d : ℝ))

noncomputable def arcRad (d : ℕ) : ℝ :=
  (105 : ℝ) / ((d : ℝ) * (H : ℝ))

noncomputable def modelW (W : Finset ℕ) (d : ℕ) (β : ℝ) : ℂ :=
  (ram d 1 / (d.totient : ℂ)) * V W β

noncomputable def errW (W : Finset ℕ) (d a : ℕ) (β : ℝ) : ℂ :=
  S W ((a : ℝ) / (d : ℝ) + β) - modelW W d β

noncomputable def thetaAP (m d r : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 m).filter (fun p => p.Prime ∧ Nat.ModEq d p r), Real.log (p : ℝ)

lemma H_pos : (0 : ℝ) < (H : ℝ) := by norm_num [H]

lemma J_eq_Ioc : J = Finset.Ioc (L - H - 1) (C - H / 2 - 1) := by
  ext k
  simp only [J, Finset.mem_Icc, Finset.mem_Ioc, L, H, C]
  omega

lemma card_I : I.card = H / 2 := by
  simp [I, H]

lemma card_J_le_H : J.card ≤ H := by
  rw [J_eq_Ioc, Nat.card_Ioc]
  norm_num [L, H, C]

lemma card_I_le_H : I.card ≤ H := by
  rw [card_I]
  norm_num [H]

lemma sub_mem_J_of_mem_I {n p : ℕ} (hn : n ∈ Finset.Icc L C) (hp : p ∈ I) :
    n - p ∈ J := by
  rw [Finset.mem_Icc] at hn
  rw [Finset.mem_Ioc] at hp
  rw [Finset.mem_Icc]
  dsimp only [H, L, C] at hn hp ⊢
  omega

lemma I_lo_ge : H / 2 ≤ H / 2 := le_rfl

lemma J_lo_ge : H / 2 ≤ L - H - 1 := by
  norm_num [H, L]

lemma J_hi_le : C - H / 2 - 1 ≤ C := by
  norm_num [H, C]

lemma I_hi_le : H ≤ C := by
  norm_num [H, C]

lemma unitsBelow_card (d : ℕ) : (unitsBelow d).card = d.totient := by
  unfold unitsBelow
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right (fun _ => Nat.coprime_comm)

lemma e_zero : e 0 = 1 := by
  simp [e]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_sub (x y : ℝ) : e (x - y) = e x * e (-y) := by
  rw [sub_eq_add_neg, e_add]

lemma e_nat_mul (k : ℕ) (x : ℝ) : e ((k : ℝ) * x) = (e x) ^ k := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma e_int_eq_one (m : ℤ) : e (m : ℝ) = 1 := by
  unfold e
  rw [Complex.exp_ofReal_mul_I]
  have h1 : 2 * Real.pi * (m : ℝ) = (2 * m : ℤ) * Real.pi := by push_cast; ring
  rw [h1, Real.sin_int_mul_pi, Real.cos_int_mul_pi]
  have hpow : ((-1 : ℝ) ^ (2 * m)) = 1 := by
    rw [zpow_mul]
    norm_num
  rw [hpow]
  simp

lemma e_add_int (x : ℝ) (m : ℤ) : e (x + (m : ℝ)) = e x := by
  rw [e_add, e_int_eq_one, mul_one]

lemma e_add_one (x : ℝ) : e (x + 1) = e x := by
  simpa using e_add_int x 1

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  exact Complex.norm_exp_ofReal_mul_I _

lemma star_e (x : ℝ) : star (e x) = e (-x) := by
  unfold e
  rw [Complex.star_def, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
    map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  have h : 2 * Real.pi * (-x) = -(2 * Real.pi * x) := by ring
  rw [h, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

lemma continuous_e_mul (c : ℝ) : Continuous (fun t : ℝ => e (c * t)) := by
  unfold e
  fun_prop

lemma continuous_sum_finset {α : Type*} (s : Finset α) (f : α → ℝ → ℂ)
    (hf : ∀ k ∈ s, Continuous (f k)) : Continuous (fun t : ℝ => ∑ k ∈ s, f k t) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

lemma continuous_S (W : Finset ℕ) : Continuous (S W) := by
  unfold S
  refine continuous_sum_finset _ _ fun p _ => ?_
  exact continuous_const.mul (continuous_e_mul (p : ℝ))

lemma continuous_V (W : Finset ℕ) : Continuous (V W) := by
  unfold V
  exact continuous_sum_finset _ _ fun k _ => continuous_e_mul (k : ℝ)

lemma S_add_one (W : Finset ℕ) (t : ℝ) : S W (t + 1) = S W t := by
  unfold S
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  have h : (p : ℝ) * (t + 1) = (p : ℝ) * t + ((p : ℤ) : ℝ) := by push_cast; ring
  rw [h, e_add_int]

lemma integrand_add_one (n : ℕ) (t : ℝ) :
    S I (t + 1) * S J (t + 1) * e (-(n : ℝ) * (t + 1)) =
      S I t * S J t * e (-(n : ℝ) * t) := by
  rw [S_add_one, S_add_one]
  congr 1
  have h : -(n : ℝ) * (t + 1) = -(n : ℝ) * t + ((-n : ℤ) : ℝ) := by push_cast; ring
  rw [h, e_add_int]

lemma norm_e_sub_one_le (β : ℝ) : ‖e β - 1‖ ≤ 2 * Real.pi * |β| := by
  have hnormSq : ‖e β - 1‖ ^ 2 = 4 * (Real.sin (Real.pi * β)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [e, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      Complex.exp_ofReal_mul_I, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, mul_one, zero_add]
    have hcos2 : Real.cos (2 * Real.pi * β) = 1 - 2 * (Real.sin (Real.pi * β)) ^ 2 := by
      have h := Real.cos_two_mul (Real.pi * β)
      rw [show 2 * (Real.pi * β) = 2 * Real.pi * β by ring] at h
      have hcs := Real.cos_sq_add_sin_sq (Real.pi * β)
      linarith
    have hcs2 := Real.cos_sq_add_sin_sq (2 * Real.pi * β)
    nlinarith
  have hsin : |Real.sin (Real.pi * β)| ≤ |Real.pi * β| := Real.abs_sin_le_abs
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have habs : |Real.pi * β| = Real.pi * |β| := by
    rw [abs_mul, abs_of_nonneg hpi]
  have hsq : ‖e β - 1‖ ^ 2 ≤ (2 * Real.pi * |β|) ^ 2 := by
    rw [hnormSq]
    have h1 : (Real.sin (Real.pi * β)) ^ 2 ≤ (Real.pi * |β|) ^ 2 := by
      rw [← sq_abs (Real.sin (Real.pi * β)), ← habs]
      nlinarith [abs_nonneg (Real.sin (Real.pi * β)), abs_nonneg (Real.pi * β)]
    nlinarith
  have hrhs : 0 ≤ 2 * Real.pi * |β| := by positivity
  nlinarith [norm_nonneg (e β - 1)]

lemma norm_V_le_card (W : Finset ℕ) (β : ℝ) : ‖V W β‖ ≤ (W.card : ℝ) := by
  unfold V
  calc
    ‖∑ k ∈ W, e ((k : ℝ) * β)‖ ≤ ∑ k ∈ W, ‖e ((k : ℝ) * β)‖ := norm_sum_le _ _
    _ = ∑ _k ∈ W, (1 : ℝ) := Finset.sum_congr rfl fun k _ => norm_e _
    _ = (W.card : ℝ) := by simp

lemma norm_one_sub_e_ge {β : ℝ} (hβ : |β| ≤ 1 / 2) : 4 * |β| ≤ ‖1 - e β‖ := by
  have hnormSq : ‖1 - e β‖ ^ 2 = 4 * (Real.sin (Real.pi * |β|)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [e, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      Complex.exp_ofReal_mul_I, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, mul_one, zero_add, zero_sub]
    have hcos2 : Real.cos (2 * Real.pi * β) = 1 - 2 * (Real.sin (Real.pi * β)) ^ 2 := by
      have h := Real.cos_two_mul (Real.pi * β)
      rw [show 2 * (Real.pi * β) = 2 * Real.pi * β by ring] at h
      have hcs := Real.cos_sq_add_sin_sq (Real.pi * β)
      linarith
    have hcs2 := Real.cos_sq_add_sin_sq (2 * Real.pi * β)
    have hsin_abs : (Real.sin (Real.pi * |β|)) ^ 2 = (Real.sin (Real.pi * β)) ^ 2 := by
      rcases le_or_gt 0 β with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, mul_neg, Real.sin_neg, neg_sq]
    nlinarith
  have hsin_lb : 2 * |β| ≤ Real.sin (Real.pi * |β|) := by
    have h1 : 0 ≤ Real.pi * |β| := by positivity
    have h2 : Real.pi * |β| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hsin := Real.mul_le_sin h1 h2
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    calc
      2 * |β| = 2 / Real.pi * (Real.pi * |β|) := by field_simp [hpi_ne]
      _ ≤ Real.sin (Real.pi * |β|) := hsin
  have hsq : (4 * |β|) ^ 2 ≤ ‖1 - e β‖ ^ 2 := by
    rw [hnormSq]
    nlinarith [abs_nonneg β]
  nlinarith [norm_nonneg (1 - e β), abs_nonneg β]

lemma mul_norm_V_Ioc_le_half (A B : ℕ) {β : ℝ} (hβ : |β| ≤ 1 / 2) :
    |β| * ‖V (Finset.Ioc A B) β‖ ≤ 1 / 2 := by
  by_cases hAB : A ≤ B
  · have hV : V (Finset.Ioc A B) β =
        e (((A + 1 : ℕ) : ℝ) * β) * ∑ j ∈ Finset.range (B - A), (e β) ^ j := by
      unfold V
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - (A + 1)) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ioc] at hk
        rw [Finset.mem_range]
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_Ioc] at hk₁ hk₂
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        refine ⟨A + 1 + j, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Ioc] at hk
        rw [← e_nat_mul, ← e_add]
        congr 1
        have hk_eq : (k : ℝ) = ((A + 1 : ℕ) : ℝ) + ((k - (A + 1) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k = A + 1 + (k - (A + 1)))
        rw [hk_eq]
        ring
    have hgeom : (1 - e β) * (∑ j ∈ Finset.range (B - A), (e β) ^ j) =
        1 - e (((B - A : ℕ) : ℝ) * β) := by
      rw [mul_comm, geom_sum_mul_neg, e_nat_mul]
    have hnum : ‖1 - e (((B - A : ℕ) : ℝ) * β)‖ ≤ 2 := by
      calc
        ‖1 - e (((B - A : ℕ) : ℝ) * β)‖ ≤ ‖(1 : ℂ)‖ + ‖e (((B - A : ℕ) : ℝ) * β)‖ :=
          norm_sub_le _ _
        _ = 2 := by rw [norm_one, norm_e]; norm_num
    have hmul : 4 * |β| * ‖V (Finset.Ioc A B) β‖ ≤ 2 := by
      calc
        4 * |β| * ‖V (Finset.Ioc A B) β‖
            ≤ ‖1 - e β‖ * ‖V (Finset.Ioc A B) β‖ :=
              mul_le_mul_of_nonneg_right (norm_one_sub_e_ge hβ) (norm_nonneg _)
        _ = ‖(1 - e β) * V (Finset.Ioc A B) β‖ := (norm_mul _ _).symm
        _ = ‖e (((A + 1 : ℕ) : ℝ) * β) * ((1 - e β) * ∑ j ∈ Finset.range (B - A), (e β) ^ j)‖ := by
              rw [hV]; congr 1; ring
        _ = ‖e (((A + 1 : ℕ) : ℝ) * β)‖ * ‖1 - e (((B - A : ℕ) : ℝ) * β)‖ := by
              rw [norm_mul, hgeom]
        _ = ‖1 - e (((B - A : ℕ) : ℝ) * β)‖ := by rw [norm_e, one_mul]
        _ ≤ 2 := hnum
    linarith
  · have hemp : Finset.Ioc A B = ∅ := Finset.Ioc_eq_empty (by omega)
    simp [V, hemp]

lemma norm_V_Ioc_le_inv (A B : ℕ) {β : ℝ} (hβ0 : 0 < |β|) (hβ : |β| ≤ 1 / 2) :
    ‖V (Finset.Ioc A B) β‖ ≤ 1 / (2 * |β|) := by
  have h := mul_norm_V_Ioc_le_half A B hβ
  rw [le_div_iff₀ (by positivity)]
  linarith

end Conjectures.Goldbach.FiniteCircleMixedPrimeMajorFloorAux
