import Conjectures.Goldbach.HeathBrown1986Tau3Ap21over41.HBWeighted
import Conjectures.Goldbach.HeathBrown1986Tau3Ap21over41.HBDefs

/-!
The third box estimate in D. R. Heath-Brown, *The divisor function d₃(n) in
arithmetic progressions*, Acta Arith. 47 (1986), §6, pp. 45–47, Lemma 7.
https://matwbn.icm.edu.pl/ksiazki/aa/aa47/aa4713.pdf

We group the nonzero Fourier frequencies jointly with the middle variable.
The fourth moment of the reciprocal sum is over every frequency, including
zero. To avoid taking roots we compare the eighth powers after multiplying
by the modulus.
-/

noncomputable section
open Finset

namespace Dwork.Tau
open Recip

private lemma weighted_fourth {ι : Type} [Fintype ι] (m h : ι → ℝ) (hm : ∀ k, 0 ≤ m k) :
    (∑ k, m k * h k) ^ 4 ≤ (∑ k, m k) ^ 2 * (∑ k, m k ^ 2) * ∑ k, h k ^ 4 := by
  have h₁ := sum_mul_sq_le_sq_mul_sq univ (fun k => Real.sqrt (m k))
    (fun k => Real.sqrt (m k) * h k)
  have he (k : ι) : Real.sqrt (m k) * (Real.sqrt (m k) * h k) = m k * h k := by
    rw [← mul_assoc, ← sq, Real.sq_sqrt (hm k)]
  simp only [he, mul_pow, Real.sq_sqrt (hm _)] at h₁
  have h₂ := sum_mul_sq_le_sq_mul_sq univ m (fun k => h k ^ 2)
  simp_rw [← pow_mul, show 2 * 2 = 4 by decide] at h₂
  calc
    _ = ((∑ k, m k * h k) ^ 2) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ ≤ _ := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)

variable {q U : ℕ} [NeZero q]

private lemma scale_sq_le (hq : q ≤ U ^ 3) :
    (q : ℝ) * (1 + scale q U) ^ 2 ≤ 4 * (U : ℝ) ^ 3 := by
  have hpos : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hs : (q : ℝ) * scale q U ^ 2 = (U : ℝ) ^ 3 := by
    rw [scale, div_pow, mul_pow, rad_sq]
    field_simp
  have h₁ : 1 ≤ scale q U ^ 2 := by
    rw [← mul_le_mul_iff_right₀ hpos, mul_one, hs]
    exact_mod_cast hq
  have h₂ : 1 ≤ scale q U := by nlinarith [scale_nonneg q U]
  calc
    _ ≤ (q : ℝ) * (2 * scale q U) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (by linarith) 2) hpos.le
    _ = _ := by rw [← hs]; ring

private lemma combine_eighth {x y z R : ℝ} (hq : q ≤ U ^ 3) (hz : 0 ≤ z)
    (hs : z ≤ x + y) (hx : x ^ 4 ≤ R * (1 + scale q U)) (hy : y ^ 4 ≤ R * (1 + scale q U)) :
    (q : ℝ) * z ^ 8 ≤ 1024 * R ^ 2 * (U : ℝ) ^ 3 := by
  have h₁ : z ≤ 2 * max x y := by
    rw [two_mul]
    exact hs.trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  have h₂ : (max x y) ^ 4 ≤ R * (1 + scale q U) := by
    rcases le_total x y with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  calc
    _ ≤ (q : ℝ) * (2 * max x y) ^ 8 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz h₁ 8) (by positivity)
    _ = (q : ℝ) * 256 * ((max x y) ^ 4) ^ 2 := by ring
    _ ≤ (q : ℝ) * 256 * (R * (1 + scale q U)) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h₂ 2) (by positivity)
    _ = 256 * R ^ 2 * ((q : ℝ) * (1 + scale q U) ^ 2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (scale_sq_le hq) (by positivity)).trans_eq (by ring)

private def residual (q u U v V w W a : ℕ) [NeZero q] : ℝ :=
  (q : ℝ)⁻¹ * ∑ k : ZMod q, freqMass a v V w W k * ‖invK u U k‖

private lemma block_le_residual (u U v V w W a : ℕ) :
    (q : ℝ)⁻¹ * (∑ t ∈ (univ : Finset (ZMod q)).erase 0, ‖coef (Ioc w W) t‖ *
      ‖block u U v V a t‖) ≤ residual q u U v V w W a := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ t ∈ (univ : Finset (ZMod q)).erase 0, ∑ y ∈ units q v V,
        ‖coef (Ioc w W) t‖ * ‖invK u U (freq a t y)‖ := by
      refine sum_le_sum fun t _ => ?_
      rw [← mul_sum, block]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ = _ := by
      simp only [freqMass, sum_mul]
      rw [sum_comm (s := univ)]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_comm (s := univ)]
      refine sum_congr rfl fun y _ => ?_
      simp [ite_mul]

private lemma N_sub_le_residual {a b : ℕ} (u U v V w W : ℕ)
    (ha : a.Coprime q) (hb : b.Coprime q) :
    |N q a (Ioc u U) (Ioc v V) (Ioc w W) - N q b (Ioc u U) (Ioc v V) (Ioc w W)| ≤
      residual q u U v V w W a + residual q u U v V w W b := by
  refine (abs_N_sub_le u U v V (Ioc w W) ha hb).trans ?_
  simp_rw [mul_add, sum_add_distrib, mul_add]
  exact add_le_add (block_le_residual _ _ _ _ _ _ _) (block_le_residual _ _ _ _ _ _ _)

private lemma residual_fourth {u v V w W a : ℕ} {A B : ℝ} (hA : 0 ≤ A)
    (hm₁ : (∑ k : ZMod q, freqMass a v V w W k) ≤ A * q * V)
    (hm₂ : (∑ k : ZMod q, (freqMass a v V w W k) ^ 2) ≤ A * q * V * W)
    (h₄ : (∑ k : ZMod q, ‖invK u U k‖ ^ 4) ≤ B * q * U ^ 2 * (1 + scale q U)) :
    residual q u U v V w W a ^ 4 ≤
      A ^ 3 * B * (V : ℝ) ^ 3 * W * U ^ 2 * (1 + scale q U) := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hm := freqMass_nonneg (q := q) a v V w W
  have h₁ := pow_le_pow_left₀ (sum_nonneg (fun k _ => hm k)) hm₁ 2
  have h₂ := mul_le_mul h₁ hm₂ (by positivity) (by positivity)
  have h := (weighted_fourth _ (fun k => ‖invK u U k‖) hm).trans
    (mul_le_mul h₂ h₄ (by positivity) (by positivity))
  rw [residual, mul_pow]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  field_simp

theorem large_hb : LargeHB := by
  intro η hη
  have hδ : 0 < η / 8 := by positivity
  obtain ⟨A,hA,hm⟩ := weighted_moments _ hδ
  obtain ⟨B,hB,h₄⟩ := fourth_bound _ hδ
  refine ⟨1024 * (A ^ 3 * B) ^ 2, by positivity, ?_⟩
  intro X q u U v V w W hX hq hqX hu hv hw _ hVW hprod hU hU₃ a b ha hb
  have : NeZero q := ⟨by omega⟩
  have hVX : V ≤ X := calc
    V = 1 * V * 1 := by ring
    _ ≤ U * V * W := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.zero_lt_of_lt hu))
      (Nat.zero_lt_of_lt hw)
    _ ≤ X := hprod
  let r := (X : ℝ) ^ (η / 8)
  have hr : r ^ 8 = (X : ℝ) ^ η := by
    unfold r
    rw [← Real.rpow_mul_natCast (by positivity), show η / 8 * (↑(8 : ℕ) : ℝ) = η by
      push_cast
      ring]
  have hr₀ : 0 < r := by unfold r; positivity
  have hm' (c : ℕ) (hc : c.Coprime q) :
      residual q u U v V w W c ^ 4 ≤
        (A * r) ^ 3 * (B * r) * (V : ℝ) ^ 3 * W * U ^ 2 * (1 + scale q U) := by
    obtain ⟨hm₁,hm₂⟩ := hm X q v V w W c hX hq hqX hv hVX hVW hc
    exact residual_fourth (by positivity) hm₁ hm₂ (h₄ X q u U hX hqX hu hU)
  refine (combine_eighth hU₃ (abs_nonneg _) (N_sub_le_residual u U v V w W ha hb)
    (hm' a ha) (hm' b hb)).trans_eq ?_
  rw [← hr]
  ring

end Dwork.Tau
