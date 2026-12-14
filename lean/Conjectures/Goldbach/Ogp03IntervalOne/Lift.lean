import Conjectures.Goldbach.Ogp03IntervalOne.Combine
/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Anon03Double.Combine.
Rotate the sum and separate the two components of a complex multiplicative coefficient.
-/

open Finset Filter ArithmeticFunction ASingle
open scoped Classical ArithmeticFunction.Moebius ComplexConjugate
noncomputable section
namespace Ogp
open ADouble.TI (Weight)
open ASingle.TI (Valid)

structure Coeff (z : ℕ) (G : ℕ → ℂ) : Prop where
  bd : ∀ n, ‖G n‖ ≤ 1
  fac : ∀ n, 1 ≤ n → Squarefree (ChowlaCore.roughPart z n) →
    G n = G (ChowlaCore.smoothPart z n) * ((moebius (ChowlaCore.roughPart z n) : ℤ) : ℂ)

def Coeff.real {z : ℕ} {G : ℕ → ℂ} (g : Coeff z G) : Weight where
  val n := (G n).re
  bd n := (Complex.abs_re_le_norm _).trans (g.bd _)

def Coeff.imag {z : ℕ} {G : ℕ → ℂ} (g : Coeff z G) : Weight where
  val n := (G n).im
  bd n := (Complex.abs_im_le_norm _).trans (g.bd _)

lemma Coeff.real_c {z : ℕ} {G : ℕ → ℂ} (g : Coeff z G) : Compatible z g.real.val := by
  intro n hn hs
  change (G n).re = (G _).re * _
  rw [g.fac n hn hs,Complex.mul_re]
  simp

lemma Coeff.imag_c {z : ℕ} {G : ℕ → ℂ} (g : Coeff z G) : Compatible z g.imag.val := by
  intro n hn hs
  change (G n).im = (G _).im * _
  rw [g.fac n hn hs,Complex.mul_im]
  simp

private lemma rotation (z : ℂ) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ (c*z).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨0,by simp,by simp [hz]⟩
  have hp := norm_pos_iff.mpr hz
  refine ⟨conj z / (‖z‖:ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hp.le,
      div_self hp.ne']
  · rw [div_mul_eq_mul_div, mul_comm (conj z), Complex.mul_conj, Complex.div_ofReal_re,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq, sq, mul_div_cancel_right₀ _ hp.ne']

private def restrictWeight (h : ℕ) (c : ℂ) (F : ℕ → ℂ) (v : ℕ) : ℂ :=
  if v.Coprime h then c * F v else 0

private lemma restrict_good {ε : ℝ} {H : ℕ} (h : ℕ) {F σ : ℕ → ℂ} (hF : Good ε H F σ)
    {c : ℂ} (hc : ‖c‖ ≤ 1) :
    Good ε H (restrictWeight h c F) (fun p => if p.Coprime h then σ p else 0) := by
  constructor
  · simp [restrictWeight,hF.zero]
  · intro v
    unfold restrictWeight
    split
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hF.bd v)
    · simp
  · intro p
    split
    · exact hF.weight p
    · simp
  · intro j hj p hp t hpt
    unfold restrictWeight
    by_cases hph : p.Coprime h
    · rw [ite_eq_left hph]
      by_cases hth : t.Coprime h
      · rw [ite_eq_left (hph.mul_left hth), ite_eq_left hth, hF.mul j hj p hp t hpt,
          mul_left_comm]
      · rw [ite_eq_right (mt (fun hv => (Nat.coprime_mul_iff_left.mp hv).2) hth),
          ite_eq_right hth, mul_zero]
    · rw [ite_eq_right (mt (fun hv => (Nat.coprime_mul_iff_left.mp hv).1) hph),
        ite_eq_right hph, zero_mul]

private lemma restrict_cop (h : ℕ) (c : ℂ) (F : ℕ → ℂ) (v : ℕ)
    (hv : restrictWeight h c F v ≠ 0) : v.Coprime h := by
  by_contra hn
  exact hv (ite_eq_right hn)


private lemma restrict_eq {ε : ℝ} {H : ℕ} {F σ : ℕ → ℂ} (hF : Good ε H F σ)
    (pos : Bool) (c : ℂ) {n h : ℕ} (hn : n.Coprime h) :
    restrictWeight h c F (step pos h n) = c * F (step pos h n) := by
  cases pos
  · change restrictWeight h c F (n-h) = c * F (n-h)
    by_cases hle : h ≤ n
    · exact ite_eq_left ((Nat.coprime_sub_self_left hle).mpr hn)
    · simp [restrictWeight,Nat.sub_eq_zero_of_le (le_of_not_ge hle),hF.zero]
  · exact ite_eq_left (Nat.coprime_add_self_left.mpr hn)

theorem core (pos : Bool) {ε B A : ℝ} (he : 0 < ε) (he1 : ε < 1)
    (hB : 0 < B) (hA : 0 < A) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ H : ℕ in atTop, ∀ X h, Valid B H X h →
      ∀ G, Coeff (bigZ ε H) G → ∀ F σ, Good ε H F σ →
      ‖∑ n ∈ (Ioo 0 X).filter (fun n => n.Coprime h ∧ Typical ε H k (step pos h n)),
          G n * F (step pos h n)‖ ≤ (X:ℝ)/(Real.log H)^A := by
  obtain ⟨k,hk,hr⟩ := combine pos he he1 hB (show 0 < A+1 by linarith)
  refine ⟨k,hk,?_⟩
  filter_upwards [hr,log_up.eventually_ge_atTop 2] with H hr hl X h hv G g F σ hF
  let S := (Ioo 0 X).filter (fun n => n.Coprime h ∧ Typical ε H k (step pos h n))
  obtain ⟨c,hc,eq⟩ := rotation (∑ n ∈ S, G n * F (step pos h n))
  have hc' : ‖Complex.I * c‖ ≤ 1 := by rw [norm_mul, Complex.norm_I,one_mul]; exact hc
  have h₁ := @hr X h hv g.real g.real_c _ _ (restrict_good h hF hc) (restrict_cop h c F)
  have h₂ := @hr X h hv g.imag g.imag_c _ _ (restrict_good h hF hc') (restrict_cop h _ F)
  have hw : (c * ∑ n ∈ S, G n * F (step pos h n)).re =
      @realSum g.real pos ε H k X h (restrictWeight h c F) +
      @realSum g.imag pos ε H k X h (restrictWeight h (Complex.I*c) F) := by
    unfold realSum
    rw [mul_sum,Complex.re_sum,← sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    have hn' := (mem_filter.mp hn).2.1
    rw [restrict_eq hF pos c hn',restrict_eq hF pos _ hn']
    change _ = (G n).re * (c * F (step pos h n)).re +
      (G n).im * (Complex.I * c * F (step pos h n)).re
    simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
    ring
  rw [← eq,hw]
  apply (add_le_add ((le_abs_self _).trans h₁) ((le_abs_self _).trans h₂)).trans
  have hp : 0 < Real.log (H:ℝ) := by linarith
  rw [← two_mul, Real.rpow_add hp,Real.rpow_one,← div_div,← mul_div_assoc,
    div_le_iff₀ hp, mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

end Ogp
end
