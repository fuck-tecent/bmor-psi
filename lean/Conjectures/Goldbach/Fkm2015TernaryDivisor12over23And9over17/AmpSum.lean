import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpSumDefs
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.TaperGroup
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpSignalBounds

/-!
Apply the grouped Fourier estimate after absorbing the bounded scalar
and the third trapezoidal weight into the coefficients of the signal.
-/
noncomputable section
namespace Dwork.FKM
open Finset Dwork.Tau

section Factors

variable {p : ℕ} {Cs : Finset AmpPrime} {Ls : Finset ℕ} {D : ℕ}
  {C L M T P R α B : ℝ}

private def ampFactor (p : ℕ) (C M T γ : ℝ) (i : AmpIndex) : ℂ :=
  (((C / (i.1.val:ℝ))^2:ℝ):ℂ) * wave T γ i.2.2.1 *
    twHat ((p:ℝ)*i.1.val) (4*M) 0 (-i.2.2.2)

private lemma norm_ampFactor (h : AmpRange p Cs Ls C L M T D) (γ : ℝ)
    {i : AmpIndex} (hi : i ∈ ampSet Cs Ls T D) :
    ‖ampFactor p C M T γ i‖ ≤ ampW p M i := by
  have hc := (h.hc i.1 (mem_sigma.mp hi).1).1
  have hC := zero_lt_one.trans_le h.hC
  have hc' := hC.trans_le hc
  have ht := zero_lt_one.trans_le h.hT
  have he := div_le_one_of_le₀ hc hc'.le
  have hw := pow_le_one₀ (div_nonneg hC.le hc'.le) he (n := 2)
  rw [ampFactor, wave, norm_mul, norm_mul, norm_mul, norm_expo, mul_one,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (abs_nonneg _) hw).trans (chi_abs_le_one ht _))

private lemma amp_parameters [Fact p.Prime] (h : AmpRange p Cs Ls C L M T D)
    (hP : 1/2 ≤ P) (hPL : 2*P*L ≤ p*C) (hR : R ≤ p*C) (hα : |α| * P ≤ B)
    (i : AmpIndex) (hi : i ∈ ampSet Cs Ls T D) :
    0 < (p:ℝ)*i.1.val ∧ (p:ℝ)*i.1.val ≤ 2*(p:ℝ)*C ∧ (p:ℝ)*i.1.val ≤ D ∧
      1/2 ≤ P*i.2.1 ∧ P*i.2.1 ≤ 2*P*L ∧ P*i.2.1 ≤ p*(i.1.val:ℝ) ∧
      R ≤ p*(i.1.val:ℝ) ∧ |α/i.2.1| * (P*i.2.1) ≤ B := by
  obtain ⟨hc,hi⟩ := mem_sigma.mp hi
  obtain ⟨hcl,hcu⟩ := h.hc _ hc
  obtain ⟨_,hll,hlu⟩ := h.hl _ (mem_product.mp hi).1
  have hpp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hcp := (zero_lt_one.trans_le h.hC).trans_le hcl
  have hl := h.hL.trans hll
  have hlp := zero_lt_one.trans_le hl
  have hpp' : 0 < P := lt_of_lt_of_le (by norm_num) hP
  have hlo := mul_le_mul_of_nonneg_left hcl hpp.le
  have hhi : P*i.2.1 ≤ 2*P*L := by
    rw [mul_comm 2 P, mul_assoc]
    exact mul_le_mul_of_nonneg_left hlu hpp'.le
  refine ⟨mul_pos hpp hcp, ?_, ?_, hP.trans (le_mul_of_one_le_right hpp'.le hl), hhi,
    hhi.trans (hPL.trans hlo), hR.trans hlo, ?_⟩
  · rw [mul_comm 2 _, mul_assoc]
    exact mul_le_mul_of_nonneg_left hcu hpp.le
  · exact_mod_cast (h.hD _ hc).1
  · rw [abs_div, abs_of_pos hlp, mul_comm P, ← mul_assoc, div_mul_cancel₀ _ hlp.ne']
    exact hα

end Factors

theorem ampSum_group {p : ℕ} [Fact p.Prime] {Cs : Finset AmpPrime} {Ls : Finset ℕ}
    {C L M T : ℝ} {D : ℕ} {a : ZMod p} {P R α β γ B Z H L₁ L₂ : ℝ}
    (h : AmpRange p Cs Ls C L M T D)
    (hP : 1/2 ≤ P) (hR : 1/2 ≤ R) (hPL : 2*P*L ≤ p*C) (hRp : R ≤ p*C)
    (hB : 1 ≤ B) (hα : |α| * P ≤ B) (hβ : |β| * R ≤ B) (hZ : 1 ≤ Z)
    (hd : ∀ n ∈ Icc 1 (D^2), (n.divisors.card : ℝ) ≤ Z)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (h0 : (∑ i ∈ ampSet Cs Ls T D, ampW p M i * ‖ampSignal a i 0‖) ≤ H)
    (hK : ∀ σ : ℤ, |σ| = 1 → ∀ A ∈ Icc 1 D, ∀ E ∈ Icc 1 D, ∀ b : AmpIndex → ℂ,
      (∀ i ∈ ampSet Cs Ls T D, ‖b i‖ ≤ ampW p M i) →
      (∑ w ∈ Icc 1 (A*E), ‖∑ i ∈ ampSet Cs Ls T D, b i * ampSignal a i (σ*w)‖^2) ≤
        (L₁ * Real.sqrt ((A:ℝ)*E) + L₂)^2) :
    ‖ampSum a Cs Ls C P R M T α β γ D‖ ≤
      10^8*B^2*(1+Real.log D)*(2*P*L+R)*(2*(p:ℝ)*C)*H +
      10^13*Z*B^4*(1+Real.log D)^2*
        (L₁*(2*(p:ℝ)*C)^2 + L₂*(2*(p:ℝ)*C)*Real.sqrt (2*P*L*R)) := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hC := zero_lt_one.trans_le h.hC
  have hL := zero_lt_one.trans_le h.hL
  have hP' : 0 < P := lt_of_lt_of_le (by norm_num) hP
  refine twHat_grouped (ampSet Cs Ls T D) D (fun i => (p:ℝ)*i.1.val)
    (fun i => P*i.2.1) (fun i => α/i.2.1) R β (ampKernel a C M T γ)
    (2*p*C) (2*P*L) B Z L₁ L₂ H (by positivity) (by positivity) hB hR hβ hZ hL₁ hL₂ hd
    (amp_parameters h hP hPL hRp hα) ?_ ?_
  · refine le_trans (sum_le_sum fun i hi => ?_) h0
    change ‖ampFactor p C M T γ i * ampSignal a i 0‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_ampFactor h γ hi) (norm_nonneg _)
  · intro σ hσ A hA E hE b hb
    have he := hK σ hσ A hA E hE (fun i => b i * ampFactor p C M T γ i) (by
      intro i hi
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb i hi)).trans (norm_ampFactor h γ hi))
    simp only [ampKernel, ampFactor, mul_assoc] at he ⊢
    exact he

theorem ampSum_bound (hc : CorrBound) : ∃ G : ℝ, 1 ≤ G ∧
    ∀ {p : ℕ} [Fact p.Prime] {Cs : Finset AmpPrime} {Ls : Finset ℕ}
      {C L M T : ℝ} {D : ℕ} {a : ZMod p} {P R α β γ B Z : ℝ},
      AmpRange p Cs Ls C L M T D → a ≠ 0 →
      1/2 ≤ P → 1/2 ≤ R → 2*P*L ≤ p*C → R ≤ p*C →
      1 ≤ B → |α| * P ≤ B → |β| * R ≤ B → 1 ≤ Z →
      (∀ n ∈ Icc 1 (D^2), (n.divisors.card : ℝ) ≤ Z) →
      ‖ampSum a Cs Ls C P R M T α β γ D‖ ≤
        10^8*B^2*(1+Real.log D)*(2*P*L+R)*(2*(p:ℝ)*C)*ampH p C L T D +
        10^13*Z*B^4*(1+Real.log D)^2*
          (ampL1 G p C L M T D *(2*(p:ℝ)*C)^2 + ampL2 G p C L M T D *(2*(p:ℝ)*C)*Real.sqrt (2*P*L*R)) := by
  obtain ⟨G,hG,hK⟩ := ampSignal_bound hc
  refine ⟨G,hG,?_⟩
  intro p hprime Cs Ls C L M T D a P R α β γ B Z h ha hP hR hPL hRp hB hα hβ hZ hd
  refine ampSum_group h hP hR hPL hRp hB hα hβ hZ hd
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (ampSignal_zero h ha) ?_
  exact fun s hs A _ E _ => hK h ha s hs A E

end Dwork.FKM
