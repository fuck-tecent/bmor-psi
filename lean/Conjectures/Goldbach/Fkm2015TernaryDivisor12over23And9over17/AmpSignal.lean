import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpSignalScale
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.SignalGram
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpGramDefs
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpWClass

/-! Change of sign in the finite Fourier transform, and the zero-frequency contribution. -/
noncomputable section
namespace Dwork.FKM
open Finset

theorem ampSignal_signed {p : ℕ} [Fact p.Prime] (a : ZMod p) (i : AmpIndex)
    {s : ℤ} (hs : |s| = 1) (w : ℕ) :
    letI : Fact i.1.val.Prime := ⟨i.1.property⟩
    ampSignal a i (s*w) =
      signal (ampU a s i) (i.2.1 : ZMod p) (ampJ p s i) (ampX p s i) w := by
  let : Fact i.1.val.Prime := ⟨i.1.property⟩
  rcases (abs_eq (by norm_num : (0:ℤ) ≤ 1)).mp hs with rfl|rfl
  · simp [ampSignal,signal]
  · have hx : ampX p (-1) i = -ampX p 1 i := by simp [ampX]
    have hu : ampU a (-1) i = -ampU a 1 i := by simp [ampU]
    have hj : ampJ p (-1) i = -ampJ p 1 i := by simp [ampJ]
    simp only [ampSignal,signal,neg_mul,one_mul,Int.cast_neg,Int.cast_natCast,hx,hu,hj,
      mul_neg,neg_neg]
    refine congrArg (fun z : ℂ => _ * z) ?_
    refine Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun r => ?_
    simp [traceRow, neg_mul, mul_neg]

theorem ampSignal_gram (hc : CorrBound) : ∃ G : ℝ, 1 ≤ G ∧
    ∀ {p : ℕ} [Fact p.Prime] {Cs : Finset AmpPrime} {Ls : Finset ℕ}
      {C L M T : ℝ} {D : ℕ} {a : ZMod p},
      AmpRange p Cs Ls C L M T D → a ≠ 0 →
      ∀ s : ℤ, |s| = 1 → ∀ A : ℕ, ∀ b : AmpIndex → ℂ,
      (∀ i ∈ ampSet Cs Ls T D, ‖b i‖ ≤ ampW p M i) →
      (∑ w ∈ Icc 1 A, ‖∑ i ∈ ampSet Cs Ls T D, b i * ampSignal a i (s*w)‖^2) ≤
        ampGram G a s M T Cs Ls D A := by
  obtain ⟨G,hG,hgram⟩ := signal_gram.{0} hc
  refine ⟨G,hG,?_⟩
  intro p hp Cs Ls C L M T D a h ha s hs A b hb
  let : ∀ i : AmpIndex, Fact i.1.val.Prime := fun i => ⟨i.1.property⟩
  have hl : ∀ i ∈ ampSet Cs Ls T D, (i.2.1 : ZMod p) ≠ 0 :=
    fun _ hi => h.l_ne_p (mem_product.mp (mem_sigma.mp hi).2).1
  simp_rw [ampSignal_signed a _ hs]
  exact hgram (ampSet Cs Ls T D) (c := fun i => i.1.val) (ampU a s)
    (fun i => (i.2.1 : ZMod p)) (ampJ p s) (ampX p s) A b (ampW p M)
    (fun _ hi => h.ampU_ne ha hs hi) hl hb

theorem ampSignal_zero {p : ℕ} [Fact p.Prime] {Cs : Finset AmpPrime} {Ls : Finset ℕ}
    {C L M T : ℝ} {D : ℕ} {a : ZMod p}
    (h : AmpRange p Cs Ls C L M T D) (ha : a ≠ 0) :
    (∑ i ∈ ampSet Cs Ls T D, ampW p M i * ‖ampSignal a i 0‖) ≤ ampH p C L T D := by
  have hC := h.hC
  have hL := h.hL
  have hT := h.hT
  have hlog : 0 ≤ Real.log (D:ℝ) := Real.log_nonneg (by exact_mod_cast h.hDp)
  have hsum : (∑ i ∈ ampSet Cs Ls T D, ampW p M i) ≤
      3*C * (2000 * L*T * (p:ℝ)*C * (1+Real.log D)) := by
    rw [ampSet, sum_sigma]
    calc
      _ ≤ ∑ _ ∈ Cs, 2000 * L*T * (p:ℝ)*C * (1+Real.log D) :=
        sum_le_sum fun _ hc => ampW_all h hc
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right h.hCp (by positivity)
  have hzero : ∀ i ∈ ampSet Cs Ls T D, ‖ampSignal a i 0‖ ≤ 8 * Real.sqrt (p:ℝ) := by
    intro i hi
    let : Fact i.1.val.Prime := ⟨i.1.property⟩
    have hs : |(1:ℤ)| = 1 := abs_one
    have hz := ampSignal_signed a i hs 0
    rw [Nat.cast_zero,mul_zero] at hz
    rw [hz]
    exact norm_signal_zero (h.ampU_ne ha hs hi)
      (h.l_ne_p (mem_product.mp (mem_sigma.mp hi).2).1) _
  calc
    _ ≤ (∑ i ∈ ampSet Cs Ls T D, ampW p M i) * (8 * Real.sqrt p) := by
      rw [sum_mul]
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hzero i hi) (norm_nonneg _)
    _ ≤ 3*C * (2000 * L*T * (p:ℝ)*C * (1+Real.log D)) * (8 * Real.sqrt p) :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = 48000 * Real.sqrt p * C * L * T * p * C * (1 + Real.log D) := by ring
    _ ≤ _ := by unfold ampH; gcongr; norm_num

end Dwork.FKM
