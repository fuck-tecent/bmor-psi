import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispConductors
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS2Defs
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispSmall
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispZeroThree

open Finset BigOperators SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

noncomputable section

/-- Complex sesquilinear form with the two smooth majorants used in Cauchy–Schwarz. -/
def smoothPair (Q M : ℕ) (F G : ℕ → ℕ → ℂ) : ℂ :=
  ∑ q ∈ ETwo.qWindow Q, bumpC ((q : ℝ)/Q) *
    ∑ m ∈ Icc 1 (3*M), bumpC ((m : ℝ)/M) * (F q m * conj (G q m))

lemma re_smoothPair (Q M : ℕ) (F G : ℕ → ℕ → ℂ) :
    (smoothPair Q M F G).re = ∑ q ∈ ETwo.qWindow Q, bumpFun ((q : ℝ)/Q) *
      ∑ m ∈ Icc 1 (3*M), bumpFun ((m : ℝ)/M) * (F q m * conj (G q m)).re := by
  simp [smoothPair, bumpC, Complex.mul_re, Complex.re_sum]

lemma re_smoothPair_swap (Q M : ℕ) (F G : ℕ → ℕ → ℂ) :
    (smoothPair Q M F G).re = (smoothPair Q M G F).re := by
  rw [re_smoothPair, re_smoothPair]
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma re_smoothPair_sq (Q M : ℕ) (F : ℕ → ℕ → ℂ) :
    (smoothPair Q M F F).re = ∑ q ∈ ETwo.qWindow Q, bumpFun ((q : ℝ)/Q) *
      ∑ m ∈ Icc 1 (3*M), bumpFun ((m : ℝ)/M) * ‖F q m‖^2 := by
  simp only [re_smoothPair, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma re_smoothPair_sub_sq (Q M : ℕ) (F G : ℕ → ℕ → ℂ) :
    (∑ q ∈ ETwo.qWindow Q, bumpFun ((q : ℝ)/Q) *
      ∑ m ∈ Icc 1 (3*M), bumpFun ((m : ℝ)/M) * ‖F q m-G q m‖^2) =
      (smoothPair Q M G G - 2*smoothPair Q M F G + smoothPair Q M F F).re := by
  have hh := norm_sub_sq_sum (ETwo.qWindow Q) (Icc 1 (3*M))
    (fun q m => bumpFun ((q : ℝ)/Q) * bumpFun ((m : ℝ)/M)) F G
  have htwo (z : ℂ) : (2*z).re = 2*z.re := by simp [Complex.mul_re]
  simp only [Complex.add_re, Complex.sub_re, htwo, re_smoothPair_sq, re_smoothPair]
  simpa only [Finset.mul_sum, mul_assoc] using hh

/-- Difference from a common complex main term controls the real dispersion expression. -/
lemma re_linear_le_errors (S₁ S₂ S₃ Z₁ Z₂ Z₃ : ℂ) :
    (S₁ - 2*S₂ + S₃).re ≤ ‖Z₁ - 2*Z₂ + Z₃‖ + ‖S₁-Z₁‖ + 2*‖S₂-Z₂‖ + ‖S₃-Z₃‖ := by
  calc _ ≤ ‖S₁-2*S₂+S₃‖ := Complex.re_le_norm _
    _ = ‖(Z₁-2*Z₂+Z₃) + (S₁-Z₁) + (-(2*(S₂-Z₂))) + (S₃-Z₃)‖ := by congr 1; ring
    _ ≤ _ := by
      have h₁ := norm_add_le (Z₁-2*Z₂+Z₃) (S₁-Z₁)
      have h₂ := norm_add_le ((Z₁-2*Z₂+Z₃)+(S₁-Z₁)) (-(2*(S₂-Z₂)))
      have h₃ := norm_add_le ((Z₁-2*Z₂+Z₃)+(S₁-Z₁)+(-(2*(S₂-Z₂)))) (S₃-Z₃)
      have hn : ‖(2 : ℂ)‖ = 2 := by norm_num
      simp only [norm_neg, norm_mul, hn] at h₂ h₃ ⊢
      linarith

/-- One odd dyadic block of the high-conductor discrepancy. -/
def highBlock (I J T : Finset ℕ) (α β : ℕ → ℂ) (Q L : ℕ) : ℂ :=
  ∑ q ∈ (Icc Q (2*Q)).filter Odd, α q * ∑ t ∈ T, β t * highRect I J (q*t) L

lemma highBlock_cs (I J T : Finset ℕ) (α β : ℕ → ℂ) {Q M L : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hL : 1 ≤ L)
    (hT : ∀ t ∈ T, 0 < t ∧ Odd t) (hJ : J ⊆ Icc M (2*M)) :
    let F := fun q m => ∑ t ∈ T, β t * countRow I (q*t) m
    let G := fun q m => ∑ t ∈ T, β t * dispLow I L (q*t) m
    ‖highBlock I J T α β Q L‖^2 ≤
      (2*(M : ℝ)*(∑ q ∈ (Icc Q (2*Q)).filter Odd, ‖α q‖^2)) *
        (smoothPair Q M G G - 2*smoothPair Q M F G + smoothPair Q M F F).re := by
  classical
  intro F G
  let Qs := (Icc Q (2*Q)).filter Odd
  have hQsub : Qs ⊆ ETwo.qWindow Q := by
    intro q hq
    obtain ⟨hqi,hqo⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq₁,hq₂⟩ := Finset.mem_Icc.mp hqi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega,hqo⟩
  have hJsub : J ⊆ Icc 1 (3*M) := by
    intro m hm
    have hx := Finset.mem_Icc.mp (hJ hm)
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hQone (q : ℕ) (hq : q ∈ Qs) : 1 ≤ bumpFun ((q : ℝ)/Q) := by
    obtain ⟨hq₁,hq₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    have h1 : (1 : ℝ) ≤ (q : ℝ)/Q := (le_div_iff₀ (by positivity : 0 < (Q : ℝ))).mpr
      (by rw [one_mul]; exact_mod_cast hq₁)
    have h2 : (q : ℝ)/Q ≤ 2 := (div_le_iff₀ (by positivity : 0 < (Q : ℝ))).mpr (by exact_mod_cast hq₂)
    rw [bumpFun_eq_one h1 h2]
  have hJone (m : ℕ) (hm : m ∈ J) : 1 ≤ bumpFun ((m : ℝ)/M) := by
    obtain ⟨hm₁,hm₂⟩ := Finset.mem_Icc.mp (hJ hm)
    have h1 : (1 : ℝ) ≤ (m : ℝ)/M := (le_div_iff₀ (by positivity : 0 < (M : ℝ))).mpr
      (by rw [one_mul]; exact_mod_cast hm₁)
    have h2 : (m : ℝ)/M ≤ 2 := (div_le_iff₀ (by positivity : 0 < (M : ℝ))).mpr (by exact_mod_cast hm₂)
    rw [bumpFun_eq_one h1 h2]
  have hreorder : highBlock I J T α β Q L = ∑ q ∈ Qs, α q * ∑ m ∈ J, (F q m-G q m) := by
    unfold highBlock
    apply Finset.sum_congr rfl
    intro q hq
    congr 1
    have hqpos : 0 < q := hQ.trans_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hqOdd := (Finset.mem_filter.mp hq).2
    simp only [F, G, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    rw [← Finset.mul_sum]
    have hdt0 := Nat.mul_pos hqpos (hT t ht).1
    let : NeZero (q*t) := ⟨hdt0.ne'⟩
    rw [highRect_eq I J _ _ (hqOdd.mul (hT t ht).2) hL]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    rw [dispLow_eq, ← highRow, highRow_eq_charRow I (hqOdd.mul (hT t ht).2)]
  rw [hreorder]
  have hh := weighted_rectangle_sq_le Qs J (ETwo.qWindow Q) (Icc 1 (3*M)) hQsub hJsub
    α (fun q m => F q m-G q m) (fun q => bumpFun ((q : ℝ)/Q)) (fun m => bumpFun ((m : ℝ)/M))
    (fun _ _ => bumpFun_nonneg _) (fun _ _ => bumpFun_nonneg _) hQone hJone
  refine hh.trans ?_
  rw [re_smoothPair_sub_sq Q M F G]
  apply mul_le_mul_of_nonneg_right
  · have hjc : (J.card : ℝ) ≤ 2*M := by
      exact_mod_cast ((Finset.card_le_card hJ).trans (by simp [Nat.card_Icc]; omega : (Icc M (2*M)).card ≤ 2*M))
    exact mul_le_mul_of_nonneg_right hjc (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · rw [← re_smoothPair_sub_sq Q M F G]
    exact Finset.sum_nonneg fun q _ => mul_nonneg (bumpFun_nonneg _)
      (Finset.sum_nonneg fun m _ => mul_nonneg (bumpFun_nonneg _) (sq_nonneg _))

end
end TwinSwitch.Disp
