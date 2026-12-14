import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS1Bad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispZeroThree

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

lemma s1_card_short {I : Finset ℕ} {N : ℕ} (hI : I ⊆ Ioc N (2*N)) :
    (I.card : ℝ) ≤ N := by
  exact_mod_cast (card_le_card hI).trans
    (show (Ioc N (2*N)).card ≤ N by rw [Nat.card_Ioc]; omega)

private lemma card_residue_slice {I : Finset ℕ} {U q : ℕ}
    (hI : ∀ n ∈ I, n ≤ U) (i : ℕ) :
    (I.filter (fun j => i ≡ j [MOD q])).card ≤ U/q+1 := by
  rw [← card_range (U/q+1)]
  refine card_le_card_of_injOn (fun j => j/q) ?_ ?_
  · intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hI j (mem_filter.mp hj).1)))
  · intro j hj k hk he
    have hd : j % q = k % q := ((mem_filter.mp hj).2.symm.trans (mem_filter.mp hk).2)
    have h₁ := Nat.mod_add_div j q
    have h₂ := Nat.mod_add_div k q
    change j/q = k/q at he
    rw [he, hd] at h₁
    exact h₁.symm.trans h₂

private lemma classPartial_square_le {q : ℕ} [NeZero q] (I : Finset ℕ) (L : ℕ) :
    (∑ b : ZMod q, ‖classPartial I (· ≤ L) b‖^2) ≤
      ∑ b : ZMod q, ‖classPartial I (fun _ => True) b‖^2 := by
  have hp (P : ℕ → Prop) : (∑ b : ZMod q, ‖classPartial I P b‖^2) =
      (∑ b : ZMod q, classPartial I P b * conj (classPartial I P b)).re := by
    simp only [Complex.re_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hp, hp, classPartial_pair, classPartial_pair]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.re_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro χ _
  by_cases hχ : χ.conductor ≤ L
  · simp [hχ]
  · simp only [hχ, ite_false, map_zero, zero_mul, Complex.zero_re, ite_true]
    simp only [Complex.zero_im, mul_zero, sub_zero]
    rw [← Complex.mul_re, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _

/-- The low-conductor energy is bounded by the count of short pairs in the same residue class. -/
lemma norm_s1Energy_le {I : Finset ℕ} {N q L : ℕ}
    (hI : I ⊆ Ioc N (2*N)) (hq : 0 < q) (hqN : q ≤ N)
    (hu : ∀ n ∈ I, Nat.Coprime n q) :
    ‖s1Energy I L q‖ ≤ 3*(N:ℝ)^2/q := by
  let : NeZero q := ⟨hq.ne'⟩
  have he (P : ℕ → Prop) :
      (∑ b : ZMod q, classPartial I P b * conj (classPartial I P b)) =
      ((∑ b : ZMod q, ‖classPartial I P b‖^2 : ℝ) : ℂ) := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hn (P : ℕ → Prop) :
      ‖∑ b : ZMod q, classPartial I P b * conj (classPartial I P b)‖ =
        ∑ b : ZMod q, ‖classPartial I P b‖^2 := by
    rw [he, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [s1Energy_eq, hn]
  refine (classPartial_square_le I L).trans ?_
  rw [← hn]
  simp_rw [classPartial_true I hu]
  rw [classCount_pair]
  refine (norm_sum_le _ _).trans ?_
  have hc (i : ℕ) : ‖∑ j ∈ I, if i ≡ j [MOD q] then (1 : ℂ) else 0‖ ≤
      2*(N:ℝ)/q+1 := by
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast]
    have h := Nat.cast_le (α := ℝ) |>.mpr
      (card_residue_slice (q := q) (fun n hn => (mem_Ioc.mp (hI hn)).2) i)
    push_cast at h
    have hnq : (((2*N)/q : ℕ):ℝ) ≤ (((2*N):ℕ):ℝ)/q := Nat.cast_div_le
    push_cast at hnq
    exact h.trans (by linarith)
  have hsum := sum_le_sum fun i (_hi : i ∈ I) => hc i
  simp only [sum_const, nsmul_eq_mul] at hsum
  refine hsum.trans ((mul_le_mul_of_nonneg_right (s1_card_short hI) (by positivity)).trans ?_)
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hqN' : (q:ℝ) ≤ N := by exact_mod_cast hqN
  apply (le_div_iff₀ hq0).mpr
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hqN' (Nat.cast_nonneg (α := ℝ) N)]

lemma s1_qWindow_card (Q : ℕ) : ((ETwo.qWindow Q).card : ℝ) ≤ 3*Q := by
  exact_mod_cast (card_filter_le _ _).trans
    (show (Icc 1 (3*Q)).card ≤ 3*Q by rw [Nat.card_Icc]; omega)

lemma s1Energy_div_sum_le (I : Finset ℕ) (N Q L : ℕ) (hQ : 0 < Q)
    (hI : I ⊆ Ioc N (2*N)) (hQN : 3*Q ≤ N)
    (hu : ∀ q ∈ ETwo.qWindow Q, ∀ n ∈ I, Nat.Coprime n q) :
    (∑ q ∈ ETwo.qWindow Q, ‖s1Energy I L q‖ / (q:ℝ)) ≤ 36*(N:ℝ)^2/Q := by
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  calc
    _ ≤ ∑ q ∈ ETwo.qWindow Q, 12*(N:ℝ)^2/(Q:ℝ)^2 := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hq', hmin, _⟩ := mem_filter.mp hq
      have hq0 := (mem_Icc.mp hq').1
      have hq0' : (0:ℝ) < q := by exact_mod_cast hq0
      have hmin' : (Q:ℝ) ≤ 2*q := by exact_mod_cast hmin
      have hi : (1:ℝ)/q ≤ 2/Q := by
        rw [div_le_div_iff₀ hq0' hQ', one_mul]
        exact hmin'
      calc
        _ ≤ (3*(N:ℝ)^2/q)/q := div_le_div_of_nonneg_right
          (norm_s1Energy_le hI hq0 ((mem_Icc.mp hq').2.trans hQN) (hu q hq)) hq0'.le
        _ = 3*(N:ℝ)^2*(1/q)^2 := by ring
        _ ≤ 3*(N:ℝ)^2*(2/Q)^2 := by gcongr
        _ = _ := by ring
    _ = ((ETwo.qWindow Q).card:ℝ) * (12*(N:ℝ)^2/(Q:ℝ)^2) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (3*(Q:ℝ)) * (12*(N:ℝ)^2/(Q:ℝ)^2) :=
      mul_le_mul_of_nonneg_right (s1_qWindow_card Q) (by positivity)
    _ = _ := by field_simp; ring

end TwinSwitch.Disp
