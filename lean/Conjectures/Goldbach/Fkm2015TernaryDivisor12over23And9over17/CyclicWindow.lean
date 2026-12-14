import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.OuterDefs

/-!
Cyclic smoothing of hard intervals by independent short shifts.
The transform used here, as in Dwork.Tau.TauFourier, is unnormalized.
-/

noncomputable section
open Finset Dwork.Tau

namespace Dwork.FKM

variable {q : ℕ} [NeZero q]

theorem smoothCoef_raw (t : ZMod q) (L : ℕ) (hL : L ≤ q) (r : ZMod q) :
    smoothCoef (arc t L) r = phase (-t * r) * coef (range L) r := by
  simp only [smoothCoef, arc, apply_ite Complex.ofReal, Complex.ofReal_one,
    Complex.ofReal_zero, ite_mul, one_mul, zero_mul, coef]
  rw [← sum_filter, mul_sum]
  refine sum_nbij' (fun x : ZMod q => (x - t).val) (fun j : ℕ => t + j) ?_ ?_ ?_ ?_ ?_
  · exact fun _ hx => mem_range.mpr (mem_filter.mp hx).2
  · intro j hj
    simp [ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hL), mem_range.mp hj]
  · intro x _
    simp
  · intro j hj
    simp [ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hL)]
  · intro x _
    rw [ZMod.natCast_zmod_val, ← phase_add]
    congr 1
    ring

theorem smoothCoef_avg (f : ZMod q → ℝ) (B : ℕ) (r : ZMod q) :
    smoothCoef (shiftAvg B f) r = smoothCoef f r * (coef (range B) r / (B : ℂ)) := by
  simp only [smoothCoef, shiftAvg, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast, div_mul_eq_mul_div, sum_mul, coef]
  rw [← sum_mul (s := univ) (a := (_ / (B : ℂ))), ← sum_div, ← mul_div_assoc, sum_comm, mul_sum]
  refine congrArg (· / (B : ℂ)) (sum_congr rfl fun j _ => ?_)
  rw [sum_mul]
  refine Fintype.sum_equiv (Equiv.subRight (j : ZMod q)) _ _ (fun x => ?_)
  simp only [Equiv.subRight_apply, mul_assoc, ← phase_add]
  congr 2
  ring

omit [NeZero q] in
theorem smoothArc_succ (t : ZMod q) (L J B : ℕ) :
    smoothArc t L (J + 1) B = shiftAvg B (smoothArc t L J B) :=
  Function.iterate_succ_apply' _ _ _

theorem smoothCoef_arc (t : ZMod q) (L J B : ℕ) (hL : L ≤ q) (r : ZMod q) :
    smoothCoef (smoothArc t L J B) r =
      phase (-t * r) * coef (range L) r * (coef (range B) r / (B : ℂ)) ^ J := by
  induction J with
  | zero => rw [pow_zero, mul_one]; exact smoothCoef_raw t L hL r
  | succ J ih => rw [smoothArc_succ, smoothCoef_avg, ih, pow_succ, mul_assoc]

theorem sum_smoothArc (t : ZMod q) (L J B : ℕ) (hL : L ≤ q) (hB : 0 < B) :
    ∑ x, smoothArc t L J B x = (L : ℝ) := by
  apply Complex.ofReal_injective
  have hB' : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  simpa [smoothCoef, coef, hB'] using smoothCoef_arc t L J B hL 0

omit [NeZero q] in
theorem smoothArc_nonneg (t : ZMod q) (L J B : ℕ) (x : ZMod q) :
    0 ≤ smoothArc t L J B x := by
  induction J generalizing x with
  | zero =>
    change 0 ≤ arc t L x
    unfold arc
    split <;> norm_num
  | succ J ih =>
    rw [smoothArc_succ, shiftAvg]
    exact div_nonneg (sum_nonneg fun _ _ => ih _) (Nat.cast_nonneg _)

omit [NeZero q] in
theorem smoothArc_le_one (t : ZMod q) (L J B : ℕ) (x : ZMod q) :
    smoothArc t L J B x ≤ 1 := by
  induction J generalizing x with
  | zero =>
    change arc t L x ≤ 1
    unfold arc
    split <;> norm_num
  | succ J ih =>
    rw [smoothArc_succ, shiftAvg]
    rcases B.eq_zero_or_pos with rfl | hB
    · simp
    rw [div_le_iff₀ (by positivity : 0 < (B : ℝ))]
    calc
      _ ≤ ∑ _j ∈ range B, (1 : ℝ) := sum_le_sum fun j _ => ih (x - j)
      _ = _ := by simp

theorem smoothArc_support {t : ZMod q} {L J B : ℕ} {x : ZMod q}
    (hx : smoothArc t L J B x ≠ 0) :
    ∃ j : ℕ, j < L + J * B ∧ x = t + j := by
  induction J generalizing x with
  | zero =>
    change arc t L x ≠ 0 at hx
    simp [arc] at hx
    exact ⟨(x - t).val, by simpa using hx, by simp⟩
  | succ J ih =>
    rw [smoothArc_succ, shiftAvg] at hx
    obtain ⟨j, hj, hj'⟩ := exists_ne_zero_of_sum_ne_zero ((div_ne_zero_iff.mp hx).1)
    obtain ⟨i, hi, he⟩ := ih hj'
    refine ⟨i + j, ?_, ?_⟩
    · have := mem_range.mp hj
      rw [Nat.succ_mul]
      omega
    · rw [Nat.cast_add, ← add_assoc, ← he, sub_add_cancel]


namespace IsWindow

variable {X U : ℕ} {f : ZMod q → ℝ}

omit [NeZero q] in
theorem nonneg (h : IsWindow X U f) (x : ZMod q) : 0 ≤ f x := by
  obtain ⟨i,L,_,_,hdef⟩ := h
  rw [hdef]
  exact smoothArc_nonneg _ _ _ _ _

omit [NeZero q] in
theorem le_one (h : IsWindow X U f) (x : ZMod q) : f x ≤ 1 := by
  obtain ⟨i,L,_,_,hdef⟩ := h
  rw [hdef]
  exact smoothArc_le_one _ _ _ _ _

theorem support (h : IsWindow X U f) (hU : 1000 * width X U ≤ U)
    {x : ZMod q} (hx : f x ≠ 0) :
    ∃ i : ℤ, |i| ≤ 5 * (U : ℤ) ∧ x = (i : ZMod q) := by
  obtain ⟨i,L,hi,hl,hdef⟩ := h
  rw [hdef] at hx
  obtain ⟨j, hj, he⟩ := smoothArc_support hx
  refine ⟨i + j, ?_, ?_⟩
  · rw [abs_le] at hi ⊢
    omega
  · simpa only [Int.cast_add, Int.cast_natCast] using he

private lemma norm_coef (r : ZMod q) (L : ℕ) : ‖coef (range L) r‖ ≤ (L : ℝ) := by
  unfold coef
  exact (norm_sum_le _ _).trans (by simp)

theorem norm_coef_le (h : IsWindow X U f) (hU : 2 * U ≤ q) (r : ZMod q) :
    ‖smoothCoef f r‖ ≤ 2 * (U : ℝ) := by
  obtain ⟨i,L,_,hL,hdef⟩ := h
  rw [hdef]
  rw [smoothCoef_arc _ _ _ _ (hL.trans hU), norm_mul, norm_mul, norm_phase, one_mul,
    norm_pow, norm_div, Complex.norm_natCast]
  have hb : ‖coef (range (width X U)) r‖ / (width X U : ℝ) ≤ 1 := by
    rcases (width X U).eq_zero_or_pos with hz | hz
    · simp [hz]
    exact (div_le_iff₀ (by positivity : 0 < (width X U : ℝ))).mpr
      (by simpa only [one_mul] using norm_coef r (width X U))
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity) hb)).trans
    ((norm_coef r L).trans (by exact_mod_cast hL))

end IsWindow
end Dwork.FKM
