import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticMajorArcs

namespace KawadaWooley.QuarticRationalMean
noncomputable section
open Finset KawadaGauss
open scoped ComplexConjugate Classical

private theorem char_conj {q : ℕ} [NeZero q] (x : ZMod q) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,← Circle.coe_inv_eq_conj,AddChar.map_neg_eq_inv]

/-- Orthogonality for rational translates with arbitrary bounded complex coefficients. -/
theorem orthogonality_bound {q : ℕ} [NeZero q] {ι : Type*} (s : Finset ι)
    (u : ι → ZMod q) (c : ι → ℂ) (hc : ∀ i ∈ s, ‖c i‖ ≤ 1) :
    (∑ a : ZMod q, ‖∑ i ∈ s, c i * ZMod.stdAddChar (a*u i)‖^2) ≤
      (q:ℝ) * ∑ i ∈ s, ((s.filter fun j => u j=u i).card:ℝ) := by
  let F (a : ZMod q) := ∑ i ∈ s, c i * ZMod.stdAddChar (a*u i)
  have hexp (a : ZMod q) : ((‖F a‖^2:ℝ):ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, (c i*conj (c j))*ZMod.stdAddChar (a*(u i-u j)) := by
    rw [Complex.ofReal_pow,← Complex.mul_conj']
    simp only [F,map_sum,map_mul,char_conj,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul]; ring
  have he : ((∑ a : ZMod q, ‖F a‖^2:ℝ):ℂ) =
      (q:ℂ)*∑ i ∈ s, ∑ j ∈ s.filter (fun j => u j=u i), c i*conj (c j) := by
    rw [Complex.ofReal_sum]
    simp_rw [hexp]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm,mul_sum,sum_filter]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
    simp only [sub_eq_zero,ZMod.card]
    by_cases h : u j=u i
    · simp [h,mul_comm]
    · simp [h,Ne.symm h]
  have hbig := congrArg norm he
  rw [Complex.norm_real,Real.norm_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)),
    norm_mul,Complex.norm_natCast] at hbig
  apply hbig.le.trans
  gcongr
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ s.filter (fun j => u j=u i), (1:ℝ) := by
      apply sum_le_sum
      intro j hj
      rw [norm_mul,Complex.norm_conj]
      simpa using mul_le_mul (hc i hi) (hc j (mem_filter.mp hj).1) (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
    _ = _ := by simp

theorem prime_orthogonality {q : ℕ} [NeZero q] (Q β : ℝ) :
    (∑ a : ZMod q, ‖KawadaQuarticMajorArcs.primeBlock Q ((a.val:ℝ)/q+β)‖^2) ≤
      (q:ℝ) * ∑ p ∈ primeDyadic Q,
        (((primeDyadic Q).filter fun r : ℕ => (r : ZMod q)^4=(p : ZMod q)^4).card:ℝ) := by
  have he (a : ZMod q) (p : ℕ) : oscillation 3 ((a.val:ℝ)/q+β) p =
      oscillation 3 β p * ZMod.stdAddChar (a*(p:ZMod q)^4) := by
    have ha := stdAddChar_eq_phase (q := q) ((a.val:ℤ)*(p:ℤ)^4)
    push_cast at ha
    rw [ZMod.natCast_zmod_val] at ha
    rw [ha]
    unfold oscillation phase
    norm_num only [Nat.reduceAdd]
    push_cast
    rw [← Complex.exp_add]
    congr 1
    ring
  simp_rw [KawadaQuarticMajorArcs.primeBlock_eq_sum,he]
  apply orthogonality_bound (primeDyadic Q) (fun p : ℕ => (p:ZMod q)^4) (fun p : ℕ => oscillation 3 β p)
  intro p _
  exact (show ∀ y : ℝ, ‖phase y‖ = 1 from fun y => by simp [phase,Complex.norm_exp]) _ |>.le

end
end KawadaWooley.QuarticRationalMean
