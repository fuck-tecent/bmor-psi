import Conjectures.TriangleLogSaving.X10.InterpX

noncomputable section
namespace X10
open Finset Polynomial Intp
open scoped Classical

lemma trunc_interp (q t : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ q)
    (ht : 1 ≤ t) (htq : t ≤ q)
    (x G h B : ℝ) (hh : 0≤h) (hg : 0<G) (hle : h≤G) (hB : 0 ≤ B)
    (hb : ∀ i : ℕ, i ≤ q → |p.eval (x+(i:ℝ)*G)| ≤ B ∧ |p.eval (x-(i:ℝ)*G)| ≤ B) :
    ∃ a : ℝ[X], a.natDegree < t ∧ ∀ i : ℕ, i ≤ t →
      |p.eval (x+(i:ℝ)*h)-a.eval (i:ℝ)| ≤ 2*(2*(q:ℝ)+1)*(48*(h/G))^t*B := by
  let r := p.comp (C x + C G * X)
  let b := ∑ n ∈ r.support.filter (· < t), C (r.coeff n) * X ^ n
  have hb' : b.natDegree ≤ t-1 :=
    natDegree_sum_le_of_forall_le _ _ (fun n hn =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt (mem_filter.mp hn).2))
  let a := b.comp (C 0 + C (h/G)*X)
  refine ⟨a,lt_of_le_of_lt ((shift_deg _ _).trans hb') (by omega),?_⟩
  intro i hi
  have hm : mass t r ≤ 2*(2*(q:ℝ)+1)*48^t*B := centered q t p hp ht htq x G B hB hb
  have ha : 0 ≤ h/G := by positivity
  have hz : |(h/G)*(i:ℝ)| ≤ (t:ℝ)*(h/G) := by
    rw [abs_of_nonneg (by positivity),mul_comm]
    gcongr
  have he := mass_tail r t (by positivity) ha ((div_le_one hg).mpr hle) hz
  have hr : r.eval (h/G*i) = p.eval (x+(i:ℝ)*h) := by
    unfold r
    rw [eval_comp,eval_add,eval_C,eval_mul,eval_C,eval_X,
      show x+G*(h/G*(i:ℝ)) = x+(i:ℝ)*h by field_simp]
  have hb'' : a.eval (i:ℝ) =
      ∑ n ∈ r.support.filter (· < t), r.coeff n * (h/G*(i:ℝ))^n := by
    unfold a b
    simp only [eval_comp,eval_add,eval_C,eval_mul,eval_X,zero_add,eval_finsetSum,eval_pow]
  rw [hr,← hb''] at he
  exact (he.trans (mul_le_mul_of_nonneg_left hm (by positivity))).trans_eq (by
    rw [mul_pow];ring)

end X10
end
