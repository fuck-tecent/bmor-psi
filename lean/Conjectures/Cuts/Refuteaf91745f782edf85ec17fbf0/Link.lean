import Conjectures.Cuts.Refuteaf91745f782edf85ec17fbf0.Found
namespace ATB
open Matematyka.MalkounCounterexample Matematyka.AtiyahSutcliffe
open MvPolynomial
noncomputable section
abbrev Space := EuclideanSpace ℝ (Fin 3)
def mirror (x : Fin 3 → ℝ) : Space :=
  WithLp.toLp 2 (fun k => if k = 1 then -x k else x k)
lemma mirror_inj : Function.Injective mirror := by
  intro x y e
  funext k
  have ee := congrArg (fun p : Space => p k) e
  by_cases hk : k = 1 <;> simpa [mirror,hk] using ee

def form (v : Space) : MvPolynomial (Fin 2) ℂ :=
  let q := ‖v‖-v 2
  let t : ℂ × ℂ := if q = 0 then (1,0) else (((v 0 : ℂ) + v 1 * Complex.I)/q,1)
  C t.1 * X 0 - C t.2 * X 1

lemma coord (a b : Fin 3 → ℝ) (hne : a ≠ b) :
    ∃ c : ℂ, c ≠ 0 ∧ form (mirror b - mirror a) =
      C c * (C (canonicalSpinor (unitDir a b) 0) * X 0 -
        C (canonicalSpinor (unitDir a b) 1) * X 1) := by
  let r := euclidNorm (fun k => b k - a k)
  let v := unitDir a b
  have hr : 0 < r := euclidNorm_pos_of_ne hne
  have hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := unitDir_norm_sq hne
  have hn : ‖mirror b - mirror a‖ = r := by
    rw [EuclideanSpace.norm_eq]
    simp [mirror,Fin.sum_univ_succ,r,euclidNorm,Real.norm_eq_abs,sq_abs]
    congr 1
    ring
  have h0 : (mirror b - mirror a) 0 = b 0 - a 0 := by simp [mirror]
  have h1 : (mirror b - mirror a) 1 = -(b 1 - a 1) := by simp [mirror] <;> ring
  have h2 : (mirror b - mirror a) 2 = b 2 - a 2 := by simp [mirror]
  let t : ℂ × ℂ := if r-(b 2-a 2) = 0 then (1,0)
    else ((((b 0-a 0 : ℝ) : ℂ) + ((-(b 1-a 1) : ℝ) : ℂ)*Complex.I)/((r-(b 2-a 2) : ℝ) : ℂ),1)
  have eq : form (mirror b - mirror a) = C t.1 * X 0 - C t.2 * X 1 := by
    unfold form
    simp only [hn,h0,h1,h2,t]
  have ht : ∃ d : ℂ, d ≠ 0 ∧ t.1 = d * canonicalSpinor v 0 ∧
      t.2 = d * canonicalSpinor v 1 := by
    by_cases hq : r-(b 2-a 2) = 0
    · have e : v 2 = 1 := div_eq_of_eq_mul hr.ne' (by rw [one_mul]; exact (sub_eq_zero.mp hq).symm)
      have x : v 0 = 0 := by nlinarith [sq_nonneg (v 1)]
      have y : v 1 = 0 := by nlinarith [sq_nonneg (v 0)]
      obtain ⟨c,hc,ec⟩ := mulVec_eq_self_collinear hv
        (Or.inl (show unnormPos v 0 ≠ 0 by simp [unnormPos,e])) (pauliDot_unnormPos hv)
      refine ⟨c/2,by exact div_ne_zero hc (by norm_num),?_,?_⟩
      · rw [div_mul_eq_mul_div,← ec 0]
        norm_num [t,hq,unnormPos,e]
      · rw [div_mul_eq_mul_div,← ec 1]
        simp [t,hq,unnormPos,x,y]
    · have e : 1 - v 2 ≠ 0 := by
        change 1 - (b 2-a 2)/r ≠ 0
        intro he
        apply hq
        rw [sub_eq_zero, eq_div_iff hr.ne', one_mul] at he
        exact sub_eq_zero.mpr he
      have ne : unnormNeg v 1 ≠ 0 := by
        change ((1 - v 2 : ℝ) : ℂ) ≠ 0
        exact_mod_cast e
      obtain ⟨c,hc,ec⟩ := mulVec_eq_self_collinear hv (Or.inr ne) (pauliDot_unnormNeg hv)
      refine ⟨c / unnormNeg v 1,div_ne_zero hc ne,?_,?_⟩
      · rw [div_mul_eq_mul_div,← ec 0]
        simp only [t,ite_eq_right hq]
        have hc0 : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
        have hc1 : (r:ℂ) - ((b 2:ℂ)-a 2) ≠ 0 := by exact_mod_cast hq
        apply (eq_div_iff ne).mpr
        simp only [unnormNeg, v, unitDir,show euclidNorm (fun j => b j-a j) = r from rfl,
          ite_true,show (1 : Fin 2) ≠ 0 by decide,ite_false]
        push_cast
        field_simp
        ring
      · rw [div_mul_eq_mul_div,← ec 1,div_self ne]
        simp [t,hq]
  obtain ⟨c,hc,e0,e1⟩ := ht
  refine ⟨c,hc,?_⟩
  simp only [eq,e0,e1,map_mul,mul_sub,mul_assoc,v]
end
end ATB
