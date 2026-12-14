import Conjectures.Goldbach.Anon16Fermat5p7.Part031
import Mathlib.RingTheory.Polynomial.Resultant.Basic

noncomputable section
namespace Fermat57.Dyadic
open Polynomial IntermediateField
local instance twoP : Fact (Nat.Prime 2) := ⟨by decide⟩

section Norm
variable {L : Type*} [NormedField L] [IsUltrametricDist L]

theorem near_mul {a b : L} (ha : ‖a-1‖ ≤ 1/2) (hb : ‖b-1‖ ≤ 1/2) :
    ‖a*b-1‖ ≤ 1/2 := by
  have hb' : ‖b‖ ≤ 1 := by
    have hv := IsUltrametricDist.norm_add_le_max (b-1) 1
    rw [sub_add_cancel,norm_one] at hv
    exact hv.trans (max_le (by linarith) le_rfl)
  rw [show a*b-1=(a-1)*b+(b-1) by ring]
  exact small_add (small_mul ha hb') hb

theorem near_prod (s : Multiset L) (f g : L → L)
    (h : ∀ x ∈ s, g x ≠ 0 ∧ ‖f x/(g x)^2-1‖ ≤ 1/2) :
    (s.map g).prod ≠ 0 ∧ ‖(s.map f).prod/(s.map g).prod^2-1‖ ≤ 1/2 := by
  induction s using Multiset.induction_on with
  | empty => norm_num
  | @cons a s ih =>
      have ha := h a (Multiset.mem_cons_self _ _)
      have hp := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
      rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,
        mul_pow,← div_mul_div_comm]
      exact ⟨mul_ne_zero ha.1 hp.1,near_mul ha.2 hp.2⟩

theorem Near.mul [NormedAlgebra ℚ_[2] L] {H : IntermediateField ℚ_[2] L}
    {u v : L} (hu : Near H u) (hv : Near H v) : Near H (u*v) := by
  obtain ⟨a,ha,h1,h2⟩ := hu
  obtain ⟨b,hb,h3,h4⟩ := hv
  refine ⟨a*b,mul_mem ha hb,mul_ne_zero h1 h3,?_⟩
  rw [mul_pow,←div_mul_div_comm]
  exact near_mul h2 h4

end Norm

section Product
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {A B : K[X]}

theorem prod_eval_mem (H : IntermediateField K L)
    (hm : A.Monic) (hs : (A.map (algebraMap K L)).Splits)
    (G : Polynomial ↥H) :
    ((A.map (algebraMap K L)).roots.map (fun x => eval x (G.map H.val.toRingHom))).prod ∈ H := by
  let j := H.val.toRingHom
  let P := A.map (algebraMap K H)
  have he : P.map j = A.map (algebraMap K L) := by
    rw [show P = A.map (algebraMap K H) by rfl,Polynomial.map_map]
    rfl
  have eq := resultant_map_map P G P.natDegree G.natDegree j
  rw [← natDegree_map_eq_of_injective j.injective P, he,
    resultant_eq_prod_eval _ _ _ natDegree_map_le hs, (hm.map _).leadingCoeff,one_pow,one_mul] at eq
  change ((A.map (algebraMap K L)).roots.map (fun x => eval x (G.map j))).prod ∈ H
  rw [eq]
  exact (P.resultant G _ _).property

theorem prod_eval_add (hm : A.Monic) (hs : (A.map (algebraMap K L)).Splits)
    (r : L) :
    ((A.map (algebraMap K L)).roots.map (fun x => x-r)).prod =
      (-1:L)^A.natDegree * aeval r A := by
  have eq := resultant_X_sub_C_right (A.map (algebraMap K L))
    (A.map (algebraMap K L)).natDegree r le_rfl
  rw [resultant_eq_prod_eval _ _ _ (natDegree_X_sub_C_le _) hs,
    (hm.map _).leadingCoeff,one_pow,one_mul,natDegree_map_eq_of_injective
      (algebraMap K L).injective,eval_map_algebraMap] at eq
  simpa only [eval_sub,eval_X,eval_C] using eq

def witness (B : K[X]) (r x : L) := (aeval x B + r⁻¹*x^3)/x^3

theorem witness_mem (hm : A.Monic) (hs : (A.map (algebraMap K L)).Splits)
    (B : K[X]) (r : L) :
    ((A.map (algebraMap K L)).roots.map (witness B r)).prod ∈ K⟮r⟯ := by
  let H := K⟮r⟯
  let c : H := ⟨r,mem_adjoin_simple_self _ _⟩
  unfold witness
  rw [Multiset.prod_map_div]
  apply div_mem
  · have hn := prod_eval_mem H hm hs (B.map (algebraMap K H) + C (c⁻¹) * X^3)
    have he : H.val.toRingHom.comp (algebraMap K H) = algebraMap K L := rfl
    simp only [Polynomial.map_add, Polynomial.map_map, he, Polynomial.map_mul, map_C, map_inv₀, Polynomial.map_pow,
      map_X,eval_add,eval_mul,eval_map_algebraMap,eval_C,eval_pow,eval_X] at hn
    exact hn
  · have hd := prod_eval_mem H hm hs (X^3)
    simpa only [Polynomial.map_pow,map_X,eval_pow,eval_X] using hd

end Product

end Fermat57.Dyadic
