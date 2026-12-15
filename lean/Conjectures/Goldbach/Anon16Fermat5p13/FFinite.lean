import Conjectures.Goldbach.Anon16Fermat5p13.FMatch
import Conjectures.Goldbach.Anon16Fermat5p13.A111

noncomputable section
namespace F513Half.COverlap
open Polynomial GoodTwo CLocalTwo F513Profile
open LocalTwo (B down)
local instance : CharZero B := baseZero

private theorem linear_at_one {a : K[X]} (ha : a.natDegree=1) (he : a.eval 1 = 0) :
    a=X-1 := by
  have hn := ne_zero_of_natDegree_gt (show 0 < a.natDegree by omega)
  have hu : a.leadingCoeff = 1 := (by decide : ∀ t : K, t≠0 → t=1) _ (leadingCoeff_ne_zero.mpr hn)
  have hd := dvd_iff_isRoot.mpr (show a.IsRoot 1 from he)
  have hm := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (monic_X_sub_C 1) hd
    (show a.natDegree ≤ (X-C 1:K[X]).natDegree by rw [ha,natDegree_X_sub_C])
  rwa [hu,map_one,one_mul] at hm

theorem Origin.bits {I : Ideal Rational} {p : B[X]} {H : Integral} {k d : ℕ}
    (ho : Origin I p H k d 1) :
    Window k p.natDegree (C H.norm.leadingCoeff*p) H.norm allBits := by
  obtain ⟨_,_,_,hd,_,_,hD,_,⟨E,he,hE,hn⟩,hh⟩ := ho
  obtain ⟨rfl,hg,hp⟩ := hh rfl
  have hv : E.eval 5=0 := by
    have h := congrArg (fun a : B[X] => a.eval 5) he
    simp only [eval_mul,eval_add,eval_C,eval_pow,eval_ofNat,hp,hg,eval_sub,eval_X,
      sub_self,mul_zero,zero_add] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (by norm_num))
  have he' : E.map down=X-1 := by
    apply linear_at_one (by omega)
    rw [←show down 5=1 by rw [map_ofNat];decide,eval_map_apply,hv,map_zero]
  rw [hd,←coeff_natDegree,hD]
  refine ⟨E,he,?_⟩
  rw [he',hg,Polynomial.map_mul,Polynomial.map_sub,map_C,map_X,map_ofNat,show (5:K)=1 by decide,map_one]
  rw [show (X-1)*X^5-(X-1)*(X-1)*allBits=(X-1:K[X]) by unfold allBits;ring]
  exact degree_le_natDegree.trans_lt (by norm_cast;compute_degree!)

end F513Half.COverlap
