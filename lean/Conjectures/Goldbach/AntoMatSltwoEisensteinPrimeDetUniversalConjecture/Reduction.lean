import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Matrix
import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Profile

/-!
# The algebraic reduction

With both upper off-diagonal entries equal to a, prescribe the first
negative determinant p, solve for its lower entry, and force the second
determinant q by the quadratic difference identity.
-/
open NumberField CMGold
noncomputable section
namespace SLEis

lemma neg_prime {S : Type} [CommRing S] {p : S} (hp : Prime p) : Prime (-p) := by
  have h : Associated (-p) p := ⟨-1, by simp⟩
  exact h.prime_iff.mpr hp

lemma split_regular (good : primeDifferences) (z a v : O) (ha : a ≠ 0) :
    splitDet z (2*a) v := by
  obtain ⟨W,hW⟩ := good
  let m := W.factorial * (spanI a).absNorm
  have h₀ : 0 < (spanI a).absNorm := by
    rw [absNorm_spanI]
    exact Nat.pos_of_ne_zero (mt nrm_eq_zero.mp ha)
  have hm : 0 < m := mul_pos (Nat.factorial_pos W) h₀
  have hdiv : a ∣ (m:O) := by
    rw [show m = _ from rfl,Nat.cast_mul]
    exact dvd_mul_of_dvd_right (Ideal.mem_span_singleton.mp (Ideal.absNorm_mem (spanI a))) _
  obtain ⟨r,b,h₁,h₂⟩ := avoid z a v hm
  let f : Profile := ⟨m,r^2+a*b,-((z-r)^2+a*(v-b)),4*r-2*z⟩
  obtain ⟨p,q,s,hp,hq,hd,he⟩ := hW f ⟨hm,dvd_mul_right _ _,h₁,h₂⟩
  let t := r + m*s
  have hh : (m:O) ∣ p-(t^2+a*b) := by
    have hx : (m:O) ∣ t^2-r^2 := ⟨s*(2*r+m*s),by unfold t;ring⟩
    convert dvd_sub hd hx using 1
    dsimp [f]
    ring
  have hx : a ∣ p-t^2 := by
    convert dvd_add (hdiv.trans hh) (dvd_mul_right a b) using 1
    ring
  obtain ⟨c,hc⟩ := hx
  have he' : q = -((z-t)^2+a*(v-c)) := by
    have ht : f.val s = t^2 + (z-t)^2 + a*v := by
      unfold Profile.val
      dsimp only [f,t]
      ring
    rw [ht] at he
    linear_combination hc - he
  refine ⟨t,a,c,z-t,a,v-c,?_,?_,by ring,by ring,by ring⟩
  · rwa [show t^2+a*c=p by linear_combination -hc]
  · rw [he'] at hq
    simpa only [neg_neg] using neg_prime hq

theorem from_differences (good : primeDifferences) (z u v : R) :
    ∃ z₁ u₁ v₁ z₂ u₂ v₂ : R,
      Prime (-z₁^2-u₁*v₁) ∧ Prime (-z₂^2-u₂*v₂) ∧
        z₁+z₂=z ∧ u₁+u₂=u ∧ v₁+v₂=v := by
  obtain ⟨x,y,b,x',y',b',h₁,h₂,h₃,h₄,h₅⟩ :=
    reduce_split (split_regular good) (intEquiv z) (intEquiv u) (intEquiv v)
  refine ⟨intEquiv.symm x,intEquiv.symm y,intEquiv.symm b,intEquiv.symm x',
    intEquiv.symm y',intEquiv.symm b',?_,?_,?_,?_,?_⟩
  · rw [sub_eq_add_neg,← neg_add]
    simpa only [map_neg,map_add,map_pow,map_mul] using
      (MulEquiv.prime_iff intEquiv.symm).mpr (neg_prime h₁)
  · rw [sub_eq_add_neg,← neg_add]
    simpa only [map_neg,map_add,map_pow,map_mul] using
      (MulEquiv.prime_iff intEquiv.symm).mpr (neg_prime h₂)
  · rw [← map_add,h₃,intEquiv.symm_apply_apply]
  · rw [← map_add,h₄,intEquiv.symm_apply_apply]
  · rw [← map_add,h₅,intEquiv.symm_apply_apply]

end SLEis
end
