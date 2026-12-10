import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleSharpKernel
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleFibreQuotient

/- The last bin factorization uses the MIT-licensed Part 30a CRT argument. -/
namespace LiouvilleSharpKernel

open Polynomial Finset Char2Chowla.Part1 Char2Chowla.Part27a1 Char2Chowla.Part27a2A
open Char2Chowla.Part27a3A Char2Chowla.Part27b2C Char2Chowla.Part29a Char2Chowla.Part29b
open Char2Chowla.Part29c1 Char2Chowla.Part30a LiouvilleFibreQuotient
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 900000 in
theorem regroup {L m j : ℕ} {h : Fin L → K[X]} {c : K} (hc : c ≠ 0)
    {F F' : K[X]} (base : K[X])
    (hne : ∀ b : Bool, ∀ u ∈ uShiftsK h, condPolyK F F' b u ≠ 0)
    (S : TDualAdmissibleSplitK h c F F' m j) (x : K[X] × K[X]) :
    (∏ s ∈ (univ : Finset Bool) ×ˢ uShiftsK h,
      ∏ P ∈ good (sharpM c F F' s) S.R,
        chiMultiPK_tdual (sqrtK c⁻¹) false (tdualCaffK c base false) (sharpM c F F' s)
          (tdualUShiftsK c false h s.2) P x) =
      (∏ r : Fin S.Bs.length, factor h c F F' base S.Bs[r.1] x) * factor h c F F' base S.Qstar x := by
  classical
  let U := (univ : Finset Bool) ×ˢ uShiftsK h
  let M := sharpM c F F'
  let V (s : Bool × K[X]) := good (M s) S.R
  let w (P : K[X]) := owner h c F F' P
  have hm := list_prod_monic_30 S.hBs_mon
  have hcop := (list_prod_isCoprime_30 S.hBsR).mul_left S.hQR
  have dv (s : Bool × K[X]) (hs : s ∈ U) (P : K[X])
      (hp : P ∈ irredSuppK (sqfreePartK (M s))) : P ∣ condPolyK F F' s.1 s.2 := by
    have hn : M s ≠ 0 := mul_ne_zero (C_ne_zero.mpr (inv_ne_zero hc))
      (hne _ _ (mem_product.mp hs).2)
    exact (isCoprime_C_of_ne_zero (inv_ne_zero hc)).symm.dvd_of_dvd_mul_left
      (((mem_irredSuppK_iff hn).mp (mem_irredSuppK_sqfreePartK.mp hp).1).2.2)
  have uniq (s : Bool × K[X]) (hs : s ∈ U) (P : K[X]) (hp : P ∈ V s) : w P = s := by
    have hsf := mem_filter.mp hp
    have hx : ∃ v ∈ U, P ∈ irredSuppK (sqfreePartK (M v)) := ⟨s,hs,hsf.1⟩
    have ht := Classical.choose_spec hx
    have ho : w P = Classical.choose hx := by dsimp only [w,owner]; rw [dite_eq_left hx]
    rw [ho]
    have he := condPolyK_unique_of_not_dvd_R_30 hne S.hbadR S.hcrossR hsf.2
      (mem_product.mp ht.1).2 (mem_product.mp hs).2 (dv _ ht.1 P ht.2) (dv _ hs P hsf.1)
    exact Prod.ext he.1 he.2
  have hdisj : ∀ s ∈ U, ∀ t ∈ U, s≠t → Disjoint (V s) (V t) := by
    intro s hs t ht neq
    exact disjoint_left.mpr fun P hp hq => neq ((uniq s hs P hp).symm.trans (uniq t ht P hq))
  have hun : U.biUnion V = irredSuppK (S.Bs.prod*S.Qstar) := by
    ext P
    constructor
    · intro hp
      obtain ⟨⟨b,u⟩,hs,hP⟩ := mem_biUnion.mp hp
      have hh := mem_filter.mp hP
      have hu := (mem_product.mp hs).2
      have hcov : P ∣ S.R ∨ P ∣ S.Bs.prod ∨ P ∣ S.Qstar := by
        cases b
        · exact S.hcover0 u hu P hh.1
        · exact S.hcover1 u hu P hh.1
      rcases hcov with hr|hb|hq
      · exact (hh.2 hr).elim
      · exact (mem_irredSuppK_iff (hm.mul S.hQmon).ne_zero).mpr
          ⟨monic_of_mem_irredSuppK hh.1, irreducible_of_mem_irredSuppK hh.1,dvd_mul_of_dvd_left hb _⟩
      · exact (mem_irredSuppK_iff (hm.mul S.hQmon).ne_zero).mpr
          ⟨monic_of_mem_irredSuppK hh.1, irreducible_of_mem_irredSuppK hh.1,dvd_mul_of_dvd_right hq _⟩
    · intro hp
      have hnr : ¬ P ∣ S.R := fun hd => (prime_of_mem_irredSuppK hp).not_isUnit
        (hcop.isUnit_of_dvd' ((mem_irredSuppK_iff (hm.mul S.hQmon).ne_zero).mp hp).2.2 hd)
      obtain ⟨u,hu,h₁|h₂⟩ := S.hsub P hp
      · exact mem_biUnion.mpr ⟨(false,u),mem_product.mpr ⟨mem_univ _,hu⟩,mem_filter.mpr ⟨h₁,hnr⟩⟩
      · exact mem_biUnion.mpr ⟨(true,u),mem_product.mpr ⟨mem_univ _,hu⟩,mem_filter.mpr ⟨h₂,hnr⟩⟩
  have h₁ : (∏ s ∈ U, ∏ P ∈ V s, chiMultiPK_tdual (sqrtK c⁻¹) false (tdualCaffK c base false) (M s)
      (tdualUShiftsK c false h s.2) P x) = factor h c F F' base (S.Bs.prod*S.Qstar) x := by
    unfold factor chiProdK_tdual
    rw [←hun, prod_biUnion hdisj]
    exact prod_congr rfl fun s hs => prod_congr rfl fun P hp => by
      change _ = chiMultiPK_tdual _ _ _ (M (w P)) (tdualUShiftsK c false h (w P).2) P x
      rw [uniq s hs P hp]
  change (∏ s ∈ U, ∏ P ∈ V s, _) = _
  rw [h₁]
  unfold factor
  rw [chiProdK_tdual_mul_30 _ _ _ _ _ hm.ne_zero S.hQmon.ne_zero (list_prod_isCoprime_30 S.hBsQ),
    chiProdK_tdual_list_prod_30 _ _ _ _ _ x S.hBs_mon S.hBs_pw]
  congr 1
  rw [← List.prod_ofFn]
  congr 1
  exact List.ext_getElem (by simp) (fun i _ _ => by simp)

end LiouvilleSharpKernel
