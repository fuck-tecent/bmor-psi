import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.FSGrid
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
namespace Upper
variable {x d l r L M K R : ℕ} {η C : ℝ} {D : Finset ℕ} {f g : ℕ → ℕ} {t : ℕ × ℕ}

def pad (x d : ℕ) := (2*(x:ℝ)/(log x)^3)*(1/(d:ℝ))
def gap (C : ℝ) (x d l r : ℕ) :=
  (∑ q ∈ prim l r, a x (d*q)) - C * (((prim l r).card:ℝ) + pad x d)

lemma gap_le (hx : 1 ≤ log x) (hC : 0 ≤ C) (h : Row x η d l r)
    (hL : L ≤ l) (hM : r ≤ M) (hl : (l:ℝ) ≤ stretch x * L) (hm : (M:ℝ) ≤ stretch x * r)
    (hR : 1 ≤ R) (hR' : R < x) :
    gap C x d l r ≤ (∑ q ∈ prim L M, pay x R (d*q)) - C * (prim L M).card := by
  have hL0 := h.first
  have h₁ := h.order
  have hd := h.pos
  have hsize : (r:ℝ) ≤ x/(d:ℝ) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast h.area
  have hsub : prim L M ⊆ prim l r ∪ (Ioc L l ∪ Ioc r M) := by
    intro q hq
    simp only [prim,mem_filter,mem_Ioc,mem_union] at hq ⊢
    grind
  have hcard : ((prim L M).card:ℝ) ≤ (prim l r).card + pad x d := by
    apply (Nat.cast_le.mpr ((card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _)))).trans
    rw [Nat.card_Ioc,Nat.card_Ioc,Nat.cast_add,Nat.cast_add,Nat.cast_sub hL,Nat.cast_sub hM]
    apply add_le_add_right
    have hh : 0 ≤ 1/(log x)^3 := by have : 0 < log x := by linarith
                                    positivity
    rw [stretch] at hl hm
    have ht := mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (hL.trans h₁)).trans hsize) hh
    have hs := mul_le_mul_of_nonneg_left hsize hh
    rw [show pad x d = 1/(log x)^3 * (x/(d:ℝ)) + 1/(log x)^3 * (x/(d:ℝ)) by unfold pad; ring]
    linarith only [hl,hm,ht,hs]
  apply sub_le_sub _ (mul_le_mul_of_nonneg_left hcard hC)
  apply le_trans (b:=∑ q ∈ prim l r, pay x R (d*q))
  · exact sum_le_sum fun q hq => a_le hR hR'
      ((Nat.mul_le_mul_left _ (mem_Ioc.mp (mem_filter.mp hq).1).2).trans h.area)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _
    (Ioc_subset_Ioc hL hM)) (fun _ _ _ => pay_nn (by omega) _ _)

lemma one_block (hx : 1 ≤ log x) (hC : 0 ≤ C) (hr : Rectangular x R η C)
    (hd : ∀ d ∈ D, Row x η d (f d) (g d))
    (ht : ∀ d ∈ D, (index x (f d),index x (g d)) = t) :
    (∑ d ∈ D, gap C x d (f d) (g d)) ≤ slot x := by
  rcases D.eq_empty_or_nonempty with he|hne
  · rw [he,sum_empty,slot];positivity
  obtain ⟨a,ha,hL⟩ := exists_min_image D f hne
  obtain ⟨b,hb,hM⟩ := exists_max_image D g hne
  obtain ⟨c,hc,hK⟩ := exists_max_image D id hne
  have ha' := hd a ha
  have hb' := hd b hb
  have hc' := hd c hc
  have hleft (d : ℕ) (h : d ∈ D) : (f d:ℝ) ≤ stretch x * f a :=
    same_tag hx ha'.first (hd d h).first (congrArg Prod.fst ((ht a ha).trans (ht d h).symm))
  have hright (d : ℕ) (h : d ∈ D) : (g b:ℝ) ≤ stretch x * g d :=
    same_tag hx ((hd d h).first.trans (hd d h).order) (hb'.first.trans hb'.order)
      (congrArg Prod.snd ((ht d h).trans (ht b hb).symm))
  have hB : Block x η D c (f a) (g b) := by
    refine ⟨ha'.order.trans (hM _ ha),ha'.lower,hc'.large,hb'.top,hc'.height,?_,?_,
      fun d h => (hd _ h).rough⟩
    · have h₁ := mul_le_mul_of_nonneg_right (hright _ hc) (Nat.cast_nonneg (α:=ℝ) c)
      have h₂ : (c:ℝ) * g c ≤ x := by exact_mod_cast hc'.area
      nlinarith only [h₁,mul_le_mul_of_nonneg_right (growth hx).2
        (show 0 ≤ (c:ℝ) * g c by positivity),h₂]
    intro d h
    exact mem_Icc.mpr ⟨(hd d h).pos,hK _ h⟩
  apply (sum_le_sum (s:=D) fun d h => gap_le hx hC (hd _ h) (hL _ h) (hM _ h)
    (hleft _ h) (hright _ h) hr.1 hr.2.1).trans
  rw [sum_sub_distrib,←mul_sum]
  exact sub_le_iff_le_add'.mpr (hr.2.2 _ _ _ _ hB)

end Upper
end PrimeSimplex
end
