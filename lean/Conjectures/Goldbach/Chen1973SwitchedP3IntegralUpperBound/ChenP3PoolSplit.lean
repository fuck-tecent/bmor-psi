import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenP3Pool
import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenPrimeMassDefs
import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenPrimeDiagonal
import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenPrimeHarmonicBlock

open Finset
open scoped Classical
namespace ChenP3Count
open ChenP3Remainder ChenP3Mass

theorem pool_split_strict (X:ℕ) :
    (poolProd X).card ≤
      (∑q∈ChenP3.primeBlock (X:ℝ) (1/10) (1/3), (strictPairs (X/q) ((X:ℝ)^(1/3:ℝ))).card) +
      (diagonalTriples X).card := by
  let S := (ChenP3.primeBlock (X:ℝ) (1/10) (1/3)).sigma
    (fun q=>strictPairs (X/q) ((X:ℝ)^(1/3:ℝ)))
  let π : (Σ _ : ℕ, ℕ × ℕ) → ℕ×ℕ := fun t=>(t.1,t.2.1*t.2.2)
  have sub : poolProd X ⊆ S.image π ∪ (diagonalTriples X).image pack := by
    intro t ht
    obtain ⟨⟨q,m⟩,hpool,rfl⟩ := mem_map.mp ht
    obtain ⟨hband,hm⟩ := mem_sigma.mp hpool
    obtain ⟨hb,hq,hcop⟩ := mem_filter.mp hband
    obtain ⟨hmi,_,r,s,hr,hs,hyr,hrs,hmrs⟩ := mem_filter.mp hm
    change m=r*s at hmrs
    subst m
    change q ∈ Ico (Z X) (Y X) at hb
    have hlo : (X:ℝ)^(1/10:ℝ) ≤ q := (Nat.ceil_le.mp (mem_Ico.mp hb).1)
    have hhi : (q:ℝ) < (X:ℝ)^(1/3:ℝ) := Nat.lt_ceil.mp (mem_Ico.mp hb).2
    have hry : (X:ℝ)^(1/3:ℝ) ≤ r := Nat.ceil_le.mp hyr
    have prod : r*s ≤ X/q := (mem_Icc.mp hmi).2.trans (Nat.div_le_div_right (Nat.sub_le X 1))
    have rq : r≤X/q := (Nat.le_mul_of_pos_right r hs.pos).trans prod
    have sq : s≤X/q := (Nat.le_mul_of_pos_left s hr.pos).trans prod
    rcases hrs.eq_or_lt with eq|lt
    · subst s
      apply mem_union_right
      refine mem_image.mpr ⟨(q,r,r),mem_diagonalTriples hq.pos hr.pos hhi.le ?_,rfl⟩
      rw [Nat.mul_assoc,Nat.mul_comm q]
      exact (Nat.le_div_iff_mul_le hq.pos).mp prod
    · apply mem_union_left
      refine mem_image.mpr ⟨⟨q,(r,s)⟩,mem_sigma.mpr ⟨ChenP3.mem_primeBlock.mpr ⟨hq,hlo,hhi⟩,?_⟩,rfl⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hr.two_le,rq⟩,mem_Icc.mpr ⟨hs.two_le,sq⟩⟩,
        hr,hs,hry,lt,prod⟩
  apply (card_le_card sub).trans
  apply (card_union_le ..).trans
  exact (Nat.add_le_add card_image_le card_image_le).trans_eq (by rw [show S.card = _ from card_sigma ..])

end ChenP3Count
