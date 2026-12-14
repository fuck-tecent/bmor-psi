import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenP3Exceptions
import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenP3FixedMass

open Finset
open scoped Classical
namespace ChenP3Count
open ChenP3Remainder

def pairEquiv : Pair ≃ ℕ×ℕ where
  toFun t := (t.1,t.2)
  invFun t := ⟨t.1,t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def poolProd (X:ℕ) := (pool X).map pairEquiv.toEmbedding

theorem card_filter_poolProd (X:ℕ) (H:ℕ→ℕ→Prop) :
    ((poolProd X).filter (fun t=>H t.1 t.2)).card =
      ((pool X).filter (fun t=>H t.1 t.2)).card := by
  unfold poolProd
  rw [filter_map,card_map]
  rfl

theorem card_poolProd (X:ℕ) : (poolProd X).card = (pool X).card := card_map _

theorem poolProd_val {X:ℕ} {t:ℕ×ℕ} (ht:t∈poolProd X) :
    0<t.1*t.2 ∧ t.1*t.2<X := by
  obtain ⟨q,hq,rfl⟩ := mem_map.mp ht
  obtain ⟨hp,hm⟩ := mem_sigma.mp hq
  obtain ⟨_,pr,_⟩ := mem_filter.mp hp
  obtain ⟨h,_,_⟩ := mem_filter.mp hm
  have le := (Nat.le_div_iff_mul_le pr.pos).mp (mem_Icc.mp h).2
  change 0<q.1*q.2 ∧ q.1*q.2<X
  have pos := Nat.mul_pos pr.pos (mem_Icc.mp h).1
  rw [Nat.mul_comm] at le
  omega

theorem poolProd_injective {X:ℕ} :
    Set.InjOn (fun t:ℕ×ℕ=>t.1*t.2) (poolProd X : Set (ℕ×ℕ)) := by
  intro a ha b hb eq
  obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
  exact congrArg pairEquiv (val_injective hx hy eq)

def pack (t:Triple) : ℕ×ℕ := (t.1,t.2.1*t.2.2)

theorem pack_val (t:Triple) : (pack t).1*(pack t).2 = mass t := (Nat.mul_assoc ..).symm

private theorem pack_mem {X:ℕ} {t:Triple} (ht:t∈sifted X (Z X) (Y X))
    (hc:(mass t).Coprime X) : pack t ∈ poolProd X := by
  obtain ⟨hmem,hrs,hlen,_⟩ := mem_filter.mp ht
  obtain ⟨hp,hr,hs⟩ := (by simpa only [mem_product] using hmem :
    t.1∈(Ico (Z X) (Y X)).filter Nat.Prime ∧ t.2.1∈(Icc (Y X) X).filter Nat.Prime ∧
      t.2.2∈(Icc (Y X) X).filter Nat.Prime)
  rw [← pack_val] at hc hlen
  change (t.1*(t.2.1*t.2.2)).Coprime X at hc
  change t.1*(t.2.1*t.2.2)+2≤X at hlen
  have co := Nat.coprime_mul_iff_left.mp hc
  refine mem_map.mpr ⟨⟨t.1,t.2.1*t.2.2⟩,mem_sigma.mpr ⟨?_,?_⟩,rfl⟩
  · exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2,co.1⟩
  · apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨Nat.mul_pos (mem_filter.mp hr).2.pos (mem_filter.mp hs).2.pos,?_⟩,
      co.2, t.2.1,t.2.2,(mem_filter.mp hr).2,(mem_filter.mp hs).2,
      (mem_Icc.mp (mem_filter.mp hr).1).1,hrs,rfl⟩
    apply (Nat.le_div_iff_mul_le (mem_filter.mp hp).2.pos).mpr
    change (t.2.1*t.2.2)*t.1 ≤ X-1
    rw [Nat.mul_comm]; omega

private theorem small_output_le (X z y R:ℕ) :
    ((sifted X z y).filter (fun t=> X-mass t ≤ R)).card ≤ R := by
  apply le_trans (b:=(range R).card) _ (card_range R).le
  apply card_le_card_of_injOn (fun t=>X-mass t-1)
  · intro t ht
    obtain ⟨_,hl,_⟩ := info (mem_filter.mp ht).1
    have hb := (mem_filter.mp ht).2
    apply mem_range.mpr
    change X-mass t-1<R; omega
  · intro a ha b hb eq
    obtain ⟨o,h,_⟩ := info (mem_filter.mp ha).1
    obtain ⟨o',h',_⟩ := info (mem_filter.mp hb).1
    exact mass_injective o o' (by change X-mass a-1=X-mass b-1 at eq; omega)

theorem sifted_le_pool (X R:ℕ) (hx:0<X) :
    (sifted X (Z X) (Y X)).card ≤ R + X.primeFactors.card +
      ((poolProd X).filter (fun t => R < X-t.1*t.2 ∧ (X-t.1*t.2).Prime)).card := by
  let S:=sifted X (Z X) (Y X)
  let T:=S.filter (fun t=>(mass t).Coprime X)
  have a := card_filter_add_card_filter_not (s:=S) (fun t=>(mass t).Coprime X)
  have b := card_filter_add_card_filter_not (s:=T) (fun t=>R<X-mass t)
  have bad := exceptional X (Z X) (Y X) hx
  have small : (T.filter (fun t=>¬R<X-mass t)).card ≤ R := by
    apply (card_le_card ?_).trans (small_output_le X (Z X) (Y X) R)
    intro t ht
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ht).1).1,by have := (mem_filter.mp ht).2; omega⟩
  have good : (T.filter (fun t=>R<X-mass t)).card ≤
      ((poolProd X).filter (fun t => R < X-t.1*t.2 ∧ (X-t.1*t.2).Prime)).card := by
    apply card_le_card_of_injOn pack
    · intro t ht
      obtain ⟨ha,hR⟩ := mem_filter.mp ht
      obtain ⟨hs,hc⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨pack_mem hs hc,by rw [pack_val]; exact ⟨hR,(info hs).2.2⟩⟩
    · intro t ht u hu eq
      have tmem := (mem_filter.mp (mem_filter.mp ht).1).1
      have umem := (mem_filter.mp (mem_filter.mp hu).1).1
      exact mass_injective (info tmem).1 (info umem).1
        (by rw [←pack_val,←pack_val,eq])
  change S.card ≤ _
  change T.card + _ = S.card at a
  change (S.filter _).card ≤ X.primeFactors.card at bad
  omega

end ChenP3Count
