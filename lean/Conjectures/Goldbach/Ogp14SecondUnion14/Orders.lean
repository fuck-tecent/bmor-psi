import Conjectures.Goldbach.Ogp14SecondUnion14.Tail

open Finset FiniteLevel AddSubgroup WeierstrassCurve.Affine
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

section Groups

variable {group : Type} [AddCommGroup group] [Finite group]

def smallTorsion (group : Type) [AddCommGroup group] (level : ℕ) : Prop :=
  ∀ ell ∈ largeFactors (Nat.card group) level,
    Nat.card (nsmulAddMonoidHom (α := group) ell).ker ≤ ell

lemma torsion_generator {ell : ℕ} (prime : ell.Prime) (hd : ell ∣ Nat.card group)
    (few : Nat.card (nsmulAddMonoidHom (α := group) ell).ker ≤ ell) :
    ∃ pt : group, onto (fun _ : Fin 1 => pt) ell := by
  let _ : Fact ell.Prime := ⟨prime⟩
  let times := nsmulAddMonoidHom (α := group) ell
  obtain ⟨elem,order⟩ := exists_prime_addOrderOf_dvd_card' ell hd
  have sub : zmultiples elem ≤ times.ker := by
    rw [zmultiples_le]
    change ell • elem = 0
    rw [← order,addOrderOf_nsmul_eq_zero]
  have big : Nat.card (zmultiples elem) ≤ Nat.card times.ker :=
    Nat.card_le_card_of_injective (Set.inclusion sub) (Set.inclusion_injective sub)
  rw [Nat.card_zmultiples,order] at big
  have eq := le_antisymm few big
  have size : Nat.card (group ⧸ times.range) = ell := by
    have hk := card_eq_card_quotient_mul_card_addSubgroup times.ker
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange times).toEquiv, eq, mul_comm] at hk
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos
      ((card_eq_card_quotient_mul_card_addSubgroup times.range).symm.trans hk)
  have cyclic : IsAddCyclic (group ⧸ times.range) := isAddCyclic_of_prime_card size
  obtain ⟨gen,hgen⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp cyclic
  obtain ⟨pt,rfl⟩ := QuotientAddGroup.mk'_surjective times.range gen
  refine ⟨pt,fun target => ?_⟩
  have mem : QuotientAddGroup.mk' times.range target ∈
      zmultiples (QuotientAddGroup.mk' times.range pt) := by rw [hgen]; trivial
  obtain ⟨mult,hm⟩ := mem_zmultiples_iff.mp mem
  rw [← map_zsmul,QuotientAddGroup.mk'_apply,QuotientAddGroup.mk'_apply] at hm
  obtain ⟨lift,he⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hm.symm
  refine ⟨fun _ => mult,lift,?_⟩
  change ell • lift = target - mult • pt at he
  rw [Fin.sum_univ_one, he, add_sub_cancel]

lemma cyclic_of_tests {pt : group} {level : ℕ}
    (tested : ∀ ell : ℕ, ell.Prime → ell ≤ level → onto (fun _ : Fin 1 => pt) ell)
    (torsion : smallTorsion group level) : IsAddCyclic group := by
  obtain ⟨gen,order⟩ := AddMonoid.exists_addOrderOf_eq_exponent
    (G := group) AddMonoid.ExponentExists.of_finite
  refine isAddCyclic_iff_exists_zmultiples_eq_top.mpr ⟨gen,index_eq_one.mp ?_⟩
  by_contra bad
  obtain ⟨ell,prime,hd⟩ := Nat.exists_prime_and_dvd bad
  have global := hd.trans (index_dvd_card _)
  have test : ∃ val : group, onto (fun _ : Fin 1 => val) ell := by
    rcases le_or_gt ell level with small | big
    · exact ⟨pt,tested _ prime small⟩
    exact torsion_generator prime global (torsion ell (mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨prime,global,Nat.card_pos.ne'⟩,big⟩))
  obtain ⟨val,hval⟩ := test
  apply onto_coprime prime hval
  apply Nat.dvd_of_mul_dvd_mul_left (k := Nat.card (zmultiples val)) Nat.card_pos
  rw [card_mul_index, ← (zmultiples gen).card_mul_index, Nat.card_zmultiples, Nat.card_zmultiples, order]
  exact Nat.mul_dvd_mul (addOrderOf_dvd_of_nsmul_eq_zero (AddMonoid.exponent_nsmul_eq_zero _)) hd

end Groups

def medium (order level bound : ℕ) :=
  ∃ divisor ∈ order.primeFactors, divisor ≤ level ∧ 2*bound + 1 < divisor * level^4

theorem at_most_three {order level bound : ℕ} (size : order ≤ 2*bound + 1)
    (hit : medium order level bound) : (largeFactors order level).card ≤ 3 := by
  obtain ⟨divisor,mem,small,large⟩ := hit
  by_contra! many
  obtain ⟨subset,sub,count⟩ := exists_subset_card_eq (show 4 ≤ _ from many)
  have outside : divisor ∉ subset := fun h => (mem_filter.mp (sub h)).2.not_ge small
  have contained : insert divisor subset ⊆ order.primeFactors :=
    insert_subset mem (sub.trans (filter_subset _ _))
  have low : level^4 ≤ ∏ ell ∈ subset, ell := by
    rw [← count, ← prod_const]
    exact prod_le_prod fun _ hm => (mem_filter.mp (sub hm)).2.le
  have upper := Nat.le_of_dvd (Nat.mem_primeFactors.mp mem).2.2.bot_lt
    ((prod_dvd_prod_of_subset _ _ id contained).trans (Nat.prod_primeFactors_dvd order))
  rw [prod_insert outside] at upper
  exact large.not_ge ((Nat.mul_le_mul_left divisor low).trans (upper.trans size))

def regularOrder (level bound prime : ℕ) : Prop :=
  ∃ proof : Fact prime.Prime, letI := proof
    smallTorsion (Pt model prime) level ∧ medium (Nat.card (Pt model prime)) level bound

theorem screened_of_order {pts : Points} {params : Finset ℤ} (size : params.card = 14)
    {bound prime level : ℕ} (hp : prime ≤ bound) (height : scaleAt bound ^ 24 ≤ level)
    (tested : joint pts params level prime) (shape : regularOrder level bound prime) :
    screened pts params (scaleAt bound) prime := by
  obtain ⟨proof,torsion,hit⟩ := shape
  let _ : Fact prime.Prime := proof
  obtain ⟨param,mem⟩ := card_pos.mp (show 0 < params.card by omega)
  obtain ⟨disc,_,good⟩ := (pass_iff (W := model) _ _ _).mp (tested param mem)
  have sizeBound : Nat.card (Pt model prime) ≤ 2*bound + 1 := by
    have h := natCard_point_le_two_mul_natCard_add_one (red model prime)
    rw [Nat.card_eq_fintype_card (α := ZMod prime), ZMod.card] at h
    exact h.trans (by omega)
  exact ⟨proof,disc,cyclic_of_tests (pt := reduceAt prime (parameter pts param)) good torsion,
    level,height,tested,at_most_three sizeBound hit⟩

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
