import Conjectures.Goldbach.PcSphericalMeanSquare.SmoothedEnergy

namespace SphMS.SpherePC
noncomputable section
open Finset Function CarryGap PCDist
variable {h : ℕ}

def delta : ℝ := 1/10000000

theorem top_count (h : ℕ) : (topD h).card = h/200000 := by
  let V := univ.filter (fun i : Fin h => i.val < stop h)
  have hv : V.card = stop h := by
    rw [← card_range (stop h)]
    refine card_bij (fun i _ => i.val) (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
      (fun _ _ _ _ he => Fin.ext he) ?_
    intro j hj
    have hj' := mem_range.mp hj
    exact ⟨⟨j,hj'.trans_le (Nat.sub_le ..)⟩,mem_filter.mpr ⟨mem_univ _,hj'⟩,rfl⟩
  have he : (topD h)ᶜ = V := by ext; simp [topD,V]
  rw [← he,card_compl,Fintype.card_fin,stop] at hv
  have hn := card_le_univ (topD h)
  rw [Fintype.card_fin] at hn
  omega

namespace Cfg
variable (a : Cfg h)
variable {A B C : Finset (Fin h)}

structure Zones (A B C : Finset (Fin h)) : Prop where
  left : a.Marked A
  right : a.Marked B
  center : C ⊆ a.J
  dense : Cᶜ.card ≤ h/80000
  ab : Disjoint A B
  ac : Disjoint A C
  bc : Disjoint B C
  cover : Bᶜ = A ∪ C

theorem zones (hh : 4000000 ≤ h) (hd : (1-delta)*h ≤ a.J.card) :
    ∃ A B C, a.Zones A B C := by
  have hd' : 9999999*h ≤ 10000000*a.J.card := by
    exact_mod_cast (show 9999999*(h:ℝ) ≤ 10000000*a.J.card by unfold delta at hd; linarith)
  let S := topD h ∩ a.J
  have hsub : S ⊆ topD h := inter_subset_left
  have hsub' : S ⊆ a.J := inter_subset_right
  have hu := card_le_univ (topD h ∪ a.J)
  rw [Fintype.card_fin] at hu
  have he : (topD h ∪ a.J).card + S.card = h/200000 + a.J.card := by
    rw [← top_count]; exact card_union_add_card_inter ..
  have hs : 3*h ≤ 1000000*S.card := by omega
  obtain ⟨A,hA,hcard⟩ := exists_subset_card_eq (Nat.div_le_self S.card 2)
  let C := a.J \ topD h
  let B := (A ∪ C)ᶜ
  have hj : A ⊆ a.J := hA.trans hsub'
  have ht : A ⊆ topD h := hA.trans hsub
  have hC : C ⊆ a.J := sdiff_subset
  have hB : B ∩ a.J = S \ A := by
    ext i
    simp only [B,C,S,mem_inter,mem_compl,mem_union,mem_sdiff]
    tauto
  refine ⟨A,B,C,⟨inter_subset_left.trans ht,?_⟩,⟨?_,?_⟩,hC,?_,?_,?_,?_,compl_compl _⟩
  · rw [inter_eq_left.mpr hj]; omega
  · rw [hB]; exact sdiff_subset.trans hsub
  · rw [hB,card_sdiff_of_subset hA]
    omega
  · have hu' : Cᶜ ⊆ a.Jᶜ ∪ topD h := by
      intro i hi
      by_cases hi' : i ∈ a.J
      · exact mem_union_right _ (Classical.byContradiction fun hn =>
          mem_compl.mp hi (mem_sdiff.mpr ⟨hi',hn⟩))
      · exact mem_union_left _ (mem_compl.mpr hi')
    have hh' := (card_le_card hu').trans (card_union_le ..)
    rw [card_compl (s:=a.J),Fintype.card_fin,top_count] at hh'
    omega
  · exact disjoint_left.mpr fun i hi hj => mem_compl.mp hj (mem_union_left _ hi)
  · exact disjoint_left.mpr fun i hi hj => (mem_sdiff.mp hj).2 (ht hi)
  · exact disjoint_left.mpr fun i hi hj => mem_compl.mp hi (mem_union_right _ hj)

theorem Zones.sizeJ {a : Cfg h} (hs : a.Zones A B C) : h ≤ 1000000*a.J.card :=
  hs.left.size.trans (Nat.mul_le_mul_left _ (card_le_card inter_subset_right))

theorem Zones.ph {a : Cfg h} (hs : a.Zones A B C) {s : ℕ} (he : (a.J.card:ℝ)*a.p = s) :
    (s:ℝ) ≤ a.p*h ∧ a.p*h ≤ 2*s := by
  have hl : a.J.card ≤ h := by simpa using card_le_univ a.J
  have ht := hs.dense
  rw [card_compl,Fintype.card_fin] at ht
  have hj := card_le_card hs.center
  have hu : h ≤ 2*a.J.card := by omega
  have hl' : (a.J.card:ℝ) ≤ h := by exact_mod_cast hl
  have hu' : (h:ℝ) ≤ 2*a.J.card := by exact_mod_cast hu
  constructor <;> linarith [mul_le_mul_of_nonneg_left hl' a.hp.le,mul_le_mul_of_nonneg_left hu' a.hp.le]

end Cfg
end
end SphMS.SpherePC
