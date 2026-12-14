import Mathlib

open Finset
open scoped Classical
namespace Debit
noncomputable section

lemma star {V : Finset ℕ} {E : Finset (Finset ℕ)}
    (h : E ⊆ V.powersetCard 2) {p : ℕ} (hp : p ∈ V) (hc : ∀ A ∈ E, p ∈ A) :
    E.card < V.card := by
  have hcard : E.card ≤ ((V.erase p).powersetCard 1).card := by
    apply card_le_card_of_injOn (fun A => A.erase p)
    · intro A hA
      obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp (h hA)
      refine mem_powersetCard.mpr ⟨?_,?_⟩
      · intro q hq
        exact mem_erase.mpr ⟨(mem_erase.mp hq).1,h₁ (mem_erase.mp hq).2⟩
      · rw [card_erase_of_mem (hc A hA),h₂]
    · intro A hA B hB he
      exact (insert_erase (hc A hA)).symm.trans
        ((congrArg (insert p) he).trans (insert_erase (hc B hB)))
  rw [powersetCard_one,card_map,card_erase_of_mem hp] at hcard
  have hv := card_pos.mpr (show V.Nonempty from ⟨p,hp⟩)
  omega

lemma triangle {V : Finset ℕ} {E : Finset (Finset ℕ)}
    (h : E ⊆ V.powersetCard 2) (hv : V.Nonempty)
    (hi : ∀ A ∈ E, ∀ B ∈ E, ¬ Disjoint A B) (he : V.card ≤ E.card) :
    V.card = 3 ∧ E = V.powersetCard 2 := by
  have h₀ := card_pos.mp ((card_pos.mpr hv).trans_le he)
  obtain ⟨A,hA⟩ := h₀
  obtain ⟨hAV,hA₂⟩ := mem_powersetCard.mp (h hA)
  obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hA₂
  have hp := hAV (show p ∈ ({p,q}:Finset ℕ) by simp)
  have hq := hAV (show q ∈ ({p,q}:Finset ℕ) by simp)
  have hmiss (i : ℕ) (hh : i ∈ V) : ∃ A ∈ E, i ∉ A := by
    by_contra! hn
    exact (not_lt_of_ge he) (star h hh hn)
  obtain ⟨B,hB,hBp⟩ := hmiss p hp
  obtain ⟨C,hC,hCq⟩ := hmiss q hq
  obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp (h hB)).2
  obtain ⟨w,z,hwz,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp (h hC)).2
  have hu := hi _ hA _ hB
  have hw := hi _ hA _ hC
  have huw := hi _ hB _ hC
  have htr : ∃ r, r ≠ p ∧ r ≠ q ∧ ({u,v}:Finset ℕ) = {q,r} ∧ ({w,z}:Finset ℕ) = {p,r} := by
    obtain ⟨r,hr,hr'⟩ := not_disjoint_iff.mp huw
    have hrp : r ≠ p := fun hh => hBp (hh ▸ hr)
    have hrq : r ≠ q := fun hh => hCq (hh ▸ hr')
    obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp hu
    obtain ⟨j,hj,hj'⟩ := not_disjoint_iff.mp hw
    have hiq : i = q := by simp only [mem_insert,mem_singleton] at hi; grind
    have hjp : j = p := by simp only [mem_insert,mem_singleton] at hj; grind
    refine ⟨r,hrp,hrq,?_,?_⟩
    · exact (eq_of_subset_of_card_le (show ({q,r}:Finset ℕ) ⊆ {u,v} from
        insert_subset_iff.mpr ⟨hiq ▸ hi', singleton_subset_iff.mpr hr⟩)
        (by simp [huv,hrq.symm])).symm
    · exact (eq_of_subset_of_card_le (show ({p,r}:Finset ℕ) ⊆ {w,z} from
        insert_subset_iff.mpr ⟨hjp ▸ hj', singleton_subset_iff.mpr hr'⟩)
        (by simp [hwz,hrp.symm])).symm
  obtain ⟨r,hrp,hrq,h₁,h₂⟩ := htr
  rw [h₁] at hB
  rw [h₂] at hC
  have hc : ({p,q,r}:Finset ℕ).card = 3 := card_eq_three.mpr ⟨p,q,r,hpq,hrp.symm,hrq.symm,rfl⟩
  have hsub : ({p,q,r}:Finset ℕ) ⊆ V := by
    have hd : r ∈ V := (mem_powersetCard.mp (h hB)).1 (by simp)
    exact insert_subset_iff.mpr ⟨hp,insert_subset_iff.mpr ⟨hq,singleton_subset_iff.mpr hd⟩⟩
  have ht : E ⊆ ({p,q,r}:Finset ℕ).powersetCard 2 := by
    intro D hD
    have hd := (mem_powersetCard.mp (h hD)).2
    refine mem_powersetCard.mpr ⟨?_,hd⟩
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hd
    obtain ⟨a,ha,ha'⟩ := not_disjoint_iff.mp (hi _ hD _ hA)
    obtain ⟨b,hb,hb'⟩ := not_disjoint_iff.mp (hi _ hD _ hB)
    obtain ⟨c,hc,hc'⟩ := not_disjoint_iff.mp (hi _ hD _ hC)
    simp only [mem_insert,mem_singleton] at ha ha' hb hb' hc hc'
    intro l hl
    simp only [mem_insert,mem_singleton] at hl ⊢
    grind
  have hle := card_le_card ht
  rw [card_powersetCard,hc,show Nat.choose 3 2 = 3 by decide] at hle
  have hV : V.card = 3 := by have := card_le_card hsub;omega
  exact ⟨hV,eq_of_subset_of_card_le h (by rw [card_powersetCard,hV,show Nat.choose 3 2 = 3 by decide];omega)⟩

end
end Debit
