import Mathlib
import Conjectures.Erdos.P361

namespace RestrictedPairs

private theorem two_subset_pairs {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    ErdosP361Internal.rsumH 2 A ⊆ A.offDiag.image (fun z => z.1+z.2) := by
  classical
  intro t ht
  obtain ⟨B,hB,ht⟩ := Finset.mem_image.mp ht
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hB
  obtain ⟨u,v,huv,hB⟩ := Finset.card_eq_two.mp hcard
  subst B
  refine Finset.mem_image.mpr ⟨(u,v),Finset.mem_offDiag.mpr
    ⟨hsub (by simp),hsub (by simp),huv⟩,?_⟩
  simpa [huv] using ht

end RestrictedPairs

theorem Conjectures.Goldbach.ErdosHeilbronn1964RestrictedSumsetModP : (letI := Classical.propDecidable;
∀ (p : ℕ) (hp : Nat.Prime p),
  haveI : NeZero p := ⟨hp.ne_zero⟩;
  ∀ (A : Finset (ZMod p)),
    min p (2 * A.card - 3) ≤ (A.offDiag.image (fun x => x.1 + x.2)).card) := by

  classical
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  intro A
  by_cases hsmall : A.card < 2
  · have h : 2*A.card-3 = 0 := by omega
    simp [h]
  have hk : 2 ≤ A.card := by omega
  have e : 2 * (A.card-2) + 1 = 2*A.card-3 := by omega
  apply le_trans (b := (ErdosP361Internal.rsumH 2 A).card)
  · by_cases h : 2*(A.card-2)+1 ≤ p
    · rw [min_eq_right (by omega)]
      simpa only [e] using ErdosP361Internal.dsh A (h:=2) (by decide) hk h
    · rw [ErdosP361Internal.dsh_cover A (k:=2) (by decide) hk (by omega),
      Finset.card_univ,ZMod.card]
      exact min_le_left _ _
  · apply Finset.card_le_card
    intro t ht
    simpa only [Finset.mem_image,Finset.mem_offDiag] using RestrictedPairs.two_subset_pairs A ht
