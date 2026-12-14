import Mathlib

namespace CleanRow

/-- Each selected centre uses a distinct occupied vertex in the outer shell. -/
theorem shell_card {W : Type} [Nonempty W] [DecidableEq W]
    (N : W → Finset W) (Q T C : Finset W)
    (hmem : ∀ h, h ∈ N h)
    (hpack : ∀ h ∈ Q, ∀ i ∈ Q, h ≠ i → Disjoint (N h) (N i))
    (hsub : C ⊆ Q \ T) (hhit : ∀ h ∈ C, ∃ i ∈ T, i ∈ N h) :
    C.card ≤ (T ∩ (Q.biUnion N \ Q)).card := by
  classical
  choose! f hf ht using hhit
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro h hh
    obtain ⟨hq, hn⟩ := Finset.mem_sdiff.mp (hsub hh)
    refine Finset.mem_inter.mpr ⟨hf h hh, Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨h, hq, ht h hh⟩, ?_⟩⟩
    intro hq'
    have hn' : h ≠ f h := fun e => hn (e ▸ hf h hh)
    exact Finset.disjoint_left.mp (hpack h hq _ hq' hn') (ht h hh) (hmem _)
  · intro h hh i hi e
    by_contra ne
    have hd := hpack h (Finset.mem_sdiff.mp (hsub hh)).1 i
      (Finset.mem_sdiff.mp (hsub hi)).1 ne
    exact Finset.disjoint_left.mp hd (ht h hh) (e.symm ▸ ht i hi)

end CleanRow
