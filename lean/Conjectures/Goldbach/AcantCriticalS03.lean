import Mathlib

theorem Conjectures.Goldbach.AcantCriticalS03 : (by
  classical
  exact ∀ (p : ℕ) [NeZero p] (A B : Finset (ZMod p)) (t : ZMod p), (((A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1+x.2)).card = A.card+B.card-1) → (((A.image (fun x => x+t)) ×ˢ (B.image (fun x => x+t))).image (fun x : ZMod p × ZMod p => x.1+x.2)).card = A.card+B.card-1) := by
  intro p _ A B t h
  rw [← h]
  refine Finset.card_bij (fun z _ => z - (t + t)) ?_ ?_ ?_
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    rcases x with ⟨a', b'⟩
    rcases Finset.mem_product.mp hx with ⟨ha', hb'⟩
    rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
    refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
    dsimp only
    ring
  · intro z₁ _ z₂ _ hEq
    calc
      z₁ = z₁ - (t + t) + (t + t) := by ring
      _ = z₂ - (t + t) + (t + t) := by rw [hEq]
      _ = z₂ := by ring
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
    rcases x with ⟨a, b⟩
    rcases Finset.mem_product.mp hx with ⟨ha, hb⟩
    refine ⟨(a + t) + (b + t), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨(a + t, b + t),
        Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩,
          Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩, rfl⟩
    · dsimp only
      ring
