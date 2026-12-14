import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Image

theorem Conjectures.Goldbach.AcantFreimanG2 : (by
  classical
  exact ∀ (n : ℕ) [NeZero n] (A : Finset (ZMod n)), 0 ∈ A → (∀ x ∈ A, ∀ y ∈ A, x+y ∈ A) → (∀ x ∈ A, -x ∈ A) → ((A ×ˢ A).image (fun x : ZMod n × ZMod n => x.1+x.2)) = A) := by
  intro n _ A h0 hadd _hneg
  apply Finset.Subset.antisymm
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    exact hadd p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
  · intro x hx
    exact Finset.mem_image.mpr
      ⟨(x, 0), Finset.mem_product.mpr ⟨hx, h0⟩, add_zero x⟩
