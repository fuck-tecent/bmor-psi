import Mathlib

namespace RedAdd
open Classical
open Finset Filter

theorem cover (A : Finset ℕ) (hA : 2 ≤ A.card) (B : Set ℕ) (q u M N : ℕ)
    (force : ∀ p : ℕ, M < p → p % q = u % q → ∀ a ∈ A, ∃ a' ∈ A, ¬ Nat.Prime (p-a+a'))
    (hN : 4 * (M + A.sup id + 2) ≤ N) :
    let sumset := fun n : ℕ => ∃ a ∈ A, ∃ b ∈ B, a+b=n
    let E := (Icc 1 N).filter fun n => ¬ (sumset n ↔ Nat.Prime n)
    let T := (Ioc (N/4) (2*(N/4))).filter fun p => Nat.Prime p ∧ p % q = u % q
    T.card ≤ E.card * (A.card * A.card) := by
  classical
  intro sumset E T
  let v : ℕ × ℕ × ℕ → ℕ := fun z => z.1 - z.2.1 + z.2.2
  have b (a : ℕ) (ha : a ∈ A) : a ≤ A.sup id := le_sup (f := id) ha
  have sub : T ⊆ (E ×ˢ (A ×ˢ A)).image v := by
    intro p hp
    obtain ⟨t,pr,eqn⟩ := mem_filter.mp hp
    obtain ⟨lo,hi⟩ := mem_Ioc.mp t
    by_cases hz : sumset p
    · obtain ⟨a,ha,x,hx,e⟩ := hz
      obtain ⟨z,hz,no⟩ := force p (by omega) eqn a ha
      have m : z+x ∈ E := by
        apply mem_filter.mpr
        have ba := b a ha
        have bz := b z hz
        refine ⟨mem_Icc.mpr (by omega),fun iff' => no ?_⟩
        rw [show p-a+z = z+x by omega]
        exact iff'.mp ⟨z,hz,x,hx,rfl⟩
      exact mem_image.mpr ⟨(z+x,z,a),mem_product.mpr ⟨m,mem_product.mpr ⟨hz,ha⟩⟩,by
        dsimp [v]; omega⟩
    · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
      have m : p ∈ E := mem_filter.mpr ⟨mem_Icc.mpr (by omega),fun iff' => hz (iff'.mpr pr)⟩
      have ba := b a ha
      exact mem_image.mpr ⟨(p,a,a),mem_product.mpr ⟨m,mem_product.mpr ⟨ha,ha⟩⟩,by
        dsimp [v]; omega⟩
  have k := (card_le_card sub).trans card_image_le
  simpa only [card_product] using k

end RedAdd

