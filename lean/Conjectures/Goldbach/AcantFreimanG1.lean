import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

namespace AcantFreimanG1Proof

private lemma freiman_ap_card (k : ℕ) (a d : ℤ) (hk : 1 ≤ k) (hd : d ≠ 0) :
    let S := (Finset.range k).image (fun i : ℕ => a + (i : ℤ) * d)
    ((S ×ˢ S).image (fun x : ℤ × ℤ => x.1 + x.2)).card = 2 * k - 1 := by
  intro S
  have hsum : (S ×ˢ S).image (fun x : ℤ × ℤ => x.1 + x.2) =
      (Finset.range (2 * k - 1)).image (fun m : ℕ => (a + a) + (m : ℤ) * d) := by
    ext z
    simp only [S, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨x, y, ⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩, rfl⟩
      refine ⟨i + j, by omega, ?_⟩
      push_cast
      ring
    · rintro ⟨m, hm, rfl⟩
      let i : ℕ := min m (k - 1)
      let j : ℕ := m - i
      have hij : i + j = m := by omega
      refine ⟨a + (i : ℤ) * d, a + (j : ℤ) * d, ⟨⟨i, by omega, rfl⟩, ⟨j, by omega, rfl⟩⟩, ?_⟩
      rw [← hij]
      push_cast
      ring
  rw [hsum, Finset.card_image_of_injective]
  · exact Finset.card_range (2 * k - 1)
  · intro m₁ m₂ hm
    have h1 : (m₁ : ℤ) * d = (m₂ : ℤ) * d := add_left_cancel hm
    have h2 : (m₁ : ℤ) = (m₂ : ℤ) := mul_right_cancel₀ hd h1
    exact Nat.cast_injective h2

end AcantFreimanG1Proof

theorem Conjectures.Goldbach.AcantFreimanG1 : (by
  classical
  exact ∀ (k : ℕ) (a d : ℤ), 1 ≤ k → d ≠ 0 → ((((Finset.range k).image (fun i => a+(i:ℤ)*d)) ×ˢ ((Finset.range k).image (fun i => a+(i:ℤ)*d))).image (fun x : ℤ × ℤ => x.1+x.2)).card = 2*k-1) := by
  classical
  intro k a d hk hd
  have hrange : (Finset.range k).image (fun i => a + (i : ℤ) * d) =
      (Finset.range k).image (fun i : ℕ => a + (i : ℤ) * d) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_range, Bind.bind, Pure.pure, Finset.mem_sup,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(i : ℤ), ⟨i, hi, rfl⟩, rfl⟩
  rw [hrange]
  convert AcantFreimanG1Proof.freiman_ap_card k a d hk hd
