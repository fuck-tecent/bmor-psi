import Mathlib

theorem Conjectures.Goldbach.AcantFreimanS05 : (by
  classical
  exact ∀ A : Finset ℤ, A.Nonempty → ((((A) ×ˢ (A)).image (fun x : ℤ × ℤ => x.1+x.2))).card = A.card → A.card = 1) := by
  classical
  intro A hA hcard
  set m : ℤ := A.min' hA
  set M : ℤ := A.max' hA
  have hm_mem : m ∈ A := A.min'_mem hA
  have hM_mem : M ∈ A := A.max'_mem hA
  set S : Finset ℤ := A.image (fun a => m + a)
  set P : Finset ℤ := (A ×ˢ A).image (fun x : ℤ × ℤ => x.1 + x.2)
  have hsub : S ⊆ P := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
    exact Finset.mem_image.mpr ⟨(m, a), Finset.mem_product.mpr ⟨hm_mem, ha⟩, rfl⟩
  have hScard : S.card = A.card := by
    apply Finset.card_image_of_injective
    intro x y hxy
    exact add_left_cancel hxy
  have hSP : S = P := Finset.eq_of_subset_of_card_le hsub (by rw [hScard, hcard])
  have hMM_P : M + M ∈ P :=
    Finset.mem_image.mpr ⟨(M, M), Finset.mem_product.mpr ⟨hM_mem, hM_mem⟩, rfl⟩
  have hMM_S : M + M ∈ S := hSP.symm ▸ hMM_P
  rcases Finset.mem_image.mp hMM_S with ⟨a, ha, hma⟩
  have ha_le : a ≤ M := A.le_max' a ha
  have hm_le : m ≤ M := A.le_max' m hm_mem
  have hm_eq_M : m = M := by omega
  have hA_eq : A = {m} := by
    ext x
    simp only [Finset.mem_singleton]
    constructor
    · intro hx
      have h1 : m ≤ x := A.min'_le x hx
      have h2 : x ≤ M := A.le_max' x hx
      omega
    · rintro rfl
      exact hm_mem
  rw [hA_eq, Finset.card_singleton]
