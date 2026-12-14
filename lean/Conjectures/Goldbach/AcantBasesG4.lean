import Mathlib

theorem Conjectures.Goldbach.AcantBasesG4 : (by
  classical
  exact ∀ (A B : Finset ℤ) (n m : ℤ), 0 ∈ A → 0 ∈ B → (Finset.Icc 0 n) ⊆ ((A ×ˢ A).image (fun x : ℤ × ℤ => x.1+x.2)) → (Finset.Icc 0 m) ⊆ ((B ×ˢ B).image (fun x : ℤ × ℤ => x.1+x.2)) → (Finset.Icc 0 (n+m)) ⊆ ((((A ×ˢ A).image (fun x : ℤ × ℤ => x.1+x.2)) ×ˢ ((B ×ˢ B).image (fun x : ℤ × ℤ => x.1+x.2))).image (fun x : ℤ × ℤ => x.1+x.2))) := by
  classical
  intro A B n m hA hB hn hm k hk
  obtain ⟨hk0, hkn⟩ := Finset.mem_Icc.mp hk
  have h0A : (0 : ℤ) ∈ (A ×ˢ A).image (fun x : ℤ × ℤ => x.1 + x.2) :=
    Finset.mem_image.mpr ⟨(0, 0), Finset.mem_product.mpr ⟨hA, hA⟩, by simp⟩
  have h0B : (0 : ℤ) ∈ (B ×ˢ B).image (fun x : ℤ × ℤ => x.1 + x.2) :=
    Finset.mem_image.mpr ⟨(0, 0), Finset.mem_product.mpr ⟨hB, hB⟩, by simp⟩
  rcases le_or_gt 0 n with hn0 | hn0
  · rcases le_or_gt 0 m with hm0 | hm0
    · by_cases hkn' : k ≤ n
      · have hi : k ∈ Finset.Icc 0 n := Finset.mem_Icc.mpr ⟨hk0, hkn'⟩
        have hj : (0 : ℤ) ∈ Finset.Icc 0 m := Finset.mem_Icc.mpr ⟨le_refl 0, hm0⟩
        exact Finset.mem_image.mpr ⟨(k, 0), Finset.mem_product.mpr ⟨hn hi, hm hj⟩, by simp⟩
      · have hi : n ∈ Finset.Icc 0 n := Finset.mem_Icc.mpr ⟨hn0, le_refl n⟩
        have hj : k - n ∈ Finset.Icc 0 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact Finset.mem_image.mpr ⟨(n, k - n), Finset.mem_product.mpr ⟨hn hi, hm hj⟩, by simp⟩
    · have hi : k ∈ Finset.Icc 0 n := Finset.mem_Icc.mpr ⟨hk0, by omega⟩
      exact Finset.mem_image.mpr ⟨(k, 0), Finset.mem_product.mpr ⟨hn hi, h0B⟩, by simp⟩
  · have hj : k ∈ Finset.Icc 0 m := Finset.mem_Icc.mpr ⟨hk0, by omega⟩
    exact Finset.mem_image.mpr ⟨(0, k), Finset.mem_product.mpr ⟨h0A, hm hj⟩, by simp⟩
