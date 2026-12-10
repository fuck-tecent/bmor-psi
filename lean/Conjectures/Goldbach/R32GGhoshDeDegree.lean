import Mathlib

theorem Conjectures.Goldbach.R32GGhoshDeDegree : (by
    classical
    exact ∀ x : ℕ, Even x → 4 ≤ x →
      ((Finset.Icc 2 x).filter (fun b : ℕ => Even b ∧ b ≠ x ∧
          ((Odd ((x + b) / 2) ∧ ((x + b) / 2).Prime) ∨ (x + b) / 2 = 1) ∧
          ((Odd (Nat.dist x b / 2) ∧ (Nat.dist x b / 2).Prime) ∨ Nat.dist x b / 2 = 1))).card =
      ((Finset.Icc 2 x ×ˢ Finset.Icc 2 x).filter (fun z : ℕ × ℕ =>
          z.1 > z.2 ∧ Odd z.1 ∧ z.1.Prime ∧ Odd z.2 ∧ z.2.Prime ∧ z.1 + z.2 = x)).card +
      (if (x - 1).Prime ∧ Odd (x - 1) then 1 else 0)) := by
  classical
  intro x hx hx4
  set R := ((Finset.Icc 2 x ×ˢ Finset.Icc 2 x).filter (fun z : ℕ × ℕ =>
          z.1 > z.2 ∧ Odd z.1 ∧ z.1.Prime ∧ Odd z.2 ∧ z.2.Prime ∧ z.1 + z.2 = x)) with hR
  set T : Finset ℕ := if (x - 1).Prime ∧ Odd (x - 1) then {x - 2} else ∅ with hT
  have hTc : T.card = if (x - 1).Prime ∧ Odd (x - 1) then 1 else 0 := by
    rw [hT]; split_ifs <;> simp
  rw [← hTc]
  have hxe : x % 2 = 0 := Nat.even_iff.mp hx
  have hRmem : ∀ z ∈ R, 3 ≤ z.2 ∧ z.2 < z.1 ∧ z.1 + z.2 = x ∧ z.1 % 2 = 1 ∧ z.2 % 2 = 1 ∧
      z.1.Prime ∧ z.2.Prime := by
    intro z hz
    rw [hR, Finset.mem_filter] at hz
    obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := hz
    have := h5.two_le
    rw [Nat.odd_iff] at h2 h4
    refine ⟨?_, h1, h6, h2, h4, h3, h5⟩
    omega
  have hinj : Set.InjOn (fun z : ℕ × ℕ => z.1 - z.2) R := by
    intro a ha b hb h
    have := hRmem a ha; have := hRmem b hb
    simp only at h
    exact Prod.ext (by omega) (by omega)
  have hdisj : Disjoint (R.image (fun z : ℕ × ℕ => z.1 - z.2)) T := by
    rw [Finset.disjoint_left]
    intro b hb hbT
    rw [Finset.mem_image] at hb
    obtain ⟨z, hz, rfl⟩ := hb
    have := hRmem z hz
    rw [hT] at hbT
    split_ifs at hbT
    · rw [Finset.mem_singleton] at hbT; omega
    · simp at hbT
  rw [← Finset.card_image_of_injOn hinj, ← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Nat.even_iff,
    Nat.odd_iff, Nat.dist]
  constructor
  · rintro ⟨⟨hb2, hbx⟩, hbe, hbne, hs, hd⟩
    have hs' : (x + b) / 2 ≠ 1 := by omega
    have hsP : (x + b) / 2 % 2 = 1 ∧ ((x + b) / 2).Prime := hs.resolve_right hs'
    have hdist : x - b + (b - x) = x - b := by omega
    rw [hdist] at hd
    rcases hd with ⟨hdo, hdp⟩ | hd1
    · left
      refine ⟨((x + b) / 2, (x - b) / 2), ?_, ?_⟩
      · rw [hR, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        have := hdp.two_le
        refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, Nat.odd_iff.mpr hsP.1,
          hsP.2, Nat.odd_iff.mpr hdo, hdp, by omega⟩
      · show (x + b) / 2 - (x - b) / 2 = b
        omega
    · right
      have hb' : b = x - 2 := by omega
      have hs2 : (x + b) / 2 = x - 1 := by omega
      rw [hs2] at hsP
      rw [hT, if_pos ⟨hsP.2, Nat.odd_iff.mpr hsP.1⟩, Finset.mem_singleton]
      exact hb'
  · rintro (⟨z, hz, rfl⟩ | hbT)
    · obtain ⟨h3, hlt, hsum, ho1, ho2, hp1, hp2⟩ := hRmem z hz
      have e1 : (x + (z.1 - z.2)) / 2 = z.1 := by omega
      have e2 : (x - (z.1 - z.2) + (z.1 - z.2 - x)) / 2 = z.2 := by omega
      rw [e1, e2]
      refine ⟨⟨by omega, by omega⟩, by omega, by omega, Or.inl ⟨ho1, hp1⟩, Or.inl ⟨ho2, hp2⟩⟩
    · rw [hT] at hbT
      split_ifs at hbT with hc
      · rw [Finset.mem_singleton] at hbT
        subst hbT
        obtain ⟨hp, ho⟩ := hc
        rw [Nat.odd_iff] at ho
        have e1 : (x + (x - 2)) / 2 = x - 1 := by omega
        have e2 : (x - (x - 2) + (x - 2 - x)) / 2 = 1 := by omega
        rw [e1, e2]
        exact ⟨⟨by omega, by omega⟩, by omega, by omega, Or.inl ⟨ho, hp⟩, Or.inr rfl⟩
      · simp at hbT
