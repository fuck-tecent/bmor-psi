import Mathlib

theorem Conjectures.Goldbach.R32GEdgeCount : (by
    classical
    exact ∀ n : ℕ, 2 ≤ n →
      (((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun x : ℕ × ℕ =>
          x.1 < x.2 ∧ (x.1 + x.2).Prime)).card : ℤ) =
      ∑ p ∈ (Finset.Icc 3 (2 * n)).filter (fun p : ℕ => p.Prime),
        max 0 (min (n : ℤ) (((p : ℤ) - 1) / 2) - max 1 ((p : ℤ) - (n : ℤ)) + 1)) := by
  classical
  intro n hn
  let E := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun e : ℕ × ℕ => e.1 < e.2 ∧ (e.1 + e.2).Prime)
  let P := (Finset.Icc 3 (2 * n)).filter Nat.Prime
  let f (e : ℕ × ℕ) := e.1 + e.2
  have maps : (E : Set (ℕ × ℕ)).MapsTo f P := by
    rintro ⟨a,b⟩ he
    obtain ⟨hr,hab,hp⟩ := Finset.mem_filter.mp he
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hr
    obtain ⟨ha1,han⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hb1,hbn⟩ := Finset.mem_Icc.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩, hp⟩
  have partition := Finset.card_eq_sum_card_fiberwise maps
  change (E.card : ℤ) = ∑ p ∈ P, _
  rw [partition, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro p hp
  let L := max 1 ((p : ℤ) - n)
  let U := min (n : ℤ) (((p : ℤ) - 1) / 2)
  have hcount : (E.filter (fun e => f e = p)).card = (Finset.Icc L U).card := by
    apply Finset.card_bij (fun (e : ℕ × ℕ) _ => (e.1 : ℤ))
    · rintro ⟨a,b⟩ he
      obtain ⟨hab,hsum⟩ := Finset.mem_filter.mp he
      obtain ⟨hr,hab',_⟩ := Finset.mem_filter.mp hab
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hr
      obtain ⟨ha1,han⟩ := Finset.mem_Icc.mp ha
      obtain ⟨hb1,hbn⟩ := Finset.mem_Icc.mp hb
      change a + b = p at hsum
      change (a : ℤ) ∈ Finset.Icc L U
      simp only [Finset.mem_Icc,L,U,max_le_iff,le_min_iff]
      omega
    · rintro ⟨a,b⟩ h₁ ⟨c,d⟩ h₂ h
      have h₁' := (Finset.mem_filter.mp h₁).2
      have h₂' := (Finset.mem_filter.mp h₂).2
      change a + b = p at h₁'
      change c + d = p at h₂'
      change (a : ℤ) = c at h
      exact Prod.ext (by omega) (by omega)
    · intro i hi
      simp only [Finset.mem_Icc,L,U,max_le_iff,le_min_iff] at hi
      let a := i.toNat
      let b := p - a
      have hai : (a : ℤ) = i := Int.toNat_of_nonneg (by omega)
      have hab : a < b := by dsimp [b]; omega
      have heq : a + b = p := by dsimp [b]; omega
      refine ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, hab, ?_⟩, heq⟩, hai⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      · change (a+b).Prime
        exact heq ▸ (Finset.mem_filter.mp hp).2
  rw [hcount, Int.card_Icc]
  change (((U + 1 - L).toNat : ℕ) : ℤ) = max 0 (U - L + 1)
  omega
