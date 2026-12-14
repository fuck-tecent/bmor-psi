import Mathlib

theorem Conjectures.Goldbach.ExploreB49RestrictedSumsetDiagonalSplitIdentity : (letI := Classical.propDecidable;
∀ (A : Finset ℤ),
  let S : Finset ℤ := A.biUnion (fun a => A.image (fun b => a + b));
  let r_all (s : ℤ) : ℕ := ((A.product A).filter (fun p => p.1 + p.2 = s)).card;
  let r_neq (s : ℤ) : ℕ := ((A.product A).filter (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 = s)).card;
  let r_diag (s : ℤ) : ℕ := (A.filter (fun a => a + a = s)).card;
  (∀ s : ℤ, r_all s = r_neq s + r_diag s ∧ r_diag s ≤ 1) ∧
  (Finset.sum S (fun s => r_neq s) = A.card * (A.card - 1)) ∧
  (∀ s : ℤ, 2 ≤ r_all s → 1 ≤ r_neq s)) := by
  classical
  intro A S rAll rNe rDiag
  have doubles : ∀ x y s : ℤ, x + x = s → y + y = s → x = y := by omega
  have removeOne : ∀ m k d : ℕ, m = k + d → d ≤ 1 → 2 ≤ m → 1 ≤ k := by omega
  let _ := Classical.propDecidable
  let fiber := fun s : ℤ => A.offDiag.filter (fun x => x.1 + x.2 = s)
  have off (s : ℤ) : rNe s = (fiber s).card := by
    apply congrArg Finset.card
    ext x
    simp [fiber, Finset.mem_offDiag, Finset.mem_product, and_assoc]
  have parts (s : ℤ) : rAll s = rNe s + rDiag s ∧ rDiag s ≤ 1 := by
    let D := A.filter (fun a => a + a = s)
    have eqn : (A.product A).filter (fun x => x.1 + x.2 = s) =
        fiber s ∪ D.diag := by
      ext ⟨a, b⟩
      simp only [fiber, D, Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
        Finset.mem_offDiag, Finset.mem_diag]
      grind
    have hd : Disjoint (fiber s) D.diag := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (Finset.mem_offDiag.mp (Finset.mem_filter.mp hx).1).2.2 (Finset.mem_diag.mp hy).2
    constructor
    · change ((A.product A).filter (fun x => x.1 + x.2 = s)).card = rNe s + D.card
      rw [eqn, Finset.card_union_of_disjoint hd, Finset.diag_card, off]
    · apply Finset.card_le_one_iff.mpr
      intro a b ha hb
      simp only [Finset.mem_filter] at ha hb
      exact doubles a b s ha.2 hb.2
  refine ⟨parts, ?_, ?_⟩
  · have maps : (A.offDiag : Set (ℤ × ℤ)).MapsTo (fun x => x.1 + x.2) S := by
      intro x hx
      obtain ⟨ha, hb, _⟩ := Finset.mem_offDiag.mp hx
      simp only [S, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image]
      exact ⟨x.1, ha, x.2, hb, rfl⟩
    calc
      ∑ s ∈ S, rNe s = ∑ s ∈ S, (fiber s).card := Finset.sum_congr rfl fun s _ => off s
      _ = A.offDiag.card := (Finset.card_eq_sum_card_fiberwise maps).symm
      _ = A.card * (A.card - 1) := by rw [Finset.offDiag_card, Nat.mul_sub, Nat.mul_one]
  · intro s hs
    exact removeOne (rAll s) (rNe s) (rDiag s) (parts s).1 (parts s).2 hs
