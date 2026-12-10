import Mathlib

open Finset

namespace KcShiftTuple

noncomputable def roots {r : ℕ} (N : ℤ) (a : Fin r → ℕ) (p : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun u : ℕ => Nat.Coprime u p ∧
    (∏ i : Fin r, ((a i : ℤ) * (u : ℤ) + N)) % (p : ℤ) = 0)
    (Classical.decPred _) (Finset.range p)

private theorem product_zero_iff {r p u : ℕ} [Fact p.Prime] (N : ℤ) (a : Fin r → ℕ) :
    (∏ i : Fin r, ((a i : ℤ) * (u : ℤ) + N)) % (p : ℤ) = 0 ↔
      ∃ i, (a i : ZMod p) * (u : ZMod p) + (N : ZMod p) = 0 := by
  rw [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact Finset.prod_eq_zero_iff.trans (by simp)

/-- For a prime not dividing the shift, the reduced roots are exactly the distinct
residues -N/aᵢ for the coefficients that are units modulo p (Section 15.1). -/
theorem roots_eq_image {r p : ℕ} [Fact p.Prime] (N : ℤ) (a : Fin r → ℕ)
    (hN : ¬ (p : ℤ) ∣ N) :
    roots N a p = ((univ : Finset (Fin r)).filter (fun i => (a i : ZMod p) ≠ 0)).image
      (fun i => (-(N : ZMod p) / (a i : ZMod p)).val) := by
  classical
  have hp : p.Prime := Fact.out
  have hN0 : (N : ZMod p) ≠ 0 := fun h => hN ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  ext u
  simp only [roots, mem_filter, mem_range, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨hu, _, hmod⟩
    obtain ⟨i, hi⟩ := (product_zero_iff N a).mp hmod
    have hai : (a i : ZMod p) ≠ 0 := by
      intro h
      simp [h, hN0] at hi
    refine ⟨i, hai, ?_⟩
    have heq : -(N : ZMod p) / (a i : ZMod p) = (u : ZMod p) :=
      (div_eq_iff hai).mpr (by linear_combination -hi)
    rw [heq, ZMod.val_natCast_of_lt hu]
  · rintro ⟨i, hai, rfl⟩
    let z : ZMod p := -(N : ZMod p) / (a i : ZMod p)
    have hz : z ≠ 0 := div_ne_zero (neg_ne_zero.mpr hN0) hai
    have hc : Nat.Coprime z.val p := by
      apply Nat.Coprime.symm
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      have h0 := (ZMod.natCast_eq_zero_iff z.val p).mpr h
      exact hz ((ZMod.natCast_zmod_val z).symm.trans h0)
    refine ⟨z.val_lt, hc, (product_zero_iff N a).mpr ⟨i, ?_⟩⟩
    change (a i : ZMod p) * (z.val : ZMod p) + (N : ZMod p) = 0
    rw [ZMod.natCast_zmod_val]
    dsimp [z]
    field_simp
    ring

/-- Equation (15.2) at every prime where the coefficients are distinct nonzero
residues and the shift is a unit. -/
theorem card_roots_eq {r p : ℕ} (hp : p.Prime) (N : ℤ) (a : Fin r → ℕ)
    (hN : ¬ (p : ℤ) ∣ N) (ha : ∀ i, (a i : ZMod p) ≠ 0)
    (hinj : Function.Injective (fun i => (a i : ZMod p))) :
    (roots N a p).card = r := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hN0 : (N : ZMod p) ≠ 0 := fun h => hN ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  rw [roots_eq_image N a hN, filter_true_of_mem (fun i _ => ha i)]
  have hroot : Function.Injective (fun i => (-(N : ZMod p) / (a i : ZMod p)).val) := by
    intro i j h
    have hh := congrArg (fun n : ℕ => (n : ZMod p)) h
    simp only [ZMod.natCast_zmod_val] at hh
    have he := (div_eq_div_iff (ha i) (ha j)).mp hh
    exact hinj (mul_left_cancel₀ (neg_ne_zero.mpr hN0) he.symm)
  rw [card_image_of_injective _ hroot, card_univ, Fintype.card_fin]

end KcShiftTuple
