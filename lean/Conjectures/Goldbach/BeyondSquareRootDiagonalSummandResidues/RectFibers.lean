import Mathlib

/- Adapted from Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms
   (lines 172-275), originally by bebr2. Generalized from `[0, L)^ι` to rectangular products of
   arbitrary integer intervals `Icc a b`. -/

namespace GBDiag

open Finset

/-- One-dimensional fibres of the reduction map on `[0, L)`. -/
private theorem fib1_range (D L : ℕ) [NeZero D] (r : ZMod D) :
    L / D ≤ ((range L).filter (fun n : ℕ => (n : ZMod D) = r)).card ∧
      ((range L).filter (fun n : ℕ => (n : ZMod D) = r)).card ≤ L / D + 1 := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  have hr := ZMod.val_lt r
  have key : ∀ n : ℕ, (n : ZMod D) = r ↔ n % D = r.val := by
    intro n
    constructor
    · intro h
      rw [← h, ZMod.val_natCast]
    · intro h
      rw [← ZMod.natCast_zmod_val r, ZMod.natCast_eq_natCast_iff', h,
        Nat.mod_eq_of_lt hr]
  constructor
  · have h := Finset.card_le_card_of_injOn (s := range (L / D))
      (t := (range L).filter (fun n : ℕ => (n : ZMod D) = r)) (fun u => r.val + D * u) ?_ ?_
    · simpa using h
    · intro u hu
      simp only [Finset.coe_range, Set.mem_Iio] at hu
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · have h1 : D * (u + 1) ≤ D * (L / D) := Nat.mul_le_mul_left D hu
        have h2 : D * (L / D) ≤ L := Nat.mul_div_le L D
        nlinarith
      · rw [key, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    · intro u _ u' _ h
      simp only at h
      exact Nat.eq_of_mul_eq_mul_left hD (Nat.add_left_cancel h)
  · have h := Finset.card_le_card_of_injOn (t := range (L / D + 1))
      (s := (range L).filter (fun n : ℕ => (n : ZMod D) = r)) (fun n => n / D) ?_ ?_
    · simpa using h
    · intro n hn
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hn
      simp only [Finset.coe_range, Set.mem_Iio]
      have := Nat.div_le_div_right (c := D) hn.1.le
      omega
    · intro n hn n' hn' h
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hn hn'
      simp only at h
      have e1 := Nat.mod_add_div n D
      have e2 := Nat.mod_add_div n' D
      rw [(key n).mp hn.2] at e1
      rw [(key n').mp hn'.2] at e2
      rw [← e1, ← e2, h]

/-- One-dimensional fibres of the reduction map on an integer interval `Icc a b`. -/
private theorem fib1_Icc (D : ℕ) [NeZero D] (a b : ℤ) (r : ZMod D) :
    (Icc a b).card / D ≤ ((Icc a b).filter (fun z : ℤ => (z : ZMod D) = r)).card ∧
      ((Icc a b).filter (fun z : ℤ => (z : ZMod D) = r)).card ≤ (Icc a b).card / D + 1 := by
  have hcard : ((Icc a b).filter (fun z : ℤ => (z : ZMod D) = r)).card =
      ((range (Icc a b).card).filter
        (fun n : ℕ => (n : ZMod D) = r - (a : ZMod D))).card := by
    refine Finset.card_bij (fun z _ => (z - a).toNat) ?_ ?_ ?_
    · intro z hz
      simp only [mem_filter, mem_Icc, mem_range, Int.card_Icc] at hz ⊢
      refine ⟨?_, ?_⟩
      · omega
      · have hza : (((z - a).toNat : ℕ) : ℤ) = z - a := Int.toNat_of_nonneg (by omega)
        calc (((z - a).toNat : ℕ) : ZMod D)
            = (((((z - a).toNat : ℕ) : ℤ)) : ZMod D) := by norm_cast
          _ = ((z - a : ℤ) : ZMod D) := by rw [hza]
          _ = (z : ZMod D) - (a : ZMod D) := by push_cast; rfl
          _ = r - (a : ZMod D) := by rw [hz.2]
    · intro z₁ hz₁ z₂ hz₂ h
      simp only [mem_filter, mem_Icc] at hz₁ hz₂
      omega
    · intro n hn
      simp only [mem_filter, mem_range, Int.card_Icc] at hn
      refine ⟨a + (n : ℤ), ?_, by omega⟩
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      push_cast
      rw [hn.2]
      ring
  rw [hcard]
  exact fib1_range D (Icc a b).card (r - (a : ZMod D))

/-- Sums over rectangular boxes of integer intervals of functions of residues mod `D`,
sandwiched by the full residue sum. -/
theorem rectFibers {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ℕ) [NeZero D] (I : ι → Finset ℤ)
    (hI : ∀ i, ∃ a b : ℤ, I i = Icc a b)
    (F : (ι → ZMod D) → ℝ) (hF : ∀ r, 0 ≤ F r) :
    (∏ i, (((I i).card / D : ℕ) : ℝ)) * ∑ r, F r ≤
        ∑ y ∈ Fintype.piFinset I, F (fun i => (y i : ZMod D)) ∧
      ∑ y ∈ Fintype.piFinset I, F (fun i => (y i : ZMod D)) ≤
        (∏ i, ((((I i).card / D : ℕ) : ℝ) + 1)) * ∑ r, F r := by
  set c : (ι → ℤ) → (ι → ZMod D) := fun y i => (y i : ZMod D) with hc
  have hfib : ∀ r : ι → ZMod D,
      ((Fintype.piFinset I).filter (fun y => c y = r)).card =
        ∏ i, ((I i).filter (fun z : ℤ => (z : ZMod D) = r i)).card := by
    intro r
    rw [← Fintype.card_piFinset]
    congr 1
    ext y
    simp only [Finset.mem_filter, Fintype.mem_piFinset, hc, funext_iff]
    constructor
    · rintro ⟨h1, h2⟩ i
      exact ⟨h1 i, h2 i⟩
    · intro h
      exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  have hsum : ∑ y ∈ Fintype.piFinset I, F (c y) =
      ∑ r, F r * (((Fintype.piFinset I).filter (fun y => c y = r)).card : ℝ) := by
    rw [← Finset.sum_fiberwise (Fintype.piFinset I) c]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2]),
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hlo : ∀ r, (∏ i, (((I i).card / D : ℕ) : ℝ)) ≤
      (((Fintype.piFinset I).filter (fun y => c y = r)).card : ℝ) := by
    intro r
    rw [hfib r, Nat.cast_prod]
    apply Finset.prod_le_prod₀
    · intro i _
      positivity
    · intro i _
      obtain ⟨a, b, hab⟩ := hI i
      rw [hab]
      exact_mod_cast (fib1_Icc D a b (r i)).1
  have hhi : ∀ r, (((Fintype.piFinset I).filter (fun y => c y = r)).card : ℝ) ≤
      ∏ i, ((((I i).card / D : ℕ) : ℝ) + 1) := by
    intro r
    rw [hfib r, Nat.cast_prod]
    apply Finset.prod_le_prod₀
    · intro i _
      positivity
    · intro i _
      obtain ⟨a, b, hab⟩ := hI i
      rw [hab]
      exact_mod_cast (fib1_Icc D a b (r i)).2
  rw [hsum]
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hlo r) (hF r)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    rw [mul_comm (∏ i, ((((I i).card / D : ℕ) : ℝ) + 1))]
    exact mul_le_mul_of_nonneg_left (hhi r) (hF r)

end GBDiag
