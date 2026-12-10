import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P113

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.ErrD.
Source SHA256 cdfff0f88f3e8aeb7dfef51421e982ad27d880a7d857f4bf6e2510d867640f5f; Git blob df557f662ff0fa1b7f78138bb69af11f65316dc6.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
# Grouping the moduli `h_i e` for the Bombieri-Vinogradov theorem

Every modulus `m = h_i e` arises from at most `#{i : h_i ∣ m} ≤ 2 τ(m)^2` pairs `(i, e)`.
-/

namespace KcShiftP71.TypeI

open Finset

theorem card_I12_dvd_le (U : ℝ) (m : ℕ) (hm : m ≠ 0) :
    ((I12 U).filter (fun i => hS i ∣ m)).card ≤ 2 * m.divisors.card ^ 2 := by
  have hsub : (I12 U).filter (fun i => hS i ∣ m) ⊆ m.divisors.disjSum (m.divisors ×ˢ m.divisors) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rcases i with d | ⟨d, ℓ⟩
    · rw [Finset.inl_mem_disjSum, Nat.mem_divisors]
      exact ⟨hi.2, hm⟩
    · rw [Finset.inr_mem_disjSum, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
      have h2 : d * ℓ ∣ m := hi.2
      exact ⟨⟨(Dvd.intro ℓ rfl).trans h2, hm⟩, ⟨(Dvd.intro_left d rfl).trans h2, hm⟩⟩
  refine le_trans (Finset.card_le_card hsub) ?_
  rw [Finset.card_disjSum, Finset.card_product]
  have : m.divisors.card ≤ m.divisors.card ^ 2 := by
    rcases Nat.eq_zero_or_pos m.divisors.card with h0 | h0
    · rw [h0]; simp
    · nlinarith
  rw [sq] at this ⊢
  linarith

/-- Grouping by the modulus. -/
theorem sum_pairs_le {ι : Type*} [DecidableEq ι] (I : Finset ι) (h : ι → ℕ)
    (hh : ∀ i ∈ I, h i ≠ 0) (D : Finset ℕ) (M : ℕ)
    (hM : ∀ i ∈ I, ∀ e ∈ D, h i * e ∈ Icc 1 M) (c : ℕ → ℝ)
    (hc : ∀ m ∈ Icc 1 M, ((I.filter (fun i => h i ∣ m)).card : ℝ) ≤ c m)
    (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) :
    ∑ i ∈ I, ∑ e ∈ D, f (h i * e) ≤ ∑ m ∈ Icc 1 M, c m * f m := by
  rw [← Finset.sum_product']
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ι × ℕ => h p.1 * p.2)
    (t := Icc 1 M) (fun p hp => hM p.1 (Finset.mem_product.mp hp).1 p.2
      (Finset.mem_product.mp hp).2)]
  apply Finset.sum_le_sum
  intro m hm
  have hfib : ∑ p ∈ (I ×ˢ D).filter (fun p : ι × ℕ => h p.1 * p.2 = m), f (h p.1 * p.2) =
      ((I ×ˢ D).filter (fun p : ι × ℕ => h p.1 * p.2 = m)).card * f m := by
    rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [hfib]
  apply mul_le_mul_of_nonneg_right _ (hf m)
  refine le_trans ?_ (hc m hm)
  have hinj : Set.InjOn (fun p : ι × ℕ => p.1)
      ((I ×ˢ D).filter (fun p : ι × ℕ => h p.1 * p.2 = m) : Set (ι × ℕ)) := by
    intro p hp p' hp' hpp
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hp hp'
    simp only at hpp
    have h0 := hh p.1 hp.1.1
    have e1 : p.2 = p'.2 := by
      have := hp.2.trans hp'.2.symm
      rw [hpp] at this
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (hpp ▸ h0)) this
    exact Prod.ext hpp e1
  have := Finset.card_le_card_of_injOn (s := (I ×ˢ D).filter (fun p : ι × ℕ => h p.1 * p.2 = m))
    (t := I.filter (fun i => h i ∣ m)) (fun p : ι × ℕ => p.1) (fun p hp => by
      have hp' := Finset.mem_coe.mp hp
      rw [Finset.mem_filter, Finset.mem_product] at hp'
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hp'.1.1, hp'.2 ▸ Dvd.intro _ rfl⟩)) hinj
  exact_mod_cast this

end KcShiftP71.TypeI

end SourcePart001

