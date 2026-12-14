import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.Defs

/-!
An ordered pair can be recovered from the index of its sum and its first
entry. In particular there is no factor of two from interchanging primes.
-/

namespace PreGcd
open Finset

theorem pair_total_le {W X : ℕ} [NeZero W] (hX : 24 ≤ X)
    (A : Finset (ZMod W)) (P : ZMod W → Finset ℕ)
    (hP : ∀ r p, p ∈ P r → Nat.Prime p ∧ X / 8 < p ∧ p ≤ X / 2 ∧ (p:ZMod W) = r) :
    (∑ r ∈ A, ((P r).card:ℝ) * ((P (1-r)).card:ℝ)) ≤
      ∑ t ∈ times W X, ((S (target W t)).card:ℝ) := by
  have hpair : ∀ r p q, p ∈ P r → q ∈ P (1 - r) →
      target W ((p + q - 1) / W) = p + q ∧
      (p + q - 1) / W ∈ times W X ∧ p ∈ S (target W ((p + q - 1) / W)) := by
    intro r p q h h'
    obtain ⟨hp, hp₁, hp₂, hpr⟩ := hP r p h
    obtain ⟨hq, hq₁, hq₂, hqr⟩ := hP _ q h'
    have hd : W ∣ p + q - 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, hpr, hqr]
      abel
    have ht : target W ((p + q - 1) / W) = p + q := by
      rw [target, Nat.mul_div_cancel' hd]
      omega
    refine ⟨ht, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, Nat.div_le_div_right (by omega)⟩,
      ?_, ?_⟩, ?_⟩
    · by_contra! he
      rw [Nat.lt_one_iff.mp he, target, mul_zero] at ht
      omega
    · omega
    · rw [ht]
      exact (hp.odd_of_ne_two (by omega)).add_odd (hq.odd_of_ne_two (by omega))
    · rw [ht]
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hp, by
        rwa [Nat.add_sub_cancel_left]⟩
  let source : Finset (Σ _ : ZMod W, ℕ × ℕ) :=
    A.sigma fun r => P r ×ˢ P (1 - r)
  let dest : Finset (Σ _ : ℕ, ℕ) := (times W X).sigma fun t => S (target W t)
  have hcard : source.card ≤ dest.card := by
    refine card_le_card_of_injOn (fun x => ⟨(x.2.1 + x.2.2 - 1) / W, x.2.1⟩) ?_ ?_
    · rintro ⟨r,p,q⟩ h
      obtain ⟨hp,hq⟩ := mem_product.mp (mem_sigma.mp h).2
      exact mem_sigma.mpr (hpair r p q hp hq).2
    · rintro ⟨r,p,q⟩ h ⟨s,u,v⟩ h' he
      obtain ⟨hp,hq⟩ := mem_product.mp (mem_sigma.mp h).2
      obtain ⟨hu,hv⟩ := mem_product.mp (mem_sigma.mp h').2
      have ht : (p + q - 1) / W = (u + v - 1) / W := congrArg Sigma.fst he
      have heq : p = u := congrArg (fun i : Σ _ : ℕ, ℕ => i.2) he
      have heqs : p + q = u + v :=
        (hpair r p q hp hq).1.symm.trans ((congrArg (target W) ht).trans (hpair s u v hu hv).1)
      have hrs : r = s := (hP r p hp).2.2.2.symm.trans
        ((congrArg (fun n : ℕ => (n : ZMod W)) heq).trans (hP s u hu).2.2.2)
      have hqv : q = v := by omega
      subst s u v
      rfl
  simp only [source, dest, card_sigma, card_product] at hcard
  exact_mod_cast hcard

end PreGcd
