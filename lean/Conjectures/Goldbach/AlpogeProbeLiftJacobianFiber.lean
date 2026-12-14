import Mathlib
open Finset

theorem Conjectures.Goldbach.AlpogeProbeLiftJacobianFiber : (by
  classical
  exact
    ∀ N p : ℕ, p.Prime → 2 < p → ∀ k : ℕ, 0 < k →
      ((Finset.range (p^k)).filter fun x => ¬ (p:ℤ) ∣ (x:ℤ)*((N:ℤ)-x)*((N:ℤ)-2*x)).card =
        (p - (if p ∣ N then 1 else 3))*p^(k-1)) := by
  classical
  intro N p hp hp2 k hk
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have ht : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hp2.not_ge (Nat.le_of_dvd (by decide) h)
  let T : Finset (ZMod p) := {0, (N : ZMod p), (N : ZMod p)/2}
  have hc : T.card = if p ∣ N then 1 else 3 := by
    split
    · rename_i h
      simp [T, (ZMod.natCast_eq_zero_iff N p).mpr h]
    · rename_i h
      have hn : (N : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff N p).not.mpr h
      have hd : (N : ZMod p)/2 ≠ 0 := div_ne_zero hn ht
      have he : (N : ZMod p) ≠ (N : ZMod p)/2 := by
        rw [Ne, eq_div_iff ht, mul_two, add_eq_left]
        exact hn
      unfold T
      rw [card_insert_of_notMem (by simp [Ne.symm hn, Ne.symm hd]),
        card_insert_of_notMem (by simp [he]), card_singleton]
  have hf (x : ℕ) :
      (¬ (p:ℤ) ∣ (x:ℤ)*((N:ℤ)-x)*((N:ℤ)-2*x)) ↔ (x:ZMod p) ∉ T := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_ofNat, mul_eq_zero,
      sub_eq_zero, T, mem_insert, mem_singleton, eq_div_iff ht, mul_comm (2:ZMod p)]
    rw [eq_comm (a:=(N:ZMod p)) (b:=(x:ZMod p)),
      eq_comm (a:=(N:ZMod p)) (b:=(x:ZMod p)*2), or_assoc]
  have hbase : ((range p).filter fun x : ℕ => (x : ZMod p) ∉ T).card =
      p - (if p ∣ N then 1 else 3) := by
    have heq : ((range p).filter fun x : ℕ => (x : ZMod p) ∉ T) =
        (univ \ T).image ZMod.val := by
      ext x
      simp only [mem_filter, mem_range, mem_image, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro ⟨h1,h2⟩
        exact ⟨x,h2,ZMod.val_natCast_of_lt h1⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨z.val_lt, by simpa only [ZMod.natCast_zmod_val]⟩
    rw [heq, card_image_of_injective _ (ZMod.val_injective p),
      card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card, hc]
  have hall (m : ℕ) : ((range (m*p)).filter fun x : ℕ => (x : ZMod p) ∉ T).card =
      (p - (if p ∣ N then 1 else 3))*m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, card_filter, sum_range_add, ← card_filter, ih,
        mul_add, mul_one, ← hbase]
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, card_filter]
  have hh : p^k = p^(k-1) * p := by rw [← pow_succ, Nat.sub_add_cancel hk]
  simp only [Finset.bind_def, Finset.pure_def, Finset.sup_singleton_apply]
  letI : DecidableEq ℤ := fun a b => Classical.propDecidable (a = b)
  rw [filter_image, card_image_of_injective _ (by intro a b h; exact Int.ofNat_injective h)]
  simp only [hf, hh]
  exact hall (p^(k-1))
