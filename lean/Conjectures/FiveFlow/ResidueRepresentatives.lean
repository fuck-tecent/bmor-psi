import Mathlib

theorem Conjectures.FiveFlow.ResidueRepresentatives : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Rep : (E → K) → (E → ℤ) → Prop := fun f r => ∀ e, 1 ≤ |r e| ∧ |r e| ≤ 4 ∧ (r e : K) = f e
    (∀ f, Circ t h f → (∀ e, f e ≠ 0) → (∃ r, Rep f r) ∧ (∀ r, Rep f r → ∀ x, (5 : ℤ) ∣ ZI t h r x))) := by
  classical
  intro V E _ _ _ _ t h K ZI BI Circ Rep f hf hn
  constructor
  · refine ⟨fun e => ((f e : ZMod 5).val : ℤ), ?_⟩
    intro e
    have hv := ZMod.val_lt (f e : ZMod 5)
    have hn' : (f e : ZMod 5).val ≠ 0 := by
      intro h0
      apply hn e
      simpa only [h0, Nat.cast_zero] using (ZMod.natCast_zmod_val (f e : ZMod 5)).symm
    dsimp only
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    refine ⟨by omega, by omega, ?_⟩
    change (((f e : ZMod 5).val : ℤ) : ZMod 5) = f e
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · intro r hr x
    have hc : ((ZI t h r x : ℤ) : ZMod 5) = BI t h f x := by
      dsimp only [ZI, BI]
      rw [Int.cast_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [Int.cast_sub, apply_ite (fun z : ℤ => (z : ZMod 5)),
        apply_ite (fun z : ℤ => (z : ZMod 5)), Int.cast_zero, (hr e).2.2]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp (hc.trans (hf x))
