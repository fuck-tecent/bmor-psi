import Mathlib

theorem Conjectures.FiveFlow.ChargeDrop : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Path : (E → Prop) → (E → Prop) → V → V → (E → ℤ) → Prop := fun p q x y w => (∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e)) ∧ ∀ v, ZI t h w v = (if x = v then 1 else 0) - (if y = v then 1 else 0)
    let Rep : (E → K) → (E → ℤ) → Prop := fun f r => ∀ e, 1 ≤ |r e| ∧ |r e| ≤ 4 ∧ (r e : K) = f e
    let Cost : (E → ℤ) → ℕ := fun r => ∑ v, (ZI t h r v).natAbs
    (∀ f r x y w, Circ t h f → Rep f r → 0 < ZI t h r x → ZI t h r y < 0 → Path (fun e => 0 < r e) (fun e => r e < 0) x y w → Cost (fun e => r e - 5*w e) + 10 = Cost r)) := by
  classical
  intro V E _ _ _ _ t h K ZI BI Circ Path Rep Cost f r x y w hf hr hx_pos hy_neg hw
  have hxy : x ≠ y := by rintro rfl; omega
  have hdvd : ∀ v, (5 : ℤ) ∣ ZI t h r v := by
    intro v
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (ZI t h r v) 5).mp
    have hcast : ((ZI t h r v : ℤ) : K) = BI t h f v := by
      dsimp only [ZI, BI]
      push_cast
      refine Finset.sum_congr rfl fun e _ => ?_
      have hre : (r e : K) = f e := (hr e).2.2
      by_cases ht : t e = v <;> by_cases hh : h e = v <;> simp [ht, hh, hre]
    rw [hcast, hf v]
  have hx5 : 5 ≤ ZI t h r x := by obtain ⟨k, hk⟩ := hdvd x; omega
  have hy5 : ZI t h r y ≤ -5 := by obtain ⟨k, hk⟩ := hdvd y; omega
  let u : E → ℤ := fun e => r e - 5 * w e
  have hZI_u : ∀ v, ZI t h u v = ZI t h r v - 5 * ((if x = v then 1 else 0) - (if y = v then 1 else 0)) := by
    intro v
    rw [← hw.2 v]
    dsimp only [ZI, u]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases ht : t e = v <;> by_cases hh : h e = v <;> simp [ht, hh] <;> ring
  have hpoint : ∀ v : V,
      (ZI t h u v).natAbs + ((if v = x then 5 else 0) + (if v = y then 5 else 0)) = (ZI t h r v).natAbs := by
    intro v
    have hv := hZI_u v
    by_cases hvx : v = x
    · rw [hvx] at hv ⊢
      simp only [ite_true, hxy, hxy.symm, ite_false] at hv ⊢
      rw [hv]; omega
    · by_cases hvy : v = y
      · rw [hvy] at hv ⊢
        simp only [ite_true, hxy, hxy.symm, ite_false] at hv ⊢
        rw [hv]; omega
      · simp only [Ne.symm hvx, Ne.symm hvy, hvx, hvy, ite_false] at hv ⊢
        rw [hv]; simp
  dsimp only [Cost]
  have hsum := Finset.sum_congr rfl (fun v (_ : v ∈ Finset.univ) => hpoint v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  omega
