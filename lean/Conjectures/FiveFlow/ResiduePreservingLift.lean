import Mathlib
import Conjectures.FiveFlow.ReachableUnitCurrent

theorem Conjectures.FiveFlow.ResiduePreservingLift : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let IntGood : (E → V) → (E → V) → (E → ℤ) → Prop := fun t h f => (∀ e, 1 ≤ |f e| ∧ |f e| ≤ 4) ∧ ∀ v, ZI t h f v = 0
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Rep : (E → K) → (E → ℤ) → Prop := fun f r => ∀ e, 1 ≤ |r e| ∧ |r e| ≤ 4 ∧ (r e : K) = f e
    (∀ f, Circ t h f → (∀ e, f e ≠ 0) → ∃ r, IntGood t h r ∧ Rep f r)) := by
  classical
  intro V E _ _ _ _ t h K ZI BI IntGood Circ Rep f hf hn
  let cost := fun r : E → ℤ => ∑ v, (ZI t h r v).toNat
  let P := fun n : ℕ => ∃ r, Rep f r ∧ cost r = n
  have ex : ∃ n, P n := by
    let r := fun e => ((f e).val : ℤ)
    refine ⟨cost r, r, ?_, rfl⟩
    intro e
    have hh := ZMod.val_lt (f e)
    have hh' := (ZMod.val_ne_zero (f e)).mpr (hn e)
    refine ⟨?_, ?_, ?_⟩
    · unfold r; rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega
    · unfold r; rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega
    · unfold r; rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val _
  obtain ⟨r, hr, hmin⟩ := Nat.find_spec ex
  refine ⟨r, ⟨fun e => ⟨(hr e).1, (hr e).2.1⟩, ?_⟩, hr⟩
  let z := ZI t h r
  have hd (v : V) : (5:ℤ) ∣ z v := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change ((ZI t h r v : ℤ) : ZMod 5) = 0
    simp only [ZI, Int.cast_sum, Int.cast_sub, apply_ite Int.cast, Int.cast_zero,
      fun e => (hr e).2.2]
    exact hf v
  have hall : ∑ v, z v = 0 := by
    unfold z ZI
    rw [Finset.sum_comm]
    simp [Finset.sum_sub_distrib]
  suffices h : ¬ ∃ x, 0 < z x by
    push Not at h
    intro v
    exact (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => h i)).mp hall v (Finset.mem_univ _)
  rintro ⟨x,hx⟩
  let p := fun e => 0 < r e
  let q := fun e => r e < 0
  let R := Relation.ReflTransGen (fun u v => ∃ e,
    (p e ∧ t e = u ∧ h e = v) ∨ (q e ∧ h e = u ∧ t e = v))
  have target : ∃ y, R x y ∧ z y < 0 := by
    by_contra! hc
    let S := Finset.univ.filter (R x)
    have hs : 0 < ∑ v ∈ S, z v := Finset.sum_pos'
      (fun v hv => hc v (Finset.mem_filter.mp hv).2)
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩, hx⟩
    apply hs.not_ge
    unfold z ZI
    rw [Finset.sum_comm]
    refine Finset.sum_nonpos fun e _ => ?_
    rw [Finset.sum_sub_distrib, sub_nonpos]
    simp only [Finset.sum_ite_eq]
    split_ifs with ht hh hh
    · exact le_rfl
    · by_contra! he
      exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Relation.ReflTransGen.tail (Finset.mem_filter.mp ht).2 ⟨e, Or.inl ⟨he,rfl,rfl⟩⟩⟩)
    · by_contra! he
      exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Relation.ReflTransGen.tail (Finset.mem_filter.mp hh).2 ⟨e, Or.inr ⟨he,rfl,rfl⟩⟩⟩)
    · exact le_rfl
  obtain ⟨y,hrxy,hy⟩ := target
  obtain ⟨w, hw, hz⟩ := Conjectures.FiveFlow.ReachableUnitCurrent V E t h p q x y hrxy
  let s := fun e => r e - 5*w e
  have rep : Rep f s := by
    intro e
    obtain ⟨ha,hb,he⟩ := hr e
    refine ⟨?_, ?_, ?_⟩
    · unfold s
      have hc : w e = 0 ∨ w e = 1 ∧ 0 < r e ∨ w e = -1 ∧ r e < 0 := hw e
      simp only [abs_eq_max_neg] at ha hb ⊢
      omega
    · unfold s
      have hc : w e = 0 ∨ w e = 1 ∧ 0 < r e ∨ w e = -1 ∧ r e < 0 := hw e
      simp only [abs_eq_max_neg] at ha hb ⊢
      omega
    · change ((r e - 5*w e : ℤ) : ZMod 5) = f e
      have h5 : (5 : ZMod 5) = 0 := by decide
      push_cast
      rw [h5, zero_mul, sub_zero]
      exact he
  have delta (v : V) : ZI t h s v = z v - 5 *
      ((if x = v then 1 else 0) - (if y = v then 1 else 0)) := by
    rw [← hz v]
    unfold z ZI s
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> ring
  have sep : x ≠ y := by rintro rfl; omega
  have hx5 := hd x
  have hy5 := hd y
  have lt : cost s < cost r := by
    change (∑ v, (ZI t h s v).toNat) < ∑ v, (z v).toNat
    apply Finset.sum_lt_sum
    · intro v _
      rw [delta]
      by_cases he : y = v
      · subst v; simp [sep]; omega
      · simp only [ite_eq_right he]; split <;> omega
    · refine ⟨x, Finset.mem_univ _, ?_⟩
      rw [delta, ite_eq_left rfl, ite_eq_right (Ne.symm sep)]
      omega
  exact lt.not_ge (hmin.trans_le (Nat.find_min' ex ⟨s,rep,rfl⟩))
