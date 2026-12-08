import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient

theorem Conjectures.Goldbach.R20ZmodUnitPairCountTwoPower : (by
    classical
    exact ∀ (k : ℕ) [NeZero (2 ^ k)] (c : ZMod (2 ^ k)),
      ((Finset.univ : Finset (ZMod (2 ^ k) × ZMod (2 ^ k))).filter
        (fun x => IsUnit x.1 ∧ IsUnit x.2 ∧ x.1 + x.2 = c)).card =
      if Even c then 2 ^ (k - 1) else 0) := by
  classical
  intro k _ c
  rcases k with _ | m
  · have : Subsingleton (ZMod (2 ^ 0)) := by
      change Subsingleton (ZMod 1)
      infer_instance
    have hc : Even c := ⟨c, Subsingleton.elim _ _⟩
    simp only [hc, ite_true, Nat.zero_sub, pow_zero]
    have hset :
        ((Finset.univ : Finset (ZMod (2 ^ 0) × ZMod (2 ^ 0))).filter
          (fun x => IsUnit x.1 ∧ IsUnit x.2 ∧ x.1 + x.2 = c)) = Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hx1 : x.1 = 1 := Subsingleton.elim _ _
      have hx2 : x.2 = 1 := Subsingleton.elim _ _
      exact ⟨hx1 ▸ isUnit_one, hx2 ▸ isUnit_one, Subsingleton.elim _ _⟩
    rw [hset]
    rfl
  · set f : ZMod (2 ^ (m + 1)) →+* ZMod 2 :=
      ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero m)) (ZMod 2)
    have hf_val : ∀ x : ZMod (2 ^ (m + 1)), f x = (x.val : ZMod 2) := by
      intro x
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      exact map_natCast f x.val
    have hunit_iff : ∀ u : ZMod (2 ^ (m + 1)), IsUnit u ↔ f u = 1 := by
      intro u
      rw [hf_val u]
      have hcop : IsUnit u ↔ Nat.Coprime u.val (2 ^ (m + 1)) := by
        constructor
        · intro hu
          have h := ZMod.val_coe_unit_coprime hu.unit
          simpa using h
        · intro h
          have hu := (ZMod.unitOfCoprime u.val h).isUnit
          simpa [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val] using hu
      rw [hcop, Nat.coprime_pow_right_iff (Nat.succ_pos m), Nat.coprime_two_right]
      constructor
      · rintro ⟨a, ha⟩
        rw [ha, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        have h2 : (2 : ZMod 2) = 0 := by decide
        rw [h2, zero_mul, zero_add]
      · intro h1
        have hne : (u.val : ZMod 2) ≠ 0 := by rw [h1]; decide
        have hndvd : ¬ (2 ∣ u.val) := by
          intro h
          exact hne ((ZMod.natCast_eq_zero_iff u.val 2).mpr h)
        exact Nat.odd_iff.mpr (by omega)
    have heven_iff : ∀ x : ZMod (2 ^ (m + 1)), Even x ↔ f x = 0 := by
      intro x
      constructor
      · rintro ⟨r, rfl⟩
        rw [map_add, ← two_mul]
        have h2 : (2 : ZMod 2) = 0 := by decide
        rw [h2, zero_mul]
      · intro h0
        rw [hf_val x, ZMod.natCast_eq_zero_iff] at h0
        rcases h0 with ⟨a, ha⟩
        refine ⟨(a : ZMod (2 ^ (m + 1))), ?_⟩
        rw [← ZMod.natCast_zmod_val x, ha, Nat.cast_mul, Nat.cast_ofNat, two_mul]
    by_cases hc : Even c
    · simp only [hc, ite_true, Nat.add_sub_cancel]
      have hfc : f c = 0 := (heven_iff c).mp hc
      have htot : Nat.totient (2 ^ (m + 1)) = 2 ^ m := by
        rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos m)]
        simp
      rw [← htot, ← ZMod.card_units_eq_totient (2 ^ (m + 1))]
      refine Finset.card_bij (fun (x : ZMod (2 ^ (m + 1)) × ZMod (2 ^ (m + 1))) (hx : x ∈ _) =>
          (Finset.mem_filter.mp hx).2.1.unit) ?_ ?_ ?_
      · intro _ _
        exact Finset.mem_univ _
      · intro x1 hx1 x2 hx2 heq
        have h1 : x1.1 = x2.1 := by
          have := congrArg Units.val heq
          simpa using this
        have hx1s : x1.1 + x1.2 = c := (Finset.mem_filter.mp hx1).2.2.2
        have hx2s : x2.1 + x2.2 = c := (Finset.mem_filter.mp hx2).2.2.2
        have h2 : x1.2 = x2.2 := by
          have := hx1s.trans hx2s.symm
          rw [h1] at this
          exact add_left_cancel this
        exact Prod.ext h1 h2
      · intro u _
        have hcu : IsUnit (c - (u : ZMod (2 ^ (m + 1)))) := by
          rw [hunit_iff, map_sub, hfc, (hunit_iff (u : ZMod (2 ^ (m + 1)))).mp u.isUnit]
          decide
        refine ⟨((u : ZMod (2 ^ (m + 1))), c - (u : ZMod (2 ^ (m + 1)))), ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit, hcu, add_sub_cancel _ _⟩
        · ext
          rfl
    · simp only [hc, ite_false, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ ⟨hu1, hu2, hsum⟩
      apply hc
      rw [heven_iff, ← hsum, map_add, (hunit_iff x.1).mp hu1, (hunit_iff x.2).mp hu2]
      decide
