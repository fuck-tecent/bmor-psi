import Mathlib

set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.AgfExcunitSanderZmodCoprimeSixIff : by
  classical
  exact ∀ n : ℕ, 2 ≤ n →
    ((∀ a : ZMod n,
        ∃ u v : ZMod n, IsUnit u ∧ IsUnit (1 - u) ∧ IsUnit v ∧ IsUnit (1 - v) ∧ u + v = a) ↔
      (¬ (2 ∣ n) ∧ ¬ (3 ∣ n))) := by
  classical
  intro n hn
  letI : NeZero n := ⟨by omega⟩
  constructor
  · intro h
    obtain ⟨u,v,hu,hu',hv,hv',he⟩ := h 0
    have bad (p : ℕ) (hp : 1 < p) (d : p ∣ n) :
        ∃ x y : ZMod p, x ≠ 0 ∧ 1 - x ≠ 0 ∧ y ≠ 0 ∧ 1 - y ≠ 0 ∧ x + y = 0 := by
      haveI : Fact (1 < p) := ⟨hp⟩
      let f := ZMod.castHom d (ZMod p)
      refine ⟨f u, f v, (hu.map f).ne_zero, ?_, (hv.map f).ne_zero, ?_, ?_⟩
      · simpa using (hu'.map f).ne_zero
      · simpa using (hv'.map f).ne_zero
      · rw [← map_add, he, map_zero]
    constructor
    · intro d
      exact (by decide : ¬ ∃ x y : ZMod 2, x ≠ 0 ∧ 1 - x ≠ 0 ∧ y ≠ 0 ∧ 1 - y ≠ 0 ∧ x + y = 0) (bad 2 (by decide) d)
    · intro d
      exact (by decide : ¬ ∃ x y : ZMod 3, x ≠ 0 ∧ 1 - x ≠ 0 ∧ y ≠ 0 ∧ 1 - y ≠ 0 ∧ x + y = 0) (bad 3 (by decide) d)
  · rintro ⟨h2,h3⟩ a
    have pick (p : ℕ) (hp : p ∈ n.primeFactors) :
        ∃ k : ℕ, (k : ZMod p) ≠ 0 ∧ 1 - (k : ZMod p) ≠ 0 ∧
          (a.val : ZMod p) - k ≠ 0 ∧ 1 - ((a.val : ZMod p) - k) ≠ 0 := by
      obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
      letI : NeZero p := ⟨pr.ne_zero⟩
      have big : 4 < p := by
        by_contra! h
        have lo := pr.two_le
        interval_cases p
        · exact h2 d
        · exact h3 d
        · exact (by decide : ¬ Nat.Prime 4) pr
      let b : ZMod p := a.val
      let s : Finset (ZMod p) := {0,1,b,b-1}
      have bound : s.card ≤ 4 := by
        have aux (x : ZMod p) (t : Finset (ZMod p)) := Finset.card_insert_le x t
        have h := aux 0 {1,b,b-1}
        have j := aux 1 {b,b-1}
        have k := aux b {b-1}
        rw [Finset.card_singleton] at k
        unfold s
        omega
      have ex : ∃ x : ZMod p, x ∉ s := by
        by_contra! allx
        rw [Finset.eq_univ_of_forall allx, Finset.card_univ, ZMod.card] at bound
        omega
      obtain ⟨x,hx⟩ := ex
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
      refine ⟨x.val, ?_⟩
      rw [ZMod.natCast_zmod_val]
      refine ⟨fun e => hx (.inl e), sub_ne_zero.mpr (fun e => hx (.inr (.inl e.symm))),
        sub_ne_zero.mpr (fun e => hx (.inr (.inr (.inl e.symm)))), ?_⟩
      intro e
      apply hx
      right; right; right
      change x = (a.val : ZMod p) - 1
      linear_combination e
    choose! r hr using pick
    obtain ⟨k,hk⟩ := Nat.chineseRemainderOfFinset r id n.primeFactors
      (fun p hp => (Nat.mem_primeFactors.mp hp).1.ne_zero)
      (fun p hp q hq ne => (Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1
        (Nat.mem_primeFactors.mp hq).1).mpr ne)
    have unit (x : ZMod n) (h : ∀ p, ∀ hp : p ∈ n.primeFactors,
        ZMod.castHom (Nat.mem_primeFactors.mp hp).2.1 (ZMod p) x ≠ 0) : IsUnit x := by
      rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
      apply Nat.coprime_of_dvd
      intro p pr dx dn
      apply h p (Nat.mem_primeFactors.mpr ⟨pr,dn,by omega⟩)
      rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
      exact dx
    refine ⟨k,a-k,unit _ ?_,unit _ ?_,unit _ ?_,unit _ ?_,by abel⟩
    all_goals
      intro p hp
      have eq : (k : ZMod p) = (r p : ZMod p) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hk p hp)
      have ha : ZMod.castHom (Nat.mem_primeFactors.mp hp).2.1 (ZMod p) a = (a.val : ZMod p) := by
        conv => lhs; rw [← ZMod.natCast_zmod_val a, map_natCast]
      simp only [map_sub, map_one, map_natCast, ha, eq]
      exact (by obtain ⟨h₁,h₂,h₃,h₄⟩ := hr p hp; assumption)
