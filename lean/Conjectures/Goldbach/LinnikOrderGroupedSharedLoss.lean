import Mathlib

open Finset

theorem Conjectures.Goldbach.LinnikOrderGroupedSharedLoss : (by
  classical
  exact
    ∀ u J : ℕ, Odd u → 1 ≤ J → 2^J < u →
      let I := Finset.Icc 1 J
      let D := fun k : ℕ => ((u-2^k).primeFactors.filter fun p =>
        ∃ i ∈ I, i ≠ k ∧ p ∣ (u-2^i)).prod id
      (∏ k ∈ I, D k) ≤ 2^(∑ d ∈ Finset.Ico 1 J, (J+d))) := by
  classical
  intro u J hu _ hJ I D
  let S := fun k : ℕ => (u-2^k).primeFactors.filter fun p =>
    ∃ i ∈ I, i ≠ k ∧ p ∣ (u-2^i)
  let P := I.biUnion S
  let ord := fun p : ℕ => orderOf (2 : ZMod p)
  let hits := fun p : ℕ => I.filter fun k => p ∈ S k
  have hpow (k) (hk : k ∈ I) : 2^k ≤ u :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (mem_Icc.mp hk).2).trans hJ.le
  have info (p) (hp : p ∈ P) :
      p.Prime ∧ ord p ∈ Ico 1 J ∧ (hits p).card ≤ J / ord p + 1 := by
    obtain ⟨k,hk,hpk⟩ := mem_biUnion.mp hp
    obtain ⟨hpk, i, hi, hne, hpi⟩ := mem_filter.mp hpk
    obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp hpk
    have hc : Nat.Coprime 2 p := by
      apply Nat.Coprime.symm
      rw [hpr.coprime_iff_not_dvd]
      intro h
      rcases (Nat.dvd_prime Nat.prime_two).mp h with h1|h2
      · exact hpr.ne_one h1
      subst p
      have he : 2 ∣ 2^k := dvd_pow_self 2 (by have := (mem_Icc.mp hk).1; omega)
      exact Nat.not_even_iff_odd.mpr hu (even_iff_two_dvd.mpr
        ((Nat.dvd_sub_iff_left (hpow k hk) he).mp hdiv))
    let : Fact p.Prime := ⟨hpr⟩
    have hf : IsOfFinOrder (2 : ZMod p) := by
      apply IsUnit.isOfFinOrder
      simpa using (ZMod.isUnit_iff_coprime 2 p).mpr hc
    have hit (j) (hj : j ∈ I) (h : p ∣ u-2^j) : (2 : ZMod p)^j = u := by
      have hm := (Nat.modEq_iff_dvd' (hpow j hj)).mpr h
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
    have hm : i ≡ k [MOD ord p] :=
      hf.pow_eq_pow_iff_modEq.mp ((hit i hi hpi).trans (hit k hk hdiv).symm)
    refine ⟨hpr, mem_Ico.mpr ⟨orderOf_pos_iff.mpr hf, ?_⟩, ?_⟩
    · by_contra! hn
      have := mem_Icc.mp hi
      have := mem_Icc.mp hk
      apply hne
      apply hm.eq_of_abs_lt
      rw [abs_lt]
      omega
    · have he (j) (hj : j ∈ hits p) : (2 : ZMod p)^j = u :=
        hit j (mem_filter.mp hj).1
          (Nat.mem_primeFactors.mp (mem_filter.mp (mem_filter.mp hj).2).1).2.1
      rw [← card_range (J / ord p + 1)]
      apply card_le_card_of_injOn (fun j => j / ord p)
      · intro j hj
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
          (mem_Icc.mp (mem_filter.mp hj).1).2))
      · intro j hj l hl heq
        have hr : Nat.mod j (ord p) = Nat.mod l (ord p) :=
          hf.pow_eq_pow_iff_modEq.mp ((he j hj).trans (he l hl).symm)
        change j / ord p = l / ord p at heq
        have hh := Nat.div_add_mod j (ord p)
        rw [heq] at hh
        exact hh.symm.trans ((congrArg (fun t => ord p * (l / ord p) + t) hr).trans (Nat.div_add_mod l (ord p)))
  have rearr : (∏ k ∈ I, D k) = ∏ p ∈ P, p ^ (hits p).card := by
    calc
      _ = ∏ k ∈ I, ∏ p ∈ P, if p ∈ S k then p else 1 := by
        refine prod_congr rfl fun k hk => ?_
        have hs : S k ⊆ P := fun p hp => mem_biUnion.mpr ⟨k,hk,hp⟩
        rw [prod_ite_mem P (S k) (fun p => p), inter_eq_right.mpr hs]
        rfl
      _ = _ := by
        rw [prod_comm]
        refine prod_congr rfl fun p _ => ?_
        rw [← prod_filter, prod_const]
  rw [rearr, ← prod_fiberwise_of_maps_to
    (show ∀ p ∈ P, ord p ∈ Ico 1 J from fun p hp => (info p hp).2.1),
    ← prod_pow_eq_pow_sum]
  refine prod_le_prod fun d hd => ?_
  have hd1 : 1 < 2^d := Nat.one_lt_two_pow (by have := (mem_Ico.mp hd).1; omega)
  let T := P.filter fun p => ord p = d
  have hs : T ⊆ (2^d-1).primeFactors := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    refine Nat.mem_primeFactors.mpr ⟨(info p hp).1, ?_, by omega⟩
    apply (Nat.modEq_iff_dvd' hd1.le).mp
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [← he]
    simp [ord, pow_orderOf_eq_one]
  have ht : (∏ p ∈ T, p) ≤ 2^d :=
    (Nat.le_of_dvd (by omega : 0 < 2^d-1)
      ((prod_dvd_prod_of_subset _ _ (fun p => p) hs).trans
        (Nat.prod_primeFactors_dvd _))).trans (Nat.sub_le _ _)
  calc
    _ ≤ ∏ p ∈ T, p ^ (J / d + 1) := by
      refine prod_le_prod fun p hp => ?_
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      exact Nat.pow_le_pow_right (info p hp).1.pos (he ▸ (info p hp).2.2)
    _ ≤ (2^d)^(J / d + 1) := by rw [prod_pow]; exact Nat.pow_le_pow_left ht _
    _ ≤ 2^(J+d) := by
      rw [← pow_mul, Nat.mul_add, Nat.mul_one]
      exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (Nat.mul_div_le J d) _)
