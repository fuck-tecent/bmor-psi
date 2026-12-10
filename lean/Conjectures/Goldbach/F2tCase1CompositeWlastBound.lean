import Mathlib

theorem Conjectures.Goldbach.F2tCase1CompositeWlastBound : (∀ (t : ℕ) (W g : Polynomial (ZMod 2)),
      W.Monic → 1 ≤ W.natDegree →
      (@Finset.filter (Fin t → ZMod 2)
          (fun c : Fin t → ZMod 2 => W ∣ g * (∑ i : Fin t, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)))
          (Classical.decPred _) Finset.univ).card
        = 2 ^ max 0 (t - (W / GCDMonoid.gcd W g).natDegree) ∧
      (∀ (C k : ℕ) (π : Polynomial (ZMod 2)),
        1 ≤ k → π.Monic → C * k < π.natDegree →
        (2 : ℝ) ^ (C * k + 1) ≤ (2 : ℝ) ^ π.natDegree)) := by
  classical
  intro t W g hW _
  let F := ZMod 2
  let P := Polynomial F
  let G := GCDMonoid.gcd W g
  let D := W / G
  let m := t - D.natDegree
  have hg : G ∣ W := gcd_dvd_left W g
  have hG0 : G ≠ 0 := by
    intro h
    rw [h, zero_dvd_iff] at hg
    exact hW.ne_zero hg
  have hGD : G * D = W := EuclideanDomain.mul_div_cancel' hG0 hg
  have hD0 : D ≠ 0 := by
    intro h
    rw [h, mul_zero] at hGD
    exact hW.ne_zero hGD.symm
  have div_iff (b : P) : W ∣ g * b ↔ D ∣ b := by
    rw [← dvd_gcd_mul_iff_dvd_mul]
    change W ∣ G * b ↔ D ∣ b
    rw [← hGD, mul_dvd_mul_iff_left hG0]
  have degree_iff (q : P) : D * q ∈ Polynomial.degreeLT F t ↔
      q ∈ Polynomial.degreeLT F m := by
    by_cases hq : q = 0
    · simp [hq]
    · rw [Polynomial.mem_degreeLT, Polynomial.mem_degreeLT,
        ← Polynomial.natDegree_lt_iff_degree_lt (mul_ne_zero hD0 hq),
        ← Polynomial.natDegree_lt_iff_degree_lt hq, Polynomial.natDegree_mul hD0 hq]
      dsimp [m]
      omega
  refine ⟨?_, ?_⟩
  · let e := Polynomial.degreeLTEquiv F t
    let box (x : Fin t → F) : P := ∑ i, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)
    have hbox (x : Fin t → F) : (↑(e.symm x) : P) = box x := by
      change (∑ i : Fin t, Polynomial.monomial (i : ℕ) (x i)) =
        ∑ i : Fin t, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)
      exact Finset.sum_congr rfl fun _ _ => Polynomial.C_mul_X_pow_eq_monomial.symm
    let S := Finset.univ.filter (fun x : Fin t → F => W ∣ g * box x)
    let mulD (q : Polynomial.degreeLT F m) : Polynomial.degreeLT F t :=
      ⟨D * q.val, (degree_iff q.val).mpr q.property⟩
    let toS (q : Polynomial.degreeLT F m) : ↥S := ⟨e (mulD q), by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, (div_iff _).mpr ?_⟩
      rw [← hbox, e.symm_apply_apply]
      exact dvd_mul_right D q.val⟩
    have hbij : Function.Bijective toS := by
      constructor
      · intro q r hqr
        have hmul := congrArg (fun z : Polynomial.degreeLT F t => (z : P))
          (e.injective (congrArg Subtype.val hqr))
        exact Subtype.ext (mul_left_cancel₀ hD0 hmul)
      · intro x
        obtain ⟨q, hq⟩ := (div_iff _).mp (Finset.mem_filter.mp x.property).2
        have hm : q ∈ Polynomial.degreeLT F m := (degree_iff q).mp (by
          rw [← hq, ← hbox]
          exact (e.symm x.val).property)
        refine ⟨⟨q, hm⟩, Subtype.ext ?_⟩
        change e (mulD ⟨q, hm⟩) = x.val
        apply e.symm.injective
        rw [e.symm_apply_apply]
        exact Subtype.ext (hq.symm.trans (hbox x.val).symm)
    change S.card = _
    rw [Nat.zero_max, ← Fintype.card_coe, ← Nat.card_eq_fintype_card,
      ← Nat.card_congr (Equiv.ofBijective _ hbij),
      Nat.card_congr (Polynomial.degreeLTEquiv F m).toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
    simp [F, m, D, G, ZMod.card]
  · intro C k π _ _ h
    exact pow_le_pow_right₀ (by norm_num) h
