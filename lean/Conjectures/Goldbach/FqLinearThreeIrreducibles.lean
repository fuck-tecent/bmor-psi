import Mathlib

theorem fqLinearThree_f3Irred : ∀ f : Polynomial (ZMod 3), f.Monic → f.natDegree ≤ 2 →
      (Irreducible f ↔ f = Polynomial.X ∨ f = Polynomial.X + 1 ∨ f = Polynomial.X + 2 ∨
        f = Polynomial.X ^ 2 + 1 ∨ f = Polynomial.X ^ 2 + Polynomial.X + 2 ∨
        f = Polynomial.X ^ 2 + 2 * Polynomial.X + 2) := by
  intro f hmon hdeg
  have key : ∀ T : Polynomial (ZMod 3), T.natDegree ≤ 2 →
      (f = T ↔ f.coeff 0 = T.coeff 0 ∧ f.coeff 1 = T.coeff 1 ∧ f.coeff 2 = T.coeff 2) := by
    intro T hT
    constructor
    · rintro rfl
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h0, h1, h2⟩
      ext n
      match n with
      | 0 => exact h0
      | 1 => exact h1
      | 2 => exact h2
      | n + 3 =>
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  rw [key Polynomial.X (by compute_degree!), key (Polynomial.X + 1) (by compute_degree!),
    key (Polynomial.X + 2) (by compute_degree!), key (Polynomial.X ^ 2 + 1) (by compute_degree!),
    key (Polynomial.X ^ 2 + Polynomial.X + 2) (by compute_degree!),
    key (Polynomial.X ^ 2 + 2 * Polynomial.X + 2) (by compute_degree!)]
  simp [Polynomial.coeff_X, Polynomial.coeff_one]
  have hlead := hmon.coeff_natDegree
  obtain h0 | h1 | h2 : f.natDegree = 0 ∨ f.natDegree = 1 ∨ f.natDegree = 2 := by omega
  · have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon h0
    have hirr : ¬ Irreducible f := by
      rw [hf1]
      exact not_irreducible_one
    rw [h0] at hlead
    have e1 : f.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have e2 : f.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [iff_false_intro hirr, hlead, e1, e2]
    decide
  · have hirr : Irreducible f := by
      apply Polynomial.irreducible_of_degree_eq_one
      rw [Polynomial.degree_eq_natDegree hmon.ne_zero, h1]
      rfl
    rw [h1] at hlead
    have e2 : f.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [iff_true_intro hirr, hlead, e2]
    generalize f.coeff 0 = a
    revert a
    decide
  · rw [h2] at hlead
    have hirr : Irreducible f ↔ ∀ x : ZMod 3, f.coeff 0 + f.coeff 1 * x + x ^ 2 ≠ 0 := by
      rw [hmon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
        Multiset.eq_zero_iff_forall_notMem]
      apply forall_congr'
      intro x
      rw [Polynomial.mem_roots hmon.ne_zero, Polynomial.IsRoot.def,
        Polynomial.eval_eq_sum_range, h2]
      simp [Finset.sum_range_succ, hlead]
    rw [hirr, hlead]
    generalize f.coeff 0 = a
    generalize f.coeff 1 = b
    revert a b
    decide

theorem fqLinearThree_quad (p : Polynomial (ZMod 3)) (hp : p.Monic) (hd : p.natDegree ≤ 2)
    (h : p = Polynomial.X ^ 2 + 1 ∨ p = Polynomial.X ^ 2 + Polynomial.X + 2 ∨
      p = Polynomial.X ^ 2 + 2 * Polynomial.X + 2) : Irreducible p := by
  rw [fqLinearThree_f3Irred p hp hd]
  right; right; right
  exact h

theorem fqLinearThree_coeff {R : Type*} [Semiring R] (p : Polynomial R) (D : ℕ) (hp : p.Monic)
    (hle : p.natDegree ≤ D) : p.coeff D = if p.natDegree = D then 1 else 0 := by
  split_ifs with h
  · rw [← h]
    exact hp.coeff_natDegree
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hle h)

theorem fqLinearThree_cases : ∀ e : ZMod 3, e = 0 ∨ e = 1 ∨ e = 2 := by decide

theorem Conjectures.Goldbach.FqLinearThreeIrreducibles : (by
    classical
    exact ∀ (q : ℕ) [Fact q.Prime] (f : Polynomial (ZMod q)), f.Monic → f.natDegree = 1 →
      ((∃ g h k : Polynomial (ZMod q), g.Monic ∧ h.Monic ∧ k.Monic ∧
          Irreducible g ∧ Irreducible h ∧ Irreducible k ∧ f = g + h + k) ↔
        (q = 2 ∨ q = 3))) := by
  intro q hq f hf hf1
  have hq2 : 2 ≤ q := hq.out.two_le
  have keyn : ∀ n : ℕ, 1 ≤ n → n ≤ 3 → (n : ZMod q) = 0 → q = 2 ∨ q = 3 := by
    intro n h hn h0
    rw [CharP.cast_eq_zero_iff (ZMod q) q] at h0
    have := Nat.le_of_dvd h h0
    omega
  constructor
  · rintro ⟨g, h, k, hg, hh, hk, ig, ih, ik, hsum⟩
    have ag := ig.natDegree_pos
    have ah := ih.natDegree_pos
    have ak := ik.natDegree_pos
    obtain ⟨D, hD⟩ : ∃ D, D = max g.natDegree (max h.natDegree k.natDegree) := ⟨_, rfl⟩
    have hgD : g.natDegree ≤ D := by omega
    have hhD : h.natDegree ≤ D := by omega
    have hkD : k.natDegree ≤ D := by omega
    have hfD : f.natDegree ≤ D := by omega
    have heq : f.coeff D = g.coeff D + h.coeff D + k.coeff D := by
      rw [hsum, Polynomial.coeff_add, Polynomial.coeff_add]
    rw [fqLinearThree_coeff f D hf hfD, fqLinearThree_coeff g D hg hgD,
      fqLinearThree_coeff h D hh hhD, fqLinearThree_coeff k D hk hkD] at heq
    split_ifs at heq <;>
      first
      | omega
      | exact keyn 1 (by norm_num) (by norm_num) (by push_cast; linear_combination heq)
      | exact keyn 1 (by norm_num) (by norm_num) (by push_cast; linear_combination -heq)
      | exact keyn 2 (by norm_num) (by norm_num) (by push_cast; linear_combination heq)
      | exact keyn 2 (by norm_num) (by norm_num) (by push_cast; linear_combination -heq)
      | exact keyn 3 (by norm_num) (by norm_num) (by push_cast; linear_combination heq)
      | exact keyn 3 (by norm_num) (by norm_num) (by push_cast; linear_combination -heq)
  · rintro (rfl | rfl)
    · refine ⟨f, Polynomial.X, Polynomial.X, hf, Polynomial.monic_X, Polynomial.monic_X,
        Polynomial.irreducible_of_degree_eq_one ?_, Polynomial.irreducible_X,
        Polynomial.irreducible_X, ?_⟩
      · rw [Polynomial.degree_eq_natDegree hf.ne_zero, hf1]
        rfl
      · have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
          have := CharP.cast_eq_zero (Polynomial (ZMod 2)) 2
          exact_mod_cast this
        linear_combination (-Polynomial.X) * h2
    · have h3 : (3 : Polynomial (ZMod 3)) = 0 := by
        have := CharP.cast_eq_zero (Polynomial (ZMod 3)) 3
        exact_mod_cast this
      have hfe := hf.eq_X_add_C hf1
      have m1 : (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3)).Monic := by monicity!
      have m2 : (Polynomial.X ^ 2 + Polynomial.X + 2 : Polynomial (ZMod 3)).Monic := by
        monicity!
      have m3 : (Polynomial.X ^ 2 + 2 * Polynomial.X + 2 : Polynomial (ZMod 3)).Monic := by
        monicity!
      have i1 : Irreducible (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3)) :=
        fqLinearThree_quad _ m1 (by compute_degree!) (Or.inl rfl)
      have i2 : Irreducible (Polynomial.X ^ 2 + Polynomial.X + 2 : Polynomial (ZMod 3)) :=
        fqLinearThree_quad _ m2 (by compute_degree!) (Or.inr (Or.inl rfl))
      have i3 : Irreducible (Polynomial.X ^ 2 + 2 * Polynomial.X + 2 : Polynomial (ZMod 3)) :=
        fqLinearThree_quad _ m3 (by compute_degree!) (Or.inr (Or.inr rfl))
      rcases fqLinearThree_cases (f.coeff 0) with e | e | e
      · refine ⟨_, _, _, m2, m2, m3, i2, i2, i3, ?_⟩
        rw [hfe, e, map_zero]
        linear_combination (-Polynomial.X ^ 2 - Polynomial.X - 2) * h3
      · refine ⟨_, _, _, m1, m1, m2, i1, i1, i2, ?_⟩
        rw [hfe, e, map_one]
        linear_combination (-Polynomial.X ^ 2 - 1) * h3
      · refine ⟨_, _, _, m1, m3, m3, i1, i3, i3, ?_⟩
        rw [hfe, e, map_ofNat]
        linear_combination (-Polynomial.X ^ 2 - Polynomial.X - 1) * h3
