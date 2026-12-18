import Mathlib

private theorem shiftGram : (by
  classical
  exact ∀ (q : ℕ) [NeZero q] (f : (ZMod q)ˣ → ℝ),
    let S := fun χ : DirichletCharacter ℂ q =>
      ∑ a : (ZMod q)ˣ, (f a : ℂ) * χ (a : ZMod q)
    let T := fun ξ : DirichletCharacter ℂ q =>
      ∑ χ : DirichletCharacter ℂ q, S (ξ * χ) * star (S χ)
    ∀ ξ : DirichletCharacter ℂ q,
      T ξ = (q.totient : ℂ) *
        ∑ a : (ZMod q)ˣ, ((f a ^ 2 : ℝ) : ℂ) * ξ (a : ZMod q)) := by
  classical
  intro q hq f S T ξ
  have h (a b : (ZMod q)ˣ) (χ : DirichletCharacter ℂ q) :
      (f a : ℂ) * (ξ * χ) (a : ZMod q) * star ((f b : ℂ) * χ (b : ZMod q)) =
      ((f a : ℂ) * f b * ξ (a : ZMod q)) *
        (χ ((b : ZMod q)⁻¹) * χ (a : ZMod q)) := by
    rw [MulChar.mul_apply, star_mul, MulChar.star_apply', MulChar.inv_apply,
      Ring.inverse_unit, ZMod.inv_coe_unit, Complex.star_def, Complex.conj_ofReal]
    ring
  simp only [T, S, star_sum, Finset.sum_mul, Finset.mul_sum, h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ
    (Units.isUnit _) _, Units.val_inj]
  simp [mul_ite, Complex.ofReal_pow]
  ring

private def gFourier {q : ℕ} [NeZero q] (f : (ZMod q)ˣ → ℝ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ a : (ZMod q)ˣ, (f a : ℂ) * χ (a : ZMod q)

private theorem gParseval {q : ℕ} [NeZero q] (f : (ZMod q)ˣ → ℝ) :
    (∑ χ : DirichletCharacter ℂ q, Complex.normSq (gFourier f χ)) =
      (q.totient : ℝ) * ∑ a, f a ^ 2 := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, ← Complex.mul_conj, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  simpa only [gFourier, one_mul, MulChar.one_apply_coe, mul_one, Complex.star_def]
    using shiftGram q f 1

private theorem pairGram {q : ℕ} [NeZero q] (f : (ZMod q)ˣ → ℝ) : (by
  classical
  exact (∑ a, ∑ b, (f a ^ 2 - f b ^ 2) ^ 2) / (2 * (q.totient : ℝ)) =
    (∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
      Complex.normSq (∑ χ : DirichletCharacter ℂ q,
        gFourier f (ξ * χ) * star (gFourier f χ))) / (q.totient : ℝ) ^ 3) := by
  classical
  let g := fun a => f a ^ 2
  have ht (ξ : DirichletCharacter ℂ q) :
      (∑ χ : DirichletCharacter ℂ q, gFourier f (ξ * χ) * star (gFourier f χ)) =
      (q.totient : ℂ) * gFourier g ξ := shiftGram q f ξ
  have h1 : gFourier g 1 = ((∑ a, g a : ℝ) : ℂ) := by
    simp only [gFourier, MulChar.one_apply_coe, mul_one, Complex.ofReal_sum]
  have hn : Complex.normSq (q.totient : ℂ) = (q.totient : ℝ) ^ 2 := by
    rw [← Complex.ofReal_natCast, Complex.normSq_ofReal, sq]
  have hpos : (q.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  simp only [ht, map_mul, hn, ← Finset.mul_sum]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), gParseval, h1, Complex.normSq_ofReal]
  simp only [g, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    ZMod.card_units_eq_totient, nsmul_eq_mul]
  field_simp
  ring

private theorem repSum {q : ℕ} [NeZero q] (F : ZMod q → ℝ) :
    (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q), F a) =
      ∑ a : (ZMod q)ˣ, F a := by
  classical
  refine Finset.sum_bij (fun a ha =>
    ((ZMod.isUnit_iff_coprime a q).mpr (Finset.mem_filter.mp ha).2).unit)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb hab
    have he : (a : ZMod q) = (b : ZMod q) := congrArg Units.val hab
    rw [ZMod.natCast_eq_natCast_iff'] at he
    obtain ⟨ha1, haq⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    obtain ⟨hb1, hbq⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
    rcases haq.eq_or_lt with rfl | ha'
    · rcases hbq.eq_or_lt with rfl | hb'
      · rfl
      · rw [Nat.mod_self, Nat.mod_eq_of_lt hb'] at he
        omega
    · rw [Nat.mod_eq_of_lt ha'] at he
      rcases hbq.eq_or_lt with rfl | hb'
      · rw [Nat.mod_self] at he
        omega
      · rwa [Nat.mod_eq_of_lt hb'] at he
  · intro u _
    obtain ⟨a, ha, he⟩ : ∃ a ∈ Finset.Icc 1 q, (a : ZMod q) = (u : ZMod q) := by
      by_cases hu : (u : ZMod q).val = 0
      · refine ⟨q, Finset.mem_Icc.mpr ⟨NeZero.pos q, le_rfl⟩, ?_⟩
        have hv := ZMod.natCast_zmod_val (u : ZMod q)
        rw [hu, Nat.cast_zero] at hv
        exact (ZMod.natCast_self q).trans hv
      · exact ⟨_, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hu, (ZMod.val_lt _).le⟩,
          ZMod.natCast_zmod_val _⟩
    have hcp := (ZMod.isUnit_iff_coprime a q).mp (he.symm ▸ u.isUnit : IsUnit (a : ZMod q))
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hcp⟩, Units.ext he⟩

private theorem charMass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    (∑ a : (ZMod q)ˣ, χ (a : ZMod q)) = if χ = 1 then (q.totient : ℂ) else 0 := by
  classical
  by_cases h : χ = 1
  · subst χ
    simp [MulChar.one_apply_coe, ZMod.card_units_eq_totient]
  rw [ite_eq_right h, ← MulChar.sum_eq_zero_of_ne_one h]
  refine Fintype.sum_of_injective (fun u : (ZMod q)ˣ => (u : ZMod q))
    Units.val_injective _ _ ?_ (fun _ => rfl)
  intro a ha
  exact MulChar.map_nonunit χ (fun hu => ha ⟨hu.unit, rfl⟩)

private theorem pointChar {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (n : ZMod q) (w : ℝ) :
    (∑ a : (ZMod q)ˣ, ((if n = (a : ZMod q) then w else 0 : ℝ) : ℂ) *
      χ (a : ZMod q)) = (w : ℂ) * χ n := by
  classical
  by_cases h : IsUnit n
  · rw [Finset.sum_eq_single h.unit]
    · simp
    · intro b _ hb
      have hn : n ≠ (b : ZMod q) := fun he => hb (Units.ext he.symm)
      simp [hn]
    · simp
  · have hne (a : (ZMod q)ˣ) : n ≠ (a : ZMod q) := fun he => h (he.symm ▸ a.isUnit)
    simp [hne, MulChar.map_nonunit χ h]

theorem Conjectures.EhMomentFrontier.EhR4G1 : (by
  classical
  exact ∀ (x : ℝ) (q : ℕ) [NeZero q], 0 < x →
    let G := (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)
    let e := fun a : ℕ =>
      ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, if n % q = a % q then
        ArithmeticFunction.vonMangoldt n else 0) - x / (q.totient : ℝ)) ^ 2 / x
    let z := fun (r : ℕ) (ρ : DirichletCharacter ℂ r) =>
      ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) * ρ (n : ZMod r)) -
        (if ρ = 1 then (x : ℂ) else 0)) / (Real.sqrt x : ℂ)
    let H := fun (q : ℕ) (v : DirichletCharacter ℂ q → ℂ) =>
      ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        Complex.normSq (∑ χ : DirichletCharacter ℂ q, v (ξ * χ) * star (v χ))
    let m : ℝ := q.totient
    ((∑ a ∈ G, ∑ c ∈ G, (e a - e c) ^ 2) / (2 * m) =
        H q (z q) / m ^ 3) ∧
    ((∑ χ : DirichletCharacter ℂ q, Complex.normSq (z q χ)) =
        m * ∑ a ∈ G, e a) ∧
    (∀ χ : DirichletCharacter ℂ q, z q χ⁻¹ = star (z q χ))) := by
  classical
  intro x q hq hx G e z H m
  let A := fun a : ZMod q =>
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, if (n : ZMod q) = a then
      ArithmeticFunction.vonMangoldt n else 0
  let F := fun a : ZMod q => (A a - x / m) / Real.sqrt x
  let f := fun a : (ZMod q)ˣ => F (a : ZMod q)
  have hm : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have he (a : ℕ) : e a = F (a : ZMod q) ^ 2 := by
    simp only [F, A, div_pow, Real.sq_sqrt hx.le, ZMod.natCast_eq_natCast_iff', e, m]
  have hs (K : ℝ → ℝ) : (∑ a ∈ G, K (e a)) = ∑ a, K (f a ^ 2) := by
    simp_rw [he]
    exact repSum (q := q) (fun a => K (F a ^ 2))
  have hA (χ : DirichletCharacter ℂ q) :
      (∑ a : (ZMod q)ˣ, (A (a : ZMod q) : ℂ) * χ (a : ZMod q)) =
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) *
        χ (n : ZMod q) := by
    simp only [A, Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun n _ => pointChar χ (n : ZMod q) _)
  have hz : z q = gFourier f := by
    funext χ
    have hc : ((x / m : ℝ) : ℂ) * (∑ a : (ZMod q)ˣ, χ (a : ZMod q)) =
        if χ = 1 then (x : ℂ) else 0 := by
      rw [charMass, Complex.ofReal_div]
      simp only [m, Complex.ofReal_natCast]
      split
      · exact div_mul_cancel₀ _ hm
      · exact mul_zero _
    simp only [gFourier, f, F, Complex.ofReal_div, Complex.ofReal_sub,
      div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib]
    rw [Complex.ofReal_div, div_mul_eq_mul_div] at hc
    simp only [z, hA, ← Finset.mul_sum, hc]
    by_cases hχ : χ = 1 <;> simp only [hχ, ↓reduceIte]
  rw [hz]
  refine ⟨?_, ?_, ?_⟩
  · have hrow (y : ℝ) : (∑ c ∈ G, (y - e c) ^ 2) = ∑ b, (y - f b ^ 2) ^ 2 :=
      hs (fun t => (y - t) ^ 2)
    simp_rw [hrow]
    rw [hs (fun y => ∑ b, (y - f b ^ 2) ^ 2)]
    unfold H m
    convert pairGram f using 1
    congr! <;> exact Subsingleton.elim _ _
  · rw [gParseval, hs (fun t => t)]
  · intro χ
    simp only [gFourier, star_sum, star_mul, MulChar.star_apply', Complex.star_def,
      Complex.conj_ofReal, mul_comm]
