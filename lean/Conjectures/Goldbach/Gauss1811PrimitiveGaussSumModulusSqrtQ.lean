import Mathlib

namespace Conjectures.Goldbach.Gauss1811PrimitiveGaussSumModulusSqrtQAux

theorem periodic_mul (q : ℕ) (χ : ℕ → ℂ) (hper : ∀ n : ℕ, χ (n + q) = χ n) (r k : ℕ) :
    χ (r + q * k) = χ r := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : r + q * (k + 1) = (r + q * k) + q := by ring
    rw [h, hper, ih]

theorem periodic_mod (q : ℕ) (χ : ℕ → ℂ) (hper : ∀ n : ℕ, χ (n + q) = χ n) (n : ℕ) :
    χ (n % q) = χ n := by
  have h := periodic_mul q χ hper (n % q) (n / q)
  rw [Nat.mod_add_div] at h
  exact h.symm

noncomputable def toChar (q : ℕ) [NeZero q] (χ : ℕ → ℂ) (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n) (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) : DirichletCharacter ℂ q where
  toFun a := χ a.val
  map_one' := by
    show χ (ZMod.val (1 : ZMod q)) = 1
    have e : (1 : ZMod q) = ((1 : ℕ) : ZMod q) := by simp
    rw [e, ZMod.val_natCast, periodic_mod q χ hper 1, h1]
  map_mul' a b := by
    show χ (ZMod.val (a * b)) = χ (ZMod.val a) * χ (ZMod.val b)
    rw [ZMod.val_mul, periodic_mod q χ hper, hmul]
  map_nonunit' a ha := by
    show χ (ZMod.val a) = 0
    apply hzero
    intro hc
    apply ha
    have h := (ZMod.isUnit_iff_coprime a.val q).mpr hc
    rwa [ZMod.natCast_zmod_val] at h

theorem toChar_apply (q : ℕ) [NeZero q] (χ : ℕ → ℂ) (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n) (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) (n : ℕ) :
    toChar q χ h1 hmul hper hzero (n : ZMod q) = χ n := by
  show χ (ZMod.val (n : ZMod q)) = χ n
  rw [ZMod.val_natCast, periodic_mod q χ hper]

theorem toChar_val (q : ℕ) [NeZero q] (χ : ℕ → ℂ) (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n) (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) (x : ZMod q) :
    toChar q χ h1 hmul hper hzero x = χ x.val := rfl

theorem primitive_of (q : ℕ) [NeZero q] (χ : ℕ → ℂ) (ψ : DirichletCharacter ℂ q)
    (happ : ∀ n : ℕ, ψ (n : ZMod q) = χ n)
    (hprim : ∀ d : ℕ, 1 ≤ d → d ∣ q → d < q →
      ∃ a : ℕ, Nat.Coprime a q ∧ a % d = 1 % d ∧ χ a ≠ 1) : ψ.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  by_contra hne
  have hdvd := DirichletCharacter.conductor_dvd_level ψ
  have hq0 : q ≠ 0 := NeZero.ne q
  have hlt : ψ.conductor < q :=
    lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hdvd) hne
  have hpos : 1 ≤ ψ.conductor := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0] at hdvd
    exact hq0 (Nat.eq_zero_of_zero_dvd hdvd)
  obtain ⟨a, hcop, hmod, hχa⟩ := hprim _ hpos hdvd hlt
  have hft := DirichletCharacter.factorsThrough_conductor ψ
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hdvd] at hft
  have hmem : ZMod.unitOfCoprime a hcop ∈ (ZMod.unitsMap hdvd).ker := by
    rw [MonoidHom.mem_ker]
    apply Units.ext
    have hc : ((a : ℕ) : ZMod ψ.conductor) = 1 := by
      have h := (ZMod.natCast_eq_natCast_iff' a 1 ψ.conductor).mpr hmod
      rwa [Nat.cast_one] at h
    simp [ZMod.unitsMap_def, hc]
  have hker := hft hmem
  rw [MonoidHom.mem_ker] at hker
  have hval : ψ ((a : ℕ) : ZMod q) = 1 := by
    have h := congrArg (fun u : ℂˣ => (u : ℂ)) hker
    simpa [MulChar.coe_toUnitHom] using h
  rw [happ] at hval
  exact hχa hval

theorem zmod_sum (q : ℕ) [NeZero q] (f : ℕ → ℂ) :
    ∑ x : ZMod q, f x.val = ∑ a ∈ Finset.range q, f a := by
  cases q with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n => exact Fin.sum_univ_eq_sum_range f (n + 1)

theorem sum_eq (q : ℕ) [NeZero q] (χ : ℕ → ℂ) (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (ψ : DirichletCharacter ℂ q) (hval : ∀ x : ZMod q, ψ x = χ x.val) :
    ∑ a ∈ Finset.Icc 1 q,
      χ a * Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) / (q : ℝ))) =
      gaussSum ψ ZMod.stdAddChar := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℂ, f = fun a : ℕ =>
      χ a * Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) / (q : ℝ))) := ⟨_, rfl⟩
  have hfa : ∀ a : ℕ, f a =
      χ a * Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) / (q : ℝ))) := fun a => by rw [hf]
  have hfq : f q = f 0 := by
    have h0 := hper 0
    rw [zero_add] at h0
    have e1 : (2 * Real.pi * Complex.I * ((q : ℝ) / (q : ℝ)) : ℂ) = 2 * Real.pi * Complex.I := by
      push_cast
      rw [div_self hq0, mul_one]
    have e2 : (2 * Real.pi * Complex.I * (((0 : ℕ) : ℝ) / (q : ℝ)) : ℂ) = 0 := by
      push_cast
      rw [zero_div, mul_zero]
    rw [hfa, hfa, h0, e1, e2, Complex.exp_two_pi_mul_I, Complex.exp_zero]
  have hI : Finset.Icc 1 q = Finset.Ico 1 (q + 1) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have e := Finset.sum_Ico_consecutive f (Nat.zero_le 1) (by omega : 1 ≤ q + 1)
  have e0 : ∑ i ∈ Finset.Ico 0 1, f i = f 0 := by simp
  have e3 : ∑ i ∈ Finset.Ico 0 (q + 1), f i = ∑ a ∈ Finset.range q, f a + f q := by
    rw [← Finset.range_eq_Ico, Finset.sum_range_succ]
  have h1 : ∑ a ∈ Finset.Icc 1 q, f a = ∑ a ∈ Finset.range q, f a := by
    rw [hI]
    linear_combination e - e0 + e3 + hfq
  have hterm : ∀ x : ZMod q, ψ x * ZMod.stdAddChar x = f x.val := by
    intro x
    rw [hval, ZMod.stdAddChar_apply, ZMod.toCircle_apply, hfa]
    congr 2
    push_cast
    ring
  have h2 : gaussSum ψ ZMod.stdAddChar = ∑ a ∈ Finset.range q, f a := by
    rw [gaussSum, ← zmod_sum q f]
    exact Finset.sum_congr rfl (fun x _ => hterm x)
  rw [h2, ← h1]
  exact Finset.sum_congr rfl (fun a _ => (hfa a).symm)

end Conjectures.Goldbach.Gauss1811PrimitiveGaussSumModulusSqrtQAux

theorem Conjectures.Goldbach.Gauss1811PrimitiveGaussSumModulusSqrtQ : (letI := Classical.propDecidable;
∀ q : ℕ, 2 ≤ q →
  ∀ χ : ℕ → ℂ,
    χ 1 = 1 →
    (∀ m n : ℕ, χ (m * n) = χ m * χ n) →
    (∀ n : ℕ, χ (n + q) = χ n) →
    (∀ n : ℕ, Nat.Coprime n q → ‖χ n‖ = 1) →
    (∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) →
    (∀ d : ℕ, 1 ≤ d → d ∣ q → d < q →
      ∃ a : ℕ, Nat.Coprime a q ∧ a % d = 1 % d ∧ χ a ≠ 1) →
    ‖Finset.sum (Finset.Icc 1 q) (fun a : ℕ =>
      χ a * Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) / (q : ℝ))))‖ =
      Real.sqrt (q : ℝ)) := by
  intro q hq χ h1 hmul hper _ hzero hprim
  have hne : NeZero q := ⟨by omega⟩
  rw [Conjectures.Goldbach.Gauss1811PrimitiveGaussSumModulusSqrtQAux.sum_eq q χ hper (Conjectures.Goldbach.Gauss1811PrimitiveGaussSumModulusSqrtQAux.toChar q χ h1 hmul hper hzero)
    (fun x => Conjectures.Goldbach.Gauss1811PrimitiveGaussSumModulusSqrtQAux.toChar_val q χ h1 hmul hper hzero x)]
  exact DirichletCharacter.norm_gaussSum_stdAddChar
    (Conjectures.Goldbach.Gauss1811PrimitiveGaussSumModulusSqrtQAux.primitive_of q χ _ (fun n => Conjectures.Goldbach.Gauss1811PrimitiveGaussSumModulusSqrtQAux.toChar_apply q χ h1 hmul hper hzero n) hprim)
