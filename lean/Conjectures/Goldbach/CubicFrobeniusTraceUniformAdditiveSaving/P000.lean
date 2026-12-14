import Mathlib

/- Ported and adapted to 4.36.0 from OpenAI Math and contributors. Apache 2.0.
   Arithmetic.EisensteinCoordinates
   Mellin.ExponentialSmoothing
   Mellin.LogProfiles
-/

namespace OAI

open scoped BigOperators

namespace ShortDraft

theorem eisenstein_ring_pid :
    IsPrincipalIdealRing (NumberField.RingOfIntegers (CyclotomicField 3 ℚ)) := by
  let : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  exact IsCyclotomicExtension.Rat.three_pid (CyclotomicField 3 ℚ)

abbrev EisensteinCoordinates := ℤ × ℤ

def eisensteinMul (x y : EisensteinCoordinates) : EisensteinCoordinates :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eisensteinConj (x : EisensteinCoordinates) : EisensteinCoordinates :=
  (x.1 - x.2, -x.2)

def eisensteinNorm (x : EisensteinCoordinates) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

theorem eisenstein_norm_mul (x y : EisensteinCoordinates) :
    eisensteinNorm (eisensteinMul x y) = eisensteinNorm x * eisensteinNorm y := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  dsimp [eisensteinNorm, eisensteinMul]
  ring

theorem eisenstein_norm_conj (x : EisensteinCoordinates) :
    eisensteinNorm (eisensteinConj x) = eisensteinNorm x := by
  rcases x with ⟨a, b⟩
  dsimp [eisensteinNorm, eisensteinConj]
  ring

theorem eisenstein_mul_conj (x : EisensteinCoordinates) :
    eisensteinMul x (eisensteinConj x) = (eisensteinNorm x, 0) := by
  rcases x with ⟨a, b⟩
  apply Prod.ext <;> dsimp [eisensteinNorm, eisensteinConj, eisensteinMul] <;> ring

theorem eisenstein_norm_nonneg (x : EisensteinCoordinates) :
    0 ≤ eisensteinNorm x := by
  rcases x with ⟨a, b⟩
  dsimp [eisensteinNorm]
  nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]

theorem eisenstein_norm_eq_zero_iff (x : EisensteinCoordinates) :
    eisensteinNorm x = 0 ↔ x = (0, 0) := by
  rcases x with ⟨a, b⟩
  dsimp [eisensteinNorm]
  constructor
  · intro h
    have hb : b = 0 := by
      nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
    have ha : a = 0 := by
      subst b
      nlinarith [sq_nonneg a]
    simp [ha, hb]
  · intro h
    simp_all

def DirichletTarget : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    (23 / 24 : ℝ) < s.re → ¬ (χ = 1 ∧ s = 1) →
      DirichletCharacter.LFunction χ s ≠ 0

theorem dirichlet_target_of_one_le_re
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (hs : 1 ≤ s.re) (hprincipal : ¬ (χ = 1 ∧ s = 1)) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  exact χ.LFunction_ne_zero_of_one_le_re (not_and_or.mp hprincipal) hs

theorem dirichletTarget_iff_open_strip :
    DirichletTarget ↔
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
        (23 / 24 : ℝ) < s.re → s.re < 1 →
          DirichletCharacter.LFunction χ s ≠ 0 := by
  constructor
  · intro h q _ χ s h23 _
    apply h q χ s h23
    intro ⟨_, hs⟩
    simp [hs] at *
  · intro h q _ χ s h23 hprincipal
    by_cases hs : s.re < 1
    · exact h q χ s h23 hs
    · exact dirichlet_target_of_one_le_re q χ s (le_of_not_gt hs) hprincipal

theorem cube_index_filter (b : ℕ) :
    (∑ h ∈ b.divisors, (ArithmeticFunction.moebius h : ℤ)) =
      if b = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f b)
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply] at h
  rw [ArithmeticFunction.one_apply] at h
  simpa using h

private lemma square_le_two_squares {x y e : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ e) (h : x ≤ y + e) :
    x ^ 2 ≤ 2 * y ^ 2 + 2 * e ^ 2 := by
  have h₁ : 0 ≤ y + e - x := sub_nonneg.mpr h
  have h₂ : 0 ≤ y + e + x := by nlinarith
  have h₃ := mul_nonneg h₁ h₂
  have h₄ := sq_nonneg (y - e)
  nlinarith

theorem finite_row_extraction {α β : Type*} [DecidableEq α] [DecidableEq β]
    (rows : Finset α) (primes : Finset β) (row : β → α)
    (a : α → ℝ) (a₀ error bound : ℝ)
    (ha₀ : 0 ≤ a₀) (ha : ∀ u, 0 ≤ a u) (herror : 0 ≤ error)
    (hrows : primes.image row ⊆ rows)
    (hinj : Set.InjOn row (primes : Set β))
    (happrox : ∀ p ∈ primes, a₀ ≤ a (row p) + error)
    (hmean : (∑ u ∈ rows, (a u) ^ 2) ≤ bound) :
    (primes.card : ℝ) * a₀ ^ 2 ≤
      2 * bound + 2 * (primes.card : ℝ) * error ^ 2 := by
  have hselected : (∑ p ∈ primes, (a (row p)) ^ 2) ≤ bound := by
    calc
      (∑ p ∈ primes, (a (row p)) ^ 2) =
          ∑ u ∈ primes.image row, (a u) ^ 2 := by
            rw [Finset.sum_image hinj]
      _ ≤ ∑ u ∈ rows, (a u) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hrows (by
          intro u _ _
          positivity)
      _ ≤ bound := hmean
  have hpoint (p : β) (hp : p ∈ primes) :
      a₀ ^ 2 ≤ 2 * (a (row p)) ^ 2 + 2 * error ^ 2 :=
    square_le_two_squares ha₀ (ha _) herror (happrox p hp)
  have hsum :
      (∑ p ∈ primes, a₀ ^ 2) ≤
        ∑ p ∈ primes, (2 * (a (row p)) ^ 2 + 2 * error ^ 2) :=
    Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at hsum
  nlinarith

theorem complex_row_extraction {α β : Type*} [DecidableEq α] [DecidableEq β]
    (rows : Finset α) (primes : Finset β) (row : β → α)
    (A : α → ℂ) (untwisted : α) (error bound : ℝ)
    (herror : 0 ≤ error)
    (hrows : primes.image row ⊆ rows)
    (hinj : Set.InjOn row (primes : Set β))
    (happrox : ∀ p ∈ primes, ‖A untwisted - A (row p)‖ ≤ error)
    (hmean : (∑ u ∈ rows, ‖A u‖ ^ 2) ≤ bound) :
    (primes.card : ℝ) * ‖A untwisted‖ ^ 2 ≤
      2 * bound + 2 * (primes.card : ℝ) * error ^ 2 := by
  apply finite_row_extraction rows primes row (fun u ↦ ‖A u‖)
    ‖A untwisted‖ error bound (norm_nonneg _) (fun u ↦ norm_nonneg _) herror
    hrows hinj ?_ hmean
  intro p hp
  calc
    ‖A untwisted‖ = ‖(A untwisted - A (row p)) + A (row p)‖ := by
      rw [sub_add_cancel]
    _ ≤ ‖A untwisted - A (row p)‖ + ‖A (row p)‖ := norm_add_le _ _
    _ ≤ ‖A (row p)‖ + error := by linarith [happrox p hp]

theorem mean_square_exponent : (21 / 10 : ℚ) - 11 / 60 = 23 / 12 := by
  norm_num

theorem approximation_exponent : (2 : ℚ) - 11 / 30 = 49 / 30 := by
  norm_num

theorem zero_free_of_analytic_identity
    (σ : ℝ) (hσ : σ < 1) (L M W : ℂ → ℂ)
    (hL : AnalyticOnNhd ℂ L {s | σ < s.re})
    (hM : AnalyticOnNhd ℂ M {s | σ < s.re})
    (hW : AnalyticOnNhd ℂ W {s | σ < s.re})
    (heq : ∀ s : ℂ, 1 < s.re → L s * M s = W s)
    (ρ : ℂ) (hρ : σ < ρ.re) (hWρ : W ρ ≠ 0) : L ρ ≠ 0 := by
  have hzeroIn : (2 : ℂ) ∈ {s : ℂ | σ < s.re} := by
    change σ < (2 : ℂ).re
    simpa using lt_trans hσ (show (1 : ℝ) < 2 by norm_num)
  have heventual : (fun s : ℂ => L s * M s) =ᶠ[nhds (2 : ℂ)] W := by
    filter_upwards [((Complex.isOpen_re_gt 1).mem_nhds (by norm_num : (2 : ℂ) ∈
        {s : ℂ | 1 < s.re}))] with s hs
    exact heq s hs
  have hident : Set.EqOn (fun s : ℂ => L s * M s) W {s | σ < s.re} :=
    (hL.mul hM).eqOn_of_preconnected_of_eventuallyEq hW
      ((convex_halfSpace_re_gt σ).isPreconnected) hzeroIn heventual
  intro hLρ
  have hρeq := hident hρ
  change L ρ * M ρ = W ρ at hρeq
  rw [hLρ, zero_mul] at hρeq
  exact hWρ hρeq.symm

theorem zero_free_of_regularized_analytic_identity
    (σ : ℝ) (hσ : σ < 1) (L Lregular M W : ℂ → ℂ)
    (hLregular : AnalyticOnNhd ℂ Lregular {s | σ < s.re})
    (hM : AnalyticOnNhd ℂ M {s | σ < s.re})
    (hW : AnalyticOnNhd ℂ W {s | σ < s.re})
    (hregular : ∀ s : ℂ, σ < s.re → s ≠ 1 →
      Lregular s = (s - 1) * L s)
    (heq : ∀ s : ℂ, 1 < s.re →
      Lregular s * M s = (s - 1) * W s)
    (ρ : ℂ) (hρ : σ < ρ.re) (hρone : ρ ≠ 1)
    (hWρ : W ρ ≠ 0) : L ρ ≠ 0 := by
  have hWregular :
      AnalyticOnNhd ℂ (fun s : ℂ => (s - 1) * W s) {s | σ < s.re} :=
    (analyticOnNhd_id.sub analyticOnNhd_const).mul hW
  have hWregularρ : (ρ - 1) * W ρ ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hρone) hWρ
  have hLregularρ := zero_free_of_analytic_identity σ hσ Lregular M
    (fun s : ℂ => (s - 1) * W s) hLregular hM hWregular heq
    ρ hρ hWregularρ
  rw [hregular ρ hρ hρone] at hLregularρ
  exact (mul_ne_zero_iff.mp hLregularρ).2

theorem two_poisson_scale_substitution
    (K X F B L A C d t J Y g e ge v Li K' X' F' Δ : ℝ)
    (hK : K ≠ 0) (hB : B ≠ 0) (hF : F ≠ 0)
    (hA : A ≠ 0) (hC : C ≠ 0) (hd : d ≠ 0)
    (ht : t ≠ 0) (hJ : J ≠ 0) (he : e ≠ 0)
    (hge : ge ≠ 0) (hv : v ≠ 0) (hL0 : L ≠ 0)
    (hL : L = X / B ^ 3)
    (hLi : Li = L / (A * C * t))
    (hg : g = e * ge)
    (hY : Y = L ^ 2 * B ^ 4 * F ^ 2 * d / (K * C ^ 2 * J))
    (hK' : K' = d * e ^ 2 * Li ^ 2 / (Y * g ^ 2))
    (hX' : X' = Li / (g * v))
    (hF' : F' = J * C * e * v)
    (hΔ : Δ = B * F * A * t * ge) :
    K' = K * J / (Δ ^ 2 * B ^ 2) ∧
      X' * F' = X * F * J / (Δ * B ^ 2) := by
  constructor
  · rw [hK', hLi, hg, hY, hΔ]
    field_simp
  · rw [hX', hF', hLi, hL, hg, hΔ]
    field_simp

theorem two_poisson_budget
    (K X F R B J Δ K' childColumnMass R' : ℝ)
    (hK : 0 ≤ K) (hX : 0 < X) (hF : 0 < F)
    (hB : 0 < B) (hJpos : 0 < J) (hΔpos : 0 < Δ)
    (hJ : J ≤ B ^ 2) (hΔ : B * F ≤ Δ)
    (hK' : K' = K * J / (Δ ^ 2 * B ^ 2))
    (hM' : childColumnMass = X * F * J / (Δ * B ^ 2))
    (hR' : R' ≤ R * Δ) :
    K' * R' / childColumnMass ≤ K * R / (X * F) ∧
      K' ≤ K / (B * F) ^ 2 ∧
      childColumnMass ≤ X * F / (B * F) ∧
      (Δ * B ^ 2 / J) * childColumnMass = X * F := by
  have hB2 : 0 < B ^ 2 := sq_pos_of_pos hB
  have hBF : 0 < B * F := mul_pos hB hF
  have hXF : 0 < X * F := mul_pos hX hF
  have hMpos : 0 < childColumnMass := by rw [hM']; positivity
  have hK'nonneg : 0 ≤ K' := by rw [hK']; positivity
  constructor
  · have hstep : K' * R' ≤ K' * (R * Δ) :=
      mul_le_mul_of_nonneg_left hR' hK'nonneg
    apply (div_le_div_iff₀ hMpos hXF).2
    calc
      K' * R' * (X * F) ≤ K' * (R * Δ) * (X * F) := by
        gcongr
      _ = (K * R / (X * F)) * childColumnMass * (X * F) := by
        rw [hK', hM']
        field_simp
      _ = K * R * childColumnMass := by field_simp
  constructor
  · rw [hK']
    apply (div_le_div_iff₀ (mul_pos (sq_pos_of_pos hΔpos) hB2)
      (sq_pos_of_pos hBF)).2
    have hΔ2 : (B * F) ^ 2 ≤ Δ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hΔ)
        (show 0 ≤ Δ + B * F by positivity)]
    nlinarith [mul_nonneg hK (sub_nonneg.mpr hJ),
      mul_nonneg (mul_nonneg hK (le_of_lt hB2)) (sub_nonneg.mpr hΔ2)]
  constructor
  · rw [hM']
    apply (div_le_div_iff₀ (mul_pos hΔpos hB2) hBF).2
    have hΔBF : B * F ≤ Δ := hΔ
    nlinarith [mul_nonneg (le_of_lt hXF) (sub_nonneg.mpr hJ),
      mul_nonneg (mul_nonneg (le_of_lt hXF) (le_of_lt hB2))
        (sub_nonneg.mpr hΔBF)]
  · rw [hM']
    field_simp

theorem two_poisson_charge
    (R R' b0 B F A t ge Δ : ℝ)
    (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hF : 1 ≤ F) (hA : 1 ≤ A)
    (ht : 0 ≤ t) (hge : 0 ≤ ge)
    (hb0B : b0 ≤ B)
    (hR' : R' ≤ R * b0 * t * ge)
    (hΔ : Δ = B * F * A * t * ge) : R' ≤ R * Δ := by
  calc
    R' ≤ R * b0 * t * ge := hR'
    _ ≤ R * B * t * ge := by gcongr
    _ ≤ R * (B * F * A * t * ge) := by
      have hBA : B ≤ B * F * A := by
        have hBF : B ≤ B * F := by nlinarith
        have hBFA : B * F ≤ B * F * A := by
          nlinarith [mul_nonneg (mul_nonneg hB (le_trans zero_le_one hF))
            (sub_nonneg.mpr hA)]
        exact hBF.trans hBFA
      nlinarith [mul_nonneg (mul_nonneg hR (sub_nonneg.mpr hBA))
        (mul_nonneg ht hge)]
    _ = R * Δ := by rw [hΔ]

theorem two_poisson_cost_identity
    (K A C d L B F c Y g e Li J t ge v X Δ : ℝ)
    (hK : K ≠ 0) (hC : C ≠ 0) (hd : d ≠ 0) (hL : L ≠ 0)
    (hB : B ≠ 0) (hF : F ≠ 0) (hc : 0 < c)
    (hg : g ≠ 0) (he : e ≠ 0) (hLi : Li ≠ 0)
    (hJ : J ≠ 0) (hv : v ≠ 0)
    (hY : Y = L ^ 2 * B ^ 4 * F ^ 2 * d / (K * C ^ 2 * J))
    (hM : X = Li / (g * v) * (J * C * e * v))
    (hΔ : Δ = B * F * A * t * ge) :
    (K * A * C / (d * L ^ 2 * B ^ 2 * F * Real.sqrt c)) *
      (Y * g / (e * Li)) *
      ((B * Real.sqrt c / J) * t * ge) * X = Δ * B ^ 2 / J := by
  have hcsqrt : Real.sqrt c ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hc)
  rw [hY, hM, hΔ]
  field_simp

end ShortDraft

open MulChar AddChar

namespace ShortDraftLocal

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
theorem sextic_character_exponent (χ : MulChar F ℂ) (hχ : χ ^ 6 = 1) :
    χ⁻¹ * χ⁻¹ ^ 2 = χ ^ 3 := by
  calc
    χ⁻¹ * χ⁻¹ ^ 2 = χ ^ (-3 : ℤ) := by group
    _ = χ ^ 3 := by
      calc
        χ ^ (-3 : ℤ) = χ ^ ((-3 : ℤ) + 6) := by
          rw [zpow_add, zpow_ofNat, hχ, mul_one]
        _ = χ ^ 3 := by norm_num

theorem gaussSum_mulShift_any (χ : MulChar F ℂ) (ψ : AddChar F ℂ)
    (hχ : χ ≠ 1) (a : F) :
    gaussSum χ (ψ.mulShift a) = χ⁻¹ a * gaussSum χ ψ := by
  by_cases ha : a = 0
  · subst a
    have hshift : ψ.mulShift (0 : F) = 1 := by
      ext x
      simp
    rw [hshift, gaussSum_one_right hχ]
    simp
  · have hu : IsUnit a := isUnit_iff_ne_zero.mpr ha
    simpa [hu.unit_spec] using gaussSum_mulShift_eq χ ψ hu.unit

theorem gaussSum_eq_units_sum (χ : MulChar F ℂ) (ψ : AddChar F ℂ) :
    gaussSum χ ψ = ∑ y : Fˣ, χ (y : F) * ψ (y : F) := by
  classical
  have hzero : χ (0 : F) * ψ (0 : F) = 0 := by simp
  calc
    gaussSum χ ψ = ∑ x ∈ (Finset.univ : Finset F).erase 0, χ x * ψ x := by
      simpa only [gaussSum, hzero, add_zero] using
        (Finset.sum_erase_add (Finset.univ : Finset F)
          (fun x => χ x * ψ x) (Finset.mem_univ (0 : F))).symm
    _ = ∑ x : {x : F // x ≠ 0}, χ x * ψ x := by
      apply Finset.sum_subtype
      intro x
      simp
    _ = ∑ y : Fˣ, χ (y : F) * ψ (y : F) := by
      apply (Fintype.sum_equiv (unitsEquivNeZero : Fˣ ≃ {x : F // x ≠ 0})
        (fun y : Fˣ => χ (y : F) * ψ (y : F))
        (fun x : {x : F // x ≠ 0} => χ x * ψ x) ?_).symm
      intro y
      rfl

omit [Fintype F] [DecidableEq F] in
theorem sextic_character_quadratic (χ : MulChar F ℂ) (hχ : χ ^ 6 = 1) :
    (χ ^ 3)⁻¹ = χ ^ 3 := by
  calc
    (χ ^ 3)⁻¹ = χ ^ (-3 : ℤ) := by group
    _ = χ ^ 3 := by
      calc
        χ ^ (-3 : ℤ) = χ ^ ((-3 : ℤ) + 6) := by
          rw [zpow_add, zpow_ofNat, hχ, mul_one]
        _ = χ ^ 3 := by norm_num

theorem sextic_inversion_sum (χ : MulChar F ℂ) (ψ : AddChar F ℂ)
    (hχ : χ ^ 6 = 1) (a : F) :
    (∑ h : Fˣ, (χ⁻¹ * χ⁻¹ ^ 2) h * ψ (a * ((h⁻¹ : Fˣ) : F))) =
      ∑ y : Fˣ, (χ ^ 3) y * ψ (a * (y : F)) := by
  classical
  calc
    (∑ h : Fˣ, (χ⁻¹ * χ⁻¹ ^ 2) h * ψ (a * ((h⁻¹ : Fˣ) : F))) =
        ∑ y : Fˣ, (χ⁻¹ * χ⁻¹ ^ 2) (y⁻¹) * ψ (a * (y : F)) := by
          apply Fintype.sum_equiv (Equiv.inv Fˣ)
          intro y
          simp
    _ = ∑ y : Fˣ, (χ ^ 3) y * ψ (a * (y : F)) := by
      congr 1
      funext y
      rw [sextic_character_exponent χ hχ]
      have hy := sextic_character_quadratic χ hχ
      have hval : (χ ^ 3) ((y⁻¹ : Fˣ) : F) = (χ ^ 3) (y : F) := by
        calc
          (χ ^ 3) ((y⁻¹ : Fˣ) : F) = (χ ^ 3)⁻¹ (y : F) := by
            rw [MulChar.inv_apply', Units.val_inv_eq_inv_val]
          _ = (χ ^ 3) (y : F) := by rw [hy]
      rw [← Units.val_inv_eq_inv_val y, hval]

theorem sextic_inversion_gaussSum (χ : MulChar F ℂ) (ψ : AddChar F ℂ)
    (hχ : χ ^ 6 = 1) (a : F) :
    (∑ h : Fˣ, (χ⁻¹ * χ⁻¹ ^ 2) h * ψ (a * ((h⁻¹ : Fˣ) : F))) =
      gaussSum (χ ^ 3) (ψ.mulShift a) := by
  rw [sextic_inversion_sum χ ψ hχ a, gaussSum_eq_units_sum]
  simp only [AddChar.mulShift_apply]

theorem sextic_local_row (χ : MulChar F ℂ) (ψ : AddChar F ℂ)
    (hχ : χ ^ 6 = 1) (hχ₃ : χ ^ 3 ≠ 1) (ε x : F) :
    (∑ h : Fˣ, (χ⁻¹ * χ⁻¹ ^ 2) h * ψ ((ε * x) * ((h⁻¹ : Fˣ) : F))) =
      (χ ^ 3) ε * gaussSum (χ ^ 3) ψ * (χ ^ 3) x := by
  rw [sextic_inversion_gaussSum χ ψ hχ (ε * x)]
  rw [gaussSum_mulShift_any (χ ^ 3) ψ hχ₃ (ε * x)]
  rw [sextic_character_quadratic χ hχ, map_mul]
  ring

theorem additive_unit_sum (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (a : F) :
    (∑ y : Fˣ, ψ (a * (y : F))) =
      if a = 0 then (Fintype.card Fˣ : ℂ) else -1 := by
  classical
  have hgauss : (∑ y : Fˣ, ψ (a * (y : F))) =
      gaussSum (1 : MulChar F ℂ) (ψ.mulShift a) := by
    rw [gaussSum_eq_units_sum]
    simp only [MulChar.one_apply_coe, one_mul, AddChar.mulShift_apply]
  rw [hgauss]
  split_ifs with ha
  · subst a
    simp only [AddChar.mulShift_zero, gaussSum_one_one]
    exact_mod_cast (Nat.card_eq_fintype_card (α := Fˣ))
  · have hu : IsUnit a := isUnit_iff_ne_zero.mpr ha
    have hshift : ψ.mulShift a ≠ 1 := by
      intro heq
      exact hψ ((AddChar.mulShift_unit_eq_one_iff ψ hu).mp heq)
    exact gaussSum_one_left hshift

theorem sextic_fourth_mask (χ : MulChar F ℂ) (ψ : AddChar F ℂ)
    (hχ : χ ^ 6 = 1) (hψ : ψ ≠ 1) (a : F) :
    (∑ h : Fˣ, ((χ⁻¹) ^ 4 * (χ⁻¹) ^ 2) h *
      ψ (a * ((h⁻¹ : Fˣ) : F))) =
      if a = 0 then (Fintype.card Fˣ : ℂ) else -1 := by
  classical
  have hexp : ((χ⁻¹) ^ 4 * (χ⁻¹) ^ 2) = 1 := by
    calc
      ((χ⁻¹) ^ 4 * (χ⁻¹) ^ 2) = (χ ^ 6)⁻¹ := by group
      _ = 1 := by rw [hχ, inv_one]
  rw [hexp]
  simp only [MulChar.one_apply_coe, one_mul]
  calc
    (∑ h : Fˣ, ψ (a * ((h⁻¹ : Fˣ) : F))) =
        ∑ y : Fˣ, ψ (a * (y : F)) := by
          apply Fintype.sum_equiv (Equiv.inv Fˣ)
          intro h
          simp
    _ = _ := additive_unit_sum ψ hψ a

theorem active_zero_local_row (χ : MulChar F ℂ) (ψ : AddChar F ℂ)
    (hχ₂ : χ ^ 2 ≠ 1) (ε x : F) :
    (∑ h : Fˣ, ((χ⁻¹) ^ 2) (h : F) *
      ψ ((ε * x) * ((h⁻¹ : Fˣ) : F))) =
      (χ ^ 2)⁻¹ ε * gaussSum (χ ^ 2) ψ * (χ ^ 2)⁻¹ x := by
  classical
  have hquad : ((χ⁻¹) ^ 2)⁻¹ = χ ^ 2 := by group
  calc
    (∑ h : Fˣ, ((χ⁻¹) ^ 2) (h : F) *
      ψ ((ε * x) * ((h⁻¹ : Fˣ) : F))) =
        ∑ y : Fˣ, (χ ^ 2) (y : F) * ψ ((ε * x) * (y : F)) := by
          apply Fintype.sum_equiv (Equiv.inv Fˣ)
          intro h
          simp only [Equiv.inv_apply, Units.val_inv_eq_inv_val]
          rw [← hquad, MulChar.inv_apply', inv_inv]
    _ = gaussSum (χ ^ 2) (ψ.mulShift (ε * x)) := by
      rw [gaussSum_eq_units_sum]
      simp only [AddChar.mulShift_apply]
    _ = (χ ^ 2)⁻¹ ε * gaussSum (χ ^ 2) ψ * (χ ^ 2)⁻¹ x := by
      rw [gaussSum_mulShift_any (χ ^ 2) ψ hχ₂ (ε * x)]
      rw [map_mul]
      ring

theorem nontrivial_fourier_coefficient (χ : MulChar F ℂ) (ψ : AddChar F ℂ)
    (hχ : χ ≠ 1) (h : F) :
    (∑ t : F, χ t * ψ (-(h * t))) =
      χ⁻¹ h * gaussSum χ (ψ.mulShift (-1)) := by
  calc
    (∑ t : F, χ t * ψ (-(h * t))) =
        gaussSum χ ((ψ.mulShift (-1)).mulShift h) := by
          simp only [gaussSum, AddChar.mulShift_apply]
          congr 1
          funext t
          congr 1
          ring_nf
    _ = χ⁻¹ h * gaussSum χ (ψ.mulShift (-1)) :=
      gaussSum_mulShift_any χ (ψ.mulShift (-1)) hχ h

theorem trivial_fourier_coefficient (ψ : AddChar F ℂ)
    (hψ : ψ ≠ 1) (h : F) :
    (∑ t : F, (1 : MulChar F ℂ) t * ψ (-(h * t))) =
      if h = 0 then (Fintype.card Fˣ : ℂ) else -1 := by
  calc
    (∑ t : F, (1 : MulChar F ℂ) t * ψ (-(h * t))) =
        gaussSum (1 : MulChar F ℂ) (ψ.mulShift (-h)) := by
          simp only [gaussSum, AddChar.mulShift_apply]
          congr 1
          funext t
          congr 1
          ring_nf
    _ = ∑ u : Fˣ, ψ ((-h) * (u : F)) := by
      rw [gaussSum_eq_units_sum]
      simp only [MulChar.one_apply_coe, one_mul, AddChar.mulShift_apply]
    _ = if h = 0 then (Fintype.card Fˣ : ℂ) else -1 := by
      simpa only [neg_eq_zero] using additive_unit_sum ψ hψ (-h)

theorem sextic_fourier_theta_row (χ : MulChar F ℂ) (ψ : AddChar F ℂ)
    (hχ : χ ^ 6 = 1) (hχ₃ : χ ^ 3 ≠ 1)
    (σ : Fˣ) (ε x : F) :
    (Fintype.card F : ℂ)⁻¹ *
      (∑ h : Fˣ,
        (∑ t : F, χ t * ψ (-(h * t))) *
        (((χ⁻¹) ^ 2) (σ * h)) *
        ψ ((ε * x) * ((h⁻¹ : Fˣ) : F))) =
      ((χ⁻¹) ^ 2) σ *
      ((Fintype.card F : ℂ)⁻¹ *
        gaussSum χ (ψ.mulShift (-1)) * gaussSum (χ ^ 3) ψ * (χ ^ 3) ε) *
      (χ ^ 3) x := by
  classical
  have hχ₁ : χ ≠ 1 := by
    intro heq
    exact hχ₃ (by simp [heq])
  have hsum :
      (∑ h : Fˣ,
        (∑ t : F, χ t * ψ (-(h * t))) *
        (((χ⁻¹) ^ 2) (σ * h)) *
        ψ ((ε * x) * ((h⁻¹ : Fˣ) : F))) =
        ((χ⁻¹) ^ 2) σ * gaussSum χ (ψ.mulShift (-1)) *
          (∑ h : Fˣ,
            (χ⁻¹ * (χ⁻¹) ^ 2) h *
              ψ ((ε * x) * ((h⁻¹ : Fˣ) : F))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    rw [nontrivial_fourier_coefficient χ ψ hχ₁, map_mul]
    simp only [MulChar.mul_apply]
    ring
  rw [hsum, sextic_local_row χ ψ hχ hχ₃ ε x]
  ring

end ShortDraftLocal

end OAI

namespace OAI

open scoped BigOperators
open MulChar AddChar

open scoped BigOperators

namespace AnalyticBridge

variable {Ω : Type*}

theorem weighted_cauchy_sq
    (S : Finset Ω) (w U V : Ω → ℂ) :
    ‖∑ ω ∈ S, w ω * U ω * star (V ω)‖ ^ 2 ≤
      (∑ ω ∈ S, ‖w ω‖ * ‖U ω‖ ^ 2) *
        (∑ ω ∈ S, ‖w ω‖ * ‖V ω‖ ^ 2) := by
  have htri : ‖∑ ω ∈ S, w ω * U ω * star (V ω)‖ ≤
      ∑ ω ∈ S, ‖w ω‖ * ‖U ω‖ * ‖V ω‖ := by
    calc
      ‖∑ ω ∈ S, w ω * U ω * star (V ω)‖ ≤
          ∑ ω ∈ S, ‖w ω * U ω * star (V ω)‖ := norm_sum_le _ _
      _ = ∑ ω ∈ S, ‖w ω‖ * ‖U ω‖ * ‖V ω‖ := by
        apply Finset.sum_congr rfl
        intro ω hω
        simp [ ]
  have hnonneg : 0 ≤ ∑ ω ∈ S, ‖w ω‖ * ‖U ω‖ * ‖V ω‖ :=
    Finset.sum_nonneg (by intro ω hω; positivity)
  have hsq :
      (∑ ω ∈ S, ‖w ω‖ * ‖U ω‖ * ‖V ω‖) ^ 2 ≤
        (∑ ω ∈ S, ‖w ω‖ * ‖U ω‖ ^ 2) *
          (∑ ω ∈ S, ‖w ω‖ * ‖V ω‖ ^ 2) := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (fun ω hω => by positivity) (fun ω hω => by positivity)
    intro ω hω
    (convert le_refl ((‖w ω‖ * ‖U ω‖ * ‖V ω‖) ^ 2) using 1 ; ring)
  exact (sq_le_sq₀ (norm_nonneg _) hnonneg).2 htri |>.trans hsq

theorem fiber_mass_bound {Λ : Type*} [DecidableEq Λ]
    (S : Finset Ω) (T : Finset Λ) (label : Ω → Λ)
    (weight : Ω → ℝ) (A : Λ → ℂ) (M : ℝ)
    (hmap : ∀ ω ∈ S, label ω ∈ T)
    (hfiber : ∀ a ∈ T,
      (∑ ω ∈ S with label ω = a, weight ω) ≤ M) :
    (∑ ω ∈ S, weight ω * ‖A (label ω)‖ ^ 2) ≤
      M * (∑ a ∈ T, ‖A a‖ ^ 2) := by
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  calc
    (∑ a ∈ T, ∑ ω ∈ S with label ω = a,
        weight ω * ‖A (label ω)‖ ^ 2) =
      ∑ a ∈ T, (∑ ω ∈ S with label ω = a, weight ω) * ‖A a‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro ω hω
        have hl : label ω = a := (Finset.mem_filter.mp hω).2
        rw [hl]
    _ ≤ ∑ a ∈ T, M * ‖A a‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro a ha
      exact mul_le_mul_of_nonneg_right (hfiber a ha) (sq_nonneg _)
    _ = M * (∑ a ∈ T, ‖A a‖ ^ 2) := by rw [Finset.mul_sum]

theorem reassembled_bilinear_bound
    {Λ₁ Λ₂ : Type*} [DecidableEq Λ₁] [DecidableEq Λ₂]
    (S : Finset Ω) (T₁ : Finset Λ₁) (T₂ : Finset Λ₂)
    (label₁ : Ω → Λ₁) (label₂ : Ω → Λ₂)
    (w : Ω → ℂ) (A : Λ₁ → ℂ) (B : Λ₂ → ℂ)
    (M₁ M₂ : ℝ)
    (hM₁ : 0 ≤ M₁)
    (hmap₁ : ∀ ω ∈ S, label₁ ω ∈ T₁)
    (hmap₂ : ∀ ω ∈ S, label₂ ω ∈ T₂)
    (hfiber₁ : ∀ a ∈ T₁,
      (∑ ω ∈ S with label₁ ω = a, ‖w ω‖) ≤ M₁)
    (hfiber₂ : ∀ a ∈ T₂,
      (∑ ω ∈ S with label₂ ω = a, ‖w ω‖) ≤ M₂) :
    ‖∑ ω ∈ S, w ω * A (label₁ ω) * star (B (label₂ ω))‖ ^ 2 ≤
      (M₁ * ∑ a ∈ T₁, ‖A a‖ ^ 2) *
        (M₂ * ∑ a ∈ T₂, ‖B a‖ ^ 2) := by
  have hcs := weighted_cauchy_sq S w (fun ω => A (label₁ ω))
    (fun ω => B (label₂ ω))
  have hside₁ := fiber_mass_bound S T₁ label₁
    (fun ω => ‖w ω‖) A M₁ hmap₁ hfiber₁
  have hside₂ := fiber_mass_bound S T₂ label₂
    (fun ω => ‖w ω‖) B M₂ hmap₂ hfiber₂
  calc
    ‖∑ ω ∈ S, w ω * A (label₁ ω) * star (B (label₂ ω))‖ ^ 2 ≤
      (∑ ω ∈ S, ‖w ω‖ * ‖A (label₁ ω)‖ ^ 2) *
        (∑ ω ∈ S, ‖w ω‖ * ‖B (label₂ ω)‖ ^ 2) := hcs
    _ ≤ (M₁ * ∑ a ∈ T₁, ‖A a‖ ^ 2) *
        (M₂ * ∑ a ∈ T₂, ‖B a‖ ^ 2) := by
      have hlow₂ :
          0 ≤ ∑ ω ∈ S, ‖w ω‖ * ‖B (label₂ ω)‖ ^ 2 :=
        Finset.sum_nonneg (by intro ω hω; positivity)
      have hupp₁ : 0 ≤ M₁ * ∑ a ∈ T₁, ‖A a‖ ^ 2 := by positivity
      exact mul_le_mul hside₁ hside₂ hlow₂ hupp₁

theorem square_label_count (F : Finset ℕ) (y E : ℕ)
    (hy : y ≠ 0) (hF : ∀ f ∈ F, f ^ 2 * E ∣ y) :
    F.card ≤ y.divisors.card := by
  apply Finset.card_le_card
  intro f hf
  apply Nat.mem_divisors.mpr
  constructor
  · apply Nat.dvd_trans (Nat.dvd_mul_right f (f * E))
    simpa [pow_two, mul_assoc] using hF f hf
  · exact hy

theorem four_factor_label_count (Q : Finset (ℕ × ℕ × ℕ × ℕ))
    (F : ℕ) (hF : F ≠ 0)
    (hQ : ∀ q ∈ Q, q.1 * q.2.1 * q.2.2.1 * q.2.2.2 = F) :
    Q.card ≤ F.divisors.card ^ 4 := by
  let D := F.divisors
  have hsubset : Q ⊆ D ×ˢ (D ×ˢ (D ×ˢ D)) := by
    intro q hq
    rcases q with ⟨J, C, e, v⟩
    have hprod := hQ (J, C, e, v) hq
    have hJ : J ∣ F := by
      refine ⟨C * e * v, ?_⟩
      calc F = J * C * e * v := hprod.symm
           _ = J * (C * e * v) := by ring
    have hC : C ∣ F := by
      refine ⟨J * e * v, ?_⟩
      calc F = J * C * e * v := hprod.symm
           _ = C * (J * e * v) := by ring
    have he : e ∣ F := by
      refine ⟨J * C * v, ?_⟩
      calc F = J * C * e * v := hprod.symm
           _ = e * (J * C * v) := by ring
    have hv : v ∣ F := by
      refine ⟨J * C * e, ?_⟩
      calc F = J * C * e * v := hprod.symm
           _ = v * (J * C * e) := by ring
    apply Finset.mem_product.mpr
    constructor
    · exact Nat.mem_divisors.mpr ⟨hJ, hF⟩
    apply Finset.mem_product.mpr
    constructor
    · exact Nat.mem_divisors.mpr ⟨hC, hF⟩
    apply Finset.mem_product.mpr
    exact ⟨Nat.mem_divisors.mpr ⟨he, hF⟩,
      Nat.mem_divisors.mpr ⟨hv, hF⟩⟩
  have hcard := Finset.card_le_card hsubset
  simpa [D, Finset.card_product, pow_succ, pow_zero, mul_assoc] using hcard

structure CRTChoice where
  J : ℕ
  C : ℕ
  e : ℕ
  v : ℕ
  s : ℕ
  J2 : ℕ
  b1 : ℕ
  b2 : ℕ
  A1 : ℕ
  A2 : ℕ
  d : ℕ
  kpp : ℕ
  deriving DecidableEq

private def CRTChoice.coordinates (q : CRTChoice) :
    (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) :=
  ((q.J, q.C, q.e, q.v), (q.s, q.J2, q.b1, q.b2),
    (q.A1, q.A2, q.d, q.kpp))

private theorem CRTChoice.coordinates_injective :
    Function.Injective CRTChoice.coordinates := by
  intro x y h
  cases x
  cases y
  simp only [CRTChoice.coordinates, Prod.mk.injEq] at h ⊢
  simp_all

theorem fixed_crt_choice_count
    (Q : Finset CRTChoice) (F K b0 : ℕ)
    (hF : F ≠ 0) (hK : K ≠ 0) (hb0 : b0 ≠ 0)
    (hQ : ∀ q ∈ Q,
      q.J * q.C * q.e * q.v = F ∧
      q.J = q.s * q.J2 ∧
      q.b1 * q.b2 = b0 ^ 2 * q.J2 ^ 2 * q.s ∧
      q.A1 ∣ q.b1 * q.b2 ∧ q.A2 ∣ q.b1 * q.b2 ∧
      q.d ∣ F * b0 ∧ q.d * q.e * q.kpp = K) :
    Q.card ≤ F.divisors.card ^ 6 *
      (b0 ^ 2 * F ^ 3).divisors.card ^ 4 *
      (F * b0).divisors.card * K.divisors.card := by
  let DF := F.divisors
  let P := b0 ^ 2 * F ^ 3
  let DP := P.divisors
  let DFB := (F * b0).divisors
  let DK := K.divisors
  let T := (DF ×ˢ (DF ×ˢ (DF ×ˢ DF))) ×ˢ
      ((DF ×ˢ (DF ×ˢ (DP ×ˢ DP))) ×ˢ
      (DP ×ˢ (DP ×ˢ (DFB ×ˢ DK))))
  have hP : P ≠ 0 := by simp [P, hb0, hF]
  have hmap : Set.MapsTo CRTChoice.coordinates (Q : Set CRTChoice) (T : Set _) := by
    intro q hq
    obtain ⟨hlabel, hJ, hbprod, hA1, hA2, hd, hrow⟩ := hQ q hq
    have hJdvd : q.J ∣ F := by
      refine ⟨q.C * q.e * q.v, ?_⟩
      calc F = q.J * q.C * q.e * q.v := hlabel.symm
           _ = q.J * (q.C * q.e * q.v) := by ring
    have hsF : q.s ∣ F := by
      apply Nat.dvd_trans _ hJdvd
      refine ⟨q.J2, ?_⟩
      exact hJ
    have hJ2F : q.J2 ∣ F := by
      apply Nat.dvd_trans _ hJdvd
      refine ⟨q.s, ?_⟩
      simpa [mul_comm] using hJ
    have hcore : q.J2 ^ 2 * q.s ∣ F ^ 3 := by
      convert mul_dvd_mul (pow_dvd_pow_of_dvd hJ2F 2) hsF using 1 ; ring
    have hbP : q.b1 * q.b2 ∣ P := by
      rw [hbprod]
      convert Nat.mul_dvd_mul_left (b0 ^ 2) hcore using 1 ; ring
    have hb1P : q.b1 ∣ P := (Nat.dvd_mul_right q.b1 q.b2).trans hbP
    have hb2P : q.b2 ∣ P := (Nat.dvd_mul_left q.b2 q.b1).trans hbP
    have hkppK : q.kpp ∣ K := by
      refine ⟨q.d * q.e, ?_⟩
      calc K = q.d * q.e * q.kpp := hrow.symm
           _ = q.kpp * (q.d * q.e) := by ring
    have hC : q.C ∣ F := by
      refine ⟨q.J * q.e * q.v, ?_⟩
      calc F = q.J * q.C * q.e * q.v := hlabel.symm
           _ = q.C * (q.J * q.e * q.v) := by ring
    have he : q.e ∣ F := by
      refine ⟨q.J * q.C * q.v, ?_⟩
      calc F = q.J * q.C * q.e * q.v := hlabel.symm
           _ = q.e * (q.J * q.C * q.v) := by ring
    have hv : q.v ∣ F := by
      refine ⟨q.J * q.C * q.e, ?_⟩
      calc F = q.J * q.C * q.e * q.v := hlabel.symm
           _ = q.v * (q.J * q.C * q.e) := by ring
    change CRTChoice.coordinates q ∈ T
    simp only [CRTChoice.coordinates, T, Finset.mem_product]
    exact ⟨⟨Nat.mem_divisors.mpr ⟨hJdvd, hF⟩,
      Nat.mem_divisors.mpr ⟨hC, hF⟩,
      Nat.mem_divisors.mpr ⟨he, hF⟩,
      Nat.mem_divisors.mpr ⟨hv, hF⟩⟩,
      ⟨⟨Nat.mem_divisors.mpr ⟨hsF, hF⟩,
        Nat.mem_divisors.mpr ⟨hJ2F, hF⟩,
        Nat.mem_divisors.mpr ⟨hb1P, hP⟩,
        Nat.mem_divisors.mpr ⟨hb2P, hP⟩⟩,
       ⟨Nat.mem_divisors.mpr ⟨hA1.trans hbP, hP⟩,
        Nat.mem_divisors.mpr ⟨hA2.trans hbP, hP⟩,
        Nat.mem_divisors.mpr ⟨hd, mul_ne_zero hF hb0⟩,
        Nat.mem_divisors.mpr ⟨hkppK, hK⟩⟩⟩⟩
  have hcard := Finset.card_le_card_of_injOn CRTChoice.coordinates hmap
    CRTChoice.coordinates_injective.injOn
  convert hcard using 1
  simp [T, DF, DP, DFB, DK, P, Finset.card_product]
  ring

theorem b0_count_scale
    (b0 J2 s c B : ℝ)
    (hb0 : 0 ≤ b0) (hJ2 : 0 ≤ J2) (hs : 0 ≤ s)
    (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hsc : s ≤ c)
    (hprod : b0 ^ 2 * J2 ^ 2 * s ≤ B ^ 2) :
    b0 * (s * J2) ≤ B * Real.sqrt c := by
  have hl : 0 ≤ b0 * (s * J2) := by positivity
  have hr : 0 ≤ B * Real.sqrt c := by positivity
  apply (sq_le_sq₀ hl hr).mp
  calc
    (b0 * (s * J2)) ^ 2 = (b0 ^ 2 * J2 ^ 2 * s) * s := by ring
    _ ≤ B ^ 2 * s := mul_le_mul_of_nonneg_right hprod hs
    _ ≤ B ^ 2 * c := mul_le_mul_of_nonneg_left hsc (sq_nonneg _)
    _ = (B * Real.sqrt c) ^ 2 := by rw [mul_pow, Real.sq_sqrt hc]

private def bit6 (b : Bool) : ZMod 6 := if b then 1 else 0
def localExponent (π ε1 ε2 : Bool) : ZMod 6 :=
  bit6 ε1 - bit6 ε2 + 3 * bit6 π
def finalExponent1 (π ε1 ε2 : Bool) : ZMod 6 :=
  let e := localExponent π ε1 ε2
  4 * bit6 ε1 + (if e = 0 then 0 else 1 + e) + bit6 π * (bit6 ε1 + bit6 ε2)
private def finalExponent2 (π ε1 ε2 : Bool) : ZMod 6 :=
  let e := localExponent π ε1 ε2
  4 * bit6 ε2 + (if e = 0 then 0 else 1 - e) + bit6 π * (bit6 ε1 + bit6 ε2)

theorem local_parity_table (π ε1 ε2 : Bool) :
    finalExponent1 π ε1 ε2 =
        (if π || (ε1 && ε2) then 4 else 0 : ZMod 6) ∧
      finalExponent2 π ε1 ε2 =
        (if π || (ε1 && ε2) then 4 else 0 : ZMod 6) := by
  cases π <;> cases ε1 <;> cases ε2 <;> decide

theorem inactive_conductor_case (π ε1 ε2 : Bool)
    (h : localExponent π ε1 ε2 = 0) :
    π = false ∧ ε1 = ε2 := by
  revert h
  cases π <;> cases ε1 <;> cases ε2 <;> decide

theorem new_label_squarefree
    (J C g e v : ℕ)
    (hJ : Squarefree J) (hC : Squarefree C)
    (he : Squarefree e) (hv : Squarefree v)
    (hCJ : C.Coprime J)
    (hg : g.Coprime (C * J))
    (hvold : v.Coprime (g * C * J))
    (he_g : e ∣ g) : Squarefree (J * C * e * v) := by
  have hJC : J.Coprime C := hCJ.symm
  have hJCe : (J * C).Coprime e := by
    have h := Nat.Coprime.of_dvd_left he_g hg
    simpa [mul_comm] using h.symm
  have hdiv : J * C * e ∣ g * C * J := by
    have h := Nat.mul_dvd_mul_left (J * C) he_g
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have hJCev : (J * C * e).Coprime v :=
    (Nat.Coprime.of_dvd_right hdiv hvold).symm
  apply Nat.squarefree_mul_iff.mpr
  refine ⟨hJCev, ?_, hv⟩
  apply Nat.squarefree_mul_iff.mpr
  refine ⟨hJCe, ?_, he⟩
  exact Nat.squarefree_mul_iff.mpr ⟨hJC, hJ, hC⟩

end AnalyticBridge

open Filter Asymptotics MeasureTheory
open scoped Topology

namespace ExpBound

theorem exp_neg_le_half {t : ℝ} (ht : 1 ≤ t) :
    Real.exp (-t) ≤ (1 : ℝ) / 2 := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hinv : Real.exp (-1) ≤ (1 : ℝ) / 2 := by
    rw [Real.exp_neg]
    simpa only [one_div] using
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) he)
  exact (Real.exp_le_exp.mpr (by linarith)).trans hinv

theorem norm_tsum_exp_le_two
    (a : ℕ → ℂ) (ha0 : a 0 = 0)
    (ha : ∀ n, ‖a n‖ ≤ 1)
    (t : ℝ) (ht : 1 ≤ t)
    (hsum : Summable (fun n : ℕ => a n * Real.exp (-(n : ℝ) * t))) :
    ‖∑' n : ℕ, a n * Real.exp (-(n : ℝ) * t)‖ ≤
      2 * Real.exp (-t) := by
  let r : ℝ := Real.exp (-t)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hrhalf : r ≤ (1 : ℝ) / 2 := exp_neg_le_half ht
  have hbound (n : ℕ) :
      ‖a (n + 1) * (Real.exp (-(↑(n + 1) : ℝ) * t) : ℂ)‖ ≤
        r * ((1 : ℝ) / 2) ^ n := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-(↑(n + 1) : ℝ) * t) = r ^ (n + 1) := by
      dsimp [r]
      rw [show -(↑(n + 1) : ℝ) * t = (↑(n + 1) : ℝ) * (-t) by ring,
        Real.exp_nat_mul]
    rw [hexp, pow_succ]
    calc
      ‖a (n + 1)‖ * (r ^ n * r) ≤
          1 * (r ^ n * r) := by gcongr; exact ha _
      _ ≤ r * ((1 : ℝ) / 2) ^ n := by
        have hp : r ^ n ≤ ((1 : ℝ) / 2) ^ n := pow_le_pow_left₀ hr0 hrhalf _
        nlinarith [mul_nonneg (sub_nonneg.mpr hp) hr0]
  have hbdsum : Summable (fun n : ℕ => r * ((1 : ℝ) / 2) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 : ℝ) / 2 < 1)).mul_left r
  have hshift :
      (∑' n : ℕ, a n * Real.exp (-(n : ℝ) * t)) =
        ∑' n : ℕ, a (n + 1) * Real.exp (-(↑(n + 1) : ℝ) * t) := by
    have h := hsum.sum_add_tsum_nat_add 1
    simpa [ha0] using h.symm
  rw [hshift]
  have hnormsum : Summable (fun n : ℕ =>
      ‖a (n + 1) * (Real.exp (-(↑(n + 1) : ℝ) * t) : ℂ)‖) :=
    hbdsum.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  calc
    ‖∑' n : ℕ, a (n + 1) * Real.exp (-(↑(n + 1) : ℝ) * t)‖ ≤
        ∑' n : ℕ,
          ‖a (n + 1) * (Real.exp (-(↑(n + 1) : ℝ) * t) : ℂ)‖ :=
      norm_tsum_le_tsum_norm hnormsum
    _ ≤ ∑' n : ℕ, r * ((1 : ℝ) / 2) ^ n :=
      hnormsum.tsum_le_tsum hbound hbdsum
    _ = 2 * Real.exp (-t) := by
      rw [tsum_mul_left, tsum_geometric_two]
      dsimp [r]
      ring

end ExpBound

namespace ShortDraftMellin

theorem inverse_mellin_analytic
    (A : ℝ → ℂ) (σ : ℝ)
    (hlocal : LocallyIntegrableOn A (Set.Ioi 0))
    (htop : A =O[atTop] (fun t : ℝ => t ^ σ))
    (hzero : A =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => 0)) :
    AnalyticOnNhd ℂ (fun s : ℂ => mellin A (-s)) {s : ℂ | σ < s.re} := by
  apply (Complex.analyticOnNhd_iff_differentiableOn (Complex.isOpen_re_gt σ)).2
  intro s hs
  change σ < s.re at hs
  have htop' : A =O[atTop] (fun t : ℝ => t ^ (-(-σ))) := by
    simpa only [neg_neg] using htop
  have hbot : A =O[𝓝[>] (0 : ℝ)]
      (fun t : ℝ => t ^ (-((-s).re - 1))) := by
    exact hzero.isBigO.trans (isBigO_zero _ _)
  have hdiff : DifferentiableAt ℂ (mellin A) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow hlocal htop'
      (by simpa using neg_lt_neg hs) hbot (by linarith)
  exact (hdiff.comp s (differentiableAt_id.neg)).differentiableWithinAt

theorem dirichlet_zero_free_of_mellin_bound
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (σ : ℝ) (hσ : σ < 1)
    (A : ℝ → ℂ) (W : ℂ → ℂ)
    (hlocal : LocallyIntegrableOn A (Set.Ioi 0))
    (htop : A =O[atTop] (fun t : ℝ => t ^ σ))
    (hzero : A =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => 0))
    (hW : Differentiable ℂ W)
    (heq : ∀ s : ℂ, 1 < s.re →
      χ.LFunction s * mellin A (-s) = W s)
    (ρ : ℂ) (hρ : σ < ρ.re) (hWρ : W ρ ≠ 0) :
    χ.LFunction ρ ≠ 0 := by
  let U : Set ℂ := {s | σ < s.re}
  have hopen : IsOpen U := Complex.isOpen_re_gt σ
  have hL : AnalyticOnNhd ℂ χ.LFunction U :=
    (Complex.analyticOnNhd_iff_differentiableOn hopen).2
      (χ.differentiable_LFunction hχ).differentiableOn
  have hM : AnalyticOnNhd ℂ (fun s : ℂ => mellin A (-s)) U :=
    inverse_mellin_analytic A σ hlocal htop hzero
  have hWa : AnalyticOnNhd ℂ W U :=
    (Complex.analyticOnNhd_iff_differentiableOn hopen).2 hW.differentiableOn
  have htwo : (2 : ℂ) ∈ U := by
    change σ < (2 : ℂ).re
    norm_num at *
    linarith
  have heventual : (fun s : ℂ => χ.LFunction s * mellin A (-s)) =ᶠ[𝓝 (2 : ℂ)] W := by
    filter_upwards [((Complex.isOpen_re_gt 1).mem_nhds (by norm_num :
      (2 : ℂ) ∈ {s : ℂ | 1 < s.re}))] with s hs
    exact heq s hs
  have hid : Set.EqOn (fun s : ℂ => χ.LFunction s * mellin A (-s)) W U :=
    (hL.mul hM).eqOn_of_preconnected_of_eventuallyEq hWa
      ((convex_halfSpace_re_gt σ).isPreconnected) htwo heventual
  intro hzeroL
  have heqρ := hid hρ
  change χ.LFunction ρ * mellin A (-ρ) = W ρ at heqρ
  rw [hzeroL, zero_mul] at heqρ
  exact hWρ heqρ.symm

theorem mellin_of_exponential_smoothing
    (a : ℕ → ℂ) (F : ℝ → ℂ) (s : ℂ)
    (hs : 1 < s.re) (ha0 : a 0 = 0)
    (hF : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasSum (fun n : ℕ => a n * Real.exp (-(n : ℝ) * t)) (F t))
    (hlsum : LSeriesSummable a s) :
    mellin (fun D : ℝ => F D⁻¹) (-s) = Complex.Gamma s * LSeries a s := by
  have hp (n : ℕ) : a n = 0 ∨ 0 < (n : ℝ) := by
    rcases n with _ | n
    · exact Or.inl ha0
    · exact Or.inr (by exact_mod_cast Nat.succ_pos n)
  have hnorm : (fun n : ℕ => ‖a n‖ / (n : ℝ) ^ s.re) =
      fun n : ℕ => ‖LSeries.term a s n‖ := by
    funext n
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0
    · subst n
      simp [ha0]
    · simp [hn]
  have hsum : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ) ^ s.re) := by
    rw [hnorm]
    exact hlsum.norm
  have hM := hasSum_mellin hp (by linarith) hF hsum
  have hterm (n : ℕ) : Complex.Gamma s * a n / (n : ℝ) ^ s =
      Complex.Gamma s * LSeries.term a s n := by
    by_cases hn : n = 0
    · subst n
      simp [ha0, LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hn]
      simp only [Complex.ofReal_natCast]
      ring
  have hM' : HasSum (fun n : ℕ => Complex.Gamma s * LSeries.term a s n) (mellin F s) := by
    simpa only [hterm] using hM
  have hseries : HasSum (fun n : ℕ => Complex.Gamma s * LSeries.term a s n)
      (Complex.Gamma s * LSeries a s) := by
    simpa only [LSeries] using hlsum.hasSum.mul_left (Complex.Gamma s)
  have heq : mellin F s = Complex.Gamma s * LSeries a s := hM'.unique hseries
  simpa only [mellin_comp_inv, neg_neg] using heq

theorem dirichlet_exponential_mellin_identity
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (F : ℝ → ℂ)
    (hF : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasSum (fun n : ℕ =>
        χ n * (ArithmeticFunction.moebius n : ℂ) *
          Real.exp (-(n : ℝ) * t)) (F t))
    (s : ℂ) (hs : 1 < s.re) :
    χ.LFunction s * mellin (fun D : ℝ => F D⁻¹) (-s) =
      Complex.Gamma s := by
  let a : ℕ → ℂ :=
    (fun n : ℕ => χ n) * (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ))
  have ha0 : a 0 = 0 := by simp [a]
  have hsum : LSeriesSummable a s := by
    simpa only [a] using
      (DirichletCharacter.LSeriesSummable_mul χ
        (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs))
  have hM := mellin_of_exponential_smoothing a F s hs ha0 hF hsum
  have hprod : LSeries (χ ·) s * LSeries a s = 1 := by
    simpa only [a] using
      DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  rw [χ.LFunction_eq_LSeries hs, hM]
  calc
    LSeries (χ ·) s * (Complex.Gamma s * LSeries a s) =
        (LSeries (χ ·) s * LSeries a s) * Complex.Gamma s := by ring
    _ = Complex.Gamma s := by rw [hprod, one_mul]

theorem mobius_char_exp_summable
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) (ht : 0 < t) :
    Summable (fun n : ℕ =>
      χ n * (ArithmeticFunction.moebius n : ℂ) *
        Real.exp (-(n : ℝ) * t)) := by
  have hexp : Summable (fun n : ℕ => Real.exp (-(n : ℝ) * t)) := by
    convert (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr ht)) using 1
    ext n
    congr 1
    ring
  apply hexp.of_norm_bounded
  intro n
  rw [norm_mul, norm_mul]
  simp only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have hχ : ‖χ n‖ ≤ 1 := χ.norm_le_one _
  have hμ : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  have hprod : ‖χ n‖ * ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hχ)
      (norm_nonneg ((ArithmeticFunction.moebius n : ℂ))),
      mul_nonneg (sub_nonneg.mpr hμ) (norm_nonneg (χ n))]
  nlinarith [mul_nonneg (sub_nonneg.mpr hprod)
    (le_of_lt (Real.exp_pos (-(n : ℝ) * t)))]

noncomputable def mobiusExpSum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑' n : ℕ, χ n * (ArithmeticFunction.moebius n : ℂ) *
    Real.exp (-(n : ℝ) * t)

theorem mobiusExpSum_norm_le_two
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) (ht : 1 ≤ t) :
    ‖mobiusExpSum χ t‖ ≤ 2 * Real.exp (-t) := by
  have hcoeff (n : ℕ) :
      ‖χ n * (ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
    rw [norm_mul]
    have hχ : ‖χ n‖ ≤ 1 := χ.norm_le_one _
    have hμ : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
    nlinarith [mul_nonneg (sub_nonneg.mpr hχ)
      (norm_nonneg ((ArithmeticFunction.moebius n : ℂ))),
      mul_nonneg (sub_nonneg.mpr hμ) (norm_nonneg (χ n))]
  exact ExpBound.norm_tsum_exp_le_two
    (fun n => χ n * (ArithmeticFunction.moebius n : ℂ))
    (by simp) hcoeff t ht
    (mobius_char_exp_summable χ t (lt_of_lt_of_le zero_lt_one ht))

theorem mobiusExpSum_flat_at_zero
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : ℝ) :
    (fun D : ℝ => mobiusExpSum χ D⁻¹) =O[𝓝[>] (0 : ℝ)]
      (fun D : ℝ => D ^ b) := by
  have hExp : (fun t : ℝ => mobiusExpSum χ t) =O[atTop]
      (fun t : ℝ => Real.exp (-t)) := by
    apply isBigO_iff_isBigOWith.mpr
    refine ⟨2, IsBigOWith.of_bound ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
      mobiusExpSum_norm_le_two χ t ht
  have hpow : (fun t : ℝ => mobiusExpSum χ t) =O[atTop]
      (fun t : ℝ => t ^ (-b)) := by
    apply hExp.trans
    simpa only [one_mul, neg_one_mul] using
      (isLittleO_exp_neg_mul_rpow_atTop zero_lt_one (-b)).isBigO
  have hcomp := hpow.comp_tendsto tendsto_inv_nhdsGT_zero
  refine hcomp.congr (fun _ => rfl) ?_
  intro D
  dsimp
  rw [← Real.rpow_neg_eq_inv_rpow]
  simp

theorem dirichlet_exp_mellin_identity
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (hs : 1 < s.re) :
    χ.LFunction s *
      mellin (fun D : ℝ => mobiusExpSum χ D⁻¹) (-s) =
        Complex.Gamma s := by
  apply dirichlet_exponential_mellin_identity χ (mobiusExpSum χ)
  · intro t ht
    exact (mobius_char_exp_summable χ t ht).hasSum
  · exact hs

theorem inverse_mellin_analytic_of_flat
    (A : ℝ → ℂ) (σ : ℝ)
    (hlocal : LocallyIntegrableOn A (Set.Ioi 0))
    (htop : A =O[atTop] (fun t : ℝ => t ^ σ))
    (hflat : ∀ b : ℝ, A =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ b)) :
    AnalyticOnNhd ℂ (fun s : ℂ => mellin A (-s)) {s : ℂ | σ < s.re} := by
  apply (Complex.analyticOnNhd_iff_differentiableOn (Complex.isOpen_re_gt σ)).2
  intro s hs
  change σ < s.re at hs
  have htop' : A =O[atTop] (fun t : ℝ => t ^ (-(-σ))) := by
    simpa only [neg_neg] using htop
  have hbot : A =O[𝓝[>] (0 : ℝ)]
      (fun t : ℝ => t ^ (-((-s).re - 1))) := hflat _
  have hdiff : DifferentiableAt ℂ (mellin A) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow hlocal htop'
      (by simpa using neg_lt_neg hs) hbot (by linarith)
  exact (hdiff.comp s (differentiableAt_id.neg)).differentiableWithinAt

theorem dirichlet_exp_zero_free_of_power_bound
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (σ : ℝ) (hσpos : 0 < σ) (hσ : σ < 1)
    (hlocal : LocallyIntegrableOn
      (fun D : ℝ => mobiusExpSum χ D⁻¹) (Set.Ioi 0))
    (htop : (fun D : ℝ => mobiusExpSum χ D⁻¹) =O[atTop]
      (fun D : ℝ => D ^ σ))
    (hflat : ∀ b : ℝ,
      (fun D : ℝ => mobiusExpSum χ D⁻¹) =O[𝓝[>] (0 : ℝ)]
        (fun D : ℝ => D ^ b))
    (ρ : ℂ) (hρ : σ < ρ.re) : χ.LFunction ρ ≠ 0 := by
  let U : Set ℂ := {s | σ < s.re}
  have hopen : IsOpen U := Complex.isOpen_re_gt σ
  have hL : AnalyticOnNhd ℂ χ.LFunction U :=
    (Complex.analyticOnNhd_iff_differentiableOn hopen).2
      (χ.differentiable_LFunction hχ).differentiableOn
  have hM : AnalyticOnNhd ℂ
      (fun s : ℂ => mellin (fun D : ℝ => mobiusExpSum χ D⁻¹) (-s)) U :=
    inverse_mellin_analytic_of_flat _ σ hlocal htop hflat
  have hW : AnalyticOnNhd ℂ Complex.Gamma U := by
    apply (Complex.analyticOnNhd_iff_differentiableOn hopen).2
    intro s hs
    apply (Complex.differentiableAt_Gamma s ?_).differentiableWithinAt
    intro m hm
    have hreal : s.re = -(m : ℝ) := by
      simpa using congrArg Complex.re hm
    have hspos : 0 < s.re := lt_trans hσpos hs
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hWρ : Complex.Gamma ρ ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (lt_trans hσpos hρ)
  exact ShortDraft.zero_free_of_analytic_identity σ hσ χ.LFunction
    (fun s => mellin (fun D : ℝ => mobiusExpSum χ D⁻¹) (-s))
    Complex.Gamma hL hM hW
    (fun s hs => dirichlet_exp_mellin_identity χ s hs) ρ hρ hWρ

end ShortDraftMellin

end OAI

namespace OAI

open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology

namespace ShortDraftMellin

theorem mobiusExpSum_continuousOn_pos
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ContinuousOn (mobiusExpSum χ) (Set.Ioi (0 : ℝ)) := by
  intro t ht
  change 0 < t at ht
  let δ : ℝ := t / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδt : δ < t := by dsimp [δ]; linarith
  have hexp : Summable (fun n : ℕ => Real.exp (-(n : ℝ) * δ)) := by
    convert (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hδ)) using 1
    ext n
    congr 1
    ring
  have hcontTerm (n : ℕ) : ContinuousOn
      (fun u : ℝ => χ n * (ArithmeticFunction.moebius n : ℂ) *
        Real.exp (-(n : ℝ) * u)) (Set.Ici δ) := by
    fun_prop
  have hcoeff (n : ℕ) :
      ‖χ n * (ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
    rw [norm_mul]
    have hχ : ‖χ n‖ ≤ 1 := χ.norm_le_one _
    have hμ : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
    nlinarith [mul_nonneg (sub_nonneg.mpr hχ)
      (norm_nonneg ((ArithmeticFunction.moebius n : ℂ))),
      mul_nonneg (sub_nonneg.mpr hμ) (norm_nonneg (χ n))]
  have hbound (n : ℕ) (u : ℝ) (hu : u ∈ Set.Ici δ) :
      ‖χ n * (ArithmeticFunction.moebius n : ℂ) *
        Real.exp (-(n : ℝ) * u)‖ ≤
      Real.exp (-(n : ℝ) * δ) := by
    have hnu : -(n : ℝ) * u ≤ -(n : ℝ) * δ := by
      have hu' : δ ≤ u := hu
      nlinarith [mul_le_mul_of_nonneg_left hu'
        (Nat.cast_nonneg (α := ℝ) n)]
    have hexpmon := Real.exp_le_exp.mpr hnu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    calc
      ‖χ n * (ArithmeticFunction.moebius n : ℂ)‖ *
          Real.exp (-(n : ℝ) * u) ≤
          1 * Real.exp (-(n : ℝ) * u) :=
        mul_le_mul_of_nonneg_right (hcoeff n) (Real.exp_pos _).le
      _ ≤ Real.exp (-(n : ℝ) * δ) := by simpa using hexpmon
  have hcontHalf : ContinuousOn (mobiusExpSum χ) (Set.Ici δ) := by
    change ContinuousOn
      (fun u : ℝ => ∑' n : ℕ,
        χ n * (ArithmeticFunction.moebius n : ℂ) *
          Real.exp (-(n : ℝ) * u)) (Set.Ici δ)
    exact continuousOn_tsum hcontTerm hexp hbound
  exact (hcontHalf.continuousAt (Ici_mem_nhds hδt)).continuousWithinAt

theorem mobiusExpSum_inv_continuousOn_pos
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ContinuousOn (fun D : ℝ => mobiusExpSum χ D⁻¹) (Set.Ioi 0) := by
  apply (mobiusExpSum_continuousOn_pos χ).comp
    (continuousOn_inv₀.mono (by
      intro D hD
      exact ne_of_gt hD))
  intro D hD
  exact inv_pos.mpr (show 0 < D from hD)

theorem mobiusExpSum_inv_locallyIntegrableOn_pos
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    LocallyIntegrableOn
      (fun D : ℝ => mobiusExpSum χ D⁻¹) (Set.Ioi 0) :=
  (mobiusExpSum_inv_continuousOn_pos χ).locallyIntegrableOn measurableSet_Ioi

theorem dirichlet_exp_zero_free_of_power_bound_only
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (σ : ℝ) (hσpos : 0 < σ) (hσ : σ < 1)
    (htop : (fun D : ℝ => mobiusExpSum χ D⁻¹) =O[atTop]
      (fun D : ℝ => D ^ σ))
    (ρ : ℂ) (hρ : σ < ρ.re) : χ.LFunction ρ ≠ 0 := by
  exact dirichlet_exp_zero_free_of_power_bound χ hχ σ hσpos hσ
    (mobiusExpSum_inv_locallyIntegrableOn_pos χ) htop
    (mobiusExpSum_flat_at_zero χ) ρ hρ

theorem principal_dirichlet_exp_zero_free_of_power_bound_only
    (q : ℕ) [NeZero q]
    (σ : ℝ) (hσpos : 0 < σ) (hσ : σ < 1)
    (htop : (fun D : ℝ => mobiusExpSum
        (1 : DirichletCharacter ℂ q) D⁻¹) =O[atTop]
      (fun D : ℝ => D ^ σ))
    (ρ : ℂ) (hρ : σ < ρ.re) (hρone : ρ ≠ 1) :
    DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) ρ ≠ 0 := by
  let U : Set ℂ := {s | σ < s.re}
  have hopen : IsOpen U := Complex.isOpen_re_gt σ
  have hLregular : AnalyticOnNhd ℂ
      (DirichletCharacter.LFunctionTrivChar₁ q) U :=
    (Complex.analyticOnNhd_iff_differentiableOn hopen).2
      (DirichletCharacter.differentiable_LFunctionTrivChar₁ q).differentiableOn
  have hM : AnalyticOnNhd ℂ
      (fun s : ℂ => mellin
        (fun D : ℝ => mobiusExpSum (1 : DirichletCharacter ℂ q) D⁻¹) (-s)) U :=
    inverse_mellin_analytic_of_flat _ σ
      (mobiusExpSum_inv_locallyIntegrableOn_pos 1) htop
      (mobiusExpSum_flat_at_zero 1)
  have hW : AnalyticOnNhd ℂ Complex.Gamma U := by
    apply (Complex.analyticOnNhd_iff_differentiableOn hopen).2
    intro s hs
    apply (Complex.differentiableAt_Gamma s ?_).differentiableWithinAt
    intro m hm
    have hreal : s.re = -(m : ℝ) := by
      simpa using congrArg Complex.re hm
    have hspos : 0 < s.re := lt_trans hσpos hs
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hregular : ∀ s : ℂ, σ < s.re → s ≠ 1 →
      DirichletCharacter.LFunctionTrivChar₁ q s =
        (s - 1) * DirichletCharacter.LFunction
          (1 : DirichletCharacter ℂ q) s := by
    intro s _ hs
    simp [DirichletCharacter.LFunctionTrivChar₁,
      DirichletCharacter.LFunctionTrivChar, Function.update_of_ne hs]
  have heq : ∀ s : ℂ, 1 < s.re →
      DirichletCharacter.LFunctionTrivChar₁ q s *
        mellin (fun D : ℝ => mobiusExpSum
          (1 : DirichletCharacter ℂ q) D⁻¹) (-s) =
        (s - 1) * Complex.Gamma s := by
    intro s hs
    rw [hregular s (lt_trans hσ hs) (by
      intro h; subst s; norm_num at hs)]
    rw [mul_assoc, dirichlet_exp_mellin_identity 1 s hs]
  have hWρ : Complex.Gamma ρ ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (lt_trans hσpos hρ)
  exact ShortDraft.zero_free_of_regularized_analytic_identity σ hσ
    (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q))
    (DirichletCharacter.LFunctionTrivChar₁ q)
    (fun s => mellin (fun D : ℝ => mobiusExpSum
      (1 : DirichletCharacter ℂ q) D⁻¹) (-s))
    Complex.Gamma hLregular hM hW hregular heq ρ hρ hρone hWρ

def ExponentialMobiusPowerBound : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ : ℝ),
    (23 / 24 : ℝ) < σ → σ < 1 →
      (fun D : ℝ => mobiusExpSum χ D⁻¹) =O[atTop]
        (fun D : ℝ => D ^ σ)

theorem dirichletTarget_of_exponentialMobiusPowerBound
    (hbound : ExponentialMobiusPowerBound) : ShortDraft.DirichletTarget := by
  intro q _ χ s h23 hprincipal
  by_cases hs : s.re < 1
  · let σ : ℝ := ((23 / 24 : ℝ) + s.re) / 2
    have hσ23 : (23 / 24 : ℝ) < σ := by dsimp [σ]; linarith
    have hσs : σ < s.re := by dsimp [σ]; linarith
    have hσone : σ < 1 := lt_trans hσs hs
    have hσpos : 0 < σ := lt_trans (by norm_num : (0 : ℝ) < 23 / 24) hσ23
    by_cases hχ : χ = 1
    · subst χ
      have hsone : s ≠ 1 := by
        intro h; exact hprincipal ⟨rfl, h⟩
      exact principal_dirichlet_exp_zero_free_of_power_bound_only q σ
        hσpos hσone (hbound q 1 σ hσ23 hσone) s hσs hsone
    · exact dirichlet_exp_zero_free_of_power_bound_only χ hχ σ
        hσpos hσone (hbound q χ σ hσ23 hσone) s hσs
  · exact ShortDraft.dirichlet_target_of_one_le_re q χ s
      (le_of_not_gt hs) hprincipal

end ShortDraftMellin

namespace FiniteRingSieve

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]

noncomputable local instance : Fintype (MulChar R ℂ) := Fintype.ofFinite _

omit [DecidableEq R] in
private theorem sum_chars_zero {a : R} (ha : a ≠ 1) :
    (∑ χ : MulChar R ℂ, χ a) = 0 := by
  obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity R ℂ ha
  refine eq_zero_of_mul_eq_self_left hχ ?_
  simp only [Finset.mul_sum, ← MulChar.mul_apply]
  exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun χ' => rfl

theorem sum_chars (a : R) :
    (∑ χ : MulChar R ℂ, χ a) =
      if a = 1 then (Fintype.card Rˣ : ℂ) else 0 := by
  split_ifs with ha
  · subst a
    simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hc : Fintype.card (MulChar R ℂ) = Fintype.card Rˣ := by
      simpa only [Nat.card_eq_fintype_card] using
        MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity R ℂ
    exact_mod_cast hc
  · exact sum_chars_zero ha

theorem unit_char_orthogonal (u v : Rˣ) :
    (∑ χ : MulChar R ℂ, star (χ (u : R)) * χ (v : R)) =
      if u = v then (Fintype.card Rˣ : ℂ) else 0 := by
  calc
    _ = ∑ χ : MulChar R ℂ, χ ((u⁻¹ * v : Rˣ) : R) := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit,
        Units.val_mul, map_mul]
    _ = if ((u⁻¹ * v : Rˣ) : R) = 1 then (Fintype.card Rˣ : ℂ) else 0 :=
      sum_chars _
    _ = _ := by simp only [Units.val_eq_one, inv_mul_eq_one]

theorem complete_character_plancherel (a : Rˣ → ℂ) :
    (∑ χ : MulChar R ℂ, ‖∑ u : Rˣ, a u * χ (u : R)‖ ^ 2) =
      (Fintype.card Rˣ : ℝ) * ∑ u : Rˣ, ‖a u‖ ^ 2 := by
  classical
  have hnorm (χ : MulChar R ℂ) :
      (↑(‖∑ u : Rˣ, a u * χ (u : R)‖ ^ 2) : ℂ) =
        (∑ u : Rˣ, star (a u) * star (χ (u : R))) *
          (∑ v : Rˣ, a v * χ (v : R)) := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    simp only [map_sum, map_mul, starRingEnd_apply]
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum]
  simp_rw [hnorm]
  calc
    (∑ χ : MulChar R ℂ,
        (∑ u : Rˣ, star (a u) * star (χ (u : R))) *
          (∑ v : Rˣ, a v * χ (v : R))) =
      ∑ u : Rˣ, ∑ v : Rˣ,
        (star (a u) * a v) *
          ∑ χ : MulChar R ℂ, star (χ (u : R)) * χ (v : R) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        congr 1
        funext u
        rw [Finset.sum_comm]
        congr 1
        funext v
        calc
          (∑ χ : MulChar R ℂ,
              star (a u) * star (χ (u : R)) * (a v * χ (v : R))) =
            ∑ χ : MulChar R ℂ,
              (star (a u) * a v) * (star (χ (u : R)) * χ (v : R)) := by
              apply Finset.sum_congr rfl
              intro χ _
              ring
          _ = _ := by rfl
    _ = (Fintype.card Rˣ : ℂ) * ∑ u : Rˣ, (↑(‖a u‖ ^ 2) : ℂ) := by
        simp_rw [unit_char_orthogonal]
        simp_rw [mul_ite]
        simp only [mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        simp [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, Finset.mul_sum,
          mul_comm, mul_left_comm]

end FiniteRingSieve

namespace FiniteFieldSieve

variable {F : Type*} [Field F] [Fintype F]

private theorem complex_sum_cauchy {ι : Type*} (S : Finset ι) (x y : ι → ℂ) :
    ‖∑ i ∈ S, x i * y i‖ ^ 2 ≤
      (∑ i ∈ S, ‖x i‖ ^ 2) * ∑ i ∈ S, ‖y i‖ ^ 2 := by
  have htri : ‖∑ i ∈ S, x i * y i‖ ≤ ∑ i ∈ S, ‖x i‖ * ‖y i‖ := by
    simpa only [norm_mul] using norm_sum_le S (fun i => x i * y i)
  have hsquare := (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg
      (fun i hi => mul_nonneg (norm_nonneg _) (norm_nonneg _)))).mpr htri
  exact hsquare.trans (Finset.sum_mul_sq_le_sq_mul_sq S (fun i => ‖x i‖)
    (fun i => ‖y i‖))

private theorem character_norm_le_one (χ : MulChar F ℂ) (u : F) : ‖χ u‖ ≤ 1 := by
  let : Fintype Fˣ := Fintype.ofFinite _
  by_cases hu : u = 0
  · rw [hu, MulChar.map_zero]
    simp
  · let v : Fˣ := Units.mk0 u hu
    have hv : (v : F) = u := rfl
    rw [← hv]
    have h : ‖χ (v : F)‖ = 1 := by
      simpa only [MulChar.coe_equivToUnitHom] using
        Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity v)
    exact h.le

theorem primitive_gauss_norm_sq (χ : MulChar F ℂ) (ψ : AddChar F ℂ)
    (hχ : χ ≠ 1) (hψ : ψ.IsPrimitive) :
    ‖gaussSum χ ψ‖ ^ 2 = (Fintype.card F : ℝ) := by
  have h := gaussSum_mul_gaussSum_eq_card hχ hψ
  rw [← star_gaussSum_eq] at h
  have hnorm : ((‖gaussSum χ ψ‖ ^ 2 : ℝ) : ℂ) =
      gaussSum χ ψ * star (gaussSum χ ψ) := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    simp only [starRingEnd_apply, mul_comm]
  apply Complex.ofReal_inj.mp
  rw [hnorm]
  exact h

theorem gauss_shift_all (χ : MulChar F ℂ) (ψ : AddChar F ℂ)
    (hχ : χ ≠ 1) (n : F) :
    gaussSum χ (ψ.mulShift n) = χ⁻¹ n * gaussSum χ ψ := by
  by_cases hn : n = 0
  · subst n
    simp only [AddChar.mulShift_zero, MulChar.map_zero, zero_mul]
    exact gaussSum_one_right hχ
  · let u : Fˣ := Units.mk0 n hn
    have hu : (u : F) = n := rfl
    rw [← hu]
    exact gaussSum_mulShift_eq χ ψ u

theorem character_gauss_expansion (χ : MulChar F ℂ) (ψ : AddChar F ℂ)
    (hχ : χ ≠ 1) (n : F) :
    χ n * gaussSum χ⁻¹ ψ =
      ∑ u : F, χ⁻¹ u * ψ (n * u) := by
  calc
    χ n * gaussSum χ⁻¹ ψ = gaussSum χ⁻¹ (ψ.mulShift n) := by
      simpa using (gauss_shift_all χ⁻¹ ψ (by simpa using hχ) n).symm
    _ = _ := by simp [gaussSum, AddChar.mulShift_apply, mul_comm]

theorem character_sum_le_additive_energy {ι : Type*} (I : Finset ι)
    (n : ι → F) (a : ι → ℂ) (χ : MulChar F ℂ) (ψ : AddChar F ℂ)
    (hχ : χ ≠ 1) (hψ : ψ.IsPrimitive) :
    ‖∑ i ∈ I, a i * χ (n i)‖ ^ 2 ≤
      ∑ u : F, ‖∑ i ∈ I, a i * ψ (n i * u)‖ ^ 2 := by
  classical
  let g := gaussSum χ⁻¹ ψ
  let T (u : F) := ∑ i ∈ I, a i * ψ (n i * u)
  let S := ∑ i ∈ I, a i * χ (n i)
  have hsum : g * S = ∑ u : F, χ⁻¹ u * T u := by
    calc
      g * S = ∑ i ∈ I, a i * (χ (n i) * g) := by
        rw [mul_comm g S, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i ∈ I, a i *
          (∑ u : F, χ⁻¹ u * ψ (n i * u)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [character_gauss_expansion χ ψ hχ (n i)]
      _ = ∑ u : F, χ⁻¹ u * T u := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  have hmass : (∑ u : F, ‖χ⁻¹ u‖ ^ 2) ≤ (Fintype.card F : ℝ) := by
    calc
      _ ≤ ∑ u : F, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro u _
        have hu := character_norm_le_one χ⁻¹ u
        nlinarith [norm_nonneg (χ⁻¹ u)]
      _ = _ := by simp
  have hcauchy := complex_sum_cauchy (Finset.univ : Finset F)
    (fun u => χ⁻¹ u) T
  have hgauss : ‖g‖ ^ 2 = (Fintype.card F : ℝ) := by
    exact primitive_gauss_norm_sq χ⁻¹ ψ (by simpa using hχ) hψ
  have hnonneg : 0 ≤ ∑ u : F, ‖T u‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hpre : (Fintype.card F : ℝ) * ‖S‖ ^ 2 ≤
      (Fintype.card F : ℝ) * ∑ u : F, ‖T u‖ ^ 2 := by
    calc
      _ = ‖g * S‖ ^ 2 := by rw [norm_mul, mul_pow, hgauss]
      _ = ‖∑ u : F, χ⁻¹ u * T u‖ ^ 2 := by rw [hsum]
      _ ≤ (∑ u : F, ‖χ⁻¹ u‖ ^ 2) * ∑ u : F, ‖T u‖ ^ 2 := hcauchy
      _ ≤ _ := mul_le_mul_of_nonneg_right hmass hnonneg
  have hcard : 0 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  exact (mul_le_mul_iff_of_pos_left hcard).mp hpre

end FiniteFieldSieve

namespace ProductResidueSieve

variable {R S : Type*} [CommRing R] [CommRing S]

def mulCharProd (χ : MulChar R ℂ) (η : MulChar S ℂ) : MulChar (R × S) ℂ where
  toFun x := χ x.1 * η x.2
  map_one' := by simp
  map_mul' x y := by simp [mul_mul_mul_comm]
  map_nonunit' x hx := by
    rw [Prod.isUnit_iff] at hx
    by_cases h₁ : IsUnit x.1
    · have h₂ : ¬IsUnit x.2 := by tauto
      simp [MulChar.map_nonunit η h₂]
    · simp [MulChar.map_nonunit χ h₁]

def addCharProd (ψ : AddChar R ℂ) (φ : AddChar S ℂ) : AddChar (R × S) ℂ where
  toFun x := ψ x.1 * φ x.2
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    simp only [Prod.fst_add, Prod.snd_add, AddChar.map_add_eq_mul]
    ring

@[simp] theorem mulCharProd_apply (χ : MulChar R ℂ) (η : MulChar S ℂ) (x : R × S) :
    mulCharProd χ η x = χ x.1 * η x.2 := rfl

@[simp] theorem addCharProd_apply (ψ : AddChar R ℂ) (φ : AddChar S ℂ) (x : R × S) :
    addCharProd ψ φ x = ψ x.1 * φ x.2 := rfl

end ProductResidueSieve

open MeasureTheory Real
open scoped FourierTransform SchwartzMap

open scoped ContDiff

namespace FourierBridge

theorem schwartz_log_inversion (g : 𝓢(ℝ, ℂ)) (y : ℝ) :
    g y = ∫ t : ℝ,
      Complex.exp ((↑(2 * Real.pi * inner ℝ t y) * Complex.I)) * (𝓕 g) t := by
  have hinv : (𝓕⁻ (𝓕 g) : 𝓢(ℝ, ℂ)) = g := by simp
  have h := congrArg (fun f : 𝓢(ℝ, ℂ) => f y) hinv
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h
  simpa only [smul_eq_mul] using h.symm

noncomputable def logProfile
    (W : ℝ → ℂ) (F : ℝ → ℂ) (R a : ℝ)
    (hWc : HasCompactSupport W)
    (hWs : ContDiff ℝ ∞ W)
    (hFs : ContDiff ℝ ∞ F) : 𝓢(ℝ, ℂ) := by
  let G : ℝ → ℂ := fun y => W y * F (R * Real.exp (a * y))
  have harg : ContDiff ℝ ∞ (fun y : ℝ => R * Real.exp (a * y)) := by
    fun_prop
  have hGs : ContDiff ℝ ∞ G := by
    dsimp [G]
    exact hWs.mul (hFs.comp harg)
  have hGc : HasCompactSupport G := by
    dsimp [G]
    exact hWc.mul_right
  exact hGc.toSchwartzMap hGs

theorem logProfile_apply
    (W : ℝ → ℂ) (F : ℝ → ℂ) (R a y : ℝ)
    (hWc : HasCompactSupport W)
    (hWs : ContDiff ℝ ∞ W)
    (hFs : ContDiff ℝ ∞ F) :
    logProfile W F R a hWc hWs hFs y = W y * F (R * Real.exp (a * y)) := rfl

theorem smooth_log_separation
    (W : ℝ → ℂ) (F : ℝ → ℂ) (R a y : ℝ)
    (hWc : HasCompactSupport W)
    (hWs : ContDiff ℝ ∞ W)
    (hFs : ContDiff ℝ ∞ F) :
    W y * F (R * Real.exp (a * y)) =
      ∫ t : ℝ, Complex.exp ((↑(2 * Real.pi * inner ℝ t y) * Complex.I)) *
        (𝓕 (logProfile W F R a hWc hWs hFs)) t := by
  rw [← logProfile_apply W F R a y hWc hWs hFs]
  exact schwartz_log_inversion _ _

theorem fourier_coefficient_moment (g : 𝓢(ℝ, ℂ)) (J : ℕ) :
    ∫ t : ℝ, ‖t‖ ^ J * ‖(𝓕 g) t‖ ≤
      (2 ^ (volume : Measure ℝ).integrablePower *
        ∫ t : ℝ, (1 + ‖t‖) ^ (-(volume : Measure ℝ).integrablePower : ℝ)) *
      ((SchwartzMap.seminorm ℝ 0 0) (𝓕 g) +
        (SchwartzMap.seminorm ℝ (J + (volume : Measure ℝ).integrablePower) 0) (𝓕 g)) := by
  simpa using SchwartzMap.integral_pow_mul_iteratedFDeriv_le ℝ volume (𝓕 g) J 0

theorem logProfile_coefficient_integrable
    (W F : ℝ → ℂ) (R a : ℝ) (J : ℕ)
    (hWc : HasCompactSupport W)
    (hWs : ContDiff ℝ ∞ W)
    (hFs : ContDiff ℝ ∞ F) :
    Integrable (fun t : ℝ => ‖t‖ ^ J *
      ‖(𝓕 (logProfile W F R a hWc hWs hFs)) t‖) volume :=
  (𝓕 (logProfile W F R a hWc hWs hFs)).integrable_pow_mul volume J

theorem logProfile_coefficient_moment
    (W F : ℝ → ℂ) (R a : ℝ) (J : ℕ)
    (hWc : HasCompactSupport W)
    (hWs : ContDiff ℝ ∞ W)
    (hFs : ContDiff ℝ ∞ F) :
    ∫ t : ℝ, ‖t‖ ^ J * ‖(𝓕 (logProfile W F R a hWc hWs hFs)) t‖ ≤
      (2 ^ (volume : Measure ℝ).integrablePower *
        ∫ t : ℝ, (1 + ‖t‖) ^ (-(volume : Measure ℝ).integrablePower : ℝ)) *
      ((SchwartzMap.seminorm ℝ 0 0)
          (𝓕 (logProfile W F R a hWc hWs hFs)) +
        (SchwartzMap.seminorm ℝ (J + (volume : Measure ℝ).integrablePower) 0)
          (𝓕 (logProfile W F R a hWc hWs hFs))) :=
  fourier_coefficient_moment _ J

theorem logProfile_pointwise_decay
    (W F : ℝ → ℂ) (R a m CW CF : ℝ) (A : ℕ)
    (hR : 0 ≤ R) (hm : 0 < m) (hm1 : m ≤ 1)
    (hCW : 0 ≤ CW) (hCF : 0 ≤ CF)
    (hWbound : ∀ y, ‖W y‖ ≤ CW)
    (hlower : ∀ y, W y ≠ 0 → m ≤ Real.exp (a * y))
    (hFdecay : ∀ u, 0 ≤ u → (1 + u) ^ A * ‖F u‖ ≤ CF)
    (y : ℝ) :
    m ^ A * (1 + R) ^ A * ‖W y * F (R * Real.exp (a * y))‖ ≤
      CW * CF := by
  by_cases hWy : W y = 0
  · simp [hWy, mul_nonneg hCW hCF]
  have hE : m ≤ Real.exp (a * y) := hlower y hWy
  have hu : 0 ≤ R * Real.exp (a * y) := by positivity
  have hscale : m * (1 + R) ≤ 1 + R * Real.exp (a * y) := by
    nlinarith [mul_nonneg hR (sub_nonneg.mpr hE)]
  have hpow : (m * (1 + R)) ^ A ≤
      (1 + R * Real.exp (a * y)) ^ A := by gcongr
  have hbase : (m * (1 + R)) ^ A * ‖F (R * Real.exp (a * y))‖ ≤ CF :=
    (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans
      (hFdecay _ hu)
  rw [Complex.norm_mul]
  calc
    m ^ A * (1 + R) ^ A * (‖W y‖ * ‖F (R * Real.exp (a * y))‖) =
      ‖W y‖ * ((m * (1 + R)) ^ A * ‖F (R * Real.exp (a * y))‖) := by rw [mul_pow]; ring
    _ ≤ CW * ((m * (1 + R)) ^ A * ‖F (R * Real.exp (a * y))‖) :=
      mul_le_mul_of_nonneg_right (hWbound y) (by positivity)
    _ ≤ CW * CF := mul_le_mul_of_nonneg_left hbase hCW

theorem logProfile_zero_seminorm_decay
    (W F : ℝ → ℂ) (R a m CW CF : ℝ) (A : ℕ)
    (hR : 0 ≤ R) (hm : 0 < m) (hm1 : m ≤ 1)
    (hCW : 0 ≤ CW) (hCF : 0 ≤ CF)
    (hWbound : ∀ y, ‖W y‖ ≤ CW)
    (hlower : ∀ y, W y ≠ 0 → m ≤ Real.exp (a * y))
    (hFdecay : ∀ u, 0 ≤ u → (1 + u) ^ A * ‖F u‖ ≤ CF)
    (hWc : HasCompactSupport W)
    (hWs : ContDiff ℝ ∞ W)
    (hFs : ContDiff ℝ ∞ F) :
    m ^ A * (1 + R) ^ A *
      (SchwartzMap.seminorm ℝ 0 0) (logProfile W F R a hWc hWs hFs) ≤
      CW * CF := by
  let g := logProfile W F R a hWc hWs hFs
  let scale := m ^ A * (1 + R) ^ A
  have hscale : 0 < scale := by dsimp [scale]; positivity
  have hnum : 0 ≤ CW * CF := mul_nonneg hCW hCF
  have hbound : ∀ y, ‖g y‖ ≤ CW * CF / scale := by
    intro y
    apply (le_div_iff₀ hscale).mpr
    have hp := logProfile_pointwise_decay W F R a m CW CF A hR hm hm1
      hCW hCF hWbound hlower hFdecay y
    simpa [g, scale, logProfile_apply, mul_comm, mul_left_comm, mul_assoc] using hp
  have hsemi : (SchwartzMap.seminorm ℝ 0 0) g ≤ CW * CF / scale := by
    apply SchwartzMap.seminorm_le_bound ℝ 0 0 g (div_nonneg hnum hscale.le)
    intro y
    simpa using hbound y
  calc
    scale * (SchwartzMap.seminorm ℝ 0 0) g ≤ scale * (CW * CF / scale) :=
      mul_le_mul_of_nonneg_left hsemi hscale.le
    _ = CW * CF := by field_simp

theorem exp_argument_derivative_bound
    (R a y H : ℝ) (i : ℕ)
    (hR : 0 ≤ R) (hH : 1 ≤ H)
    (ha : |a| ≤ H) (hexp : Real.exp (a * y) ≤ H)
    (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (fun z : ℝ => R * Real.exp (a * z)) y‖ ≤
      (H ^ 2 * (1 + R)) ^ i := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hR,
    abs_of_pos (Real.exp_pos _), abs_pow]
  have hpowH : H ≤ H ^ i := by
    calc H = H ^ 1 := by ring
         _ ≤ H ^ i := pow_le_pow_right₀ hH hi
  have hpowR : R ≤ (1 + R) ^ i := by
    calc R ≤ 1 + R := by linarith
         _ = (1 + R) ^ 1 := by ring
         _ ≤ (1 + R) ^ i := pow_le_pow_right₀ (by linarith) hi
  calc
    R * (|a| ^ i * Real.exp (a * y)) ≤ R * (H ^ i * H) := by gcongr
    _ ≤ (1 + R) ^ i * (H ^ i * H ^ i) := by gcongr
    _ = (H ^ 2 * (1 + R)) ^ i := by simp only [mul_pow, pow_two]; ring

theorem coupled_factor_derivative_bound
    (F : ℝ → ℂ) (R a y H CF : ℝ) (A n j : ℕ)
    (hF : ContDiff ℝ ∞ F)
    (hR : 0 ≤ R) (hH : 1 ≤ H)
    (ha : |a| ≤ H) (hexp : Real.exp (a * y) ≤ H)
    (hj : j ≤ n)
    (_hCF : 0 ≤ CF)
    (hFdecay : ∀ i ≤ n, ∀ u, 0 ≤ u →
      (1 + u) ^ (A + n) * ‖iteratedFDeriv ℝ i F u‖ ≤ CF) :
    ‖iteratedFDeriv ℝ j (fun z : ℝ => F (R * Real.exp (a * z))) y‖ ≤
      j.factorial * (CF / (1 + R * Real.exp (a * y)) ^ (A + n)) *
        (H ^ 2 * (1 + R)) ^ j := by
  have harg : ContDiff ℝ ∞ (fun z : ℝ => R * Real.exp (a * z)) := by fun_prop
  have hu : 0 ≤ R * Real.exp (a * y) := by positivity
  have hden : 0 < (1 + R * Real.exp (a * y)) ^ (A + n) := by positivity
  apply norm_iteratedFDeriv_comp_le hF harg (by simp) y
  · intro i hi
    apply (le_div_iff₀ hden).mpr
    simpa [mul_comm] using hFdecay i (hi.trans hj) _ hu
  · intro i hi₁ hi₂
    exact exp_argument_derivative_bound R a y H i hR hH ha hexp hi₁

theorem derivative_scale_absorption
    (R u m H CF : ℝ) (A n j : ℕ)
    (hR : 0 ≤ R) (hm : 0 < m)
    (_hH : 0 ≤ H) (hCF : 0 ≤ CF)
    (hu : 0 ≤ u) (hlower : m * (1 + R) ≤ 1 + u)
    (hj : j ≤ n) :
    m ^ (A + n) * (1 + R) ^ A *
      ((j.factorial : ℝ) * (CF / (1 + u) ^ (A + n)) *
        (H ^ 2 * (1 + R)) ^ j) ≤
      (j.factorial : ℝ) * CF * (H ^ 2) ^ j := by
  have hRp : 1 ≤ 1 + R := by linarith
  have hden : 0 < (1 + u) ^ (A + n) := by positivity
  have hpowR : (1 + R) ^ (A + j) ≤ (1 + R) ^ (A + n) :=
    pow_le_pow_right₀ hRp (Nat.add_le_add_left hj A)
  have hscale : m ^ (A + n) * (1 + R) ^ A * (1 + R) ^ j ≤
      (1 + u) ^ (A + n) := by
    calc
      m ^ (A + n) * (1 + R) ^ A * (1 + R) ^ j =
          m ^ (A + n) * (1 + R) ^ (A + j) := by rw [pow_add]; ring
      _ ≤ m ^ (A + n) * (1 + R) ^ (A + n) :=
        mul_le_mul_of_nonneg_left hpowR (by positivity)
      _ = (m * (1 + R)) ^ (A + n) := by rw [mul_pow]
      _ ≤ (1 + u) ^ (A + n) := by gcongr
  let Q : ℝ := (j.factorial : ℝ) * CF * (H ^ 2) ^ j
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hQscale : Q * (m ^ (A + n) * (1 + R) ^ A * (1 + R) ^ j) ≤
      Q * (1 + u) ^ (A + n) := mul_le_mul_of_nonneg_left hscale hQ
  calc
    m ^ (A + n) * (1 + R) ^ A *
        ((j.factorial : ℝ) * (CF / (1 + u) ^ (A + n)) *
          (H ^ 2 * (1 + R)) ^ j) =
      Q * (m ^ (A + n) * (1 + R) ^ A * (1 + R) ^ j) /
        (1 + u) ^ (A + n) := by dsimp [Q]; rw [mul_pow]; ring
    _ ≤ Q := (div_le_iff₀ hden).mpr (by simpa [mul_comm, mul_left_comm, mul_assoc] using hQscale)
    _ = (j.factorial : ℝ) * CF * (H ^ 2) ^ j := rfl

theorem coupled_factor_uniform_derivative
    (F : ℝ → ℂ) (R a y m H CF : ℝ) (A n j : ℕ)
    (hF : ContDiff ℝ ∞ F)
    (hR : 0 ≤ R) (hm : 0 < m) (hm1 : m ≤ 1)
    (hH : 1 ≤ H) (ha : |a| ≤ H)
    (hexpLower : m ≤ Real.exp (a * y))
    (hexpUpper : Real.exp (a * y) ≤ H)
    (hj : j ≤ n) (hCF : 0 ≤ CF)
    (hFdecay : ∀ i ≤ n, ∀ u, 0 ≤ u →
      (1 + u) ^ (A + n) * ‖iteratedFDeriv ℝ i F u‖ ≤ CF) :
    m ^ (A + n) * (1 + R) ^ A *
      ‖iteratedFDeriv ℝ j (fun z : ℝ => F (R * Real.exp (a * z))) y‖ ≤
        (j.factorial : ℝ) * CF * (H ^ 2) ^ j := by
  have hcomp := coupled_factor_derivative_bound F R a y H CF A n j hF hR hH
    ha hexpUpper hj hCF hFdecay
  have hscale : 0 ≤ m ^ (A + n) * (1 + R) ^ A := by positivity
  have hlower : m * (1 + R) ≤ 1 + R * Real.exp (a * y) := by
    nlinarith [mul_nonneg hR (sub_nonneg.mpr hexpLower)]
  exact (mul_le_mul_of_nonneg_left hcomp hscale).trans
    (derivative_scale_absorption R (R * Real.exp (a * y)) m H CF A n j
      hR hm (by linarith) hCF (by positivity) hlower hj)

theorem logProfile_derivative_decay
    (W F : ℝ → ℂ) (R a m H CW CF : ℝ) (A n : ℕ)
    (hWs : ContDiff ℝ ∞ W) (hFs : ContDiff ℝ ∞ F)
    (hR : 0 ≤ R) (hm : 0 < m) (hm1 : m ≤ 1)
    (hH : 1 ≤ H) (ha : |a| ≤ H)
    (hCW : 0 ≤ CW) (hCF : 0 ≤ CF)
    (hWderiv : ∀ i ≤ n, ∀ y,
      ‖iteratedFDeriv ℝ i W y‖ ≤ CW)
    (hwindow : ∀ y,
      (∃ i ≤ n, ‖iteratedFDeriv ℝ i W y‖ ≠ 0) →
        m ≤ Real.exp (a * y) ∧ Real.exp (a * y) ≤ H)
    (hFdecay : ∀ i ≤ n, ∀ u, 0 ≤ u →
      (1 + u) ^ (A + n) * ‖iteratedFDeriv ℝ i F u‖ ≤ CF)
    (y : ℝ) :
    m ^ (A + n) * (1 + R) ^ A *
      ‖iteratedFDeriv ℝ n (fun z : ℝ => W z * F (R * Real.exp (a * z))) y‖ ≤
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * CW *
          ((n - i).factorial * CF * (H ^ 2) ^ (n - i)) := by
  have harg : ContDiff ℝ ∞ (fun z : ℝ => R * Real.exp (a * z)) := by fun_prop
  have hG : ContDiff ℝ ∞ (fun z : ℝ => F (R * Real.exp (a * z))) :=
    hFs.comp harg
  have hprod := norm_iteratedFDeriv_mul_le hWs hG y (n := n) (by simp)
  have hscale : 0 ≤ m ^ (A + n) * (1 + R) ^ A := by positivity
  calc
    m ^ (A + n) * (1 + R) ^ A *
        ‖iteratedFDeriv ℝ n (fun z : ℝ => W z * F (R * Real.exp (a * z))) y‖ ≤
      (m ^ (A + n) * (1 + R) ^ A) *
        (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i W y‖ *
          ‖iteratedFDeriv ℝ (n - i)
            (fun z : ℝ => F (R * Real.exp (a * z))) y‖) :=
      mul_le_mul_of_nonneg_left hprod hscale
    _ = ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i W y‖ *
          ((m ^ (A + n) * (1 + R) ^ A) *
            ‖iteratedFDeriv ℝ (n - i)
              (fun z : ℝ => F (R * Real.exp (a * z))) y‖) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * CW *
          ((n - i).factorial * CF * (H ^ 2) ^ (n - i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hWi : ‖iteratedFDeriv ℝ i W y‖ = 0
      · simp [hWi]
        positivity
      obtain ⟨hLower, hUpper⟩ := hwindow y ⟨i, hi', hWi⟩
      have hGbound := coupled_factor_uniform_derivative F R a y m H CF A n
        (n - i) hFs hR hm hm1 hH ha hLower hUpper (Nat.sub_le n i)
        hCF hFdecay
      have hWbound := hWderiv i hi' y
      gcongr

theorem logProfile_uniform_seminorm
    (W F : ℝ → ℂ) (R a m H L CW CF : ℝ) (A n k : ℕ)
    (hWc : HasCompactSupport W)
    (hWs : ContDiff ℝ ∞ W) (hFs : ContDiff ℝ ∞ F)
    (hR : 0 ≤ R) (hm : 0 < m) (hm1 : m ≤ 1)
    (hH : 1 ≤ H) (ha : |a| ≤ H)
    (hL : 0 ≤ L) (hCW : 0 ≤ CW) (hCF : 0 ≤ CF)
    (hWderiv : ∀ i ≤ n, ∀ y,
      ‖iteratedFDeriv ℝ i W y‖ ≤ CW)
    (hwindow : ∀ y,
      (∃ i ≤ n, ‖iteratedFDeriv ℝ i W y‖ ≠ 0) →
        m ≤ Real.exp (a * y) ∧
        Real.exp (a * y) ≤ H ∧ |y| ≤ L)
    (hFdecay : ∀ i ≤ n, ∀ u, 0 ≤ u →
      (1 + u) ^ (A + n) * ‖iteratedFDeriv ℝ i F u‖ ≤ CF) :
    m ^ (A + n) * (1 + R) ^ A *
      (SchwartzMap.seminorm ℝ k n) (logProfile W F R a hWc hWs hFs) ≤
      L ^ k * (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * CW *
          ((n - i).factorial * CF * (H ^ 2) ^ (n - i))) := by
  let g := logProfile W F R a hWc hWs hFs
  have hgeq : (g : ℝ → ℂ) = fun z => W z * F (R * Real.exp (a * z)) := by
    funext z
    exact logProfile_apply W F R a z hWc hWs hFs
  let scale := m ^ (A + n) * (1 + R) ^ A
  let C := ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * CW *
          ((n - i).factorial * CF * (H ^ 2) ^ (n - i))
  have hscale : 0 < scale := by dsimp [scale]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hLC : 0 ≤ L ^ k * C := by positivity
  have hpoint (y : ℝ) :
      scale * (|y| ^ k * ‖iteratedDeriv n g y‖) ≤ L ^ k * C := by
    by_cases hactive : ∃ i ≤ n, ‖iteratedFDeriv ℝ i W y‖ ≠ 0
    · obtain ⟨hlower, hupper, habs⟩ := hwindow y hactive
      have hraw := logProfile_derivative_decay W F R a m H CW CF A n
        hWs hFs hR hm hm1 hH ha hCW hCF hWderiv
        (by intro z hz; obtain ⟨h₁,h₂,_⟩ := hwindow z hz; exact ⟨h₁,h₂⟩)
        hFdecay y
      have hnorm : scale * ‖iteratedDeriv n g y‖ ≤ C := by
        rw [hgeq]
        simpa [scale, C, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hraw
      calc
        scale * (|y| ^ k * ‖iteratedDeriv n g y‖) =
          |y| ^ k * (scale * ‖iteratedDeriv n g y‖) := by ring
        _ ≤ |y| ^ k * C :=
          mul_le_mul_of_nonneg_left hnorm (pow_nonneg (abs_nonneg _) _)
        _ ≤ L ^ k * C :=
          mul_le_mul_of_nonneg_right (by gcongr) hC
    · have hzero (i : ℕ) (hi : i ≤ n) :
          ‖iteratedFDeriv ℝ i W y‖ = 0 := by
        by_contra hne
        exact hactive ⟨i, hi, hne⟩
      have harg : ContDiff ℝ ∞ (fun z : ℝ => R * Real.exp (a * z)) := by fun_prop
      have hG : ContDiff ℝ ∞ (fun z : ℝ => F (R * Real.exp (a * z))) :=
        hFs.comp harg
      have hprod := norm_iteratedFDeriv_mul_le hWs hG y (n := n) (by simp)
      have hsumzero :
          (∑ i ∈ Finset.range (n + 1),
            (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i W y‖ *
              ‖iteratedFDeriv ℝ (n - i)
                (fun z : ℝ => F (R * Real.exp (a * z))) y‖) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [hzero i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
        ring
      have hnormzero : ‖iteratedDeriv n g y‖ = 0 := by
        have hzero' :
            ‖iteratedFDeriv ℝ n
              (fun z : ℝ => W z * F (R * Real.exp (a * z))) y‖ = 0 :=
          le_antisymm (hprod.trans_eq hsumzero) (norm_nonneg _)
        rw [hgeq]
        simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hzero'
      simp [hnormzero, hLC]
  have hsemi : (SchwartzMap.seminorm ℝ k n) g ≤ L ^ k * C / scale := by
    apply SchwartzMap.seminorm_le_bound' ℝ k n g (div_nonneg hLC hscale.le)
    intro y
    exact (le_div_iff₀ hscale).mpr (by simpa [mul_comm, mul_left_comm, mul_assoc] using hpoint y)
  calc
    scale * (SchwartzMap.seminorm ℝ k n) g ≤ scale * (L ^ k * C / scale) :=
      mul_le_mul_of_nonneg_left hsemi hscale.le
    _ = L ^ k * C := by field_simp

theorem fourier_seminorm_from_derivative_integrals
    (g : 𝓢(ℝ, ℂ)) (k : ℕ) :
    (SchwartzMap.seminorm ℝ k 0) (𝓕 g) ≤
      (2 : ℝ) ^ k *
        ∑ p ∈ Finset.range 1 ×ˢ Finset.range (k + 1),
          ∫ v : ℝ, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 g v‖ := by
  have hpoint (w : ℝ) :=
    Real.pow_mul_norm_iteratedFDeriv_fourier_le
      (K := ⊤) (N := ⊤) (f := (g : ℝ → ℂ)) (g.smooth ⊤)
      (by intro a b ha hb; exact g.integrable_pow_mul_iteratedFDeriv volume a b)
      (k := 0) (n := k) (by simp) (by simp) w
  have hpoint' (w : ℝ) :
      ‖w‖ ^ k * ‖(𝓕 g) w‖ ≤
        (2 : ℝ) ^ k *
          ∑ p ∈ Finset.range 1 ×ˢ Finset.range (k + 1),
            ∫ v : ℝ, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 g v‖ := by
    simpa [SchwartzMap.fourier_coe] using hpoint w
  apply SchwartzMap.seminorm_le_bound ℝ k 0 (𝓕 g) (by positivity)
  intro w
  simpa using hpoint' w

theorem uniform_fourier_seminorm_transfer
    (g : 𝓢(ℝ, ℂ)) (k : ℕ) (S C : ℝ)
    (hS : 0 ≤ S) (_hC : 0 ≤ C)
    (hsource : ∀ i ≤ k,
      S * ((SchwartzMap.seminorm ℝ 0 i) g +
        (SchwartzMap.seminorm ℝ (volume : Measure ℝ).integrablePower i) g) ≤ C) :
    S * (SchwartzMap.seminorm ℝ k 0) (𝓕 g) ≤
      (2 : ℝ) ^ k * (k + 1) *
        (2 ^ (volume : Measure ℝ).integrablePower *
          ∫ t : ℝ, (1 + ‖t‖) ^ (-(volume : Measure ℝ).integrablePower : ℝ)) * C := by
  let V : ℝ := 2 ^ (volume : Measure ℝ).integrablePower *
    ∫ t : ℝ, (1 + ‖t‖) ^ (-(volume : Measure ℝ).integrablePower : ℝ)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hI (i : ℕ) (hi : i ≤ k) :
      S * (∫ t : ℝ, ‖iteratedFDeriv ℝ i g t‖) ≤ V * C := by
    have hbase := SchwartzMap.integral_pow_mul_iteratedFDeriv_le ℝ volume g 0 i
    have hbase' :
        (∫ t : ℝ, ‖iteratedFDeriv ℝ i g t‖) ≤
          V * ((SchwartzMap.seminorm ℝ 0 i) g +
            (SchwartzMap.seminorm ℝ (volume : Measure ℝ).integrablePower i) g) := by
      simpa [V] using hbase
    calc
      S * (∫ t : ℝ, ‖iteratedFDeriv ℝ i g t‖) ≤
          S * (V * ((SchwartzMap.seminorm ℝ 0 i) g +
            (SchwartzMap.seminorm ℝ (volume : Measure ℝ).integrablePower i) g)) :=
        mul_le_mul_of_nonneg_left hbase' hS
      _ = V * (S * ((SchwartzMap.seminorm ℝ 0 i) g +
            (SchwartzMap.seminorm ℝ (volume : Measure ℝ).integrablePower i) g)) := by ring
      _ ≤ V * C := mul_le_mul_of_nonneg_left (hsource i hi) hV
  have hFourier := fourier_seminorm_from_derivative_integrals g k
  calc
    S * (SchwartzMap.seminorm ℝ k 0) (𝓕 g) ≤
      S * ((2 : ℝ) ^ k *
        ∑ p ∈ Finset.range 1 ×ˢ Finset.range (k + 1),
          ∫ t : ℝ, ‖t‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 g t‖) :=
      mul_le_mul_of_nonneg_left hFourier hS
    _ = (2 : ℝ) ^ k *
      ∑ p ∈ Finset.range 1 ×ˢ Finset.range (k + 1),
        S * (∫ t : ℝ, ‖t‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 g t‖) := by
      simp only [Finset.mul_sum]
      ring_nf
    _ ≤ (2 : ℝ) ^ k *
      ∑ _p ∈ Finset.range 1 ×ˢ Finset.range (k + 1), V * C := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro p hp
      have hp0 : p.1 = 0 := by
        have hlt := Finset.mem_range.mp (Finset.mem_product.mp hp).1
        omega
      have hp2 : p.2 ≤ k := Nat.lt_succ_iff.mp
        (Finset.mem_range.mp (Finset.mem_product.mp hp).2)
      simpa [hp0] using hI p.2 hp2
    _ = (2 : ℝ) ^ k * (k + 1) * V * C := by
      simp []
      ring
    _ = (2 : ℝ) ^ k * (k + 1) *
        (2 ^ (volume : Measure ℝ).integrablePower *
          ∫ t : ℝ, (1 + ‖t‖) ^ (-(volume : Measure ℝ).integrablePower : ℝ)) * C := rfl

private theorem combineCoefficient (J p : ℕ) (x y z S C V : ℝ)
    (hs : 0 ≤ S) (hv : 0 ≤ V) (hz : z ≤ V * (x + y))
    (hx : S * x ≤ (2 : ℝ) ^ (0 : ℕ) * (((0 : ℕ) : ℝ) + 1) * V * C)
    (hy : S * y ≤ (2 : ℝ) ^ (J + p) * (((J + p : ℕ) : ℝ) + 1) * V * C) :
    S * z ≤ V * ((2 : ℝ) ^ 0 * (0 + 1) * V * C +
      (2 : ℝ) ^ (J + p) * (J + p + 1) * V * C) := by
  rw [Nat.cast_zero] at hx
  rw [Nat.cast_add] at hy
  apply (mul_le_mul_of_nonneg_left hz hs).trans
  rw [mul_left_comm, mul_add S]
  exact mul_le_mul_of_nonneg_left (add_le_add hx hy) hv

set_option maxHeartbeats 400000 in
theorem uniform_fourier_coefficient_moment
    (g : 𝓢(ℝ, ℂ)) (J : ℕ) (S C : ℝ)
    (hS : 0 ≤ S) (hC : 0 ≤ C)
    (hsource : ∀ i ≤ J + (volume : Measure ℝ).integrablePower,
      S * ((SchwartzMap.seminorm ℝ 0 i) g +
        (SchwartzMap.seminorm ℝ (volume : Measure ℝ).integrablePower i) g) ≤ C) :
    S * (∫ t : ℝ, ‖t‖ ^ J * ‖(𝓕 g) t‖) ≤
      (2 ^ (volume : Measure ℝ).integrablePower *
        ∫ t : ℝ, (1 + ‖t‖) ^ (-(volume : Measure ℝ).integrablePower : ℝ)) *
      ((2 : ℝ) ^ 0 * (0 + 1) *
        (2 ^ (volume : Measure ℝ).integrablePower *
          ∫ t : ℝ, (1 + ‖t‖) ^ (-(volume : Measure ℝ).integrablePower : ℝ)) * C +
        (2 : ℝ) ^ (J + (volume : Measure ℝ).integrablePower) *
          (J + (volume : Measure ℝ).integrablePower + 1) *
          (2 ^ (volume : Measure ℝ).integrablePower *
            ∫ t : ℝ, (1 + ‖t‖) ^ (-(volume : Measure ℝ).integrablePower : ℝ)) * C) := by
  exact combineCoefficient J (volume : Measure ℝ).integrablePower
    _ _ _ S C _ hS (by positivity) (fourier_coefficient_moment g J)
    (uniform_fourier_seminorm_transfer g 0 S C hS hC
      (fun i hi => hsource i (hi.trans (Nat.zero_le _))))
    (uniform_fourier_seminorm_transfer g (J + (volume : Measure ℝ).integrablePower) S C hS hC
      hsource)

noncomputable def profileDerivativeConstant (n : ℕ) (H CW CF : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * CW *
      ((n - i).factorial * CF * (H ^ 2) ^ (n - i))

theorem profileDerivativeConstant_nonneg (n : ℕ) (H CW CF : ℝ)
    (hCW : 0 ≤ CW) (hCF : 0 ≤ CF) :
    0 ≤ profileDerivativeConstant n H CW CF := by
  unfold profileDerivativeConstant
  apply Finset.sum_nonneg
  intro i hi
  positivity

noncomputable def profileMomentConstant (K : ℕ) (L H CW CF : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (K + 1),
    (1 + L ^ (volume : Measure ℝ).integrablePower) *
      profileDerivativeConstant j H CW CF

theorem profileMomentConstant_nonneg (K : ℕ) (L H CW CF : ℝ)
    (hL : 0 ≤ L) (hCW : 0 ≤ CW) (hCF : 0 ≤ CF) :
    0 ≤ profileMomentConstant K L H CW CF := by
  unfold profileMomentConstant
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (by positivity)
    (profileDerivativeConstant_nonneg j H CW CF hCW hCF)

theorem profileMomentConstant_dominates (K j : ℕ) (L H CW CF : ℝ)
    (hL : 0 ≤ L) (hCW : 0 ≤ CW) (hCF : 0 ≤ CF) (hj : j ≤ K) :
    (1 + L ^ (volume : Measure ℝ).integrablePower) *
      profileDerivativeConstant j H CW CF ≤
      profileMomentConstant K L H CW CF := by
  unfold profileMomentConstant
  apply Finset.single_le_sum
    (f := fun i : ℕ =>
      (1 + L ^ (volume : Measure ℝ).integrablePower) *
        profileDerivativeConstant i H CW CF)
    (a := j)
  · intro i hi
    exact mul_nonneg (by positivity)
      (profileDerivativeConstant_nonneg i H CW CF hCW hCF)
  · exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj)

theorem uniform_logProfile_source_pair
    (W F : ℝ → ℂ) (R a m H L CW CF C : ℝ) (A K n : ℕ)
    (hWc : HasCompactSupport W)
    (hWs : ContDiff ℝ ∞ W) (hFs : ContDiff ℝ ∞ F)
    (hR : 0 ≤ R) (hm : 0 < m) (hm1 : m ≤ 1)
    (hH : 1 ≤ H) (ha : |a| ≤ H)
    (hL : 0 ≤ L) (hCW : 0 ≤ CW) (hCF : 0 ≤ CF)
    (hn : n ≤ K)
    (hWderiv : ∀ i ≤ K, ∀ y,
      ‖iteratedFDeriv ℝ i W y‖ ≤ CW)
    (hwindow : ∀ y,
      (∃ i ≤ K, ‖iteratedFDeriv ℝ i W y‖ ≠ 0) →
        m ≤ Real.exp (a * y) ∧
        Real.exp (a * y) ≤ H ∧ |y| ≤ L)
    (hFdecay : ∀ j ≤ K, ∀ i ≤ j, ∀ u, 0 ≤ u →
      (1 + u) ^ (A + j) * ‖iteratedFDeriv ℝ i F u‖ ≤ CF)
    (hCbound : ∀ j ≤ K,
      (1 + L ^ (volume : Measure ℝ).integrablePower) *
        profileDerivativeConstant j H CW CF ≤ C) :
    (m ^ (A + K) * (1 + R) ^ A) *
      ((SchwartzMap.seminorm ℝ 0 n)
          (logProfile W F R a hWc hWs hFs) +
        (SchwartzMap.seminorm ℝ (volume : Measure ℝ).integrablePower n)
          (logProfile W F R a hWc hWs hFs)) ≤ C := by
  let p := (volume : Measure ℝ).integrablePower
  let D : ℝ := profileDerivativeConstant n H CW CF
  let g := logProfile W F R a hWc hWs hFs
  have hWderiv_n : ∀ i ≤ n, ∀ y,
      ‖iteratedFDeriv ℝ i W y‖ ≤ CW := by
    intro i hi y
    exact hWderiv i (hi.trans hn) y
  have hwindow_n : ∀ y,
      (∃ i ≤ n, ‖iteratedFDeriv ℝ i W y‖ ≠ 0) →
        m ≤ Real.exp (a * y) ∧
        Real.exp (a * y) ≤ H ∧ |y| ≤ L := by
    intro y hy
    obtain ⟨i, hi, hnonzero⟩ := hy
    exact hwindow y ⟨i, hi.trans hn, hnonzero⟩
  have hFdecay_n : ∀ i ≤ n, ∀ u, 0 ≤ u →
      (1 + u) ^ (A + n) * ‖iteratedFDeriv ℝ i F u‖ ≤ CF :=
    hFdecay n hn
  have hzero := logProfile_uniform_seminorm W F R a m H L CW CF A n 0
    hWc hWs hFs hR hm hm1 hH ha hL hCW hCF
    hWderiv_n hwindow_n hFdecay_n
  have hp := logProfile_uniform_seminorm W F R a m H L CW CF A n p
    hWc hWs hFs hR hm hm1 hH ha hL hCW hCF
    hWderiv_n hwindow_n hFdecay_n
  have hscale : m ^ (A + K) * (1 + R) ^ A ≤
      m ^ (A + n) * (1 + R) ^ A :=
    mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hm.le hm1 (by omega)) (by positivity)
  have hsemi0 : 0 ≤ (SchwartzMap.seminorm ℝ 0 n) g := by positivity
  have hsemip : 0 ≤ (SchwartzMap.seminorm ℝ p n) g := by positivity
  have hzero' : (m ^ (A + K) * (1 + R) ^ A) *
      (SchwartzMap.seminorm ℝ 0 n) g ≤ D := by
    calc
      _ ≤ (m ^ (A + n) * (1 + R) ^ A) *
          (SchwartzMap.seminorm ℝ 0 n) g :=
        mul_le_mul_of_nonneg_right hscale hsemi0
      _ ≤ D := by simpa [D, profileDerivativeConstant, g] using hzero
  have hp' : (m ^ (A + K) * (1 + R) ^ A) *
      (SchwartzMap.seminorm ℝ p n) g ≤ L ^ p * D := by
    calc
      _ ≤ (m ^ (A + n) * (1 + R) ^ A) *
          (SchwartzMap.seminorm ℝ p n) g :=
        mul_le_mul_of_nonneg_right hscale hsemip
      _ ≤ L ^ p * D := by simpa [D, profileDerivativeConstant, g, p] using hp
  calc
    (m ^ (A + K) * (1 + R) ^ A) *
        ((SchwartzMap.seminorm ℝ 0 n) g +
          (SchwartzMap.seminorm ℝ p n) g) =
        (m ^ (A + K) * (1 + R) ^ A) *
          (SchwartzMap.seminorm ℝ 0 n) g +
        (m ^ (A + K) * (1 + R) ^ A) *
          (SchwartzMap.seminorm ℝ p n) g := by ring
    _ ≤ D + L ^ p * D := add_le_add hzero' hp'
    _ = (1 + L ^ p) * D := by ring
    _ ≤ C := by simpa [D, p] using hCbound n hn

theorem uniform_logProfile_coefficient_moment
    (W F : ℝ → ℂ) (R a m H L CW CF C : ℝ) (A J : ℕ)
    (hWc : HasCompactSupport W)
    (hWs : ContDiff ℝ ∞ W) (hFs : ContDiff ℝ ∞ F)
    (hR : 0 ≤ R) (hm : 0 < m) (hm1 : m ≤ 1)
    (hH : 1 ≤ H) (ha : |a| ≤ H)
    (hL : 0 ≤ L) (hCW : 0 ≤ CW) (hCF : 0 ≤ CF) (hC : 0 ≤ C)
    (hWderiv : ∀ i ≤ J + (volume : Measure ℝ).integrablePower, ∀ y,
      ‖iteratedFDeriv ℝ i W y‖ ≤ CW)
    (hwindow : ∀ y,
      (∃ i ≤ J + (volume : Measure ℝ).integrablePower,
        ‖iteratedFDeriv ℝ i W y‖ ≠ 0) →
        m ≤ Real.exp (a * y) ∧
        Real.exp (a * y) ≤ H ∧ |y| ≤ L)
    (hFdecay : ∀ j ≤ J + (volume : Measure ℝ).integrablePower,
      ∀ i ≤ j, ∀ u, 0 ≤ u →
        (1 + u) ^ (A + j) * ‖iteratedFDeriv ℝ i F u‖ ≤ CF)
    (hCbound : ∀ j ≤ J + (volume : Measure ℝ).integrablePower,
      (1 + L ^ (volume : Measure ℝ).integrablePower) *
        profileDerivativeConstant j H CW CF ≤ C) :
    (m ^ (A + (J + (volume : Measure ℝ).integrablePower)) *
      (1 + R) ^ A) *
      (∫ t : ℝ, ‖t‖ ^ J *
        ‖(𝓕 (logProfile W F R a hWc hWs hFs)) t‖) ≤
      (2 ^ (volume : Measure ℝ).integrablePower *
        ∫ t : ℝ, (1 + ‖t‖) ^ (-(volume : Measure ℝ).integrablePower : ℝ)) *
      ((2 : ℝ) ^ 0 * (0 + 1) *
        (2 ^ (volume : Measure ℝ).integrablePower *
          ∫ t : ℝ, (1 + ‖t‖) ^ (-(volume : Measure ℝ).integrablePower : ℝ)) * C +
        (2 : ℝ) ^ (J + (volume : Measure ℝ).integrablePower) *
          (J + (volume : Measure ℝ).integrablePower + 1) *
          (2 ^ (volume : Measure ℝ).integrablePower *
            ∫ t : ℝ, (1 + ‖t‖) ^ (-(volume : Measure ℝ).integrablePower : ℝ)) * C) := by
  apply uniform_fourier_coefficient_moment _ J _ C (by positivity) hC
  intro i hi
  exact uniform_logProfile_source_pair W F R a m H L CW CF C A
    (J + (volume : Measure ℝ).integrablePower) i
    hWc hWs hFs hR hm hm1 hH ha hL hCW hCF hi
    hWderiv hwindow hFdecay hCbound

theorem uniform_logProfile_coefficient_moment_explicit
    (W F : ℝ → ℂ) (R a m H L CW CF : ℝ) (A J : ℕ)
    (hWc : HasCompactSupport W)
    (hWs : ContDiff ℝ ∞ W) (hFs : ContDiff ℝ ∞ F)
    (hR : 0 ≤ R) (hm : 0 < m) (hm1 : m ≤ 1)
    (hH : 1 ≤ H) (ha : |a| ≤ H)
    (hL : 0 ≤ L) (hCW : 0 ≤ CW) (hCF : 0 ≤ CF)
    (hWderiv : ∀ i ≤ J + (volume : Measure ℝ).integrablePower, ∀ y,
      ‖iteratedFDeriv ℝ i W y‖ ≤ CW)
    (hwindow : ∀ y,
      (∃ i ≤ J + (volume : Measure ℝ).integrablePower,
        ‖iteratedFDeriv ℝ i W y‖ ≠ 0) →
        m ≤ Real.exp (a * y) ∧
        Real.exp (a * y) ≤ H ∧ |y| ≤ L)
    (hFdecay : ∀ j ≤ J + (volume : Measure ℝ).integrablePower,
      ∀ i ≤ j, ∀ u, 0 ≤ u →
        (1 + u) ^ (A + j) * ‖iteratedFDeriv ℝ i F u‖ ≤ CF) :
    (m ^ (A + (J + (volume : Measure ℝ).integrablePower)) *
      (1 + R) ^ A) *
      (∫ t : ℝ, ‖t‖ ^ J *
        ‖(𝓕 (logProfile W F R a hWc hWs hFs)) t‖) ≤
      (2 ^ (volume : Measure ℝ).integrablePower *
        ∫ t : ℝ, (1 + ‖t‖) ^ (-(volume : Measure ℝ).integrablePower : ℝ)) *
      ((2 : ℝ) ^ 0 * (0 + 1) *
        (2 ^ (volume : Measure ℝ).integrablePower *
          ∫ t : ℝ, (1 + ‖t‖) ^ (-(volume : Measure ℝ).integrablePower : ℝ)) *
          profileMomentConstant (J + (volume : Measure ℝ).integrablePower)
            L H CW CF +
        (2 : ℝ) ^ (J + (volume : Measure ℝ).integrablePower) *
          (J + (volume : Measure ℝ).integrablePower + 1) *
          (2 ^ (volume : Measure ℝ).integrablePower *
            ∫ t : ℝ, (1 + ‖t‖) ^ (-(volume : Measure ℝ).integrablePower : ℝ)) *
          profileMomentConstant (J + (volume : Measure ℝ).integrablePower)
            L H CW CF) := by
  apply uniform_logProfile_coefficient_moment W F R a m H L CW CF
    (profileMomentConstant (J + (volume : Measure ℝ).integrablePower)
      L H CW CF) A J
    hWc hWs hFs hR hm hm1 hH ha hL hCW hCF
    (profileMomentConstant_nonneg _ L H CW CF hL hCW hCF)
    hWderiv hwindow hFdecay
  intro j hj
  exact profileMomentConstant_dominates _ j L H CW CF hL hCW hCF hj

noncomputable def coefficientMomentBound (J : ℕ) (C : ℝ) : ℝ :=
  let p := (volume : Measure ℝ).integrablePower
  let V : ℝ := 2 ^ p * ∫ t : ℝ, (1 + ‖t‖) ^ (-(p : ℝ))
  V * (V * C + (2 : ℝ) ^ (J + p) * (J + p + 1) * V * C)

theorem coefficientMomentBound_nonneg (J : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    0 ≤ coefficientMomentBound J C := by
  unfold coefficientMomentBound
  positivity

theorem uniform_fourier_one_plus_moment
    (g : 𝓢(ℝ, ℂ)) (J : ℕ) (S C : ℝ)
    (hS : 0 ≤ S) (hC : 0 ≤ C)
    (hsource : ∀ i ≤ J + (volume : Measure ℝ).integrablePower,
      S * ((SchwartzMap.seminorm ℝ 0 i) g +
        (SchwartzMap.seminorm ℝ (volume : Measure ℝ).integrablePower i) g) ≤ C) :
    S * (∫ t : ℝ, (1 + ‖t‖) ^ J * ‖(𝓕 g) t‖) ≤
      (2 : ℝ) ^ J *
        (coefficientMomentBound 0 C + coefficientMomentBound J C) := by
  let b := 𝓕 g
  have hI0 : Integrable (fun t : ℝ => ‖b t‖) volume := by
    simpa using b.integrable_pow_mul volume 0
  have hIJ : Integrable (fun t : ℝ => ‖t‖ ^ J * ‖b t‖) volume :=
    b.integrable_pow_mul volume J
  have hIrhs : Integrable
      (fun t : ℝ => (2 : ℝ) ^ J *
        (‖b t‖ + ‖t‖ ^ J * ‖b t‖)) volume :=
    (hI0.add hIJ).const_mul _
  have hpoint (t : ℝ) :
      (1 + ‖t‖) ^ J * ‖b t‖ ≤
        (2 : ℝ) ^ J * (‖b t‖ + ‖t‖ ^ J * ‖b t‖) := by
    have hpow := add_pow_le (show (0 : ℝ) ≤ 1 by norm_num) (norm_nonneg t) J
    have htwo : (2 : ℝ) ^ (J - 1) ≤ (2 : ℝ) ^ J :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le J 1)
    calc
      (1 + ‖t‖) ^ J * ‖b t‖ ≤
          (2 : ℝ) ^ (J - 1) * (1 ^ J + ‖t‖ ^ J) * ‖b t‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ (2 : ℝ) ^ J * (1 ^ J + ‖t‖ ^ J) * ‖b t‖ := by
        gcongr
      _ = (2 : ℝ) ^ J * (‖b t‖ + ‖t‖ ^ J * ‖b t‖) := by
        simp; ring
  have hintegral :
      (∫ t : ℝ, (1 + ‖t‖) ^ J * ‖b t‖) ≤
        (2 : ℝ) ^ J *
          ((∫ t : ℝ, ‖b t‖) +
            (∫ t : ℝ, ‖t‖ ^ J * ‖b t‖)) := by
    calc
      _ ≤ ∫ t : ℝ, (2 : ℝ) ^ J *
          (‖b t‖ + ‖t‖ ^ J * ‖b t‖) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall (by intro t; positivity))
          hIrhs (Filter.Eventually.of_forall hpoint)
      _ = (2 : ℝ) ^ J *
          ((∫ t : ℝ, ‖b t‖) +
            (∫ t : ℝ, ‖t‖ ^ J * ‖b t‖)) := by
        rw [integral_const_mul, integral_add hI0 hIJ]
  have hbound0 := uniform_fourier_coefficient_moment g 0 S C hS hC
    (by intro i hi; exact hsource i (by omega))
  have hboundJ := uniform_fourier_coefficient_moment g J S C hS hC hsource
  calc
    S * (∫ t : ℝ, (1 + ‖t‖) ^ J * ‖b t‖) ≤
        S * ((2 : ℝ) ^ J *
          ((∫ t : ℝ, ‖b t‖) +
            (∫ t : ℝ, ‖t‖ ^ J * ‖b t‖))) :=
      mul_le_mul_of_nonneg_left hintegral hS
    _ = (2 : ℝ) ^ J *
        (S * (∫ t : ℝ, ‖b t‖) +
          S * (∫ t : ℝ, ‖t‖ ^ J * ‖b t‖)) := by ring
    _ ≤ (2 : ℝ) ^ J *
        (coefficientMomentBound 0 C + coefficientMomentBound J C) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add
      · simpa [coefficientMomentBound, b] using hbound0
      · simpa [coefficientMomentBound, b] using hboundJ

noncomputable def logPhase (t y : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t * y : ℝ) : ℂ) * Complex.I)

theorem logPhase_add (t u v : ℝ) :
    logPhase t (u + v) = logPhase t u * logPhase t v := by
  unfold logPhase
  convert Complex.exp_add _ _ using 1 ; push_cast ; ring_nf

theorem logPhase_zero (t : ℝ) : logPhase t 0 = 1 := by
  simp [logPhase]

theorem logPhase_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (t : ℝ) (z : ι → ℝ) :
    logPhase t (∑ i ∈ s, z i) = ∏ i ∈ s, logPhase t (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logPhase_zero]
  | @insert i s hi ih => simp [hi, logPhase_add, ih]

theorem coupled_cutoff_active
    {ι : Type*} [Fintype ι]
    (W : ι → ℝ → ℂ) (V : ℝ → ℂ) (a y M : ι → ℝ)
    (hwindow : ∀ j z, W j z ≠ 0 → |z| ≤ M j)
    (hVone : ∀ s,
      |s| ≤ ∑ j : ι, |a j| * M j → V s = 1)
    (hprod : (∏ j : ι, W j (y j)) ≠ 0) :
    V (∑ j : ι, a j * y j) = 1 := by
  classical
  apply hVone
  calc
    |∑ j : ι, a j * y j| ≤ ∑ j : ι, |a j * y j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : ι, |a j| * M j := by
      apply Finset.sum_le_sum
      intro j hj
      have hnonzero : W j (y j) ≠ 0 :=
        (Finset.prod_ne_zero_iff.mp hprod) j (Finset.mem_univ j)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hwindow j (y j) hnonzero) (abs_nonneg _)

theorem exists_complex_smooth_cutoff (T : ℝ) (hT : 0 ≤ T) :
    ∃ V : ℝ → ℂ,
      HasCompactSupport V ∧
      ContDiff ℝ ∞ V ∧
      (∀ s, |s| ≤ T → V s = 1) ∧
      tsupport V ⊆ Set.Icc (-(T + 1)) (T + 1) ∧
      V 0 = 1 := by
  let U : Set ℝ := Set.Ioo (-(T + 1)) (T + 1)
  let K : Set ℝ := Set.Icc (-T) T
  have hU : IsOpen U := isOpen_Ioo
  have hK : IsClosed K := isClosed_Icc
  have hKU : K ⊆ U := by
    intro s hs
    rcases hs with ⟨hleft, hright⟩
    constructor <;> linarith
  obtain ⟨f, hf, _, hsupport, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hU hK hKU
  let V : ℝ → ℂ := fun s => (f s : ℂ)
  have hf' : ContDiff ℝ ∞ f := by simpa using hf
  have hVs : ContDiff ℝ ∞ V := Complex.ofRealCLM.contDiff.comp hf'
  have hVsupport : Function.support V = Function.support f := by
    ext s
    simp [V, Function.mem_support]
  have hVsupportI : Function.support V ⊆
      Set.Icc (-(T + 1)) (T + 1) := by
    intro s hs
    rw [hVsupport, hsupport] at hs
    exact ⟨hs.1.le, hs.2.le⟩
  have hVtsupportI : tsupport V ⊆
      Set.Icc (-(T + 1)) (T + 1) :=
    closure_minimal hVsupportI isClosed_Icc
  have hVc : HasCompactSupport V :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hVsupportI
  have hone' : ∀ s, |s| ≤ T → V s = 1 := by
    intro s hs
    have hsK : s ∈ K := by simpa [K, abs_le] using hs
    have hfs : f s = 1 := (hone s).mp hsK
    simp [V, hfs]
  exact ⟨V, hVc, hVs, hone', hVtsupportI,
    hone' 0 (by simpa using hT)⟩

theorem exists_complex_smooth_cutoff_with_derivative_bounds
    (T : ℝ) (K : ℕ) (hT : 0 ≤ T) :
    ∃ (V : ℝ → ℂ) (CW : ℝ),
      HasCompactSupport V ∧ ContDiff ℝ ∞ V ∧
      (∀ s, |s| ≤ T → V s = 1) ∧
      0 ≤ CW ∧
      (∀ i ≤ K, ∀ y, ‖iteratedFDeriv ℝ i V y‖ ≤ CW) ∧
      (∀ y,
        (∃ i ≤ K, ‖iteratedFDeriv ℝ i V y‖ ≠ 0) →
          Real.exp (-(T + 1)) ≤ Real.exp y ∧
          Real.exp y ≤ Real.exp (T + 1) ∧ |y| ≤ T + 1) := by
  obtain ⟨V, hVc, hVs, hVone, hVsupport, _⟩ :=
    exists_complex_smooth_cutoff T hT
  obtain ⟨CW, hCW, hVderiv⟩ :=
    hVc.exists_bound_iteratedFDeriv hVs K
  refine ⟨V, CW, hVc, hVs, hVone, hCW, hVderiv, ?_⟩
  intro y hy
  obtain ⟨i, hi, hnonzero⟩ := hy
  have hyderiv : y ∈ Function.support (iteratedFDeriv ℝ i V) := by
    simpa [Function.mem_support] using hnonzero
  have hysupport : y ∈ tsupport V :=
    (support_iteratedFDeriv_subset i) hyderiv
  have hyinterval := hVsupport hysupport
  have hylower : -(T + 1) ≤ y := hyinterval.1
  have hyupper : y ≤ T + 1 := hyinterval.2
  constructor
  · exact Real.exp_le_exp.mpr hylower
  constructor
  · exact Real.exp_le_exp.mpr hyupper
  · exact abs_le.mpr ⟨hylower, hyupper⟩

noncomputable def schwartzDerivativeDecayConstant
    (F : 𝓢(ℝ, ℂ)) (M K : ℕ) : ℝ :=
  (2 : ℝ) ^ M *
    ∑ i ∈ Finset.range (K + 1),
      ((SchwartzMap.seminorm ℝ 0 i) F +
        (SchwartzMap.seminorm ℝ M i) F)

theorem schwartzDerivativeDecayConstant_nonneg
    (F : 𝓢(ℝ, ℂ)) (M K : ℕ) :
    0 ≤ schwartzDerivativeDecayConstant F M K := by
  unfold schwartzDerivativeDecayConstant
  positivity

theorem schwartz_derivative_decay_finite
    (F : 𝓢(ℝ, ℂ)) (A K j i : ℕ) (u : ℝ)
    (hj : j ≤ K) (hi : i ≤ j) (hu : 0 ≤ u) :
    (1 + u) ^ (A + j) * ‖iteratedFDeriv ℝ i F u‖ ≤
      schwartzDerivativeDecayConstant F (A + K) K := by
  let M := A + K
  let T : ℝ := (SchwartzMap.seminorm ℝ 0 i) F +
    (SchwartzMap.seminorm ℝ M i) F
  let N : ℝ := ‖iteratedFDeriv ℝ i F u‖
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hpow : (1 + u) ^ (A + j) ≤ (1 + u) ^ M :=
    pow_le_pow_right₀ (by linarith) (by dsimp [M]; omega)
  have hadd := add_pow_le (show (0 : ℝ) ≤ 1 by norm_num) hu M
  have htwo : (2 : ℝ) ^ (M - 1) ≤ (2 : ℝ) ^ M :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le M 1)
  have hsum : (1 + u) ^ M * N ≤ (2 : ℝ) ^ M *
      (N + u ^ M * N) := by
    calc
      (1 + u) ^ M * N ≤
          (2 : ℝ) ^ (M - 1) * (1 ^ M + u ^ M) * N :=
        mul_le_mul_of_nonneg_right hadd hN
      _ ≤ (2 : ℝ) ^ M * (1 ^ M + u ^ M) * N := by
        gcongr
      _ = (2 : ℝ) ^ M * (N + u ^ M * N) := by
        simp; ring
  have h0 : N ≤ (SchwartzMap.seminorm ℝ 0 i) F := by
    simpa [N] using SchwartzMap.le_seminorm ℝ 0 i F u
  have hM : u ^ M * N ≤ (SchwartzMap.seminorm ℝ M i) F := by
    simpa [N, Real.norm_eq_abs, abs_of_nonneg hu] using
      SchwartzMap.le_seminorm ℝ M i F u
  have hT : N + u ^ M * N ≤ T := add_le_add h0 hM
  have hTnonneg : 0 ≤ T := by dsimp [T]; positivity
  have hTsum : T ≤ ∑ k ∈ Finset.range (K + 1),
      ((SchwartzMap.seminorm ℝ 0 k) F +
        (SchwartzMap.seminorm ℝ M k) F) := by
    apply Finset.single_le_sum
      (f := fun k : ℕ =>
        (SchwartzMap.seminorm ℝ 0 k) F +
          (SchwartzMap.seminorm ℝ M k) F)
      (a := i)
    · intro k hk
      positivity
    · exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hi.trans hj))
  calc
    (1 + u) ^ (A + j) * N ≤ (1 + u) ^ M * N :=
      mul_le_mul_of_nonneg_right hpow hN
    _ ≤ (2 : ℝ) ^ M * (N + u ^ M * N) := hsum
    _ ≤ (2 : ℝ) ^ M * T :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    _ ≤ (2 : ℝ) ^ M *
        (∑ k ∈ Finset.range (K + 1),
          ((SchwartzMap.seminorm ℝ 0 k) F +
            (SchwartzMap.seminorm ℝ M k) F)) :=
      mul_le_mul_of_nonneg_left hTsum (by positivity)
    _ = schwartzDerivativeDecayConstant F (A + K) K := rfl

theorem coupled_log_separation
    {ι : Type*} [Fintype ι]
    (W : ι → ℝ → ℂ) (F V : ℝ → ℂ) (R : ℝ)
    (a y : ι → ℝ)
    (hVc : HasCompactSupport V)
    (hVs : ContDiff ℝ ∞ V)
    (hFs : ContDiff ℝ ∞ F)
    (hactive : (∏ j : ι, W j (y j)) ≠ 0 →
      V (∑ j : ι, a j * y j) = 1) :
    (∏ j : ι, W j (y j)) *
      F (R * Real.exp (∑ j : ι, a j * y j)) =
      ∫ t : ℝ,
        (∏ j : ι, W j (y j) * logPhase t (a j * y j)) *
          (𝓕 (logProfile V F R 1 hVc hVs hFs)) t := by
  classical
  let s : ℝ := ∑ j : ι, a j * y j
  let P : ℂ := ∏ j : ι, W j (y j)
  let b := 𝓕 (logProfile V F R 1 hVc hVs hFs)
  have hsep : V s * F (R * Real.exp s) =
      ∫ t : ℝ, logPhase t s * b t := by
    calc
      V s * F (R * Real.exp s) =
          ∫ t : ℝ, Complex.exp
            ((↑(2 * Real.pi * inner ℝ t s) * Complex.I)) * b t := by
        simpa [b] using
          (smooth_log_separation V F R 1 s hVc hVs hFs)
      _ = ∫ t : ℝ, logPhase t s * b t := by
        apply integral_congr_ae
        filter_upwards [] with t
        congr 1
        simp only [logPhase, Real.inner_apply]
        congr 1
        push_cast
        ring
  have hcut : P * F (R * Real.exp s) =
      P * (V s * F (R * Real.exp s)) := by
    by_cases hP : P = 0
    · simp [hP]
    · rw [hactive (by simpa [P, s] using hP)]
      ring
  calc
    P * F (R * Real.exp s) = P * (V s * F (R * Real.exp s)) := hcut
    _ = P * (∫ t : ℝ, logPhase t s * b t) := by rw [hsep]
    _ = ∫ t : ℝ, P * (logPhase t s * b t) := by
      rw [integral_const_mul]
    _ = ∫ t : ℝ,
          (∏ j : ι, W j (y j) * logPhase t (a j * y j)) * b t := by
      apply integral_congr_ae
      filter_upwards [] with t
      rw [show logPhase t s = ∏ j : ι, logPhase t (a j * y j) by
        simpa [s] using logPhase_sum (Finset.univ : Finset ι) t
          (fun j => a j * y j)]
      rw [Finset.prod_mul_distrib]
      simp only [P]
      ring

theorem coupled_log_coefficient_bound
    (V F : ℝ → ℂ) (R m H L CW CF : ℝ) (A J : ℕ)
    (hVc : HasCompactSupport V)
    (hVs : ContDiff ℝ ∞ V) (hFs : ContDiff ℝ ∞ F)
    (hR : 0 ≤ R) (hm : 0 < m) (hm1 : m ≤ 1)
    (hH : 1 ≤ H) (hL : 0 ≤ L)
    (hCW : 0 ≤ CW) (hCF : 0 ≤ CF)
    (hVderiv : ∀ i ≤ J + (volume : Measure ℝ).integrablePower, ∀ y,
      ‖iteratedFDeriv ℝ i V y‖ ≤ CW)
    (hwindow : ∀ y,
      (∃ i ≤ J + (volume : Measure ℝ).integrablePower,
        ‖iteratedFDeriv ℝ i V y‖ ≠ 0) →
        m ≤ Real.exp y ∧ Real.exp y ≤ H ∧ |y| ≤ L)
    (hFdecay : ∀ j ≤ J + (volume : Measure ℝ).integrablePower,
      ∀ i ≤ j, ∀ u, 0 ≤ u →
        (1 + u) ^ (A + j) * ‖iteratedFDeriv ℝ i F u‖ ≤ CF) :
    (m ^ (A + (J + (volume : Measure ℝ).integrablePower)) *
      (1 + R) ^ A) *
      (∫ t : ℝ, (1 + ‖t‖) ^ J *
        ‖(𝓕 (logProfile V F R 1 hVc hVs hFs)) t‖) ≤
      (2 : ℝ) ^ J *
        (coefficientMomentBound 0
          (profileMomentConstant (J + (volume : Measure ℝ).integrablePower)
            L H CW CF) +
        coefficientMomentBound J
          (profileMomentConstant (J + (volume : Measure ℝ).integrablePower)
            L H CW CF)) := by
  apply uniform_fourier_one_plus_moment _ J _ _ (by positivity)
    (profileMomentConstant_nonneg _ L H CW CF hL hCW hCF)
  intro i hi
  exact uniform_logProfile_source_pair V F R 1 m H L CW CF
    (profileMomentConstant (J + (volume : Measure ℝ).integrablePower)
      L H CW CF) A
    (J + (volume : Measure ℝ).integrablePower) i
    hVc hVs hFs hR hm hm1 hH (by simpa using hH)
    hL hCW hCF hi hVderiv
    (by simpa only [one_mul] using hwindow)
    hFdecay
    (by intro j hj
        exact profileMomentConstant_dominates _ j L H CW CF
          hL hCW hCF hj)

theorem coupled_log_separation_schwartz
    {ι : Type*} [Fintype ι]
    (W : ι → ℝ → ℂ) (F : 𝓢(ℝ, ℂ)) (a M : ι → ℝ)
    (hM : ∀ j, 0 ≤ M j)
    (hWwindow : ∀ j z, W j z ≠ 0 → |z| ≤ M j)
    (A J : ℕ) :
    ∃ (b : ℝ → ℝ → ℂ) (C : ℝ), 0 ≤ C ∧
      ∀ R : ℝ, 0 ≤ R →
        (∀ y : ι → ℝ,
          (∏ j : ι, W j (y j)) *
            F (R * Real.exp (∑ j : ι, a j * y j)) =
          ∫ t : ℝ,
            (∏ j : ι, W j (y j) * logPhase t (a j * y j)) *
              b R t) ∧
        (1 + R) ^ A *
          (∫ t : ℝ, (1 + ‖t‖) ^ J * ‖b R t‖) ≤ C := by
  classical
  let T : ℝ := ∑ j : ι, |a j| * M j
  have hT : 0 ≤ T := by
    dsimp [T]
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (abs_nonneg _) (hM j)
  let K : ℕ := J + (volume : Measure ℝ).integrablePower
  let L : ℝ := T + 1
  let m : ℝ := Real.exp (-L)
  let H : ℝ := Real.exp L
  let CF : ℝ := schwartzDerivativeDecayConstant F (A + K) K
  have hL : 0 ≤ L := by dsimp [L]; linarith
  have hm : 0 < m := Real.exp_pos _
  have hm1 : m ≤ 1 := by
    dsimp [m]
    simpa using (Real.exp_le_exp.mpr (show -L ≤ 0 by linarith))
  have hH : 1 ≤ H := by
    dsimp [H]
    simpa using (Real.exp_le_exp.mpr hL)
  have hCF : 0 ≤ CF := schwartzDerivativeDecayConstant_nonneg F (A + K) K
  obtain ⟨V, CW, hVc, hVs, hVone, hCW, hVderiv, hwindow⟩ :=
    exists_complex_smooth_cutoff_with_derivative_bounds T K hT
  let b : ℝ → ℝ → ℂ :=
    fun R t => (𝓕 (logProfile V F R 1 hVc hVs (F.smooth ⊤))) t
  let P : ℝ := profileMomentConstant K L H CW CF
  let B : ℝ := (2 : ℝ) ^ J *
    (coefficientMomentBound 0 P + coefficientMomentBound J P)
  let C : ℝ := B / m ^ (A + K)
  have hP : 0 ≤ P :=
    profileMomentConstant_nonneg K L H CW CF hL hCW hCF
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg (by positivity)
      (add_nonneg
        (coefficientMomentBound_nonneg 0 P hP)
        (coefficientMomentBound_nonneg J P hP))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨b, C, hC, ?_⟩
  intro R hR
  constructor
  · intro y
    have hactive : (∏ j : ι, W j (y j)) ≠ 0 →
        V (∑ j : ι, a j * y j) = 1 :=
      coupled_cutoff_active W V a y M hWwindow
        (by simpa [T] using hVone)
    simpa [b] using coupled_log_separation W F V R a y
      hVc hVs (F.smooth ⊤) hactive
  · have hbound := coupled_log_coefficient_bound V F R m H L CW CF A J
      hVc hVs (F.smooth ⊤) hR hm hm1 hH hL hCW hCF
      (by simpa [K] using hVderiv)
      (by simpa [m, H, L, K] using hwindow)
      (by intro j hj i hi u hu
          exact schwartz_derivative_decay_finite F A K j i u
            (by simpa [K] using hj) hi hu)
    have hmPow : 0 < m ^ (A + K) := pow_pos hm _
    dsimp [C]
    apply (le_div_iff₀ hmPow).mpr
    simpa [B, P, b, K, m, H, L, CF,
      mul_comm, mul_left_comm, mul_assoc] using hbound

end FourierBridge

end OAI
