import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book004Stickelberger

-- Catalan.Height.Projective
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan
variable {L : Type*} [Field L] [NumberField L]

lemma height_projective_integral_le (a b : L) (ha : a ≠ 0) (hb : b ≠ 0)
    (hai : IsIntegral ℤ a) (hbi : IsIntegral ℤ b)
    (C : ℝ) (hC : 1 ≤ C)
    (harch : ∀ w : InfinitePlace L, max (w a) (w b) ≤ C) :
    logHeight (a / b) ≤ Real.log C := by
  classical
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hquot : a / b ≠ 0 := div_ne_zero ha hb
  have hvec : (![a, b] : Fin 2 → L) ≠ 0 := by
    intro hz
    have he : a = 0 := by simpa using congrFun hz 0
    exact hquot (by rw [he, zero_div])
  have hsup (v : L → ℝ) : (⨆ i : Fin 2, v (![a, b] i)) = max (v a) (v b) := by
    have he : (fun i : Fin 2 => v (![a, b] i)) = ![v a, v b] := by
      funext i
      fin_cases i <;> rfl
    rw [he]
    apply eq_of_forall_ge_iff
    simp [ciSup_le_iff, Fin.forall_fin_two]
  have hfinite (v : FinitePlace L) : max (v a) (v b) ≤ 1 := by
    apply max_le
    · rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one L v.maximalIdeal (⟨a, hai⟩ : 𝓞 L)
    · rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one L v.maximalIdeal (⟨b, hbi⟩ : 𝓞 L)
  have hfin : 0 ≤ (∏ᶠ v : FinitePlace L, max (v a) (v b)) ∧
      (∏ᶠ v : FinitePlace L, max (v a) (v b)) ≤ 1 := by
    apply finprod_induction (fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
    · exact ⟨zero_le_one, le_rfl⟩
    · intro x y hx hy
      exact ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩
    · intro v
      exact ⟨(apply_nonneg v a).trans (le_max_left _ _), hfinite v⟩
  have hinf : (∏ w : InfinitePlace L, max (w a) (w b) ^ w.mult) ≤
      C ^ Module.finrank ℚ L := by
    calc
      _ ≤ ∏ w : InfinitePlace L, C ^ w.mult := by
        apply Finset.prod_le_prod₀
        · intro w _
          exact pow_nonneg ((apply_nonneg w a).trans (le_max_left _ _)) _
        · intro w _
          exact pow_le_pow_left₀ ((apply_nonneg w a).trans (le_max_left _ _)) (harch w) _
      _ = C ^ Module.finrank ℚ L := by
        rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hheight : Height.mulHeight₁ (a / b) ≤ C ^ Module.finrank ℚ L := by
    rw [Height.mulHeight₁_div_eq_mulHeight, NumberField.mulHeight_eq hvec]
    simp only [hsup]
    simpa only [mul_one] using mul_le_mul hinf hfin.2 hfin.1
      (pow_nonneg hC0 (Module.finrank ℚ L))
  have hlog : Height.logHeight₁ (a / b) ≤
      (Module.finrank ℚ L : ℝ) * Real.log C := by
    have he := Real.log_le_log (Height.mulHeight₁_pos (a / b)) hheight
    simpa only [← Height.logHeight₁_eq_log_mulHeight₁, Real.log_pow] using he
  have hd : 0 < (Module.finrank ℚ L : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ L)
  rw [logHeight_eq_normalized]
  calc
    (Module.finrank ℚ L : ℝ)⁻¹ * Height.logHeight₁ (a / b) ≤
        (Module.finrank ℚ L : ℝ)⁻¹ * ((Module.finrank ℚ L : ℝ) * Real.log C) :=
      mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hd.le)
    _ = Real.log C := by field_simp

end Catalan
end
end


-- Catalan.Mihailescu.PositiveProducts
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
local instance instPositiveProductsFintypeG : Fintype (G p K) := Fintype.ofFinite _

lemma upow_xmζ_eq_nat_prod (x : ℤ) (hp2 : p ≠ 2) (Θ : R p K)
    (hΘ : ∀ τ, 0 ≤ Θ.coeff τ) :
    ((upow p K (xmζ p K x hp2) Θ : Kˣ) : K) =
      ∏ τ : G p K, ((x : K) - τ (ζ p K)) ^ (Θ.coeff τ).toNat := by
  rw [upow_fintype]
  change (Units.coeHom K) (∏ τ, actUnit p K τ (xmζ p K x hp2) ^ Θ.coeff τ) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro τ _
  change (((actUnit p K τ (xmζ p K x hp2)) ^ Θ.coeff τ : Kˣ) : K) = _
  rw [Units.val_zpow_eq_zpow_val, ← Int.toNat_of_nonneg (hΘ τ), zpow_natCast]
  congr 1
  change τ ((x : K) - ζ p K) = (x : K) - τ (ζ p K)
  simp only [map_sub, map_intCast]

lemma integral_upow_xmζ_of_nonneg (x : ℤ) (hp2 : p ≠ 2) (Θ : R p K)
    (hΘ : ∀ τ, 0 ≤ Θ.coeff τ) :
    IsIntegral ℤ ((upow p K (xmζ p K x hp2) Θ : Kˣ) : K) := by
  rw [upow_xmζ_eq_nat_prod p K x hp2 Θ hΘ]
  apply IsIntegral.prod
  intro τ _
  exact ((isIntegral_intCast x).sub (integral_conj_zeta p K τ)).pow _

omit [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K] in
lemma sum_coeff_toNat_eq_size (Θ : R p K) (hΘ : ∀ τ, 0 ≤ Θ.coeff τ) :
    (∑ τ : G p K, (Θ.coeff τ).toNat : ℕ) = (size p K Θ).toNat := by
  have hs : (∑ τ : G p K, (Θ.coeff τ).toNat : ℕ) = size p K Θ := by
    push_cast
    rw [size_eq_sum]
    apply Finset.sum_congr rfl
    intro τ _
    rw [Int.toNat_of_nonneg (hΘ τ), abs_of_nonneg (hΘ τ)]
  exact_mod_cast congrArg Int.toNat hs

lemma infinitePlace_upow_xmζ_le (x : ℤ) (hp2 : p ≠ 2) (Θ : R p K)
    (hΘ : ∀ τ, 0 ≤ Θ.coeff τ) (w : InfinitePlace K) :
    w ((upow p K (xmζ p K x hp2) Θ : Kˣ) : K) ≤
      ((|x| : ℝ) + 1) ^ (size p K Θ).toNat := by
  rw [upow_xmζ_eq_nat_prod p K x hp2 Θ hΘ, map_prod]
  have hfactor (τ : G p K) : w ((x : K) - τ (ζ p K)) ≤ (|x| : ℝ) + 1 := by
    rw [← w.mk_embedding, InfinitePlace.apply]
    simp only [map_sub, map_intCast]
    simpa only [norm_conj_zeta, Complex.norm_intCast, Int.norm_eq_abs] using
      (norm_sub_le (x : ℂ) (w.embedding (τ (ζ p K))))
  calc
    (∏ τ : G p K, w (((x : K) - τ (ζ p K)) ^ (Θ.coeff τ).toNat)) ≤
        ∏ τ : G p K, ((|x| : ℝ) + 1) ^ (Θ.coeff τ).toNat := by
      apply Finset.prod_le_prod₀
      · intro τ _; positivity
      · intro τ _
        rw [map_pow]
        exact pow_le_pow_left₀ (apply_nonneg w _) (hfactor τ) _
    _ = ((|x| : ℝ) + 1) ^ (size p K Θ).toNat := by
      rw [Finset.prod_pow_eq_pow_sum, sum_coeff_toNat_eq_size p K Θ hΘ]

end Catalan
end
end


-- Catalan.Mihailescu.GroupRingHeight
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma prop44_height (x : ℤ) (hp2 : p ≠ 2) (Θ : R p K) :
    logHeight ((upow p K (xmζ p K x hp2) Θ : Kˣ) : K) ≤
      (((size p K Θ : ℝ) + |(weight p K Θ : ℝ)|) / 2) *
        Real.log ((|x| : ℝ) + 1) := by
  let P := posPart p K Θ
  let N := negPart p K Θ
  let A : K := ((upow p K (xmζ p K x hp2) P : Kˣ) : K)
  let B : K := ((upow p K (xmζ p K x hp2) N : Kˣ) : K)
  let M : ℕ := (max (size p K P) (size p K N)).toNat
  have hP (τ : G p K) : 0 ≤ P.coeff τ := le_max_right _ _
  have hN (τ : G p K) : 0 ≤ N.coeff τ := le_max_right _ _
  have hbase : 1 ≤ (|x| : ℝ) + 1 := by linarith [abs_nonneg (x : ℝ)]
  have hpart : upow p K (xmζ p K x hp2) Θ =
      upow p K (xmζ p K x hp2) P / upow p K (xmζ p K x hp2) N := by
    calc
      upow p K (xmζ p K x hp2) Θ = upow p K (xmζ p K x hp2) (P - N) :=
        congrArg _ (part_identities p K Θ).1
      _ = _ := by rw [sub_eq_add_neg, upow_add, upow_neg, div_eq_mul_inv]
  have heq : ((upow p K (xmζ p K x hp2) Θ : Kˣ) : K) = A / B := by
    simpa only [Units.val_div_eq_div_val, A, B] using
      congrArg (fun u : Kˣ => (u : K)) hpart
  have hA : IsIntegral ℤ A := integral_upow_xmζ_of_nonneg p K x hp2 P hP
  have hB : IsIntegral ℤ B := integral_upow_xmζ_of_nonneg p K x hp2 N hN
  have hbound (w : InfinitePlace K) : max (w A) (w B) ≤ ((|x| : ℝ) + 1) ^ M := by
    apply max_le
    · exact (infinitePlace_upow_xmζ_le p K x hp2 P hP w).trans
        (pow_le_pow_right₀ hbase (Int.toNat_le_toNat (le_max_left _ _)))
    · exact (infinitePlace_upow_xmζ_le p K x hp2 N hN w).trans
        (pow_le_pow_right₀ hbase (Int.toNat_le_toNat (le_max_right _ _)))
  have h := height_projective_integral_le A B (Units.ne_zero _) (Units.ne_zero _)
    hA hB (((|x| : ℝ) + 1) ^ M) (one_le_pow₀ hbase) hbound
  have hM : (M : ℝ) = (max (size p K P) (size p K N) : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg
      ((size_nonneg p K P).trans (le_max_left (size p K P) (size p K N))))
  rw [heq]
  calc
    logHeight (A / B) ≤ Real.log (((|x| : ℝ) + 1) ^ M) := h
    _ = (M : ℝ) * Real.log ((|x| : ℝ) + 1) := Real.log_pow _ _
    _ = _ := by rw [hM, max_part_size]

lemma prop47_height (q : ℕ) [Fact q.Prime] (x : ℤ) (hp2 : p ≠ 2)
    (Θ : mihIdeal p K q x hp2) :
    logHeight ((alpha p K q x hp2 Θ : Kˣ) : K) ≤
      (((size p K Θ.val : ℝ) + |(weight p K Θ.val : ℝ)|) / (2 * (q : ℝ))) *
        Real.log ((|x| : ℝ) + 1) := by
  have h := prop44_height p K x hp2 Θ.val
  have hp : ((alpha p K q x hp2 Θ : Kˣ) : K) ^ q =
      ((upow p K (xmζ p K x hp2) Θ.val : Kˣ) : K) := by
    exact congrArg (fun a : Kˣ => (a : K)) (alpha_pow p K q x hp2 Θ)
  rw [← hp, height_pow] at h
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  apply (mul_le_mul_iff_left₀ hq).mp
  calc
    logHeight ((alpha p K q x hp2 Θ : Kˣ) : K) * (q : ℝ) ≤
        (((size p K Θ.val : ℝ) + |(weight p K Θ.val : ℝ)|) / 2) *
          Real.log ((|x| : ℝ) + 1) := by nlinarith
    _ = ((((size p K Θ.val : ℝ) + |(weight p K Θ.val : ℝ)|) /
        (2 * (q : ℝ))) * Real.log ((|x| : ℝ) + 1)) * (q : ℝ) := by
      field_simp [ne_of_gt hq]

end Catalan
end
end


-- Catalan.Mihailescu.LogBounds
section
namespace Catalan

lemma log_one_sub_bound (z : ℂ) (hz : ‖z‖ < 1) :
    ‖Complex.log (1 - z)‖ ≤ ‖z‖ / (1 - ‖z‖) := by
  have h := Complex.norm_log_sub_logTaylor_le 0
    (show ‖-z‖ < 1 by simpa only [norm_neg] using hz)
  simpa [Complex.logTaylor, norm_neg, sub_eq_add_neg, div_eq_mul_inv] using h

lemma norm_log_exp_le (z : ℂ) : ‖Complex.log (Complex.exp z)‖ ≤ ‖z‖ := by
  by_cases hstrip : -Real.pi < z.im ∧ z.im ≤ Real.pi
  · rw [Complex.log_exp hstrip.1 hstrip.2]
  · have hpi : Real.pi ≤ |z.im| := by
      by_cases hlo : -Real.pi < z.im
      · have hhi : Real.pi < z.im := lt_of_not_ge (fun h => hstrip ⟨hlo, h⟩)
        exact hhi.le.trans (le_abs_self _)
      · have h : z.im ≤ -Real.pi := le_of_not_gt hlo
        calc
          Real.pi ≤ -z.im := by linarith
          _ ≤ |z.im| := neg_le_abs _
    have him : |(Complex.log (Complex.exp z)).im| ≤ |z.im| := by
      apply le_trans _ hpi
      exact abs_le.mpr ⟨(Complex.neg_pi_lt_log_im _).le, Complex.log_im_le_pi _⟩
    have hre : (Complex.log (Complex.exp z)).re = z.re := by
      rw [Complex.log_re, Complex.norm_exp, Real.log_exp]
    have hsq : (Complex.log (Complex.exp z)).im ^ 2 ≤ z.im ^ 2 :=
      sq_le_sq.mpr him
    rw [Complex.norm_def, Complex.norm_def]
    apply Real.sqrt_le_sqrt
    simp only [Complex.normSq_apply, hre]
    nlinarith

end Catalan
end


-- Catalan.Mihailescu.LinearLog
section
noncomputable section
namespace Catalan
open NumberField
open scoped BigOperators

variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
local instance linearLogFintypeG : Fintype (G p K) := Fintype.ofFinite _

def linearLog (φ : K →+* ℂ) (x : ℤ) (Θ : R p K) : ℂ :=
  ∑ τ : G p K, (Θ.coeff τ : ℂ) * Complex.log (1 - φ (τ (ζ p K)) / (x : ℂ))

lemma linearLog_zero (φ : K →+* ℂ) (x : ℤ) :
    linearLog p K φ x 0 = 0 := by
  simp only [linearLog, MonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    Int.cast_zero, zero_mul, Finset.sum_const_zero]

lemma linearLog_add (φ : K →+* ℂ) (x : ℤ) (Θ Ψ : R p K) :
    linearLog p K φ x (Θ + Ψ) = linearLog p K φ x Θ + linearLog p K φ x Ψ := by
  simp only [linearLog, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    Int.cast_add, add_mul, Finset.sum_add_distrib]

lemma linearLog_neg (φ : K →+* ℂ) (x : ℤ) (Θ : R p K) :
    linearLog p K φ x (-Θ) = -linearLog p K φ x Θ := by
  simp only [linearLog, MonoidAlgebra.coeff_neg, Finsupp.neg_apply,
    Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

lemma linearLog_sub (φ : K →+* ℂ) (x : ℤ) (Θ Ψ : R p K) :
    linearLog p K φ x (Θ - Ψ) = linearLog p K φ x Θ - linearLog p K φ x Ψ := by
  rw [sub_eq_add_neg, linearLog_add, linearLog_neg, sub_eq_add_neg]

lemma norm_conj_zeta_div_int (φ : K →+* ℂ) (x : ℤ) (τ : G p K) :
    ‖φ (τ (ζ p K)) / (x : ℂ)‖ = 1 / (|x| : ℝ) := by
  rw [norm_div, norm_conj_zeta p K φ τ]
  congr 1
  simp

lemma conj_zeta_div_int_norm_lt_one (φ : K →+* ℂ) (x : ℤ)
    (hx : 1 < (|x| : ℝ)) (τ : G p K) : ‖φ (τ (ζ p K)) / (x : ℂ)‖ < 1 := by
  rw [norm_conj_zeta_div_int]
  exact (div_lt_one (by linarith)).mpr hx

lemma exp_linearLog (φ : K →+* ℂ) (x : ℤ) (hp2 : p ≠ 2)
    (hx : 1 < (|x| : ℝ)) (Θ : R p K) (hw : weight p K Θ = 0) :
    Complex.exp (linearLog p K φ x Θ) =
      φ ((upow p K (xmζ p K x hp2) Θ : Kˣ) : K) := by
  classical
  have hx0 : x ≠ 0 := by intro h; norm_num [h] at hx
  have hxC : (x : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hx0
  have hfac (τ : G p K) : 1 - φ (τ (ζ p K)) / (x : ℂ) ≠ 0 := by
    intro h
    have he : φ (τ (ζ p K)) / (x : ℂ) = 1 := (sub_eq_zero.mp h).symm
    have hn := conj_zeta_div_int_norm_lt_one p K φ x hx τ
    rw [he, norm_one] at hn
    exact lt_irrefl _ hn
  have hsplit (τ : G p K) : (x : ℂ) - φ (τ (ζ p K)) =
      (x : ℂ) * (1 - φ (τ (ζ p K)) / (x : ℂ)) := by
    field_simp
  have hprod : ∀ s : Finset (G p K), (∏ τ ∈ s, (x : ℂ) ^ Θ.coeff τ) =
      (x : ℂ) ^ (∑ τ ∈ s, Θ.coeff τ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp only [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hxC]
  rw [linearLog, Complex.exp_sum, map_upow_xmζ]
  simp_rw [Complex.exp_int_mul, Complex.exp_log (hfac _), hsplit, mul_zpow]
  rw [Finset.prod_mul_distrib, hprod, ← weight_eq_sum, hw, zpow_zero, one_mul]

lemma linearLog_bound (φ : K →+* ℂ) (x : ℤ)
    (hx : 1 < (|x| : ℝ)) (Θ : R p K) :
    ‖linearLog p K φ x Θ‖ ≤ (size p K Θ : ℝ) / ((|x| : ℝ) - 1) := by
  have hX0 : (|x| : ℝ) ≠ 0 := by linarith
  have hXm : (|x| : ℝ) - 1 ≠ 0 := by linarith
  have hlog (τ : G p K) :
      ‖Complex.log (1 - φ (τ (ζ p K)) / (x : ℂ))‖ ≤ 1 / ((|x| : ℝ) - 1) := by
    have h := log_one_sub_bound (φ (τ (ζ p K)) / (x : ℂ))
      (conj_zeta_div_int_norm_lt_one p K φ x hx τ)
    rw [norm_conj_zeta_div_int] at h
    have he : (1 / (|x| : ℝ)) / (1 - 1 / (|x| : ℝ)) = 1 / ((|x| : ℝ) - 1) := by
      field_simp
    rwa [he] at h
  calc
    ‖linearLog p K φ x Θ‖ ≤ ∑ τ : G p K,
        ‖(Θ.coeff τ : ℂ) * Complex.log (1 - φ (τ (ζ p K)) / (x : ℂ))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ τ : G p K, ((|Θ.coeff τ| : ℤ) : ℝ) * (1 / ((|x| : ℝ) - 1)) := by
      apply Finset.sum_le_sum
      intro τ _
      rw [norm_mul, Complex.norm_intCast, ← Int.cast_abs]
      exact mul_le_mul_of_nonneg_left (hlog τ) (by positivity)
    _ = (size p K Θ : ℝ) / ((|x| : ℝ) - 1) := by
      simp only [← Finset.sum_mul, ← Int.cast_sum, ← size_eq_sum, div_eq_mul_inv, one_mul]

lemma prop45_principal_log (φ : K →+* ℂ) (x : ℤ) (hp2 : p ≠ 2)
    (hx : 1 < (|x| : ℝ)) (Θ : R p K) (hw : weight p K Θ = 0) :
    ‖Complex.log (φ ((upow p K (xmζ p K x hp2) Θ : Kˣ) : K))‖ ≤
      (size p K Θ : ℝ) / ((|x| : ℝ) - 1) := by
  rw [← exp_linearLog p K φ x hp2 hx Θ hw]
  exact (norm_log_exp_le _).trans (linearLog_bound p K φ x hx Θ)

end Catalan
end
end


-- Catalan.Mihailescu.PhaseCore
section
noncomputable section
namespace Catalan
open NumberField

section Phase
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable (q : ℕ) [Fact q.Prime] (x : ℤ) (φ : K →+* ℂ)

def augAlpha (hp2 : p ≠ 2) (Θ : mihAug p K q x hp2) : Kˣ :=
  alpha p K q x hp2 ⟨Θ.val, Θ.property.1⟩

def alphaC (hp2 : p ≠ 2) (Θ : mihAug p K q x hp2) : ℂ :=
  φ ((augAlpha p K q x hp2 Θ : Kˣ) : K)

lemma alphaC_zero (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2) :
    alphaC p K q x φ hp2 0 = 1 := by
  change φ ((alpha p K q x hp2 0 : Kˣ) : K) = 1
  rw [alpha_zero p K q x hp2 hpq hq2]
  exact map_one φ

lemma alphaC_add (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (Θ Ψ : mihAug p K q x hp2) :
    alphaC p K q x φ hp2 (Θ + Ψ) =
      alphaC p K q x φ hp2 Θ * alphaC p K q x φ hp2 Ψ := by
  change φ ((alpha p K q x hp2
      (⟨Θ.val, Θ.property.1⟩ + ⟨Ψ.val, Ψ.property.1⟩) : Kˣ) : K) = _
  rw [alpha_add p K q x hp2 hpq hq2]
  exact map_mul φ _ _

lemma alphaC_pow (hp2 : p ≠ 2) (hx : 1 < (|x| : ℝ))
    (Θ : mihAug p K q x hp2) :
    alphaC p K q x φ hp2 Θ ^ q = Complex.exp (linearLog p K φ x Θ.val) := by
  rw [exp_linearLog p K φ x hp2 hx Θ.val Θ.property.2]
  have h := congrArg (fun a : Kˣ => φ (a : K))
    (alpha_pow p K q x hp2 ⟨Θ.val, Θ.property.1⟩)
  simpa only [alphaC, augAlpha, Units.val_pow_eq_pow_val, map_pow] using h

def phaseValue (hp2 : p ≠ 2) (Θ : mihAug p K q x hp2) : ℂ :=
  alphaC p K q x φ hp2 Θ * Complex.exp (-linearLog p K φ x Θ.val / (q : ℂ))

lemma exp_nat_mul_manual (z : ℂ) (n : ℕ) :
    Complex.exp ((n : ℂ) * z) = Complex.exp z ^ n := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, Complex.exp_zero, pow_zero]
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Complex.exp_add, ih, pow_succ]

lemma phaseValue_pow (hp2 : p ≠ 2) (hx : 1 < (|x| : ℝ))
    (Θ : mihAug p K q x hp2) : phaseValue p K q x φ hp2 Θ ^ q = 1 := by
  have hq : (q : ℂ) ≠ 0 := by
    exact_mod_cast (Fact.out : q.Prime).ne_zero
  rw [phaseValue, mul_pow, alphaC_pow p K q x φ hp2 hx,
    ← exp_nat_mul_manual, ← Complex.exp_add]
  have hz : linearLog p K φ x Θ.val +
      (q : ℂ) * (-linearLog p K φ x Θ.val / (q : ℂ)) = 0 := by
    field_simp [hq]
    ring
  rw [hz, Complex.exp_zero]

def xi (hp2 : p ≠ 2) (hx : 1 < (|x| : ℝ))
    (Θ : mihAug p K q x hp2) : rootsOfUnity q ℂ :=
  rootsOfUnity.mkOfPowEq (phaseValue p K q x φ hp2 Θ)
    (phaseValue_pow p K q x φ hp2 hx Θ)

lemma xi_val (hp2 : p ≠ 2) (hx : 1 < (|x| : ℝ))
    (Θ : mihAug p K q x hp2) :
    (((xi p K q x φ hp2 hx Θ : rootsOfUnity q ℂ) : ℂˣ) : ℂ) =
      phaseValue p K q x φ hp2 Θ := by
  rfl

lemma xi_zero (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (hx : 1 < (|x| : ℝ)) : xi p K q x φ hp2 hx 0 = 1 := by
  apply rootsOfUnity.coe_injective
  simp only [xi_val, phaseValue, alphaC_zero p K q x φ hp2 hpq hq2,
    AddSubgroup.coe_zero, linearLog_zero, neg_zero, zero_div, Complex.exp_zero, mul_one,
    OneMemClass.coe_one, Units.val_one]

lemma xi_add (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (hx : 1 < (|x| : ℝ)) (Θ Ψ : mihAug p K q x hp2) :
    xi p K q x φ hp2 hx (Θ + Ψ) =
      xi p K q x φ hp2 hx Θ * xi p K q x φ hp2 hx Ψ := by
  apply rootsOfUnity.coe_injective
  change phaseValue p K q x φ hp2 (Θ + Ψ) =
    phaseValue p K q x φ hp2 Θ * phaseValue p K q x φ hp2 Ψ
  simp only [phaseValue, alphaC_add p K q x φ hp2 hpq hq2, AddSubgroup.coe_add, linearLog_add]
  rw [neg_add, add_div, Complex.exp_add]
  ring

def xiHom (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (hx : 1 < (|x| : ℝ)) :
    mihAug p K q x hp2 →+ Additive (rootsOfUnity q ℂ) where
  toFun Θ := Additive.ofMul (xi p K q x φ hp2 hx Θ)
  map_zero' := xi_zero p K q x φ hp2 hpq hq2 hx
  map_add' := xi_add p K q x φ hp2 hpq hq2 hx

lemma xi_neg (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (hx : 1 < (|x| : ℝ)) (Θ : mihAug p K q x hp2) :
    xi p K q x φ hp2 hx (-Θ) = (xi p K q x φ hp2 hx Θ)⁻¹ := by
  exact (xiHom p K q x φ hp2 hpq hq2 hx).map_neg Θ

lemma xi_sub (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (hx : 1 < (|x| : ℝ)) (Θ Ψ : mihAug p K q x hp2) :
    xi p K q x φ hp2 hx (Θ - Ψ) =
      xi p K q x φ hp2 hx Θ / xi p K q x φ hp2 hx Ψ := by
  exact (xiHom p K q x φ hp2 hpq hq2 hx).map_sub Θ Ψ

end Phase
end Catalan
end
end


-- Catalan.Mihailescu.RootLog
section
namespace Catalan

lemma rootsOfUnity_eq_of_log_div_norm_lt
    (q : ℕ) [NeZero q] (a : ℂ) (ha : a ≠ 0)
    (η ξ : rootsOfUnity q ℂ)
    (hη : ‖Complex.log (a / ((η : ℂˣ) : ℂ))‖ < Real.pi / q)
    (hξ : ‖Complex.log (a / ((ξ : ℂˣ) : ℂ))‖ < Real.pi / q) : η = ξ := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hη0 : ((η : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have hξ0 : ((ξ : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have hηq : (((η : ℂˣ) : ℂ)) ^ q = 1 := (mem_rootsOfUnity' q _).mp η.property
  have hξq : (((ξ : ℂˣ) : ℂ)) ^ q = 1 := (mem_rootsOfUnity' q _).mp ξ.property
  let u := Complex.log (a / ((η : ℂˣ) : ℂ))
  let v := Complex.log (a / ((ξ : ℂˣ) : ℂ))
  have hu : ‖(q : ℂ) * u‖ < Real.pi := by
    rw [norm_mul, Complex.norm_natCast]
    have h := (lt_div_iff₀ hq).mp hη
    dsimp [u]
    nlinarith
  have hv : ‖(q : ℂ) * v‖ < Real.pi := by
    rw [norm_mul, Complex.norm_natCast]
    have h := (lt_div_iff₀ hq).mp hξ
    dsimp [v]
    nlinarith
  have hstrip (w : ℂ) (hw : ‖w‖ < Real.pi) :
      -Real.pi < w.im ∧ w.im ≤ Real.pi := by
    have h := (Complex.abs_im_le_norm w).trans_lt hw
    exact ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩
  have hexp : Complex.exp ((q : ℂ) * u) = Complex.exp ((q : ℂ) * v) := by
    simp only [Complex.exp_nat_mul, u, v, Complex.exp_log (div_ne_zero ha hη0),
      Complex.exp_log (div_ne_zero ha hξ0), div_pow, hηq, hξq, div_one]
  have huv : u = v := by
    apply mul_left_cancel₀ hqC
    exact Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (hstrip _ hu).1 (hstrip _ hu).2 (hstrip _ hv).1 (hstrip _ hv).2 hexp
  have hdiv : a / ((η : ℂˣ) : ℂ) = a / ((ξ : ℂˣ) : ℂ) := by
    simpa only [u, v, Complex.exp_log (div_ne_zero ha hη0),
      Complex.exp_log (div_ne_zero ha hξ0)] using congrArg Complex.exp huv
  apply rootsOfUnity.coe_injective
  exact (mul_left_cancel₀ ha ((div_eq_div_iff hη0 hξ0).mp hdiv)).symm

end Catalan
end


-- Catalan.Mihailescu.PhaseBounds
section
noncomputable section
namespace Catalan
open NumberField
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable (q : ℕ) [Fact q.Prime] (x : ℤ) (φ : K →+* ℂ)

lemma xi_small_log (hp2 : p ≠ 2) (hx : 1 < (|x| : ℝ))
    (r : ℝ) (hr : r < Real.pi / 2 * ((|x| : ℝ) - 1))
    (Θ : mihAug p K q x hp2) (hΘ : (size p K Θ.val : ℝ) ≤ 2 * r) :
    ‖Complex.log (alphaC p K q x φ hp2 Θ /
      (((xi p K q x φ hp2 hx Θ : rootsOfUnity q ℂ) : ℂˣ) : ℂ))‖ ≤
        (size p K Θ.val : ℝ) / ((q : ℝ) * ((|x| : ℝ) - 1)) ∧
    (size p K Θ.val : ℝ) / ((q : ℝ) * ((|x| : ℝ) - 1)) < Real.pi / q := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hxm : 0 < (|x| : ℝ) - 1 := by linarith
  have ha : alphaC p K q x φ hp2 Θ ≠ 0 := by
    intro h
    apply Units.ne_zero (augAlpha p K q x hp2 Θ)
    apply φ.injective
    simpa only [alphaC, map_zero] using h
  have hquot : alphaC p K q x φ hp2 Θ /
      (((xi p K q x φ hp2 hx Θ : rootsOfUnity q ℂ) : ℂˣ) : ℂ) =
      Complex.exp (linearLog p K φ x Θ.val / (q : ℂ)) := by
    rw [xi_val, phaseValue, div_mul_eq_div_div, div_self ha, one_div,
      neg_div, Complex.exp_neg, inv_inv]
  constructor
  · rw [hquot]
    refine (norm_log_exp_le _).trans ?_
    rw [norm_div, Complex.norm_natCast]
    calc
      ‖linearLog p K φ x Θ.val‖ / (q : ℝ) ≤
          ((size p K Θ.val : ℝ) / ((|x| : ℝ) - 1)) / q :=
        div_le_div_of_nonneg_right (linearLog_bound p K φ x hx Θ.val) hqpos.le
      _ = _ := by rw [div_div, mul_comm]
  · have hs : (size p K Θ.val : ℝ) < Real.pi * ((|x| : ℝ) - 1) := by
      nlinarith only [hΘ, hr]
    rw [div_lt_div_iff₀ (mul_pos hqpos hxm) hqpos]
    nlinarith only [mul_lt_mul_of_pos_right hs hqpos]

lemma xi_unique (hp2 : p ≠ 2) (hx : 1 < (|x| : ℝ))
    (r : ℝ) (hr : r < Real.pi / 2 * ((|x| : ℝ) - 1))
    (Θ : mihAug p K q x hp2) (hΘ : (size p K Θ.val : ℝ) ≤ 2 * r)
    (η : rootsOfUnity q ℂ)
    (hη : ‖Complex.log (alphaC p K q x φ hp2 Θ / ((η : ℂˣ) : ℂ))‖ ≤
      (size p K Θ.val : ℝ) / ((q : ℝ) * ((|x| : ℝ) - 1))) :
    η = xi p K q x φ hp2 hx Θ := by
  have instPhaseQ : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hs := xi_small_log p K q x φ hp2 hx r hr Θ hΘ
  have ha : alphaC p K q x φ hp2 Θ ≠ 0 := by
    intro h
    apply Units.ne_zero (augAlpha p K q x hp2 Θ)
    apply φ.injective
    simpa only [alphaC, map_zero] using h
  exact rootsOfUnity_eq_of_log_div_norm_lt q _ ha η (xi p K q x φ hp2 hx Θ)
    (hη.trans_lt hs.2) (hs.1.trans_lt hs.2)

lemma xi_local_add (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (hx : 1 < (|x| : ℝ)) (r : ℝ)
    (Θ Ψ : mihAug p K q x hp2)
    (_hΘ : (size p K Θ.val : ℝ) ≤ r) (_hΨ : (size p K Ψ.val : ℝ) ≤ r) :
    xi p K q x φ hp2 hx (Θ + Ψ) =
      xi p K q x φ hp2 hx Θ * xi p K q x φ hp2 hx Ψ := by
  exact xi_add p K q x φ hp2 hpq hq2 hx Θ Ψ

end Catalan
end
end


-- Catalan.Mihailescu.Numerical
section
namespace Catalan

lemma even_degree_power_bound (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((p - 1 : ℝ) ^ 2) ≤ 2 ^ (p - 1) := by
  have heven : Even (p - 1) := (Fact.out : p.Prime).even_sub_one hp2
  obtain ⟨n, hn⟩ := heven
  have hbound : (2 * n) ^ 2 ≤ 2 ^ (2 * n) := by
    calc
      (2 * n) ^ 2 ≤ (2 ^ n) ^ 2 :=
        Nat.pow_le_pow_left (Nat.mul_le_pow (by decide : 2 ≠ 1) n) 2
      _ = 2 ^ (2 * n) := by rw [← pow_mul, Nat.mul_comm]
  have hpone : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hsub : (p : ℝ) - 1 = ((p - 1 : ℕ) : ℝ) := by
    norm_num [Nat.cast_sub hpone]
  calc
    ((p - 1 : ℝ) ^ 2) = (((2 * n : ℕ) : ℝ) ^ 2) := by
      rw [hsub, hn]
      simp [two_mul]
    _ = (((2 * n) ^ 2 : ℕ) : ℝ) := by rw [Nat.cast_pow]
    _ ≤ (((2 ^ (2 * n) : ℕ) : ℝ)) := by exact_mod_cast hbound
    _ = (2 : ℝ) ^ (2 * n) := by norm_num [Nat.cast_pow]
    _ = (2 : ℝ) ^ (p - 1) := by rw [hn]; simp [two_mul]

lemma small_ratio_le (d n X ε s : ℝ) (hd : 2 ≤ d) (hn : 0 < n)
    (hX : 36 ≤ X) (hε : 0 < ε) (hs0 : 0 ≤ s)
    (hs : s ≤ 2 * ((2 - ε) * n / d)) :
    s / (n * (X - 1)) ≤ 2 / 35 := by
  have hdpos : 0 < d := lt_of_lt_of_le (by norm_num) hd
  have hX1pos : 0 < X - 1 := by linarith
  have hdenpos : 0 < n * (X - 1) := mul_pos hn hX1pos
  have hratio_nonneg : 0 ≤ s / (n * (X - 1)) := div_nonneg hs0 hdenpos.le
  have hnum : (2 - ε) * n / d ≤ n := by
    apply (div_le_iff₀ hdpos).2
    calc
      (2 - ε) * n ≤ 2 * n := by
        exact mul_le_mul_of_nonneg_right (by linarith) hn.le
      _ ≤ d * n := by
        exact mul_le_mul_of_nonneg_right hd hn.le
      _ = n * d := by ring
  have hs2n : s ≤ 2 * n := hs.trans (mul_le_mul_of_nonneg_left hnum (by norm_num))
  have hX1 : 35 ≤ X - 1 := by linarith
  have hden : 35 * n ≤ n * (X - 1) := by
    calc
      35 * n = n * 35 := by ring
      _ ≤ n * (X - 1) := mul_le_mul_of_nonneg_left hX1 hn.le
  apply (div_le_iff₀ hdenpos).2
  calc
    s ≤ 2 * n := hs2n
    _ = (2 / 35) * (35 * n) := by ring
    _ ≤ (2 / 35) * (n * (X - 1)) := by
      exact mul_le_mul_of_nonneg_left hden (by norm_num)

end Catalan
end


-- Catalan.Mihailescu.RealContradiction
section
namespace Catalan

lemma prop49_real_contradiction (d : ℕ) (hd : 2 ≤ d)
    (n X ε s H U : ℝ) (hn : 0 < n) (hX : 36 ≤ X)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hs0 : 0 < s)
    (hs : s ≤ 2 * ((2 - ε) * n / (d : ℝ)))
    (hthreshold : Real.log (36 * 2 ^ d / ((d : ℝ) ^ 2)) ≤ ε * Real.log X)
    (hH : H ≤ s / (2 * n) * Real.log (X + 1) + Real.log 2)
    (hU0 : 0 ≤ U) (hU : U ≤ (7 / 5 : ℝ) * (s / (n * (X - 1))))
    (hL : Real.exp (-((d : ℝ) * H)) ≤ U ^ 2) : False := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hXpos : 0 < X := by linarith
  have hXmpos : 0 < X - 1 := by linarith
  have hXppos : 0 < X + 1 := by linarith
  have hsd : s * (d : ℝ) ≤ 2 * (2 - ε) * n := by
    calc
      s * (d : ℝ) ≤ (2 * ((2 - ε) * n / (d : ℝ))) * d :=
        mul_le_mul_of_nonneg_right hs hdpos.le
      _ = 2 * (2 - ε) * n := by field_simp
  have hcoef : (d : ℝ) * (s / (2 * n)) ≤ 2 - ε := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 2 * n)).mpr
    nlinarith
  have hlogXp : 0 ≤ Real.log (X + 1) := Real.log_nonneg (by linarith)
  have hH' : (d : ℝ) * H ≤ (2 - ε) * Real.log (X + 1) + d * Real.log 2 := by
    calc
      (d : ℝ) * H ≤ d * (s / (2 * n) * Real.log (X + 1) + Real.log 2) :=
        mul_le_mul_of_nonneg_left hH hdpos.le
      _ ≤ (2 - ε) * Real.log (X + 1) + d * Real.log 2 := by
        rw [mul_add, ← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_right hcoef hlogXp) le_rfl
  have hsn : s / n ≤ 4 / (d : ℝ) := by
    apply (div_le_div_iff₀ hn hdpos).mpr
    nlinarith [mul_pos hε0 hn]
  have hUB : U ≤ ((28 / 5 : ℝ) / (d : ℝ)) / (X - 1) := by
    calc
      U ≤ (7 / 5 : ℝ) * (s / (n * (X - 1))) := hU
      _ = ((7 / 5 : ℝ) * (s / n)) / (X - 1) := by
        field_simp
      _ ≤ ((7 / 5 : ℝ) * (4 / (d : ℝ))) / (X - 1) := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsn (by norm_num)) hXmpos.le
      _ = ((28 / 5 : ℝ) / (d : ℝ)) / (X - 1) := by ring
  have hUpos : 0 < U := by nlinarith [Real.exp_pos (-((d : ℝ) * H))]
  have hLlog := Real.log_le_log (Real.exp_pos (-((d : ℝ) * H))) hL
  rw [Real.log_exp, Real.log_pow] at hLlog
  have hUlog := Real.log_le_log hUpos hUB
  rw [Real.log_div (by positivity) hXmpos.ne',
    Real.log_div (by norm_num) hdpos.ne'] at hUlog
  have hεlog : ε * Real.log X ≤ ε * Real.log (X + 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hXpos (by linarith)) hε0.le
  have hratio : (X + 1) / (X - 1) ≤ (37 / 35 : ℝ) := by
    apply (div_le_iff₀ hXmpos).mpr
    linarith
  have hratioLog : Real.log (X + 1) - Real.log (X - 1) ≤ Real.log (37 / 35 : ℝ) := by
    rw [← Real.log_div hXppos.ne' hXmpos.ne']
    exact Real.log_le_log (div_pos hXppos hXmpos) hratio
  have ht := hthreshold
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at ht
  have hfinal : Real.log 36 ≤ 2 * Real.log (28 / 5 : ℝ) + 2 * Real.log (37 / 35 : ℝ) := by
    norm_num only [Nat.cast_ofNat] at hLlog ht
    nlinarith
  have hconstant : 2 * Real.log (28 / 5 : ℝ) + 2 * Real.log (37 / 35 : ℝ) < Real.log 36 := by
    calc
      _ = Real.log (((28 / 5 : ℝ) * (37 / 35 : ℝ)) ^ 2) := by
        rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num)]
        norm_num
        ring
      _ < Real.log 36 := Real.log_lt_log (by norm_num) (by norm_num)
  exact (not_lt_of_ge hfinal) hconstant

end Catalan
end


-- Catalan.Cyclotomic.NormSubZeta
section
open NumberField Polynomial
noncomputable section
namespace Catalan

lemma norm_algebraMap_sub_powerBasis_gen {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (b : PowerBasis R S) (x : R) :
    Algebra.norm R (algebraMap R S x - b.gen) = (minpoly R b.gen).eval x := by
  classical
  rw [Algebra.norm_eq_matrix_det b.basis, map_sub, AlgHom.commutes,
    ← charpoly_leftMulMatrix b, Matrix.eval_charpoly]
  rfl

variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma norm_x_sub_zeta (x : ℤ) :
    Algebra.norm ℤ ((x : 𝓞 K) - zetaConjInt p K 1) =
      ∑ i ∈ Finset.range p, x ^ i := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  rw [zetaConjInt_one]
  have h := norm_algebraMap_sub_powerBasis_gen (ζ_spec p K).integralPowerBasis x
  simp only [IsPrimitiveRoot.integralPowerBasis_gen, eq_intCast] at h
  rw [h]
  have hmin : minpoly ℤ (ζ_spec p K).toInteger = cyclotomic p ℤ := by
    rw [← RingOfIntegers.minpoly_coe]
    exact (cyclotomic_eq_minpoly (ζ_spec p K) hp.out.pos).symm
  rw [hmin, cyclotomic_prime]
  simp

lemma absNorm_span_x_sub_zeta (x : ℤ) :
    Ideal.absNorm (Ideal.span {(x : 𝓞 K) - zetaConjInt p K 1}) =
      (∑ i ∈ Finset.range p, x ^ i).natAbs := by
  rw [Ideal.absNorm_span_singleton, norm_x_sub_zeta p K]

end Catalan
end
end


-- Catalan.Cyclotomic.ValueBound
section
open scoped BigOperators

noncomputable section
namespace Catalan

variable (p : ℕ) [hp : Fact p.Prime]

lemma cyclotomic_pow_growth (n : ℕ) (hn : 5 ≤ n) :
    (n : ℤ) < (2 : ℤ) ^ (n - 2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have hsub : n + 1 - 2 = (n - 2) + 1 := by omega
      rw [hsub, pow_succ, Nat.cast_succ]
      have hpow : 0 ≤ (2 : ℤ) ^ (n - 2) := pow_nonneg (by norm_num) _
      nlinarith

lemma cyclotomic_neg_sum_bound (t : ℤ) (ht : 2 ≤ t) (m : ℕ) :
    t ^ (3 + 2 * m) ≤
      ∑ i ∈ Finset.range (5 + 2 * m), (-t) ^ i := by
  have ht0 : 0 ≤ t := by omega
  have hbase : t ^ 3 ≤ ∑ i ∈ Finset.range 5, (-t) ^ i := by
    norm_num [Finset.sum_range_succ]
    nlinarith [sq_nonneg (t - 1), sq_nonneg (t * (t - 1))]
  induction m with
  | zero => simpa using hbase
  | succ m ih =>
      let n : ℕ := 5 + 2 * m
      have hnodd : Odd n := by
        dsimp [n]
        exact ⟨2 + m, by omega⟩
      have hrec :
          (∑ i ∈ Finset.range (n + 2), (-t) ^ i) =
            (∑ i ∈ Finset.range n, (-t) ^ i) + (-t) ^ n + (-t) ^ (n + 1) := by
        rw [show n + 2 = (n + 1) + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
      have hpair : (-t) ^ n + (-t) ^ (n + 1) = t ^ n * (t - 1) := by
        rw [hnodd.neg_pow, pow_succ, hnodd.neg_pow]
        ring
      have htn : 0 ≤ t ^ n := pow_nonneg ht0 _
      have hpairge : t ^ n ≤ (-t) ^ n + (-t) ^ (n + 1) := by
        rw [hpair]
        have htminus : (1 : ℤ) ≤ t - 1 := by omega
        nlinarith
      have hstep : t ^ n ≤ ∑ i ∈ Finset.range (n + 2), (-t) ^ i := by
        rw [hrec]
        have hi : t ^ (3 + 2 * m) ≤
            ∑ i ∈ Finset.range n, (-t) ^ i := by
          simpa [n] using ih
        have hpowold : 0 ≤ t ^ (3 + 2 * m) := pow_nonneg ht0 _
        have hsum : 0 ≤ ∑ i ∈ Finset.range n, (-t) ^ i := by
          nlinarith
        nlinarith [hpairge, hsum]
      dsimp [n] at hstep ⊢
      convert hstep using 1 <;> ring_nf

theorem cyclotomic_value_large (hp2 : p ≠ 2) (x : ℤ)
    (hx : 2 ≤ |x|) (hexc : p = 3 → x ≠ -2) :
    (p : ℤ) < |∑ i ∈ Finset.range p, x ^ i| := by
  have hp3_or_hp5 : p = 3 ∨ 5 ≤ p := by
    have hpprime : p.Prime := hp.out
    by_cases hp3 : p = 3
    · exact Or.inl hp3
    · right
      by_contra hnot
      have hple : p ≤ 4 := by omega
      have hpge : 2 ≤ p := hp.out.two_le
      interval_cases p
      · exact (hp2 rfl).elim
      · exact (hp3 rfl).elim
      · norm_num at hpprime
  rcases hp3_or_hp5 with rfl | hp5
  · have hxne : x ≠ -2 := hexc rfl
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      pow_zero, pow_one]
    by_cases hx0 : 0 ≤ x
    · rw [abs_of_nonneg hx0] at hx
      have hpoly : 0 ≤ 1 + x + x ^ 2 := by nlinarith [sq_nonneg (x + 1)]
      rw [abs_of_nonneg hpoly]
      have hstrict : (3 : ℤ) < 1 + x + x ^ 2 := by
        nlinarith [sq_nonneg (x - 2)]
      exact hstrict
    · have hxneg : x < 0 := by omega
      rw [abs_of_neg hxneg] at hx
      have hxle : x ≤ -2 := by omega
      have hxle3 : x ≤ -3 := by
        by_contra h
        have : x = -2 := by omega
        exact hxne this
      have hpoly : 0 ≤ 1 + x + x ^ 2 := by
        nlinarith [sq_nonneg (x + 1)]
      rw [abs_of_nonneg hpoly]
      have hstrict : (3 : ℤ) < 1 + x + x ^ 2 := by
        nlinarith [sq_nonneg (x + 3)]
      exact hstrict
  · by_cases hx0 : 0 ≤ x
    · rw [abs_of_nonneg hx0] at hx
      have hsum : 0 ≤ ∑ i ∈ Finset.range p, x ^ i := by
        exact Finset.sum_nonneg (fun i hi => pow_nonneg hx0 _)
      have hlast : x ^ (p - 1) ≤ ∑ i ∈ Finset.range p, x ^ i := by
        apply Finset.single_le_sum
        · intro i hi
          exact pow_nonneg hx0 _
        · exact Finset.mem_range.mpr (by omega)
      have hgrowth := cyclotomic_pow_growth p hp5
      have hpow : (2 : ℤ) ^ (p - 2) ≤ x ^ (p - 1) := by
        calc
          (2 : ℤ) ^ (p - 2) ≤ x ^ (p - 2) :=
            pow_le_pow_left₀ (by norm_num) hx (p - 2)
          _ ≤ x ^ (p - 1) := by
            apply pow_le_pow_right₀
            · omega
            · omega
      rw [abs_of_nonneg hsum]
      exact lt_of_lt_of_le hgrowth (hpow.trans hlast)
    · have hxneg : x < 0 := by omega
      have ht : 2 ≤ -x := by
        rw [abs_of_neg hxneg] at hx
        exact hx
      have hpodd : Odd p := hp.out.odd_of_ne_two hp2
      obtain ⟨k, hpk⟩ := hpodd
      have hk2 : 2 ≤ k := by omega
      obtain ⟨m, hkm⟩ := Nat.exists_eq_add_of_le hk2
      have hpm : p = 5 + 2 * m := by omega
      have hsub : p - 2 = 3 + 2 * m := by omega
      have hbound : (-x) ^ (p - 2) ≤
          ∑ i ∈ Finset.range p, x ^ i := by
        rw [hsub, hpm]
        simpa using cyclotomic_neg_sum_bound (-x) ht m
      have hgrowth := cyclotomic_pow_growth p hp5
      have hpow : (2 : ℤ) ^ (p - 2) ≤ (-x) ^ (p - 2) :=
        pow_le_pow_left₀ (by norm_num) ht (p - 2)
      have hsum : 0 ≤ ∑ i ∈ Finset.range p, x ^ i := by
        have htpos : 0 ≤ (-x) ^ (p - 2) := pow_nonneg (by omega) _
        nlinarith [hbound]
      rw [abs_of_nonneg hsum]
      exact lt_of_lt_of_le hgrowth (hpow.trans hbound)

end Catalan
end
end


-- Catalan.Cyclotomic.OtherPrime
section
open NumberField
noncomputable section
namespace Catalan

lemma ideal_eq_prime_pow_of_prime_divisors {A : Type*} [CommRing A] [IsDedekindDomain A]
    (P I : Ideal A) (hI : I ≠ ⊥)
    (honly : ∀ Q : Ideal A, Prime Q → Q ∣ I → Q = P) :
    ∃ n : ℕ, I = P ^ n := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hI rfl).elim
  | h₂ I hu =>
    exact ⟨0, by simpa only [pow_zero] using isUnit_iff_eq_one.mp hu⟩
  | h₃ I Q hI0 hQ ih =>
    have hQP : Q = P := honly Q hQ (dvd_mul_right Q I)
    obtain ⟨n, hn⟩ := ih hI0 (fun Q' hQ' hQI => honly Q' hQ' (hQI.trans (dvd_mul_left I Q)))
    exact ⟨n + 1, by rw [hQP, hn, pow_succ, mul_comm]⟩

variable (p : ℕ) [hp : Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma map_ramifiedPrime (s : G p K) :
    Ideal.map (integerAut K s).toRingHom (ramifiedPrime p K) = ramifiedPrime p K := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  have hsroot : IsPrimitiveRoot (s (ζ p K)) p := (ζ_spec p K).map_of_injective s.injective
  rw [ramifiedPrime_eq_span, Ideal.map_span, Set.image_singleton]
  have he : integerAut K s ((ζ_spec p K).toInteger - 1) = hsroot.toInteger - 1 := by
    apply RingOfIntegers.ext
    simp only [map_sub, map_one]
    rfl
  change Ideal.span {integerAut K s ((ζ_spec p K).toInteger - 1)} = _
  rw [he]
  exact Ideal.span_singleton_eq_span_singleton.mpr
    (IsCyclotomicExtension.Rat.associated_sub_one_of_isPrimitiveRoot p (ζ_spec p K) hsroot).symm

lemma exists_other_prime_divisor_of_absNorm_gt (hp2 : p ≠ 2) (x : ℤ)
    (hnorm : p < Ideal.absNorm (Ideal.span {(x : 𝓞 K) - zetaConjInt p K 1})) :
    ∃ Q : Ideal (𝓞 K), Q.IsPrime ∧ Q ≠ ⊥ ∧ Q ≠ ramifiedPrime p K ∧
      (x : 𝓞 K) - zetaConjInt p K 1 ∈ Q := by
  classical
  let I : Ideal (𝓞 K) := Ideal.span {(x : 𝓞 K) - zetaConjInt p K 1}
  have hI0 : I ≠ ⊥ := by
    apply Ideal.span_singleton_eq_bot.not.mpr
    intro he
    apply x_sub_ζ_ne_zero p K x hp2
    have hc := congrArg (fun a : 𝓞 K => (a : K)) he
    change (x : K) - ζ p K = 0 at hc
    exact hc
  by_contra hno
  have honly (Q : Ideal (𝓞 K)) (hQ : Prime Q) (hQI : Q ∣ I) : Q = ramifiedPrime p K := by
    by_contra hne
    apply hno
    exact ⟨Q, Ideal.isPrime_of_prime hQ, hQ.ne_zero, hne,
      (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hQI)⟩
  obtain ⟨n, hn⟩ := ideal_eq_prime_pow_of_prime_divisors (ramifiedPrime p K) I hI0 honly
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  let : Fintype (G p K) := Fintype.ofFinite _
  have hcard : 1 < Fintype.card (G p K) := by
    rw [Fintype.card_eq_nat_card]
    change 1 < Nat.card (K ≃ₐ[ℚ] K)
    rw [IsGalois.card_aut_eq_finrank, cyclotomic_degree p K]
    have := hp.out.two_le
    omega
  let : Nontrivial (G p K) := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨s, hs⟩ := exists_ne (1 : G p K)
  have hxI : (x : 𝓞 K) - zetaConjInt p K 1 ∈ I := Ideal.subset_span (Set.mem_singleton _)
  have helem : integerAut K s ((x : 𝓞 K) - zetaConjInt p K 1) =
      (x : 𝓞 K) - zetaConjInt p K s := by
    apply RingOfIntegers.ext
    change s ((x : K) - ζ p K) = (x : K) - s (ζ p K)
    simp only [map_sub, map_intCast]
  have hxmap : (x : 𝓞 K) - zetaConjInt p K s ∈
      Ideal.map (integerAut K s).toRingHom I := by
    rw [← helem]
    exact Ideal.mem_map_of_mem _ hxI
  rw [hn, Ideal.map_pow, map_ramifiedPrime] at hxmap
  have hle : ramifiedPrime p K ≤ ramifiedPrime p K ^ n := by
    apply (eq10 p K hp2 x 1 s hs.symm).trans
    apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · change (x : 𝓞 K) - zetaConjInt p K 1 ∈ ramifiedPrime p K ^ n
      rw [← hn]
      exact hxI
    · exact hxmap
  have hdiv : Ideal.absNorm I ∣ p := by
    rw [hn]
    have hd := Ideal.absNorm_dvd_absNorm_of_le hle
    rwa [(ramifiedPrime_facts p K hp2).2.2.2] at hd
  exact (not_lt_of_ge (Nat.le_of_dvd hp.out.pos hdiv)) hnorm

lemma exists_other_prime_divisor (hp2 : p ≠ 2) (x : ℤ)
    (hx : 2 ≤ |x|) (hexc : p = 3 → x ≠ -2) :
    ∃ Q : Ideal (𝓞 K), Q.IsPrime ∧ Q ≠ ⊥ ∧ Q ≠ ramifiedPrime p K ∧
      (x : 𝓞 K) - zetaConjInt p K 1 ∈ Q := by
  apply exists_other_prime_divisor_of_absNorm_gt p K hp2 x
  rw [absNorm_span_x_sub_zeta]
  have h := cyclotomic_value_large p hp2 x hx hexc
  have h' : (p : ℤ) < ((∑ i ∈ Finset.range p, x ^ i).natAbs : ℤ) := by
    simpa only [Int.natCast_natAbs] using h
  exact_mod_cast h'

end Catalan
end
end


-- Catalan.Mihailescu.PrimeOrder
section
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
noncomputable section
namespace Catalan
variable (K : Type*) [Field K] [NumberField K]

def primeOrder (Q : HeightOneSpectrum (𝓞 K)) : Kˣ →* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd
    (FractionalIdeal.count K Q (principalIdeal K a : FracIdeal K))
  map_one' := by
    change Multiplicative.ofAdd (FractionalIdeal.count K Q _) = 1
    rw [map_one, Units.val_one, FractionalIdeal.count_one]
    rfl
  map_mul' a b := by
    rw [map_mul, Units.val_mul, FractionalIdeal.count_mul K Q
      (Units.ne_zero _) (Units.ne_zero _)]
    rfl

lemma primeOrder_integral (Q : HeightOneSpectrum (𝓞 K)) (a : Kˣ) (z : 𝓞 K)
    (hz : (a : K) = z) :
    (primeOrder K Q a).toAdd = FractionalIdeal.count K Q (Ideal.span {z} : FracIdeal K) := by
  change FractionalIdeal.count K Q (principalIdeal K a : FracIdeal K) = _
  rw [coe_toPrincipalIdeal, hz, FractionalIdeal.coeIdeal_span_singleton]

lemma primeOrder_integral_nonneg (Q : HeightOneSpectrum (𝓞 K)) (a : Kˣ) (z : 𝓞 K)
    (hz : (a : K) = z) : 0 ≤ (primeOrder K Q a).toAdd := by
  rw [primeOrder_integral K Q a z hz]
  exact FractionalIdeal.count_coe_nonneg K Q _

lemma primeOrder_integral_pos_iff (Q : HeightOneSpectrum (𝓞 K)) (a : Kˣ) (z : 𝓞 K)
    (hz : (a : K) = z) : 0 < (primeOrder K Q a).toAdd ↔ z ∈ Q.asIdeal := by
  have hz0 : z ≠ 0 := by
    intro h
    apply Units.ne_zero a
    rw [hz, h]
    rfl
  have hI0 : Ideal.span {z} ≠ (0 : Ideal (𝓞 K)) := Ideal.span_singleton_eq_bot.not.mpr hz0
  rw [primeOrder_integral K Q a z hz, FractionalIdeal.count_coe K Q hI0,
    Nat.cast_pos, Nat.pos_iff_ne_zero, Associates.count_ne_zero_iff_dvd hI0 Q.irreducible,
    Ideal.dvd_span_singleton]

lemma primeOrder_integral_eq_zero (Q : HeightOneSpectrum (𝓞 K)) (a : Kˣ) (z : 𝓞 K)
    (hz : (a : K) = z) (hnot : z ∉ Q.asIdeal) : (primeOrder K Q a).toAdd = 0 := by
  have hn := primeOrder_integral_nonneg K Q a z hz
  have hp := (primeOrder_integral_pos_iff K Q a z hz).not.mpr hnot
  omega

end Catalan
end
end


-- Catalan.Mihailescu.Separation
section
open NumberField IsDedekindDomain
open scoped BigOperators
noncomputable section
namespace Catalan
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
local instance separationDecidableEqG : DecidableEq (G p K) := Classical.decEq _

lemma coe_actUnit_xmζ (hp2 : p ≠ 2) (x : ℤ) (s : G p K) :
    (actUnit p K s (xmζ p K x hp2) : K) =
      ((x : 𝓞 K) - zetaConjInt p K s : 𝓞 K) := by
  change s ((x : K) - ζ p K) = (x : K) - s (ζ p K)
  simp only [map_sub, map_intCast]

lemma other_prime_not_mem_conjugate (hp2 : p ≠ 2) (x : ℤ)
    (Q : HeightOneSpectrum (𝓞 K)) (hQP : Q.asIdeal ≠ ramifiedPrime p K)
    (hxQ : (x : 𝓞 K) - zetaConjInt p K 1 ∈ Q.asIdeal)
    (s : G p K) (hs : s ≠ 1) :
    (x : 𝓞 K) - zetaConjInt p K s ∉ Q.asIdeal := by
  intro hxs
  have hle : ramifiedPrime p K ≤ Q.asIdeal := by
    apply (eq10 p K hp2 x 1 s hs.symm).trans
    apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hxQ
    · exact hxs
  have hf := ramifiedPrime_facts p K hp2
  exact hQP ((hf.1.isMaximal hf.2.1).eq_of_le Q.isPrime.ne_top hle).symm

lemma exists_separating_orders (hp2 : p ≠ 2) (x : ℤ)
    (hx : 2 ≤ |x|) (hexc : p = 3 → x ≠ -2) :
    ∃ ℓ : ℤ, 0 < ℓ ∧ ∃ v : G p K → (Kˣ →* Multiplicative ℤ),
      ∀ s t : G p K,
        (v s (actUnit p K t (xmζ p K x hp2))).toAdd = if s = t then ℓ else 0 := by
  classical
  obtain ⟨Q, hQ, hQ0, hQP, hxQ⟩ := exists_other_prime_divisor p K hp2 x hx hexc
  let P : HeightOneSpectrum (𝓞 K) := ⟨Q, hQ, hQ0⟩
  let w := primeOrder K P
  let u := xmζ p K x hp2
  let ℓ : ℤ := (w u).toAdd
  have hupos : 0 < ℓ := by
    apply (primeOrder_integral_pos_iff K P u ((x : 𝓞 K) - zetaConjInt p K 1) ?_).mpr hxQ
    change (x : K) - ζ p K = (x : K) - ζ p K
    rfl
  let v : G p K → (Kˣ →* Multiplicative ℤ) := fun s => w.comp (actUnit p K s⁻¹)
  refine ⟨ℓ, hupos, v, ?_⟩
  intro s t
  change (w (actUnit p K s⁻¹ (actUnit p K t u))).toAdd = _
  rw [← actUnit_mul]
  by_cases hst : s = t
  · subst t
    rw [inv_mul_cancel, if_pos rfl]
    rfl
  · rw [if_neg hst]
    have hne : s⁻¹ * t ≠ 1 := by
      intro h
      exact hst (inv_mul_eq_one.mp h)
    exact primeOrder_integral_eq_zero K P _
      ((x : 𝓞 K) - zetaConjInt p K (s⁻¹ * t))
      (coe_actUnit_xmζ p K hp2 x (s⁻¹ * t))
      (other_prime_not_mem_conjugate p K hp2 x P hQP hxQ (s⁻¹ * t) hne)

local instance separationFintypeG : Fintype (G p K) := Fintype.ofFinite _

lemma upow_eq_one_iff (hp2 : p ≠ 2) (x : ℤ)
    (hx : 2 ≤ |x|) (hexc : p = 3 → x ≠ -2) (Θ : R p K) :
    upow p K (xmζ p K x hp2) Θ = 1 ↔ Θ = 0 := by
  constructor
  · intro h
    obtain ⟨ℓ, hℓ, v, hv⟩ := exists_separating_orders p K hp2 x hx hexc
    apply MonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro σ
    have hc := order_upow p K (v σ) (xmζ p K x hp2) Θ
    rw [h, map_one] at hc
    have hsum : (∑ τ : G p K, Θ.coeff τ *
        (v σ (actUnit p K τ (xmζ p K x hp2))).toAdd) = Θ.coeff σ * ℓ := by
      simp only [hv, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [hsum] at hc
    have hmul : Θ.coeff σ * ℓ = 0 := hc.symm
    have hz := (mul_eq_zero.mp hmul).resolve_right (ne_of_gt hℓ)
    simpa only [MonoidAlgebra.coeff_zero, Finsupp.zero_apply] using hz
  · rintro rfl
    exact upow_zero p K _

variable (q : ℕ) [Fact q.Prime] (x : ℤ)

lemma alpha_ne_one (hp2 : p ≠ 2) (hx : 2 ≤ |x|)
    (hexc : p = 3 → x ≠ -2) (Θ : mihIdeal p K q x hp2) (hΘ : Θ.val ≠ 0) :
    alpha p K q x hp2 Θ ≠ 1 := by
  intro ha
  have h := alpha_pow p K q x hp2 Θ
  rw [ha, one_pow] at h
  exact hΘ ((upow_eq_one_iff p K hp2 x hx hexc Θ.val).mp h.symm)

end Catalan
end
end


-- Catalan.Mihailescu.Threshold
section
namespace Catalan

lemma h8_consequences (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (x : ℤ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (h8 : (|x| : ℝ) ≥ max (mihThreshold p ε)
      (4 / Real.pi * (q : ℝ) / (p - 1) + 1)) :
    36 ≤ (|x| : ℝ) ∧
    mihRadius p q ε < Real.pi / 2 * ((|x| : ℝ) - 1) ∧
    Real.log (36 * 2 ^ (p - 1) / ((p - 1 : ℝ) ^ 2)) ≤
      ε * Real.log (|x| : ℝ) := by
  have hp3 : 3 ≤ p := by
    have hp2' := (Fact.out : p.Prime).two_le
    omega
  have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hdpos : 0 < (p : ℝ) - 1 := by linarith
  have hqpos : 0 < (q : ℝ) := by
    exact_mod_cast (Fact.out : q.Prime).pos
  have hpi : 0 < Real.pi := Real.pi_pos
  let B : ℝ := 36 * 2 ^ (p - 1) / ((p - 1 : ℝ) ^ 2)
  have hBpow : ((p - 1 : ℝ) ^ 2) ≤ (2 : ℝ) ^ (p - 1) :=
    even_degree_power_bound p hp2
  have hBsquarepos : 0 < ((p - 1 : ℝ) ^ 2) := sq_pos_of_pos hdpos
  have hB36 : 36 ≤ B := by
    dsimp [B]
    apply (le_div_iff₀ hBsquarepos).2
    exact mul_le_mul_of_nonneg_left hBpow (by norm_num)
  have hBpos : 0 < B := lt_of_lt_of_le (by norm_num) hB36
  have hB1 : 1 ≤ B := by linarith
  have hεinv : (1 : ℝ) ≤ 1 / ε := by
    apply (le_div_iff₀ hε0).2
    linarith
  have hB_rpow : B ≤ B ^ (1 / ε) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hB1 hεinv)
  have hXT : B ^ (1 / ε) ≤ (|x| : ℝ) := by
    have hmax := (le_max_left (mihThreshold p ε)
      (4 / Real.pi * (q : ℝ) / (p - 1) + 1)).trans h8
    simpa only [mihThreshold, B] using hmax
  have hX36 : 36 ≤ (|x| : ℝ) := hB36.trans (hB_rpow.trans hXT)
  have hXS : 4 / Real.pi * (q : ℝ) / (p - 1) + 1 ≤ (|x| : ℝ) :=
    (le_max_right (mihThreshold p ε)
      (4 / Real.pi * (q : ℝ) / (p - 1) + 1)).trans h8
  have hXminus : 4 / Real.pi * (q : ℝ) / ((p : ℝ) - 1) ≤
      (|x| : ℝ) - 1 := by
    linarith
  have hradlt : (2 - ε) * (q : ℝ) / ((p : ℝ) - 1) <
      2 * (q : ℝ) / ((p : ℝ) - 1) := by
    apply (div_lt_div_iff_of_pos_right hdpos).2
    exact mul_lt_mul_of_pos_right (by linarith) hqpos
  have hradbound : 2 * (q : ℝ) / ((p : ℝ) - 1) ≤
      Real.pi / 2 * ((|x| : ℝ) - 1) := by
    calc
      2 * (q : ℝ) / ((p : ℝ) - 1) =
          (Real.pi / 2) * (4 / Real.pi * (q : ℝ) / ((p : ℝ) - 1)) := by
            field_simp [ne_of_gt hpi, ne_of_gt hdpos]
            ring
      _ ≤ (Real.pi / 2) * ((|x| : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hXminus (by positivity)
  have hrad : mihRadius p q ε < Real.pi / 2 * ((|x| : ℝ) - 1) := by
    simpa only [mihRadius] using hradlt.trans_le hradbound
  have hlogT : Real.log (B ^ (1 / ε)) ≤ Real.log (|x| : ℝ) :=
    Real.log_le_log (Real.rpow_pos_of_pos hBpos _) hXT
  have hlogB : Real.log B ≤ ε * Real.log (|x| : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlogT hε0.le
    rw [Real.log_rpow hBpos] at hmul
    calc
      Real.log B = ε * ((1 / ε) * Real.log B) := by
        field_simp [ne_of_gt hε0]
      _ ≤ ε * Real.log (|x| : ℝ) := by
        simpa only [mul_assoc] using hmul
  refine ⟨hX36, hrad, ?_⟩
  simpa only [B] using hlogB

end Catalan
end


-- Catalan.Mihailescu.KernelCardinality
section
noncomputable section
namespace Catalan
open NumberField
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable (q : ℕ) [Fact q.Prime] (x : ℤ)

lemma phase_kernel (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (φ : K →+* ℂ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (h8 : (|x| : ℝ) ≥ max (mihThreshold p ε)
      (4 / Real.pi * (q : ℝ) / (p - 1) + 1))
    (hx : 1 < (|x| : ℝ)) (Θ : mihAug p K q x hp2)
    (hs : (size p K Θ.val : ℝ) ≤ 2 * mihRadius p q ε)
    (hξ : xi p K q x φ hp2 hx Θ = 1) : Θ.val = 0 := by
  by_contra hΘ
  obtain ⟨hX, hr, ht⟩ := h8_consequences p q hp2 x ε hε0 hε1 h8
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hd : 2 ≤ p - 1 := by omega
  have hdcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hs0 : (0 : ℝ) < size p K Θ.val := by
    have hn := size_nonneg p K Θ.val
    have hz : size p K Θ.val ≠ 0 := by
      intro hz; exact hΘ ((size_eq_zero_iff p K Θ.val).mp hz)
    exact_mod_cast (lt_of_le_of_ne hn (Ne.symm hz))
  let A : Kˣ := augAlpha p K q x hp2 Θ
  have hAunit : A ≠ 1 := by
    apply alpha_ne_one p K q x hp2
    · exact_mod_cast (show (2 : ℝ) ≤ (|x| : ℝ) by linarith)
    · intro _ heq
      have hX' := hX
      rw [heq] at hX'
      norm_num at hX'
    · exact hΘ
  have hA : (A : K) ≠ 1 := by
    intro ha; exact hAunit (Units.ext ha)
  have hAc : φ (A : K) ≠ 0 := by
    intro ha
    have : (A : K) = 0 := φ.injective (by rw [map_zero]; exact ha)
    exact A.ne_zero this
  have hb := (xi_small_log p K q x φ hp2 hx (mihRadius p q ε) hr Θ hs).1
  have hlog : ‖Complex.log (φ (A : K))‖ ≤
      (size p K Θ.val : ℝ) / ((q : ℝ) * ((|x| : ℝ) - 1)) := by
    simpa only [hξ, OneMemClass.coe_one, Units.val_one, div_one, alphaC] using hb
  have hrat := small_ratio_le ((p : ℝ) - 1) (q : ℝ) (|x| : ℝ) ε
    (size p K Θ.val : ℝ) (by
      have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      linarith) hq0 hX hε0 (le_of_lt hs0) hs
  have hlogπ : ‖Complex.log (φ (A : K))‖ ≤ Real.pi / 5 := by
    have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
    linarith
  have hU : ‖φ ((A : K) - 1)‖ ≤ (7 / 5 : ℝ) *
      ((size p K Θ.val : ℝ) / ((q : ℝ) * ((|x| : ℝ) - 1))) := by
    rw [map_sub, map_one, ← Complex.exp_log hAc]
    exact (expm1_seven_fifths _ hlogπ).trans (mul_le_mul_of_nonneg_left hlog (by norm_num))
  have hHa := prop47_height p K q x hp2 ⟨Θ.val, Θ.property.1⟩
  have hw : weight p K Θ.val = 0 := Θ.property.2
  simp only [hw, Int.cast_zero, abs_zero, add_zero] at hHa
  have hH : logHeight ((A : K) - 1) ≤
      (size p K Θ.val : ℝ) / (2 * (q : ℝ)) * Real.log ((|x| : ℝ) + 1) +
        Real.log 2 := by
    have h := height_sub_le (A : K) 1
    rw [height_one] at h
    change logHeight (A : K) ≤ _ at hHa
    linarith
  have hL := height_liouville_complex φ (embedding_isComplex p K hp2 φ)
    ((A : K) - 1) (sub_ne_zero.mpr hA)
  rw [cyclotomic_degree p K] at hL
  apply prop49_real_contradiction (p - 1) hd (q : ℝ) (|x| : ℝ) ε
    (size p K Θ.val : ℝ) (logHeight ((A : K) - 1)) ‖φ ((A : K) - 1)‖
    hq0 hX hε0 hε1 hs0
  · simpa only [hdcast, mihRadius] using hs
  · simpa only [hdcast] using ht
  · exact hH
  · exact norm_nonneg _
  · exact hU
  · exact hL

lemma phase_injective_ball (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (φ : K →+* ℂ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (h8 : (|x| : ℝ) ≥ max (mihThreshold p ε)
      (4 / Real.pi * (q : ℝ) / (p - 1) + 1)) (hx : 1 < (|x| : ℝ)) :
    Function.Injective (fun Θ : augBall p K q x hp2 (mihRadius p q ε) =>
      xi p K q x φ hp2 hx ⟨Θ.val, Θ.property.1, Θ.property.2.1⟩) := by
  intro Θ Ψ heq
  let A : mihAug p K q x hp2 := ⟨Θ.val, Θ.property.1, Θ.property.2.1⟩
  let B : mihAug p K q x hp2 := ⟨Ψ.val, Ψ.property.1, Ψ.property.2.1⟩
  have hs : (size p K (A - B).val : ℝ) ≤ 2 * mihRadius p q ε := by
    have h := size_sub_le p K Θ.val Ψ.val
    have hc : (size p K (Θ.val - Ψ.val) : ℝ) ≤
        (size p K Θ.val : ℝ) + (size p K Ψ.val : ℝ) := by exact_mod_cast h
    have hΘ := Θ.property.2.2
    have hΨ := Ψ.property.2.2
    change (size p K (Θ.val - Ψ.val) : ℝ) ≤ _
    linarith
  have hξ : xi p K q x φ hp2 hx (A - B) = 1 := by
    rw [xi_sub p K q x φ hp2 hpq hq2 hx]
    change xi p K q x φ hp2 hx A = xi p K q x φ hp2 hx B at heq
    rw [heq, div_self']
  have hz := phase_kernel p K q x hp2 hpq hq2 φ ε hε0 hε1 h8 hx (A - B) hs hξ
  apply Subtype.ext
  exact sub_eq_zero.mp hz

theorem card_aug_ball_le (hp2 : p ≠ 2) (hpq : p ≠ q) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (h8 : (|x| : ℝ) ≥ max ((36 * 2 ^ (p - 1) / ((p - 1 : ℝ) ^ 2)) ^ (1 / ε))
      (4 / Real.pi * (q : ℝ) / (p - 1) + 1)) :
    Set.ncard {Θ ∈ mihIdeal p K q x hp2 | weight p K Θ = 0 ∧
      (size p K Θ : ℝ) ≤ (2 - ε) * q / (p - 1)} ≤ q := by
  classical
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  by_cases hqp : q < p
  · have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have hd : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
    have hqp' : (q : ℝ) ≤ (p : ℝ) - 1 := by
      have h : (q : ℝ) + 1 ≤ p := by exact_mod_cast (show q + 1 ≤ p by omega)
      linarith
    have hr : (2 - ε) * q / (p - 1 : ℝ) < 2 := by
      apply (div_lt_iff₀ hd).mpr
      nlinarith [mul_pos hε0 hq0]
    have hsub : {Θ ∈ mihIdeal p K q x hp2 | weight p K Θ = 0 ∧
        (size p K Θ : ℝ) ≤ (2 - ε) * q / (p - 1)} ⊆ {0} := by
      intro Θ hΘ
      exact Set.mem_singleton_iff.mpr
        (aug_size_lt_two p K Θ hΘ.2.1 (hΘ.2.2.trans_lt hr))
    calc
      _ ≤ Set.ncard ({0} : Set (R p K)) :=
        Set.ncard_le_ncard hsub (Set.finite_singleton 0)
      _ = 1 := Set.ncard_singleton _
      _ ≤ q := (Fact.out : q.Prime).one_le
  · have hpq' : p < q := by omega
    have hq2 : q ≠ 2 := by omega
    have h8' : (|x| : ℝ) ≥ max (mihThreshold p ε)
        (4 / Real.pi * (q : ℝ) / (p - 1) + 1) := h8
    have hx : 1 < (|x| : ℝ) := by
      have hX := (h8_consequences p q hp2 x ε hε0 hε1 h8').1
      linarith
    let φ : K →+* ℂ := (Classical.choice (inferInstance : Nonempty (InfinitePlace K))).embedding
    let S := augBall p K q x hp2 (mihRadius p q ε)
    let instKernelBallFintype : Fintype S := (finite_aug_ball p K q x hp2 (mihRadius p q ε)).fintype
    let instKernelRootsFintype : Fintype (rootsOfUnity q ℂ) := Fintype.ofFinite _
    change Set.ncard S ≤ q
    rw [← Set.fintypeCard_eq_ncard]
    calc
      Fintype.card S ≤ Fintype.card (rootsOfUnity q ℂ) :=
        Fintype.card_le_of_injective _
          (phase_injective_ball p K q x hp2 hpq hq2 φ ε hε0 hε1 h8' hx)
      _ = Nat.card (rootsOfUnity q ℂ) := (Nat.card_eq_fintype_card).symm
      _ ≤ q := card_rootsOfUnity (k := q) (R := ℂ)

end Catalan
end
end


-- Catalan.CaseTwo.WeakBounds
section
noncomputable section
namespace Catalan

private lemma card_upper_of_order
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime] [NeZero p]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)]
    (hp2 : p ≠ 2) (hp5 : 5 ≤ p) (hpq : p < q)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) :
    (augBall p (CyclotomicField p ℚ) q x hp2 ((q : ℝ) / ((p : ℝ) - 1))).ncard ≤ q := by
  have hp := (Fact.out : p.Prime)
  have hq := (Fact.out : q.Prime)
  have h8 := hyyro_implies_h8_one p q hp hq hp5 hpq x y hx hy h
  have h8' : (|x| : ℝ) ≥
      max ((36 * 2 ^ (p - 1) / ((p - 1 : ℝ) ^ 2)) ^ (1 / (1 : ℝ)))
        (4 / Real.pi * (q : ℝ) / (p - 1) + 1) := by
    simpa only [mihThreshold, div_one, Real.rpow_one] using h8
  have hcard := card_aug_ball_le p (CyclotomicField p ℚ) q x hp2 (by omega)
    1 (by norm_num) (by norm_num) h8'
  norm_num [augBall] at hcard ⊢
  exact hcard

lemma q_lt_four_sq (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hp11 : 11 ≤ p)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) : q < 4 * (p - 1) ^ 2 := by
  by_cases hpq : p < q
  · have instFactP : Fact p.Prime := ⟨hp⟩
    have instFactQ : Fact q.Prime := ⟨hq⟩
    have instNeZeroP : NeZero p := ⟨hp.ne_zero⟩
    have instCyclo : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
      CyclotomicField.isCyclotomicExtension p ℚ
    have hcard := card_upper_of_order p q hp2 (by omega) hpq x y hx hy h
    exact q_lt_four_sq_of_aug_card_upper p (CyclotomicField p ℚ) q hp2 hq2 hp11
      x y hx hy h hcard
  · have hqp : q ≤ p := Nat.le_of_not_gt hpq
    have hr : 10 ≤ p - 1 := by omega
    have hsq0 : ∀ r : ℕ, 10 ≤ r → r + 1 ≤ r ^ 2 := by
      intro r hr
      nlinarith
    have hsq : p ≤ (p - 1) ^ 2 := by
      calc
        p = p - 1 + 1 := by omega
        _ ≤ (p - 1) ^ 2 := hsq0 (p - 1) hr
    omega

lemma q_lt_180_of_p_seven (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hp7 : p = 7)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) : q < 180 := by
  by_cases hpq : p < q
  · have instFactP : Fact p.Prime := ⟨hp⟩
    have instFactQ : Fact q.Prime := ⟨hq⟩
    have instNeZeroP : NeZero p := ⟨hp.ne_zero⟩
    have instCyclo : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
      CyclotomicField.isCyclotomicExtension p ℚ
    have hcard := card_upper_of_order p q hp2 (by omega) hpq x y hx hy h
    exact q_lt_180_of_aug_card_upper p (CyclotomicField p ℚ) q hp2 hq2 hp7
      x y hx hy h hcard
  · have hqp : q ≤ p := Nat.le_of_not_gt hpq
    omega

lemma q_lt_144_of_p_five (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hp5 : p = 5)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) : q < 144 := by
  by_cases hpq : p < q
  · have instFactP : Fact p.Prime := ⟨hp⟩
    have instFactQ : Fact q.Prime := ⟨hq⟩
    have instNeZeroP : NeZero p := ⟨hp.ne_zero⟩
    have instCyclo : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
      CyclotomicField.isCyclotomicExtension p ℚ
    have hcard := card_upper_of_order p q hp2 (by omega) hpq x y hx hy h
    exact q_lt_144_of_aug_card_upper p (CyclotomicField p ℚ) q hp2 hq2 hp5
      x y hx hy h hcard
  · have hqp : q ≤ p := Nat.le_of_not_gt hpq
    omega

end Catalan
end
end


-- Catalan.CaseTwo.HyyroCorollaryInputs
section
namespace Catalan

lemma hyyro_implies_h9
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p < q) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) :
    (8 : ℝ) * ((4 / 5 : ℝ) * (q : ℝ)) ^ q ≤ (|x| : ℝ) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq5 : 5 ≤ q := by
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two hq2
    omega
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hqR : (5 : ℝ) ≤ q := by exact_mod_cast hq5
  have hH : (p : ℝ) ^ (q - 1) * ((q : ℝ) - 1) ^ q + 1 ≤ (|x| : ℝ) := by
    exact_mod_cast hyyro_bound p q hp hq hp2 hq2 x y hx hy h
  have hP : (8 : ℝ) ≤ (p : ℝ) ^ (q - 1) := by
    calc
      (8 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      _ ≤ (p : ℝ) ^ (q - 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hQ : ((4 / 5 : ℝ) * (q : ℝ)) ^ q ≤ ((q : ℝ) - 1) ^ q :=
    pow_le_pow_left₀ (by positivity) (by linarith) q
  calc
    (8 : ℝ) * ((4 / 5 : ℝ) * (q : ℝ)) ^ q ≤
        (p : ℝ) ^ (q - 1) * ((q : ℝ) - 1) ^ q :=
      mul_le_mul hP hQ (by positivity) (by positivity)
    _ ≤ (|x| : ℝ) := by linarith

lemma cassels_x_mod_one
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ p = y ^ q + 1) :
    x ≡ 1 [ZMOD (p : ℤ)] := by
  have instPrimeModulus : Fact p.Prime := ⟨hp⟩
  have hy0 : (y : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mpr
      (cassels_p_dvd_y p q hp hq hp2 hq2 x y hx hy h)
  have hmod := congrArg (fun n : ℤ => (n : ZMod p)) h
  have hx1 : (x : ZMod p) = 1 := by
    simpa only [Int.cast_pow, Int.cast_add, Int.cast_one, hy0,
      zero_pow hq.ne_zero, zero_add, ZMod.pow_card] using hmod
  exact (ZMod.intCast_eq_intCast_iff x 1 p).mp (by simpa using hx1)

end Catalan
end


-- Catalan.Mihailescu.RadiusTwoArithmetic
section
noncomputable section
namespace Catalan

lemma prop42_real_contradiction (d n P X H : ℝ) (hd : 0 < d)
    (hn : 0 < n) (hP : 0 < P) (hX : 0 < X)
    (hH : H < Real.log (0.8 * n) + Real.log P / d)
    (hrec : Real.log X ≤ n * H + 3 * Real.log 2)
    (hbig : 8 * (0.8 * n * P ^ (1 / d)) ^ n ≤ X) : False := by
  have hn08 : 0 < 0.8 * n := mul_pos (by norm_num) hn
  have hPpow : 0 < P ^ (1 / d) := Real.rpow_pos_of_pos hP _
  have hbase : 0 < 0.8 * n * P ^ (1 / d) := mul_pos hn08 hPpow
  have hpown : 0 < (0.8 * n * P ^ (1 / d)) ^ n := Real.rpow_pos_of_pos hbase _
  have hlog := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 8) hpown) hbig
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) hpown.ne', Real.log_rpow hbase,
    Real.log_mul hn08.ne' hPpow.ne', Real.log_rpow hP, hlog8] at hlog
  have hh := mul_lt_mul_of_pos_left hH hn
  simp only [div_eq_mul_inv, one_mul] at hlog hH hh
  nlinarith

lemma cor43_power_domination (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hpq : p < q) :
    36 * 2 ^ (p - 1) / ((p - 1 : ℝ) ^ 2) ≤ 8 * (0.8 * q) ^ q := by
  have hp3 : 3 ≤ p := by have h := (Fact.out : p.Prime).two_le; omega
  have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hqr : (4 : ℝ) ≤ q := by exact_mod_cast (show 4 ≤ q by omega)
  have hd0 : 0 < ((p : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have hd4 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
  have ht : 0 ≤ (2 : ℝ) ^ (p - 1) := by positivity
  have hleft : 36 * (2 : ℝ) ^ (p - 1) / ((p - 1 : ℝ) ^ 2) ≤
      9 * (2 : ℝ) ^ (p - 1) := by
    apply (div_le_iff₀ hd0).mpr
    nlinarith [mul_le_mul_of_nonneg_right hd4 ht]
  have hb : (2 : ℝ) ≤ 0.8 * q := by linarith
  have hr : 2 * (2 : ℝ) ^ (p - 1) ≤ (0.8 * q) ^ q := by
    calc
      2 * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      _ ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hpq.le
      _ ≤ (0.8 * q) ^ q := pow_le_pow_left₀ (by norm_num) hb q
  exact hleft.trans (by nlinarith)

def pPrime (p : ℕ) (x : ℤ) : ℕ := if x ≡ 1 [ZMOD p] then 1 else p

lemma pPrime_pos (p : ℕ) [Fact p.Prime] (x : ℤ) : 0 < pPrime p x := by
  unfold pPrime
  split_ifs
  · norm_num
  · exact (Fact.out : p.Prime).pos

lemma radius_ge_one (p q : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (ε : ℝ)
    (hdim : (p : ℝ) ≤ (2 - ε) * q + 1) : 1 ≤ mihRadius p q ε := by
  have hp3 : 3 ≤ p := by have h := (Fact.out : p.Prime).two_le; omega
  have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hd : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  unfold mihRadius
  apply (le_div_iff₀ hd).mpr
  linarith

lemma h9_implies_h8 (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (x : ℤ)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (h9 : (|x| : ℝ) ≥ max (mihThreshold p ε)
      (8 * (0.8 * q * (pPrime p x : ℝ) ^ (1 / (p - 1 : ℝ))) ^ q)) :
    (|x| : ℝ) ≥ max (mihThreshold p ε)
      (4 / Real.pi * (q : ℝ) / (p - 1) + 1) := by
  have hp3 : 3 ≤ p := by have h := (Fact.out : p.Prime).two_le; omega
  have hq3 : 3 ≤ q := by have h := (Fact.out : q.Prime).two_le; omega
  have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hq3r : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hd : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hpp : 1 ≤ (pPrime p x : ℝ) := by exact_mod_cast pPrime_pos p x
  have hppr : 1 ≤ (pPrime p x : ℝ) ^ (1 / (p - 1 : ℝ)) :=
    Real.one_le_rpow hpp (le_of_lt (one_div_pos.mpr hd))
  have hb : 0.8 * (q : ℝ) ≤ 0.8 * q * (pPrime p x : ℝ) ^ (1 / (p - 1 : ℝ)) :=
    le_mul_of_one_le_right (by positivity) hppr
  have hb1 : 1 ≤ 0.8 * (q : ℝ) * (pPrime p x : ℝ) ^ (1 / (p - 1 : ℝ)) := by
    linarith
  have hpow : 0.8 * (q : ℝ) * (pPrime p x : ℝ) ^ (1 / (p - 1 : ℝ)) ≤
      (0.8 * (q : ℝ) * (pPrime p x : ℝ) ^ (1 / (p - 1 : ℝ))) ^ q := by
    exact le_self_pow₀ hb1 (Fact.out : q.Prime).ne_zero
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hcoef : 4 / Real.pi ≤ (2 : ℝ) := by
    apply (div_le_iff₀ Real.pi_pos).mpr
    linarith
  have hquot : 4 / Real.pi * (q : ℝ) / (p - 1) ≤ q := by
    apply (div_le_iff₀ hd).mpr
    have h1 := mul_le_mul_of_nonneg_right hcoef (by positivity : (0 : ℝ) ≤ q)
    have h2 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ p - 1 by linarith)
      (by positivity : (0 : ℝ) ≤ q)
    nlinarith
  apply max_le_iff.mpr
  refine ⟨(max_le_iff.mp h9).1, ?_⟩
  have hlarge := (max_le_iff.mp h9).2
  nlinarith

end Catalan
end
end


-- Catalan.Height.LocalBounds
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan
variable {L : Type*} [Field L] [NumberField L]

lemma height_lt_of_local_bounds (a : L) (C D : ℝ) (hC : 1 < C)
    (harch : ∀ w : InfinitePlace L, w a < C)
    (hf : (∑ᶠ v : FinitePlace L, Real.log (max (v a) 1)) ≤ D) :
    logHeight a < Real.log C + D / (Module.finrank ℚ L : ℝ) := by
  have hd : 0 < (Module.finrank ℚ L : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ L)
  have harch_sum :
      (∑ w : InfinitePlace L,
          (w.mult : ℝ) * Real.log (max (w a) 1)) <
        (Module.finrank ℚ L : ℝ) * Real.log C := by
    have hterm (w : InfinitePlace L) :
        (w.mult : ℝ) * Real.log (max (w a) 1) <
          (w.mult : ℝ) * Real.log C := by
      have hmax : max (w a) 1 < C := max_lt (harch w) hC
      have hmax_pos : 0 < max (w a) 1 :=
        lt_of_lt_of_le zero_lt_one (le_max_right (w a) 1)
      have hlog : Real.log (max (w a) 1) < Real.log C :=
        Real.log_lt_log hmax_pos hmax
      have hmult : (0 : ℝ) < (w.mult : ℝ) := by
        exact_mod_cast (NumberField.InfinitePlace.mult_pos : 0 < w.mult)
      exact mul_lt_mul_of_pos_left hlog hmult
    have hsum := Finset.sum_lt_sum_of_nonempty
      (s := (Finset.univ : Finset (InfinitePlace L)))
      (Finset.univ_nonempty) (fun w _hw => hterm w)
    calc
      (∑ w : InfinitePlace L,
          (w.mult : ℝ) * Real.log (max (w a) 1)) <
          ∑ w : InfinitePlace L, (w.mult : ℝ) * Real.log C := hsum
      _ = (Module.finrank ℚ L : ℝ) * Real.log C := by
        rw [← Finset.sum_mul, ← Nat.cast_sum,
          NumberField.InfinitePlace.sum_mult_eq]
  have htotal :
      (∑ w : InfinitePlace L,
          (w.mult : ℝ) * Real.log (max (w a) 1)) +
          ∑ᶠ v : FinitePlace L, Real.log (max (v a) 1) <
        (Module.finrank ℚ L : ℝ) * Real.log C + D := add_lt_add_of_lt_of_le harch_sum hf
  have hscaled := mul_lt_mul_of_pos_left htotal (inv_pos.mpr hd)
  unfold logHeight
  calc
    (↑(Module.finrank ℚ L))⁻¹ *
          ((∑ w : InfinitePlace L,
              (w.mult : ℝ) * Real.log (max (w a) 1)) +
            ∑ᶠ v : FinitePlace L, Real.log (max (v a) 1)) <
        (↑(Module.finrank ℚ L))⁻¹ *
          ((Module.finrank ℚ L : ℝ) * Real.log C + D) := hscaled
    _ = Real.log C + D / (Module.finrank ℚ L : ℝ) := by
      field_simp

end Catalan
end
end


-- Catalan.Cyclotomic.Augmentation
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan
variable (p : ℕ) (K : Type*) [Field K] [NumberField K]

private lemma nonneg_size_one_single (A : R p K)
    (hA : ∀ τ, 0 ≤ A.coeff τ) (hs : size p K A = 1) :
    ∃ σ : G p K, A = MonoidAlgebra.single σ 1 := by
  classical
  let : Fintype (G p K) := Fintype.ofFinite _
  have hsum : ∑ τ : G p K, A.coeff τ = 1 := by
    simpa only [size_eq_sum, abs_of_nonneg (hA _)] using hs
  obtain ⟨σ, _, hσpos⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun τ (_ : τ ∈ (Finset.univ : Finset (G p K))) => hA τ)).mp
      (show (0 : ℤ) < ∑ τ : G p K, A.coeff τ by omega)
  have hσle : A.coeff σ ≤ 1 := by
    simpa only [hsum] using Finset.single_le_sum (fun τ _ => hA τ) (Finset.mem_univ σ)
  have hσ : A.coeff σ = 1 := by omega
  have herase : ∑ τ ∈ (Finset.univ : Finset (G p K)).erase σ, A.coeff τ = 0 := by
    have := Finset.sum_erase_add (s := (Finset.univ : Finset (G p K)))
      (f := fun τ => A.coeff τ) (Finset.mem_univ σ)
    omega
  refine ⟨σ, ?_⟩
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro τ
  by_cases hτσ : τ = σ
  · subst τ
    simpa using hσ
  · have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun τ _ => hA τ)).mp herase
      τ (Finset.mem_erase.mpr ⟨hτσ, Finset.mem_univ τ⟩)
    simpa [MonoidAlgebra.coeff_single, Finsupp.single_apply, hτσ, Ne.symm hτσ] using hzero

lemma aug_size_two_shape (Θ : R p K) (hw : weight p K Θ = 0)
    (hs : size p K Θ ≤ 2) (hΘ : Θ ≠ 0) :
    ∃ σ τ : G p K, σ ≠ τ ∧
      Θ = MonoidAlgebra.single σ 1 - MonoidAlgebra.single τ 1 := by
  obtain ⟨hparts, hspl, hwpl⟩ := part_identities p K Θ
  have hp := size_nonneg p K (posPart p K Θ)
  have hn := size_nonneg p K (negPart p K Θ)
  have hsize : size p K Θ ≠ 0 := (size_eq_zero_iff p K Θ).not.mpr hΘ
  have hpone : size p K (posPart p K Θ) = 1 := by omega
  have hnone : size p K (negPart p K Θ) = 1 := by omega
  obtain ⟨σ, hσ⟩ := nonneg_size_one_single p K (posPart p K Θ)
    (fun τ => le_max_right (Θ.coeff τ) 0) hpone
  obtain ⟨τ, hτ⟩ := nonneg_size_one_single p K (negPart p K Θ)
    (fun τ => le_max_right (-Θ.coeff τ) 0) hnone
  refine ⟨σ, τ, ?_, ?_⟩
  · intro heq
    apply hΘ
    rw [hparts, hσ, hτ, heq, sub_self]
  · rw [hparts, hσ, hτ]
end Catalan
end
end


-- Catalan.Mihailescu.FiniteLogSum
section
namespace Catalan
open NumberField

lemma finite_log_inverse_sum_le_of_lower
    (K : Type*) [Field K] [NumberField K]
    (m : ℕ) (hm : 0 < m) (r : ℝ) (hr : 0 ≤ r) (a : K) (ha : a ≠ 0)
    (hlower : ∀ v : FinitePlace K, (v (m : K)) ^ r ≤ v a) :
    (∑ᶠ v : FinitePlace K, Real.log (max (v a⁻¹) 1)) ≤
      r * (Module.finrank ℚ K : ℝ) * Real.log (m : ℝ) := by
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmp (v : FinitePlace K) : 0 < v (m : K) := FinitePlace.pos_iff.mpr hmK
  have hml (v : FinitePlace K) : v (m : K) ≤ 1 :=
    IsNonarchimedean.apply_natCast_le_one (map_zero_le v 1) (map_one v)
      (fun x y => FinitePlace.add_le v x y)
  have hpoint (v : FinitePlace K) :
      Real.log (max (v a⁻¹) 1) ≤ -r * Real.log (v (m : K)) := by
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (hmp v) r) (hlower v)
    rw [Real.log_rpow (hmp v)] at hlog
    have hmLog : Real.log (v (m : K)) ≤ 0 := Real.log_nonpos (hmp v).le (hml v)
    by_cases hv : v a⁻¹ ≤ 1
    · rw [max_eq_right hv, Real.log_one]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hr) hmLog
    · rw [max_eq_left (le_of_not_ge hv), map_inv₀, Real.log_inv]
      linarith
  have hfa : Function.HasFiniteSupport
      (fun v : FinitePlace K => Real.log (max (v a⁻¹) 1)) := by
    apply (FinitePlace.hasFiniteMulSupport (inv_ne_zero ha)).subset
    intro v hv
    change v a⁻¹ ≠ 1
    intro h
    have hv' : Real.log (max (v a⁻¹) 1) ≠ 0 := hv
    exact hv' (by simp [h])
  have hfm : Function.HasFiniteSupport
      (fun v : FinitePlace K => -r * Real.log (v (m : K))) := by
    apply (FinitePlace.hasFiniteMulSupport hmK).subset
    intro v hv
    change v (m : K) ≠ 1
    intro h
    have hv' : -r * Real.log (v (m : K)) ≠ 0 := hv
    exact hv' (by simp [h])
  have hsum : (∑ᶠ v : FinitePlace K, Real.log (v (m : K))) =
      -(Module.finrank ℚ K : ℝ) * Real.log (m : ℝ) := by
    rw [← Real.log_finprod hmp, FinitePlace.prod_eq_inv_abs_norm hmK, Algebra.norm_natCast]
    simp [Real.log_inv, Real.log_pow]
  calc
    (∑ᶠ v : FinitePlace K, Real.log (max (v a⁻¹) 1)) ≤
        ∑ᶠ v : FinitePlace K, -r * Real.log (v (m : K)) :=
      finsum_le_finsum' hfa hfm hpoint
    _ = -r * (∑ᶠ v : FinitePlace K, Real.log (v (m : K))) :=
      (mul_finsum _ _).symm
    _ = r * (Module.finrank ℚ K : ℝ) * Real.log (m : ℝ) := by rw [hsum]; ring

end Catalan
end


-- Catalan.Mihailescu.FiniteValues
section
noncomputable section
namespace Catalan
open NumberField

lemma finitePlace_integral_le_one (K : Type*) [Field K] [NumberField K]
    (v : FinitePlace K) (a : 𝓞 K) : v (a : K) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one K v.maximalIdeal a

lemma finitePlace_le_of_dvd (K : Type*) [Field K] [NumberField K]
    (v : FinitePlace K) (a b : 𝓞 K) (hab : a ∣ b) : v (b : K) ≤ v (a : K) := by
  obtain ⟨c, rfl⟩ := hab
  change v ((a : K) * (c : K)) ≤ v (a : K)
  rw [map_mul]
  exact mul_le_of_le_one_right (apply_nonneg v _) (finitePlace_integral_le_one K v c)

lemma finitePlace_eq_of_span_eq (K : Type*) [Field K] [NumberField K]
    (v : FinitePlace K) (a b : 𝓞 K)
    (hab : Ideal.span {a} = Ideal.span {b}) : v (a : K) = v (b : K) := by
  have h : Associated a b := Ideal.span_singleton_eq_span_singleton.mp hab
  exact le_antisymm (finitePlace_le_of_dvd K v b a h.symm.dvd)
    (finitePlace_le_of_dvd K v a b h.dvd)

section Cyclotomic
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma finitePlace_root_distance_pow (v : FinitePlace K) (τ : G p K) :
    v (1 - τ (ζ p K)) ^ (p - 1) = v (p : K) := by
  have hz : IsPrimitiveRoot (τ (ζ p K)) p := (ζ_spec p K).map_of_injective τ.injective
  have hspan : Ideal.span {((hz.toInteger - 1) ^ (p - 1))} =
      Ideal.span {(p : 𝓞 K)} :=
    Ideal.span_singleton_eq_span_singleton.mpr
      (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hz)
  have h := finitePlace_eq_of_span_eq K v _ _ hspan
  change v ((τ (ζ p K) - 1) ^ (p - 1)) = v (p : K) at h
  rw [map_pow, ← neg_sub (1 : K) (τ (ζ p K)), map_neg_eq_map v] at h
  exact h

lemma finitePlace_root_difference_pow (hp2 : p ≠ 2) (v : FinitePlace K)
    (σ τ : G p K) (hst : σ ≠ τ) :
    v (τ (ζ p K) - σ (ζ p K)) ^ (p - 1) = v (p : K) := by
  have hspan : Ideal.span {(zetaConjInt p K τ - zetaConjInt p K σ) ^ (p - 1)} =
      Ideal.span {(p : 𝓞 K)} := by
    rw [← Ideal.span_singleton_pow, difference_ideal p K hp2 τ σ hst.symm,
      (ramifiedPrime_facts p K hp2).2.2.1]
  have h := finitePlace_eq_of_span_eq K v _ _ hspan
  change v ((τ (ζ p K) - σ (ζ p K)) ^ (p - 1)) = v (p : K) at h
  rwa [map_pow] at h

end Cyclotomic
end Catalan
end
end


-- Catalan.Mihailescu.NearOne
section
namespace Catalan
open NumberField

lemma finite_power_near_one (K : Type*) [Field K] [NumberField K]
    (q : ℕ) (v : FinitePlace K) (a : K)
    (ha : v (a - 1) < 1) : v (a ^ q - 1) ≤ v (a - 1) := by
  have hva : v a ≤ 1 := by
    simpa only [sub_add_cancel, map_one, max_eq_right ha.le] using v.add_le (a - 1) 1
  induction q with
  | zero => simpa only [pow_zero, sub_self, map_zero] using apply_nonneg v (a - 1)
  | succ q ih =>
      have hid : a ^ (q + 1) - 1 = a * (a ^ q - 1) + (a - 1) := by
        rw [pow_succ]
        ring
      rw [hid]
      refine (v.add_le _ _).trans (max_le ?_ le_rfl)
      rw [map_mul]
      calc
        v a * v (a ^ q - 1) ≤ 1 * v (a ^ q - 1) :=
          mul_le_mul_of_nonneg_right hva (apply_nonneg v _)
        _ ≤ v (a - 1) := by simpa only [one_mul] using ih

end Catalan
end


-- Catalan.Mihailescu.PowerDifference
section
noncomputable section
namespace Catalan
open NumberField
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable (q : ℕ) [Fact q.Prime] (x : ℤ)

lemma prop42_power_difference (hp2 : p ≠ 2)
    (Θ : mihAug p K q x hp2) (σ τ : G p K)
    (hshape : Θ.val = MonoidAlgebra.single σ 1 - MonoidAlgebra.single τ 1) :
    (((augAlpha p K q x hp2 Θ : Kˣ) : K) ^ q) - 1 =
      (τ (ζ p K) - σ (ζ p K)) / ((x : K) - τ (ζ p K)) := by
  let u : Kˣ := xmζ p K x hp2
  have hαpowU : (augAlpha p K q x hp2 Θ) ^ q = upow p K u Θ.val := by
    simpa only [augAlpha, u] using
      (alpha_pow p K q x hp2 ⟨Θ.val, Θ.property.1⟩)
  have hαpowK : ((augAlpha p K q x hp2 Θ : Kˣ) : K) ^ q =
      (upow p K u Θ.val : K) := by
    simpa only [Units.val_pow_eq_pow_val] using
      congrArg (fun a : Kˣ => (a : K)) hαpowU
  have hupowU : upow p K u Θ.val =
      actUnit p K σ u * (actUnit p K τ u)⁻¹ := by
    rw [hshape, sub_eq_add_neg, upow_add, upow_neg, upow_single, upow_single]
    simp only [zpow_one]
  have hσval : (actUnit p K σ u : K) = σ ((x : K) - ζ p K) := by
    change σ ((x : K) - ζ p K) = _
    rfl
  have hτval : (actUnit p K τ u : K) = τ ((x : K) - ζ p K) := by
    change τ ((x : K) - ζ p K) = _
    rfl
  have hτden : (x : K) - τ (ζ p K) ≠ 0 := by
    intro hzero
    have hzero' := congrArg (fun z : K => τ.symm z) hzero
    apply x_sub_ζ_ne_zero p K x hp2
    simpa only [map_sub, map_intCast, map_zero, AlgEquiv.symm_apply_apply] using hzero'
  have hratio : ((augAlpha p K q x hp2 Θ : Kˣ) : K) ^ q =
      ((x : K) - σ (ζ p K)) / ((x : K) - τ (ζ p K)) := by
    rw [hαpowK, hupowU]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, hσval, hτval]
    rw [map_sub, map_intCast, map_sub, map_intCast]
    simp only [div_eq_mul_inv]
  rw [hratio]
  field_simp [hτden]
  ring

end Catalan
end
end


-- Catalan.Mihailescu.FiniteLower
section
noncomputable section
namespace Catalan
open NumberField
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable (q : ℕ) [Fact q.Prime] (x : ℤ)

lemma prop42_finite_lower (hp2 : p ≠ 2)
    (Θ : mihAug p K q x hp2) (hs : size p K Θ.val ≤ 2) (hΘ : Θ.val ≠ 0)
    (v : FinitePlace K) :
    (v (pPrime p x : K)) ^ (1 / (p - 1 : ℝ)) ≤
      v (((augAlpha p K q x hp2 Θ : Kˣ) : K) - 1) := by
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hpn : p - 1 ≠ 0 := by omega
  have hpR : 0 < (p : ℝ) - 1 := by exact_mod_cast (show 0 < (p : ℤ) - 1 by omega)
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
  let a : K := ((augAlpha p K q x hp2 Θ : Kˣ) : K)
  change (v (pPrime p x : K)) ^ (1 / (p - 1 : ℝ)) ≤ v (a - 1)
  have hpp : v (pPrime p x : K) ≤ 1 := by
    simpa using finitePlace_integral_le_one K v (pPrime p x : 𝓞 K)
  by_cases ha : v (a - 1) < 1
  · obtain ⟨σ, τ, hστ, hshape⟩ := aug_size_two_shape p K Θ.val Θ.property.2 hs hΘ
    have hden0 : (x : K) - τ (ζ p K) ≠ 0 := by
      intro hzero
      have hzero' := congrArg (fun z : K => τ.symm z) hzero
      apply x_sub_ζ_ne_zero p K x hp2
      simpa only [map_sub, map_intCast, map_zero, AlgEquiv.symm_apply_apply] using hzero'
    have hdpos : 0 < v ((x : K) - τ (ζ p K)) := FinitePlace.pos_iff.mpr hden0
    have hdle : v ((x : K) - τ (ζ p K)) ≤ 1 := by
      have hh := finitePlace_integral_le_one K v ((x : 𝓞 K) - zetaConjInt p K τ)
      change v ((x : K) - τ (ζ p K)) ≤ 1 at hh
      exact hh
    have heq : a ^ q - 1 = (τ (ζ p K) - σ (ζ p K)) / ((x : K) - τ (ζ p K)) :=
      prop42_power_difference p K q x hp2 Θ σ τ hshape
    have hnear := finite_power_near_one K q v a ha
    rw [heq, map_div₀] at hnear
    have hnumle : v (τ (ζ p K) - σ (ζ p K)) ≤ v (a - 1) := by
      apply le_trans _ hnear
      apply (le_div_iff₀ hdpos).mpr
      exact mul_le_of_le_one_right (apply_nonneg v _) hdle
    have hnum : v (τ (ζ p K) - σ (ζ p K)) ^ (p - 1) = v (p : K) :=
      finitePlace_root_difference_pow p K hp2 v σ τ hστ
    by_cases hx1 : x ≡ 1 [ZMOD p]
    · have ht : v (τ (ζ p K) - σ (ζ p K)) = v (1 - τ (ζ p K)) := by
        apply (pow_left_inj₀ (apply_nonneg v _) (apply_nonneg v _) hpn).mp
        rw [hnum, finitePlace_root_distance_pow]
      have ht0 : 0 < v (1 - τ (ζ p K)) := by
        apply FinitePlace.pos_iff.mpr
        exact sub_ne_zero.mpr
          (((ζ_spec p K).map_of_injective τ.injective).ne_one (Fact.out : p.Prime).one_lt).symm
      have ht1 : v (1 - τ (ζ p K)) < 1 := by
        rw [ht] at hnumle
        exact hnumle.trans_lt ha
      have hplt : v (p : K) < v (1 - τ (ζ p K)) := by
        rw [← finitePlace_root_distance_pow p K v τ]
        exact pow_lt_self_of_lt_one₀ ht0 ht1 (by omega)
      have hdiv : (p : 𝓞 K) ∣ (x : 𝓞 K) - 1 := by
        obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hx1.symm
        refine ⟨(k : 𝓞 K), ?_⟩
        exact_mod_cast hk
      have hxv : v ((x : K) - 1) ≤ v (p : K) := by
        simpa using finitePlace_le_of_dvd K v (p : 𝓞 K) ((x : 𝓞 K) - 1) hdiv
      have hd : v ((x : K) - τ (ζ p K)) = v (1 - τ (ζ p K)) := by
        have hid : (x : K) - τ (ζ p K) = ((x : K) - 1) + (1 - τ (ζ p K)) := by ring
        rw [hid]
        exact IsNonarchimedean.add_eq_right_of_lt (map_neg_eq_map v)
          (hxv.trans_lt hplt) (fun y z => FinitePlace.add_le v y z)
      rw [ht, hd, div_self ht0.ne'] at hnear
      exact (not_lt_of_ge hnear ha).elim
    · rw [pPrime, if_neg hx1]
      have hroot : (v (p : K)) ^ (1 / (p - 1 : ℝ)) =
          v (τ (ζ p K) - σ (ζ p K)) := by
        rw [← hnum, ← hcast, one_div]
        exact Real.pow_rpow_inv_natCast (apply_nonneg v _) hpn
      rw [hroot]
      exact hnumle
  · apply le_trans _ (le_of_not_gt ha)
    exact Real.rpow_le_one (apply_nonneg v _) hpp (le_of_lt (one_div_pos.mpr hpR))

end Catalan
end
end


-- Catalan.Mihailescu.FiniteSum
section
noncomputable section
namespace Catalan
open NumberField

lemma finite_inverse_sum_bound_for_cyclotomic
    (p : ℕ) [hp : Fact p.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (m : ℕ) (hm : 0 < m) (a : K) (ha : a ≠ 0)
    (hlower : ∀ v : FinitePlace K, (v (m : K)) ^ (1 / (p - 1 : ℝ)) ≤ v a) :
    (∑ᶠ v : FinitePlace K, Real.log (max (v a⁻¹) 1)) ≤ Real.log (m : ℝ) := by
  have hd : (0 : ℝ) < p - 1 := by
    have hpR : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    linarith
  have h := finite_log_inverse_sum_le_of_lower K m hm (1 / (p - 1 : ℝ))
    (by positivity) a ha hlower
  rw [cyclotomic_degree p K, Nat.cast_sub hp.out.one_le, Nat.cast_one] at h
  simpa only [one_div, inv_mul_cancel₀ hd.ne', one_mul] using h

lemma augAlpha_sub_one_ne_zero_of_size_two
    (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (q : ℕ) [Fact q.Prime] (x : ℤ) (hp2 : p ≠ 2)
    (Θ : mihAug p K q x hp2) (hs : size p K Θ.val ≤ 2) (hΘ : Θ.val ≠ 0) :
    (((augAlpha p K q x hp2 Θ : Kˣ) : K) - 1) ≠ 0 := by
  obtain ⟨σ, τ, hst, hshape⟩ := aug_size_two_shape p K Θ.val Θ.property.2 hs hΘ
  have hnumI : zetaConjInt p K τ - zetaConjInt p K σ ≠ 0 := by
    apply Ideal.span_singleton_eq_bot.not.mp
    rw [difference_ideal p K hp2 τ σ hst.symm]
    exact (ramifiedPrime_facts p K hp2).2.1
  have hnum : τ (ζ p K) - σ (ζ p K) ≠ 0 := by
    intro h
    apply hnumI
    apply RingOfIntegers.ext
    exact h
  have hden : (x : K) - τ (ζ p K) ≠ 0 := by
    intro hzero
    apply x_sub_ζ_ne_zero p K x hp2
    simpa only [map_sub, map_intCast, map_zero, AlgEquiv.symm_apply_apply] using
      congrArg τ.symm hzero
  have heq := prop42_power_difference p K q x hp2 Θ σ τ hshape
  intro ha
  rw [sub_eq_zero.mp ha, one_pow, sub_self] at heq
  exact div_ne_zero hnum hden heq.symm

section RadiusTwo
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable (q : ℕ) [Fact q.Prime] (x : ℤ)

lemma prop42_nonarch_ge_one (hp2 : p ≠ 2) (hx1 : x ≡ 1 [ZMOD p])
    (Θ : mihAug p K q x hp2) (hs : size p K Θ.val ≤ 2) (hΘ : Θ.val ≠ 0)
    (v : FinitePlace K) :
    1 ≤ v (((augAlpha p K q x hp2 Θ : Kˣ) : K) - 1) := by
  have h := prop42_finite_lower p K q x hp2 Θ hs hΘ v
  simpa only [pPrime, if_pos hx1, Nat.cast_one, map_one, Real.one_rpow] using h

lemma prop42_finite_inverse_sum (hp2 : p ≠ 2)
    (Θ : mihAug p K q x hp2) (hs : size p K Θ.val ≤ 2) (hΘ : Θ.val ≠ 0) :
    (∑ᶠ v : FinitePlace K, Real.log
      (max (v ((((augAlpha p K q x hp2 Θ : Kˣ) : K) - 1)⁻¹)) 1)) ≤
      Real.log (pPrime p x : ℝ) := by
  exact finite_inverse_sum_bound_for_cyclotomic p K (pPrime p x) (pPrime_pos p x) _
    (augAlpha_sub_one_ne_zero_of_size_two p K q x hp2 Θ hs hΘ)
    (fun v => prop42_finite_lower p K q x hp2 Θ hs hΘ v)

end RadiusTwo
end Catalan
end
end


-- Catalan.Mihailescu.RootPhase
section
namespace Catalan
variable (q : ℕ) [Fact q.Prime]

private lemma phase_sin_pi_div_lower (q : ℕ) (hq3 : 3 ≤ q) :
    (5 / 2 : ℝ) / q < Real.sin (Real.pi / q) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq3R : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have ht0 : 0 < Real.pi / q := div_pos Real.pi_pos hq
  have ht : Real.pi / q ≤ (21 / 20 : ℝ) := by
    have h := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num : (0 : ℝ) < 3) hq3R
    have hp := Real.pi_lt_d2
    linarith
  have ht2 := pow_le_pow_left₀ ht0.le ht 2
  have ht3 : (Real.pi / q) ^ 3 ≤ (441 / 400 : ℝ) * (Real.pi / q) := by
    have h := mul_le_mul_of_nonneg_right ht2 ht0.le
    nlinarith only [h]
  have hc : (5 / 2 : ℝ) / q < (1959 / 2400 : ℝ) * (Real.pi / q) := by
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hq]
    have hp := Real.pi_gt_d2
    nlinarith only [hp]
  have hb : (1959 / 2400 : ℝ) * (Real.pi / q) ≤
      Real.pi / q - (Real.pi / q) ^ 3 / 6 := by
    nlinarith only [ht3]
  exact hc.trans_le (hb.trans (Real.sin_ge_sub_cube ht0.le))

private lemma phase_abs_sin_arg_le (a : ℂ) :
    |Real.sin a.arg| ≤ ‖a - 1‖ := by
  have hd : ‖a - 1‖ ^ 2 = ‖a‖ ^ 2 - 2 * a.re + 1 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  have hc := Complex.norm_mul_cos_arg a
  have htrig := Real.sin_sq_add_cos_sq a.arg
  have hs : (Real.sin a.arg) ^ 2 ≤ ‖a - 1‖ ^ 2 := by
    nlinarith only [hd, hc, htrig, sq_nonneg (‖a‖ - Real.cos a.arg)]
  simpa only [abs_norm] using (sq_le_sq.mp hs)

lemma root_phase_separation (hq2 : q ≠ 2) (a : ℂ) (ha : a ≠ 0)
    (η : rootsOfUnity q ℂ) (hη : η ≠ 1)
    (hlog : ‖Complex.log (a / ((η : ℂˣ) : ℂ))‖ < Real.pi / q) :
    (5 / 2 : ℝ) / q < ‖a - 1‖ := by
  have hq3 : 3 ≤ q := by have := (Fact.out : q.Prime).two_le; omega
  have hq3R : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have ht0 : 0 < Real.pi / q := div_pos Real.pi_pos hq
  have ht2 : Real.pi / q ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  by_contra! hclose
  have hdist1 : ‖a - 1‖ < 1 := by
    have hrad : (5 / 2 : ℝ) / q < 1 := (div_lt_one hq).mpr (by linarith)
    exact hclose.trans_lt hrad
  have hre : 0 < a.re := by
    have hh := Complex.abs_re_le_norm (a - 1)
    simp only [Complex.sub_re, Complex.one_re] at hh
    have := (abs_lt.mp (hh.trans_lt hdist1)).1
    linarith
  have harg2 : |a.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have hsin : Real.sin |a.arg| < Real.sin (Real.pi / q) := by
    rw [← Real.abs_sin_eq_sin_abs_of_abs_le_pi (Complex.abs_arg_le_pi a)]
    exact (phase_abs_sin_arg_le a).trans_lt (hclose.trans_lt (phase_sin_pi_div_lower q hq3))
  have harg : |a.arg| < Real.pi / q := by
    by_contra! hge
    have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / q) harg2.le hge
    exact (not_lt_of_ge hmono) hsin
  have hη0 : ((η : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have hηq : (((η : ℂˣ) : ℂ)) ^ q = 1 := (mem_rootsOfUnity' q _).mp η.property
  let u := Complex.log a
  let v := Complex.log (a / ((η : ℂˣ) : ℂ))
  have hu : |((q : ℂ) * u).im| < Real.pi := by
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      zero_mul, add_zero, u, Complex.log_im, abs_mul, abs_of_pos hq]
    have hh := (lt_div_iff₀ hq).mp harg
    nlinarith only [hh]
  have hv : |((q : ℂ) * v).im| < Real.pi := by
    apply (Complex.abs_im_le_norm _).trans_lt
    rw [norm_mul, Complex.norm_natCast]
    have hh := (lt_div_iff₀ hq).mp hlog
    dsimp [v]
    nlinarith only [hh]
  have hexp : Complex.exp ((q : ℂ) * u) = Complex.exp ((q : ℂ) * v) := by
    simp only [Complex.exp_nat_mul, u, v, Complex.exp_log ha,
      Complex.exp_log (div_ne_zero ha hη0), div_pow, hηq, div_one]
  have huv : u = v := by
    apply mul_left_cancel₀ hqC
    exact Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (abs_lt.mp hu).1 (abs_lt.mp hu).2.le (abs_lt.mp hv).1 (abs_lt.mp hv).2.le hexp
  have hdiv : a = a / ((η : ℂˣ) : ℂ) := by
    simpa only [u, v, Complex.exp_log ha, Complex.exp_log (div_ne_zero ha hη0)]
      using congrArg Complex.exp huv
  apply hη
  apply rootsOfUnity.coe_injective
  have he : a * ((η : ℂˣ) : ℂ) = a := (eq_div_iff hη0).mp hdiv
  apply mul_left_cancel₀ ha
  simpa only [OneMemClass.coe_one, Units.val_one, mul_one] using he

end Catalan
end


-- Catalan.Mihailescu.RadiusTwoHeight
section
noncomputable section
namespace Catalan
open NumberField
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable (q : ℕ) [Fact q.Prime] (x : ℤ)

lemma prop42_arch_bound (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hdim : (p : ℝ) ≤ (2 - ε) * q + 1)
    (h8 : (|x| : ℝ) ≥ max (mihThreshold p ε)
      (4 / Real.pi * (q : ℝ) / (p - 1) + 1))
    (Θ : mihAug p K q x hp2) (hs : size p K Θ.val ≤ 2) (hΘ : Θ.val ≠ 0)
    (w : InfinitePlace K) :
    (5 / 2 : ℝ) / q < w (((augAlpha p K q x hp2 Θ : Kˣ) : K) - 1) := by
  obtain ⟨hX, hr, _⟩ := h8_consequences p q hp2 x ε hε0 hε1 h8
  have hx : 1 < (|x| : ℝ) := by linarith
  have hr1 := radius_ge_one p q hp2 ε hdim
  have hs' : (size p K Θ.val : ℝ) ≤ 2 * mihRadius p q ε := by
    have hc : (size p K Θ.val : ℝ) ≤ 2 := by exact_mod_cast hs
    linarith
  let φ : K →+* ℂ := w.embedding
  let η := xi p K q x φ hp2 hx Θ
  have hη : η ≠ 1 := by
    intro h
    exact hΘ (phase_kernel p K q x hp2 hpq hq2 φ ε hε0 hε1 h8 hx Θ hs' h)
  have hb := xi_small_log p K q x φ hp2 hx (mihRadius p q ε) hr Θ hs'
  have ha : alphaC p K q x φ hp2 Θ ≠ 0 := by
    intro h
    have h' : ((augAlpha p K q x hp2 Θ : Kˣ) : K) = 0 :=
      φ.injective (by rw [map_zero]; exact h)
    exact (augAlpha p K q x hp2 Θ).ne_zero h'
  have h := root_phase_separation q hq2 (alphaC p K q x φ hp2 Θ) ha η hη
    (hb.1.trans_lt hb.2)
  rw [← InfinitePlace.norm_embedding_eq]
  simpa only [map_sub, map_one, alphaC] using h

lemma prop42_height_lt (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hdim : (p : ℝ) ≤ (2 - ε) * q + 1)
    (h8 : (|x| : ℝ) ≥ max (mihThreshold p ε)
      (4 / Real.pi * (q : ℝ) / (p - 1) + 1))
    (Θ : mihAug p K q x hp2) (hs : size p K Θ.val ≤ 2) (hΘ : Θ.val ≠ 0) :
    logHeight ((augAlpha p K q x hp2 Θ : Kˣ) : K) <
      Real.log (0.8 * q) + Real.log (pPrime p x : ℝ) / (p - 1) := by
  let A : K := ((augAlpha p K q x hp2 Θ : Kˣ) : K)
  have hq3 : 3 ≤ q := by have := (Fact.out : q.Prime).two_le; omega
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hqpos : (0 : ℝ) < q := by linarith
  have harch (w : InfinitePlace K) : w ((A - 1)⁻¹) < (0.4 : ℝ) * q := by
    have hw := prop42_arch_bound p K q x hp2 hpq hq2 ε hε0 hε1 hdim h8 Θ hs hΘ w
    change (5 / 2 : ℝ) / q < w (A - 1) at hw
    have hpos : 0 < w (A - 1) := (div_pos (by norm_num) hqpos).trans hw
    rw [map_inv₀]
    rw [inv_eq_one_div]
    apply (div_lt_iff₀ hpos).mpr
    have hh := (div_lt_iff₀ hqpos).mp hw
    nlinarith
  have hf := prop42_finite_inverse_sum p K q x hp2 Θ hs hΘ
  have hh := height_lt_of_local_bounds ((A - 1)⁻¹) ((0.4 : ℝ) * q)
    (Real.log (pPrime p x : ℝ)) (by linarith) harch hf
  rw [height_inv, cyclotomic_degree p K] at hh
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  rw [Nat.cast_sub hp1, Nat.cast_one] at hh
  have hmone : logHeight (-1 : K) = 0 := by
    exact height_root_unity (-1 : K) 2 (by norm_num) (by norm_num)
  have hsub := height_sub_le (A - 1) (-1)
  rw [hmone] at hsub
  have hrecover : A - 1 - (-1) = A := by ring
  rw [hrecover] at hsub
  have hlog : Real.log ((0.4 : ℝ) * q) + Real.log 2 = Real.log ((0.8 : ℝ) * q) := by
    rw [← Real.log_mul (by positivity : (0.4 : ℝ) * q ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    ring
  change logHeight A < _
  linarith

end Catalan
end
end


-- Catalan.Mihailescu.ReconstructHeight
section
noncomputable section
namespace Catalan
open NumberField
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable (q : ℕ) [Fact q.Prime] (x : ℤ)

lemma prop42_reconstruct_height (hp2 : p ≠ 2) (hx : x ≠ 0)
    (Θ : mihAug p K q x hp2) (hs : size p K Θ.val ≤ 2) (hΘ : Θ.val ≠ 0) :
    Real.log (|x| : ℝ) ≤
      (q : ℝ) * logHeight ((augAlpha p K q x hp2 Θ : Kˣ) : K) + 3 * Real.log 2 := by
  obtain ⟨σ, τ, hστ, hshape⟩ := aug_size_two_shape p K Θ.val Θ.property.2 hs hΘ
  let a : K := ((augAlpha p K q x hp2 Θ : Kˣ) : K)
  have heq : a ^ q - 1 =
      (τ (ζ p K) - σ (ζ p K)) / ((x : K) - τ (ζ p K)) := by
    simpa only [a] using prop42_power_difference p K q x hp2 Θ σ τ hshape
  have hden : (x : K) - τ (ζ p K) ≠ 0 := by
    intro hzero
    have hzero' := congrArg (fun z : K => τ.symm z) hzero
    apply x_sub_ζ_ne_zero p K x hp2
    simpa only [map_sub, map_intCast, map_zero, AlgEquiv.symm_apply_apply] using hzero'
  have hnum : τ (ζ p K) - σ (ζ p K) ≠ 0 := by
    intro hzero
    have hz : τ (ζ p K) = σ (ζ p K) := sub_eq_zero.mp hzero
    apply hστ
    apply AlgEquiv.ext
    intro z
    have hpb : σ.toAlgHom = τ.toAlgHom := by
      apply (ζ_spec p K).powerBasis ℚ |>.algHom_ext
      simpa only [IsPrimitiveRoot.powerBasis_gen, AlgEquiv.coe_toAlgHom] using hz.symm
    have hz' := congrArg (fun f : K →ₐ[ℚ] K => f z) hpb
    simpa only [AlgEquiv.coe_toAlgHom] using hz'
  have hpow_sub : a ^ q - 1 ≠ 0 := by
    rw [heq]
    exact div_ne_zero hnum hden
  have hfrac :
      (τ (ζ p K) - σ (ζ p K)) / (a ^ q - 1) =
        (x : K) - τ (ζ p K) := by
    rw [heq]
    field_simp [hnum, hden]
  have hxrecon : (x : K) =
      (τ (ζ p K) - σ (ζ p K)) / (a ^ q - 1) + τ (ζ p K) := by
    rw [hfrac]
    ring
  have hτpow : (τ (ζ p K)) ^ p = 1 := by
    rw [← map_pow, (ζ_spec p K).pow_eq_one, map_one]
  have hσpow : (σ (ζ p K)) ^ p = 1 := by
    rw [← map_pow, (ζ_spec p K).pow_eq_one, map_one]
  have hτheight : logHeight (τ (ζ p K)) = 0 :=
    height_root_unity (τ (ζ p K)) p (Fact.out : p.Prime).pos hτpow
  have hσheight : logHeight (σ (ζ p K)) = 0 :=
    height_root_unity (σ (ζ p K)) p (Fact.out : p.Prime).pos hσpow
  have hnegpow : (-τ (ζ p K)) ^ (2 * p) = 1 := by
    rw [neg_pow, Even.neg_one_pow ⟨p, by omega⟩, one_mul]
    rw [show 2 * p = p * 2 by omega, pow_mul, hτpow, one_pow]
  have hnegheight : logHeight (-τ (ζ p K)) = 0 :=
    height_root_unity (-τ (ζ p K)) (2 * p)
      (Nat.mul_pos (by norm_num) (Fact.out : p.Prime).pos) hnegpow
  have hnum_height : logHeight (τ (ζ p K) - σ (ζ p K)) ≤ Real.log 2 := by
    simpa [hτheight, hσheight] using height_sub_le (τ (ζ p K)) (σ (ζ p K))
  have hpow_height : logHeight (a ^ q - 1) ≤
      (q : ℝ) * logHeight a + Real.log 2 := by
    calc
      logHeight (a ^ q - 1) ≤ logHeight (a ^ q) + logHeight (1 : K) + Real.log 2 :=
        height_sub_le (a ^ q) 1
      _ = (q : ℝ) * logHeight a + Real.log 2 := by
        rw [height_pow, height_one]
        ring
  have hquot_height :
      logHeight ((τ (ζ p K) - σ (ζ p K)) / (a ^ q - 1)) ≤
        logHeight (τ (ζ p K) - σ (ζ p K)) + logHeight (a ^ q - 1) :=
    height_div_le _ _
  have hquot_bound :
      logHeight ((τ (ζ p K) - σ (ζ p K)) / (a ^ q - 1)) ≤
        (q : ℝ) * logHeight a + 2 * Real.log 2 := by
    calc
      logHeight ((τ (ζ p K) - σ (ζ p K)) / (a ^ q - 1)) ≤
          logHeight (τ (ζ p K) - σ (ζ p K)) + logHeight (a ^ q - 1) := hquot_height
      _ ≤ Real.log 2 + ((q : ℝ) * logHeight a + Real.log 2) := add_le_add hnum_height hpow_height
      _ = (q : ℝ) * logHeight a + 2 * Real.log 2 := by ring
  have hadd_bound :
      logHeight ((τ (ζ p K) - σ (ζ p K)) / (a ^ q - 1) + τ (ζ p K)) ≤
        logHeight ((τ (ζ p K) - σ (ζ p K)) / (a ^ q - 1)) + Real.log 2 := by
    simpa [sub_neg_eq_add, hnegheight] using
      height_sub_le ((τ (ζ p K) - σ (ζ p K)) / (a ^ q - 1)) (-τ (ζ p K))
  have hbound : logHeight (x : K) ≤
      (q : ℝ) * logHeight a + 3 * Real.log 2 := by
    rw [hxrecon]
    calc
      logHeight ((τ (ζ p K) - σ (ζ p K)) / (a ^ q - 1) + τ (ζ p K)) ≤
          logHeight ((τ (ζ p K) - σ (ζ p K)) / (a ^ q - 1)) + Real.log 2 := hadd_bound
      _ ≤ ((q : ℝ) * logHeight a + 2 * Real.log 2) + Real.log 2 :=
        by linarith [hquot_bound]
      _ = (q : ℝ) * logHeight a + 3 * Real.log 2 := by ring
  rw [height_intCast x hx] at hbound
  simpa only [a] using hbound

end Catalan
end
end


-- Catalan.Mihailescu.RadiusTwoExclusion
section
noncomputable section
namespace Catalan
open NumberField
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable (q : ℕ) [Fact q.Prime] (x : ℤ)

theorem aug_two_eq_zero_of_h9 (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hdim : (p : ℝ) ≤ (2 - ε) * q + 1)
    (h9 : (|x| : ℝ) ≥ max (mihThreshold p ε)
      (8 * (0.8 * q * (pPrime p x : ℝ) ^ (1 / (p - 1 : ℝ))) ^ q))
    (Θ : R p K) (hΘ : Θ ∈ mihIdeal p K q x hp2)
    (hw : weight p K Θ = 0) (hs : size p K Θ ≤ 2) : Θ = 0 := by
  by_contra hne
  have h8 := h9_implies_h8 p q x hp2 hq2 ε hε0 hε1 h9
  have hX := (h8_consequences p q hp2 x ε hε0 hε1 h8).1
  have hx : x ≠ 0 := by
    intro hx
    rw [hx] at hX
    norm_num at hX
  let A : mihAug p K q x hp2 := ⟨Θ, hΘ, hw⟩
  have hH := prop42_height_lt p K q x hp2 hpq hq2 ε hε0 hε1 hdim h8 A hs hne
  have hr := prop42_reconstruct_height p K q x hp2 hx A hs hne
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hn : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hP : (0 : ℝ) < pPrime p x := by exact_mod_cast pPrime_pos p x
  apply prop42_real_contradiction ((p : ℝ) - 1) (q : ℝ) (pPrime p x : ℝ)
    (|x| : ℝ) (logHeight ((augAlpha p K q x hp2 A : Kˣ) : K))
    (by linarith) hn hP (by linarith) hH hr
  have hb := (max_le_iff.mp h9).2
  simpa only [Real.rpow_natCast] using hb

theorem aug_two_eq_zero (hp2 : p ≠ 2) (hpq : p < q) (hx1 : x ≡ 1 [ZMOD p])
    (hx : (|x| : ℝ) ≥ 8 * (0.8 * q) ^ q) (Θ : R p K)
    (hΘ : Θ ∈ mihIdeal p K q x hp2)
    (hw : weight p K Θ = 0) (hs : size p K Θ ≤ 2) : Θ = 0 := by
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hq2 : q ≠ 2 := by omega
  have hdim : (p : ℝ) ≤ (2 - (1 : ℝ)) * q + 1 := by
    have hpqr : (p : ℝ) < q := by exact_mod_cast hpq
    linarith
  have ht : mihThreshold p 1 ≤ (|x| : ℝ) := by
    simp only [mihThreshold, div_one, Real.rpow_one]
    exact (cor43_power_domination p q hp2 hpq).trans hx
  have hb : 8 * (0.8 * q * (pPrime p x : ℝ) ^ (1 / (p - 1 : ℝ))) ^ q ≤
      (|x| : ℝ) := by
    simpa only [pPrime, if_pos hx1, Nat.cast_one, Real.one_rpow, mul_one] using hx
  exact aug_two_eq_zero_of_h9 p K q x hp2 (ne_of_lt hpq) hq2 1
    (by norm_num) (by norm_num) hdim (max_le_iff.mpr ⟨ht, hb⟩) Θ hΘ hw hs

end Catalan
end
end


-- Catalan.Classical.SmallConductors
section
noncomputable section
namespace Catalan

lemma small_odd_prime_no_solution (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p < q)
    (hsmall : p = 3 ∨ p = 5 ∨ p = 7)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) : x ^ p ≠ y ^ q + 1 := by
  intro h
  have instPrimeP : Fact p.Prime := ⟨hp⟩
  have instPrimeQ : Fact q.Prime := ⟨hq⟩
  have instNeZeroP : NeZero p := ⟨hp.ne_zero⟩
  have instCyclo : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  obtain ⟨T, hT, hTne, hTs⟩ :=
    small_conductor_aug_witness p (CyclotomicField p ℚ) q hp2 hq2 hsmall x y hx hy h
  have hx1 := cassels_x_mod_one p q hp hq hp2 hq2 x y hx hy h
  have hbound : (|x| : ℝ) ≥ 8 * (0.8 * (q : ℝ)) ^ q := by
    simpa only [show (4 / 5 : ℝ) = 0.8 by norm_num] using
      hyyro_implies_h9 p q hp hq hp2 hq2 hpq x y hx hy h
  exact hTne (aug_two_eq_zero p (CyclotomicField p ℚ) q x hp2 hpq hx1 hbound
    T hT.1 hT.2 hTs.le)

theorem nagell_p_three (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) :
    x ^ 3 ≠ y ^ q + 1 := by
  intro h
  by_cases hq3 : q = 3
  · subst q
    exact cassels_equal_exponents_false 3 Nat.prime_three (by decide) x y hx hy h
  · have h3q : 3 < q := by have := hq.two_le; omega
    exact small_odd_prime_no_solution 3 q Nat.prime_three hq (by decide) hq2 h3q
      (Or.inl rfl) x y hx hy h

end Catalan
end
end


-- Catalan.Wieferich.Arithmetic
section
namespace Catalan.A1e

lemma solution_primes_ne (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) : p ≠ q := by
  intro hpq
  subst q
  let pPrime : Fact p.Prime := ⟨hp⟩
  have hpx := cassels_q_dvd_x p p hp hp hp2 hq2 x y hx hy h
  have hpy := cassels_p_dvd_y p p hp hp hp2 hq2 x y hx hy h
  have hx0 : (x : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mpr hpx
  have hy0 : (y : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mpr hpy
  have hm := congrArg (fun z : ℤ => (z : ZMod p)) h
  simp only [Int.cast_pow, Int.cast_add, Int.cast_one, hx0, hy0,
    zero_pow hp.ne_zero, zero_add] at hm
  exact zero_ne_one hm

lemma lift_minus_one (q : ℕ) (hq : Odd q) (a : ℤ)
    (ha : a ≡ -1 [ZMOD (q : ℤ)]) :
    a ^ q ≡ -1 [ZMOD (q : ℤ) ^ 2] := by
  have hd : (q : ℤ) ∣ -a - 1 := by
    simpa only [sub_eq_add_neg, add_comm] using Int.modEq_iff_dvd.mp ha
  obtain ⟨t, ht⟩ := hd
  have ht' : -a = 1 + (q : ℤ) * t := by linarith
  have hl := one_add_mul_pow_dvd q t
  rw [← ht', hq.neg_pow] at hl
  apply Int.modEq_iff_dvd.mpr
  simpa only [sub_eq_add_neg, add_comm] using hl

lemma wieferich_of_factorization
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (hpq : p ≠ q) (x a : ℤ)
    (hx : (q : ℤ) ^ 2 ∣ x)
    (hfac : x - 1 = (p : ℤ) ^ (q - 1) * a ^ q) :
    p ^ (q - 1) ≡ 1 [MOD q ^ 2] := by
  let qPrime : Fact q.Prime := ⟨hq⟩
  have hp0 : (p : ZMod q) ≠ 0 := by
    intro hz
    have hd : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp hz
    rcases (Nat.dvd_prime hp).mp hd with hq1 | hqp
    · exact hq.ne_one hq1
    · exact hpq hqp.symm
  have hF : (p : ℤ) ^ (q - 1) ≡ 1 [ZMOD (q : ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff ((p : ℤ) ^ (q - 1)) 1 q).mp
    simpa only [Int.cast_pow, Int.cast_natCast, Int.cast_one] using
      (ZMod.pow_card_sub_one_eq_one hp0)
  have hqx : (q : ℤ) ∣ x := by
    apply dvd_trans (show (q : ℤ) ∣ (q : ℤ) ^ 2 from ⟨(q : ℤ), by ring⟩) hx
  have hA : (p : ℤ) ^ (q - 1) * a ^ q ≡ -1 [ZMOD (q : ℤ)] := by
    rw [← hfac]
    simpa only [zero_sub] using
      (Int.modEq_zero_iff_dvd.mpr hqx).sub (Int.ModEq.refl (1 : ℤ))
  have hPa : (p : ℤ) ^ (q - 1) * a ^ q ≡ a [ZMOD (q : ℤ)] := by
    simpa only [one_mul] using hF.mul (Int.ModEq.pow_prime_eq_self hq a)
  have ha : a ≡ -1 [ZMOD (q : ℤ)] := hPa.symm.trans hA
  have ha2 := lift_minus_one q (hq.odd_of_ne_two hq2) a ha
  have hA2 : (p : ℤ) ^ (q - 1) * a ^ q ≡ -1 [ZMOD (q : ℤ) ^ 2] := by
    rw [← hfac]
    simpa only [zero_sub] using
      (Int.modEq_zero_iff_dvd.mpr hx).sub (Int.ModEq.refl (1 : ℤ))
  have hPa2 : (p : ℤ) ^ (q - 1) * a ^ q ≡
      -((p : ℤ) ^ (q - 1)) [ZMOD (q : ℤ) ^ 2] := by
    simpa only [mul_neg, mul_one] using
      (Int.ModEq.refl ((p : ℤ) ^ (q - 1))).mul ha2
  have hn := (hPa2.symm.trans hA2).neg
  have hfinal : (p : ℤ) ^ (q - 1) ≡ 1 [ZMOD (q : ℤ) ^ 2] := by
    simpa only [neg_neg] using hn
  apply Int.natCast_modEq_iff.mp
  simpa only [Nat.cast_pow, Nat.cast_one] using hfinal

end Catalan.A1e
end


-- Catalan.Wieferich.LiftProduct
section
noncomputable section
open scoped BigOperators
open NumberField
namespace Catalan.A1e
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma liftProduct_qth
    (q : ℕ) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) (x : ℤ)
    (hpow : ∃ b : Kˣ,
      upow p K (xmζ p K x hp2) (testTheta p K) = b ^ q) :
    ∃ b : K, b ^ q = (liftProduct p K q x : K)
 := by
  classical
  let liftProductFintypeG : Fintype (G p K) := Fintype.ofFinite _
  have hz0 : ζ p K ≠ 0 := (ζ_spec p K).ne_zero (Fact.out : p.Prime).ne_zero
  let ρ : Kˣ := Units.mk0 (-ζ p K) (neg_ne_zero.mpr hz0)
  let u : Kˣ := xmζ p K x hp2 / ρ
  let T := testTheta p K
  have hρ : ρ ^ (2 * p) = 1 := by
    apply Units.ext
    change (-ζ p K) ^ (2 * p) = (1 : K)
    rw [pow_mul, neg_sq, ← pow_mul, mul_comm 2 p, pow_mul,
      (ζ_spec p K).pow_eq_one, one_pow]
  have hcop : Nat.Coprime q (2 * p) :=
    ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).mul_right
      ((Nat.coprime_primes hq (Fact.out : p.Prime)).mpr hpq.symm)
  obtain ⟨w, hw⟩ := qth_root_of_coprime (upow p K ρ T) (2 * p) q
    (upow_pow_eq_one p K ρ T (2 * p) hρ) hcop
  obtain ⟨b, hb⟩ := hpow
  have hub : upow p K u T = (b / w) ^ q := by
    change upow p K (xmζ p K x hp2 / ρ) (testTheta p K) = _
    rw [upow_base_div, hb, ← hw, div_pow]
  have hu : (u : K) = 1 - (x : K) * (ζ p K)⁻¹ := by
    dsimp only [u]
    rw [Units.val_div_eq_div_val]
    change ((x : K) - ζ p K) / (-ζ p K) = _
    field_simp [hz0]
    ring
  have hinvζ : (ζ p K) ^ (p - 1) = (ζ p K)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le,
      (ζ_spec p K).pow_eq_one]
  have hic (a : (ZMod p)ˣ) : (inverseConjugate p K a : K) =
      (σ p K a)⁻¹ ((ζ p K)⁻¹) := by
    change (σ p K a)⁻¹ ((ζ p K) ^ (p - 1)) = _
    rw [hinvζ]
  let f : (ZMod p)ˣ → Kˣ := fun a => actUnit p K (σ p K a)⁻¹ u
  have hf (a : (ZMod p)ˣ) : (f a : K) =
      ((1 - (x : 𝓞 K) * inverseConjugate p K a : 𝓞 K) : K) := by
    change (σ p K a)⁻¹ (u : K) = 1 - (x : K) * (inverseConjugate p K a : K)
    rw [hu, map_sub, map_one, map_mul, map_intCast, hic]
  have hprod : (∏ a : (ZMod p)ˣ, (f a) ^ (T.coeff ((σ p K a)⁻¹))) = upow p K u T := by
    rw [upow_fintype]
    exact ((Equiv.inv (G p K)).bijective.comp (σ_bijective p K)).prod_comp
      (fun τ => (actUnit p K τ u) ^ (T.coeff τ))
  let D : Kˣ := ∏ a : (ZMod p)ˣ, if 2 * (a : ZMod p).val < p then f a else 1
  have hq2one : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq.pos
  have hfactor (a : (ZMod p)ˣ) :
      f a ^ liftCoefficient p q a = f a ^ (T.coeff ((σ p K a)⁻¹)) *
        (if 2 * (a : ZMod p).val < p then f a else 1) ^ (q ^ 2) := by
    dsimp only [T]
    rw [testTheta_coefficient p K hp2]
    unfold liftCoefficient
    split_ifs with h
    · calc
        f a ^ (q ^ 2 - 1) = f a ^ ((q ^ 2 : ℤ) - 1) := by
          rw [← zpow_natCast, Nat.cast_sub hq2one, Nat.cast_one, Nat.cast_pow]
        _ = f a ^ (-1 : ℤ) * f a ^ (q ^ 2) := by
          rw [zpow_sub, zpow_one, zpow_neg_one, ← zpow_natCast]
          push_cast
          simp only [mul_comm]
    · simp only [pow_one, zpow_one, one_pow, mul_one]
  have hlift : (∏ a : (ZMod p)ˣ, f a ^ liftCoefficient p q a) = ((b / w) * D ^ q) ^ q := by
    calc
      (∏ a : (ZMod p)ˣ, f a ^ liftCoefficient p q a) =
          (∏ a : (ZMod p)ˣ, f a ^ (T.coeff ((σ p K a)⁻¹))) * D ^ (q ^ 2) := by
        simp only [D, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl (fun a _ => hfactor a)
      _ = (b / w) ^ q * (D ^ q) ^ q := by
        rw [hprod, hub, ← pow_mul, pow_two]
      _ = ((b / w) * D ^ q) ^ q := (mul_pow _ _ _).symm
  refine ⟨(((b / w) * D ^ q : Kˣ) : K), ?_⟩
  have hcoelift : (((∏ a : (ZMod p)ˣ, f a ^ liftCoefficient p q a) : Kˣ) : K) =
      (liftProduct p K q x : K) := by
    change (Units.coeHom K) (∏ a : (ZMod p)ˣ, f a ^ liftCoefficient p q a) =
      (algebraMap (𝓞 K) K) (∏ a : (ZMod p)ˣ,
        (1 - (x : 𝓞 K) * inverseConjugate p K a) ^ liftCoefficient p q a)
    rw [map_prod, map_prod]
    apply Finset.prod_congr rfl
    intro a _
    rw [map_pow, map_pow]
    exact congrArg (fun z : K => z ^ liftCoefficient p q a) (hf a)
  rw [← hcoelift, hlift, Units.val_pow_eq_pow_val]

end Catalan.A1e
end
end


-- Catalan.Wieferich.Basis
section
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Module
namespace Catalan.A1e
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

private lemma inverseConjugate_eq_power (a : (ZMod p)ˣ) :
    inverseConjugate p K a = (zetaInteger p K) ^ (((-a⁻¹ : (ZMod p)ˣ) : ZMod p).val) := by
  have hinv : σ p K (a⁻¹) = (σ p K a)⁻¹ :=
    (IsCyclotomicExtension.Rat.galEquivZMod p K).symm.map_inv a
  apply RingOfIntegers.ext
  change (σ p K a)⁻¹ ((ζ p K) ^ (p - 1)) =
    (ζ p K) ^ (((-a⁻¹ : (ZMod p)ˣ) : ZMod p).val)
  rw [map_pow, ← hinv, σ_apply_ζ, ← pow_mul]
  apply pow_eq_pow_of_modEq _ (ζ_spec p K).pow_eq_one
  apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
    Nat.cast_sub (Fact.out : p.Prime).one_le, ZMod.natCast_self, Nat.cast_one]
  simp only [zero_sub, mul_neg_one, Units.val_neg]

lemma inverseConjugates_basis :
    ∃ B : Basis (ZMod p)ˣ ℤ (𝓞 K),
      ∀ a, B a = inverseConjugate p K a := by
  classical
  let pb := (ζ_spec p K).integralPowerBasis
  have hdim : pb.dim = p - 1 := by
    rw [IsPrimitiveRoot.integralPowerBasis_dim, Nat.totient_prime (Fact.out : p.Prime)]
  have hgen : pb.gen = zetaInteger p K :=
    IsPrimitiveRoot.integralPowerBasis_gen (ζ_spec p K)
  let j : (ZMod p)ˣ → ℕ := fun a => (((-a⁻¹ : (ZMod p)ˣ) : ZMod p).val)
  have hjpos (a : (ZMod p)ˣ) : 0 < j a := ZMod.val_pos.mpr (Units.ne_zero _)
  have hjlt (a : (ZMod p)ˣ) : j a < p := ZMod.val_lt _
  let idx : (ZMod p)ˣ → Fin pb.dim := fun a =>
    ⟨j a - 1, by rw [hdim]; have := hjpos a; have := hjlt a; omega⟩
  have hinj : Function.Injective idx := by
    intro a b h
    have hh := congrArg Fin.val h
    change j a - 1 = j b - 1 at hh
    have hval : j a = j b := by have := hjpos a; have := hjpos b; omega
    have hu : (-a⁻¹ : (ZMod p)ˣ) = -b⁻¹ := Units.ext (ZMod.val_injective p hval)
    exact inv_injective (neg_injective hu)
  have hcard : Fintype.card (ZMod p)ˣ = Fintype.card (Fin pb.dim) := by
    rw [ZMod.card_units, Fintype.card_fin, hdim]
  let e : (ZMod p)ˣ ≃ Fin pb.dim :=
    Equiv.ofBijective idx ((Fintype.bijective_iff_injective_and_card idx).mpr ⟨hinj, hcard⟩)
  have hzunit : IsUnit (zetaInteger p K) :=
    (ζ_spec p K).toInteger_isPrimitiveRoot.isUnit (Fact.out : p.Prime).ne_zero
  let u : (𝓞 K)ˣ := hzunit.unit
  have hu : (u : 𝓞 K) = zetaInteger p K := hzunit.unit_spec
  refine ⟨(pb.basis.map (u.mulLeftLinearEquiv ℤ (𝓞 K))).reindex e.symm, ?_⟩
  intro a
  rw [Basis.reindex_apply, Basis.map_apply, Units.mulLeftLinearEquiv_apply,
    pb.basis_eq_pow]
  change (u : 𝓞 K) * pb.gen ^ (j a - 1) = inverseConjugate p K a
  rw [hu, hgen, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (hjpos a).ne')]
  exact (inverseConjugate_eq_power p K a).symm

lemma inverseConjugates_dvd_coeff (n : ℤ) (c : (ZMod p)ˣ → ℤ)
    (hd : (n : 𝓞 K) ∣
      ∑ a : (ZMod p)ˣ, (c a : 𝓞 K) * inverseConjugate p K a) :
    ∀ a, n ∣ c a := by
  classical
  obtain ⟨B, hB⟩ := inverseConjugates_basis p K
  obtain ⟨d, hd⟩ := hd
  have he : (∑ a : (ZMod p)ˣ, c a • B a) = n • d := by
    simpa only [hB, zsmul_eq_mul] using hd
  intro a
  refine ⟨B.repr d a, ?_⟩
  have hcoord := congrArg (fun t : 𝓞 K => B.repr t a) he
  simpa only [B.repr_sum_self, map_smul, Finsupp.smul_apply, smul_eq_mul] using hcoord

end Catalan.A1e
end
end


-- Catalan.Wieferich.Obstruction
section
noncomputable section
open NumberField
open scoped BigOperators
namespace Catalan.A1e
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma liftProduct_expansion (q : ℕ) (x : ℤ) :
    ∃ r : 𝓞 K, liftProduct p K q x =
      1 - (x : 𝓞 K) * liftLinear p K q + (x : 𝓞 K) ^ 2 * r := by
  simpa only [liftProduct, liftLinear] using
    (prod_one_sub_remainder (Finset.univ : Finset (ZMod p)ˣ)
      (x : 𝓞 K) (inverseConjugate p K) (liftCoefficient p q))

lemma liftProduct_mod_q (q : ℕ) (x : ℤ) (hx : (q : ℤ) ∣ x) :
    (q : 𝓞 K) ∣ liftProduct p K q x - 1 := by
  obtain ⟨t, ht⟩ := hx
  have ht' : (x : 𝓞 K) = (q : 𝓞 K) * (t : 𝓞 K) := by
    exact_mod_cast ht
  obtain ⟨r, hr⟩ := liftProduct_expansion p K q x
  refine ⟨-(t : 𝓞 K) * liftLinear p K q +
    (q : 𝓞 K) * (t : 𝓞 K) ^ 2 * r, ?_⟩
  rw [hr, ht']
  ring

lemma liftProduct_obstruction
    (q : ℕ) (hq : q.Prime) (hpq : p ≠ q)
    (x : ℤ) (hx : (q : ℤ) ∣ x)
    (hpow : ∃ b : K, b ^ q = (liftProduct p K q x : K)) :
    (q : 𝓞 K) ^ 2 ∣ (x : 𝓞 K) * liftLinear p K q := by
  obtain ⟨b, hb⟩ := hpow
  obtain ⟨B, hB⟩ := integral_qth_root q hq.pos (liftProduct p K q x) b hb
  obtain ⟨F, hF⟩ := cyclotomic_frobenius_lift p K q hq hpq
  have hd : (q : 𝓞 K) ∣ B ^ q - 1 := by
    rw [hB]
    exact liftProduct_mod_q p K q x hx
  have hd2 := primary_of_frobenius_lift q F hF B hd
  rw [hB] at hd2
  obtain ⟨s, hs⟩ := hd2
  obtain ⟨r, hr⟩ := liftProduct_expansion p K q x
  obtain ⟨t, ht⟩ := hx
  have ht' : (x : 𝓞 K) = (q : 𝓞 K) * (t : 𝓞 K) := by
    exact_mod_cast ht
  refine ⟨(t : 𝓞 K) ^ 2 * r - s, ?_⟩
  rw [hr, ht'] at hs
  rw [ht']
  linear_combination -hs

lemma liftCoefficient_one (q : ℕ) (hp2 : p ≠ 2) :
    liftCoefficient p q 1 = q ^ 2 - 1 := by
  have hp3 : 2 < p := by
    have hp := (Fact.out : p.Prime).two_le
    omega
  have hv : (1 : ZMod p).val = 1 :=
    ZMod.val_one'' (Fact.out : p.Prime).ne_one
  simp only [liftCoefficient, Units.val_one, hv, mul_one, if_pos hp3]

lemma square_dvd_x_from_obstruction
    (q : ℕ) (hq : q.Prime) (hp2 : p ≠ 2) (x : ℤ)
    (hd : (q : 𝓞 K) ^ 2 ∣ (x : 𝓞 K) * liftLinear p K q) :
    (q : ℤ) ^ 2 ∣ x := by
  have hcoeff : ∀ a : (ZMod p)ˣ,
      (q : ℤ) ^ 2 ∣ x * (liftCoefficient p q a : ℤ) := by
    apply inverseConjugates_dvd_coeff p K ((q : ℤ) ^ 2)
      (fun a => x * (liftCoefficient p q a : ℤ))
    simpa only [liftLinear, Int.cast_pow, Int.cast_natCast,
      Int.cast_mul, Finset.mul_sum, mul_assoc] using hd
  have hone := hcoeff 1
  rw [liftCoefficient_one p q hp2] at hone
  have hq1 : 1 ≤ q ^ 2 := by
    have hq0 := hq.two_le
    nlinarith
  have hcast : ((q ^ 2 - 1 : ℕ) : ℤ) = (q : ℤ) ^ 2 - 1 := by
    rw [Nat.cast_sub hq1, Nat.cast_pow, Nat.cast_one]
  rw [hcast] at hone
  obtain ⟨s, hs⟩ := hone
  refine ⟨x - s, ?_⟩
  linear_combination -hs

end Catalan.A1e
end
end


-- Catalan.Wieferich.DoubleWieferich
section
noncomputable section
open NumberField
namespace Catalan
namespace A1e
section Cyclotomic
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

include K in

lemma super_cassels_in_field
    (q : ℕ) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) : (q : ℤ) ^ 2 ∣ x := by
  have hp := (Fact.out : p.Prime)
  have hqx := cassels_q_dvd_x p q hp hq hp2 hq2 x y hx hy h
  have hpow := minus_stick_qth p K q hq hp2 hq2 hpq x y hx hy h
    (ΘS p K 2) (theta_two_mem p K)
  change ∃ b : Kˣ,
    upow p K (xmζ p K x hp2) (testTheta p K) = b ^ q at hpow
  have hLift := liftProduct_qth p K q hq hp2 hq2 hpq x hpow
  have hobs := liftProduct_obstruction p K q hq hpq x hqx hLift
  exact square_dvd_x_from_obstruction p K q hq hp2 x hobs

end Cyclotomic

lemma super_cassels (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) : (q : ℤ) ^ 2 ∣ x := by
  have instPrime : Fact p.Prime := ⟨hp⟩
  have instNeZero : NeZero p := ⟨hp.ne_zero⟩
  have instCyclo : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have hpq := solution_primes_ne p q hp hq hp2 hq2 x y hx hy h
  exact super_cassels_in_field p (CyclotomicField p ℚ)
    q hq hp2 hq2 hpq x y hx hy h

lemma one_sided_wieferich (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) :
    p ^ (q - 1) ≡ 1 [MOD q ^ 2] := by
  have hpq := solution_primes_ne p q hp hq hp2 hq2 x y hx hy h
  have hsq := super_cassels p q hp hq hp2 hq2 x y hx hy h
  obtain ⟨a, b, u, v, ha, hb, hu, hv, hfac, hrest⟩ :=
    cassels_factorization p q hp hq hp2 hq2 x y hx hy h
  exact wieferich_of_factorization p q hp hq hq2 hpq x a hsq hfac

end A1e

theorem double_wieferich (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) :
    q ^ (p - 1) ≡ 1 [MOD p ^ 2] ∧ p ^ (q - 1) ≡ 1 [MOD q ^ 2] := by
  have hs := A1e.symmetry p q (hp.odd_of_ne_two hp2)
    (hq.odd_of_ne_two hq2) x y h
  constructor
  · exact A1e.one_sided_wieferich q p hq hp hq2 hp2
      (-y) (-x) (neg_ne_zero.mpr hy) (neg_ne_zero.mpr hx) hs
  · exact A1e.one_sided_wieferich p q hp hq hp2 hq2 x y hx hy h

end Catalan
end
end


-- Catalan.CaseTwo.Assembly
section
namespace Catalan

private lemma case_two_left (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) : ¬ (q ≡ 1 [MOD p]) := by
  by_cases hp3 : p = 3
  · subst p
    exact (nagell_p_three q hq hq2 x y hx hy h).elim
  obtain ⟨hw1, hw2⟩ := double_wieferich p q hp hq hp2 hq2 x y hx hy h
  by_cases hp5 : p = 5
  · have hb := q_lt_144_of_p_five p q hp hq hp2 hq2 hp5 x y hx hy h
    subst p
    exact CaseTwo.not_modEq_one_of_five_weak_bound q hq hb
      (by simpa using hw1) (by simpa using hw2)
  by_cases hp7 : p = 7
  · have hb := q_lt_180_of_p_seven p q hp hq hp2 hq2 hp7 x y hx hy h
    subst p
    exact CaseTwo.not_modEq_one_of_seven_weak_bound q hq hb (by simpa using hw1)
  have hp11 : 11 ≤ p := by
    by_contra! hlt
    interval_cases p <;> norm_num at *
  exact CaseTwo.not_modEq_one_of_large_weak_bound p q hp hq (by omega)
    (q_lt_four_sq p q hp hq hp2 hq2 hp11 x y hx hy h) hw1

theorem solution_symm (p q : ℕ) (hp : Odd p) (hq : Odd q) (x y : ℤ) (h : x ^ p = y ^ q + 1) :
    (-y) ^ q = (-x) ^ p + 1 := by
  exact cassels_solution_symm p q hp hq x y h

theorem case_two (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ p = y ^ q + 1) :
    ¬ (q ≡ 1 [MOD p]) ∧ ¬ (p ≡ 1 [MOD q]) := by
  refine ⟨case_two_left p q hp hq hp2 hq2 x y hx hy h, ?_⟩
  exact case_two_left q p hq hp hq2 hp2 (-y) (-x)
    (neg_ne_zero.mpr hy) (neg_ne_zero.mpr hx)
    (solution_symm p q (hp.odd_of_ne_two hp2) (hq.odd_of_ne_two hq2) x y h)

end Catalan
end


-- Catalan.CaseOne.GaloisRing
section
open NumberField
noncomputable section
namespace Catalan.UnitModule
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

abbrev cyclotomicGalCommGroup : CommGroup (G p K) := by
  let instNeZeroP : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact { (inferInstance : Group (G p K)) with
    mul_comm := fun σ τ => (IsCyclotomicExtension.Rat.galEquivZMod p K).injective
      (by rw [map_mul, map_mul, mul_comm]) }

lemma cyclotomicGal_card : Nat.card (G p K) = p - 1 := by
  let instNeZeroP : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [Nat.card_congr (IsCyclotomicExtension.Rat.galEquivZMod p K).toEquiv,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]

lemma not_dvd_gal_card_of_solution (q : ℕ) [Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) : ¬ q ∣ Nat.card (G p K) := by
  rw [cyclotomicGal_card]
  intro hd
  exact (case_two p q Fact.out Fact.out hp2 hq2 x y hx hy h).2
    ((Nat.modEq_iff_dvd' (Fact.out : p.Prime).one_le).mpr hd).symm

omit [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K] in
lemma unitPower_semisimple (q : ℕ) [Fact q.Prime] (hcard : ¬ q ∣ Nat.card (G p K)) :
    IsSemisimpleModule (MonoidAlgebra (ZMod q) (G p K)) (UnitPowerModule p K q) := by
  have hc : (Nat.card (G p K) : ZMod q) ≠ 0 := by
    intro hz
    exact hcard ((ZMod.natCast_eq_zero_iff (Nat.card (G p K)) q).mp hz)
  let instCard : NeZero (Nat.card (G p K) : ZMod q) := ⟨hc⟩
  infer_instance

end Catalan.UnitModule
end
end


-- Catalan.Runge.Growth
section
open scoped BigOperators
noncomputable section
namespace Catalan.Runge

lemma cassels_growth (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hq7 : 7 ≤ q) (hqp : q < p) (x y : ℤ)
    (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ p = y ^ q + 1) :
    (q : ℝ) ^ (p - 1) < (|x| : ℝ) := by
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have hqx : (q : ℤ) ∣ x :=
    cassels_easy_q_dvd_x p q hp hq hp2 hq2 hqp x y hx hy h
  have hlarge := cassels_lower_bound p q hp hq hp2 hq2 hqp x y hx hy h hqx
  have hqpos : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hstrict : (q : ℤ) ^ (p - 1) < |x| :=
    (lt_add_of_pos_right ((q : ℤ) ^ (p - 1)) hqpos).trans_le hlarge
  exact_mod_cast hstrict

end Catalan.Runge
end
end


-- GaloisCohomology.Cyclic.IntegralRepUniverse
section
abbrev IntegralRepGroupType := Type 0
end


-- Catalan.Classical.Euler.Defs
section
namespace Catalan.Euler

def pellX (n : ℕ) : ℕ := Pell.xn (by decide : 1 < 2) n

def pellY (n : ℕ) : ℕ := Pell.yn (by decide : 1 < 2) n

end Catalan.Euler
end

