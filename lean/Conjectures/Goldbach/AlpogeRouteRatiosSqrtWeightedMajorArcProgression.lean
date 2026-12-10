import Mathlib

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Conjectures.Goldbach.AlpogeRouteRatiosSqrtWeightedMajorArcProgression_aux

private noncomputable def e (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

private lemma e_nat_mul_add (k : ℕ) (x : ℝ) : e ((k : ℝ) + x) = e x := by
  rw [e_add]
  have hk : e (k : ℝ) = 1 := by
    unfold e
    rw [show (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
        (k : ℕ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    rw [Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [hk, one_mul]

private lemma e_div_mul_nat (a q n : ℕ) (hq : 0 < q) :
    e ((a : ℝ) / (q : ℝ) * (n : ℝ)) =
      e ((a : ℝ) * ((n % q : ℕ) : ℝ) / (q : ℝ)) := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hdiv : (n : ℝ) = (q : ℝ) * ((n / q : ℕ) : ℝ) + ((n % q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod n q).symm
  have harg : (a : ℝ) / (q : ℝ) * (n : ℝ) =
      ((a * (n / q) : ℕ) : ℝ) + (a : ℝ) * ((n % q : ℕ) : ℝ) / (q : ℝ) := by
    rw [hdiv]
    push_cast
    field_simp [hqR]
  rw [harg, e_nat_mul_add]

private lemma norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hcos : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
      have h2 := Real.cos_two_mul' (θ / 2)
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      have h2t : 2 * (θ / 2) = θ := by ring
      rw [h2t] at h2
      linarith
    have hsc0 := Real.sin_sq_add_cos_sq θ
    have hval : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
        (2 * |Real.sin (θ / 2)|) ^ 2 := by
      have h1 : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
          2 - 2 * Real.cos θ := by nlinarith
      rw [h1, hcos, mul_pow, sq_abs]
      ring
    rw [hval]
    have hsin : 2 * |Real.sin (θ / 2)| ≤ |θ| := by
      have h : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
      linarith
    exact pow_le_pow_left₀ (by positivity) hsin 2
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]

private lemma norm_e_sub_e_le (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  have hfact : e x - e y = e y * (e (x - y) - 1) := by
    rw [mul_sub, mul_one, ← e_add, add_sub_cancel]
  rw [hfact, norm_mul, norm_e, one_mul]
  unfold e
  calc
    ‖Complex.exp (((2 * Real.pi * (x - y) : ℝ) : ℂ) * Complex.I) - 1‖
        ≤ |2 * Real.pi * (x - y)| := norm_exp_ofReal_mul_I_sub_one_le _
    _ = 2 * Real.pi * |x - y| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]

private lemma sum_primitiveRoots (n : ℕ) :
    (∑ z ∈ primitiveRoots n ℂ, z) = (ArithmeticFunction.moebius n : ℂ) := by
  classical
  let F : ArithmeticFunction ℂ := ⟨fun k => ∑ z ∈ primitiveRoots k ℂ, z, by simp⟩
  have hF : F * (ζ : ArithmeticFunction ℂ) = 1 := by
    ext k
    by_cases hk : k = 0
    · subst k
      simp
    have : NeZero k := ⟨hk⟩
    have hk' : 0 < k := Nat.pos_of_ne_zero hk
    let z := Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))
    have hz : IsPrimitiveRoot z k := Complex.isPrimitiveRoot_exp k hk
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    change (∑ i ∈ k.divisors, ∑ t ∈ primitiveRoots i ℂ, t) = _
    rw [← Finset.sum_biUnion (fun i _ j _ hij => IsPrimitiveRoot.disjoint hij),
      ← IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
    have hall : (∑ j ∈ Finset.range k, z ^ j) = ∑ t ∈ Polynomial.nthRootsFinset k (1 : ℂ), t := by
      apply Finset.sum_bij (fun j _ => z ^ j)
      · intro j _
        apply (Polynomial.mem_nthRootsFinset hk' _).mpr
        rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
      · intro i hi j hj eq
        exact hz.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) eq
      · intro x hx
        obtain ⟨j, hj, he⟩ := hz.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset hk' _).mp hx)
        exact ⟨j, Finset.mem_range.mpr hj, he⟩
      · intros
        rfl
    rw [← hall]
    by_cases h1 : k = 1
    · subst k
      simp
    · rw [hz.geom_sum_eq_zero (by omega)]
      simp [h1]
  have hμ : F = (μ : ArithmeticFunction ℂ) := by
    calc
      F = (F * (ζ : ArithmeticFunction ℂ)) * (μ : ArithmeticFunction ℂ) := by
        rw [mul_assoc, ArithmeticFunction.coe_zeta_mul_coe_moebius, mul_one]
      _ = (μ : ArithmeticFunction ℂ) := by rw [hF, one_mul]
  exact congrArg (fun f : ArithmeticFunction ℂ => f n) hμ

private lemma ramanujan_coprime (q a : ℕ) (hq : 0 < q) (ha : a.Coprime q) :
    (∑ r ∈ (Finset.range q).filter (fun r => r.Coprime q),
      e ((a : ℝ) * (r : ℝ) / (q : ℝ))) = (ArithmeticFunction.moebius q : ℂ) := by
  classical
  have : NeZero q := ⟨hq.ne'⟩
  let θ : ℂ := 2 * Real.pi * Complex.I * ((a : ℂ) / (q : ℂ))
  have hz : IsPrimitiveRoot (Complex.exp θ) q :=
    Complex.isPrimitiveRoot_exp_of_coprime a q hq.ne' ha
  rw [← sum_primitiveRoots q]
  apply Finset.sum_bij (fun r _ => Complex.exp θ ^ r)
  · intro r hr
    exact (mem_primitiveRoots hq).mpr (hz.pow_of_coprime r (Finset.mem_filter.mp hr).2)
  · intro r₁ hr₁ r₂ hr₂
    exact hz.pow_inj
      (Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1)
  · intro x hx
    obtain ⟨r, hr, hc, he⟩ := hz.isPrimitiveRoot_iff.mp ((mem_primitiveRoots hq).mp hx)
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hc⟩, he⟩
  · intro r _
    unfold e
    rw [← Complex.exp_nat_mul]
    congr 1
    dsimp [θ]
    push_cast
    ring

private noncomputable def phi (X : ℕ) (b t : ℝ) : ℂ :=
  (Real.sqrt (t / (X : ℝ)) : ℂ) * e (b * t)

private lemma continuous_phi (X : ℕ) (b : ℝ) : Continuous (phi X b) := by
  unfold phi e
  fun_prop

private lemma norm_phi_le (X : ℕ) (b t : ℝ) (hX : 1 ≤ X) (ht : t ≤ 2 * (X : ℝ)) :
    ‖phi X b t‖ ≤ Real.sqrt 2 := by
  unfold phi
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_e, mul_one]
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  apply Real.sqrt_le_sqrt
  exact (div_le_iff₀ hXpos).mpr ht

private lemma norm_phi_sub_le (X : ℕ) (b s t : ℝ) (hX : 1 ≤ X)
    (hst : s ≤ t) (ht : t ≤ 2 * (X : ℝ)) (hd : t - s ≤ 1) :
    ‖phi X b t - phi X b s‖ ≤
      (Real.sqrt (t / (X : ℝ)) - Real.sqrt (s / (X : ℝ))) +
        2 * Real.pi * Real.sqrt 2 * |b| := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hsplit : phi X b t - phi X b s =
      (((Real.sqrt (t / (X : ℝ)) - Real.sqrt (s / (X : ℝ)) : ℝ) : ℂ) * e (b * t)) +
        ((Real.sqrt (s / (X : ℝ)) : ℂ) * (e (b * t) - e (b * s))) := by
    unfold phi
    push_cast
    ring
  rw [hsplit]
  have hsqrt_le : Real.sqrt (s / (X : ℝ)) ≤ Real.sqrt (t / (X : ℝ)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hst hXpos.le)
  have hsqrt_s : Real.sqrt (s / (X : ℝ)) ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt ((div_le_iff₀ hXpos).mpr (hst.trans ht))
  have h1 : ‖(((Real.sqrt (t / (X : ℝ)) - Real.sqrt (s / (X : ℝ)) : ℝ) : ℂ) * e (b * t))‖ =
      Real.sqrt (t / (X : ℝ)) - Real.sqrt (s / (X : ℝ)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hsqrt_le), norm_e, mul_one]
  have h2 : ‖((Real.sqrt (s / (X : ℝ)) : ℂ) * (e (b * t) - e (b * s)))‖ ≤
      2 * Real.pi * Real.sqrt 2 * |b| := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have he : ‖e (b * t) - e (b * s)‖ ≤ 2 * Real.pi * |b| := by
      calc
        ‖e (b * t) - e (b * s)‖ ≤ 2 * Real.pi * |b * t - b * s| := norm_e_sub_e_le _ _
        _ = 2 * Real.pi * (|b| * (t - s)) := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hst)]
        _ ≤ 2 * Real.pi * (|b| * 1) := by
          gcongr
        _ = 2 * Real.pi * |b| := by ring
    calc
      Real.sqrt (s / (X : ℝ)) * ‖e (b * t) - e (b * s)‖
          ≤ Real.sqrt 2 * (2 * Real.pi * |b|) :=
            mul_le_mul hsqrt_s he (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = 2 * Real.pi * Real.sqrt 2 * |b| := by ring
  exact (norm_add_le _ _).trans (by linarith)

private lemma sum_norm_phi_diff_le (X : ℕ) (b : ℝ) (hX : 1 ≤ X) :
    ∑ k ∈ Finset.range (2 * X), ‖phi X b ((k + 1 : ℕ) : ℝ) - phi X b (k : ℝ)‖ ≤
      Real.sqrt 2 + 4 * Real.pi * Real.sqrt 2 * (X : ℝ) * |b| := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  calc
    ∑ k ∈ Finset.range (2 * X), ‖phi X b ((k + 1 : ℕ) : ℝ) - phi X b (k : ℝ)‖
        ≤ ∑ k ∈ Finset.range (2 * X),
            ((Real.sqrt (((k + 1 : ℕ) : ℝ) / (X : ℝ)) - Real.sqrt ((k : ℝ) / (X : ℝ))) +
              2 * Real.pi * Real.sqrt 2 * |b|) := by
          apply Finset.sum_le_sum
          intro k hk
          have hklt : k < 2 * X := Finset.mem_range.mp hk
          exact norm_phi_sub_le X b (k : ℝ) ((k + 1 : ℕ) : ℝ) hX
            (by push_cast; linarith) (by exact_mod_cast hklt) (by push_cast; linarith)
    _ = (∑ k ∈ Finset.range (2 * X),
            (Real.sqrt (((k + 1 : ℕ) : ℝ) / (X : ℝ)) - Real.sqrt ((k : ℝ) / (X : ℝ)))) +
          ∑ _k ∈ Finset.range (2 * X), (2 * Real.pi * Real.sqrt 2 * |b|) := by
          rw [Finset.sum_add_distrib]
    _ = Real.sqrt 2 + 4 * Real.pi * Real.sqrt 2 * (X : ℝ) * |b| := by
          rw [Finset.sum_range_sub (fun k : ℕ => Real.sqrt ((k : ℝ) / (X : ℝ))) (2 * X)]
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_zero, zero_div,
            Real.sqrt_zero, sub_zero, Nat.cast_mul, Nat.cast_ofNat]
          rw [mul_div_cancel_right₀ (2 : ℝ) hXpos.ne']
          ring

private lemma integral_phi_eq_V (X : ℕ) (b : ℝ) (hX : 1 ≤ X) :
    (∫ t in (0 : ℝ)..((2 * X : ℕ) : ℝ), phi X b t) =
      (X : ℂ) * ∫ u in (0 : ℝ)..2, (Real.sqrt u : ℂ) * e (((X : ℝ) * b) * u) := by
  have hXne : (X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcomp := intervalIntegral.integral_comp_mul_left (fun t => phi X b t)
    (a := (0 : ℝ)) (b := (2 : ℝ)) (c := (X : ℝ)) hXne
  have hlhs : (∫ u in (0 : ℝ)..2, phi X b ((X : ℝ) * u)) =
      ∫ u in (0 : ℝ)..2, (Real.sqrt u : ℂ) * e (((X : ℝ) * b) * u) := by
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only [phi]
    rw [mul_div_cancel_left₀ u hXne]
    congr 2
    ring
  rw [hlhs] at hcomp
  have hrhs : (X : ℝ) * 2 = ((2 * X : ℕ) : ℝ) := by push_cast; ring
  rw [mul_zero, hrhs, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast] at hcomp
  have hXc : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    (∫ t in (0 : ℝ)..((2 * X : ℕ) : ℝ), phi X b t)
        = (X : ℂ) * ((X : ℂ)⁻¹ * ∫ t in (0 : ℝ)..((2 * X : ℕ) : ℝ), phi X b t) := by
          field_simp [hXc]
    _ = (X : ℂ) * ∫ u in (0 : ℝ)..2, (Real.sqrt u : ℂ) * e (((X : ℝ) * b) * u) := by
          rw [← hcomp]

private lemma integral_phi_split (X : ℕ) (b : ℝ) :
    (∫ t in (0 : ℝ)..((2 * X : ℕ) : ℝ), phi X b t) =
      ∑ k ∈ Finset.range (2 * X), ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), phi X b t := by
  have haux : ∀ N : ℕ, (∫ t in (0 : ℝ)..(N : ℝ), phi X b t) =
      ∑ k ∈ Finset.range N, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), phi X b t := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih]
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_phi X b).intervalIntegrable 0 (N : ℝ))
        ((continuous_phi X b).intervalIntegrable (N : ℝ) ((N + 1 : ℕ) : ℝ))).symm
  exact haux (2 * X)

private lemma norm_sum_phi_sub_integral_le (X : ℕ) (b : ℝ) (hX : 1 ≤ X) :
    ‖(∑ k ∈ Finset.range (2 * X), phi X b ((k + 1 : ℕ) : ℝ)) -
        ∫ t in (0 : ℝ)..((2 * X : ℕ) : ℝ), phi X b t‖ ≤
      Real.sqrt 2 + 4 * Real.pi * Real.sqrt 2 * (X : ℝ) * |b| := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  rw [integral_phi_split, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range (2 * X),
      ‖phi X b ((k + 1 : ℕ) : ℝ) - ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), phi X b t‖ ≤
        (Real.sqrt (((k + 1 : ℕ) : ℝ) / (X : ℝ)) - Real.sqrt ((k : ℝ) / (X : ℝ))) +
          2 * Real.pi * Real.sqrt 2 * |b| := by
    intro k hk
    have hklt : k < 2 * X := Finset.mem_range.mp hk
    have hconst : phi X b ((k + 1 : ℕ) : ℝ) =
        ∫ _t in (k : ℝ)..((k + 1 : ℕ) : ℝ), phi X b ((k + 1 : ℕ) : ℝ) := by
      rw [intervalIntegral.integral_const]
      have h1 : (((k + 1 : ℕ) : ℝ) - (k : ℝ)) = 1 := by push_cast; ring
      rw [h1, one_smul]
    rw [hconst, ← intervalIntegral.integral_sub
      (intervalIntegrable_const)
      ((continuous_phi X b).intervalIntegrable (k : ℝ) ((k + 1 : ℕ) : ℝ))]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (k : ℝ)) (b := ((k + 1 : ℕ) : ℝ))
      (f := fun t => phi X b ((k + 1 : ℕ) : ℝ) - phi X b t)
      (C := (Real.sqrt (((k + 1 : ℕ) : ℝ) / (X : ℝ)) - Real.sqrt ((k : ℝ) / (X : ℝ))) +
        2 * Real.pi * Real.sqrt 2 * |b|)
      (by
        intro t ht
        have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        rw [Set.uIoc_of_le hle] at ht
        have hkt : (k : ℝ) ≤ t := le_of_lt ht.1
        have htk1 : t ≤ ((k + 1 : ℕ) : ℝ) := ht.2
        have h1 := norm_phi_sub_le X b t ((k + 1 : ℕ) : ℝ) hX
          htk1 (by exact_mod_cast hklt) (by push_cast at hkt ⊢; linarith)
        have hsqrt : Real.sqrt ((k : ℝ) / (X : ℝ)) ≤ Real.sqrt (t / (X : ℝ)) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hkt hXpos.le)
        linarith)
    have hlen : |((k + 1 : ℕ) : ℝ) - (k : ℝ)| = 1 := by
      have : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
      rw [this, abs_one]
    rw [hlen, mul_one] at hbd
    exact hbd
  calc
    ‖∑ k ∈ Finset.range (2 * X),
        (phi X b ((k + 1 : ℕ) : ℝ) - ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), phi X b t)‖
        ≤ ∑ k ∈ Finset.range (2 * X),
            ‖phi X b ((k + 1 : ℕ) : ℝ) - ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), phi X b t‖ :=
          norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (2 * X),
          ((Real.sqrt (((k + 1 : ℕ) : ℝ) / (X : ℝ)) - Real.sqrt ((k : ℝ) / (X : ℝ))) +
            2 * Real.pi * Real.sqrt 2 * |b|) := Finset.sum_le_sum hterm
    _ = (∑ k ∈ Finset.range (2 * X),
            (Real.sqrt (((k + 1 : ℕ) : ℝ) / (X : ℝ)) - Real.sqrt ((k : ℝ) / (X : ℝ)))) +
          ∑ _k ∈ Finset.range (2 * X), (2 * Real.pi * Real.sqrt 2 * |b|) := by
          rw [Finset.sum_add_distrib]
    _ = Real.sqrt 2 + 4 * Real.pi * Real.sqrt 2 * (X : ℝ) * |b| := by
          rw [Finset.sum_range_sub (fun k : ℕ => Real.sqrt ((k : ℝ) / (X : ℝ))) (2 * X)]
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_zero, zero_div,
            Real.sqrt_zero, sub_zero, Nat.cast_mul, Nat.cast_ofNat]
          rw [mul_div_cancel_right₀ (2 : ℝ) hXpos.ne']
          ring

private lemma abel_sum_zero (A f : ℕ → ℂ) (hA0 : A 0 = 0) (N : ℕ) :
    ∑ k ∈ Finset.range N, (A (k + 1) - A k) * f (k + 1) =
      A N * f N - ∑ k ∈ Finset.range N, A k * (f (k + 1) - f k) := by
  induction N with
  | zero => simp [hA0]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private lemma coprime_mod_iff (n q : ℕ) : (n % q).Coprime q ↔ n.Coprime q := by
  simp only [Nat.Coprime]
  rw [Nat.gcd_comm n q, Nat.gcd_rec q n]

private lemma sum_vonMangoldt_not_coprime_le (X q : ℕ) (hX : 1 ≤ X) (hq : 0 < q) :
    ∑ n ∈ (Finset.Icc 1 (2 * X)).filter (fun n => ¬ n.Coprime q),
      ArithmeticFunction.vonMangoldt n ≤ (q : ℝ) * Real.log (2 * (X : ℝ)) := by
  classical
  have h2Xpos : 0 < 2 * X := by omega
  have hlog2X_nonneg : 0 ≤ Real.log (2 * (X : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * X by omega))
  let S₀ := ((Finset.Icc 1 (2 * X)).filter (fun n => ¬ n.Coprime q)).filter IsPrimePow
  have hfilt : ∑ n ∈ (Finset.Icc 1 (2 * X)).filter (fun n => ¬ n.Coprime q),
      ArithmeticFunction.vonMangoldt n = ∑ n ∈ S₀, ArithmeticFunction.vonMangoldt n := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn1 hn
    simp only [Finset.mem_filter, not_and] at hn
    have hnotpp : ¬ IsPrimePow n := fun hpp => hn (Finset.mem_filter.mp hn1) hpp
    simp [ArithmeticFunction.vonMangoldt_apply, hnotpp]
  rw [hfilt]
  have hmaps : ∀ n ∈ S₀, n.minFac ∈ q.primeFactors := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hnotcop : ¬ n.Coprime q := (Finset.mem_filter.mp hn'.1).2
    have hpp : IsPrimePow n := hn'.2
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hmf : (p ^ k).minFac = p := by
      have hne1 : p ^ k ≠ 1 := (Nat.one_lt_pow hk.ne' hp.one_lt).ne'
      have hmfp : (p ^ k).minFac.Prime := Nat.minFac_prime hne1
      have hdvd : (p ^ k).minFac ∣ p := hmfp.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
      exact (Nat.prime_dvd_prime_iff_eq hmfp hp).mp hdvd
    rw [hmf]
    refine Nat.mem_primeFactors.mpr ⟨hp, ?_, hq.ne'⟩
    by_contra hndvd
    have hcop : p.Coprime q := hp.coprime_iff_not_dvd.mpr hndvd
    exact hnotcop (hcop.pow_left k)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ p ∈ q.primeFactors,
      ∑ n ∈ S₀.filter (fun n => n.minFac = p), ArithmeticFunction.vonMangoldt n ≤
        Real.log (2 * (X : ℝ)) := by
    intro p hpq
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpq
    have hconst : ∀ n ∈ S₀.filter (fun n => n.minFac = p),
        ArithmeticFunction.vonMangoldt n = Real.log (p : ℝ) := by
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hpp : IsPrimePow n := (Finset.mem_filter.mp hn'.1).2
      simp [ArithmeticFunction.vonMangoldt_apply, hpp, hn'.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard : (S₀.filter (fun n => n.minFac = p)).card ≤ Nat.log p (2 * X) := by
      have hle : (S₀.filter (fun n => n.minFac = p)).card ≤
          (Finset.Icc 1 (Nat.log p (2 * X))).card := by
        apply Finset.card_le_card_of_injOn (fun n => n.factorization p)
        · intro n hn
          have hn' := Finset.mem_filter.mp hn
          have hnIcc : n ∈ Finset.Icc 1 (2 * X) :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hn'.1).1).1
          have hpp : IsPrimePow n := (Finset.mem_filter.mp hn'.1).2
          obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
          have hrp : r = p := by
            have hne1 : r ^ k ≠ 1 := (Nat.one_lt_pow hk.ne' hr.one_lt).ne'
            have hmfp : (r ^ k).minFac.Prime := Nat.minFac_prime hne1
            have hdvd : (r ^ k).minFac ∣ r := hmfp.dvd_of_dvd_pow (Nat.minFac_dvd (r ^ k))
            exact ((Nat.prime_dvd_prime_iff_eq hmfp hr).mp hdvd).symm.trans hn'.2
          subst hrp
          have hfac : (r ^ k).factorization r = k := by
            rw [Nat.Prime.factorization_pow hr, Finsupp.single_eq_same]
          dsimp only
          rw [hfac, Finset.mem_coe, Finset.mem_Icc]
          exact ⟨hk, Nat.le_log_of_pow_le hr.one_lt (Finset.mem_Icc.mp hnIcc).2⟩
        · intro n₁ hn₁ n₂ hn₂ hfeq
          have get_pow : ∀ n ∈ S₀.filter (fun n => n.minFac = p),
              n = p ^ (n.factorization p) := by
            intro n hn
            have hn' := Finset.mem_filter.mp hn
            have hpp : IsPrimePow n := (Finset.mem_filter.mp hn'.1).2
            obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
            have hrp : r = p := by
              have hne1 : r ^ k ≠ 1 := (Nat.one_lt_pow hk.ne' hr.one_lt).ne'
              have hmfp : (r ^ k).minFac.Prime := Nat.minFac_prime hne1
              have hdvd : (r ^ k).minFac ∣ r := hmfp.dvd_of_dvd_pow (Nat.minFac_dvd (r ^ k))
              exact ((Nat.prime_dvd_prime_iff_eq hmfp hr).mp hdvd).symm.trans hn'.2
            subst hrp
            rw [Nat.Prime.factorization_pow hr, Finsupp.single_eq_same]
          dsimp only at hfeq
          rw [get_pow n₁ hn₁, get_pow n₂ hn₂, hfeq]
      simpa using hle
    have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    calc
      ((S₀.filter (fun n => n.minFac = p)).card : ℝ) * Real.log (p : ℝ)
          ≤ (Nat.log p (2 * X) : ℝ) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlogp_nonneg
      _ = Real.log ((p : ℝ) ^ Nat.log p (2 * X)) := (Real.log_pow (p : ℝ) _).symm
      _ ≤ Real.log (2 * (X : ℝ)) := by
            apply Real.log_le_log (pow_pos hppos _)
            exact_mod_cast Nat.pow_log_le_self p h2Xpos.ne'
  calc
    ∑ p ∈ q.primeFactors, ∑ n ∈ S₀.filter (fun n => n.minFac = p),
        ArithmeticFunction.vonMangoldt n
        ≤ ∑ _p ∈ q.primeFactors, Real.log (2 * (X : ℝ)) := Finset.sum_le_sum hfiber
    _ = (q.primeFactors.card : ℝ) * Real.log (2 * (X : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q : ℝ) * Real.log (2 * (X : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ hlog2X_nonneg
          have hsub : q.primeFactors ⊆ Finset.Icc 1 q := by
            intro p hp
            rw [Finset.mem_Icc]
            exact ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
              Nat.le_of_dvd hq (Nat.dvd_of_mem_primeFactors hp)⟩
          have hle : q.primeFactors.card ≤ q := by
            simpa using Finset.card_le_card hsub
          exact_mod_cast hle

private lemma psi_zero_eq_zero (q r : ℕ) :
    (∑ n ∈ (Finset.range (⌊(0 : ℝ)⌋₊ + 1)).filter (fun n => n % q = r % q),
      ArithmeticFunction.vonMangoldt n) = 0 := by
  simp only [Nat.floor_zero, zero_add, Finset.range_one, Finset.filter_singleton]
  split_ifs <;> simp

private lemma psi_nat_step (q r k : ℕ) :
    (∑ n ∈ (Finset.range (⌊((k + 1 : ℕ) : ℝ)⌋₊ + 1)).filter (fun n => n % q = r % q),
      ArithmeticFunction.vonMangoldt n) -
    (∑ n ∈ (Finset.range (⌊(k : ℝ)⌋₊ + 1)).filter (fun n => n % q = r % q),
      ArithmeticFunction.vonMangoldt n) =
      if (k + 1) % q = r % q then ArithmeticFunction.vonMangoldt (k + 1) else 0 := by
  simp only [Nat.floor_natCast]
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert]
    · ring
    · simp
  · ring

private lemma main_bound :
    ∀ C : ℝ, 1 ≤ C →
      (∀ (q a : ℕ), 0 < q → a.Coprime q → ∀ t : ℝ, 0 ≤ t →
        |(∑ n ∈ (Finset.range (⌊t⌋₊ + 1)).filter (fun n => n % q = a % q),
            ArithmeticFunction.vonMangoldt n) - t / (q.totient : ℝ)| ≤
          C * Real.sqrt (t + 1) * (Real.log (2 * (q : ℝ) * (t + 1))) ^ 2) →
      ∀ (X q a : ℕ), 1 ≤ X → 0 < q → a.Coprime q → ∀ b : ℝ,
        ‖(∑ n ∈ Finset.Icc 1 (2 * X),
            (Real.sqrt ((n : ℝ) / (X : ℝ)) : ℂ) *
              (ArithmeticFunction.vonMangoldt n : ℂ) *
              e (((a : ℝ) / (q : ℝ) + b) * (n : ℝ))) -
          (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) * (X : ℂ) *
            (∫ u : ℝ in (0 : ℝ)..2, (Real.sqrt u : ℂ) * e (((X : ℝ) * b) * u))‖ ≤
          100 * C * (q : ℝ) * (1 + (X : ℝ) * |b|) * Real.sqrt ((X : ℝ) + 1) *
            (Real.log (8 * (q : ℝ) * ((X : ℝ) + 1))) ^ 2 := by
  classical
  intro C hC hpsi X q a hX hq ha b
  let V := fun t : ℝ => ∫ u : ℝ in (0 : ℝ)..2, (Real.sqrt u : ℂ) * e (t * u)
  let Λ := ArithmeticFunction.vonMangoldt
  let psi := fun (q r : ℕ) (t : ℝ) =>
    ∑ n ∈ (Finset.range (⌊t⌋₊ + 1)).filter (fun n => n % q = r % q), Λ n
  let L : ℝ := Real.log (8 * (q : ℝ) * ((X : ℝ) + 1))
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hXR : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have htot_pos : 0 < q.totient := Nat.totient_pos.mpr hq
  have htotR_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast htot_pos
  have htot_le : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  have h1leL : 1 ≤ L := by
    have hexp : Real.exp 1 ≤ 8 * (q : ℝ) * ((X : ℝ) + 1) := by
      have h16 : (16 : ℝ) ≤ 8 * (q : ℝ) * ((X : ℝ) + 1) := by nlinarith
      linarith [Real.exp_one_lt_d9]
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (8 * (q : ℝ) * ((X : ℝ) + 1)) :=
        Real.log_le_log (Real.exp_pos 1) hexp
  have hL0 : 0 ≤ L := by linarith
  have hLleL2 : L ≤ L ^ 2 := by nlinarith
  have h1leL2 : 1 ≤ L ^ 2 := by nlinarith
  have hsqrt2_le : Real.sqrt 2 ≤ Real.sqrt ((X : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  have h1b : 1 ≤ 1 + (X : ℝ) * |b| := le_add_of_nonneg_right (by positivity)
  have hS_rew : (∑ n ∈ Finset.Icc 1 (2 * X),
      (Real.sqrt ((n : ℝ) / (X : ℝ)) : ℂ) * (Λ n : ℂ) * e (((a : ℝ) / (q : ℝ) + b) * (n : ℝ))) =
      ∑ r ∈ Finset.range q, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
        ∑ n ∈ (Finset.Icc 1 (2 * X)).filter (fun n => n % q = r),
          (Λ n : ℂ) * phi X b (n : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun n => n % q) (t := Finset.range q)
      (fun n _ => Finset.mem_range.mpr (Nat.mod_lt n hq))]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hmod : n % q = r := (Finset.mem_filter.mp hn).2
    have he_split : e (((a : ℝ) / (q : ℝ) + b) * (n : ℝ)) =
        e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * e (b * (n : ℝ)) := by
      rw [add_mul, e_add, e_div_mul_nat a q n hq, hmod]
    rw [he_split]
    unfold phi
    ring
  let U := (Finset.range q).filter (fun r => r.Coprime q)
  let Uc := (Finset.range q).filter (fun r => ¬ r.Coprime q)
  have hS_split : (∑ r ∈ Finset.range q, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
      ∑ n ∈ (Finset.Icc 1 (2 * X)).filter (fun n => n % q = r),
        (Λ n : ℂ) * phi X b (n : ℝ)) =
      (∑ r ∈ U, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
        ∑ n ∈ (Finset.Icc 1 (2 * X)).filter (fun n => n % q = r),
          (Λ n : ℂ) * phi X b (n : ℝ)) +
      (∑ r ∈ Uc, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
        ∑ n ∈ (Finset.Icc 1 (2 * X)).filter (fun n => n % q = r),
          (Λ n : ℂ) * phi X b (n : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range q) (fun r => r.Coprime q) _).symm
  have hnoncop : ‖∑ r ∈ Uc, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
      ∑ n ∈ (Finset.Icc 1 (2 * X)).filter (fun n => n % q = r),
        (Λ n : ℂ) * phi X b (n : ℝ)‖ ≤
      1 * C * (q : ℝ) * (1 + (X : ℝ) * |b|) * Real.sqrt ((X : ℝ) + 1) * L ^ 2 := by
    have hstep1 : ‖∑ r ∈ Uc, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
        ∑ n ∈ (Finset.Icc 1 (2 * X)).filter (fun n => n % q = r),
          (Λ n : ℂ) * phi X b (n : ℝ)‖ ≤
        Real.sqrt 2 * ∑ n ∈ (Finset.Icc 1 (2 * X)).filter (fun n => ¬ n.Coprime q), Λ n := by
      calc
        ‖∑ r ∈ Uc, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
            ∑ n ∈ (Finset.Icc 1 (2 * X)).filter (fun n => n % q = r),
              (Λ n : ℂ) * phi X b (n : ℝ)‖
            ≤ ∑ r ∈ Uc, ‖e ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
                ∑ n ∈ (Finset.Icc 1 (2 * X)).filter (fun n => n % q = r),
                  (Λ n : ℂ) * phi X b (n : ℝ)‖ := norm_sum_le _ _
        _ ≤ ∑ r ∈ Uc, ∑ n ∈ (Finset.Icc 1 (2 * X)).filter (fun n => n % q = r),
              Real.sqrt 2 * Λ n := by
              apply Finset.sum_le_sum
              intro r _
              rw [norm_mul, norm_e, one_mul]
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
              intro n hn
              have hnle : n ≤ 2 * X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
              rw [norm_mul, Complex.norm_real,
                Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
              have hpb := norm_phi_le X b (n : ℝ) hX (by exact_mod_cast hnle)
              calc
                Λ n * ‖phi X b (n : ℝ)‖ ≤ Λ n * Real.sqrt 2 :=
                  mul_le_mul_of_nonneg_left hpb ArithmeticFunction.vonMangoldt_nonneg
                _ = Real.sqrt 2 * Λ n := mul_comm _ _
        _ = Real.sqrt 2 * ∑ r ∈ Uc,
              ∑ n ∈ (Finset.Icc 1 (2 * X)).filter (fun n => n % q = r), Λ n := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro r _
              rw [Finset.mul_sum]
        _ = Real.sqrt 2 * ∑ n ∈ (Finset.Icc 1 (2 * X)).filter (fun n => ¬ n.Coprime q), Λ n := by
              congr 1
              have hmaps : ∀ n ∈ (Finset.Icc 1 (2 * X)).filter (fun n => ¬ n.Coprime q),
                  n % q ∈ Uc := by
                intro n hn
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_range.mpr (Nat.mod_lt n hq), ?_⟩
                rw [coprime_mod_iff]
                exact (Finset.mem_filter.mp hn).2
              rw [← Finset.sum_fiberwise_of_maps_to hmaps]
              apply Finset.sum_congr rfl
              intro r hr
              apply Finset.sum_congr _ (fun _ _ => rfl)
              ext n
              simp only [Finset.mem_filter]
              constructor
              · intro ⟨hn1, hnr⟩
                refine ⟨⟨hn1, ?_⟩, hnr⟩
                rw [← coprime_mod_iff, hnr]
                exact (Finset.mem_filter.mp hr).2
              · intro ⟨⟨hn1, _⟩, hnr⟩
                exact ⟨hn1, hnr⟩
    have hlog2X : Real.log (2 * (X : ℝ)) ≤ L :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hstep2 : Real.sqrt 2 *
        ∑ n ∈ (Finset.Icc 1 (2 * X)).filter (fun n => ¬ n.Coprime q), Λ n ≤
        Real.sqrt 2 * ((q : ℝ) * Real.log (2 * (X : ℝ))) :=
      mul_le_mul_of_nonneg_left (sum_vonMangoldt_not_coprime_le X q hX hq) (Real.sqrt_nonneg 2)
    have hlog2X_nn : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg (by linarith)
    calc
      ‖∑ r ∈ Uc, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
          ∑ n ∈ (Finset.Icc 1 (2 * X)).filter (fun n => n % q = r),
            (Λ n : ℂ) * phi X b (n : ℝ)‖
          ≤ Real.sqrt 2 * ((q : ℝ) * Real.log (2 * (X : ℝ))) := hstep1.trans hstep2
      _ ≤ Real.sqrt ((X : ℝ) + 1) * ((q : ℝ) * L ^ 2) := by
            have hqL : (q : ℝ) * Real.log (2 * (X : ℝ)) ≤ (q : ℝ) * L ^ 2 :=
              mul_le_mul_of_nonneg_left (hlog2X.trans hLleL2) (by positivity)
            exact mul_le_mul hsqrt2_le hqL (by positivity) (Real.sqrt_nonneg _)
      _ ≤ 1 * C * (q : ℝ) * (1 + (X : ℝ) * |b|) * Real.sqrt ((X : ℝ) + 1) * L ^ 2 := by
            have hC1b : (1 : ℝ) ≤ C * (1 + (X : ℝ) * |b|) := by nlinarith
            have hfac : 0 ≤ (q : ℝ) * Real.sqrt ((X : ℝ) + 1) * L ^ 2 := by positivity
            have := mul_le_mul_of_nonneg_right hC1b hfac
            linarith
  let disc : ℂ :=
    (∑ k ∈ Finset.range (2 * X), phi X b ((k + 1 : ℕ) : ℝ)) -
      ∫ t in (0 : ℝ)..((2 * X : ℕ) : ℝ), phi X b t
  let Err := fun (r : ℕ) (k : ℕ) => psi q r (k : ℝ) - (k : ℝ) / (q.totient : ℝ)
  let abelTerm := fun (r : ℕ) =>
    ∑ k ∈ Finset.range (2 * X),
      (((Err r (k + 1) : ℂ) - (Err r k : ℂ)) * phi X b ((k + 1 : ℕ) : ℝ))
  have hclass_eq : ∀ r ∈ U,
      (∑ n ∈ (Finset.Icc 1 (2 * X)).filter (fun n => n % q = r),
        (Λ n : ℂ) * phi X b (n : ℝ)) =
        ((1 : ℂ) / (q.totient : ℂ)) * ((X : ℂ) * V ((X : ℝ) * b)) +
        ((1 : ℂ) / (q.totient : ℂ)) * disc +
        abelTerm r := by
    intro r hr
    have hrlt : r < q := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hrmod : r % q = r := Nat.mod_eq_of_lt hrlt
    have hsum_shift :
        (∑ n ∈ (Finset.Icc 1 (2 * X)).filter (fun n => n % q = r),
          (Λ n : ℂ) * phi X b (n : ℝ)) =
        ∑ k ∈ Finset.range (2 * X),
          (if (k + 1) % q = r then (Λ (k + 1) : ℂ) else 0) * phi X b ((k + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_filter]
      symm
      apply Finset.sum_bij (fun k _ => k + 1)
      · intro k hk
        rw [Finset.mem_Icc]
        have := Finset.mem_range.mp hk
        omega
      · intro k₁ _ k₂ _ h
        omega
      · intro n hn
        rw [Finset.mem_Icc] at hn
        refine ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _
        split_ifs <;> simp
    rw [hsum_shift]
    have hstep_id : ∀ k : ℕ,
        (if (k + 1) % q = r then (Λ (k + 1) : ℂ) else 0) =
          (1 : ℂ) / (q.totient : ℂ) + ((Err r (k + 1) : ℂ) - (Err r k : ℂ)) := by
      intro k
      have hreal : (if (k + 1) % q = r then Λ (k + 1) else 0) =
          1 / (q.totient : ℝ) + (Err r (k + 1) - Err r k) := by
        have hdiff : psi q r ((k + 1 : ℕ) : ℝ) - psi q r (k : ℝ) =
            if (k + 1) % q = r then Λ (k + 1) else 0 := by
          simpa only [psi, Λ, hrmod] using psi_nat_step q r k
        dsimp only [Err]
        have hdiv : ((k + 1 : ℕ) : ℝ) / (q.totient : ℝ) =
            (k : ℝ) / (q.totient : ℝ) + 1 / (q.totient : ℝ) := by
          push_cast
          ring
        linarith
      have hcast := congrArg (fun x : ℝ => (x : ℂ)) hreal
      simpa only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_natCast, apply_ite Complex.ofReal,
        Complex.ofReal_zero] using hcast
    have hdecomp :
        (∑ k ∈ Finset.range (2 * X),
          (if (k + 1) % q = r then (Λ (k + 1) : ℂ) else 0) * phi X b ((k + 1 : ℕ) : ℝ)) =
        ((1 : ℂ) / (q.totient : ℂ)) *
          (∑ k ∈ Finset.range (2 * X), phi X b ((k + 1 : ℕ) : ℝ)) +
        abelTerm r := by
      dsimp only [abelTerm]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [hstep_id k, add_mul]
    rw [hdecomp]
    have hint := integral_phi_eq_V X b hX
    dsimp only [disc, V]
    rw [hint]
    ring
  have hmain_sub :
      (∑ r ∈ U, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
        ∑ n ∈ (Finset.Icc 1 (2 * X)).filter (fun n => n % q = r),
          (Λ n : ℂ) * phi X b (n : ℝ)) -
        (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) * (X : ℂ) * V ((X : ℝ) * b) =
      (∑ r ∈ U, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * (((1 : ℂ) / (q.totient : ℂ)) * disc)) +
      (∑ r ∈ U, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * abelTerm r) := by
    have hsumU : (∑ r ∈ U, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
        ∑ n ∈ (Finset.Icc 1 (2 * X)).filter (fun n => n % q = r),
          (Λ n : ℂ) * phi X b (n : ℝ)) =
        (∑ r ∈ U, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
          (((1 : ℂ) / (q.totient : ℂ)) * ((X : ℂ) * V ((X : ℝ) * b)))) +
        (∑ r ∈ U, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * (((1 : ℂ) / (q.totient : ℂ)) * disc)) +
        (∑ r ∈ U, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * abelTerm r) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      rw [hclass_eq r hr]
      ring
    rw [hsumU]
    have hram : (∑ r ∈ U, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
        (((1 : ℂ) / (q.totient : ℂ)) * ((X : ℂ) * V ((X : ℝ) * b)))) =
        (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) * (X : ℂ) * V ((X : ℝ) * b) := by
      rw [← Finset.sum_mul, ramanujan_coprime q a hq ha]
      ring
    rw [hram]
    ring
  have hUcard : U.card = q.totient := by
    dsimp only [U]
    rw [Nat.totient_eq_card_coprime]
    apply congrArg Finset.card
    ext r
    simp [Nat.coprime_comm]
  have hdisc_bound : ‖∑ r ∈ U, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
      (((1 : ℂ) / (q.totient : ℂ)) * disc)‖ ≤
      13 * C * (q : ℝ) * (1 + (X : ℝ) * |b|) * Real.sqrt ((X : ℝ) + 1) * L ^ 2 := by
    have h1 : ‖∑ r ∈ U, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
        (((1 : ℂ) / (q.totient : ℂ)) * disc)‖ ≤ ‖disc‖ := by
      calc
        ‖∑ r ∈ U, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
            (((1 : ℂ) / (q.totient : ℂ)) * disc)‖
            ≤ ∑ r ∈ U, ‖e ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
                (((1 : ℂ) / (q.totient : ℂ)) * disc)‖ := norm_sum_le _ _
        _ = ∑ _r ∈ U, ((1 : ℝ) / (q.totient : ℝ)) * ‖disc‖ := by
              apply Finset.sum_congr rfl
              intro r _
              rw [norm_mul, norm_e, one_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast]
        _ = (U.card : ℝ) * (((1 : ℝ) / (q.totient : ℝ)) * ‖disc‖) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ‖disc‖ := by
              rw [hUcard]
              field_simp [htotR_pos.ne']
    have h2 : ‖disc‖ ≤ Real.sqrt 2 + 4 * Real.pi * Real.sqrt 2 * (X : ℝ) * |b| :=
      norm_sum_phi_sub_integral_le X b hX
    have hpi : 4 * Real.pi ≤ 13 := by linarith [Real.pi_lt_d2]
    have h3 : Real.sqrt 2 + 4 * Real.pi * Real.sqrt 2 * (X : ℝ) * |b| ≤
        13 * (1 + (X : ℝ) * |b|) * Real.sqrt ((X : ℝ) + 1) := by
      have hXb : 0 ≤ (X : ℝ) * |b| := by positivity
      have hmid : Real.sqrt 2 + 4 * Real.pi * Real.sqrt 2 * (X : ℝ) * |b| =
          Real.sqrt 2 * (1 + 4 * Real.pi * ((X : ℝ) * |b|)) := by ring
      rw [hmid]
      have hlin : 1 + 4 * Real.pi * ((X : ℝ) * |b|) ≤ 13 * (1 + (X : ℝ) * |b|) := by
        nlinarith
      calc
        Real.sqrt 2 * (1 + 4 * Real.pi * ((X : ℝ) * |b|))
            ≤ Real.sqrt ((X : ℝ) + 1) * (13 * (1 + (X : ℝ) * |b|)) :=
              mul_le_mul hsqrt2_le hlin (by positivity) (Real.sqrt_nonneg _)
        _ = 13 * (1 + (X : ℝ) * |b|) * Real.sqrt ((X : ℝ) + 1) := by ring
    have h4 : 13 * (1 + (X : ℝ) * |b|) * Real.sqrt ((X : ℝ) + 1) ≤
        13 * C * (q : ℝ) * (1 + (X : ℝ) * |b|) * Real.sqrt ((X : ℝ) + 1) * L ^ 2 := by
      have hCq : (1 : ℝ) ≤ C * (q : ℝ) := by nlinarith
      have hCqL : (1 : ℝ) ≤ C * (q : ℝ) * L ^ 2 := by nlinarith
      have hpos : 0 ≤ 13 * (1 + (X : ℝ) * |b|) * Real.sqrt ((X : ℝ) + 1) := by positivity
      have := mul_le_mul_of_nonneg_left hCqL hpos
      linarith
    exact (h1.trans h2).trans (h3.trans h4)
  let M : ℝ := C * Real.sqrt 2 * Real.sqrt ((X : ℝ) + 1) * L ^ 2
  have hM0 : 0 ≤ M := by positivity
  have hErr_le : ∀ r ∈ U, ∀ k ≤ 2 * X, |Err r k| ≤ M := by
    intro r hr k hk
    have hrcop : r.Coprime q := (Finset.mem_filter.mp hr).2
    have hbd := hpsi q r hq hrcop (k : ℝ) (Nat.cast_nonneg k)
    have hsqrt_k : Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt ((X : ℝ) + 1) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      apply Real.sqrt_le_sqrt
      have hkR : (k : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hk
      linarith
    have hlog_k_nn : 0 ≤ Real.log (2 * (q : ℝ) * ((k : ℝ) + 1)) := by
      apply Real.log_nonneg
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hlog_k_le : Real.log (2 * (q : ℝ) * ((k : ℝ) + 1)) ≤ L := by
      apply Real.log_le_log (by positivity)
      have hkR : (k : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hk
      nlinarith
    have hlog_sq : (Real.log (2 * (q : ℝ) * ((k : ℝ) + 1))) ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ hlog_k_nn hlog_k_le 2
    calc
      |Err r k| ≤ C * Real.sqrt ((k : ℝ) + 1) *
          (Real.log (2 * (q : ℝ) * ((k : ℝ) + 1))) ^ 2 := hbd
      _ ≤ C * (Real.sqrt 2 * Real.sqrt ((X : ℝ) + 1)) * L ^ 2 := by
            have hC0 : 0 ≤ C := by linarith
            gcongr
      _ = M := by dsimp only [M]; ring
  have habel_each : ∀ r ∈ U,
      ‖abelTerm r‖ ≤ 26 * C * (1 + (X : ℝ) * |b|) * Real.sqrt ((X : ℝ) + 1) * L ^ 2 := by
    intro r hr
    have hErr0 : (Err r 0 : ℂ) = 0 := by
      dsimp only [Err, psi, Λ]
      rw [Nat.cast_zero, zero_div, sub_zero, psi_zero_eq_zero, Complex.ofReal_zero]
    have hsum_id := abel_sum_zero (fun k => (Err r k : ℂ)) (fun k => phi X b (k : ℝ)) hErr0 (2 * X)
    have hnorm : ‖abelTerm r‖ ≤
        ‖(Err r (2 * X) : ℂ) * phi X b ((2 * X : ℕ) : ℝ)‖ +
        ∑ k ∈ Finset.range (2 * X),
          ‖(Err r k : ℂ) * (phi X b ((k + 1 : ℕ) : ℝ) - phi X b (k : ℝ))‖ := by
      dsimp only [abelTerm]
      rw [hsum_id]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    have hterm1 : ‖(Err r (2 * X) : ℂ) * phi X b ((2 * X : ℕ) : ℝ)‖ ≤ M * Real.sqrt 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hErr_le r hr (2 * X) le_rfl)
        (norm_phi_le X b ((2 * X : ℕ) : ℝ) hX (by push_cast; linarith))
        (norm_nonneg _) hM0
    have hterm2 :
        ∑ k ∈ Finset.range (2 * X),
          ‖(Err r k : ℂ) * (phi X b ((k + 1 : ℕ) : ℝ) - phi X b (k : ℝ))‖ ≤
        M * (Real.sqrt 2 + 4 * Real.pi * Real.sqrt 2 * (X : ℝ) * |b|) := by
      calc
        ∑ k ∈ Finset.range (2 * X),
            ‖(Err r k : ℂ) * (phi X b ((k + 1 : ℕ) : ℝ) - phi X b (k : ℝ))‖
            ≤ ∑ k ∈ Finset.range (2 * X),
                M * ‖phi X b ((k + 1 : ℕ) : ℝ) - phi X b (k : ℝ)‖ := by
              apply Finset.sum_le_sum
              intro k hk
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right
                (hErr_le r hr k (le_of_lt (Finset.mem_range.mp hk)))
                (norm_nonneg _)
        _ = M * ∑ k ∈ Finset.range (2 * X),
              ‖phi X b ((k + 1 : ℕ) : ℝ) - phi X b (k : ℝ)‖ := by
              rw [← Finset.mul_sum]
        _ ≤ M * (Real.sqrt 2 + 4 * Real.pi * Real.sqrt 2 * (X : ℝ) * |b|) :=
              mul_le_mul_of_nonneg_left (sum_norm_phi_diff_le X b hX) hM0
    have hcomb : M * Real.sqrt 2 +
        M * (Real.sqrt 2 + 4 * Real.pi * Real.sqrt 2 * (X : ℝ) * |b|) =
        (4 + 8 * Real.pi * ((X : ℝ) * |b|)) *
          (C * Real.sqrt ((X : ℝ) + 1) * L ^ 2) := by
      dsimp only [M]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc
        C * Real.sqrt 2 * Real.sqrt ((X : ℝ) + 1) * L ^ 2 * Real.sqrt 2 +
          C * Real.sqrt 2 * Real.sqrt ((X : ℝ) + 1) * L ^ 2 *
            (Real.sqrt 2 + 4 * Real.pi * Real.sqrt 2 * (X : ℝ) * |b|)
            = (Real.sqrt 2 * Real.sqrt 2) * (2 + 4 * Real.pi * ((X : ℝ) * |b|)) *
                (C * Real.sqrt ((X : ℝ) + 1) * L ^ 2) := by ring
        _ = (4 + 8 * Real.pi * ((X : ℝ) * |b|)) *
              (C * Real.sqrt ((X : ℝ) + 1) * L ^ 2) := by rw [hsq2]; ring
    have hpi8 : 8 * Real.pi ≤ 26 := by linarith [Real.pi_lt_d2]
    have hcoeff : 4 + 8 * Real.pi * ((X : ℝ) * |b|) ≤ 26 * (1 + (X : ℝ) * |b|) := by
      have hXb : 0 ≤ (X : ℝ) * |b| := by positivity
      nlinarith
    have hCL : 0 ≤ C * Real.sqrt ((X : ℝ) + 1) * L ^ 2 := by positivity
    calc
      ‖abelTerm r‖
          ≤ M * Real.sqrt 2 +
              M * (Real.sqrt 2 + 4 * Real.pi * Real.sqrt 2 * (X : ℝ) * |b|) :=
            hnorm.trans (add_le_add hterm1 hterm2)
      _ = (4 + 8 * Real.pi * ((X : ℝ) * |b|)) * (C * Real.sqrt ((X : ℝ) + 1) * L ^ 2) := hcomb
      _ ≤ (26 * (1 + (X : ℝ) * |b|)) * (C * Real.sqrt ((X : ℝ) + 1) * L ^ 2) :=
            mul_le_mul_of_nonneg_right hcoeff hCL
      _ = 26 * C * (1 + (X : ℝ) * |b|) * Real.sqrt ((X : ℝ) + 1) * L ^ 2 := by ring
  have habel_bound : ‖∑ r ∈ U, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * abelTerm r‖ ≤
      26 * C * (q : ℝ) * (1 + (X : ℝ) * |b|) * Real.sqrt ((X : ℝ) + 1) * L ^ 2 := by
    calc
      ‖∑ r ∈ U, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * abelTerm r‖
          ≤ ∑ r ∈ U, ‖e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * abelTerm r‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ U, (26 * C * (1 + (X : ℝ) * |b|) * Real.sqrt ((X : ℝ) + 1) * L ^ 2) := by
            apply Finset.sum_le_sum
            intro r hr
            rw [norm_mul, norm_e, one_mul]
            exact habel_each r hr
      _ = (U.card : ℝ) * (26 * C * (1 + (X : ℝ) * |b|) * Real.sqrt ((X : ℝ) + 1) * L ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * (26 * C * (1 + (X : ℝ) * |b|) * Real.sqrt ((X : ℝ) + 1) * L ^ 2) := by
            rw [hUcard]
            exact mul_le_mul_of_nonneg_right htot_le (by positivity)
      _ = 26 * C * (q : ℝ) * (1 + (X : ℝ) * |b|) * Real.sqrt ((X : ℝ) + 1) * L ^ 2 := by ring
  have htotal :
      (∑ n ∈ Finset.Icc 1 (2 * X),
        (Real.sqrt ((n : ℝ) / (X : ℝ)) : ℂ) * (Λ n : ℂ) * e (((a : ℝ) / (q : ℝ) + b) * (n : ℝ))) -
        (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) * (X : ℂ) * V ((X : ℝ) * b) =
      ((∑ r ∈ U, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * (((1 : ℂ) / (q.totient : ℂ)) * disc)) +
       (∑ r ∈ U, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * abelTerm r)) +
      (∑ r ∈ Uc, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
        ∑ n ∈ (Finset.Icc 1 (2 * X)).filter (fun n => n % q = r),
          (Λ n : ℂ) * phi X b (n : ℝ)) := by
    rw [hS_rew, hS_split, ← hmain_sub]
    ring
  change ‖(∑ n ∈ Finset.Icc 1 (2 * X),
        (Real.sqrt ((n : ℝ) / (X : ℝ)) : ℂ) * (Λ n : ℂ) * e (((a : ℝ) / (q : ℝ) + b) * (n : ℝ))) -
        (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) * (X : ℂ) * V ((X : ℝ) * b)‖ ≤
      100 * C * (q : ℝ) * (1 + (X : ℝ) * |b|) * Real.sqrt ((X : ℝ) + 1) * L ^ 2
  rw [htotal]
  have htri :
      ‖((∑ r ∈ U, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * (((1 : ℂ) / (q.totient : ℂ)) * disc)) +
        (∑ r ∈ U, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) * abelTerm r)) +
       (∑ r ∈ Uc, e ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
         ∑ n ∈ (Finset.Icc 1 (2 * X)).filter (fun n => n % q = r),
           (Λ n : ℂ) * phi X b (n : ℝ))‖ ≤
      13 * C * (q : ℝ) * (1 + (X : ℝ) * |b|) * Real.sqrt ((X : ℝ) + 1) * L ^ 2 +
      26 * C * (q : ℝ) * (1 + (X : ℝ) * |b|) * Real.sqrt ((X : ℝ) + 1) * L ^ 2 +
      1 * C * (q : ℝ) * (1 + (X : ℝ) * |b|) * Real.sqrt ((X : ℝ) + 1) * L ^ 2 :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hdisc_bound habel_bound)) hnoncop)
  have hbase_nn : 0 ≤ C * (q : ℝ) * (1 + (X : ℝ) * |b|) * Real.sqrt ((X : ℝ) + 1) * L ^ 2 := by
    positivity
  linarith

end Conjectures.Goldbach.AlpogeRouteRatiosSqrtWeightedMajorArcProgression_aux

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtWeightedMajorArcProgression : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let V := fun b : ℝ => ∫ u : ℝ in (0 : ℝ)..2, (Real.sqrt u : ℂ)*e (b*u)
    let Λ := ArithmeticFunction.vonMangoldt
    let psi := fun (q a : ℕ) (t : ℝ) =>
      ∑ n ∈ (Finset.range (⌊t⌋₊+1)).filter (fun n => n % q = a % q), Λ n
    let S := fun (X : ℕ) (α : ℝ) =>
      ∑ n ∈ Finset.Icc 1 (2*X), (Real.sqrt ((n : ℝ)/(X : ℝ)) : ℂ)*(Λ n : ℂ)*e (α*(n : ℝ))
    ∀ C : ℝ, 1 ≤ C →
      (∀ (q a : ℕ), 0 < q → a.Coprime q → ∀ t : ℝ, 0 ≤ t →
        |psi q a t - t/(q.totient : ℝ)| ≤
          C*Real.sqrt (t+1)*(Real.log (2*(q : ℝ)*(t+1)))^2) →
      ∀ (X q a : ℕ), 1 ≤ X → 0 < q → a.Coprime q → ∀ b : ℝ,
        ‖S X ((a : ℝ)/(q : ℝ)+b) -
          (ArithmeticFunction.moebius q : ℂ)/(q.totient : ℂ)*(X : ℂ)*V ((X : ℝ)*b)‖ ≤
          100*C*(q : ℝ)*(1+(X : ℝ)*|b|)*Real.sqrt ((X : ℝ)+1)*
            (Real.log (8*(q : ℝ)*((X : ℝ)+1)))^2) := by
  classical
  dsimp only
  exact Conjectures.Goldbach.AlpogeRouteRatiosSqrtWeightedMajorArcProgression_aux.main_bound
