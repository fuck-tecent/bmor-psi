import Mathlib

/-!
# Polya-Vinogradov Inequality and Fourier Truncation Lemma

Proves:
1. `polya_vinogradov_primitive` and `polya_vinogradov`: the classical Polya-Vinogradov
   inequality for any `q >= 1` (`[NeZero q]`) and non-principal `χ : DirichletCharacter ℂ q`.
2. `charSum_fourier_trunc`: the odd-prime truncated Fourier representation used in
   Granville-Soundararajan for even characters (`χ (-1) = 1`).
-/

namespace Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars

open scoped BigOperators
open Complex

noncomputable section

private lemma norm_inv_sub_eq (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (x : ZMod N) :
    ‖χ⁻¹ (-x)‖ = if IsUnit x then 1 else 0 := by
  have hunit : IsUnit (-x) ↔ IsUnit x := ⟨fun h => by simpa using h.neg, fun h => h.neg⟩
  split_ifs with hx
  · have hx' : IsUnit (-x) := hunit.mpr hx
    rw [DirichletCharacter.toUnitHom_eq_char' _ hx']
    exact χ⁻¹.unit_norm_eq_one hx'.unit
  · have hx' : ¬ IsUnit (-x) := mt hunit.mp hx
    have h0 : χ⁻¹ (-x) = 0 := MulChar.map_nonunit _ hx'
    rw [h0, norm_zero]

private lemma star_stdAddChar (N : ℕ) [NeZero N] (x : ZMod N) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply]
  change (starRingEnd ℂ) (ZMod.toCircle x : ℂ) = ↑(ZMod.toCircle (-x))
  rw [← Circle.coe_inv_eq_conj]
  congr 1
  exact (AddChar.map_neg_eq_inv ZMod.toCircle x).symm

/-- For a primitive Dirichlet character `χ` mod `N`, `‖gaussSum χ stdAddChar‖ ^ 2 = N`. -/
lemma norm_sq_gaussSum_of_isPrimitive {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (N : ℝ) := by
  have hL : (∑ k : ZMod N, ‖ZMod.dft χ k‖ ^ 2) =
      ((N.totient : ℕ) : ℝ) * ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 := by
    have h1 : ∀ k : ZMod N,
        ‖ZMod.dft χ k‖ ^ 2 = (if IsUnit k then (1 : ℝ) else 0) *
          ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 := by
      intro k
      rw [hχ.fourierTransform_eq_inv_mul_gaussSum k, norm_mul, mul_pow, norm_inv_sub_eq]
      split_ifs <;> ring
    simp_rw [h1]
    rw [← Finset.sum_mul]
    have hcard : (∑ k : ZMod N, if IsUnit k then (1 : ℝ) else 0) = (N.totient : ℝ) := by
      rw [Finset.sum_boole, ← ZMod.card_units_eq_totient]
      congr 1
      refine Finset.card_bij (fun x _ => (IsUnit.unit (by simpa using (Finset.mem_filter.mp ‹_›).2)))
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb hab => by
          have := congrArg Units.val hab
          simpa using this)
        (fun u _ => ⟨(u : ZMod N), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩, by
          ext; rfl⟩)
    rw [hcard]
  have hR_complex : (∑ k : ZMod N, ((‖ZMod.dft χ k‖ ^ 2 : ℝ) : ℂ)) =
      ((N : ℝ) : ℂ) * ((N.totient : ℕ) : ℂ) := by
    have hmul : ∀ k : ZMod N, ((‖ZMod.dft χ k‖ ^ 2 : ℝ) : ℂ) =
        ZMod.dft χ k * (starRingEnd ℂ) (ZMod.dft χ k) := by
      intro k
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hdft_sq : ∀ k : ZMod N, ZMod.dft χ k * (starRingEnd ℂ) (ZMod.dft χ k) =
        ∑ j : ZMod N, ∑ l : ZMod N, (χ j * star (χ l)) * ZMod.stdAddChar ((l - j) * k) := by
      intro k
      rw [ZMod.dft_apply]
      simp_rw [smul_eq_mul, map_sum, map_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hs : (starRingEnd ℂ) (ZMod.stdAddChar (-(l * k))) = ZMod.stdAddChar (l * k) := by
        change star (ZMod.stdAddChar (-(l * k))) = ZMod.stdAddChar (l * k)
        rw [star_stdAddChar, neg_neg]
      rw [hs]
      have he : ZMod.stdAddChar (-(j * k)) * ZMod.stdAddChar (l * k) =
          ZMod.stdAddChar ((l - j) * k) := by
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      change ZMod.stdAddChar (-(j * k)) * χ j * (ZMod.stdAddChar (l * k) * star (χ l)) =
        χ j * star (χ l) * ZMod.stdAddChar ((l - j) * k)
      rw [← he]
      ring
    simp_rw [hmul, hdft_sq]
    rw [Finset.sum_comm]
    have hswap : (∑ j : ZMod N, ∑ k : ZMod N, ∑ l : ZMod N,
          (χ j * star (χ l)) * ZMod.stdAddChar ((l - j) * k)) =
        ∑ j : ZMod N, ∑ l : ZMod N,
          (χ j * star (χ l)) * ∑ k : ZMod N, ZMod.stdAddChar ((l - j) * k) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    have hsum_k : ∀ j l : ZMod N,
        (∑ k : ZMod N, ZMod.stdAddChar ((l - j) * k)) = if l = j then (N : ℂ) else 0 := by
      intro j l
      by_cases hlj : l = j
      · subst hlj
        simp [Finset.card_univ, ZMod.card]
      · have hne : l - j ≠ 0 := sub_ne_zero.mpr hlj
        simp only [hlj, ↓reduceIte]
        have hsum0 : (∑ k : ZMod N, (ZMod.stdAddChar.mulShift (l - j)) k) = 0 :=
          AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hne)
        simpa [AddChar.mulShift_apply] using hsum0
    simp_rw [hsum_k]
    have hdiag : (∑ j : ZMod N, ∑ l : ZMod N,
          (χ j * star (χ l)) * (if l = j then (N : ℂ) else 0)) =
        (N : ℂ) * ∑ j : ZMod N, (if IsUnit j then (1 : ℂ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        change (χ j * (starRingEnd ℂ) (χ j)) * (N : ℂ) = (N : ℂ) * (if IsUnit j then 1 else 0)
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        by_cases hj : IsUnit j
        · have hn1 : ‖χ j‖ = 1 := by
            rw [DirichletCharacter.toUnitHom_eq_char' _ hj]
            exact χ.unit_norm_eq_one hj.unit
          simp [hj, hn1, mul_comm]
        · have h0 : χ j = 0 := MulChar.map_nonunit _ hj
          simp [hj, h0]
      · intro l _ hne
        simp [hne]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hdiag]
    congr 1
    have htot_eq : (∑ j : ZMod N, if IsUnit j then (1 : ℕ) else 0) = N.totient := by
      rw [Finset.sum_boole, ← ZMod.card_units_eq_totient]
      refine Finset.card_bij
        (fun x hx => (IsUnit.unit (by simpa using (Finset.mem_filter.mp hx).2)))
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb hab => by simpa using congrArg Units.val hab)
        (fun u _ => ⟨(u : ZMod N), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩, by
          ext; rfl⟩)
    simpa [Nat.cast_sum] using congrArg (fun k : ℕ => (k : ℂ)) htot_eq
  have hR : (∑ k : ZMod N, ‖ZMod.dft χ k‖ ^ 2) = (N : ℝ) * (N.totient : ℝ) := by
    exact_mod_cast hR_complex
  have hphi_pos : (0 : ℝ) < (N.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos N)
  have htot : ((N.totient : ℕ) : ℝ) * ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 =
      ((N.totient : ℕ) : ℝ) * (N : ℝ) := by
    calc
      ((N.totient : ℕ) : ℝ) * ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = ∑ k : ZMod N, ‖ZMod.dft χ k‖ ^ 2 := hL.symm
      _ = (N : ℝ) * (N.totient : ℝ) := hR
      _ = ((N.totient : ℕ) : ℝ) * (N : ℝ) := mul_comm _ _
  exact mul_left_cancel₀ hphi_pos.ne' htot

lemma norm_gaussSum_of_isPrimitive {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt (N : ℝ) := by
  have hsq := norm_sq_gaussSum_of_isPrimitive hχ
  have hnn : 0 ≤ ‖gaussSum χ ZMod.stdAddChar‖ := norm_nonneg _
  rw [← Real.sqrt_sq hnn, hsq]

/-- Fourier expansion of a primitive Dirichlet character `χ` mod `N`. -/
lemma primitive_char_fourier_eq {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (n : ZMod N) :
    χ n = (gaussSum χ ZMod.stdAddChar / (N : ℂ)) *
      ∑ k : ZMod N, χ⁻¹ k * ZMod.stdAddChar (-(k * n)) := by
  have hinv := congr_fun (ZMod.dft_dft χ) (-n)
  simp only [ZMod.dft_apply, smul_eq_mul, neg_neg] at hinv
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hfourier : ∀ k : ZMod N,
      (∑ j : ZMod N, ZMod.stdAddChar (-(j * k)) * χ j) =
        χ⁻¹ (-k) * gaussSum χ ZMod.stdAddChar := by
    intro k
    simpa [ZMod.dft_apply, smul_eq_mul] using hχ.fourierTransform_eq_inv_mul_gaussSum k
  simp_rw [hfourier] at hinv
  have hswap : (∑ k : ZMod N, ZMod.stdAddChar (-(k * (-n))) *
        (χ⁻¹ (-k) * gaussSum χ ZMod.stdAddChar)) =
      gaussSum χ ZMod.stdAddChar *
        ∑ k : ZMod N, χ⁻¹ k * ZMod.stdAddChar (-(k * n)) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun k => ?_
    simp only [Equiv.neg_apply]
    ring
  rw [hswap] at hinv
  calc
    χ n = ((N : ℂ) * χ n) / (N : ℂ) := by field_simp [hN]
    _ = (gaussSum χ ZMod.stdAddChar *
          ∑ k : ZMod N, χ⁻¹ k * ZMod.stdAddChar (-(k * n))) / (N : ℂ) := by rw [← hinv]
    _ = _ := by ring

/-- Geometric series bound for an additive character `stdAddChar (-a * ·)` on `Icc (M+1) (M+N)`. -/
lemma norm_sum_stdAddChar_Icc_le {q a : ℕ} [NeZero q] (ha1 : 1 ≤ a) (haq : a < q) (M N : ℕ) :
    ‖∑ n ∈ Finset.Icc (M + 1) (M + N),
        ZMod.stdAddChar (-(((a : ℕ) : ZMod q) * (n : ZMod q)))‖ ≤
      (q : ℝ) / (2 * ((min a (q - a) : ℕ) : ℝ)) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  set θ : ℝ := 2 * Real.pi * (a : ℝ) / (q : ℝ)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < 2 * Real.pi := by
    dsimp [θ]
    rw [div_lt_iff₀ hq_pos]
    have haq' : (a : ℝ) < q := Nat.cast_lt.mpr haq
    nlinarith [Real.pi_pos]
  let z : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)
  have hz_eq : ∀ n : ℕ,
      ZMod.stdAddChar (-(((a : ℕ) : ZMod q) * (n : ZMod q))) = z ^ n := by
    intro n
    have hcoe : -(((a : ℕ) : ZMod q) * (n : ZMod q)) = ((-(a : ℤ) * (n : ℤ) : ℤ) : ZMod q) := by
      push_cast
      ring
    rw [hcoe, ZMod.stdAddChar_coe]
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    dsimp [θ]
    push_cast
    ring
  have hz_ne1 : z ≠ 1 := by
    intro hz1
    dsimp [z] at hz1
    rw [Complex.exp_eq_one_iff] at hz1
    rcases hz1 with ⟨k, hk⟩
    have him := congrArg Complex.im hk
    have him_l : (-(θ : ℂ) * Complex.I).im = -θ := by simp
    have him_r : ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (k : ℝ) * (2 * Real.pi) := by
      simp [mul_assoc]
    have hk_eq : -(θ : ℝ) = (k : ℝ) * (2 * Real.pi) := by linarith
    have hk0 : (-1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 0 := by
      constructor
      · nlinarith [Real.pi_pos, hθ_lt]
      · nlinarith [Real.pi_pos, hθ_pos]
    have hk_int0 : (-1 : ℤ) < k ∧ k < 0 := ⟨Int.cast_lt.mp hk0.1, Int.cast_lt.mp hk0.2⟩
    omega
  have hsum_eq : (∑ n ∈ Finset.Icc (M + 1) (M + N), z ^ n) =
      z ^ (M + 1) * ∑ j ∈ Finset.range N, z ^ j := by
    have hIco : Finset.Icc (M + 1) (M + N) = Finset.Ico (M + 1) (M + 1 + N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIco, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    have hsub : M + 1 + N - (M + 1) = N := by omega
    rw [hsub]
    refine Finset.sum_congr rfl fun j _ => by rw [pow_add]
  have hgeom : (∑ j ∈ Finset.range N, z ^ j) * (1 - z) = 1 - z ^ N :=
    (geom_sum_mul_neg z N).trans (by ring)
  have hz_norm : ‖z‖ = 1 := by
    dsimp [z]
    rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-θ)
  have hnum_le : ‖1 - z ^ N‖ ≤ 2 := by
    calc
      ‖1 - z ^ N‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ N‖ := norm_sub_le _ _
      _ = 1 + ‖z‖ ^ N := by rw [norm_one, norm_pow]
      _ = 2 := by rw [hz_norm, one_pow]; norm_num
  have hden_norm : ‖1 - z‖ = 2 * Real.sin (θ / 2) := by
    have hdiff : (1 : ℂ) - z = Complex.exp (-(θ / 2 : ℝ) * Complex.I) *
        (Complex.exp ((θ / 2 : ℝ) * Complex.I) - Complex.exp (-(θ / 2 : ℝ) * Complex.I)) := by
      dsimp [z]
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have h0 : -(θ / 2 : ℝ) * Complex.I + (θ / 2 : ℝ) * Complex.I = 0 := by push_cast; ring
      have h1 : -(θ / 2 : ℝ) * Complex.I + -(θ / 2 : ℝ) * Complex.I = -(θ : ℂ) * Complex.I := by
        push_cast; ring
      rw [h0, Complex.exp_zero, h1]
    have hsin : Complex.exp ((θ / 2 : ℝ) * Complex.I) - Complex.exp (-(θ / 2 : ℝ) * Complex.I) =
        2 * Complex.I * (Real.sin (θ / 2) : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have h1 : -(θ / 2 : ℝ) * Complex.I = -((θ / 2 : ℂ) * Complex.I) := by push_cast; ring
      have h2 : (θ / 2 : ℝ) * Complex.I = (θ / 2 : ℂ) * Complex.I := by push_cast; ring
      push_cast
      field_simp [Complex.I_ne_zero]
      ring_nf
      simp [Complex.I_sq]
      ring
    have hexp_n : ‖Complex.exp (-(θ / 2 : ℝ) * Complex.I)‖ = 1 := by
      rw [show -(θ / 2 : ℝ) * Complex.I = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hdiff, norm_mul, hexp_n, one_mul, hsin, norm_mul, norm_mul,
      Complex.norm_two, Complex.norm_I, mul_one, Complex.norm_real]
    have hsin_pos : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.norm_of_nonneg hsin_pos]
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hnorm_sum : ‖∑ n ∈ Finset.Icc (M + 1) (M + N),
      ZMod.stdAddChar (-(((a : ℕ) : ZMod q) * (n : ZMod q)))‖ ≤ 1 / Real.sin (θ / 2) := by
    simp_rw [hz_eq]
    rw [hsum_eq, norm_mul, norm_pow, hz_norm, one_pow, one_mul]
    have h_eq : (∑ j ∈ Finset.range N, z ^ j) = (1 - z ^ N) / (1 - z) := by
      have hne : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz_ne1.symm
      rw [eq_div_iff hne]
      exact hgeom
    rw [h_eq, norm_div, hden_norm]
    calc
      ‖1 - z ^ N‖ / (2 * Real.sin (θ / 2)) ≤ 2 / (2 * Real.sin (θ / 2)) :=
        div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = 1 / Real.sin (θ / 2) := by ring
  set m : ℕ := min a (q - a)
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hsin_lb : 2 * (m : ℝ) / (q : ℝ) ≤ Real.sin (θ / 2) := by
    have hmq : 2 * m ≤ q := by omega
    let φ : ℝ := Real.pi * (m : ℝ) / (q : ℝ)
    have hφ0 : 0 ≤ φ := by positivity
    have hφpi2 : φ ≤ Real.pi / 2 := by
      dsimp [φ]
      rw [div_le_div_iff₀ hq_pos zero_lt_two]
      have h2m : (2 : ℝ) * (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast hmq
      nlinarith [Real.pi_pos]
    have hsin_m : 2 * (m : ℝ) / (q : ℝ) ≤ Real.sin φ := by
      have hlin := Real.mul_le_sin hφ0 hφpi2
      have hlin' : (2 / Real.pi) * φ = 2 * (m : ℝ) / (q : ℝ) := by
        dsimp [φ]
        field_simp [Real.pi_ne_zero]
      linarith
    have hsin_cmp : Real.sin φ ≤ Real.sin (θ / 2) := by
      by_cases hhalf : 2 * a ≤ q
      · have hm_eq : m = a := min_eq_left (by omega)
        have hθ_eq : θ / 2 = φ := by
          dsimp [θ, φ]
          rw [hm_eq]
          ring
        rw [hθ_eq]
      · have hm_eq : m = q - a := min_eq_right (by omega)
        have hsum_pi : θ / 2 + φ = Real.pi := by
          dsimp [θ, φ]
          rw [hm_eq, Nat.cast_sub haq.le]
          field_simp [hq_pos.ne']
          ring
        rw [show θ / 2 = Real.pi - φ by linarith, Real.sin_pi_sub]
    exact hsin_m.trans hsin_cmp
  calc
    ‖∑ n ∈ Finset.Icc (M + 1) (M + N),
        ZMod.stdAddChar (-(((a : ℕ) : ZMod q) * (n : ZMod q)))‖
      ≤ 1 / Real.sin (θ / 2) := hnorm_sum
    _ ≤ 1 / (2 * (m : ℝ) / (q : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) hsin_lb
    _ = (q : ℝ) / (2 * (m : ℝ)) := by
          field_simp [hq_pos.ne', hm_pos.ne']

/-- Harmonic sum bound: `∑ k ∈ Icc 1 H, 1 / k ≤ Real.log H + 1` for `H ≥ 1`. -/
lemma sum_Icc_inv_le_log_add_one (H : ℕ) (hH : 1 ≤ H) :
    ∑ k ∈ Finset.Icc 1 H, (1 : ℝ) / (k : ℝ) ≤ Real.log (H : ℝ) + 1 := by
  induction H with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hH with h1 | hn
    · have : n = 0 := by omega
      subst this
      simp [Real.log_one]
    · have hn1 : 1 ≤ n := by omega
      have ihn := ih hn1
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      have hlog : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have hstep : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) =
            -Real.log ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
          rw [Real.log_div hn_pos.ne' (by positivity), neg_sub]
        rw [hstep]
        have h1 : Real.log ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
            (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
        have h2 : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        rw [h2] at h1
        have h3 : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ -Real.log ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
          have : -(1 : ℝ) / ((n + 1 : ℕ) : ℝ) = -((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := neg_div _ _
          linarith
        linarith
      linarith

/-- Polya-Vinogradov inequality for primitive characters `χ` mod `q ≥ 2`. -/
lemma polya_vinogradov_primitive {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (M N : ℕ) :
    ‖∑ n ∈ Finset.Icc (M + 1) (M + N), χ (n : ZMod q)‖ ≤
      2 * Real.sqrt (q : ℝ) * Real.log (2 * (q : ℝ)) := by
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  have hdecomp : (∑ n ∈ Finset.Icc (M + 1) (M + N), χ (n : ZMod q)) =
      (gaussSum χ ZMod.stdAddChar / (q : ℂ)) *
        ∑ k ∈ Finset.range q, χ⁻¹ (k : ZMod q) *
          ∑ n ∈ Finset.Icc (M + 1) (M + N),
            ZMod.stdAddChar (-(((k : ZMod q) * (n : ZMod q)))) := by
    simp_rw [primitive_char_fourier_eq hχ, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    have hsum_zmod : (∑ k : ZMod q, ∑ n ∈ Finset.Icc (M + 1) (M + N),
          χ⁻¹ k * ZMod.stdAddChar (-(k * (n : ZMod q)))) =
        ∑ k ∈ Finset.range q, χ⁻¹ (k : ZMod q) *
          ∑ n ∈ Finset.Icc (M + 1) (M + N),
            ZMod.stdAddChar (-(((k : ZMod q) * (n : ZMod q)))) := by
      have hfin : (∑ k : ZMod q, ∑ n ∈ Finset.Icc (M + 1) (M + N),
            χ⁻¹ k * ZMod.stdAddChar (-(k * (n : ZMod q)))) =
          ∑ k : Fin q, ∑ n ∈ Finset.Icc (M + 1) (M + N),
            χ⁻¹ ((k.1 : ℕ) : ZMod q) * ZMod.stdAddChar (-(((k.1 : ℕ) : ZMod q) * (n : ZMod q))) := by
        refine Fintype.sum_equiv (ZMod.finEquiv q).toEquiv.symm _ _ fun z => ?_
        have hcoe : ((((ZMod.finEquiv q).toEquiv.symm z).1 : ℕ) : ZMod q) = z := by
          rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne q) with ⟨m, rfl⟩
          exact ZMod.natCast_zmod_val z
        simp_rw [hcoe]
      rw [hfin, Fin.sum_univ_eq_sum_range (fun k : ℕ => ∑ n ∈ Finset.Icc (M + 1) (M + N),
        χ⁻¹ (k : ZMod q) * ZMod.stdAddChar (-(((k : ZMod q) * (n : ZMod q))))) q]
      refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    exact hsum_zmod
  rw [hdecomp, norm_mul, norm_div, norm_gaussSum_of_isPrimitive hχ, Complex.norm_natCast]
  have hk0 : χ⁻¹ ((0 : ℕ) : ZMod q) = 0 := by
    rw [Nat.cast_zero]
    exact MulChar.map_nonunit _ not_isUnit_zero
  have hrange : (∑ k ∈ Finset.range q, χ⁻¹ (k : ZMod q) *
        ∑ n ∈ Finset.Icc (M + 1) (M + N),
          ZMod.stdAddChar (-(((k : ZMod q) * (n : ZMod q))))) =
      ∑ k ∈ Finset.Icc 1 (q - 1), χ⁻¹ (k : ZMod q) *
        ∑ n ∈ Finset.Icc (M + 1) (M + N),
          ZMod.stdAddChar (-(((k : ZMod q) * (n : ZMod q)))) := by
    have hsplit : Finset.range q = insert 0 (Finset.Icc 1 (q - 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp), hk0, zero_mul, zero_add]
  rw [hrange]
  have htri : ‖∑ k ∈ Finset.Icc 1 (q - 1), χ⁻¹ (k : ZMod q) *
        ∑ n ∈ Finset.Icc (M + 1) (M + N),
          ZMod.stdAddChar (-(((k : ZMod q) * (n : ZMod q))))‖ ≤
      ∑ k ∈ Finset.Icc 1 (q - 1), (q : ℝ) / (2 * ((min k (q - k) : ℕ) : ℝ)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkq⟩
    rw [norm_mul]
    have hχ1 : ‖χ⁻¹ (k : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have hgeo := norm_sum_stdAddChar_Icc_le (q := q) hk1 (by omega) M N
    have h_mul := mul_le_mul hχ1 hgeo (norm_nonneg _) (by positivity)
    simpa using h_mul
  have hsym : (∑ k ∈ Finset.Icc 1 (q - 1), (q : ℝ) / (2 * ((min k (q - k) : ℕ) : ℝ))) ≤
      (q : ℝ) * ∑ k ∈ Finset.Icc 1 (q / 2), (1 : ℝ) / (k : ℝ) := by
    have hle : ∀ k ∈ Finset.Icc 1 (q - 1),
        (q : ℝ) / (2 * ((min k (q - k) : ℕ) : ℝ)) ≤
          (if k ≤ q / 2 then (q : ℝ) / (2 * (k : ℝ)) else 0) +
          (if q - k ≤ q / 2 then (q : ℝ) / (2 * ((q - k : ℕ) : ℝ)) else 0) := by
      intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkq⟩
      by_cases h1 : k ≤ q / 2
      · have hmin : min k (q - k) = k := min_eq_left (by omega)
        rw [hmin]
        simp only [h1, ↓reduceIte]
        have hnn : (0 : ℝ) ≤ if q - k ≤ q / 2 then (q : ℝ) / (2 * ((q - k : ℕ) : ℝ)) else 0 := by
          split_ifs <;> positivity
        linarith
      · have h2 : q - k ≤ q / 2 := by omega
        have hmin : min k (q - k) = q - k := min_eq_right (by omega)
        rw [hmin]
        simp only [h1, h2, ↓reduceIte, zero_add, le_refl]
    calc
      ∑ k ∈ Finset.Icc 1 (q - 1), (q : ℝ) / (2 * ((min k (q - k) : ℕ) : ℝ))
        ≤ ∑ k ∈ Finset.Icc 1 (q - 1),
            ((if k ≤ q / 2 then (q : ℝ) / (2 * (k : ℝ)) else 0) +
             (if q - k ≤ q / 2 then (q : ℝ) / (2 * ((q - k : ℕ) : ℝ)) else 0)) :=
              Finset.sum_le_sum hle
      _ = (∑ k ∈ Finset.Icc 1 (q - 1), if k ≤ q / 2 then (q : ℝ) / (2 * (k : ℝ)) else 0) +
          (∑ k ∈ Finset.Icc 1 (q - 1),
            if q - k ≤ q / 2 then (q : ℝ) / (2 * ((q - k : ℕ) : ℝ)) else 0) :=
              Finset.sum_add_distrib
      _ = 2 * ∑ k ∈ Finset.Icc 1 (q / 2), (q : ℝ) / (2 * (k : ℝ)) := by
            have hA : (∑ k ∈ Finset.Icc 1 (q - 1),
                if k ≤ q / 2 then (q : ℝ) / (2 * (k : ℝ)) else 0) =
                ∑ k ∈ Finset.Icc 1 (q / 2), (q : ℝ) / (2 * (k : ℝ)) := by
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext k
              simp only [Finset.mem_filter, Finset.mem_Icc]
              omega
            have hB : (∑ k ∈ Finset.Icc 1 (q - 1),
                if q - k ≤ q / 2 then (q : ℝ) / (2 * ((q - k : ℕ) : ℝ)) else 0) =
                ∑ k ∈ Finset.Icc 1 (q / 2), (q : ℝ) / (2 * (k : ℝ)) := by
              have hinv : (∑ k ∈ Finset.Icc 1 (q - 1),
                  if q - k ≤ q / 2 then (q : ℝ) / (2 * ((q - k : ℕ) : ℝ)) else 0) =
                  ∑ k ∈ Finset.Icc 1 (q - 1),
                  if k ≤ q / 2 then (q : ℝ) / (2 * (k : ℝ)) else 0 := by
                refine Finset.sum_bij (fun k _ => q - k)
                  (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega)
                  (fun a ha b hb hab => by simp only [Finset.mem_Icc] at ha hb; omega)
                  (fun y hy => ⟨q - y, by simp only [Finset.mem_Icc] at hy ⊢; omega,
                    by simp only [Finset.mem_Icc] at hy; omega⟩)
                  (fun _ _ => rfl)
              rw [hinv, hA]
            rw [hA, hB, two_mul]
      _ = (q : ℝ) * ∑ k ∈ Finset.Icc 1 (q / 2), (1 : ℝ) / (k : ℝ) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
  have hharm : (∑ k ∈ Finset.Icc 1 (q / 2), (1 : ℝ) / (k : ℝ)) ≤ 2 * Real.log (2 * (q : ℝ)) := by
    have hq2' : 1 ≤ q / 2 := by omega
    have h1 := sum_Icc_inv_le_log_add_one (q / 2) hq2'
    have hlog_cmp : Real.log ((q / 2 : ℕ) : ℝ) ≤ Real.log (q : ℝ) := by
      refine Real.log_le_log (Nat.cast_pos.mpr (by omega)) ?_
      exact_mod_cast Nat.div_le_self q 2
    have hlog_2q : Real.log (q : ℝ) + 1 ≤ 2 * Real.log (2 * (q : ℝ)) := by
      have hq_ge : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
        have hlt : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
        exact (Real.le_log_iff_exp_le (by norm_num)).mpr hlt.le
      have h2q : Real.log (2 * (q : ℝ)) = Real.log 2 + Real.log (q : ℝ) :=
        Real.log_mul (by norm_num) (by linarith)
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith
      have hlogq : (1 : ℝ) / 2 ≤ Real.log (q : ℝ) :=
        hlog2.trans (Real.log_le_log (by norm_num) hq_ge)
      linarith
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  calc
    Real.sqrt (q : ℝ) / (q : ℝ) *
        ‖∑ k ∈ Finset.Icc 1 (q - 1), χ⁻¹ (k : ZMod q) *
          ∑ n ∈ Finset.Icc (M + 1) (M + N),
            ZMod.stdAddChar (-(((k : ZMod q) * (n : ZMod q))))‖
      ≤ Real.sqrt (q : ℝ) / (q : ℝ) * ((q : ℝ) * (2 * Real.log (2 * (q : ℝ)))) := by
          gcongr
          exact htri.trans (hsym.trans (mul_le_mul_of_nonneg_left hharm hq_pos.le))
    _ = 2 * Real.sqrt (q : ℝ) * Real.log (2 * (q : ℝ)) := by
          field_simp [hq_pos.ne']

/-- Bound `∑ k ∈ r.divisors, |μ k| ≤ 2 * Real.sqrt r` for `1 ≤ r`. -/
lemma sum_abs_moebius_le_two_sqrt {r : ℕ} (hr : 1 ≤ r) :
    ∑ k ∈ r.divisors, |(ArithmeticFunction.moebius k : ℝ)| ≤ 2 * Real.sqrt (r : ℝ) := by
  have h_eq : (∑ k ∈ r.divisors, |(ArithmeticFunction.moebius k : ℝ)|) =
      (2 : ℝ) ^ r.primeFactors.card := by
    have hr0 : r ≠ 0 := by omega
    have hsub : (Finset.powerset r.primeFactors).image (fun s => ∏ p ∈ s, p) ⊆ r.divisors := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨s, hs, rfl⟩
      rw [Finset.mem_powerset] at hs
      refine Nat.mem_divisors.mpr ⟨?_, hr0⟩
      calc
        ∏ p ∈ s, p ∣ ∏ p ∈ r.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hs
        _ ∣ r := Nat.prod_primeFactors_dvd r
    have hzero : ∀ k ∈ r.divisors,
        k ∉ (Finset.powerset r.primeFactors).image (fun s => ∏ p ∈ s, p) →
          |(ArithmeticFunction.moebius k : ℝ)| = 0 := by
      intro k hk hnot
      by_cases hsf : Squarefree k
      · exfalso
        apply hnot
        refine Finset.mem_image.mpr ⟨k.primeFactors, ?_, ?_⟩
        · exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hk) hr0)
        · exact Nat.prod_primeFactors_of_squarefree hsf
      · have hm0 : ArithmeticFunction.moebius k = 0 :=
          ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf
        simp [hm0]
    rw [← Finset.sum_subset hsub hzero]
    have hinj : ∀ s₁ ∈ Finset.powerset r.primeFactors, ∀ s₂ ∈ Finset.powerset r.primeFactors,
        (∏ p ∈ s₁, p) = (∏ p ∈ s₂, p) → s₁ = s₂ := by
      intro s₁ hs₁ s₂ hs₂ hprod
      rw [Finset.mem_powerset] at hs₁ hs₂
      have hp1 : ∀ p ∈ s₁, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hs₁ hp)
      have hp2 : ∀ p ∈ s₂, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hs₂ hp)
      have hpf1 : (∏ p ∈ s₁, p).primeFactors = s₁ := Nat.primeFactors_prod hp1
      have hpf2 : (∏ p ∈ s₂, p).primeFactors = s₂ := Nat.primeFactors_prod hp2
      rw [← hpf1, ← hpf2, hprod]
    rw [Finset.sum_image (fun s₁ hs₁ s₂ hs₂ h => hinj s₁ hs₁ s₂ hs₂ h)]
    have hval : ∀ s ∈ Finset.powerset r.primeFactors,
        |(ArithmeticFunction.moebius (∏ p ∈ s, p) : ℝ)| = 1 := by
      intro s hs
      rw [Finset.mem_powerset] at hs
      have hp : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hs hp)
      have hsf : Squarefree (∏ p ∈ s, p) := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp_prime hp2
        have hdvd_mem : ∀ (t : Finset ℕ), p ∣ ∏ q ∈ t, q → ∃ q ∈ t, p ∣ q := by
          intro t
          induction t using Finset.induction_on with
          | empty =>
            intro h
            simp only [Finset.prod_empty] at h
            exact absurd h hp_prime.not_dvd_one
          | @insert a s ha ih =>
            intro h
            rw [Finset.prod_insert ha] at h
            rcases hp_prime.dvd_mul.mp h with hpa | hps
            · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
            · obtain ⟨q, hqs, hpq⟩ := ih hps
              exact ⟨q, Finset.mem_insert_of_mem hqs, hpq⟩
        rw [← sq] at hp2
        have hp_dvd : p ∣ ∏ q ∈ s, q := dvd_trans (dvd_pow_self p (by norm_num)) hp2
        obtain ⟨q, hqs, hpq⟩ := hdvd_mem s hp_dvd
        have hq_prime := hp q hqs
        have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
        subst hpeq
        have hdiv_rem : p ∣ ∏ q ∈ s.erase p, q := by
          have hmul : ∏ q ∈ s, q = p * ∏ q ∈ s.erase p, q :=
            (Finset.mul_prod_erase s id hqs).symm
          rw [hmul, sq] at hp2
          exact (Nat.mul_dvd_mul_iff_left hp_prime.pos).mp hp2
        obtain ⟨q', hq's, hpq'⟩ := hdvd_mem (s.erase p) hdiv_rem
        have hq'eq : p = q' := (Nat.prime_dvd_prime_iff_eq hp_prime (hp q' (Finset.mem_erase.mp hq's).2)).mp hpq'
        exact (Finset.mem_erase.mp hq's).1 hq'eq.symm
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
      simp [abs_pow]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one]
    norm_cast
  rw [h_eq]
  have hpow4 : (4 : ℕ) ^ r.primeFactors.card ≤ 4 * r := by
    let S := r.primeFactors
    let Ssmall := S.filter (fun p => p ≤ 3)
    let Sbig := S.filter (fun p => 4 ≤ p)
    have hdisj : Disjoint Ssmall Sbig := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hunion : Ssmall ∪ Sbig = S := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Ssmall, Sbig]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hp : p ≤ 3
        · exact Or.inl ⟨h, hp⟩
        · exact Or.inr ⟨h, by omega⟩
    have hcard : S.card = Ssmall.card + Sbig.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have h4small : (4 : ℕ) ^ Ssmall.card ≤ 4 * ∏ p ∈ Ssmall, p := by
      have hsub : Ssmall ⊆ ({2, 3} : Finset ℕ) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, hp3⟩
        have h2le := (Nat.prime_of_mem_primeFactors hpS).two_le
        have : p = 2 ∨ p = 3 := by omega
        rcases this with rfl | rfl <;> simp
      have hpow_all : ∀ T ∈ ({2, 3} : Finset ℕ).powerset,
          (4 : ℕ) ^ T.card ≤ 4 * ∏ p ∈ T, p := by decide
      exact hpow_all Ssmall (Finset.mem_powerset.mpr hsub)
    have h4big : (4 : ℕ) ^ Sbig.card ≤ ∏ p ∈ Sbig, p := by
      calc
        (4 : ℕ) ^ Sbig.card = ∏ _p ∈ Sbig, 4 := by simp [Finset.prod_const]
        _ ≤ ∏ p ∈ Sbig, p := by
            gcongr with p hp
            exact (Finset.mem_filter.mp hp).2
    have hprod_split : (∏ p ∈ Ssmall, p) * (∏ p ∈ Sbig, p) = ∏ p ∈ S, p := by
      rw [← Finset.prod_union hdisj, hunion]
    have hprod_dvd : (∏ p ∈ S, p) ∣ r := Nat.prod_primeFactors_dvd r
    have hprod_le : ∏ p ∈ S, p ≤ r := Nat.le_of_dvd hr hprod_dvd
    calc
      (4 : ℕ) ^ S.card = (4 : ℕ) ^ Ssmall.card * (4 : ℕ) ^ Sbig.card := by
        rw [hcard, pow_add]
      _ ≤ (4 * ∏ p ∈ Ssmall, p) * ∏ p ∈ Sbig, p := Nat.mul_le_mul h4small h4big
      _ = 4 * ∏ p ∈ S, p := by rw [mul_assoc, hprod_split]
      _ ≤ 4 * r := Nat.mul_le_mul_left 4 hprod_le
  have hreal : ((2 : ℝ) ^ r.primeFactors.card) ^ 2 ≤ (2 * Real.sqrt (r : ℝ)) ^ 2 := by
    have h1 : ((2 : ℝ) ^ r.primeFactors.card) ^ 2 = ((4 ^ r.primeFactors.card : ℕ) : ℝ) := by
      push_cast
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm r.primeFactors.card 2, pow_mul]
    have h2 : (2 * Real.sqrt (r : ℝ)) ^ 2 = ((4 * r : ℕ) : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      push_cast; ring
    rw [h1, h2]
    exact_mod_cast hpow4
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hreal

/-- Conjunct 1: Polya-Vinogradov inequality for all `q ≥ 1` (`[NeZero q]`) and `χ ≠ 1`. -/
theorem polya_vinogradov :
    ∃ C_PV : ℝ, 0 < C_PV ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (M N : ℕ), ‖∑ n ∈ Finset.Icc (M + 1) (M + N), χ (n : ZMod q)‖ ≤
        C_PV * Real.sqrt (q : ℝ) * Real.log (2 * (q : ℝ)) := by
  refine ⟨4, by norm_num, ?_⟩
  intro q _ χ hχ M N
  set d : ℕ := χ.conductor
  have hd_dvd : d ∣ q := χ.conductor_dvd_level
  have hd_ne0 : d ≠ 0 := χ.conductor_ne_zero
  have : NeZero d := ⟨hd_ne0⟩
  have hd_ne1 : d ≠ 1 := by
    intro hd1
    exact hχ ((χ.eq_one_iff_conductor_eq_one).mpr hd1)
  have hd2 : 2 ≤ d := by omega
  set r : ℕ := q / d
  have hq_eq : q = d * r := (Nat.mul_div_cancel' hd_dvd).symm
  have hr1 : 1 ≤ r := by
    have hq0 : 0 < q := NeZero.pos q
    exact Nat.div_pos (Nat.le_of_dvd hq0 hd_dvd) (by omega)
  set χ₀ : DirichletCharacter ℂ d := χ.primitiveCharacter
  have hχ₀_prim : χ₀.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hmoebius_sum : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ m.divisors, (ArithmeticFunction.moebius k : ℂ) = if m = 1 then 1 else 0 := by
    intro m _hm
    have h1 := congrArg (fun f : ArithmeticFunction ℤ => (f m : ℂ)) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply] at h1
    push_cast at h1
    simpa [ArithmeticFunction.one_apply] using h1
  have hchar_eq : ∀ n : ℕ, χ (n : ZMod q) =
      (∑ k ∈ r.divisors, if k ∣ n then (ArithmeticFunction.moebius k : ℂ) else 0) *
        χ₀ (n : ZMod d) := by
    intro n
    by_cases hcop_q : Nat.Coprime n q
    · have hcop_d : Nat.Coprime n d := hcop_q.coprime_dvd_right hd_dvd
      have hr_dvd : r ∣ q := ⟨d, by rw [hq_eq, mul_comm]⟩
      have hcop_r : Nat.Coprime n r := hcop_q.coprime_dvd_right hr_dvd
      have hχ_eq : χ (n : ZMod q) = χ₀ (n : ZMod d) := by
        rw [← χ.changeLevel_primitiveCharacter]
        simpa [χ₀] using
          DirichletCharacter.changeLevel_eq_cast_of_dvd' χ.primitiveCharacter hd_dvd
            (Nat.isCoprime_iff_coprime.mpr hcop_q)
      have hm_sum : (∑ k ∈ r.divisors,
          if k ∣ n then (ArithmeticFunction.moebius k : ℂ) else 0) = 1 := by
        have hflt : (∑ k ∈ r.divisors, if k ∣ n then (ArithmeticFunction.moebius k : ℂ) else 0) =
            ∑ k ∈ (Nat.gcd n r).divisors, (ArithmeticFunction.moebius k : ℂ) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext k
          simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
          constructor
          · rintro ⟨⟨hkr, _⟩, hkn⟩
            exact ⟨⟨hkn, hkr⟩, by omega⟩
          · rintro ⟨⟨hkn, hkr⟩, _⟩
            exact ⟨⟨hkr, by omega⟩, hkn⟩
        rw [hflt, hcop_r.gcd_eq_one, Nat.divisors_one, Finset.sum_singleton,
          ArithmeticFunction.moebius_apply_one, Int.cast_one]
      rw [hm_sum, one_mul, hχ_eq]
    · have hnonunit_q : ¬ IsUnit (n : ZMod q) := fun h => hcop_q ((ZMod.isUnit_iff_coprime n q).mp h)
      have hlhs : χ (n : ZMod q) = 0 := MulChar.map_nonunit _ hnonunit_q
      rw [hlhs]
      by_cases hcop_d : Nat.Coprime n d
      · have hnot_r : ¬ Nat.Coprime n r := by
          intro hcop_r
          exact hcop_q (hq_eq ▸ hcop_d.mul_right hcop_r)
        have hgcd_pos : 1 ≤ Nat.gcd n r := Nat.gcd_pos_of_pos_right n (by omega)
        have hgcd_ne1 : Nat.gcd n r ≠ 1 := hnot_r
        have hm_sum : (∑ k ∈ r.divisors,
            if k ∣ n then (ArithmeticFunction.moebius k : ℂ) else 0) = 0 := by
          have hflt : (∑ k ∈ r.divisors, if k ∣ n then (ArithmeticFunction.moebius k : ℂ) else 0) =
              ∑ k ∈ (Nat.gcd n r).divisors, (ArithmeticFunction.moebius k : ℂ) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext k
            simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
            constructor
            · rintro ⟨⟨hkr, _⟩, hkn⟩
              exact ⟨⟨hkn, hkr⟩, by omega⟩
            · rintro ⟨⟨hkn, hkr⟩, _⟩
              exact ⟨⟨hkr, by omega⟩, hkn⟩
          rw [hflt, hmoebius_sum _ hgcd_pos]
          simp only [hgcd_ne1, ↓reduceIte]
        rw [hm_sum, zero_mul]
      · have hnonunit_d : ¬ IsUnit (n : ZMod d) := fun h => hcop_d ((ZMod.isUnit_iff_coprime n d).mp h)
        have hχ₀_0 : χ₀ (n : ZMod d) = 0 := MulChar.map_nonunit _ hnonunit_d
        rw [hχ₀_0, mul_zero]
  have hsum_eq : (∑ n ∈ Finset.Icc (M + 1) (M + N), χ (n : ZMod q)) =
      ∑ k ∈ r.divisors, (ArithmeticFunction.moebius k : ℂ) * χ₀ (k : ZMod d) *
        ∑ m ∈ Finset.Icc (M / k + 1) (M / k + ((M + N) / k - M / k)), χ₀ (m : ZMod d) := by
    simp_rw [hchar_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_pos : 0 < k := Nat.pos_of_mem_divisors hk
    have hite : (∑ x ∈ Finset.Icc (M + 1) (M + N),
        (if k ∣ x then (ArithmeticFunction.moebius k : ℂ) else 0) * χ₀ (x : ZMod d)) =
        ∑ x ∈ (Finset.Icc (M + 1) (M + N)).filter (fun n => k ∣ n),
          (ArithmeticFunction.moebius k : ℂ) * χ₀ (x : ZMod d) := by
      simp_rw [ite_mul, zero_mul, Finset.sum_filter]
    rw [hite]
    have hbij : (Finset.Icc (M + 1) (M + N)).filter (fun n => k ∣ n) =
        (Finset.Icc (M / k + 1) (M / k + ((M + N) / k - M / k))).map
          ⟨fun m => k * m, fun a b h => mul_left_cancel₀ hk_pos.ne' h⟩ := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map]
      constructor
      · rintro ⟨⟨hn1, hn2⟩, ⟨m, rfl⟩⟩
        have hm1 : M / k + 1 ≤ m := by
          have : M < k * m := by omega
          rw [Nat.add_one_le_iff]
          exact Nat.div_lt_of_lt_mul (by omega)
        have hm2 : m ≤ (M + N) / k := Nat.le_div_iff_mul_le hk_pos |>.mpr (by rw [mul_comm]; omega)
        have hle : M / k ≤ (M + N) / k := Nat.div_le_div_right (by omega)
        exact ⟨m, ⟨hm1, by omega⟩, rfl⟩
      · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
        have hle : M / k ≤ (M + N) / k := Nat.div_le_div_right (by omega)
        have hm2' : m ≤ (M + N) / k := by omega
        have hkm2 : k * m ≤ M + N := by
          calc k * m ≤ k * ((M + N) / k) := Nat.mul_le_mul_left k hm2'
            _ ≤ M + N := Nat.mul_div_le (M + N) k
        have hkm1 : M + 1 ≤ k * m := by
          have hlt : M < k * (M / k + 1) := Nat.lt_mul_div_succ M hk_pos
          have : k * (M / k + 1) ≤ k * m := Nat.mul_le_mul_left k hm1
          omega
        exact ⟨⟨hkm1, hkm2⟩, ⟨m, rfl⟩⟩
    rw [hbij, Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    change (ArithmeticFunction.moebius k : ℂ) * χ₀ ((k * m : ℕ) : ZMod d) =
      (ArithmeticFunction.moebius k : ℂ) * χ₀ (k : ZMod d) * χ₀ (m : ZMod d)
    rw [Nat.cast_mul, map_mul, mul_assoc]
  rw [hsum_eq]
  have htri : ‖∑ k ∈ r.divisors, (ArithmeticFunction.moebius k : ℂ) * χ₀ (k : ZMod d) *
      ∑ m ∈ Finset.Icc (M / k + 1) (M / k + ((M + N) / k - M / k)), χ₀ (m : ZMod d)‖ ≤
      (∑ k ∈ r.divisors, |(ArithmeticFunction.moebius k : ℝ)|) *
        (2 * Real.sqrt (d : ℝ) * Real.log (2 * (d : ℝ))) := by
    calc
      ‖∑ k ∈ r.divisors, _‖ ≤ ∑ k ∈ r.divisors,
          ‖(ArithmeticFunction.moebius k : ℂ) * χ₀ (k : ZMod d) *
            ∑ m ∈ Finset.Icc (M / k + 1) (M / k + ((M + N) / k - M / k)), χ₀ (m : ZMod d)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ r.divisors, |(ArithmeticFunction.moebius k : ℝ)| *
            (2 * Real.sqrt (d : ℝ) * Real.log (2 * (d : ℝ))) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_intCast]
          have h1 : ‖χ₀ (k : ZMod d)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
          have h2 := polya_vinogradov_primitive hd2 hχ₀_prim (M / k) ((M + N) / k - M / k)
          have hlog_nn : 0 ≤ 2 * Real.sqrt (d : ℝ) * Real.log (2 * (d : ℝ)) := by
            have : (1 : ℝ) ≤ 2 * (d : ℝ) := by
              have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
              linarith
            have := Real.log_nonneg this
            positivity
          have hmul1 : ‖χ₀ (k : ZMod d)‖ *
              ‖∑ m ∈ Finset.Icc (M / k + 1) (M / k + ((M + N) / k - M / k)), χ₀ (m : ZMod d)‖ ≤
              2 * Real.sqrt (d : ℝ) * Real.log (2 * (d : ℝ)) := by
            simpa using mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hmul1 (abs_nonneg _)
      _ = (∑ k ∈ r.divisors, |(ArithmeticFunction.moebius k : ℝ)|) *
            (2 * Real.sqrt (d : ℝ) * Real.log (2 * (d : ℝ))) := (Finset.sum_mul _ _ _).symm
  have hmob := sum_abs_moebius_le_two_sqrt hr1
  have hlog_dq : Real.log (2 * (d : ℝ)) ≤ Real.log (2 * (q : ℝ)) := by
    refine Real.log_le_log (by positivity) ?_
    have : (d : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) hd_dvd
    linarith
  have hsqrt_prod : Real.sqrt (r : ℝ) * Real.sqrt (d : ℝ) = Real.sqrt (q : ℝ) := by
    rw [← Real.sqrt_mul (by positivity), hq_eq, Nat.cast_mul, mul_comm (r : ℝ) (d : ℝ)]
  have hlog_nn : 0 ≤ Real.log (2 * (d : ℝ)) := by
    apply Real.log_nonneg
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  calc
    ‖∑ k ∈ r.divisors, _‖
      ≤ (∑ k ∈ r.divisors, |(ArithmeticFunction.moebius k : ℝ)|) *
          (2 * Real.sqrt (d : ℝ) * Real.log (2 * (d : ℝ))) := htri
    _ ≤ (2 * Real.sqrt (r : ℝ)) * (2 * Real.sqrt (d : ℝ) * Real.log (2 * (q : ℝ))) := by
          gcongr
    _ = 4 * Real.sqrt (q : ℝ) * Real.log (2 * (q : ℝ)) := by
          rw [show (2 * Real.sqrt (r : ℝ)) * (2 * Real.sqrt (d : ℝ) * Real.log (2 * (q : ℝ))) =
            4 * (Real.sqrt (r : ℝ) * Real.sqrt (d : ℝ)) * Real.log (2 * (q : ℝ)) by ring,
            hsqrt_prod]

private lemma inv_cexp_sub_one_sub_inv_norm_le {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi) :
    ‖((1 : ℂ) / (Complex.exp ((θ : ℂ) * Complex.I) - 1) - 1 / ((θ : ℂ) * Complex.I))‖ ≤ 2 := by
  let u : ℝ := θ / 2
  have hu0 : 0 < u := by positivity
  have hupi2 : u ≤ Real.pi / 2 := by dsimp [u]; linarith
  have hsinu_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.pi_pos])
  have hcot_id : (1 : ℂ) / (Complex.exp ((θ : ℂ) * Complex.I) - 1) =
      (-1 / 2 : ℂ) - Complex.I * (((Real.cos u / (2 * Real.sin u) : ℝ) : ℂ)) := by
    have hfac : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
        Complex.exp ((u : ℂ) * Complex.I) *
          (Complex.exp ((u : ℂ) * Complex.I) - Complex.exp (-(u : ℂ) * Complex.I)) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have h0 : (u : ℂ) * Complex.I + (u : ℂ) * Complex.I = (θ : ℂ) * Complex.I := by
        push_cast [u]; ring
      have h1 : (u : ℂ) * Complex.I + -(u : ℂ) * Complex.I = 0 := by ring
      rw [h0, h1, Complex.exp_zero]
    have hdiff : Complex.exp ((u : ℂ) * Complex.I) - Complex.exp (-(u : ℂ) * Complex.I) =
        2 * Complex.I * (Real.sin u : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have h1 : -(u : ℂ) * Complex.I = -((u : ℂ) * Complex.I) := by ring
      rw [h1]
      field_simp [Complex.I_ne_zero]
      ring_nf
      simp [Complex.I_sq]
      ring
    have hnum : Complex.exp (-(u : ℂ) * Complex.I) = (Real.cos u : ℂ) - Complex.I * (Real.sin u : ℂ) := by
      have : -(u : ℂ) * Complex.I = ((-u : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    rw [hfac, hdiff]
    have hinv_exp : (Complex.exp ((u : ℂ) * Complex.I))⁻¹ = Complex.exp (-(u : ℂ) * Complex.I) := by
      rw [← Complex.exp_neg]
      congr 1; ring
    have hsin_ne : (Real.sin u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsinu_pos.ne'
    calc
      (1 : ℂ) / (Complex.exp ((u : ℂ) * Complex.I) * (2 * Complex.I * (Real.sin u : ℂ)))
        = (Complex.exp ((u : ℂ) * Complex.I))⁻¹ / (2 * Complex.I * (Real.sin u : ℂ)) := by
            rw [div_mul_eq_div_div, one_div]
      _ = ((Real.cos u : ℂ) - Complex.I * (Real.sin u : ℂ)) / (2 * Complex.I * (Real.sin u : ℂ)) := by
            rw [hinv_exp, hnum]
      _ = (-1 / 2 : ℂ) - Complex.I * (((Real.cos u / (2 * Real.sin u) : ℝ) : ℂ)) := by
            rw [div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hsin_ne)]
            calc
              (Real.cos u : ℂ) - Complex.I * (Real.sin u : ℂ)
                = -Complex.I * (Real.sin u : ℂ) - (Complex.I * Complex.I) * (Real.cos u : ℂ) := by
                    rw [← sq, Complex.I_sq]; ring
              _ = ((-1 / 2 : ℂ) - Complex.I * ((Real.cos u / (2 * Real.sin u) : ℝ) : ℂ)) *
                    (2 * Complex.I * (Real.sin u : ℂ)) := by
                    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
                    field_simp [Complex.I_ne_zero, hsin_ne]
  have hsub : (1 : ℂ) / (Complex.exp ((θ : ℂ) * Complex.I) - 1) - 1 / ((θ : ℂ) * Complex.I) =
      (-1 / 2 : ℂ) + Complex.I * (((1 / θ - Real.cos u / (2 * Real.sin u) : ℝ) : ℂ)) := by
    rw [hcot_id]
    have hθ_ne : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ0.ne'
    have h_i : (1 : ℂ) / ((θ : ℂ) * Complex.I) = -Complex.I * ((1 / θ : ℝ) : ℂ) := by
      push_cast
      field_simp [Complex.I_ne_zero, hθ_ne]
      simp [Complex.I_sq]
    rw [h_i]
    push_cast
    ring
  have hcos_lb : 1 - u ^ 2 / 2 ≤ Real.cos u := by
    let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
    have hf0 : f 0 = 0 := by simp [f]
    have hmono : MonotoneOn f (Set.Icc 0 (Real.pi / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact Continuous.continuousOn (by fun_prop)
      · exact Differentiable.differentiableOn (by fun_prop)
      · intro t ht
        have hderiv : deriv f t = t - Real.sin t := by
          have : HasDerivAt f (t - Real.sin t) t := by
            have hd1 := Real.hasDerivAt_cos t
            have hd2 : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 2) (-t) t := by
              have := (hasDerivAt_pow 2 t).div_const 2
              convert (hasDerivAt_const t (1 : ℝ)).sub this using 1
              ring
            convert hd1.sub hd2 using 1
            ring
          exact this.deriv
        rw [hderiv]
        have ht0 : 0 ≤ t := (interior_subset ht).1
        linarith [Real.sin_le ht0]
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_rfl, by positivity⟩
    have hu_mem : u ∈ Set.Icc 0 (Real.pi / 2) := ⟨hu0.le, hupi2⟩
    have := hmono h0_mem hu_mem hu0.le
    dsimp [f] at this
    simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero] at this
    linarith [hf0]
  have hsin_ge_ucos : u * Real.cos u ≤ Real.sin u := by
    let g : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
    have hg0 : g 0 = 0 := by simp [g]
    have hmono : MonotoneOn g (Set.Icc 0 (Real.pi / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact Continuous.continuousOn (by fun_prop)
      · exact Differentiable.differentiableOn (by fun_prop)
      · intro t ht
        have hderiv : deriv g t = t * Real.sin t := by
          have : HasDerivAt g (t * Real.sin t) t := by
            have hd1 := Real.hasDerivAt_sin t
            have hd2 := (hasDerivAt_id t).fun_mul (Real.hasDerivAt_cos t)
            have hdsub := hd1.fun_sub hd2
            have heq : Real.cos t - (1 * Real.cos t + t * -Real.sin t) = t * Real.sin t := by ring
            have hdsub' : HasDerivAt g (Real.cos t - (1 * Real.cos t + t * -Real.sin t)) t := by
              simpa [id_eq] using hdsub
            rwa [heq] at hdsub'
          exact this.deriv
        rw [hderiv]
        have ht0 : 0 ≤ t := (interior_subset ht).1
        have htpi : t ≤ Real.pi / 2 := (interior_subset ht).2
        exact mul_nonneg ht0 (Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos]))
    have := hmono ⟨le_rfl, by positivity⟩ ⟨hu0.le, hupi2⟩ hu0.le
    dsimp [g] at this
    linarith [hg0]
  have hdiff_nn : 0 ≤ 1 / θ - Real.cos u / (2 * Real.sin u) := by
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) hθ0]
    have hθu : θ = 2 * u := by dsimp [u]; ring
    rw [hθu]
    nlinarith
  have hdiff_ub : 1 / θ - Real.cos u / (2 * Real.sin u) ≤ 1 := by
    have hθu : θ = 2 * u := by dsimp [u]; ring
    have hsin_le_u : Real.sin u ≤ u := Real.sin_le hu0.le
    have hnum : Real.sin u - u * Real.cos u ≤ u ^ 3 / 2 := by
      nlinarith [hcos_lb]
    have hlin : (2 / Real.pi) * u ≤ Real.sin u := Real.mul_le_sin hu0.le hupi2
    have hden : u ^ 2 ≤ 2 * u * Real.sin u := by
      have h4pi : (1 : ℝ) ≤ 4 / Real.pi := by
        rw [le_div_iff₀ Real.pi_pos]
        linarith [Real.pi_lt_four]
      have hstep : (4 / Real.pi) * u ^ 2 ≤ 2 * u * Real.sin u := by
        calc
          (4 / Real.pi) * u ^ 2 = (2 * u) * ((2 / Real.pi) * u) := by ring
          _ ≤ (2 * u) * Real.sin u := mul_le_mul_of_nonneg_left hlin (by positivity)
      have hle_u2 : u ^ 2 ≤ (4 / Real.pi) * u ^ 2 := by nlinarith [sq_nonneg u]
      linarith
    have hid : 1 / θ - Real.cos u / (2 * Real.sin u) = (Real.sin u - u * Real.cos u) / (2 * u * Real.sin u) := by
      rw [hθu]
      field_simp [hu0.ne', hsinu_pos.ne']
    rw [hid, div_le_one (by positivity)]
    have hpow3 : u ^ 3 / 2 ≤ u ^ 2 := by
      have hu2 : u ≤ 2 := by linarith [Real.pi_lt_four]
      nlinarith [sq_nonneg u]
    linarith
  rw [hsub]
  calc
    ‖(-1 / 2 : ℂ) + Complex.I * (((1 / θ - Real.cos u / (2 * Real.sin u) : ℝ) : ℂ))‖
      ≤ ‖(-1 / 2 : ℂ)‖ + ‖Complex.I * (((1 / θ - Real.cos u / (2 * Real.sin u) : ℝ) : ℂ))‖ :=
          norm_add_le _ _
    _ = 1 / 2 + |1 / θ - Real.cos u / (2 * Real.sin u)| := by
          rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
            norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
          norm_num
    _ ≤ 1 / 2 + 1 := by
          rw [abs_of_nonneg hdiff_nn]
          linarith
    _ ≤ 2 := by norm_num

/-- Truncated Fourier expansion for odd-prime even Dirichlet characters (`χ (-1) = 1`).
Using `H = ⌊q / Real.log q⌋₊`, we avoid Fejer smoothing while getting an error `O(√q * (log log q + 1))`. -/
lemma charSum_fourier_trunc {q : ℕ} [NeZero q] (hq : Nat.Prime q) (hq100 : 100 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ1 : χ ≠ 1) (hχ_even : χ (-1) = 1) (K : ℕ) (hK1 : 1 ≤ K) (hKq : K < q) :
    let H : ℕ := Nat.floor ((q : ℝ) / Real.log (q : ℝ))
    ‖∑ n ∈ Finset.Icc 1 K, χ (n : ZMod q)‖ ≤
      (Real.sqrt (q : ℝ) / Real.pi) *
        ‖∑ h ∈ Finset.Icc 1 H, star (χ (h : ZMod q)) *
          ((Real.sin (2 * Real.pi * (h : ℝ) * (K : ℝ) / (q : ℝ)) / (h : ℝ) : ℝ) : ℂ)‖ +
        10 * Real.sqrt (q : ℝ) * (Real.log (Real.log (q : ℝ)) + 1) := by
  intro H
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  have hχ_prim : χ.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    rcases hq.eq_one_or_self_of_dvd _ χ.conductor_dvd_level with h1 | hq'
    · exact absurd ((χ.eq_one_iff_conductor_eq_one).mpr h1) hχ1
    · exact hq'
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hq_pos : (0 : ℝ) < q := by positivity
  have hlogq_ge : 4 ≤ Real.log (q : ℝ) := by
    have hlt : Real.exp 4 < (q : ℝ) := by
      have : Real.exp 4 < 60 := by
        have h1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        have h2 : Real.exp 1 ^ 2 < 7.4 := by nlinarith [Real.exp_pos 1]
        have h4 : Real.exp 1 ^ 4 < 55 := by nlinarith [sq_nonneg (Real.exp 1 ^ 2)]
        linarith
      have hq100' : (100 : ℝ) ≤ q := by exact_mod_cast hq100
      linarith
    exact (Real.le_log_iff_exp_le hq_pos).mpr hlt.le
  have hlog_lt_q : Real.log (q : ℝ) ≤ (q : ℝ) / 2 := by
    have hq_ge : (100 : ℝ) ≤ q := by exact_mod_cast hq100
    have h1 := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ q) (by norm_num : (0 : ℝ) < 1 / 2)
    have hsq : (q : ℝ) ^ ((1 : ℝ) / 2) ≤ (q : ℝ) / 10 := by
      rw [← Real.sqrt_eq_rpow]
      nlinarith [Real.sq_sqrt hq_pos.le]
    linarith
  have hH1 : 1 ≤ H := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one, one_le_div (by linarith)]
    linarith
  have hH_le_half : H ≤ (q - 1) / 2 := by
    have h1 : (q : ℝ) / Real.log (q : ℝ) ≤ (q : ℝ) / 4 :=
      div_le_div_of_nonneg_left hq_pos.le (by norm_num) hlogq_ge
    have hH_real : (H : ℝ) ≤ (q : ℝ) / 4 := (Nat.floor_le (by positivity)).trans h1
    have h2 : H ≤ q / 4 :=
      (Nat.le_div_iff_mul_le (by norm_num)).mpr (by exact_mod_cast (by linarith : (H : ℝ) * 4 ≤ q))
    omega
  have hdecomp : (∑ n ∈ Finset.Icc 1 K, χ (n : ZMod q)) =
      (gaussSum χ ZMod.stdAddChar / (q : ℂ)) *
        ∑ k ∈ Finset.Icc 1 (q - 1), χ⁻¹ (k : ZMod q) *
          ∑ n ∈ Finset.Icc 1 K, ZMod.stdAddChar (-(((k : ZMod q) * (n : ZMod q)))) := by
    simp_rw [primitive_char_fourier_eq hχ_prim, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    have hsum_zmod : (∑ k : ZMod q, ∑ n ∈ Finset.Icc 1 K,
          χ⁻¹ k * ZMod.stdAddChar (-(k * (n : ZMod q)))) =
        ∑ k ∈ Finset.range q, χ⁻¹ (k : ZMod q) *
          ∑ n ∈ Finset.Icc 1 K,
            ZMod.stdAddChar (-(((k : ZMod q) * (n : ZMod q)))) := by
      have hfin : (∑ k : ZMod q, ∑ n ∈ Finset.Icc 1 K,
            χ⁻¹ k * ZMod.stdAddChar (-(k * (n : ZMod q)))) =
          ∑ k : Fin q, ∑ n ∈ Finset.Icc 1 K,
            χ⁻¹ ((k.1 : ℕ) : ZMod q) * ZMod.stdAddChar (-(((k.1 : ℕ) : ZMod q) * (n : ZMod q))) := by
        refine Fintype.sum_equiv (ZMod.finEquiv q).toEquiv.symm _ _ fun z => ?_
        have hcoe : ((((ZMod.finEquiv q).toEquiv.symm z).1 : ℕ) : ZMod q) = z := by
          rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne q) with ⟨m, rfl⟩
          exact ZMod.natCast_zmod_val z
        simp_rw [hcoe]
      rw [hfin, Fin.sum_univ_eq_sum_range (fun k : ℕ => ∑ n ∈ Finset.Icc 1 K,
        χ⁻¹ (k : ZMod q) * ZMod.stdAddChar (-(((k : ZMod q) * (n : ZMod q))))) q]
      refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    have hk0 : χ⁻¹ ((0 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_zero]
      exact MulChar.map_nonunit _ not_isUnit_zero
    have hsplit : Finset.range q = insert 0 (Finset.Icc 1 (q - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsum_zmod, hsplit, Finset.sum_insert (by simp), hk0, zero_mul, zero_add]
  have hpref : ‖gaussSum χ ZMod.stdAddChar / (q : ℂ)‖ =
      1 / Real.sqrt (q : ℝ) := by
    rw [norm_div, norm_gaussSum_of_isPrimitive hχ_prim, Complex.norm_natCast]
    have hs : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
    field_simp [hs.ne', hq_pos.ne']
    rw [Real.sq_sqrt hq_pos.le]
  let half : ℕ := (q - 1) / 2
  have hq_odd_eq : 2 * half + 1 = q := by
    rcases hq_odd with ⟨m, rfl⟩
    omega
  have hpair : (∑ k ∈ Finset.Icc 1 (q - 1), χ⁻¹ (k : ZMod q) *
        ∑ n ∈ Finset.Icc 1 K, ZMod.stdAddChar (-(((k : ZMod q) * (n : ZMod q))))) =
      ∑ h ∈ Finset.Icc 1 half,
        (χ⁻¹ (h : ZMod q) * ∑ n ∈ Finset.Icc 1 K, ZMod.stdAddChar (-(((h : ZMod q) * (n : ZMod q)))) +
         χ⁻¹ ((q - h : ℕ) : ZMod q) * ∑ n ∈ Finset.Icc 1 K, ZMod.stdAddChar (-((((q - h : ℕ) : ZMod q) * (n : ZMod q))))) := by
    have hdisj : Disjoint (Finset.Icc 1 half) (Finset.image (fun h => q - h) (Finset.Icc 1 half)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_Icc.mp hx1 with ⟨_, hx_le⟩
      rcases Finset.mem_image.mp hx2 with ⟨y, hy, rfl⟩
      rcases Finset.mem_Icc.mp hy with ⟨_, hy_le⟩
      omega
    have hunion : Finset.Icc 1 (q - 1) =
        Finset.Icc 1 half ∪ Finset.image (fun h => q - h) (Finset.Icc 1 half) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
      constructor
      · intro ⟨hx1, hx2⟩
        by_cases hx : x ≤ half
        · left; exact ⟨hx1, hx⟩
        · right
          refine ⟨q - x, ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨h1, h2⟩ | ⟨y, ⟨hy1, hy2⟩, rfl⟩)
        · omega
        · omega
    rw [hunion, Finset.sum_union hdisj,
      Finset.sum_image (fun a ha b hb he => by
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega),
      ← Finset.sum_add_distrib]
  have hχ_inv_neg1 : χ⁻¹ (-1) = 1 := by
    have hmul : (χ⁻¹ * χ) (-1) = (1 : DirichletCharacter ℂ q) (-1) := by rw [inv_mul_cancel]
    have h1 : (χ⁻¹ * χ) (-1) = χ⁻¹ (-1) * χ (-1) := rfl
    have hone : (1 : DirichletCharacter ℂ q) (-1) = 1 := MulChar.one_apply (isUnit_one.neg)
    rw [h1, hχ_even, mul_one, hone] at hmul
    exact hmul
  have hχ_star : ∀ h ∈ Finset.Icc 1 (q - 1), χ⁻¹ (h : ZMod q) = star (χ (h : ZMod q)) := by
    intro h hh
    rcases Finset.mem_Icc.mp hh with ⟨hh1, hhq⟩
    have hcop : Nat.Coprime h q := (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hh1 (by omega))).symm
    have hunit : IsUnit (h : ZMod q) := (ZMod.isUnit_iff_coprime h q).mpr hcop
    have hmul1 : χ⁻¹ (h : ZMod q) * χ (h : ZMod q) = 1 := by
      have hm : (χ⁻¹ * χ) (h : ZMod q) = (1 : DirichletCharacter ℂ q) (h : ZMod q) := by rw [inv_mul_cancel]
      have h1 : (χ⁻¹ * χ) (h : ZMod q) = χ⁻¹ (h : ZMod q) * χ (h : ZMod q) := rfl
      have h2 : (1 : DirichletCharacter ℂ q) (h : ZMod q) = 1 := MulChar.one_apply hunit
      rw [h1, h2] at hm
      exact hm
    have hnorm1 : ‖χ (h : ZMod q)‖ = 1 := by
      rw [DirichletCharacter.toUnitHom_eq_char' _ hunit]
      exact χ.unit_norm_eq_one hunit.unit
    have hconj : χ (h : ZMod q) * star (χ (h : ZMod q)) = 1 := by
      change χ (h : ZMod q) * (starRingEnd ℂ) (χ (h : ZMod q)) = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]; norm_num
    calc
      χ⁻¹ (h : ZMod q) = χ⁻¹ (h : ZMod q) * (χ (h : ZMod q) * star (χ (h : ZMod q))) := by
          rw [hconj, mul_one]
      _ = (χ⁻¹ (h : ZMod q) * χ (h : ZMod q)) * star (χ (h : ZMod q)) := by ring
      _ = star (χ (h : ZMod q)) := by rw [hmul1, one_mul]
  have hχ_neg_eq : ∀ h : ℕ, h ≤ q → χ⁻¹ ((q - h : ℕ) : ZMod q) = χ⁻¹ (h : ZMod q) := by
    intro h hle
    have hcoe : ((q - h : ℕ) : ZMod q) = -((h : ZMod q)) := by
      rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub]
    rw [hcoe, show -(h : ZMod q) = (-1 : ZMod q) * (h : ZMod q) by ring, map_mul, hχ_inv_neg1, one_mul]
  let G : ℕ → ℂ := fun h =>
    χ⁻¹ (h : ZMod q) * ∑ n ∈ Finset.Icc 1 K, ZMod.stdAddChar (-(((h : ZMod q) * (n : ZMod q)))) +
    χ⁻¹ ((q - h : ℕ) : ZMod q) * ∑ n ∈ Finset.Icc 1 K, ZMod.stdAddChar (-((((q - h : ℕ) : ZMod q) * (n : ZMod q))))
  have hsplit_half : (∑ h ∈ Finset.Icc 1 half, G h) =
      (∑ h ∈ Finset.Icc 1 H, G h) + ∑ h ∈ Finset.Icc (H + 1) half, G h := by
    have hdisj : Disjoint (Finset.Icc 1 H) (Finset.Icc (H + 1) half) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => by
        rcases Finset.mem_Icc.mp hx1 with ⟨_, hxH⟩
        rcases Finset.mem_Icc.mp hx2 with ⟨hxH', _⟩
        omega
    have hunion : Finset.Icc 1 half = Finset.Icc 1 H ∪ Finset.Icc (H + 1) half := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    rw [hunion, Finset.sum_union hdisj]
  have htail_bound : ‖∑ h ∈ Finset.Icc (H + 1) half, G h‖ ≤
      (q : ℝ) * (Real.log (Real.log (q : ℝ)) + 1) := by
    have hG_le : ∀ h ∈ Finset.Icc (H + 1) half, ‖G h‖ ≤ (q : ℝ) / (h : ℝ) := by
      intro h hh
      rcases Finset.mem_Icc.mp hh with ⟨hh1, hhq⟩
      have h1 : 1 ≤ h := by omega
      have h2 : h < q := by omega
      have h3 : 1 ≤ q - h := by omega
      have h4 : q - h < q := by omega
      have hgeo1 := norm_sum_stdAddChar_Icc_le (q := q) h1 h2 0 K
      have hgeo2 := norm_sum_stdAddChar_Icc_le (q := q) h3 h4 0 K
      have hmin1 : min h (q - h) = h := min_eq_left (by omega)
      have hmin2 : min (q - h) (q - (q - h)) = h := by
        have hsub : q - (q - h) = h := by omega
        rw [hsub]
        exact min_eq_right (by omega)
      simp only [zero_add] at hgeo1 hgeo2
      rw [hmin1] at hgeo1
      rw [hmin2] at hgeo2
      dsimp [G]
      calc
        ‖_ + _‖ ≤ ‖χ⁻¹ (h : ZMod q) * _‖ + ‖χ⁻¹ ((q - h : ℕ) : ZMod q) * _‖ := norm_add_le _ _
        _ ≤ 1 * ((q : ℝ) / (2 * (h : ℝ))) + 1 * ((q : ℝ) / (2 * (h : ℝ))) := by
              rw [norm_mul, norm_mul]
              exact add_le_add
                (mul_le_mul (DirichletCharacter.norm_le_one _ _) hgeo1 (norm_nonneg _) (by positivity))
                (mul_le_mul (DirichletCharacter.norm_le_one _ _) hgeo2 (norm_nonneg _) (by positivity))
        _ = (q : ℝ) / (h : ℝ) := by ring
    have hsum_inv : ∑ h ∈ Finset.Icc (H + 1) half, (1 : ℝ) / (h : ℝ) ≤
        Real.log (Real.log (q : ℝ)) + 1 := by
      have hstep : ∀ h ∈ Finset.Icc (H + 1) half,
          (1 : ℝ) / (h : ℝ) ≤ Real.log (h : ℝ) - Real.log ((h - 1 : ℕ) : ℝ) := by
        intro h hh
        rcases Finset.mem_Icc.mp hh with ⟨hh1, _⟩
        have h2 : 2 ≤ h := by omega
        have hm1_pos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlog : Real.log (h : ℝ) - Real.log ((h - 1 : ℕ) : ℝ) =
            -Real.log (((h - 1 : ℕ) : ℝ) / (h : ℝ)) := by
          rw [Real.log_div hm1_pos.ne' (by positivity), neg_sub]
        rw [hlog]
        have h1 := Real.log_le_sub_one_of_pos (x := ((h - 1 : ℕ) : ℝ) / (h : ℝ)) (by positivity)
        have hcast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        have h1' : Real.log (((h - 1 : ℕ) : ℝ) / (h : ℝ)) ≤ -(1 : ℝ) / (h : ℝ) := by
          have heq : ((h - 1 : ℕ) : ℝ) / (h : ℝ) - 1 = -(1 : ℝ) / (h : ℝ) := by
            rw [hcast]
            have hh_ne : (h : ℝ) ≠ 0 := by positivity
            field_simp [hh_ne]; ring
          linarith [h1, heq]
        have hneg : -(1 : ℝ) / (h : ℝ) = -((1 : ℝ) / (h : ℝ)) := neg_div _ _
        linarith
      have htele : ∑ h ∈ Finset.Icc (H + 1) half,
          (Real.log (h : ℝ) - Real.log ((h - 1 : ℕ) : ℝ)) ≤
          Real.log (half : ℝ) - Real.log (H : ℝ) := by
        by_cases hne : H + 1 ≤ half
        · have htele_aux : ∀ m, H ≤ m →
              ∑ h ∈ Finset.Icc (H + 1) m, (Real.log (h : ℝ) - Real.log ((h - 1 : ℕ) : ℝ)) =
                Real.log (m : ℝ) - Real.log (H : ℝ) := by
            intro m hm
            induction m with
            | zero => omega
            | succ k ihk =>
              rcases eq_or_lt_of_le hm with h_eq | hlt
              · have hemp : Finset.Icc (H + 1) (k + 1) = ∅ := Finset.Icc_eq_empty (by omega)
                rw [hemp, Finset.sum_empty, h_eq, sub_self]
              · rw [Finset.sum_Icc_succ_top (by omega), ihk (by omega)]
                simp only [Nat.add_sub_cancel]
                ring
          exact (htele_aux half (by omega)).le
        · have hemp : Finset.Icc (H + 1) half = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hemp, Finset.sum_empty]
          have : H ≤ half := by omega
          have hlog : Real.log (H : ℝ) ≤ Real.log (half : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr hH1) (by exact_mod_cast this)
          linarith
      have hlog_bound : Real.log (half : ℝ) - Real.log (H : ℝ) ≤ Real.log (Real.log (q : ℝ)) + 1 := by
        have hH_gt : (q : ℝ) / Real.log (q : ℝ) - 1 < (H : ℝ) := by
          have := Nat.lt_floor_add_one ((q : ℝ) / Real.log (q : ℝ))
          linarith
        have hH_ge_half : (q : ℝ) / (2 * Real.log (q : ℝ)) ≤ (H : ℝ) := by
          have hq_div : (q : ℝ) / (2 * Real.log (q : ℝ)) ≤ (q : ℝ) / Real.log (q : ℝ) - 1 := by
            have hle : 2 * Real.log (q : ℝ) ≤ (q : ℝ) := by linarith
            rw [le_sub_iff_add_le]
            have : (q : ℝ) / Real.log (q : ℝ) - (q : ℝ) / (2 * Real.log (q : ℝ)) =
                (q : ℝ) / (2 * Real.log (q : ℝ)) := by field_simp; ring
            have h1 : (1 : ℝ) ≤ (q : ℝ) / (2 * Real.log (q : ℝ)) :=
              (one_le_div (by positivity : 0 < 2 * Real.log (q : ℝ))).mpr hle
            linarith
          linarith
        have hhalf_le' : (half : ℝ) ≤ (q : ℝ) / 2 := by
          rw [le_div_iff₀ zero_lt_two]
          exact_mod_cast (by omega : half * 2 ≤ q)
        have hsub : Real.log (half : ℝ) - Real.log (H : ℝ) ≤
            Real.log ((q : ℝ) / 2) - Real.log ((q : ℝ) / (2 * Real.log (q : ℝ))) :=
          sub_le_sub (Real.log_le_log (Nat.cast_pos.mpr (by omega)) hhalf_le')
            (Real.log_le_log (by positivity) hH_ge_half)
        have hsimp : Real.log ((q : ℝ) / 2) - Real.log ((q : ℝ) / (2 * Real.log (q : ℝ))) =
            Real.log (Real.log (q : ℝ)) := by
          rw [← Real.log_div (by positivity) (by positivity)]
          congr 1
          field_simp [hq_pos.ne', (show Real.log (q : ℝ) ≠ 0 by linarith)]
        linarith
      exact (Finset.sum_le_sum hstep).trans (htele.trans hlog_bound)
    calc
      ‖∑ h ∈ Finset.Icc (H + 1) half, G h‖
        ≤ ∑ h ∈ Finset.Icc (H + 1) half, ‖G h‖ := norm_sum_le _ _
      _ ≤ ∑ h ∈ Finset.Icc (H + 1) half, (q : ℝ) / (h : ℝ) := Finset.sum_le_sum hG_le
      _ = (q : ℝ) * ∑ h ∈ Finset.Icc (H + 1) half, (1 : ℝ) / (h : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => by ring
      _ ≤ (q : ℝ) * (Real.log (Real.log (q : ℝ)) + 1) := by gcongr
  have hmain_err : ‖(∑ h ∈ Finset.Icc 1 H, G h) -
      ((((q : ℝ) / Real.pi : ℝ) : ℂ)) * ∑ h ∈ Finset.Icc 1 H, star (χ (h : ZMod q)) *
        ((Real.sin (2 * Real.pi * (h : ℝ) * (K : ℝ) / (q : ℝ)) / (h : ℝ) : ℝ) : ℂ)‖ ≤
      8 * (H : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ h ∈ Finset.Icc 1 H,
        ‖G h - ((((q : ℝ) / Real.pi : ℝ) : ℂ)) * (star (χ (h : ZMod q)) *
          ((Real.sin (2 * Real.pi * (h : ℝ) * (K : ℝ) / (q : ℝ)) / (h : ℝ) : ℝ) : ℂ))‖ ≤ 8 := by
      intro h hh
      rcases Finset.mem_Icc.mp hh with ⟨hh1, hhH⟩
      have hh_lt_q : h < q := by omega
      have hh_le_q : h ≤ q := by omega
      let θ : ℝ := 2 * Real.pi * (h : ℝ) / (q : ℝ)
      have hθ0 : 0 < θ := by positivity
      have hθpi : θ ≤ Real.pi := by
        dsimp [θ]
        rw [div_le_iff₀ hq_pos]
        have : (2 * h : ℝ) ≤ q := by exact_mod_cast (by omega : 2 * h ≤ q)
        nlinarith [Real.pi_pos]
      let w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
      have hw_ne1 : w ≠ 1 := by
        intro hw1
        dsimp [w] at hw1
        rw [Complex.exp_eq_one_iff] at hw1
        rcases hw1 with ⟨k, hk⟩
        have him := congrArg Complex.im hk
        have him_l : ((θ : ℂ) * Complex.I).im = θ := by simp
        have him_r : ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (k : ℝ) * (2 * Real.pi) := by
          simp [mul_assoc]
        have hθ_eq : θ = (k : ℝ) * (2 * Real.pi) := by linarith
        have hk0 : (0 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1 := by
          constructor <;> nlinarith [Real.pi_pos, hθ0, hθpi]
        have : (0 : ℤ) < k ∧ k < 1 := ⟨Int.cast_lt.mp hk0.1, Int.cast_lt.mp hk0.2⟩
        omega
      have hw_inv_ne1 : w⁻¹ ≠ 1 := fun he => hw_ne1 (inv_eq_one.mp he)
      have hsum1 : (∑ n ∈ Finset.Icc 1 K, ZMod.stdAddChar (-(((h : ZMod q) * (n : ZMod q))))) =
          (1 - w ^ (-(K : ℤ))) / (w - 1) := by
        have hz : ∀ n : ℕ, ZMod.stdAddChar (-(((h : ZMod q) * (n : ZMod q)))) = (w⁻¹) ^ n := by
          intro n
          have hcoe : -(((h : ZMod q) * (n : ZMod q))) = ((-(h : ℤ) * (n : ℤ) : ℤ) : ZMod q) := by
            push_cast; ring
          rw [hcoe, ZMod.stdAddChar_coe]
          dsimp [w]
          rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
          congr 1; dsimp [θ]; push_cast; ring
        simp_rw [hz]
        have hIco : Finset.Icc 1 K = Finset.Ico 1 (1 + K) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hIco, Finset.sum_Ico_eq_sum_range]
        have hsub : 1 + K - 1 = K := by omega
        rw [hsub]
        have hgeom : (∑ x ∈ Finset.range K, (w⁻¹) ^ (1 + x)) =
            w⁻¹ * ∑ x ∈ Finset.range K, (w⁻¹) ^ x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by rw [pow_add, pow_one]
        rw [hgeom]
        have hw0 : w ≠ 0 := Complex.exp_ne_zero _
        have hgeom2 : (∑ x ∈ Finset.range K, (w⁻¹) ^ x) * (1 - w⁻¹) = 1 - (w⁻¹) ^ K :=
          (geom_sum_mul_neg w⁻¹ K).trans (by ring)
        have h1mw_ne : 1 - w⁻¹ ≠ 0 := sub_ne_zero.mpr hw_inv_ne1.symm
        rw [show ∑ x ∈ Finset.range K, (w⁻¹) ^ x = (1 - (w⁻¹) ^ K) / (1 - w⁻¹) from eq_div_iff h1mw_ne |>.mpr hgeom2]
        rw [zpow_neg, zpow_natCast, inv_pow]
        field_simp [hw0, sub_ne_zero.mpr hw_ne1]
      have hsum2 : (∑ n ∈ Finset.Icc 1 K, ZMod.stdAddChar (-((((q - h : ℕ) : ZMod q) * (n : ZMod q))))) =
          (1 - w ^ K) / (w⁻¹ - 1) := by
        have hz : ∀ n : ℕ, ZMod.stdAddChar (-((((q - h : ℕ) : ZMod q) * (n : ZMod q)))) = w ^ n := by
          intro n
          have hcoe : -((((q - h : ℕ) : ZMod q) * (n : ZMod q))) = (((h : ℤ) * (n : ℤ) : ℤ) : ZMod q) := by
            rw [Nat.cast_sub hh_le_q, ZMod.natCast_self, zero_sub]
            push_cast; ring
          rw [hcoe, ZMod.stdAddChar_coe]
          dsimp [w]
          rw [← Complex.exp_nat_mul]
          congr 1; dsimp [θ]; push_cast; ring
        simp_rw [hz]
        have hIco : Finset.Icc 1 K = Finset.Ico 1 (1 + K) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hIco, Finset.sum_Ico_eq_sum_range]
        have hsub : 1 + K - 1 = K := by omega
        rw [hsub]
        have hgeom : (∑ x ∈ Finset.range K, w ^ (1 + x)) = w * ∑ x ∈ Finset.range K, w ^ x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by rw [pow_add, pow_one]
        rw [hgeom]
        have hw0 : w ≠ 0 := Complex.exp_ne_zero _
        have hgeom2 : (∑ x ∈ Finset.range K, w ^ x) * (1 - w) = 1 - w ^ K :=
          (geom_sum_mul_neg w K).trans (by ring)
        have h1mw_ne : 1 - w ≠ 0 := sub_ne_zero.mpr hw_ne1.symm
        rw [show ∑ x ∈ Finset.range K, w ^ x = (1 - w ^ K) / (1 - w) from eq_div_iff h1mw_ne |>.mpr hgeom2]
        field_simp [hw0, sub_ne_zero.mpr hw_inv_ne1]
      have hconj_inv : star ((1 : ℂ) / (w - 1) - 1 / ((θ : ℂ) * Complex.I)) =
          (1 : ℂ) / (w⁻¹ - 1) - 1 / (-(θ : ℂ) * Complex.I) := by
        have hw_conj : (starRingEnd ℂ) w = w⁻¹ := by
          dsimp [w]
          rw [← Complex.exp_conj, ← Complex.exp_neg]
          congr 1
          simp [Complex.conj_I]
        change (starRingEnd ℂ) ((1 : ℂ) / (w - 1) - 1 / ((θ : ℂ) * Complex.I)) =
          (1 : ℂ) / (w⁻¹ - 1) - 1 / (-(θ : ℂ) * Complex.I)
        simp only [map_sub, map_div₀, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I, hw_conj]
        ring
      have herr1 : ‖(1 : ℂ) / (w - 1) - 1 / ((θ : ℂ) * Complex.I)‖ ≤ 2 :=
        inv_cexp_sub_one_sub_inv_norm_le hθ0 hθpi
      have herr2 : ‖(1 : ℂ) / (w⁻¹ - 1) - 1 / (-(θ : ℂ) * Complex.I)‖ ≤ 2 := by
        rw [← hconj_inv]
        change ‖(starRingEnd ℂ) _‖ ≤ 2
        rw [Complex.norm_conj]
        exact herr1
      have hmain_id : ((1 - w ^ (-(K : ℤ))) / ((θ : ℂ) * Complex.I) +
          (1 - w ^ K) / (-(θ : ℂ) * Complex.I)) =
          ((((q : ℝ) / Real.pi : ℝ) : ℂ)) *
            ((Real.sin (2 * Real.pi * (h : ℝ) * (K : ℝ) / (q : ℝ)) / (h : ℝ) : ℝ) : ℂ) := by
        have hθ_ne : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ0.ne'
        have hsin_eq : w ^ K - w ^ (-(K : ℤ)) =
            2 * Complex.I * (Real.sin ((K : ℝ) * θ) : ℂ) := by
          have hwK : w ^ K = Complex.exp (((K : ℝ) * θ : ℝ) * Complex.I) := by
            dsimp [w]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
          have hwK' : w ^ (-(K : ℤ)) = Complex.exp (-(((K : ℝ) * θ : ℝ) * Complex.I)) := by
            dsimp [w]; rw [zpow_neg, zpow_natCast, ← Complex.exp_nat_mul, ← Complex.exp_neg]
            congr 1; push_cast; ring
          rw [hwK, hwK', Complex.ofReal_sin, Complex.sin]
          have ha1 : -(((K : ℝ) * θ : ℝ) * Complex.I) = -((((K : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by ring
          rw [ha1]
          field_simp [Complex.I_ne_zero]
          rw [Complex.I_sq]
          ring
        have hcomb : (1 - w ^ (-(K : ℤ))) / ((θ : ℂ) * Complex.I) +
            (1 - w ^ K) / (-(θ : ℂ) * Complex.I) =
            (w ^ K - w ^ (-(K : ℤ))) / ((θ : ℂ) * Complex.I) := by
          field_simp [hθ_ne, Complex.I_ne_zero]; ring
        rw [hcomb, hsin_eq]
        have hangle : (K : ℝ) * θ = 2 * Real.pi * (h : ℝ) * (K : ℝ) / (q : ℝ) := by
          dsimp [θ]; ring
        rw [hangle]
        have hh_ne : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast [θ]
        field_simp [Complex.I_ne_zero, hh_ne, hq_ne, hpi_ne]
      have hG_eq : G h = star (χ (h : ZMod q)) *
          ((1 - w ^ (-(K : ℤ))) / (w - 1) + (1 - w ^ K) / (w⁻¹ - 1)) := by
        dsimp [G]
        rw [hχ_neg_eq h hh_le_q, hχ_star h (Finset.mem_Icc.mpr ⟨hh1, by omega⟩), hsum1, hsum2]
        have hst : (starRingEnd ℂ) (χ (h : ZMod q)) = star (χ (h : ZMod q)) := rfl
        rw [hst]
        ring
      have hdiff_eq : G h - ((((q : ℝ) / Real.pi : ℝ) : ℂ)) * (star (χ (h : ZMod q)) *
            ((Real.sin (2 * Real.pi * (h : ℝ) * (K : ℝ) / (q : ℝ)) / (h : ℝ) : ℝ) : ℂ)) =
          star (χ (h : ZMod q)) *
            ((1 - w ^ (-(K : ℤ))) * ((1 : ℂ) / (w - 1) - 1 / ((θ : ℂ) * Complex.I)) +
             (1 - w ^ K) * ((1 : ℂ) / (w⁻¹ - 1) - 1 / (-(θ : ℂ) * Complex.I))) := by
        have hpull : ((((q : ℝ) / Real.pi : ℝ) : ℂ)) * (star (χ (h : ZMod q)) *
            ((Real.sin (2 * Real.pi * (h : ℝ) * (K : ℝ) / (q : ℝ)) / (h : ℝ) : ℝ) : ℂ)) =
          star (χ (h : ZMod q)) * (((((q : ℝ) / Real.pi : ℝ) : ℂ)) *
            ((Real.sin (2 * Real.pi * (h : ℝ) * (K : ℝ) / (q : ℝ)) / (h : ℝ) : ℝ) : ℂ)) := by ring
        rw [hG_eq, hpull, ← hmain_id]
        ring
      rw [hdiff_eq, norm_mul]
      change ‖(starRingEnd ℂ) (χ (h : ZMod q))‖ * _ ≤ 8
      rw [Complex.norm_conj]
      have hw_norm : ‖w‖ = 1 := by
        dsimp [w]; exact Complex.norm_exp_ofReal_mul_I θ
      have hwK_norm : ‖w ^ K‖ = 1 := by rw [norm_pow, hw_norm, one_pow]
      have hwK'_norm : ‖w ^ (-(K : ℤ))‖ = 1 := by rw [norm_zpow, hw_norm, one_zpow]
      have hb1 : ‖1 - w ^ (-(K : ℤ))‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one, hwK'_norm]; norm_num)
      have hb2 : ‖1 - w ^ K‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one, hwK_norm]; norm_num)
      have hsum_norm : ‖(1 - w ^ (-(K : ℤ))) * ((1 : ℂ) / (w - 1) - 1 / ((θ : ℂ) * Complex.I)) +
          (1 - w ^ K) * ((1 : ℂ) / (w⁻¹ - 1) - 1 / (-(θ : ℂ) * Complex.I))‖ ≤ 8 := by
        calc
          ‖_ + _‖ ≤ ‖(1 - w ^ (-(K : ℤ))) * _‖ + ‖(1 - w ^ K) * _‖ := norm_add_le _ _
          _ = ‖1 - w ^ (-(K : ℤ))‖ * ‖(1 : ℂ) / (w - 1) - 1 / ((θ : ℂ) * Complex.I)‖ +
              ‖1 - w ^ K‖ * ‖(1 : ℂ) / (w⁻¹ - 1) - 1 / (-(θ : ℂ) * Complex.I)‖ := by
                rw [norm_mul, norm_mul]
          _ ≤ 2 * 2 + 2 * 2 := add_le_add (mul_le_mul hb1 herr1 (norm_nonneg _) (by norm_num))
                (mul_le_mul hb2 herr2 (norm_nonneg _) (by norm_num))
          _ = 8 := by norm_num
      have hχ_norm : ‖χ (h : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
      simpa using mul_le_mul hχ_norm hsum_norm (norm_nonneg _) (by positivity)
    calc
      ∑ h ∈ Finset.Icc 1 H, ‖G h - _‖ ≤ ∑ _h ∈ Finset.Icc 1 H, (8 : ℝ) := Finset.sum_le_sum hterm
      _ = 8 * (H : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
          have : H + 1 - 1 = H := by omega
          rw [this, mul_comm]
  rw [hdecomp, norm_mul, hpref, hpair, hsplit_half]
  set MainSum := ∑ h ∈ Finset.Icc 1 H, star (χ (h : ZMod q)) *
    ((Real.sin (2 * Real.pi * (h : ℝ) * (K : ℝ) / (q : ℝ)) / (h : ℝ) : ℝ) : ℂ)
  have hnorm_in : ‖(∑ h ∈ Finset.Icc 1 H, G h) + ∑ h ∈ Finset.Icc (H + 1) half, G h‖ ≤
      ((q : ℝ) / Real.pi) * ‖MainSum‖ + 8 * (H : ℝ) +
        (q : ℝ) * (Real.log (Real.log (q : ℝ)) + 1) := by
    have h1 : ‖∑ h ∈ Finset.Icc 1 H, G h‖ ≤
        ‖((((q : ℝ) / Real.pi : ℝ) : ℂ)) * MainSum‖ +
        ‖(∑ h ∈ Finset.Icc 1 H, G h) - ((((q : ℝ) / Real.pi : ℝ) : ℂ)) * MainSum‖ := by
      have := norm_add_le (((((q : ℝ) / Real.pi : ℝ) : ℂ)) * MainSum)
        ((∑ h ∈ Finset.Icc 1 H, G h) - ((((q : ℝ) / Real.pi : ℝ) : ℂ)) * MainSum)
      simpa using this
    have h2 : ‖((((q : ℝ) / Real.pi : ℝ) : ℂ)) * MainSum‖ = ((q : ℝ) / Real.pi) * ‖MainSum‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h3 := norm_add_le (∑ h ∈ Finset.Icc 1 H, G h) (∑ h ∈ Finset.Icc (H + 1) half, G h)
    linarith
  have hsqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
  have hH_le_q : (H : ℝ) ≤ (q : ℝ) / 4 := by
    have h1 : (H : ℝ) ≤ (q : ℝ) / Real.log (q : ℝ) := Nat.floor_le (by positivity)
    exact h1.trans (div_le_div_of_nonneg_left hq_pos.le (by norm_num) hlogq_ge)
  have hloglog_nn : 0 ≤ Real.log (Real.log (q : ℝ)) :=
    Real.log_nonneg (by linarith)
  have hq_sq : (q : ℝ) / Real.sqrt (q : ℝ) = Real.sqrt (q : ℝ) := by
    rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hq_pos.le]
  calc
    (1 / Real.sqrt (q : ℝ)) * ‖(∑ h ∈ Finset.Icc 1 H, G h) + ∑ h ∈ Finset.Icc (H + 1) half, G h‖
      ≤ (1 / Real.sqrt (q : ℝ)) *
          (((q : ℝ) / Real.pi) * ‖MainSum‖ + 8 * (H : ℝ) +
            (q : ℝ) * (Real.log (Real.log (q : ℝ)) + 1)) := by gcongr
    _ = (Real.sqrt (q : ℝ) / Real.pi) * ‖MainSum‖ +
          8 * (H : ℝ) / Real.sqrt (q : ℝ) +
          Real.sqrt (q : ℝ) * (Real.log (Real.log (q : ℝ)) + 1) := by
          rw [mul_add, mul_add]
          congr 1
          · congr 1
            · calc
                1 / Real.sqrt (q : ℝ) * ((q : ℝ) / Real.pi * ‖MainSum‖)
                  = ((q : ℝ) / Real.sqrt (q : ℝ) / Real.pi) * ‖MainSum‖ := by ring
                _ = (Real.sqrt (q : ℝ) / Real.pi) * ‖MainSum‖ := by rw [hq_sq]
            · ring
          · calc
              1 / Real.sqrt (q : ℝ) * ((q : ℝ) * (Real.log (Real.log (q : ℝ)) + 1))
                = ((q : ℝ) / Real.sqrt (q : ℝ)) * (Real.log (Real.log (q : ℝ)) + 1) := by ring
              _ = Real.sqrt (q : ℝ) * (Real.log (Real.log (q : ℝ)) + 1) := by rw [hq_sq]
    _ ≤ (Real.sqrt (q : ℝ) / Real.pi) * ‖MainSum‖ +
          10 * Real.sqrt (q : ℝ) * (Real.log (Real.log (q : ℝ)) + 1) := by
          have h8 : 8 * (H : ℝ) / Real.sqrt (q : ℝ) ≤ 2 * Real.sqrt (q : ℝ) := by
            rw [div_le_iff₀ hsqrt_pos]
            calc
              8 * (H : ℝ) ≤ 8 * ((q : ℝ) / 4) := by linarith
              _ = 2 * (q : ℝ) := by ring
              _ = 2 * (Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)) := by rw [Real.mul_self_sqrt hq_pos.le]
              _ = 2 * Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) := by ring
          nlinarith

end

end Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars
