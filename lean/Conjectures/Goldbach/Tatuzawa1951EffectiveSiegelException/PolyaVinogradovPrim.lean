import Mathlib

/-!
Self-contained Polya-Vinogradov inequality for primitive Dirichlet characters mod `q ≥ 2`.

Adapted from `PostgrhPolyaVinogradovBurgessShortChars/PolyaVinogradov.lean`
(goldbach-proofs, Apache 2.0).
-/

namespace Conjectures.Goldbach.Tatuzawa1951EffectiveSiegelExceptionAux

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

private lemma norm_sq_gaussSum_of_isPrimitive {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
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
      refine Finset.card_bij
        (fun x hx => (IsUnit.unit (by simpa using (Finset.mem_filter.mp hx).2)))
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
          simp [hj, hn1]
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

private lemma norm_gaussSum_of_isPrimitive {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt (N : ℝ) := by
  have hsq := norm_sq_gaussSum_of_isPrimitive hχ
  have hnn : 0 ≤ ‖gaussSum χ ZMod.stdAddChar‖ := norm_nonneg _
  rw [← Real.sqrt_sq hnn, hsq]

private lemma primitive_char_fourier_eq {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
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

private lemma norm_sum_stdAddChar_Icc_le {q a : ℕ} [NeZero q] (ha1 : 1 ≤ a) (haq : a < q)
    (M N : ℕ) :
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

private lemma sum_Icc_inv_le_log_add_one (H : ℕ) (hH : 1 ≤ H) :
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

theorem polya_vinogradov_primitive_local {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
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

end

end Conjectures.Goldbach.Tatuzawa1951EffectiveSiegelExceptionAux
