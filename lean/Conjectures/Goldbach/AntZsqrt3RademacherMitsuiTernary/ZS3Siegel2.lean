import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Arithmetic
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Lattice
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Characters
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3HeckeL1a
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3HeckeL1b
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3HeckeL2
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Kappa
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Siegel1b
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Siegel1

/-!
# ZS3Siegel2: the Estermann-Siegel lower bound for real Hecke characters of `ZS3 = ℤ[√3]`

Port of the template file QGold5Siegel2 (HECKE_DESIGN 3.6). Namespace `ZS3Mitsui`. Depends on
Mathlib, CosetLograngeAp, ZS3Arithmetic, ZS3Lattice, ZS3Characters, ZS3HeckeL1a, ZS3HeckeL1b,
ZS3HeckeL2, ZS3Kappa, ZS3Siegel1b and the template module QGold5Siegel1 (only for the field
free `QGold5Mitsui.signedTaylorCoeff_exp_ge`). It does NOT depend on ZS3SiegelWalfisz1.

## PUBLIC DECLARATIONS (exact statements; NO deviation from HECKE_DESIGN 3.6)

* `qFactorsThrough_iff_ker {d e : ZS3} (hd : d ≠ 0) (h : e ∣ d) (χ : QChar d) :
    qFactorsThrough χ e ↔
      ∀ u : (QMod d)ˣ, Units.map (qModMap h : QMod d →* QMod e) u = 1 → χ (u : QMod d) = 1`
* `qProdChar_ne_one {d1 d2 : ZS3} (hp1 : IsRep d1) (hp2 : IsRep d2)
    {χ1 : QChar d1} {χ2 : QChar d2}
    (hprim1 : qIsPrimitive χ1) (hprim2 : qIsPrimitive χ2)
    (hne : d1 ≠ d2 ∨ ∃ h : d1 = d2, h ▸ χ1 ≠ χ2)
    (hχ2_sq : χ2 ^ 2 = 1) :
    let D := toRep (d1 * d2)
    let hd1D : d1 ∣ D := (toRep_associated _).dvd_iff_dvd_right.mpr (dvd_mul_right d1 d2)
    let hd2D : d2 ∣ D := (toRep_associated _).dvd_iff_dvd_right.mpr (dvd_mul_left d2 d1)
    qChangeLevel hd1D χ1 * qChangeLevel hd2D χ2 ≠ 1`
* `qLFunction_ne_zero_at_one_of_real {d : ZS3} (hp : IsRep d) {χ : QChar d} {a : Bool}
    (hprim : qIsPrimitive χ) (hne : χ ≠ 1 ∨ a = true) (heps : qCharEval χ eta = 1)
    (hχ2 : χ ^ 2 = 1) : qLFunction χ a 0 1 ≠ 0`
* `qLFunction_quadratic_siegel {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ZS3), IsRep d → ∀ (χ : QChar d) (a : Bool),
      qIsPrimitive χ → qCharEval χ eta = 1 → (χ ≠ 1 ∨ a = true) → χ ^ 2 = 1 →
        c * ((qnorm d : ℝ) + 1) ^ (-ε) ≤ ‖qLFunction χ a 0 1‖`

`QuadraticSiegelProp` of ZS3SiegelWalfisz1 is the same statement with `ε` as an explicit bound
variable (`∀ ε : ℝ, 0 < ε → ε ≤ 1 → ...`); it is discharged by
`fun _ hε hε1 => qLFunction_quadratic_siegel hε hε1`.

## PRIVATE DECLARATIONS (not visible downstream; listed for orientation)

* `residue_polynomial_lower_5_4` (verbatim copy of the private template lemma).
* `zetaL_regularized_bound`, `zetaL_master_residue_lower`: the template's
  `qZeta_regularized_bound`, `qZeta_master_residue_lower`, stated for an ABSTRACT entire
  function `L : ℂ → ℂ` with `‖L s‖ ≤ 208` on `closedBall 2 (7/4)` and `L 1 = R0` (RECONCILE
  item 7), constants `208, 1664, 5200` (template `144, 1152, 3600`), hypothesis
  `hQA : 20 * (5200 * A) ≤ Q`, conclusion `... ≤ R0 * (P 1).re`.
* `qZeta_master`: the instance `L = chi12.LFunction`, packaged existentially
  (`∃ R0 β0, 0 < R0 ∧ β0 < 1 ∧ ∀ P b A Q β η, ... → ... ≤ R0 * (P 1).re`) so that the rational
  L-function occurs in no later statement.
* `psiChar_prod_eq`: `psiChar (χ0' * χ') (xor a0 a) 0 z = psiChar χ0 a0 0 z * psiChar χ a 0 z`
  on `IsRep z` for the level-changed product character.
* `qLFunction_quadratic_siegel_eventual`, `qLFunction_one_finite_lower_quadratic`: exactly the
  two private statements of HECKE_DESIGN 3.6.

## DIFFERENCES FROM THE TEMPLATE (QGold5Siegel2)

* Characters are pairs `(χ, a)` with hypothesis `χ ≠ 1 ∨ a = true`. The exceptional character
  `(χ0, a0)` may be the genus character `(1 : QChar 1, true)`; it is treated uniformly.
* Case 1: `D = toRep (d0 * d)`, `ψ12 = χ0' * χ'`, sign index `a12 = xor a0 a`; `ψ12 ≠ 1` by
  `qProdChar_ne_one` (different moduli), so `ψ12 ≠ 1 ∨ a12 = true` holds through the left
  disjunct. Positivity of the log coefficients: `Λ(z) (1 + ψ0(z)) (1 + ψ(z)) ≥ 0`.
  `A1 = 15360 ^ 3 * qnorm d0`, `Q0 = max (max 2 (20 * (5200 * A1))) (qnorm d0 + 1)`.
* Case 2: `A2 = 15360`; a zero at `1` is excluded by `qLFunction_ne_zero_at_one_of_real`.
* Finite range: the finite set is `qRepBall N` times characters times `Bool`; primitivity is
  part of the hypotheses (so `(1_d, true)` with `d ≠ 1` never occurs).
-/

namespace ZS3Mitsui

open scoped BigOperators Classical
open Complex Real MeasureTheory Filter Topology

noncomputable section

private lemma residue_polynomial_lower_5_4 {a : ℕ → ℝ} {R A Q z ε : ℝ}
    (hA : 0 ≤ A) (hQ : 2 ≤ Q) (hQA : 20 * A ≤ Q)
    (hz : 1 < z) (hz1 : z ≤ 9 / 8) (hzε : 50 * (z - 1) ≤ ε)
    (hb : ∀ n, |a n| ≤ (A * Q ^ 2) / (5 / 4 : ℝ) ^ n)
    (ha0 : 1 - R ≤ a 0) (ha : ∀ n, -R ≤ a n)
    (hv : (∑' n : ℕ, a n * z ^ n) ≤ R / (z - 1)) :
    ((z - 1) / (2 * z)) * Q ^ (-ε) ≤ R := by
  have hQ0 : 0 < Q := by linarith only [hQ]
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith only [hQ])
  have hz0 : 0 < z := by linarith only [hz]
  let N : ℕ := ⌈50 * Real.log Q⌉₊
  have hNlo : 50 * Real.log Q ≤ (N : ℝ) := Nat.le_ceil _
  have hNhi : (N : ℝ) < 50 * Real.log Q + 1 := Nat.ceil_lt_add_one (by positivity)
  have hN1 : 1 ≤ N := by
    have : 0 < (N : ℝ) := lt_of_lt_of_le (by positivity) hNlo
    exact Nat.one_le_iff_ne_zero.2 (by exact_mod_cast this.ne')
  have hρ : 0 ≤ z / (5 / 4 : ℝ) := by positivity
  have hρ1 : z / (5 / 4 : ℝ) ≤ 9 / 10 := by linarith only [hz1]
  have hlogρ : Real.log (9 / 10 : ℝ) ≤ -(1 / 10 : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 10)
    linarith only [this]
  have hdecay : (z / (5 / 4 : ℝ)) ^ N ≤ Q ^ (-5 : ℝ) := by
    calc (z / (5 / 4 : ℝ)) ^ N
        ≤ (9 / 10 : ℝ) ^ N := pow_le_pow_left₀ hρ hρ1 N
      _ = Real.exp (Real.log (9 / 10 : ℝ) * (N : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]
      _ ≤ Real.exp (-5 * Real.log Q) := by
          apply Real.exp_le_exp.2
          nlinarith only [hlogρ, hNlo, hlogQ]
      _ = Q ^ (-5 : ℝ) := by rw [Real.rpow_def_of_pos hQ0, mul_comm]
  have htail : (A * Q ^ 2) * (z / (5 / 4 : ℝ)) ^ N / (1 - z / (5 / 4 : ℝ)) ≤ 1 / 2 := by
    have hden : (1 / 10 : ℝ) ≤ 1 - z / (5 / 4 : ℝ) := by linarith only [hρ1]
    have hQ5 : Q ^ (-5 : ℝ) = (Q ^ 5)⁻¹ := by
      rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hQ0.le, Real.rpow_natCast]
    calc (A * Q ^ 2) * (z / (5 / 4 : ℝ)) ^ N / (1 - z / (5 / 4 : ℝ))
        ≤ (A * Q ^ 2) * Q ^ (-5 : ℝ) / (1 / 10 : ℝ) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hdecay (by positivity)) (by norm_num) hden
      _ = 10 * A / Q ^ 3 := by rw [hQ5]; field_simp [hQ0.ne']
      _ ≤ (Q / 2) / Q ^ 3 := div_le_div_of_nonneg_right (by linarith only [hQA]) (by positivity)
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ (pow_pos hQ0 3)]
          have : 1 ≤ Q ^ 2 := by nlinarith only [hQ]
          nlinarith only [hQ0, this]
  have hres := OAI.LargePrimeGaps.residue_lower_bound_of_taylor
    (by positivity : 0 ≤ A * Q ^ 2) (by norm_num : (0 : ℝ) < 5 / 4) hz
    (by linarith only [hz1]) hb ha0 ha hN1 hv htail
  have hzN : z ^ N ≤ z * Q ^ ε := by
    have hlogz : Real.log z ≤ z - 1 := Real.log_le_sub_one_of_pos hz0
    have hlogz_pos : 0 < Real.log z := Real.log_pos hz
    calc z ^ N
        = Real.exp (Real.log z * (N : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hz0]
      _ ≤ Real.exp (Real.log z * (50 * Real.log Q + 1)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hNhi.le hlogz_pos.le)
      _ = Real.exp (Real.log z) * Real.exp (50 * Real.log z * Real.log Q) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ z * Real.exp (ε * Real.log Q) := by
          rw [Real.exp_log hz0]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hz0.le
          nlinarith only [hlogz, hzε, hlogQ]
      _ = z * Q ^ ε := by rw [Real.rpow_def_of_pos hQ0, mul_comm (Real.log Q) ε]
  have hR_nn : 0 ≤ R := by
    have : 0 < (z - 1) / 2 := by linarith only [hz]
    have : 0 < R * z ^ N := lt_of_lt_of_le this hres
    exact le_of_lt (pos_of_mul_pos_left this (pow_nonneg hz0.le N))
  have hQeps_pos : 0 < Q ^ ε := Real.rpow_pos_of_pos hQ0 ε
  rw [Real.rpow_neg hQ0.le]
  calc ((z - 1) / (2 * z)) * (Q ^ ε)⁻¹
      = ((z - 1) / 2) / (z * Q ^ ε) := by field_simp [hz0.ne', hQeps_pos.ne']
    _ ≤ (R * z ^ N) / (z * Q ^ ε) := div_le_div_of_nonneg_right hres (by positivity)
    _ ≤ (R * (z * Q ^ ε)) / (z * Q ^ ε) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzN hR_nn) (by positivity)
    _ = R := mul_div_cancel_right₀ R (by positivity)

lemma qFactorsThrough_iff_ker {d e : ZS3} (hd : d ≠ 0) (h : e ∣ d) (χ : QChar d) :
    qFactorsThrough χ e ↔
      ∀ u : (QMod d)ˣ, Units.map (qModMap h : QMod d →* QMod e) u = 1 → χ (u : QMod d) = 1 := by
  constructor
  · rintro ⟨h', ψ, rfl⟩ u hu
    rw [qChangeLevel_apply_of_isUnit h' ψ u.isUnit]
    have hmap : qModMap h' (u : QMod d) = 1 := by
      have := congrArg Units.val hu
      simpa using this
    rw [hmap, map_one]
  · intro hker
    have hsurj := qModUnitsMap_surjective hd h
    let f : (QMod d)ˣ →* (QMod e)ˣ := Units.map (qModMap h : QMod d →* QMod e)
    have hwell : ∀ u1 u2 : (QMod d)ˣ, f u1 = f u2 → χ.toUnitHom u1 = χ.toUnitHom u2 := by
      intro u1 u2 heq
      have hker' : f (u1 * u2⁻¹) = 1 := by rw [map_mul, map_inv, heq, mul_inv_cancel]
      have hval : χ ((u1 * u2⁻¹ : (QMod d)ˣ) : QMod d) = 1 := hker _ hker'
      have hu : χ.toUnitHom (u1 * u2⁻¹) = 1 := by
        apply Units.ext
        rw [MulChar.coe_toUnitHom, hval, Units.val_one]
      rw [map_mul, map_inv, mul_inv_eq_one] at hu
      exact hu
    let φ : (QMod e)ˣ →* ℂˣ :=
      { toFun := fun v => χ.toUnitHom (Classical.choose (hsurj v))
        map_one' := by
          have h1 : f (Classical.choose (hsurj 1)) = f 1 := by
            rw [Classical.choose_spec (hsurj 1), map_one]
          rw [hwell _ _ h1, map_one]
        map_mul' := fun v1 v2 => by
          have hmul : f (Classical.choose (hsurj (v1 * v2))) =
              f (Classical.choose (hsurj v1) * Classical.choose (hsurj v2)) := by
            rw [Classical.choose_spec (hsurj (v1 * v2)), map_mul,
              Classical.choose_spec (hsurj v1), Classical.choose_spec (hsurj v2)]
          rw [hwell _ _ hmul, map_mul] }
    refine ⟨h, MulChar.ofUnitHom φ, ?_⟩
    ext u
    rw [qChangeLevel_apply_of_isUnit h (MulChar.ofUnitHom φ) u.isUnit]
    have hu_eq : ((f u : (QMod e)ˣ) : QMod e) = qModMap h (u : QMod d) := rfl
    rw [← hu_eq, ← MulChar.coe_toUnitHom (MulChar.ofUnitHom φ) (f u)]
    have hφ : MulChar.toUnitHom (MulChar.ofUnitHom φ) = φ :=
      MulChar.equivToUnitHom.apply_symm_apply φ
    rw [hφ]
    change χ (u : QMod d) = ((χ.toUnitHom (Classical.choose (hsurj (f u))) : ℂˣ) : ℂ)
    rw [MulChar.coe_toUnitHom]
    have h1 : f (Classical.choose (hsurj (f u))) = f u := Classical.choose_spec (hsurj (f u))
    have h2 := congrArg Units.val (hwell _ _ h1)
    exact (by simpa [MulChar.coe_toUnitHom] using h2.symm)

/-- Two distinct primitive characters on `IsRep` moduli have nontrivial product modulo `toRep (d1 * d2)`. -/
lemma qProdChar_ne_one {d1 d2 : ZS3} (hp1 : IsRep d1) (hp2 : IsRep d2)
    {χ1 : QChar d1} {χ2 : QChar d2}
    (hprim1 : qIsPrimitive χ1) (hprim2 : qIsPrimitive χ2)
    (hne : d1 ≠ d2 ∨ ∃ h : d1 = d2, h ▸ χ1 ≠ χ2)
    (hχ2_sq : χ2 ^ 2 = 1) :
    let D := toRep (d1 * d2)
    let hd1D : d1 ∣ D := (toRep_associated _).dvd_iff_dvd_right.mpr (dvd_mul_right d1 d2)
    let hd2D : d2 ∣ D := (toRep_associated _).dvd_iff_dvd_right.mpr (dvd_mul_left d2 d1)
    qChangeLevel hd1D χ1 * qChangeLevel hd2D χ2 ≠ 1 := by
  intro D hd1D hd2D hprod
  have hd1 : d1 ≠ 0 := hp1.ne_zero
  have hd2 : d2 ≠ 0 := hp2.ne_zero
  have hD : D ≠ 0 := (toRep_isRep (mul_ne_zero hd1 hd2)).ne_zero
  by_cases heq : d1 = d2
  · subst heq
    rcases hne with hne_d | ⟨_, hne_c⟩
    · exact hne_d rfl
    · have h12 : qChangeLevel hd1D (χ1 * χ2) = qChangeLevel hd1D 1 := by
        rw [qChangeLevel_one, ← hprod, qChangeLevel_mul]
      have hmul1 : χ1 * χ2 = 1 := qChangeLevel_injective hD hd1D h12
      have hχeq : χ1 = χ2 := by
        calc χ1 = χ1 * (χ2 ^ 2) := by rw [hχ2_sq, mul_one]
          _ = (χ1 * χ2) * χ2 := by rw [sq, mul_assoc]
          _ = χ2 := by rw [hmul1, one_mul]
      exact hne_c hχeq
  · have hnot_both : ¬ (d1 ∣ d2) ∨ ¬ (d2 ∣ d1) := by
      by_contra h; push Not at h
      have hass : Associated d1 d2 := associated_of_dvd_dvd h.1 h.2
      exact heq ((toRep_eq_of_isRep hp1).symm.trans
        ((toRep_eq_iff_associated.mpr hass).trans (toRep_eq_of_isRep hp2)))
    have haux : ∀ (a b : ZS3) (ha : a ≠ 0) (hb : b ≠ 0)
        (ψa : QChar a) (ψb : QChar b),
        qIsPrimitive ψa → ¬ (a ∣ b) →
        (∀ z : ZS3, IsCoprime z (a * b) → qCharEval ψa z * qCharEval ψb z = 1) → False := by
      intro a b ha hb ψa ψb hprima hnab htriv
      let e : ZS3 := toRep (EuclideanDomain.gcd a b)
      have hgcd_ne : EuclideanDomain.gcd a b ≠ 0 :=
        fun h0 => ha (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
      have he_prim : IsRep e := toRep_isRep hgcd_ne
      have hea : e ∣ a := (toRep_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left a b)
      have heb : e ∣ b := (toRep_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right a b)
      have hne_ea : e ≠ a := fun h => hnab (h ▸ heb)
      have hnot_fac : ¬ qFactorsThrough ψa e := fun hfac =>
        hne_ea (hprima.2 e ((mem_qDivisors ha).mpr ⟨he_prim, hea⟩) hfac)
      rw [qFactorsThrough_iff_ker ha hea] at hnot_fac
      push Not at hnot_fac
      rcases hnot_fac with ⟨u, hu_ker, hu_ne⟩
      rcases qModMk_surjective a (u : QMod a) with ⟨x, hx⟩
      have hx_cop_a : IsCoprime x a := isUnit_qModMk_iff.mp (hx ▸ u.isUnit)
      have hmk_e : qModMk e x = 1 := by
        have h1 : qModMap hea (u : QMod a) = 1 := by
          have := congrArg Units.val hu_ker; simpa using this
        rw [← hx, qModMap_mk] at h1; exact h1
      have he_dvd : e ∣ x - 1 := qModMk_eq_iff.mp (by rw [hmk_e, map_one])
      rcases he_dvd with ⟨t, ht⟩
      rcases (toRep_associated (EuclideanDomain.gcd a b)) with ⟨u0, hu0⟩
      have he_eq_gcd : e = EuclideanDomain.gcd a b * ((u0⁻¹ : ZS3ˣ) : ZS3) := by
        calc e = e * ((u0 : ZS3) * ((u0⁻¹ : ZS3ˣ) : ZS3)) := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
          _ = (e * (u0 : ZS3)) * ((u0⁻¹ : ZS3ˣ) : ZS3) := by ring
          _ = EuclideanDomain.gcd a b * ((u0⁻¹ : ZS3ˣ) : ZS3) := by rw [hu0]
      have hbez : EuclideanDomain.gcd a b =
          a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b :=
        EuclideanDomain.gcd_eq_gcd_ab a b
      let z0 : ZS3 :=
        1 + t * ((u0⁻¹ : ZS3ˣ) : ZS3) * (b * EuclideanDomain.gcdB a b)
      have hz0_mod_a : a ∣ z0 - x := by
        have h1 : z0 - x =
            -(t * ((u0⁻¹ : ZS3ˣ) : ZS3) * (a * EuclideanDomain.gcdA a b)) := by
          have hmul : e = (a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b) *
              ((u0⁻¹ : ZS3ˣ) : ZS3) := by
            rw [← hbez]; exact he_eq_gcd
          have hx_eq : x = 1 + e * t := by linear_combination ht
          dsimp [z0]; rw [hx_eq, hmul]; ring
        rw [h1]
        exact dvd_neg.mpr ⟨t * ((u0⁻¹ : ZS3ˣ) : ZS3) * EuclideanDomain.gcdA a b, by ring⟩
      have hz0_mod_b : b ∣ z0 - 1 := by
        have : z0 - 1 = b * (t * ((u0⁻¹ : ZS3ˣ) : ZS3) * EuclideanDomain.gcdB a b) := by
          dsimp [z0]; ring
        rw [this]; exact dvd_mul_right b _
      have hz0_cop_a : IsCoprime z0 a := by
        rw [← isUnit_qModMk_iff, qModMk_eq_iff.mpr hz0_mod_a, isUnit_qModMk_iff]
        exact hx_cop_a
      have hz0_cop_b : IsCoprime z0 b := by
        rw [← isUnit_qModMk_iff, qModMk_eq_iff.mpr hz0_mod_b, map_one]
        exact isUnit_one
      have hz0_cop_ab : IsCoprime z0 (a * b) := hz0_cop_a.mul_right hz0_cop_b
      have hψb_one : qCharEval ψb z0 = 1 := by
        unfold qCharEval; rw [qModMk_eq_iff.mpr hz0_mod_b, map_one, map_one]
      have hψa_eq : qCharEval ψa z0 = ψa (u : QMod a) := by
        unfold qCharEval; rw [qModMk_eq_iff.mpr hz0_mod_a, hx]
      have h1 := htriv z0 hz0_cop_ab
      rw [hψb_one, mul_one, hψa_eq] at h1
      exact hu_ne h1
    have htriv_all : ∀ z : ZS3, IsCoprime z (d1 * d2) →
        qCharEval χ1 z * qCharEval χ2 z = 1 := by
      intro z hz
      have hzD : IsCoprime z D := by
        rcases toRep_associated (d1 * d2) with ⟨u, hu⟩
        rw [← hu] at hz
        exact hz.of_mul_right_left
      have h1 := congrArg (fun f : QChar D => qCharEval f z) hprod
      have hLHS : qCharEval (qChangeLevel hd1D χ1 * qChangeLevel hd2D χ2) z =
          qCharEval χ1 z * qCharEval χ2 z := by
        change (qChangeLevel hd1D χ1 * qChangeLevel hd2D χ2) (qModMk D z) = _
        rw [MulChar.mul_apply]
        change qCharEval (qChangeLevel hd1D χ1) z * qCharEval (qChangeLevel hd2D χ2) z = _
        rw [qChangeLevel_eval_of_isCoprime hd1D χ1 hzD, qChangeLevel_eval_of_isCoprime hd2D χ2 hzD]
      have hRHS : qCharEval (1 : QChar D) z = 1 :=
        MulChar.one_apply (isUnit_qModMk_iff.mpr hzD)
      rw [hLHS, hRHS] at h1
      exact h1
    rcases hnot_both with h1 | h2
    · exact haux d1 d2 hd1 hd2 χ1 χ2 hprim1 h1 htriv_all
    · exact haux d2 d1 hd2 hd1 χ2 χ1 hprim2 h2 fun z hz => by
        rw [mul_comm]; exact htriv_all z (mul_comm d2 d1 ▸ hz)


/-- Nonvanishing at `s = 1` for every primitive real character `(χ, a, 0)` other than the trivial
one: either `χ ≠ 1` (Landau, ZS3Siegel1b) or `(χ, a) = (1 : QChar 1, true)` (genus character,
ZS3Kappa). -/
lemma qLFunction_ne_zero_at_one_of_real {d : ZS3} (hp : IsRep d) {χ : QChar d} {a : Bool}
    (hprim : qIsPrimitive χ) (hne : χ ≠ 1 ∨ a = true) (heps : qCharEval χ eta = 1)
    (hχ2 : χ ^ 2 = 1) :
    qLFunction χ a 0 1 ≠ 0 := by
  by_cases hχ : χ = 1
  · subst hχ
    obtain rfl := eq_one_of_qIsPrimitive_one hprim
    rcases hne with h | h
    · exact absurd rfl h
    · subst h
      exact qLFunction_kappa_one_ne_zero
  · exact qLFunction_ne_zero_at_one_of_quadratic hp.ne_zero hχ heps hχ2 a

/-- Core disk bound for `regularizedZetaProduct (L * P)` on `Metric.closedBall 2 (5/4)`; the
rational L-function is an abstract function `L` here. -/
private lemma zetaL_regularized_bound {L P : ℂ → ℂ} {B : ℝ}
    (hL : Differentiable ℂ L)
    (hLb : ∀ s ∈ Metric.closedBall (2 : ℂ) (7 / 4 : ℝ), ‖L s‖ ≤ 208)
    (hP : DifferentiableOn ℂ P {s : ℂ | 1 / 2 < s.re}) (_hB : 0 ≤ B)
    (hb : ∀ s ∈ Metric.closedBall (2 : ℂ) (11 / 8 : ℝ), ‖P s‖ ≤ B) :
    let Q : ℂ → ℂ := fun s => L s * P s
    let H : ℂ → ℂ := OAI.LargePrimeGaps.regularizedZetaProduct Q
    DiffContOnCl ℂ H (Metric.ball 2 (5 / 4 : ℝ)) ∧
      ∀ s ∈ Metric.sphere (2 : ℂ) (5 / 4 : ℝ), ‖H s‖ ≤ 5200 * B := by
  intro Q H
  have hQ_diff : DifferentiableOn ℂ Q {s : ℂ | 1 / 2 < s.re} := hL.differentiableOn.mul hP
  have hball_sub_re : ∀ s ∈ Metric.closedBall (2 : ℂ) (11 / 8 : ℝ), (1 / 2 : ℝ) < s.re := by
    intro s hs
    have hdist : ‖s - 2‖ ≤ 11 / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
    have h := Complex.re_le_norm (2 - s)
    rw [Complex.sub_re, norm_sub_rev] at h
    simp only [Complex.re_ofNat] at h
    linarith only [h, hdist]
  have h54_sub_118 : Metric.closedBall (2 : ℂ) (5 / 4 : ℝ) ⊆ Metric.closedBall (2 : ℂ) (11 / 8 : ℝ) :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have h118_sub_74 : Metric.closedBall (2 : ℂ) (11 / 8 : ℝ) ⊆ Metric.closedBall (2 : ℂ) (7 / 4 : ℝ) :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have hH_diff : DifferentiableOn ℂ H {s : ℂ | 1 / 2 < s.re} := by
    have hs1 : {s : ℂ | 1 / 2 < s.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℂ) ∈ {z : ℂ | (1 / 2 : ℝ) < z.re} by norm_num)
    have hd := (Complex.differentiableOn_dslope hs1).2 hQ_diff
    have hz : DifferentiableOn ℂ OAI.LargePrimeGaps.zetaRegular {s : ℂ | 1 / 2 < s.re} :=
      fun s hs => by
        change 1 / 2 < s.re at hs
        exact (OAI.LargePrimeGaps.zetaRegular_differentiableAt
          (by linarith only [hs])).differentiableWithinAt
    exact (hz.mul hQ_diff).add hd
  refine ⟨?_, ?_⟩
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num : (5 / 4 : ℝ) ≠ 0)]
    exact hH_diff.mono fun s hs => hball_sub_re s (h54_sub_118 hs)
  · intro s hs
    have hs_cb : s ∈ Metric.closedBall (2 : ℂ) (5 / 4 : ℝ) := Metric.sphere_subset_closedBall hs
    have hs_118 : s ∈ Metric.closedBall (2 : ℂ) (11 / 8 : ℝ) := h54_sub_118 hs_cb
    have hs_74 : s ∈ Metric.closedBall (2 : ℂ) (7 / 4 : ℝ) := h118_sub_74 hs_118
    have hs_dist2 : ‖s - 2‖ = 5 / 4 := by simpa [Metric.mem_sphere, dist_eq_norm] using hs
    have hs_dist1 : (1 / 4 : ℝ) ≤ ‖s - 1‖ := by
      have htri := norm_add_le (s - 1) (-1 : ℂ)
      rw [show (s - 1) + (-1 : ℂ) = s - 2 by ring, norm_neg, norm_one] at htri
      linarith only [htri, hs_dist2]
    have hs1 : s ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at hs_dist1; norm_num at hs_dist1
    have h1_118 : (1 : ℂ) ∈ Metric.closedBall (2 : ℂ) (11 / 8 : ℝ) := by
      norm_num [Metric.mem_closedBall, dist_eq_norm]
    have hchi_s : ‖L s‖ ≤ 208 := hLb s hs_74
    have hchi_1 : ‖L 1‖ ≤ 208 := hLb 1 (h118_sub_74 h1_118)
    have hQs : ‖Q s‖ ≤ 208 * B := by
      dsimp [Q]; rw [norm_mul]
      exact mul_le_mul hchi_s (hb s hs_118) (norm_nonneg _) (by norm_num)
    have hQ1 : ‖Q 1‖ ≤ 208 * B := by
      dsimp [Q]; rw [norm_mul]
      exact mul_le_mul hchi_1 (hb 1 h1_118) (norm_nonneg _) (by norm_num)
    have hzeta : ‖OAI.LargePrimeGaps.zetaRegular s‖ ≤ 17 :=
      OAI.LargePrimeGaps.zetaRegular_norm_le_seventeen hs_74
    have hdslope : ‖dslope Q 1 s‖ ≤ 1664 * B := by
      rw [dslope_of_ne Q hs1, slope_def_field, norm_div]
      calc ‖Q s - Q 1‖ / ‖s - 1‖
          ≤ (‖Q s‖ + ‖Q 1‖) / (1 / 4 : ℝ) :=
            div_le_div₀ (by positivity) (norm_sub_le _ _) (by norm_num) hs_dist1
        _ ≤ (208 * B + 208 * B) / (1 / 4 : ℝ) :=
            div_le_div_of_nonneg_right (by linarith only [hQs, hQ1]) (by norm_num)
        _ = 1664 * B := by ring
    dsimp [H, OAI.LargePrimeGaps.regularizedZetaProduct]
    calc ‖OAI.LargePrimeGaps.zetaRegular s * Q s + dslope Q 1 s‖
        ≤ ‖OAI.LargePrimeGaps.zetaRegular s‖ * ‖Q s‖ + ‖dslope Q 1 s‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ 17 * (208 * B) + 1664 * B :=
          (add_le_add (mul_le_mul hzeta hQs (norm_nonneg _) (by norm_num)) hdslope)
      _ = 5200 * B := by ring

set_option maxHeartbeats 600000 in
/-- Master residue lower bound for `ζ * L * P = exp(LSeries b)` with `P(β) ≥ 0`, for an abstract
entire function `L` with `L 1 = R0`. -/
private lemma zetaL_master_residue_lower {L P : ℂ → ℂ} {b : ℕ → ℂ} {R0 A Q β β0 η : ℝ}
    (hL : Differentiable ℂ L)
    (hLb : ∀ s ∈ Metric.closedBall (2 : ℂ) (7 / 4 : ℝ), ‖L s‖ ≤ 208)
    (hL1 : L 1 = (R0 : ℂ))
    (hβ0_neg : ∀ x : ℝ, β0 ≤ x → x < 1 →
      (riemannZeta (x : ℂ) * L (x : ℂ)).im = 0 ∧ (riemannZeta (x : ℂ) * L (x : ℂ)).re < 0)
    (hP_diff : DifferentiableOn ℂ P {s : ℂ | 1 / 2 < s.re})
    (hP_bnd : ∀ s ∈ Metric.closedBall (2 : ℂ) (11 / 8 : ℝ), ‖P s‖ ≤ A * Q ^ 2)
    (hP_im : ∀ x : ℝ, 1 / 2 < x → (P (x : ℂ)).im = 0)
    (hF_exp : ∀ s : ℂ, 1 < s.re → riemannZeta s * L s * P s = Complex.exp (LSeries b s))
    (hb_nn : ∀ n : ℕ, 0 ≤ (b n).re ∧ (b n).im = 0)
    (hb_absc : LSeries.abscissaOfAbsConv b < (2 : ℝ))
    (hA : 0 ≤ A) (hQ : 2 ≤ Q) (hQA : 20 * (5200 * A) ≤ Q)
    (hβ_lo : max (7 / 8 : ℝ) β0 ≤ β) (hβ_lt1 : β < 1) (hβη : 50 * (1 - β) ≤ η)
    (hPβ : 0 ≤ (P (β : ℂ)).re) :
    ((1 - β) / (2 * (2 - β))) * Q ^ (-η) ≤ R0 * (P 1).re := by
  let Qfun : ℂ → ℂ := fun s => L s * P s
  let H : ℂ → ℂ := OAI.LargePrimeGaps.regularizedZetaProduct Qfun
  let R : ℝ := R0 * (P 1).re
  have hQ1_eq : Qfun 1 = (R : ℂ) := by
    have hp_im1 : (P 1).im = 0 := by simpa using hP_im 1 (by norm_num)
    have hp : P 1 = ((P 1).re : ℂ) := Complex.ext rfl (by simp [hp_im1])
    dsimp [Qfun, R]
    rw [Complex.ofReal_mul, ← hL1, ← hp]
  have hH_bnd := zetaL_regularized_bound hL hLb hP_diff (by positivity : 0 ≤ A * Q ^ 2) hP_bnd
  have ha_bnd : ∀ n : ℕ, |OAI.LargePrimeGaps.signedTaylorCoeff H n| ≤
      ((5200 * A) * Q ^ 2) / (5 / 4 : ℝ) ^ n := by
    intro n
    have h := OAI.LargePrimeGaps.signedTaylorCoeff_norm_bound
      (by norm_num : (0 : ℝ) < 5 / 4) hH_bnd.1 hH_bnd.2 n
    simpa only [mul_assoc] using h
  open scoped ComplexOrder in
  have hb_co : ∀ n : ℕ, 0 ≤ b n := fun n => Complex.nonneg_iff.2 ⟨(hb_nn n).1, (hb_nn n).2.symm⟩
  have hG_an : AnalyticAt ℂ (LSeries b) 2 := LSeries_analyticOnNhd b 2 (by simpa using hb_absc)
  open scoped ComplexOrder in
  have hG_nn : ∀ n : ℕ, 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n (LSeries b) 2 :=
    fun n => LSeries.iteratedDeriv_alternating hb_co hb_absc n
  have hexp_ge := QGold5Mitsui.signedTaylorCoeff_exp_ge hG_an hG_nn
  have hH_ev : H =ᶠ[𝓝 (2 : ℂ)] fun s => Complex.exp (LSeries b s) - (R : ℂ) / (s - 1) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} by norm_num)] with s hs
    have hs0 : 0 < s.re := by linarith only [hs]
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs; norm_num at hs
    rw [show H s = riemannZeta s * Qfun s - Qfun 1 / (s - 1) from
      OAI.LargePrimeGaps.regularizedZetaProduct_eq hs0 hs1, hQ1_eq]
    have hmul : riemannZeta s * Qfun s = riemannZeta s * L s * P s := by dsimp [Qfun]; ring
    rw [hmul, hF_exp s hs]
  have hP_pole_an : AnalyticAt ℂ (fun s : ℂ => (R : ℂ) / (s - 1)) 2 :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
  have ha0 : 1 - R ≤ OAI.LargePrimeGaps.signedTaylorCoeff H 0 := by
    unfold OAI.LargePrimeGaps.signedTaylorCoeff
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero]
    rw [hH_ev.self_of_nhds]
    simp only [show (2 : ℂ) - 1 = 1 by norm_num, div_one, Complex.sub_re, Complex.ofReal_re]
    linarith only [hexp_ge.1.1]
  have ha_ge : ∀ n : ℕ, -R ≤ OAI.LargePrimeGaps.signedTaylorCoeff H n := by
    intro n
    have heq : OAI.LargePrimeGaps.signedTaylorCoeff H n =
        OAI.LargePrimeGaps.signedTaylorCoeff
          (fun s => Complex.exp (LSeries b s) - (R : ℂ) / (s - 1)) n := by
      unfold OAI.LargePrimeGaps.signedTaylorCoeff
      rw [hH_ev.iteratedDeriv_eq]
    have hexp_an : AnalyticAt ℂ (fun s => Complex.exp (LSeries b s)) 2 := hG_an.cexp
    rw [heq, OAI.LargePrimeGaps.signedTaylorCoeff_sub hexp_an hP_pole_an,
      OAI.LargePrimeGaps.signedTaylorCoeff_pole]
    have hnn : 0 ≤ OAI.LargePrimeGaps.signedTaylorCoeff (fun s => Complex.exp (LSeries b s)) n :=
      (OAI.LargePrimeGaps.signedTaylorCoeff_LSeries_nonneg hb_co hb_absc n).trans (hexp_ge.2.2 n)
    linarith only [hnn]
  let z : ℝ := 2 - β
  have hz1 : 1 < z := by dsimp [z]; linarith only [hβ_lt1]
  have hz98 : z ≤ 9 / 8 := by dsimp [z]; linarith only [le_max_left (7 / 8 : ℝ) β0, hβ_lo]
  have hz_sub : z - 1 = 1 - β := by dsimp [z]; ring
  have hsum := OAI.LargePrimeGaps.signedTaylorCoeff_hasSum hH_bnd.1.differentiableOn
    (z := z) (by rw [abs_of_pos (by linarith only [hz1])]; linarith only [hz98])
  have hval : ∑' n : ℕ, OAI.LargePrimeGaps.signedTaylorCoeff H n * z ^ n ≤ R / (z - 1) := by
    rw [hsum.tsum_eq, show (2 - z : ℝ) = β by dsimp [z]; ring]
    have hβ0' : 0 < (β : ℂ).re := by simp; linarith only [le_max_left (7 / 8 : ℝ) β0, hβ_lo]
    have hβ1' : (β : ℂ) ≠ 1 := by exact_mod_cast hβ_lt1.ne
    have hreg_eq : OAI.LargePrimeGaps.regularizedZetaProduct Qfun (β : ℂ) =
        riemannZeta (β : ℂ) * Qfun (β : ℂ) - Qfun 1 / ((β : ℂ) - 1) :=
      OAI.LargePrimeGaps.regularizedZetaProduct_eq hβ0' hβ1'
    change (OAI.LargePrimeGaps.regularizedZetaProduct Qfun (β : ℂ)).re ≤ R / (z - 1)
    rw [hreg_eq, hQ1_eq]
    have hqz_re := hβ0_neg β ((le_max_right (7 / 8 : ℝ) β0).trans hβ_lo) hβ_lt1
    have hprod_re : (riemannZeta (β : ℂ) * Qfun (β : ℂ)).re ≤ 0 := by
      have hmul : riemannZeta (β : ℂ) * Qfun (β : ℂ) =
          (riemannZeta (β : ℂ) * L (β : ℂ)) * P (β : ℂ) := by
        dsimp [Qfun]; ring
      rw [hmul, Complex.mul_re, hqz_re.1,
        hP_im β (by linarith only [le_max_left (7 / 8 : ℝ) β0, hβ_lo]), mul_zero, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hqz_re.2.le hPβ
    have hpole_re : ((R : ℂ) / ((β : ℂ) - 1)).re = -(R / (z - 1)) := by
      have : (R : ℂ) / ((β : ℂ) - 1) = ((-(R / (z - 1)) : ℝ) : ℂ) := by
        rw [hz_sub]; push_cast
        have hne : (β : ℂ) - 1 ≠ 0 := sub_ne_zero.2 hβ1'
        have hne' : (1 : ℂ) - (β : ℂ) ≠ 0 := by intro h; exact hne (by linear_combination -h)
        field_simp [hne, hne']; ring
      rw [this, Complex.ofReal_re]
    rw [Complex.sub_re, hpole_re]
    linarith only [hprod_re]
  have hres := residue_polynomial_lower_5_4 (ε := η) (by positivity : 0 ≤ 5200 * A) hQ hQA hz1 hz98
    (by rw [hz_sub]; exact hβη) ha_bnd ha0 ha_ge hval
  simpa only [hz_sub, z, R] using hres

/-- The master residue bound for `qZeta = ζ * L(·, chi12)`, packaged so that the rational
L-function does not occur in any later statement: `R0 = L(1, chi12) > 0`. -/
private lemma qZeta_master :
    ∃ R0 β0 : ℝ, 0 < R0 ∧ β0 < 1 ∧
      ∀ (P : ℂ → ℂ) (b : ℕ → ℂ) (A Q β η : ℝ),
        DifferentiableOn ℂ P {s : ℂ | 1 / 2 < s.re} →
        (∀ s ∈ Metric.closedBall (2 : ℂ) (11 / 8 : ℝ), ‖P s‖ ≤ A * Q ^ 2) →
        (∀ x : ℝ, 1 / 2 < x → (P (x : ℂ)).im = 0) →
        (∀ s : ℂ, 1 < s.re → qZeta s * P s = Complex.exp (LSeries b s)) →
        (∀ n : ℕ, 0 ≤ (b n).re ∧ (b n).im = 0) →
        LSeries.abscissaOfAbsConv b < (2 : ℝ) →
        0 ≤ A → 2 ≤ Q → 20 * (5200 * A) ≤ Q →
        max (7 / 8 : ℝ) β0 ≤ β → β < 1 → 50 * (1 - β) ≤ η →
        0 ≤ (P (β : ℂ)).re →
        ((1 - β) / (2 * (2 - β))) * Q ^ (-η) ≤ R0 * (P 1).re := by
  obtain ⟨β0, _hβ0_99, hβ0_lt1, hβ0_neg⟩ := qZeta_re_neg_near_one
  obtain ⟨R0, hR0⟩ : ∃ R0 : ℝ, chi12.LFunction 1 = (R0 : ℂ) :=
    ⟨(chi12.LFunction 1).re, Complex.ext rfl chi12_LFunction_one_pos.2⟩
  have hR0_pos : 0 < R0 := by
    have h := chi12_LFunction_one_pos.1
    rw [hR0, Complex.ofReal_re] at h
    exact h
  have hL : Differentiable ℂ (fun s : ℂ => chi12.LFunction s) :=
    DirichletCharacter.differentiable_LFunction chi12_ne_one
  have hLb : ∀ s ∈ Metric.closedBall (2 : ℂ) (7 / 4 : ℝ),
      ‖(fun s : ℂ => chi12.LFunction s) s‖ ≤ 208 := by
    intro s hs
    refine (OAI.LargePrimeGaps.LFunction_norm_polynomial chi12_ne_one hs).trans_eq ?_
    norm_num
  refine ⟨R0, β0, hR0_pos, hβ0_lt1, ?_⟩
  intro P b A Q β η hP_diff hP_bnd hP_im hF_exp hb_nn hb_absc hA hQ hQA hβ_lo hβ_lt1 hβη hPβ
  exact zetaL_master_residue_lower (L := fun s : ℂ => chi12.LFunction s) hL hLb hR0
    hβ0_neg hP_diff hP_bnd hP_im hF_exp hb_nn hb_absc hA hQ hQA hβ_lo hβ_lt1 hβη hPβ

/-- The Hecke character of a product of level-changed residue characters, with sign index
`xor a0 a`, is the product of the Hecke characters (on `IsRep` elements, `m = 0`). -/
private lemma psiChar_prod_eq {d0 d D : ZS3} (hD : D ≠ 0) (hd0 : d0 ≠ 0) (hd : d ≠ 0)
    (h0 : d0 ∣ D) (h1 : d ∣ D)
    (hcop : ∀ z : ZS3, IsCoprime z d0 → IsCoprime z d → IsCoprime z D)
    {χ0 : QChar d0} {χ : QChar d}
    (heps0 : qCharEval χ0 eta = 1) (heps : qCharEval χ eta = 1)
    (heps12 : qCharEval (qChangeLevel h0 χ0 * qChangeLevel h1 χ) eta = 1)
    (a0 a : Bool) {z : ZS3} (hz : IsRep z) :
    psiChar (qChangeLevel h0 χ0 * qChangeLevel h1 χ) (xor a0 a) 0 z =
      psiChar χ0 a0 0 z * psiChar χ a 0 z := by
  have hpos := hz.emb1_pos
  by_cases hc : IsCoprime z D
  · have heval : qCharEval (qChangeLevel h0 χ0 * qChangeLevel h1 χ) z =
        qCharEval χ0 z * qCharEval χ z := by
      change (qChangeLevel h0 χ0 * qChangeLevel h1 χ) (qModMk D z) = _
      rw [MulChar.mul_apply]
      change qCharEval (qChangeLevel h0 χ0) z * qCharEval (qChangeLevel h1 χ) z = _
      rw [qChangeLevel_eval_of_isCoprime h0 χ0 hc, qChangeLevel_eval_of_isCoprime h1 χ hc]
    have hsgn : sgnPow (xor a0 a) z = sgnPow a0 z * sgnPow a z := by
      have hsq := sgnPow_sq true hz.ne_zero
      cases a0 <;> cases a
      · simp only [Bool.xor_false, sgnPow_false, mul_one]
      · simp only [Bool.false_xor, sgnPow_false, one_mul]
      · simp only [Bool.xor_false, sgnPow_false, mul_one]
      · simp only [Bool.xor_self, sgnPow_false]
        rw [← sq, hsq]
    rw [psiChar_zero_of_eta_one hD heps12 (xor a0 a) hpos,
      psiChar_zero_of_eta_one hd0 heps0 a0 hpos, psiChar_zero_of_eta_one hd heps a hpos,
      heval, hsgn]
    ring
  · rw [psiChar_eq_zero_of_not_isCoprime _ _ _ hc]
    rcases not_and_or.mp (fun h : IsCoprime z d0 ∧ IsCoprime z d => hc (hcop z h.1 h.2))
      with h | h
    · rw [psiChar_eq_zero_of_not_isCoprime χ0 a0 0 h, zero_mul]
    · rw [psiChar_eq_zero_of_not_isCoprime χ a 0 h, mul_zero]

set_option maxHeartbeats 800000 in
/-- Eventual Estermann-Siegel lower bound for primitive real Hecke characters `(χ, a, 0)`. -/
private lemma qLFunction_quadratic_siegel_eventual {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c Q0 : ℝ, 0 < c ∧ 2 ≤ Q0 ∧
      ∀ (d : ZS3), IsRep d → ∀ (χ : QChar d) (a : Bool),
        qIsPrimitive χ → qCharEval χ eta = 1 → (χ ≠ 1 ∨ a = true) → χ ^ 2 = 1 →
        Q0 ≤ (qnorm d : ℝ) → c * (qnorm d : ℝ) ^ (-ε) ≤ ‖qLFunction χ a 0 1‖ := by
  obtain ⟨R0, β0, hR0_pos, hβ0_lt1, hmaster⟩ := qZeta_master
  let β_cut : ℝ := max (max (7 / 8 : ℝ) β0) (1 - ε / 100)
  have hβ_cut_lt1 : β_cut < 1 := max_lt (max_lt (by norm_num) hβ0_lt1) (by linarith only [hε])
  by_cases hex : ∃ (d0 : ZS3) (_hp0 : IsRep d0) (χ0 : QChar d0) (a0 : Bool),
      qIsPrimitive χ0 ∧ qCharEval χ0 eta = 1 ∧ (χ0 ≠ 1 ∨ a0 = true) ∧ χ0 ^ 2 = 1 ∧
      ∃ β : ℝ, β_cut ≤ β ∧ β < 1 ∧ qLFunction χ0 a0 0 (β : ℂ) = 0
  · -- Case 1: an exceptional zero β of (χ0, a0) mod d0 exists; use the biquadratic product
    rcases hex with ⟨d0, hp0, χ0, a0, hprim0, heps0, hne0, hχ0_sq, β, hβ_lo, hβ_lt1, hχ0_zero⟩
    have hd0 : d0 ≠ 0 := hp0.ne_zero
    obtain ⟨Ksp, hKsp_pos, hKsp⟩ := qLFunction_norm_small_power (ε := ε / 8)
      (by linarith only [hε]) (by linarith only [hε1])
    let A1 : ℝ := (15360 : ℝ) ^ 3 * (qnorm d0 : ℝ)
    let Q0 : ℝ := max (max (2 : ℝ) (20 * (5200 * A1))) ((qnorm d0 : ℝ) + 1)
    let Cdiv : ℝ := R0 * (‖qLFunction χ0 a0 0 1‖ + 1) * (Ksp * (81 * (qnorm d0 : ℝ)) ^ (ε / 4))
    let c : ℝ := ((1 - β) / (2 * (2 - β))) / Cdiv
    have hd0_pos : (0 : ℝ) < qnorm d0 := by exact_mod_cast (qnorm_pos_iff d0).mpr hd0
    have hCdiv_pos : 0 < Cdiv := by dsimp [Cdiv]; positivity
    have hc_pos : 0 < c := by
      have h1 : 0 < 1 - β := by linarith only [hβ_lt1]
      have h2 : 0 < 2 - β := by linarith only [hβ_lt1]
      dsimp [c]; positivity
    refine ⟨c, Q0, hc_pos, (le_max_left _ _).trans (le_max_left _ _), ?_⟩
    intro d hp χ a hprim heps hne hχ_sq hd_ge
    have hd : d ≠ 0 := hp.ne_zero
    have hd_gt_d0 : (qnorm d0 : ℝ) < (qnorm d : ℝ) := by
      have h := (le_max_right _ _).trans hd_ge; linarith only [h]
    have hd_ne_d0 : d0 ≠ d := fun h => by rw [h] at hd_gt_d0; exact lt_irrefl _ hd_gt_d0
    have hd_ge2 : (2 : ℝ) ≤ qnorm d := ((le_max_left _ _).trans (le_max_left _ _)).trans hd_ge
    have hd_geQA : 20 * (5200 * A1) ≤ (qnorm d : ℝ) :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hd_ge
    let D : ZS3 := toRep (d0 * d)
    have hD_ne : D ≠ 0 := (toRep_isRep (mul_ne_zero hd0 hd)).ne_zero
    have hd0D : d0 ∣ D := (toRep_associated _).dvd_iff_dvd_right.mpr (dvd_mul_right d0 d)
    have hdD : d ∣ D := (toRep_associated _).dvd_iff_dvd_right.mpr (dvd_mul_left d d0)
    let ψ12 : QChar D := qChangeLevel hd0D χ0 * qChangeLevel hdD χ
    let a12 : Bool := xor a0 a
    have hψ12_ne1 : ψ12 ≠ 1 :=
      qProdChar_ne_one hp0 hp hprim0 hprim (Or.inl hd_ne_d0) hχ_sq
    have hne12 : ψ12 ≠ 1 ∨ a12 = true := Or.inl hψ12_ne1
    have hψ12_eps : qCharEval ψ12 eta = 1 := by
      change (qChangeLevel hd0D χ0 * qChangeLevel hdD χ) (qModMk D eta) = 1
      rw [MulChar.mul_apply]
      change qCharEval (qChangeLevel hd0D χ0) eta * qCharEval (qChangeLevel hdD χ) eta = 1
      rw [qChangeLevel_eval_of_isCoprime hd0D χ0 (isCoprime_eta D),
        qChangeLevel_eval_of_isCoprime hdD χ (isCoprime_eta D), heps0, heps, one_mul]
    have hψ12_sq : ψ12 ^ 2 = 1 := by
      dsimp [ψ12]; rw [mul_pow]
      have h1 : qChangeLevel hd0D χ0 ^ 2 = 1 := by
        rw [sq, ← qChangeLevel_mul, ← sq, hχ0_sq, qChangeLevel_one]
      have h2 : qChangeLevel hdD χ ^ 2 = 1 := by
        rw [sq, ← qChangeLevel_mul, ← sq, hχ_sq, qChangeLevel_one]
      rw [h1, h2, one_mul]
    have hcopD : ∀ z : ZS3, IsCoprime z d0 → IsCoprime z d → IsCoprime z D := by
      intro z h0 h1
      have hz_mul : IsCoprime z (d0 * d) := h0.mul_right h1
      rcases toRep_associated (d0 * d) with ⟨u, hu⟩
      rw [← hu] at hz_mul
      exact hz_mul.of_mul_right_left
    have hprod : ∀ z : ZS3, IsRep z →
        psiChar ψ12 a12 0 z = psiChar χ0 a0 0 z * psiChar χ a 0 z := fun z hz =>
      psiChar_prod_eq hD_ne hd0 hd hd0D hdD hcopD heps0 heps hψ12_eps a0 a hz
    have hgnD : qnorm D = qnorm d0 * qnorm d := by dsimp [D]; rw [qnorm_toRep, qnorm_mul]
    let P : ℂ → ℂ := fun s => qLFunction χ0 a0 0 s * qLFunction χ a 0 s * qLFunction ψ12 a12 0 s
    let b : ℕ → ℂ := fun n =>
      qLogCoeff (1 : QChar 1) false 0 n + qLogCoeff χ0 a0 0 n + qLogCoeff χ a 0 n +
        qLogCoeff ψ12 a12 0 n
    have hP_diff : DifferentiableOn ℂ P {s : ℂ | 1 / 2 < s.re} := by
      intro s hs
      exact (((qLFunction_differentiableAt_half hd0 hne0 heps0 hs).mul
        (qLFunction_differentiableAt_half hd hne heps hs)).mul
        (qLFunction_differentiableAt_half hD_ne hne12 hψ12_eps hs)).differentiableWithinAt
    have hP_bnd : ∀ s ∈ Metric.closedBall (2 : ℂ) (11 / 8 : ℝ), ‖P s‖ ≤ A1 * (qnorm d : ℝ) ^ 2 := by
      intro s hs
      dsimp [P]; rw [norm_mul, norm_mul]
      have h0 := qLFunction_norm_closedBall hd0 hne0 heps0 hs
      have h1 := qLFunction_norm_closedBall hd hne heps hs
      have h2 := qLFunction_norm_closedBall hD_ne hne12 hψ12_eps hs
      rw [hgnD, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)] at h2
      have hmul : ‖qLFunction χ0 a0 0 s‖ * ‖qLFunction χ a 0 s‖ * ‖qLFunction ψ12 a12 0 s‖ ≤
          (15360 * Real.sqrt (qnorm d0 : ℝ)) * (15360 * Real.sqrt (qnorm d : ℝ)) *
            (15360 * (Real.sqrt (qnorm d0 : ℝ) * Real.sqrt (qnorm d : ℝ))) :=
        mul_le_mul (mul_le_mul h0 h1 (norm_nonneg _) (by positivity)) h2 (norm_nonneg _)
          (by positivity)
      refine hmul.trans ?_
      have hs0 : Real.sqrt (qnorm d0 : ℝ) * Real.sqrt (qnorm d0 : ℝ) = (qnorm d0 : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      have hs1 : Real.sqrt (qnorm d : ℝ) * Real.sqrt (qnorm d : ℝ) = (qnorm d : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      have heq : (15360 * Real.sqrt (qnorm d0 : ℝ)) * (15360 * Real.sqrt (qnorm d : ℝ)) *
            (15360 * (Real.sqrt (qnorm d0 : ℝ) * Real.sqrt (qnorm d : ℝ))) =
          A1 * (qnorm d : ℝ) := by
        dsimp [A1]
        calc (15360 * Real.sqrt (qnorm d0 : ℝ)) * (15360 * Real.sqrt (qnorm d : ℝ)) *
              (15360 * (Real.sqrt (qnorm d0 : ℝ) * Real.sqrt (qnorm d : ℝ)))
            = 15360 ^ 3 * (Real.sqrt (qnorm d0 : ℝ) * Real.sqrt (qnorm d0 : ℝ)) *
              (Real.sqrt (qnorm d : ℝ) * Real.sqrt (qnorm d : ℝ)) := by ring
          _ = 15360 ^ 3 * (qnorm d0 : ℝ) * (qnorm d : ℝ) := by rw [hs0, hs1]
      rw [heq]
      have hA1_nn : 0 ≤ A1 := by dsimp [A1]; positivity
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hd_ge2]) hA1_nn
    have hP_im : ∀ x : ℝ, 1 / 2 < x → (P (x : ℂ)).im = 0 := by
      intro x hx
      dsimp [P]
      have i0 := qLFunction_im_zero_of_quadratic hd0 hne0 heps0 hχ0_sq hx
      have i1 := qLFunction_im_zero_of_quadratic hd hne heps hχ_sq hx
      have i2 := qLFunction_im_zero_of_quadratic hD_ne hne12 hψ12_eps hψ12_sq hx
      simp [Complex.mul_im, i0, i1, i2]
    have hF_exp : ∀ s : ℂ, 1 < s.re → qZeta s * P s = Complex.exp (LSeries b s) := by
      intro s hs
      dsimp [P]
      rw [← LSeries_qRepCount_eq_qZeta hs,
        show (fun n => (qRepCount n : ℂ)) = qDirCoeff (1 : QChar 1) false 0 from
          funext fun n => (qDirCoeff_one_zero_modOne n).symm,
        qLFunction_eq_LSeries hd0 χ0 a0 0 hs, qLFunction_eq_LSeries hd χ a 0 hs,
        qLFunction_eq_LSeries hD_ne ψ12 a12 0 hs,
        LSeries_qDirCoeff_eq_exp_qLogCoeff one_ne_zero (1 : QChar 1) false 0 hs,
        LSeries_qDirCoeff_eq_exp_qLogCoeff hd0 χ0 a0 0 hs,
        LSeries_qDirCoeff_eq_exp_qLogCoeff hd χ a 0 hs,
        LSeries_qDirCoeff_eq_exp_qLogCoeff hD_ne ψ12 a12 0 hs]
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have s1 := LSeriesSummable_qLogCoeff one_ne_zero (1 : QChar 1) false 0 hs
      have s2 := LSeriesSummable_qLogCoeff hd0 χ0 a0 0 hs
      have s3 := LSeriesSummable_qLogCoeff hd χ a 0 hs
      have s4 := LSeriesSummable_qLogCoeff hD_ne ψ12 a12 0 hs
      have h12 := (LSeries_add s1 s2).symm
      have h123 := (LSeries_add (s1.add s2) s3).symm
      have h1234 := (LSeries_add ((s1.add s2).add s3) s4).symm
      rw [← add_assoc, ← add_assoc]
      calc LSeries (qLogCoeff (1 : QChar 1) false 0) s + LSeries (qLogCoeff χ0 a0 0) s +
              LSeries (qLogCoeff χ a 0) s + LSeries (qLogCoeff ψ12 a12 0) s
          = LSeries (qLogCoeff (1 : QChar 1) false 0 + qLogCoeff χ0 a0 0) s +
              LSeries (qLogCoeff χ a 0) s + LSeries (qLogCoeff ψ12 a12 0) s := by rw [h12]
        _ = LSeries (qLogCoeff (1 : QChar 1) false 0 + qLogCoeff χ0 a0 0 + qLogCoeff χ a 0) s +
              LSeries (qLogCoeff ψ12 a12 0) s := by rw [h123]
        _ = LSeries b s := h1234
    have hb_nn : ∀ n : ℕ, 0 ≤ (b n).re ∧ (b n).im = 0 := by
      intro n
      by_cases hn : n ≤ 1
      · have h0 : b n = 0 := by simp [b, qLogCoeff, hn]
        simp [h0]
      · have hb_eq : b n = (∑ z ∈ qRepNormSet n, (qLambda z : ℂ) *
            ((1 + psiChar χ0 a0 0 z) * (1 + psiChar χ a 0 z))) / (Real.log (n : ℝ) : ℂ) := by
          dsimp only [b, qLogCoeff]; simp only [ite_eq_right hn]
          rw [← add_div, ← add_div, ← add_div]
          congr 1
          unfold qPrimeCoeff
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z hz => ?_
          have hzr := (mem_qRepNormSet.mp hz).1
          rw [psiChar_one_modOne hzr.ne_zero, hprod z hzr]
          ring
        rw [hb_eq]
        refine qLambdaWeighted_div_log_nonneg (fun z _ => ?_) n
        obtain ⟨r0, i0⟩ := one_add_psiChar_re_nonneg hd0 heps0 hχ0_sq a0 z
        obtain ⟨r1, i1⟩ := one_add_psiChar_re_nonneg hd heps hχ_sq a z
        refine ⟨?_, ?_⟩
        · rw [Complex.mul_re, i0, i1, mul_zero, sub_zero]; exact mul_nonneg r0 r1
        · rw [Complex.mul_im, i0, i1, mul_zero, zero_mul, add_zero]
    have hb_absc : LSeries.abscissaOfAbsConv b < (2 : ℝ) := by
      have hle : LSeries.abscissaOfAbsConv b ≤ 1 := by
        refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun s hs => ?_
        exact (((LSeriesSummable_qLogCoeff one_ne_zero (1 : QChar 1) false 0 hs).add
          (LSeriesSummable_qLogCoeff hd0 χ0 a0 0 hs)).add
          (LSeriesSummable_qLogCoeff hd χ a 0 hs)).add
          (LSeriesSummable_qLogCoeff hD_ne ψ12 a12 0 hs)
      exact lt_of_le_of_lt hle (by exact_mod_cast (by norm_num : (1 : ℝ) < 2))
    have hPβ : 0 ≤ (P (β : ℂ)).re := by
      dsimp [P]; rw [hχ0_zero, zero_mul, zero_mul, Complex.zero_re]
    have hβ_lo' : max (7 / 8 : ℝ) β0 ≤ β := (le_max_left _ _).trans hβ_lo
    have hβε' : 50 * (1 - β) ≤ ε / 2 := by
      have : 1 - ε / 100 ≤ β := (le_max_right _ _).trans hβ_lo
      linarith only [this]
    have hres := hmaster P b A1 (qnorm d : ℝ) β (ε / 2) hP_diff hP_bnd hP_im hF_exp hb_nn hb_absc
      (by dsimp [A1]; positivity) hd_ge2 hd_geQA hβ_lo' hβ_lt1 hβε' hPβ
    have hψ12_bnd : ‖qLFunction ψ12 a12 0 1‖ ≤
        Ksp * (81 * (qnorm d0 : ℝ)) ^ (ε / 4) * (qnorm d : ℝ) ^ (ε / 2) := by
      have h1 := hKsp D hD_ne ψ12 a12 0 (Or.inl hψ12_ne1) 1 (by simp; linarith only [hε])
      rw [norm_one, show ((|(0 : ℤ)| : ℝ) + 1) ^ 2 = 1 by norm_num, mul_one,
        show (1 + 2 : ℝ) ^ 4 = 81 by norm_num, hgnD, Nat.cast_mul,
        show 2 * (ε / 8) = ε / 4 by ring,
        show (qnorm d0 : ℝ) * (qnorm d : ℝ) * 81 = (81 * (qnorm d0 : ℝ)) * (qnorm d : ℝ) by ring,
        Real.mul_rpow (by positivity) (Nat.cast_nonneg _), ← mul_assoc] at h1
      have hpow_d : (qnorm d : ℝ) ^ (ε / 4) ≤ (qnorm d : ℝ) ^ (ε / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hd_ge2]) (by linarith only [hε])
      exact h1.trans (mul_le_mul_of_nonneg_left hpow_d (by positivity))
    have hP1_le : R0 * (P 1).re ≤ Cdiv * (qnorm d : ℝ) ^ (ε / 2) * ‖qLFunction χ a 0 1‖ := by
      have hre_le : (P 1).re ≤ ‖P 1‖ := Complex.re_le_norm _
      have hP1_norm : ‖P 1‖ =
          ‖qLFunction χ0 a0 0 1‖ * ‖qLFunction χ a 0 1‖ * ‖qLFunction ψ12 a12 0 1‖ := by
        dsimp [P]; rw [norm_mul, norm_mul]
      calc R0 * (P 1).re
          ≤ R0 * (‖qLFunction χ0 a0 0 1‖ * ‖qLFunction χ a 0 1‖ * ‖qLFunction ψ12 a12 0 1‖) := by
            rw [← hP1_norm]; exact mul_le_mul_of_nonneg_left hre_le hR0_pos.le
        _ ≤ R0 * ((‖qLFunction χ0 a0 0 1‖ + 1) * ‖qLFunction χ a 0 1‖ *
              (Ksp * (81 * (qnorm d0 : ℝ)) ^ (ε / 4) * (qnorm d : ℝ) ^ (ε / 2))) := by
            refine mul_le_mul_of_nonneg_left ?_ hR0_pos.le
            refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only) (norm_nonneg _))
              hψ12_bnd (norm_nonneg _) (by positivity)
        _ = Cdiv * (qnorm d : ℝ) ^ (ε / 2) * ‖qLFunction χ a 0 1‖ := by dsimp [Cdiv]; ring
    have hnd_pos : (0 : ℝ) < qnorm d := by linarith only [hd_ge2]
    have hcomb := hres.trans hP1_le
    calc c * (qnorm d : ℝ) ^ (-ε)
        = (((1 - β) / (2 * (2 - β))) * (qnorm d : ℝ) ^ (-(ε / 2))) /
            (Cdiv * (qnorm d : ℝ) ^ (ε / 2)) := by
          have hrpow : (qnorm d : ℝ) ^ (-ε) =
              (qnorm d : ℝ) ^ (-(ε / 2)) / (qnorm d : ℝ) ^ (ε / 2) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hnd_pos.le, ← Real.rpow_add hnd_pos]
            congr 1; ring
          dsimp only [c]; rw [hrpow, div_mul_div_comm]
      _ ≤ (Cdiv * (qnorm d : ℝ) ^ (ε / 2) * ‖qLFunction χ a 0 1‖) /
            (Cdiv * (qnorm d : ℝ) ^ (ε / 2)) :=
          div_le_div_of_nonneg_right hcomb (by positivity)
      _ = ‖qLFunction χ a 0 1‖ := mul_div_cancel_left₀ _ (by positivity)
  · -- Case 2: no primitive real character (χ0, a0) has a real zero in [β_cut, 1)
    have hex' : ∀ (d0 : ZS3), IsRep d0 → ∀ (χ0 : QChar d0) (a0 : Bool),
        qIsPrimitive χ0 → qCharEval χ0 eta = 1 → (χ0 ≠ 1 ∨ a0 = true) → χ0 ^ 2 = 1 →
        ∀ β : ℝ, β_cut ≤ β → β < 1 → qLFunction χ0 a0 0 (β : ℂ) ≠ 0 :=
      fun d0 hp0 χ0 a0 h1 h2 h3 h4 β hb1 hb2 hz =>
        hex ⟨d0, hp0, χ0, a0, h1, h2, h3, h4, β, hb1, hb2, hz⟩
    let A2 : ℝ := 15360
    let Q0 : ℝ := max (2 : ℝ) (20 * (5200 * A2))
    let c : ℝ := ((1 - β_cut) / (2 * (2 - β_cut))) / R0
    have hc_pos : 0 < c := by
      have h1 : 0 < 1 - β_cut := by linarith only [hβ_cut_lt1]
      have h2 : 0 < 2 - β_cut := by linarith only [hβ_cut_lt1]
      dsimp [c]; positivity
    refine ⟨c, Q0, hc_pos, le_max_left _ _, ?_⟩
    intro d hp χ a hprim heps hne hχ_sq hd_ge
    have hd : d ≠ 0 := hp.ne_zero
    have hd_ge2 : (2 : ℝ) ≤ qnorm d := (le_max_left _ _).trans hd_ge
    have hd_geQA : 20 * (5200 * A2) ≤ (qnorm d : ℝ) := (le_max_right _ _).trans hd_ge
    let b : ℕ → ℂ := fun n => qLogCoeff (1 : QChar 1) false 0 n + qLogCoeff χ a 0 n
    have hP_diff : DifferentiableOn ℂ (qLFunction χ a 0) {s : ℂ | 1 / 2 < s.re} :=
      fun s hs => (qLFunction_differentiableAt_half hd hne heps hs).differentiableWithinAt
    have hP_bnd : ∀ s ∈ Metric.closedBall (2 : ℂ) (11 / 8 : ℝ),
        ‖qLFunction χ a 0 s‖ ≤ A2 * (qnorm d : ℝ) ^ 2 := by
      intro s hs
      have h1 := qLFunction_norm_closedBall hd hne heps hs
      have hsq : Real.sqrt (qnorm d : ℝ) ≤ (qnorm d : ℝ) ^ 2 := by
        have hle1 : Real.sqrt (qnorm d : ℝ) ≤ (qnorm d : ℝ) := by
          rw [Real.sqrt_le_iff]; exact ⟨by linarith only [hd_ge2], by nlinarith only [hd_ge2]⟩
        nlinarith only [hle1, hd_ge2]
      dsimp [A2]; nlinarith only [h1, hsq]
    have hP_im : ∀ x : ℝ, 1 / 2 < x → (qLFunction χ a 0 (x : ℂ)).im = 0 :=
      fun x hx => qLFunction_im_zero_of_quadratic hd hne heps hχ_sq hx
    have hF_exp : ∀ s : ℂ, 1 < s.re →
        qZeta s * qLFunction χ a 0 s = Complex.exp (LSeries b s) :=
      fun s hs => qZeta_mul_qLFunction_eq_exp hd χ a hs
    have hb_nn : ∀ n : ℕ, 0 ≤ (b n).re ∧ (b n).im = 0 :=
      fun n => qLogCoeff_one_add_nonneg hd heps hχ_sq a n
    have hb_absc : LSeries.abscissaOfAbsConv b < (2 : ℝ) :=
      abscissa_qLogCoeff_one_add_lt_two hd χ a
    have hPβ : 0 ≤ (qLFunction χ a 0 (β_cut : ℂ)).re := by
      by_contra hneg
      have hneg' : (qLFunction χ a 0 (β_cut : ℂ)).re < 0 := lt_of_not_ge hneg
      have h2_pos : 0 < (qLFunction χ a 0 ((2 : ℝ) : ℂ)).re :=
        qLFunction_re_pos_of_one_lt hd a heps hχ_sq (by norm_num)
      have hcont : ContinuousOn (fun x : ℝ => (qLFunction χ a 0 (x : ℂ)).re) (Set.Icc β_cut 2) := by
        intro x hx
        have hx_half : (1 / 2 : ℝ) < x := by
          have : (7 / 8 : ℝ) ≤ β_cut := (le_max_left _ _).trans (le_max_left _ _)
          linarith only [this, hx.1]
        have hd_c : DifferentiableAt ℂ (qLFunction χ a 0) (x : ℂ) :=
          qLFunction_differentiableAt_half hd hne heps (by simpa using hx_half)
        have hcomp : ContinuousAt (fun t : ℝ => (qLFunction χ a 0 (t : ℂ)).re) x :=
          Complex.continuous_re.continuousAt.comp
            (hd_c.continuousAt.comp Complex.continuous_ofReal.continuousAt)
        exact hcomp.continuousWithinAt
      have h0_mem : (0 : ℝ) ∈ Set.Icc ((qLFunction χ a 0 (β_cut : ℂ)).re)
          ((qLFunction χ a 0 ((2 : ℝ) : ℂ)).re) := ⟨hneg'.le, h2_pos.le⟩
      obtain ⟨x0, hx0_mem, hx0_zero⟩ :=
        intermediate_value_Icc (by linarith only [hβ_cut_lt1]) hcont h0_mem
      have hx0_half : (1 / 2 : ℝ) < x0 := by
        have : (7 / 8 : ℝ) ≤ β_cut := (le_max_left _ _).trans (le_max_left _ _)
        linarith only [this, hx0_mem.1]
      have hx0_c : qLFunction χ a 0 (x0 : ℂ) = 0 :=
        Complex.ext (by simpa using hx0_zero) (by simpa using hP_im x0 hx0_half)
      rcases lt_trichotomy x0 1 with hlt | rfl | hgt
      · exact hex' d hp χ a hprim heps hne hχ_sq x0 hx0_mem.1 hlt hx0_c
      · exact qLFunction_ne_zero_at_one_of_real hp hprim hne heps hχ_sq (by simpa using hx0_c)
      · have hpos := qLFunction_re_pos_of_one_lt hd a heps hχ_sq hgt
        dsimp only at hx0_zero; rw [hx0_zero] at hpos; exact lt_irrefl 0 hpos
    have hβ_lo' : max (7 / 8 : ℝ) β0 ≤ β_cut := le_max_left _ _
    have hβε' : 50 * (1 - β_cut) ≤ ε / 2 := by
      have : 1 - ε / 100 ≤ β_cut := le_max_right _ _; linarith only [this]
    have hres := hmaster (qLFunction χ a 0) b A2 (qnorm d : ℝ) β_cut (ε / 2) hP_diff hP_bnd hP_im
      hF_exp hb_nn hb_absc (by dsimp [A2]; norm_num) hd_ge2 hd_geQA hβ_lo' hβ_cut_lt1 hβε' hPβ
    have hre_le : (qLFunction χ a 0 1).re ≤ ‖qLFunction χ a 0 1‖ := Complex.re_le_norm _
    have hpow_le : (qnorm d : ℝ) ^ (-ε) ≤ (qnorm d : ℝ) ^ (-(ε / 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hd_ge2]) (by linarith only [hε])
    calc c * (qnorm d : ℝ) ^ (-ε)
        ≤ c * (qnorm d : ℝ) ^ (-(ε / 2)) := mul_le_mul_of_nonneg_left hpow_le hc_pos.le
      _ = (((1 - β_cut) / (2 * (2 - β_cut))) * (qnorm d : ℝ) ^ (-(ε / 2))) / R0 := by
          dsimp [c]; ring
      _ ≤ (R0 * (qLFunction χ a 0 1).re) / R0 := div_le_div_of_nonneg_right hres hR0_pos.le
      _ = (qLFunction χ a 0 1).re := mul_div_cancel_left₀ _ hR0_pos.ne'
      _ ≤ ‖qLFunction χ a 0 1‖ := hre_le

/-- Finite positive lower bound on `‖qLFunction χ a 0 1‖` for all primitive real nontrivial
`(χ, a)` of modulus norm at most `N`. -/
private lemma qLFunction_one_finite_lower_quadratic (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ZS3), IsRep d → qnorm d ≤ N →
      ∀ (χ : QChar d) (a : Bool), qIsPrimitive χ → qCharEval χ eta = 1 → (χ ≠ 1 ∨ a = true) →
        χ ^ 2 = 1 → c ≤ ‖qLFunction χ a 0 1‖ := by
  have hper_d : ∀ d ∈ qRepBall N, ∃ c : ℝ, 0 < c ∧
      ∀ (χ : QChar d) (a : Bool), qIsPrimitive χ → qCharEval χ eta = 1 → (χ ≠ 1 ∨ a = true) →
        χ ^ 2 = 1 → c ≤ ‖qLFunction χ a 0 1‖ := by
    intro d hd_mem
    have hp : IsRep d := (mem_qRepBall.mp hd_mem).1
    have hd : d ≠ 0 := hp.ne_zero
    let _ : Fintype (QChar d) := fintypeQChar hd
    let S : Finset (QChar d × Bool) :=
      Finset.univ.filter (fun q : QChar d × Bool =>
        qIsPrimitive q.1 ∧ qCharEval q.1 eta = 1 ∧ (q.1 ≠ 1 ∨ q.2 = true) ∧ q.1 ^ 2 = 1)
    obtain ⟨c, hc, hcb⟩ := OAI.LargePrimeGaps.finite_positive_lower S
      (fun q => ‖qLFunction q.1 q.2 0 1‖)
      (fun q hq => by
        rcases (Finset.mem_filter.mp hq).2 with ⟨hprim, heps, hne, hsq⟩
        exact norm_pos_iff.mpr (qLFunction_ne_zero_at_one_of_real hp hprim hne heps hsq))
    exact ⟨c, hc, fun χ a hprim heps hne hsq =>
      hcb (χ, a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprim, heps, hne, hsq⟩)⟩
  choose cd hcd_pos hcd_le using hper_d
  obtain ⟨c, hc, hcb⟩ := OAI.LargePrimeGaps.finite_positive_lower (qRepBall N).attach
    (fun d => cd d.1 d.2) (fun d _ => hcd_pos d.1 d.2)
  refine ⟨c, hc, fun d hp hdn χ a hprim heps hne hsq => ?_⟩
  have hmem : d ∈ qRepBall N := mem_qRepBall.mpr ⟨hp, hdn⟩
  exact (hcb ⟨d, hmem⟩ (Finset.mem_attach _ _)).trans (hcd_le d hmem χ a hprim heps hne hsq)

/-- **Estermann-Siegel theorem for the Hecke L-functions of `ZS3`**: for every `ε ∈ (0, 1]`
there is `c > 0` with `‖qLFunction χ a 0 1‖ ≥ c * (qnorm d + 1)^(-ε)` for all primitive real
characters `(χ, a, 0)` (`χ ^ 2 = 1`, `χ(eta) = 1`) modulo `IsRep d`, other than the trivial one;
the genus character `(1 : QChar 1, true, 0)` is included. -/
theorem qLFunction_quadratic_siegel {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ZS3), IsRep d → ∀ (χ : QChar d) (a : Bool),
      qIsPrimitive χ → qCharEval χ eta = 1 → (χ ≠ 1 ∨ a = true) → χ ^ 2 = 1 →
        c * ((qnorm d : ℝ) + 1) ^ (-ε) ≤ ‖qLFunction χ a 0 1‖ := by
  obtain ⟨c1, Q0, hc1_pos, _hQ0_ge2, hbig⟩ := qLFunction_quadratic_siegel_eventual hε hε1
  obtain ⟨c2, hc2_pos, hsmall⟩ := qLFunction_one_finite_lower_quadratic ⌈Q0⌉₊
  refine ⟨min c1 c2, lt_min hc1_pos hc2_pos, fun d hp χ a hprim heps hne hχ_sq => ?_⟩
  have hd : d ≠ 0 := hp.ne_zero
  have hd_ge1 : (1 : ℝ) ≤ qnorm d := by exact_mod_cast (qnorm_pos_iff d).mpr hd
  by_cases hQ : Q0 ≤ (qnorm d : ℝ)
  · have hpow : ((qnorm d : ℝ) + 1) ^ (-ε) ≤ (qnorm d : ℝ) ^ (-ε) :=
      Real.rpow_le_rpow_of_nonpos (by linarith only [hd_ge1]) (by linarith only)
        (by linarith only [hε])
    calc min c1 c2 * ((qnorm d : ℝ) + 1) ^ (-ε)
        ≤ c1 * ((qnorm d : ℝ) + 1) ^ (-ε) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (by positivity) _)
      _ ≤ c1 * (qnorm d : ℝ) ^ (-ε) := mul_le_mul_of_nonneg_left hpow hc1_pos.le
      _ ≤ ‖qLFunction χ a 0 1‖ := hbig d hp χ a hprim heps hne hχ_sq hQ
  · have hQ' : (qnorm d : ℝ) < Q0 := lt_of_not_ge hQ
    have hdn : qnorm d ≤ ⌈Q0⌉₊ := by
      have : (qnorm d : ℝ) ≤ (⌈Q0⌉₊ : ℝ) := hQ'.le.trans (Nat.le_ceil Q0)
      exact_mod_cast this
    have hpow : ((qnorm d : ℝ) + 1) ^ (-ε) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hd_ge1]) (by linarith only [hε])
    calc min c1 c2 * ((qnorm d : ℝ) + 1) ^ (-ε)
        ≤ min c1 c2 * 1 := mul_le_mul_of_nonneg_left hpow (lt_min hc1_pos hc2_pos).le
      _ = min c1 c2 := mul_one _
      _ ≤ c2 := min_le_right _ _
      _ ≤ ‖qLFunction χ a 0 1‖ := hsmall d hp hdn χ a hprim heps hne hχ_sq

end

end ZS3Mitsui
