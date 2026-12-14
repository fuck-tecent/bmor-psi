import Mathlib
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Arithmetic
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Lattice
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Totient
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Shared
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Characters

/-!
# ZS3Characters: residue characters and Hecke characters of Z[sqrt 3]

Port of Sections 1-5 of the template QGold5Characters (Section 6, the character sums, is the
file ZS3CharSums). Namespace `ZS3Mitsui`; everything is inside one `noncomputable section`.
Names and statements follow HECKE_DESIGN 1.3 and 3.1.

## Differences from HECKE_DESIGN 3.1 and from the template
* No blueprint statement had to be changed: every declaration listed in HECKE_DESIGN 1.3 / 3.1
  for this file is present with the stated name and statement.
* NOT redeclared here (field free, used from the template module under their full names):
  `QGold5Mitsui.exists_unique_root_angle`, `QGold5Mitsui.angle_eq_of_exp_eq`,
  `QGold5Mitsui.hasEnoughRootsOfUnity_complex` (and, for ZS3CharSums,
  `QGold5Mitsui.norm_exp_I_sub_le`, `QGold5Mitsui.sum_range_exp_neg_eq_zero`). There is no
  `ZS3Mitsui` copy of these three names.
* The blueprint line `posAssoc_neg_of ...` was left unspecified; it is realised as
  `posAssoc_of_neg` and `posAssoc_neg` below.
* EXTRA declarations, not in the blueprint: `posAssoc_of_not_pos`, `posAssoc_zero`,
  `posAssoc_eq_or`, `posAssoc_ne_zero`, `isCoprime_posAssoc_iff`, `sgnPow_false`, `sgnPow_true`
  (both simp), `sgnPow_neg`, `psiChar_of_ne_zero` (the unfolding for `z ≠ 0`),
  `psiChar_of_isUnit_mul`, `psiChar_ne_zero_iff`.
* Template renamings: `epsUnit -> eta`, `epsModUnit -> etaModUnit`, `epsOrder -> etaOrder`,
  `isCoprime_epsUnit -> isCoprime_eta`, `qCharEval_epsUnit_pow_epsOrder ->
  qCharEval_eta_pow_etaOrder`, `toPrimary_mem_qConductorCandidates ->
  toRep_mem_qConductorCandidates`, `qConductor_isPrimary -> qConductor_isRep`,
  `psiChar_one -> psiChar_one_arg`, `psiChar_epsUnit -> psiChar_eta`,
  `psiChar_epsZpow(_mul) -> psiChar_etaZpow(_mul)`, `psiChar_toPrimary_of_isTP -> psiChar_toRep`,
  `psiChar_toPrimary_mul -> psiChar_toRep_mul`, `psiChar_zero_of_eps_one ->
  psiChar_zero_of_eta_one`, `psiChar_one_zero -> psiChar_one_false_zero`.
* `qIsPrimitive`, `qConductor`, `qConductorCandidates` use `IsRep` moduli / divisors (the
  `qDivisors` of ZS3Arithmetic) in place of the template's primary ones.
* `psiChar` takes the extra argument `a : Bool` and is NOT supported on the totally positive
  cone: it is defined on all of `ZS3`, vanishes only at `0` and off the elements coprime to `d`,
  and is invariant under all units. Hypotheses `IsTP` of the template lemmas became `z ≠ 0`
  (or nothing); see the list.
* `card_qMod` is proved with the ZS3Lattice counts (`card_qPrimaryBall_congruence_approx`,
  `card_qPrimaryBall_approx`, constants `80`, `20`); its statement is unchanged.
* `qTotient_natCast` refers to `qTotientNat` of ZS3Totient.

## Definitions (exact)
* `abbrev QMod (d : ZS3) := ZS3 ⧸ Ideal.span ({d} : Set ZS3)`
* `def qModMk (d : ZS3) : ZS3 →+* QMod d := Ideal.Quotient.mk (Ideal.span ({d} : Set ZS3))`
* `def fintypeQMod {d : ZS3} (hd : d ≠ 0) : Fintype (QMod d)` (from `finite_qMod`; use as a
  local `letI`), `def fintypeQChar {d : ZS3} (hd : d ≠ 0) : Fintype (QChar d)` likewise.
* `def qTotient (d : ZS3) : ℕ` := `0` if `d = 0`, else the cardinality of `(QMod d)ˣ`.
* `def qModMap {d1 d2 : ZS3} (h : d1 ∣ d2) : QMod d2 →+* QMod d1` (the quotient lift of
  `qModMk d1`).
* `abbrev QChar (d : ZS3) := MulChar (QMod d) ℂ`
* `def qCharEval {d : ZS3} (χ : QChar d) (z : ZS3) : ℂ := χ (qModMk d z)`
* `def qChangeLevel {d1 d2 : ZS3} (h : d1 ∣ d2) (χ : QChar d1) : QChar d2 :=
    MulChar.ofUnitHom (χ.toUnitHom.comp (Units.map (qModMap h : QMod d2 →* QMod d1)))`
* `def qFactorsThrough {d : ZS3} (χ : QChar d) (e : ZS3) : Prop :=
    ∃ h : e ∣ d, ∃ ψ : QChar e, χ = qChangeLevel h ψ`
* `def qIsPrimitive {d : ZS3} (χ : QChar d) : Prop :=
    IsRep d ∧ ∀ e ∈ qDivisors d, qFactorsThrough χ e → e = d`
* `def qConductorCandidates {d : ZS3} (χ : QChar d) : Finset ZS3 :=
    (qDivisors d).filter (fun e => qFactorsThrough χ e)`
* `def qConductor {d : ZS3} (hd : d ≠ 0) (χ : QChar d) : ZS3` (a candidate of minimal `qnorm`,
  chosen), `def qPrimitiveChar {d : ZS3} (hd : d ≠ 0) (χ : QChar d) : QChar (qConductor hd χ)`.
* `def etaModUnit (d : ZS3) : (QMod d)ˣ := (isUnit_eta.map (qModMk d : ZS3 →* QMod d)).unit`
* `def etaOrder (d : ZS3) : ℕ := orderOf (etaModUnit d)`
* `def charAngle {d : ZS3} (χ : QChar d) : ℝ` := `0` if `d = 0`, else `k / etaOrder d` with the
  `k < etaOrder d` of `QGold5Mitsui.exists_unique_root_angle` (verbatim template definition).
* `def sqFreq {d : ZS3} (χ : QChar d) (m : ℤ) : ℤ :=
    if 2 * charAngle χ < 1 then 2 * m else 2 * m + 1`
* `def posAssoc (z : ZS3) : ZS3 := if 0 < emb1 z then z else -z`
* `def sgnPow (a : Bool) (z : ZS3) : ℂ := if a then ((sgnN z : ℤ) : ℂ) else 1`
* `def psiChar {d : ZS3} (χ : QChar d) (a : Bool) (m : ℤ) (z : ZS3) : ℂ :=
    if z = 0 then 0 else qCharEval χ (posAssoc z) * sgnPow a z *
      Complex.exp (-(((2 * Real.pi * ((m : ℝ) + charAngle χ) * theta z : ℝ) : ℂ) * Complex.I))`

## Public declarations (signatures exactly as in the source; definitions as above)

Section 1: Quotient ring `QMod d`, finiteness, cardinality, and totient.
* `abbrev QMod (d : ZS3) := ZS3 ⧸ Ideal.span ({d} : Set ZS3)`
* `def qModMk (d : ZS3) : ZS3 →+* QMod d`
* `qModMk_surjective (d : ZS3) : Function.Surjective (qModMk d)`
* `qModMk_eq_iff {d x y : ZS3} : qModMk d x = qModMk d y ↔ d ∣ x - y`
* `qModMk_eq_zero_iff {d x : ZS3} : qModMk d x = 0 ↔ d ∣ x`
* `isUnit_qModMk_iff {d a : ZS3} : IsUnit (qModMk d a) ↔ IsCoprime a d`
* `qMod_subsingleton_of_isUnit {d : ZS3} (hd : IsUnit d) : Subsingleton (QMod d)`
* `dvd_natCast_qnorm (d : ZS3) : d ∣ ((qnorm d : ℕ) : ZS3)`
* `natCast_dvd_iff {q : ℕ} {x : ZS3} : (q : ZS3) ∣ x ↔ (q : ℤ) ∣ x.re ∧ (q : ℤ) ∣ x.im`
* `finite_qMod {d : ZS3} (hd : d ≠ 0) : Finite (QMod d)`
* `def fintypeQMod {d : ZS3} (hd : d ≠ 0) : Fintype (QMod d)`
* `card_qMod {d : ZS3} (hd : d ≠ 0) [Fintype (QMod d)] : Fintype.card (QMod d) = qnorm d`
* `def qTotient (d : ZS3) : ℕ`
* `card_qMod_units_eq_qTotient {d : ZS3} (hd : d ≠ 0) [Fintype (QMod d)ˣ] : Fintype.card (QMod d)ˣ =
    qTotient d`
* `qTotient_pos {d : ZS3} (hd : d ≠ 0) : 0 < qTotient d`
* `qTotient_le_qnorm {d : ZS3} (hd : d ≠ 0) : qTotient d ≤ qnorm d`
* `qTotient_natCast {q : ℕ} (hq : 1 ≤ q) : qTotient (q : ZS3) = qTotientNat q`

Section 2: Reduction maps `qModMap` and surjectivity on units.
* `def qModMap {d1 d2 : ZS3} (h : d1 ∣ d2) : QMod d2 →+* QMod d1`
* `qModMap_mk {d1 d2 : ZS3} (h : d1 ∣ d2) (a : ZS3) : qModMap h (qModMk d2 a) = qModMk d1 a`
* `qModMap_surjective {d1 d2 : ZS3} (h : d1 ∣ d2) : Function.Surjective (qModMap h)`
* `qModUnitsMap_surjective {d1 d2 : ZS3} (hd2 : d2 ≠ 0) (h : d1 ∣ d2) : Function.Surjective
    (Units.map (qModMap h : QMod d2 →* QMod d1))`

Section 3: Multiplicative characters `QChar d`, orthogonality, and conductors.
* `abbrev QChar (d : ZS3) := MulChar (QMod d) ℂ`
* `def qCharEval {d : ZS3} (χ : QChar d) (z : ZS3) : ℂ`
* `qCharEval_mul {d : ZS3} (χ : QChar d) (x y : ZS3) : qCharEval χ (x * y) = qCharEval χ x *
    qCharEval χ y`
* `qCharEval_one {d : ZS3} (χ : QChar d) : qCharEval χ 1 = 1`
* `qCharEval_eq_zero_of_not_isCoprime {d : ZS3} (χ : QChar d) {z : ZS3} (h : ¬ IsCoprime z d) :
    qCharEval χ z = 0`
* `qCharEval_ne_zero_iff {d : ZS3} (χ : QChar d) (z : ZS3) : qCharEval χ z ≠ 0 ↔ IsCoprime z d`
* `qCharEval_one_apply {d : ZS3} (z : ZS3) : qCharEval (1 : QChar d) z = if IsCoprime z d then 1
    else 0`
* `norm_qChar_apply {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (x : QMod d) : ‖χ x‖ = if IsUnit x then 1
    else 0`
* `norm_qChar_le_one {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (x : QMod d) : ‖χ x‖ ≤ 1`
* `norm_qCharEval_le_one {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (z : ZS3) : ‖qCharEval χ z‖ ≤ 1`
* `star_qChar_apply {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (x : QMod d) : starRingEnd ℂ (χ x) = χ⁻¹ x`
* `def fintypeQChar {d : ZS3} (hd : d ≠ 0) : Fintype (QChar d)`
* `card_qChar_eq_qTotient {d : ZS3} (hd : d ≠ 0) [Fintype (QChar d)] : Fintype.card (QChar d) =
    qTotient d`
* `sum_qChar_apply_eq_zero_of_ne_one {d : ZS3} [Fintype (QMod d)] {χ : QChar d} (hχ : χ ≠ 1) : ∑ x :
    QMod d, χ x = 0`
* `sum_qChar_apply {d : ZS3} (hd : d ≠ 0) [Fintype (QChar d)] (a : QMod d) : ∑ χ : QChar d, χ a = if
    a = 1 then (qTotient d : ℂ) else 0`
* `sum_qChar_eval_orthog {d : ZS3} (hd : d ≠ 0) [Fintype (QChar d)] {b : ZS3} (hb : IsCoprime b d)
    (x : ZS3) : ∑ χ : QChar d, starRingEnd ℂ (qCharEval χ b) * qCharEval χ x = if qModMk d x =
    qModMk d b then (qTotient d : ℂ) else 0`

Section 4: Level change, conductors, and primitivity.
* `def qChangeLevel {d1 d2 : ZS3} (h : d1 ∣ d2) (χ : QChar d1) : QChar d2`
* `qChangeLevel_apply_of_isUnit {d1 d2 : ZS3} (h : d1 ∣ d2) (χ : QChar d1) {x : QMod d2} (hx :
    IsUnit x) : qChangeLevel h χ x = χ (qModMap h x)`
* `qChangeLevel_eval_of_isCoprime {d1 d2 : ZS3} (h : d1 ∣ d2) (χ : QChar d1) {a : ZS3} (ha :
    IsCoprime a d2) : qCharEval (qChangeLevel h χ) a = qCharEval χ a`
* `qChangeLevel_one {d1 d2 : ZS3} (h : d1 ∣ d2) : qChangeLevel h (1 : QChar d1) = (1 : QChar d2)`
* `qChangeLevel_mul {d1 d2 : ZS3} (h : d1 ∣ d2) (χ1 χ2 : QChar d1) : qChangeLevel h (χ1 * χ2) =
    qChangeLevel h χ1 * qChangeLevel h χ2`
* `qChangeLevel_self {d : ZS3} (χ : QChar d) : qChangeLevel (dvd_refl d) χ = χ`
* `qChangeLevel_trans {d1 d2 d3 : ZS3} (h12 : d1 ∣ d2) (h23 : d2 ∣ d3) (χ : QChar d1) : qChangeLevel
    h23 (qChangeLevel h12 χ) = qChangeLevel (dvd_trans h12 h23) χ`
* `qChangeLevel_injective {d1 d2 : ZS3} (hd2 : d2 ≠ 0) (h : d1 ∣ d2) : Function.Injective
    (qChangeLevel h)`
* `def qFactorsThrough {d : ZS3} (χ : QChar d) (e : ZS3) : Prop`
* `def qIsPrimitive {d : ZS3} (χ : QChar d) : Prop`
* `def qConductorCandidates {d : ZS3} (χ : QChar d) : Finset ZS3`
* `toRep_mem_qConductorCandidates {d : ZS3} (hd : d ≠ 0) (χ : QChar d) : toRep d ∈
    qConductorCandidates χ`
* `def qConductor {d : ZS3} (hd : d ≠ 0) (χ : QChar d) : ZS3`
* `qConductor_mem_qDivisors {d : ZS3} (hd : d ≠ 0) (χ : QChar d) : qConductor hd χ ∈ qDivisors d`
* `qConductor_isRep {d : ZS3} (hd : d ≠ 0) (χ : QChar d) : IsRep (qConductor hd χ)`
* `qConductor_ne_zero {d : ZS3} (hd : d ≠ 0) (χ : QChar d) : qConductor hd χ ≠ 0`
* `qConductor_dvd {d : ZS3} (hd : d ≠ 0) (χ : QChar d) : qConductor hd χ ∣ d`
* `qConductor_factorsThrough {d : ZS3} (hd : d ≠ 0) (χ : QChar d) : qFactorsThrough χ (qConductor hd
    χ)`
* `qConductor_qnorm_min {d : ZS3} (hd : d ≠ 0) (χ : QChar d) {e : ZS3} (he : e ∈ qDivisors d) (hfac
    : qFactorsThrough χ e) : qnorm (qConductor hd χ) ≤ qnorm e`
* `def qPrimitiveChar {d : ZS3} (hd : d ≠ 0) (χ : QChar d) : QChar (qConductor hd χ)`
* `eq_qChangeLevel_qPrimitiveChar {d : ZS3} (hd : d ≠ 0) (χ : QChar d) : χ = qChangeLevel
    (qConductor_dvd hd χ) (qPrimitiveChar hd χ)`
* `qPrimitiveChar_isPrimitive {d : ZS3} (hd : d ≠ 0) (χ : QChar d) : qIsPrimitive (qPrimitiveChar hd
    χ)`
* `qPrimitiveChar_eval_of_isCoprime {d : ZS3} (hd : d ≠ 0) (χ : QChar d) {a : ZS3} (ha : IsCoprime a
    d) : qCharEval χ a = qCharEval (qPrimitiveChar hd χ) a`
* `qPrimitiveChar_ne_one {d : ZS3} (hd : d ≠ 0) {χ : QChar d} (hχ : χ ≠ 1) : qPrimitiveChar hd χ ≠
    1`
* `qIsPrimitive_one : qIsPrimitive (1 : QChar 1)`
* `eq_one_of_qIsPrimitive_one {d : ZS3} (h : qIsPrimitive (1 : QChar d)) : d = 1`

Section 5: Order of `eta`, `charAngle`, and Hecke characters `psiChar`.
* `def etaModUnit (d : ZS3) : (QMod d)ˣ`
* `etaModUnit_val (d : ZS3) : (etaModUnit d : QMod d) = qModMk d eta`
* `def etaOrder (d : ZS3) : ℕ := orderOf (etaModUnit d)`
* `etaOrder_pos {d : ZS3} (hd : d ≠ 0) : 0 < etaOrder d`
* `qCharEval_eta_pow_etaOrder {d : ZS3} (χ : QChar d) : qCharEval χ eta ^ etaOrder d = 1`
* `def charAngle {d : ZS3} (χ : QChar d) : ℝ`
* `charAngle_nonneg {d : ZS3} (χ : QChar d) : 0 ≤ charAngle χ`
* `charAngle_lt_one {d : ZS3} (χ : QChar d) : charAngle χ < 1`
* `exp_two_pi_I_charAngle {d : ZS3} (hd : d ≠ 0) (χ : QChar d) : Complex.exp (2 * Real.pi *
    Complex.I * (charAngle χ : ℂ)) = qCharEval χ eta`
* `charAngle_eq_zero_iff {d : ZS3} (hd : d ≠ 0) (χ : QChar d) : charAngle χ = 0 ↔ qCharEval χ eta =
    1`
* `isCoprime_eta (d : ZS3) : IsCoprime eta d`
* `charAngle_one {d : ZS3} (hd : d ≠ 0) : charAngle (1 : QChar d) = 0`
* `charAngle_changeLevel {d1 d2 : ZS3} (hd2 : d2 ≠ 0) (h : d1 ∣ d2) (χ : QChar d1) : charAngle
    (qChangeLevel h χ) = charAngle χ`
* `charAngle_sq {d : ZS3} (hd : d ≠ 0) (χ : QChar d) : charAngle (χ ^ 2) = if 2 * charAngle χ < 1
    then 2 * charAngle χ else 2 * charAngle χ - 1`
* `def sqFreq {d : ZS3} (χ : QChar d) (m : ℤ) : ℤ`
* `sqFreq_add_charAngle {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (m : ℤ) : ((sqFreq χ m : ℤ) : ℝ) +
    charAngle (χ ^ 2) = 2 * ((m : ℝ) + charAngle χ)`
* `sqFreq_abs_le {d : ZS3} (χ : QChar d) (m : ℤ) : |sqFreq χ m| ≤ 2 * |m| + 1`
* `sq_trivial_iff {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (m : ℤ) : (χ ^ 2 = 1 ∧ sqFreq χ m = 0) ↔ (χ ^
    2 = 1 ∧ qCharEval χ eta = 1 ∧ m = 0)`

Section 5b: `posAssoc`, `sgnPow` and the Hecke characters `psiChar χ a m`.
* `def posAssoc (z : ZS3) : ZS3 := if 0 < emb1 z then z else -z`
* `posAssoc_of_pos {z : ZS3} (hz : 0 < emb1 z) : posAssoc z = z`
* `posAssoc_of_not_pos {z : ZS3} (hz : ¬ 0 < emb1 z) : posAssoc z = -z`
* `posAssoc_of_neg {z : ZS3} (hz : emb1 z < 0) : posAssoc z = -z`
* `posAssoc_zero : posAssoc 0 = 0`
* `posAssoc_eq_or (z : ZS3) : posAssoc z = z ∨ posAssoc z = -z`
* `emb1_posAssoc_pos {z : ZS3} (hz : z ≠ 0) : 0 < emb1 (posAssoc z)`
* `posAssoc_ne_zero {z : ZS3} (hz : z ≠ 0) : posAssoc z ≠ 0`
* `posAssoc_neg {z : ZS3} (hz : z ≠ 0) : posAssoc (-z) = posAssoc z`
* `posAssoc_mul {x y : ZS3} (hx : x ≠ 0) (hy : y ≠ 0) : posAssoc (x * y) = posAssoc x * posAssoc y`
* `isCoprime_posAssoc_iff (z d : ZS3) : IsCoprime (posAssoc z) d ↔ IsCoprime z d`
* `def sgnPow (a : Bool) (z : ZS3) : ℂ := if a then ((sgnN z : ℤ) : ℂ) else 1`
* `sgnPow_false (z : ZS3) : sgnPow false z = 1`
* `sgnPow_true (z : ZS3) : sgnPow true z = ((sgnN z : ℤ) : ℂ)`
* `sgnPow_mul (a : Bool) (x y : ZS3) : sgnPow a (x * y) = sgnPow a x * sgnPow a y`
* `sgnPow_neg (a : Bool) (z : ZS3) : sgnPow a (-z) = sgnPow a z`
* `sgnPow_of_isTP (a : Bool) {z : ZS3} (hz : IsTP z) : sgnPow a z = 1`
* `sgnPow_sq (a : Bool) {z : ZS3} (hz : z ≠ 0) : sgnPow a z ^ 2 = 1`
* `norm_sgnPow (a : Bool) {z : ZS3} (hz : z ≠ 0) : ‖sgnPow a z‖ = 1`
* `def psiChar {d : ZS3} (χ : QChar d) (a : Bool) (m : ℤ) (z : ZS3) : ℂ`
* `psiChar_zero_arg {d : ZS3} (χ : QChar d) (a : Bool) (m : ℤ) : psiChar χ a m 0 = 0`
* `psiChar_of_ne_zero {d : ZS3} (χ : QChar d) (a : Bool) (m : ℤ) {z : ZS3} (hz : z ≠ 0) : psiChar χ
    a m z = qCharEval χ (posAssoc z) * sgnPow a z * Complex.exp (-(((2 * Real.pi * ((m : ℝ) +
    charAngle χ) * theta z : ℝ) : ℂ) * Complex.I))`
* `psiChar_of_emb1_pos {d : ZS3} (χ : QChar d) (a : Bool) (m : ℤ) {z : ZS3} (hz : 0 < emb1 z) :
    psiChar χ a m z = qCharEval χ z * sgnPow a z * Complex.exp (-(((2 * Real.pi * ((m : ℝ) +
    charAngle χ) * theta z : ℝ) : ℂ) * Complex.I))`
* `psiChar_of_isTP {d : ZS3} (χ : QChar d) (a : Bool) (m : ℤ) {z : ZS3} (hz : IsTP z) : psiChar χ a
    m z = qCharEval χ z * Complex.exp (-(((2 * Real.pi * ((m : ℝ) + charAngle χ) * theta z : ℝ) : ℂ)
    * Complex.I))`
* `psiChar_true {d : ZS3} (χ : QChar d) (m : ℤ) (z : ZS3) : psiChar χ true m z = ((sgnN z : ℤ) : ℂ)
    * psiChar χ false m z`
* `psiChar_neg {d : ZS3} (χ : QChar d) (a : Bool) (m : ℤ) (z : ZS3) : psiChar χ a m (-z) = psiChar χ
    a m z`
* `psiChar_one_arg {d : ZS3} (χ : QChar d) (a : Bool) (m : ℤ) : psiChar χ a m 1 = 1`
* `psiChar_mul {d : ZS3} (χ : QChar d) (a : Bool) (m : ℤ) {x y : ZS3} (hx : x ≠ 0) (hy : y ≠ 0) :
    psiChar χ a m (x * y) = psiChar χ a m x * psiChar χ a m y`
* `psiChar_eta {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) (m : ℤ) : psiChar χ a m eta = 1`
* `psiChar_etaZpow {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) (m : ℤ) (k : ℤ) : psiChar χ a m
    (etaZpow k) = 1`
* `psiChar_etaZpow_mul {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) (m : ℤ) (k : ℤ) (x : ZS3) :
    psiChar χ a m (etaZpow k * x) = psiChar χ a m x`
* `psiChar_of_associated {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) (m : ℤ) {x y : ZS3} (h :
    Associated x y) : psiChar χ a m x = psiChar χ a m y`
* `psiChar_of_isUnit_mul {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) (m : ℤ) {u : ZS3} (hu :
    IsUnit u) (x : ZS3) : psiChar χ a m (u * x) = psiChar χ a m x`
* `psiChar_toRep {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) (m : ℤ) (x : ZS3) : psiChar χ a m
    (toRep x) = psiChar χ a m x`
* `psiChar_toRep_mul {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) (m : ℤ) {x y : ZS3} (hx : x ≠
    0) (hy : y ≠ 0) : psiChar χ a m (toRep (x * y)) = psiChar χ a m x * psiChar χ a m y`
* `norm_psiChar_apply {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) (m : ℤ) {z : ZS3} (hz : z ≠ 0)
    : ‖psiChar χ a m z‖ = if IsCoprime z d then 1 else 0`
* `norm_psiChar_le_one {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) (m : ℤ) (z : ZS3) : ‖psiChar
    χ a m z‖ ≤ 1`
* `psiChar_eq_zero_of_not_isCoprime {d : ZS3} (χ : QChar d) (a : Bool) (m : ℤ) {z : ZS3} (h : ¬
    IsCoprime z d) : psiChar χ a m z = 0`
* `psiChar_ne_zero_iff {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) (m : ℤ) {z : ZS3} (hz : z ≠
    0) : psiChar χ a m z ≠ 0 ↔ IsCoprime z d`
* `psiChar_sq {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) (m : ℤ) (z : ZS3) : psiChar χ a m z ^
    2 = psiChar (χ ^ 2) false (sqFreq χ m) z`
* `psiChar_zero_of_eta_one {d : ZS3} (hd : d ≠ 0) {χ : QChar d} (heps : qCharEval χ eta = 1) (a :
    Bool) {z : ZS3} (hz : 0 < emb1 z) : psiChar χ a 0 z = qCharEval χ z * sgnPow a z`
* `psiChar_one_false_zero {d : ZS3} (hd : d ≠ 0) {z : ZS3} (hz : z ≠ 0) : psiChar (1 : QChar d)
    false 0 z = if IsCoprime z d then 1 else 0`
* `psiChar_changeLevel {d1 d2 : ZS3} (hd2 : d2 ≠ 0) (h : d1 ∣ d2) (χ : QChar d1) (a : Bool) (m : ℤ)
    {z : ZS3} (hz : IsCoprime z d2) : psiChar (qChangeLevel h χ) a m z = psiChar χ a m z`
* `psiChar_im_zero_of_quadratic {d : ZS3} (hd : d ≠ 0) {χ : QChar d} (heps : qCharEval χ eta = 1)
    (hχ2 : χ ^ 2 = 1) (a : Bool) (z : ZS3) : (psiChar χ a 0 z).im = 0`
* `psiChar_false_add_true {d : ZS3} (χ : QChar d) (m : ℤ) {z : ZS3} (hz : IsRep z) : psiChar χ false
    m z + psiChar χ true m z = if IsPrimary z then 2 * psiChar χ false m z else 0`
-/

namespace ZS3Mitsui

open scoped BigOperators Classical
open Complex Real Finset

noncomputable section

/-! ### Section 1: Quotient ring `QMod d`, finiteness, cardinality, and totient -/

/-- The quotient ring `ZS3 / (d)`. -/
abbrev QMod (d : ZS3) := ZS3 ⧸ Ideal.span ({d} : Set ZS3)

/-- Canonical ring homomorphism `ZS3 →+* QMod d`. -/
def qModMk (d : ZS3) : ZS3 →+* QMod d :=
  Ideal.Quotient.mk (Ideal.span ({d} : Set ZS3))

lemma qModMk_surjective (d : ZS3) : Function.Surjective (qModMk d) :=
  Ideal.Quotient.mk_surjective

lemma qModMk_eq_iff {d x y : ZS3} : qModMk d x = qModMk d y ↔ d ∣ x - y := by
  rw [qModMk, Ideal.Quotient.eq, Ideal.mem_span_singleton]

lemma qModMk_eq_zero_iff {d x : ZS3} : qModMk d x = 0 ↔ d ∣ x := by
  have h := qModMk_eq_iff (d := d) (x := x) (y := 0)
  simpa using h

lemma isUnit_qModMk_iff {d a : ZS3} : IsUnit (qModMk d a) ↔ IsCoprime a d := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨b, hb⟩ := qModMk_surjective d (u⁻¹ : (QMod d)ˣ).val
    have hmul : qModMk d (a * b) = qModMk d 1 := by
      rw [map_mul, map_one, hb, ← hu]
      exact u.mul_inv
    rw [qModMk_eq_iff] at hmul
    rcases hmul with ⟨k, hk⟩
    refine ⟨b, -k, ?_⟩
    calc b * a + -k * d = a * b - d * k := by ring
      _ = 1 := by rw [← hk]; ring
  · rintro ⟨b, c, hbc⟩
    refine isUnit_iff_exists_inv.mpr ⟨qModMk d b, ?_⟩
    rw [← map_mul, ← map_one (qModMk d), qModMk_eq_iff]
    refine ⟨-c, ?_⟩
    calc a * b - 1 = -(c * d) := by linear_combination hbc
      _ = d * (-c) := by ring

lemma qMod_subsingleton_of_isUnit {d : ZS3} (hd : IsUnit d) : Subsingleton (QMod d) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := qModMk_surjective d x
  obtain ⟨b, rfl⟩ := qModMk_surjective d y
  rw [qModMk_eq_iff]
  exact hd.dvd

lemma dvd_natCast_qnorm (d : ZS3) : d ∣ ((qnorm d : ℕ) : ZS3) := by
  have hmul : d * star d = (d.norm : ZS3) := zs3_mul_star d
  rcases Int.natAbs_eq d.norm with h | h
  · refine ⟨star d, ?_⟩
    have hc : ((qnorm d : ℕ) : ZS3) = (d.norm : ZS3) := by
      unfold qnorm
      rw [← Int.cast_natCast, ← h]
    rw [hc, hmul]
  · refine ⟨-star d, ?_⟩
    have hc : ((qnorm d : ℕ) : ZS3) = -(d.norm : ZS3) := by
      unfold qnorm
      have hi : (d.norm.natAbs : ℤ) = -d.norm := by omega
      rw [← Int.cast_natCast, hi, Int.cast_neg]
    rw [hc, mul_neg, hmul]

lemma natCast_dvd_iff {q : ℕ} {x : ZS3} :
    (q : ZS3) ∣ x ↔ (q : ℤ) ∣ x.re ∧ (q : ℤ) ∣ x.im := by
  have h := Zsqrtd.intCast_dvd (d := 3) (q : ℤ) x
  rwa [Int.cast_natCast] at h

lemma finite_qMod {d : ZS3} (hd : d ≠ 0) : Finite (QMod d) := by
  set n : ℕ := qnorm d
  have hn : 0 < n := (qnorm_pos_iff d).mpr hd
  have hsurj : Function.Surjective (fun p : Fin n × Fin n => qModMk d ⟨(p.1 : ℤ), (p.2 : ℤ)⟩) := by
    intro x
    obtain ⟨z, rfl⟩ := qModMk_surjective d x
    have h1 : 0 ≤ z.re % (n : ℤ) := Int.emod_nonneg z.re (by exact_mod_cast hn.ne')
    have h2 : z.re % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos z.re (by exact_mod_cast hn)
    have h3 : 0 ≤ z.im % (n : ℤ) := Int.emod_nonneg z.im (by exact_mod_cast hn.ne')
    have h4 : z.im % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos z.im (by exact_mod_cast hn)
    refine ⟨(⟨(z.re % (n : ℤ)).toNat, by omega⟩,
             ⟨(z.im % (n : ℤ)).toNat, by omega⟩), ?_⟩
    rw [qModMk_eq_iff]
    refine dvd_trans (dvd_natCast_qnorm d) ?_
    rw [natCast_dvd_iff]
    constructor
    · refine ⟨-(z.re / (n : ℤ)), ?_⟩
      simp only [Zsqrtd.re_sub]
      have hdiv := Int.mul_ediv_add_emod z.re (n : ℤ)
      have htn : (((z.re % (n : ℤ)).toNat : ℕ) : ℤ) = z.re % (n : ℤ) := by omega
      change (((z.re % (n : ℤ)).toNat : ℕ) : ℤ) - z.re = (n : ℤ) * -(z.re / (n : ℤ))
      rw [htn]; linear_combination hdiv
    · refine ⟨-(z.im / (n : ℤ)), ?_⟩
      simp only [Zsqrtd.im_sub]
      have hdiv := Int.mul_ediv_add_emod z.im (n : ℤ)
      have htn : (((z.im % (n : ℤ)).toNat : ℕ) : ℤ) = z.im % (n : ℤ) := by omega
      change (((z.im % (n : ℤ)).toNat : ℕ) : ℤ) - z.im = (n : ℤ) * -(z.im / (n : ℤ))
      rw [htn]; linear_combination hdiv
  exact Finite.of_surjective _ hsurj

/-- Fintype instance on `QMod d` for nonzero `d`. -/
def fintypeQMod {d : ZS3} (hd : d ≠ 0) : Fintype (QMod d) :=
  @Fintype.ofFinite _ (finite_qMod hd)

/-- Cardinality of `QMod d` equals `qnorm d`, via hyperbolic sector lattice counting. -/
lemma card_qMod {d : ZS3} (hd : d ≠ 0) [Fintype (QMod d)] :
    Fintype.card (QMod d) = qnorm d := by
  let C : ℕ := Fintype.card (QMod d)
  let N : ℕ := qnorm d
  let R0 : ℝ := Real.log etaR / (2 * Real.sqrt 3)
  have hNpos : 0 < N := (qnorm_pos_iff d).mpr hd
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hR0_pos : 0 < R0 := by
    dsimp [R0]; exact div_pos log_etaR_pos (by positivity [sqrt3_pos])
  have hdiff_bound : ∀ X : ℕ,
      |R0 * (X : ℝ) - (C : ℝ) * (R0 * ((X : ℝ) / (N : ℝ)))| ≤
        (80 * Real.sqrt (X : ℝ) + 20) +
        (C : ℝ) * (80 * Real.sqrt ((X : ℝ) / (N : ℝ)) + 20) := by
    intro X
    have hpart : ((qPrimaryBall X).card : ℝ) =
        ∑ a : QMod d, (((qPrimaryBall X).filter (fun z => qModMk d z = a)).card : ℝ) := by
      have hnat : (qPrimaryBall X).card =
          ∑ a : QMod d, ((qPrimaryBall X).filter (fun z => qModMk d z = a)).card := by
        simpa using (Finset.card_eq_sum_card_fiberwise
          (f := qModMk d) (s := qPrimaryBall X) (t := Finset.univ) (fun _ _ => Finset.mem_univ _))
      exact_mod_cast hnat
    have hsum_err :
        |((qPrimaryBall X).card : ℝ) - (C : ℝ) * (R0 * ((X : ℝ) / (N : ℝ)))| ≤
        (C : ℝ) * (80 * Real.sqrt ((X : ℝ) / (N : ℝ)) + 20) := by
      have hconst : (C : ℝ) * (R0 * ((X : ℝ) / (N : ℝ))) =
          ∑ _a : QMod d, (R0 * ((X : ℝ) / (N : ℝ))) := by simp [C]
      rw [hpart, hconst, ← Finset.sum_sub_distrib]
      calc |∑ a : QMod d, ((((qPrimaryBall X).filter (fun z => qModMk d z = a)).card : ℝ) -
              R0 * ((X : ℝ) / (N : ℝ)))|
          ≤ ∑ a : QMod d, |(((qPrimaryBall X).filter (fun z => qModMk d z = a)).card : ℝ) -
              R0 * ((X : ℝ) / (N : ℝ))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : QMod d, (80 * Real.sqrt ((X : ℝ) / (N : ℝ)) + 20) := by
            refine Finset.sum_le_sum fun a _ => ?_
            obtain ⟨r, rfl⟩ := qModMk_surjective d a
            have hfilt : (qPrimaryBall X).filter (fun z => qModMk d z = qModMk d r) =
                (qPrimaryBall X).filter (fun z => d ∣ z - r) := by
              ext z; simp [qModMk_eq_iff]
            rw [hfilt]
            exact card_qPrimaryBall_congruence_approx X hd r
        _ = (C : ℝ) * (80 * Real.sqrt ((X : ℝ) / (N : ℝ)) + 20) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hball := card_qPrimaryBall_approx X
    have htri := abs_sub_le (R0 * (X : ℝ)) ((qPrimaryBall X).card : ℝ) ((C : ℝ) * (R0 * ((X : ℝ) / (N : ℝ))))
    rw [abs_sub_comm (R0 * (X : ℝ)) ((qPrimaryBall X).card : ℝ)] at htri
    linarith
  let M : ℕ := ⌈(1000 * ((C : ℝ) + 1) * ((N : ℝ) + 1)) / R0⌉₊ + 100
  have hbound := hdiff_bound (M ^ 2)
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hsqrt_M2 : Real.sqrt ((M ^ 2 : ℕ) : ℝ) = (M : ℝ) := by
    push_cast; exact Real.sqrt_sq hMpos.le
  have hsqrt_div : Real.sqrt (((M ^ 2 : ℕ) : ℝ) / (N : ℝ)) ≤ (M : ℝ) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
    have hle : ((M ^ 2 : ℕ) : ℝ) / (N : ℝ) ≤ ((M ^ 2 : ℕ) : ℝ) := div_le_self (Nat.cast_nonneg _) hN1
    exact (Real.sqrt_le_sqrt hle).trans hsqrt_M2.le
  have hlhs :
      |R0 * ((M ^ 2 : ℕ) : ℝ) - (C : ℝ) * (R0 * (((M ^ 2 : ℕ) : ℝ) / (N : ℝ)))| =
      (R0 * (M : ℝ) ^ 2 / (N : ℝ)) * |(N : ℝ) - (C : ℝ)| := by
    have hrew : R0 * ((M ^ 2 : ℕ) : ℝ) - (C : ℝ) * (R0 * (((M ^ 2 : ℕ) : ℝ) / (N : ℝ))) =
        (R0 * (M : ℝ) ^ 2 / (N : ℝ)) * ((N : ℝ) - (C : ℝ)) := by
      push_cast; field_simp [hNposR.ne']
    rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
  rw [hlhs, hsqrt_M2] at hbound
  have hlt1 : |(N : ℝ) - (C : ℝ)| < 1 := by
    by_contra hge
    push Not at hge
    have h1 : R0 * (M : ℝ) ^ 2 / (N : ℝ) ≤
        (80 * (M : ℝ) + 20) + (C : ℝ) * (80 * (M : ℝ) + 20) := by
      have hmul := mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ R0 * (M : ℝ) ^ 2 / (N : ℝ))
      have hrhs : (80 * (M : ℝ) + 20) + (C : ℝ) * (80 * Real.sqrt (((M ^ 2 : ℕ) : ℝ) / (N : ℝ)) + 20) ≤
          (80 * (M : ℝ) + 20) + (C : ℝ) * (80 * (M : ℝ) + 20) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) C]
      linarith
    have h2 : R0 * (M : ℝ) ^ 2 ≤ (N : ℝ) * (((C : ℝ) + 1) * (80 * (M : ℝ) + 20)) := by
      have := (div_le_iff₀ hNposR).mp h1; linarith
    have hMge : 1000 * ((C : ℝ) + 1) * ((N : ℝ) + 1) / R0 < (M : ℝ) := by
      have hceil := Nat.le_ceil ((1000 * ((C : ℝ) + 1) * ((N : ℝ) + 1)) / R0)
      have hcast : (M : ℝ) = (⌈1000 * ((C : ℝ) + 1) * ((N : ℝ) + 1) / R0⌉₊ : ℝ) + 100 := by
        dsimp [M]; push_cast; ring
      linarith
    have hRM : 1000 * ((C : ℝ) + 1) * ((N : ℝ) + 1) < R0 * (M : ℝ) := by
      have := (div_lt_iff₀ hR0_pos).mp hMge; linarith
    have hM100 : (100 : ℝ) ≤ (M : ℝ) := by
      have : 100 ≤ M := by omega
      exact_mod_cast this
    have hCnn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
    have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hRM2 : 1000 * ((C : ℝ) + 1) * ((N : ℝ) + 1) * (M : ℝ) < R0 * (M : ℝ) ^ 2 := by
      nlinarith [hRM, hMpos]
    have hRHS_lt : (N : ℝ) * (((C : ℝ) + 1) * (80 * (M : ℝ) + 20)) <
        1000 * ((C : ℝ) + 1) * ((N : ℝ) + 1) * (M : ℝ) := by
      have h81 : 80 * (M : ℝ) + 20 ≤ 81 * (M : ℝ) := by linarith
      have hCN : 0 < ((C : ℝ) + 1) := by linarith
      have h1' : (N : ℝ) * (((C : ℝ) + 1) * (80 * (M : ℝ) + 20)) ≤
          (N : ℝ) * (((C : ℝ) + 1) * (81 * (M : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h81 hCN.le) hNnn
      have h2' : (N : ℝ) * (((C : ℝ) + 1) * (81 * (M : ℝ))) <
          ((N : ℝ) + 1) * (((C : ℝ) + 1) * (1000 * (M : ℝ))) := by
        have hlt_nm : (N : ℝ) * 81 < ((N : ℝ) + 1) * 1000 := by linarith
        have hpos_cm : 0 < ((C : ℝ) + 1) * (M : ℝ) := mul_pos hCN hMpos
        have := mul_lt_mul_of_pos_right hlt_nm hpos_cm
        linarith
      linarith
    linarith
  have hNC : (N : ℤ) = (C : ℤ) := by
    have h1 : |(N : ℝ) - (C : ℝ)| < 1 := hlt1
    have h2 : |((N : ℤ) - (C : ℤ) : ℤ)| < 1 := by
      have : (((N : ℤ) - (C : ℤ) : ℤ) : ℝ) = (N : ℝ) - (C : ℝ) := by push_cast; ring
      rw [← this] at h1
      exact_mod_cast h1
    rcases abs_lt.mp h2 with ⟨ha, hb⟩
    omega
  exact_mod_cast hNC.symm

/-- Euler totient in `ZS3`: cardinality of `(QMod d)ˣ` for nonzero `d`, and `0` for `d = 0`. -/
def qTotient (d : ZS3) : ℕ :=
  if hd : d = 0 then 0 else @Fintype.card (QMod d)ˣ (@Fintype.ofFinite _ (by
    have : Finite (QMod d) := finite_qMod hd
    exact Finite.of_injective Units.val Units.val_injective))

lemma card_qMod_units_eq_qTotient {d : ZS3} (hd : d ≠ 0) [Fintype (QMod d)ˣ] :
    Fintype.card (QMod d)ˣ = qTotient d := by
  simp only [qTotient, dite_eq_right hd]
  convert Fintype.card_congr (Equiv.refl (QMod d)ˣ)

lemma qTotient_pos {d : ZS3} (hd : d ≠ 0) : 0 < qTotient d := by
  let _ : Fintype (QMod d) := fintypeQMod hd
  let _ : Fintype (QMod d)ˣ := Fintype.ofFinite _
  rw [← card_qMod_units_eq_qTotient hd]
  exact Fintype.card_pos_iff.mpr ⟨1⟩

lemma qTotient_le_qnorm {d : ZS3} (hd : d ≠ 0) : qTotient d ≤ qnorm d := by
  let _ : Fintype (QMod d) := fintypeQMod hd
  let _ : Fintype (QMod d)ˣ := Fintype.ofFinite _
  rw [← card_qMod_units_eq_qTotient hd, ← card_qMod hd]
  exact Fintype.card_le_of_injective Units.val Units.val_injective

/-- For rational integers `q ≥ 1`, `qTotient (q : ZS3)` matches `qTotientNat q` from `ZS3Totient`. -/
lemma qTotient_natCast {q : ℕ} (hq : 1 ≤ q) : qTotient (q : ZS3) = qTotientNat q := by
  have hq0 : (q : ZS3) ≠ 0 := by
    intro h
    have := congrArg Zsqrtd.re h
    simp only [Zsqrtd.re_natCast, Zsqrtd.re_zero] at this
    omega
  let _ : Fintype (QMod (q : ZS3)) := fintypeQMod hq0
  let _ : Fintype (QMod (q : ZS3))ˣ := Fintype.ofFinite _
  rw [← card_qMod_units_eq_qTotient hq0]
  unfold qTotientNat
  have hcard_u : Fintype.card (QMod (q : ZS3))ˣ =
      (Finset.univ.filter (fun x : QMod (q : ZS3) => IsUnit x)).card := by
    refine Finset.card_bij (fun (u : (QMod (q : ZS3))ˣ) _ => (u : QMod (q : ZS3))) ?_ ?_ ?_
    · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩
    · intro u1 _ u2 _ h; exact Units.ext h
    · intro x hx
      exact ⟨(Finset.mem_filter.mp hx).2.unit, Finset.mem_univ _, (Finset.mem_filter.mp hx).2.unit_spec⟩
  rw [hcard_u]
  symm
  refine Finset.card_bij (fun (p : ℕ × ℕ) _ => qModMk (q : ZS3) ⟨(p.1 : ℤ), (p.2 : ℤ)⟩) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, hcop⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, isUnit_qModMk_iff.mpr hcop⟩
  · intro p1 hp1 p2 hp2 heq
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp1).1 with ⟨hp1a, hp1b⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp2).1 with ⟨hp2a, hp2b⟩
    rw [Finset.mem_range] at hp1a hp1b hp2a hp2b
    rw [qModMk_eq_iff, natCast_dvd_iff] at heq
    rcases heq with ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
    simp only [Zsqrtd.re_sub, Zsqrtd.im_sub] at hk1 hk2
    have ha : p1.1 = p2.1 := by
      have h1 : -((q : ℤ)) < (q : ℤ) * k1 := by omega
      have h2 : (q : ℤ) * k1 < (q : ℤ) := by omega
      have hk0 : k1 = 0 := by nlinarith
      rw [hk0, mul_zero] at hk1
      omega
    have hb : p1.2 = p2.2 := by
      have h1 : -((q : ℤ)) < (q : ℤ) * k2 := by omega
      have h2 : (q : ℤ) * k2 < (q : ℤ) := by omega
      have hk0 : k2 = 0 := by nlinarith
      rw [hk0, mul_zero] at hk2
      omega
    exact Prod.ext ha hb
  · intro x hx
    obtain ⟨z, rfl⟩ := qModMk_surjective (q : ZS3) x
    have hcop_z : IsCoprime z (q : ZS3) := isUnit_qModMk_iff.mp (Finset.mem_filter.mp hx).2
    have hq_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
    set r1 : ℕ := (z.re % (q : ℤ)).toNat
    set r2 : ℕ := (z.im % (q : ℤ)).toNat
    have hr1_lt : r1 < q := by
      have := Int.emod_lt_of_pos z.re hq_pos
      have := Int.emod_nonneg z.re hq_pos.ne'
      omega
    have hr2_lt : r2 < q := by
      have := Int.emod_lt_of_pos z.im hq_pos
      have := Int.emod_nonneg z.im hq_pos.ne'
      omega
    have heq : qModMk (q : ZS3) ⟨(r1 : ℤ), (r2 : ℤ)⟩ = qModMk (q : ZS3) z := by
      rw [qModMk_eq_iff, natCast_dvd_iff]
      constructor
      · refine ⟨-(z.re / (q : ℤ)), ?_⟩
        simp only [Zsqrtd.re_sub]
        have hdiv := Int.mul_ediv_add_emod z.re (q : ℤ)
        have hnn := Int.emod_nonneg z.re hq_pos.ne'
        have hr1_eq : (r1 : ℤ) = z.re % (q : ℤ) := by dsimp [r1]; omega
        change (r1 : ℤ) - z.re = (q : ℤ) * -(z.re / (q : ℤ))
        rw [hr1_eq]; linear_combination hdiv
      · refine ⟨-(z.im / (q : ℤ)), ?_⟩
        simp only [Zsqrtd.im_sub]
        have hdiv := Int.mul_ediv_add_emod z.im (q : ℤ)
        have hnn := Int.emod_nonneg z.im hq_pos.ne'
        have hr2_eq : (r2 : ℤ) = z.im % (q : ℤ) := by dsimp [r2]; omega
        change (r2 : ℤ) - z.im = (q : ℤ) * -(z.im / (q : ℤ))
        rw [hr2_eq]; linear_combination hdiv
    refine ⟨(r1, r2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hr1_lt, Finset.mem_range.mpr hr2_lt⟩, ?_⟩, heq⟩
    rw [← isUnit_qModMk_iff, heq, isUnit_qModMk_iff]
    exact hcop_z

/-! ### Section 2: Reduction maps `qModMap` and surjectivity on units -/

/-- Canonical ring map `QMod d2 →+* QMod d1` whenever `d1 ∣ d2`. -/
def qModMap {d1 d2 : ZS3} (h : d1 ∣ d2) : QMod d2 →+* QMod d1 :=
  Ideal.Quotient.lift (Ideal.span ({d2} : Set ZS3)) (qModMk d1) (by
    intro x hx
    rw [Ideal.mem_span_singleton] at hx
    exact qModMk_eq_zero_iff.mpr (dvd_trans h hx))

lemma qModMap_mk {d1 d2 : ZS3} (h : d1 ∣ d2) (a : ZS3) :
    qModMap h (qModMk d2 a) = qModMk d1 a := rfl

lemma qModMap_surjective {d1 d2 : ZS3} (h : d1 ∣ d2) :
    Function.Surjective (qModMap h) := by
  intro y
  obtain ⟨a, rfl⟩ := qModMk_surjective d1 y
  exact ⟨qModMk d2 a, rfl⟩

private lemma prime_dvd_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ZS3} {p : ZS3}
    (hp : Prime p) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd (isUnit_of_dvd_one hdvd) hp.not_isUnit
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_or_dvd hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨i, hi, hpi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

lemma qModUnitsMap_surjective {d1 d2 : ZS3} (hd2 : d2 ≠ 0) (h : d1 ∣ d2) :
    Function.Surjective (Units.map (qModMap h : QMod d2 →* QMod d1)) := by
  intro u
  obtain ⟨a, ha⟩ := qModMk_surjective d1 (u : QMod d1)
  have ha_cop : IsCoprime a d1 := by
    rw [← isUnit_qModMk_iff, ha]; exact u.isUnit
  let S : Finset ZS3 := (qPrimeDivisors d2).filter (fun p => ¬ p ∣ d1 ∧ ¬ p ∣ a)
  let k : ZS3 := ∏ p ∈ S, p
  let b : ZS3 := a + d1 * k
  have hb_cop : IsCoprime b d2 := by
    let g := EuclideanDomain.gcd b d2
    have hg0 : g ≠ 0 := fun h0 => hd2 (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right b d2))
    have hgu : IsUnit g := by
      by_contra hnu
      -- Since ZS3 is a EuclideanDomain (UFD), nonunit nonzero g has a prime divisor
      have hne_one : ¬ IsUnit g := hnu
      obtain ⟨p0, hp0_irr, hp0_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hne_one hg0
      have hp0 : Prime p0 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp0_irr
      set p : ZS3 := toRep p0
      have hp_prim : IsRep p := toRep_isRep hp0.ne_zero
      have hp_prime : Prime p := (toRep_associated p0).prime_iff.mpr hp0
      have hp_dvd_g : p ∣ g := (toRep_associated p0).dvd_iff_dvd_left.mpr hp0_dvd
      have hpb : p ∣ b := dvd_trans hp_dvd_g (EuclideanDomain.gcd_dvd_left b d2)
      have hpd2 : p ∣ d2 := dvd_trans hp_dvd_g (EuclideanDomain.gcd_dvd_right b d2)
      have hp_mem : p ∈ qPrimeDivisors d2 := (mem_qPrimeDivisors hd2).mpr ⟨hp_prim, hp_prime, hpd2⟩
      by_cases hpd1 : p ∣ d1
      · have hpa : p ∣ a := by
          rcases hpb with ⟨r1, hr1⟩
          rcases dvd_mul_of_dvd_left hpd1 k with ⟨r2, hr2⟩
          exact ⟨r1 - r2, by dsimp [b] at hr1; linear_combination hr1 - hr2⟩
        rcases ha_cop with ⟨x, y, hxy⟩
        have hp1 : p ∣ 1 := by
          rw [← hxy]
          exact dvd_add (dvd_mul_of_dvd_right hpa x) (dvd_mul_of_dvd_right hpd1 y)
        exact hp_prime.not_isUnit (isUnit_of_dvd_one hp1)
      · by_cases hpa : p ∣ a
        · have hpdk : p ∣ d1 * k := by
            rcases hpb with ⟨r1, hr1⟩
            rcases hpa with ⟨r2, hr2⟩
            exact ⟨r1 - r2, by dsimp [b] at hr1; linear_combination hr1 - hr2⟩
          rcases hp_prime.dvd_or_dvd hpdk with hd1' | hk'
          · exact hpd1 hd1'
          · obtain ⟨r, hrS, hpr⟩ := prime_dvd_finset_prod hp_prime hk'
            have hr_mem := Finset.mem_filter.mp hrS
            have hr_prime := ((mem_qPrimeDivisors hd2).mp hr_mem.1).2.1
            have hr_prim := ((mem_qPrimeDivisors hd2).mp hr_mem.1).1
            have hass : Associated p r := associated_of_prime_dvd_prime hp_prime hr_prime hpr
            have hpeq : p = r := by
              rw [← toRep_eq_of_isRep hp_prim, ← toRep_eq_of_isRep hr_prim,
                toRep_eq_iff_associated]
              exact hass
            exact hr_mem.2.2 (hpeq ▸ hpa)
        · have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hp_mem, hpd1, hpa⟩
          have hpk : p ∣ k := Finset.dvd_prod_of_mem _ hpS
          have hpdk : p ∣ d1 * k := dvd_mul_of_dvd_right hpk d1
          have hpa' : p ∣ a := by
            rcases hpb with ⟨r1, hr1⟩
            rcases hpdk with ⟨r2, hr2⟩
            exact ⟨r1 - r2, by dsimp [b] at hr1; linear_combination hr1 - hr2⟩
          exact hpa hpa'
    rcases hgu with ⟨v, hv⟩
    refine ⟨((v⁻¹ : ZS3ˣ) : ZS3) * EuclideanDomain.gcdA b d2,
            ((v⁻¹ : ZS3ˣ) : ZS3) * EuclideanDomain.gcdB b d2, ?_⟩
    have hbez : g = b * EuclideanDomain.gcdA b d2 + d2 * EuclideanDomain.gcdB b d2 :=
      EuclideanDomain.gcd_eq_gcd_ab b d2
    calc ((v⁻¹ : ZS3ˣ) : ZS3) * EuclideanDomain.gcdA b d2 * b +
          ((v⁻¹ : ZS3ˣ) : ZS3) * EuclideanDomain.gcdB b d2 * d2
        = ((v⁻¹ : ZS3ˣ) : ZS3) * g := by rw [hbez]; ring
      _ = ((v⁻¹ : ZS3ˣ) : ZS3) * (v : ZS3) := by rw [hv]
      _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hbu : IsUnit (qModMk d2 b) := isUnit_qModMk_iff.mpr hb_cop
  refine ⟨hbu.unit, Units.ext ?_⟩
  change qModMap h (qModMk d2 b) = (u : QMod d1)
  rw [qModMap_mk, ← ha, qModMk_eq_iff]
  exact ⟨k, by simp [b]⟩

/-! ### Section 3: Multiplicative characters `QChar d`, orthogonality, and conductors -/

/-- Multiplicative characters on `ZS3 / (d)`. -/
abbrev QChar (d : ZS3) := MulChar (QMod d) ℂ

/-- Evaluation of a character on `ZS3`. -/
def qCharEval {d : ZS3} (χ : QChar d) (z : ZS3) : ℂ :=
  χ (qModMk d z)

lemma qCharEval_mul {d : ZS3} (χ : QChar d) (x y : ZS3) :
    qCharEval χ (x * y) = qCharEval χ x * qCharEval χ y := by
  simp [qCharEval, map_mul]

lemma qCharEval_one {d : ZS3} (χ : QChar d) : qCharEval χ 1 = 1 := by
  simp [qCharEval]

lemma qCharEval_eq_zero_of_not_isCoprime {d : ZS3} (χ : QChar d) {z : ZS3}
    (h : ¬ IsCoprime z d) : qCharEval χ z = 0 :=
  MulChar.map_nonunit χ (fun hu => h (isUnit_qModMk_iff.mp hu))

lemma qCharEval_ne_zero_iff {d : ZS3} (χ : QChar d) (z : ZS3) :
    qCharEval χ z ≠ 0 ↔ IsCoprime z d := by
  rw [qCharEval, MulChar.apply_ne_zero_iff, isUnit_qModMk_iff]

lemma qCharEval_one_apply {d : ZS3} (z : ZS3) :
    qCharEval (1 : QChar d) z = if IsCoprime z d then 1 else 0 := by
  by_cases hc : IsCoprime z d
  · rw [if_pos hc]; exact MulChar.one_apply (isUnit_qModMk_iff.mpr hc)
  · rw [if_neg hc]; exact qCharEval_eq_zero_of_not_isCoprime 1 hc

lemma norm_qChar_apply {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (x : QMod d) :
    ‖χ x‖ = if IsUnit x then 1 else 0 := by
  have : Finite (QMod d) := finite_qMod hd
  by_cases hu : IsUnit x
  · simp only [hu, ↓reduceIte]
    rcases hu with ⟨u, rfl⟩
    have hpow : χ (u : QMod d) ^ orderOf u = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, map_one]
    have hnorm_pow : ‖χ (u : QMod d)‖ ^ orderOf u = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hne0 : orderOf u ≠ 0 := (orderOf_pos u).ne'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt1 : ‖χ (u : QMod d)‖ ^ orderOf u < 1 ^ orderOf u :=
        pow_lt_pow_left₀ hlt (norm_nonneg _) hne0
      simp at hlt1; linarith
    · have hgt1 : 1 ^ orderOf u < ‖χ (u : QMod d)‖ ^ orderOf u :=
        pow_lt_pow_left₀ hgt (by norm_num) hne0
      simp at hgt1; linarith
  · simp [hu, MulChar.map_nonunit χ hu]

lemma norm_qChar_le_one {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (x : QMod d) :
    ‖χ x‖ ≤ 1 := by
  rw [norm_qChar_apply hd χ x]; split_ifs <;> norm_num

lemma norm_qCharEval_le_one {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (z : ZS3) :
    ‖qCharEval χ z‖ ≤ 1 :=
  norm_qChar_le_one hd χ (qModMk d z)

lemma star_qChar_apply {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (x : QMod d) :
    starRingEnd ℂ (χ x) = χ⁻¹ x := by
  by_cases hu : IsUnit x
  · have hn : ‖χ x‖ = 1 := by rw [norm_qChar_apply hd χ x]; simp [hu]
    have hmul : starRingEnd ℂ (χ x) * χ x = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
    have hinv : χ⁻¹ x * χ x = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hu]
    have hne : χ x ≠ 0 := by intro h0; rw [h0, norm_zero] at hn; norm_num at hn
    exact mul_right_cancel₀ hne (hmul.trans hinv.symm)
  · rw [MulChar.map_nonunit χ hu, MulChar.map_nonunit χ⁻¹ hu, map_zero]

/-- Fintype instance on `QChar d` for nonzero `d`. -/
def fintypeQChar {d : ZS3} (hd : d ≠ 0) : Fintype (QChar d) := by
  haveI : Finite (QMod d) := finite_qMod hd
  exact Fintype.ofFinite _


lemma card_qChar_eq_qTotient {d : ZS3} (hd : d ≠ 0) [Fintype (QChar d)] :
    Fintype.card (QChar d) = qTotient d := by
  let _ : Fintype (QMod d) := fintypeQMod hd
  let _ : Fintype (QMod d)ˣ := Fintype.ofFinite _
  have : NeZero (Monoid.exponent (QMod d)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (QMod d)ˣ) := QGold5Mitsui.hasEnoughRootsOfUnity_complex _
  rw [← Nat.card_eq_fintype_card, MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity,
    Nat.card_eq_fintype_card, card_qMod_units_eq_qTotient hd]

lemma sum_qChar_apply_eq_zero_of_ne_one {d : ZS3} [Fintype (QMod d)]
    {χ : QChar d} (hχ : χ ≠ 1) : ∑ x : QMod d, χ x = 0 :=
  MulChar.sum_eq_zero_of_ne_one hχ

lemma sum_qChar_apply {d : ZS3} (hd : d ≠ 0) [Fintype (QChar d)] (a : QMod d) :
    ∑ χ : QChar d, χ a = if a = 1 then (qTotient d : ℂ) else 0 := by
  let _ : Fintype (QMod d) := fintypeQMod hd
  have : NeZero (Monoid.exponent (QMod d)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (QMod d)ˣ) := QGold5Mitsui.hasEnoughRootsOfUnity_complex _
  by_cases ha : a = 1
  · subst ha
    simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ↓reduceIte,
      card_qChar_eq_qTotient hd]
  · simp only [ha, ↓reduceIte]
    obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity (QMod d) ℂ ha
    refine eq_zero_of_mul_eq_self_left hχ ?_
    simp only [Finset.mul_sum, ← MulChar.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun _ => rfl

/-- Second orthogonality relation for characters mod `d`. -/
lemma sum_qChar_eval_orthog {d : ZS3} (hd : d ≠ 0) [Fintype (QChar d)]
    {b : ZS3} (hb : IsCoprime b d) (x : ZS3) :
    ∑ χ : QChar d, starRingEnd ℂ (qCharEval χ b) * qCharEval χ x =
      if qModMk d x = qModMk d b then (qTotient d : ℂ) else 0 := by
  have hbu : IsUnit (qModMk d b) := isUnit_qModMk_iff.mpr hb
  rcases hbu with ⟨u, hu⟩
  have hrew : ∀ χ : QChar d,
      starRingEnd ℂ (qCharEval χ b) * qCharEval χ x =
      χ (((u⁻¹ : (QMod d)ˣ) : QMod d) * qModMk d x) := by
    intro χ
    unfold qCharEval
    rw [star_qChar_apply hd χ _, map_mul, ← hu]
    congr 1
    have hmul : χ (u : QMod d) * χ ((u⁻¹ : (QMod d)ˣ) : QMod d) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have hinv : χ (u : QMod d) * χ⁻¹ (u : QMod d) = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply u.isUnit]
    exact mul_left_cancel₀ ((MulChar.apply_ne_zero_iff).mpr u.isUnit) (hinv.trans hmul.symm)
  simp_rw [hrew, sum_qChar_apply hd]
  have hiff : ((u⁻¹ : (QMod d)ˣ) : QMod d) * qModMk d x = 1 ↔ qModMk d x = qModMk d b := by
    rw [← hu]
    constructor
    · intro h
      have := congrArg (fun t => (u : QMod d) * t) h
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_one] at this
      exact this
    · intro h; rw [h, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  simp [hiff]

/-! ### Section 4: Level change, conductors, and primitivity -/

/-- Lift a character mod `d1` to a character mod `d2` when `d1 ∣ d2`. -/
def qChangeLevel {d1 d2 : ZS3} (h : d1 ∣ d2) (χ : QChar d1) : QChar d2 :=
  MulChar.ofUnitHom (χ.toUnitHom.comp (Units.map (qModMap h : QMod d2 →* QMod d1)))

lemma qChangeLevel_apply_of_isUnit {d1 d2 : ZS3} (h : d1 ∣ d2) (χ : QChar d1)
    {x : QMod d2} (hx : IsUnit x) :
    qChangeLevel h χ x = χ (qModMap h x) := by
  rcases hx with ⟨u, rfl⟩
  unfold qChangeLevel
  rw [MulChar.ofUnitHom_coe]
  simp

lemma qChangeLevel_eval_of_isCoprime {d1 d2 : ZS3} (h : d1 ∣ d2) (χ : QChar d1)
    {a : ZS3} (ha : IsCoprime a d2) :
    qCharEval (qChangeLevel h χ) a = qCharEval χ a := by
  unfold qCharEval
  rw [qChangeLevel_apply_of_isUnit h χ (isUnit_qModMk_iff.mpr ha), qModMap_mk]

lemma qChangeLevel_one {d1 d2 : ZS3} (h : d1 ∣ d2) :
    qChangeLevel h (1 : QChar d1) = (1 : QChar d2) := by
  ext u
  have hx1 : IsUnit (qModMap h (u : QMod d2)) := u.isUnit.map (qModMap h : QMod d2 →* QMod d1)
  rw [qChangeLevel_apply_of_isUnit h 1 u.isUnit, MulChar.one_apply hx1, MulChar.one_apply u.isUnit]

lemma qChangeLevel_mul {d1 d2 : ZS3} (h : d1 ∣ d2) (χ1 χ2 : QChar d1) :
    qChangeLevel h (χ1 * χ2) = qChangeLevel h χ1 * qChangeLevel h χ2 := by
  ext u
  rw [MulChar.mul_apply, qChangeLevel_apply_of_isUnit h _ u.isUnit,
    qChangeLevel_apply_of_isUnit h _ u.isUnit, qChangeLevel_apply_of_isUnit h _ u.isUnit,
    MulChar.mul_apply]

lemma qChangeLevel_self {d : ZS3} (χ : QChar d) :
    qChangeLevel (dvd_refl d) χ = χ := by
  ext u
  rw [qChangeLevel_apply_of_isUnit (dvd_refl d) χ u.isUnit]
  obtain ⟨a, ha⟩ := qModMk_surjective d (u : QMod d)
  rw [← ha, qModMap_mk]

lemma qChangeLevel_trans {d1 d2 d3 : ZS3} (h12 : d1 ∣ d2) (h23 : d2 ∣ d3) (χ : QChar d1) :
    qChangeLevel h23 (qChangeLevel h12 χ) = qChangeLevel (dvd_trans h12 h23) χ := by
  ext u
  have hx2 : IsUnit (qModMap h23 (u : QMod d3)) := u.isUnit.map (qModMap h23 : QMod d3 →* QMod d2)
  rw [qChangeLevel_apply_of_isUnit h23 _ u.isUnit,
    qChangeLevel_apply_of_isUnit h12 _ hx2,
    qChangeLevel_apply_of_isUnit (dvd_trans h12 h23) _ u.isUnit]
  obtain ⟨a, ha⟩ := qModMk_surjective d3 (u : QMod d3)
  rw [← ha, qModMap_mk, qModMap_mk, qModMap_mk]

lemma qChangeLevel_injective {d1 d2 : ZS3} (hd2 : d2 ≠ 0) (h : d1 ∣ d2) :
    Function.Injective (qChangeLevel h) := by
  intro χ1 χ2 heq
  ext v
  obtain ⟨u, hu⟩ := qModUnitsMap_surjective hd2 h v
  have h1 := congrArg (fun (η : QChar d2) => η (u : QMod d2)) heq
  rw [qChangeLevel_apply_of_isUnit h χ1 u.isUnit, qChangeLevel_apply_of_isUnit h χ2 u.isUnit] at h1
  have hv : qModMap h (u : QMod d2) = (v : QMod d1) := congrArg Units.val hu
  rwa [hv] at h1

/-- `χ mod d` factors through `e` if `e ∣ d` and `χ = qChangeLevel h ψ` for some `ψ mod e`. -/
def qFactorsThrough {d : ZS3} (χ : QChar d) (e : ZS3) : Prop :=
  ∃ h : e ∣ d, ∃ ψ : QChar e, χ = qChangeLevel h ψ

/-- A character `χ mod d` is primitive iff `d` is an `IsRep` element and `χ` factors through no proper divisor. -/
def qIsPrimitive {d : ZS3} (χ : QChar d) : Prop :=
  IsRep d ∧ ∀ e ∈ qDivisors d, qFactorsThrough χ e → e = d

/-- Set of `IsRep` divisors of `d` through which `χ` factors. -/
def qConductorCandidates {d : ZS3} (χ : QChar d) : Finset ZS3 :=
  (qDivisors d).filter (fun e => qFactorsThrough χ e)

lemma toRep_mem_qConductorCandidates {d : ZS3} (hd : d ≠ 0) (χ : QChar d) :
    toRep d ∈ qConductorCandidates χ := by
  have h1 : toRep d ∣ d := (toRep_associated d).dvd_iff_dvd_left.mpr (dvd_refl d)
  have h2 : d ∣ toRep d := (toRep_associated d).dvd_iff_dvd_right.mpr (dvd_refl d)
  refine Finset.mem_filter.mpr ⟨(mem_qDivisors hd).mpr ⟨toRep_isRep hd, h1⟩, h1, qChangeLevel h2 χ, ?_⟩
  rw [qChangeLevel_trans h2 h1, qChangeLevel_self]

/-- Minimal-norm `IsRep` conductor of `χ mod d`. -/
def qConductor {d : ZS3} (hd : d ≠ 0) (χ : QChar d) : ZS3 :=
  ((qConductorCandidates χ).exists_min_image qnorm
    ⟨toRep d, toRep_mem_qConductorCandidates hd χ⟩).choose

lemma qConductor_mem_qDivisors {d : ZS3} (hd : d ≠ 0) (χ : QChar d) :
    qConductor hd χ ∈ qDivisors d :=
  (Finset.mem_filter.mp ((qConductorCandidates χ).exists_min_image qnorm
    ⟨toRep d, toRep_mem_qConductorCandidates hd χ⟩).choose_spec.1).1

lemma qConductor_isRep {d : ZS3} (hd : d ≠ 0) (χ : QChar d) :
    IsRep (qConductor hd χ) :=
  ((mem_qDivisors hd).mp (qConductor_mem_qDivisors hd χ)).1

lemma qConductor_ne_zero {d : ZS3} (hd : d ≠ 0) (χ : QChar d) :
    qConductor hd χ ≠ 0 :=
  (qConductor_isRep hd χ).ne_zero

lemma qConductor_dvd {d : ZS3} (hd : d ≠ 0) (χ : QChar d) :
    qConductor hd χ ∣ d :=
  ((mem_qDivisors hd).mp (qConductor_mem_qDivisors hd χ)).2

lemma qConductor_factorsThrough {d : ZS3} (hd : d ≠ 0) (χ : QChar d) :
    qFactorsThrough χ (qConductor hd χ) :=
  (Finset.mem_filter.mp ((qConductorCandidates χ).exists_min_image qnorm
    ⟨toRep d, toRep_mem_qConductorCandidates hd χ⟩).choose_spec.1).2

lemma qConductor_qnorm_min {d : ZS3} (hd : d ≠ 0) (χ : QChar d)
    {e : ZS3} (he : e ∈ qDivisors d) (hfac : qFactorsThrough χ e) :
    qnorm (qConductor hd χ) ≤ qnorm e :=
  ((qConductorCandidates χ).exists_min_image qnorm
    ⟨toRep d, toRep_mem_qConductorCandidates hd χ⟩).choose_spec.2 e
    (Finset.mem_filter.mpr ⟨he, hfac⟩)

/-- The primitive character mod `qConductor hd χ` inducing `χ`. -/
def qPrimitiveChar {d : ZS3} (hd : d ≠ 0) (χ : QChar d) : QChar (qConductor hd χ) :=
  (qConductor_factorsThrough hd χ).2.choose

lemma eq_qChangeLevel_qPrimitiveChar {d : ZS3} (hd : d ≠ 0) (χ : QChar d) :
    χ = qChangeLevel (qConductor_dvd hd χ) (qPrimitiveChar hd χ) :=
  (qConductor_factorsThrough hd χ).2.choose_spec

lemma qPrimitiveChar_isPrimitive {d : ZS3} (hd : d ≠ 0) (χ : QChar d) :
    qIsPrimitive (qPrimitiveChar hd χ) := by
  refine ⟨qConductor_isRep hd χ, fun e he hfac => ?_⟩
  rcases hfac with ⟨hef, ψ, hψ⟩
  have hfd : qConductor hd χ ∣ d := qConductor_dvd hd χ
  have hed : e ∣ d := dvd_trans hef hfd
  have he_prim : IsRep e := ((mem_qDivisors (qConductor_ne_zero hd χ)).mp he).1
  have he_div_d : e ∈ qDivisors d := (mem_qDivisors hd).mpr ⟨he_prim, hed⟩
  have hfac_d : qFactorsThrough χ e := by
    refine ⟨hed, ψ, ?_⟩
    rw [eq_qChangeLevel_qPrimitiveChar hd χ, hψ, qChangeLevel_trans hef hfd]
  have hmin : qnorm (qConductor hd χ) ≤ qnorm e := qConductor_qnorm_min hd χ he_div_d hfac_d
  have hle : qnorm e ≤ qnorm (qConductor hd χ) :=
    Nat.le_of_dvd ((qnorm_pos_iff _).mpr (qConductor_ne_zero hd χ)) (qnorm_dvd_of_dvd hef)
  have heq_qn : qnorm e = qnorm (qConductor hd χ) := le_antisymm hle hmin
  obtain ⟨k, hk⟩ := hef
  have hqnk : qnorm k = 1 := by
    have h1 := congrArg qnorm hk
    rw [qnorm_mul, heq_qn] at h1
    have hpos : 0 < qnorm (qConductor hd χ) := (qnorm_pos_iff _).mpr (qConductor_ne_zero hd χ)
    nlinarith
  rcases (qnorm_eq_one_iff k).mp hqnk with ⟨u, rfl⟩
  rw [← toRep_eq_of_isRep he_prim, ← toRep_eq_of_isRep (qConductor_isRep hd χ),
    toRep_eq_iff_associated]
  exact ⟨u, hk.symm⟩

lemma qPrimitiveChar_eval_of_isCoprime {d : ZS3} (hd : d ≠ 0) (χ : QChar d)
    {a : ZS3} (ha : IsCoprime a d) :
    qCharEval χ a = qCharEval (qPrimitiveChar hd χ) a := by
  conv_lhs => rw [eq_qChangeLevel_qPrimitiveChar hd χ]
  exact qChangeLevel_eval_of_isCoprime (qConductor_dvd hd χ) (qPrimitiveChar hd χ) ha

lemma qPrimitiveChar_ne_one {d : ZS3} (hd : d ≠ 0) {χ : QChar d} (hχ : χ ≠ 1) :
    qPrimitiveChar hd χ ≠ 1 := by
  intro h1
  apply hχ
  rw [eq_qChangeLevel_qPrimitiveChar hd χ, h1, qChangeLevel_one]

lemma qIsPrimitive_one : qIsPrimitive (1 : QChar 1) := by
  refine ⟨isRep_one, fun e he _ => ?_⟩
  have hmem := (mem_qDivisors (one_ne_zero : (1 : ZS3) ≠ 0)).mp he
  rw [← toRep_eq_of_isRep hmem.1]
  exact toRep_of_isUnit (isUnit_of_dvd_one hmem.2)

lemma eq_one_of_qIsPrimitive_one {d : ZS3} (h : qIsPrimitive (1 : QChar d)) : d = 1 :=
  (h.2 1 ((mem_qDivisors h.1.ne_zero).mpr ⟨isRep_one, one_dvd d⟩)
    ⟨one_dvd d, 1, (qChangeLevel_one (one_dvd d)).symm⟩).symm

/-! ### Section 5: Order of `eta`, `charAngle`, and Hecke characters `psiChar` -/

/-- The unit `eta` viewed in `(QMod d)ˣ`. -/
def etaModUnit (d : ZS3) : (QMod d)ˣ :=
  (isUnit_eta.map (qModMk d : ZS3 →* QMod d)).unit

lemma etaModUnit_val (d : ZS3) : (etaModUnit d : QMod d) = qModMk d eta :=
  (isUnit_eta.map (qModMk d : ZS3 →* QMod d)).unit_spec

/-- Multiplicative order of `eta` in `(QMod d)ˣ`. -/
def etaOrder (d : ZS3) : ℕ := orderOf (etaModUnit d)

lemma etaOrder_pos {d : ZS3} (hd : d ≠ 0) : 0 < etaOrder d := by
  have : Finite (QMod d) := finite_qMod hd
  have : Finite (QMod d)ˣ := Finite.of_injective Units.val Units.val_injective
  exact orderOf_pos (etaModUnit d)

lemma qCharEval_eta_pow_etaOrder {d : ZS3} (χ : QChar d) :
    qCharEval χ eta ^ etaOrder d = 1 := by
  unfold qCharEval etaOrder
  rw [← etaModUnit_val d, ← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one,
    Units.val_one, map_one]


/-- Canonical normalized angle `charAngle χ ∈ [0, 1)` such that `exp(2πi * charAngle χ) = χ(eta)`. -/
def charAngle {d : ZS3} (χ : QChar d) : ℝ :=
  if hd : d = 0 then 0
  else ((Classical.choose (QGold5Mitsui.exists_unique_root_angle (etaOrder_pos hd)
    (qCharEval_eta_pow_etaOrder χ)) : ℕ) : ℝ) / (etaOrder d : ℝ)

lemma charAngle_nonneg {d : ZS3} (χ : QChar d) : 0 ≤ charAngle χ := by
  unfold charAngle; split_ifs <;> positivity

lemma charAngle_lt_one {d : ZS3} (χ : QChar d) : charAngle χ < 1 := by
  unfold charAngle
  split_ifs with hd
  · norm_num
  · have hspec := (Classical.choose_spec (QGold5Mitsui.exists_unique_root_angle (etaOrder_pos hd)
      (qCharEval_eta_pow_etaOrder χ))).1
    exact (div_lt_one (by exact_mod_cast etaOrder_pos hd)).mpr (by exact_mod_cast hspec.1)

lemma exp_two_pi_I_charAngle {d : ZS3} (hd : d ≠ 0) (χ : QChar d) :
    Complex.exp (2 * Real.pi * Complex.I * (charAngle χ : ℂ)) = qCharEval χ eta := by
  unfold charAngle
  rw [dite_eq_right hd]
  have hspec := (Classical.choose_spec (QGold5Mitsui.exists_unique_root_angle (etaOrder_pos hd)
    (qCharEval_eta_pow_etaOrder χ))).1
  simpa using hspec.2


lemma charAngle_eq_zero_iff {d : ZS3} (hd : d ≠ 0) (χ : QChar d) :
    charAngle χ = 0 ↔ qCharEval χ eta = 1 := by
  constructor
  · intro h0
    have h := exp_two_pi_I_charAngle hd χ
    rw [h0, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
    exact h.symm
  · intro h1
    apply QGold5Mitsui.angle_eq_of_exp_eq (charAngle_nonneg χ) (charAngle_lt_one χ) le_rfl zero_lt_one
    rw [exp_two_pi_I_charAngle hd χ, h1, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

lemma isCoprime_eta (d : ZS3) : IsCoprime eta d := by
  rcases isUnit_eta with ⟨u, hu⟩
  refine ⟨((u⁻¹ : ZS3ˣ) : ZS3), 0, ?_⟩
  rw [← hu, zero_mul, add_zero, ← Units.val_mul, inv_mul_cancel, Units.val_one]

lemma charAngle_one {d : ZS3} (hd : d ≠ 0) : charAngle (1 : QChar d) = 0 := by
  rw [charAngle_eq_zero_iff hd, qCharEval_one_apply, ite_eq_left (isCoprime_eta d)]

lemma charAngle_changeLevel {d1 d2 : ZS3} (hd2 : d2 ≠ 0) (h : d1 ∣ d2) (χ : QChar d1) :
    charAngle (qChangeLevel h χ) = charAngle χ := by
  have hd1 : d1 ≠ 0 := fun h0 => hd2 (zero_dvd_iff.mp (h0 ▸ h))
  apply QGold5Mitsui.angle_eq_of_exp_eq (charAngle_nonneg _) (charAngle_lt_one _)
    (charAngle_nonneg _) (charAngle_lt_one _)
  rw [exp_two_pi_I_charAngle hd2 _, exp_two_pi_I_charAngle hd1 _,
    qChangeLevel_eval_of_isCoprime h χ (isCoprime_eta d2)]

lemma charAngle_sq {d : ZS3} (hd : d ≠ 0) (χ : QChar d) :
    charAngle (χ ^ 2) = if 2 * charAngle χ < 1 then 2 * charAngle χ else 2 * charAngle χ - 1 := by
  have hα0 := charAngle_nonneg χ
  have hα1 := charAngle_lt_one χ
  have hexp_sq : Complex.exp (2 * Real.pi * Complex.I * (charAngle (χ ^ 2) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((2 * charAngle χ : ℝ) : ℂ)) := by
    rw [exp_two_pi_I_charAngle hd (χ ^ 2), sq, qCharEval, MulChar.mul_apply, ← qCharEval,
      ← exp_two_pi_I_charAngle hd χ, ← Complex.exp_add]
    congr 1; push_cast; ring
  split_ifs with hlt
  · exact QGold5Mitsui.angle_eq_of_exp_eq (charAngle_nonneg _) (charAngle_lt_one _) (by linarith) hlt hexp_sq
  · apply QGold5Mitsui.angle_eq_of_exp_eq (charAngle_nonneg _) (charAngle_lt_one _) (by linarith) (by linarith)
    rw [hexp_sq, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨1, ?_⟩
    push_cast; ring

/-- Frequency integer of the square of `psiChar χ m`. -/
def sqFreq {d : ZS3} (χ : QChar d) (m : ℤ) : ℤ :=
  if 2 * charAngle χ < 1 then 2 * m else 2 * m + 1

lemma sqFreq_add_charAngle {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (m : ℤ) :
    ((sqFreq χ m : ℤ) : ℝ) + charAngle (χ ^ 2) = 2 * ((m : ℝ) + charAngle χ) := by
  unfold sqFreq
  rw [charAngle_sq hd χ]
  split_ifs <;> push_cast <;> ring

lemma sqFreq_abs_le {d : ZS3} (χ : QChar d) (m : ℤ) :
    |sqFreq χ m| ≤ 2 * |m| + 1 := by
  unfold sqFreq
  split_ifs
  · rw [abs_mul]; norm_num
  · calc |2 * m + 1| ≤ |2 * m| + |1| := abs_add_le _ _
      _ = 2 * |m| + 1 := by rw [abs_mul]; norm_num

lemma sq_trivial_iff {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (m : ℤ) :
    (χ ^ 2 = 1 ∧ sqFreq χ m = 0) ↔ (χ ^ 2 = 1 ∧ qCharEval χ eta = 1 ∧ m = 0) := by
  constructor
  · rintro ⟨hsq, hm⟩
    have hω := sqFreq_add_charAngle hd χ m
    rw [hsq, charAngle_one hd, hm, Int.cast_zero, zero_add] at hω
    have hα0 := charAngle_nonneg χ
    have hα1 := charAngle_lt_one χ
    have hm0 : m = 0 := by
      have : (-1 : ℝ) < (m : ℝ) ∧ (m : ℝ) < 1 := ⟨by linarith, by linarith⟩
      have : (-1 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      omega
    rw [hm0, Int.cast_zero, zero_add] at hω
    have hα_eq : charAngle χ = 0 := by linarith
    exact ⟨hsq, (charAngle_eq_zero_iff hd χ).mp hα_eq, hm0⟩
  · rintro ⟨hsq, heps, rfl⟩
    have hα0 : charAngle χ = 0 := (charAngle_eq_zero_iff hd χ).mpr heps
    refine ⟨hsq, ?_⟩
    unfold sqFreq; rw [hα0]
    simp only [mul_zero, zero_lt_one, ↓reduceIte, mul_zero]


/-! ### Section 5b: `posAssoc`, `sgnPow` and the Hecke characters `psiChar χ a m` -/

/-- The associate of `z` with positive first embedding (`z` or `-z`). -/
def posAssoc (z : ZS3) : ZS3 := if 0 < emb1 z then z else -z

lemma posAssoc_of_pos {z : ZS3} (hz : 0 < emb1 z) : posAssoc z = z := if_pos hz

lemma posAssoc_of_not_pos {z : ZS3} (hz : ¬ 0 < emb1 z) : posAssoc z = -z := if_neg hz

lemma posAssoc_of_neg {z : ZS3} (hz : emb1 z < 0) : posAssoc z = -z :=
  if_neg (not_lt.mpr hz.le)

@[simp] lemma posAssoc_zero : posAssoc 0 = 0 := by simp [posAssoc]

lemma posAssoc_eq_or (z : ZS3) : posAssoc z = z ∨ posAssoc z = -z := by
  unfold posAssoc; split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma emb1_posAssoc_pos {z : ZS3} (hz : z ≠ 0) : 0 < emb1 (posAssoc z) := by
  by_cases h : 0 < emb1 z
  · rwa [posAssoc_of_pos h]
  · rw [posAssoc_of_not_pos h, emb1_neg]
    have := emb1_ne_zero hz
    rcases lt_or_gt_of_ne this with h1 | h1
    · linarith
    · exact absurd h1 h

lemma posAssoc_ne_zero {z : ZS3} (hz : z ≠ 0) : posAssoc z ≠ 0 := by
  rcases posAssoc_eq_or z with h | h <;> rw [h]
  · exact hz
  · exact neg_ne_zero.mpr hz

lemma posAssoc_neg {z : ZS3} (hz : z ≠ 0) : posAssoc (-z) = posAssoc z := by
  rcases lt_or_gt_of_ne (emb1_ne_zero hz) with h | h
  · rw [posAssoc_of_neg h, posAssoc_of_pos (by rw [emb1_neg]; linarith)]
  · rw [posAssoc_of_pos h, posAssoc_of_neg (by rw [emb1_neg]; linarith), neg_neg]

lemma posAssoc_mul {x y : ZS3} (hx : x ≠ 0) (hy : y ≠ 0) :
    posAssoc (x * y) = posAssoc x * posAssoc y := by
  rcases lt_or_gt_of_ne (emb1_ne_zero hx) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (emb1_ne_zero hy) with h2 | h2
  · rw [posAssoc_of_neg h1, posAssoc_of_neg h2,
      posAssoc_of_pos (by rw [emb1_mul]; exact mul_pos_of_neg_of_neg h1 h2)]
    ring
  · rw [posAssoc_of_neg h1, posAssoc_of_pos h2,
      posAssoc_of_neg (by rw [emb1_mul]; exact mul_neg_of_neg_of_pos h1 h2)]
    ring
  · rw [posAssoc_of_pos h1, posAssoc_of_neg h2,
      posAssoc_of_neg (by rw [emb1_mul]; exact mul_neg_of_pos_of_neg h1 h2)]
    ring
  · rw [posAssoc_of_pos h1, posAssoc_of_pos h2,
      posAssoc_of_pos (by rw [emb1_mul]; exact mul_pos h1 h2)]

lemma isCoprime_posAssoc_iff (z d : ZS3) : IsCoprime (posAssoc z) d ↔ IsCoprime z d := by
  rcases posAssoc_eq_or z with h | h <;> rw [h]
  exact IsCoprime.neg_left_iff z d

/-- `sgnN z ^ a` as a complex number (`a = true`: the narrow class character `sgnN`). -/
def sgnPow (a : Bool) (z : ZS3) : ℂ := if a then ((sgnN z : ℤ) : ℂ) else 1

@[simp] lemma sgnPow_false (z : ZS3) : sgnPow false z = 1 := by simp [sgnPow]

@[simp] lemma sgnPow_true (z : ZS3) : sgnPow true z = ((sgnN z : ℤ) : ℂ) := by simp [sgnPow]

lemma sgnPow_mul (a : Bool) (x y : ZS3) : sgnPow a (x * y) = sgnPow a x * sgnPow a y := by
  cases a
  · simp
  · simp only [sgnPow_true]; exact sgnN_ccast_mul x y

lemma sgnPow_neg (a : Bool) (z : ZS3) : sgnPow a (-z) = sgnPow a z := by
  cases a <;> simp

lemma sgnPow_of_isTP (a : Bool) {z : ZS3} (hz : IsTP z) : sgnPow a z = 1 := by
  cases a <;> simp [sgnN_of_isTP hz]

lemma sgnPow_sq (a : Bool) {z : ZS3} (hz : z ≠ 0) : sgnPow a z ^ 2 = 1 := by
  cases a
  · simp
  · rcases sgnN_eq_one_or_neg_one hz with h | h <;> simp [h]

lemma norm_sgnPow (a : Bool) {z : ZS3} (hz : z ≠ 0) : ‖sgnPow a z‖ = 1 := by
  cases a
  · simp
  · rcases sgnN_eq_one_or_neg_one hz with h | h <;> simp [h]

/-- Hecke character `ψ_{χ,a,m}` on all of `ZS3` (value `0` at `0`): finite part `χ` evaluated
at the associate with positive first embedding, sign part `sgnN ^ a`, and frequency
`m + charAngle χ` in the angle `theta`. Invariant under all units. -/
def psiChar {d : ZS3} (χ : QChar d) (a : Bool) (m : ℤ) (z : ZS3) : ℂ :=
  if z = 0 then 0 else
    qCharEval χ (posAssoc z) * sgnPow a z *
      Complex.exp (-(((2 * Real.pi * ((m : ℝ) + charAngle χ) * theta z : ℝ) : ℂ) * Complex.I))

private lemma norm_psi_exp (t : ℝ) : ‖Complex.exp (-((t : ℂ) * Complex.I))‖ = 1 := by
  rw [← neg_mul, ← Complex.ofReal_neg]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma psi_exp_add (c s t : ℝ) :
    Complex.exp (-(((c * (s + t) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-(((c * s : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (-(((c * t : ℝ) : ℂ) * Complex.I)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma psiChar_zero_arg {d : ZS3} (χ : QChar d) (a : Bool) (m : ℤ) : psiChar χ a m 0 = 0 :=
  if_pos rfl

lemma psiChar_of_ne_zero {d : ZS3} (χ : QChar d) (a : Bool) (m : ℤ) {z : ZS3} (hz : z ≠ 0) :
    psiChar χ a m z = qCharEval χ (posAssoc z) * sgnPow a z *
      Complex.exp (-(((2 * Real.pi * ((m : ℝ) + charAngle χ) * theta z : ℝ) : ℂ) * Complex.I)) :=
  if_neg hz

lemma psiChar_of_emb1_pos {d : ZS3} (χ : QChar d) (a : Bool) (m : ℤ) {z : ZS3}
    (hz : 0 < emb1 z) :
    psiChar χ a m z = qCharEval χ z * sgnPow a z *
      Complex.exp (-(((2 * Real.pi * ((m : ℝ) + charAngle χ) * theta z : ℝ) : ℂ) * Complex.I)) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  rw [psiChar_of_ne_zero χ a m hz0, posAssoc_of_pos hz]

lemma psiChar_of_isTP {d : ZS3} (χ : QChar d) (a : Bool) (m : ℤ) {z : ZS3} (hz : IsTP z) :
    psiChar χ a m z = qCharEval χ z *
      Complex.exp (-(((2 * Real.pi * ((m : ℝ) + charAngle χ) * theta z : ℝ) : ℂ) * Complex.I)) := by
  rw [psiChar_of_emb1_pos χ a m hz.emb1_pos, sgnPow_of_isTP a hz, mul_one]

lemma psiChar_true {d : ZS3} (χ : QChar d) (m : ℤ) (z : ZS3) :
    psiChar χ true m z = ((sgnN z : ℤ) : ℂ) * psiChar χ false m z := by
  by_cases hz : z = 0
  · subst hz; simp [psiChar_zero_arg]
  · rw [psiChar_of_ne_zero χ true m hz, psiChar_of_ne_zero χ false m hz, sgnPow_true,
      sgnPow_false]
    ring

lemma psiChar_neg {d : ZS3} (χ : QChar d) (a : Bool) (m : ℤ) (z : ZS3) :
    psiChar χ a m (-z) = psiChar χ a m z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [psiChar_of_ne_zero χ a m (neg_ne_zero.mpr hz), psiChar_of_ne_zero χ a m hz,
      posAssoc_neg hz, sgnPow_neg, theta_neg]

lemma psiChar_one_arg {d : ZS3} (χ : QChar d) (a : Bool) (m : ℤ) : psiChar χ a m 1 = 1 := by
  rw [psiChar_of_isTP χ a m isTP_one, qCharEval_one, theta_one]
  simp

lemma psiChar_mul {d : ZS3} (χ : QChar d) (a : Bool) (m : ℤ) {x y : ZS3}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    psiChar χ a m (x * y) = psiChar χ a m x * psiChar χ a m y := by
  rw [psiChar_of_ne_zero χ a m (mul_ne_zero hx hy), psiChar_of_ne_zero χ a m hx,
    psiChar_of_ne_zero χ a m hy, posAssoc_mul hx hy, qCharEval_mul, sgnPow_mul,
    theta_mul hx hy, psi_exp_add]
  ring

lemma psiChar_eta {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) (m : ℤ) :
    psiChar χ a m eta = 1 := by
  rw [psiChar_of_isTP χ a m isTP_eta, ← etaZpow_one, theta_etaZpow, Int.cast_one, mul_one,
    etaZpow_one, ← exp_two_pi_I_charAngle hd χ, ← Complex.exp_add]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (charAngle χ : ℂ) +
      -(((2 * Real.pi * ((m : ℝ) + charAngle χ) : ℝ) : ℂ) * Complex.I) =
      ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

lemma psiChar_etaZpow {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) (m : ℤ) (k : ℤ) :
    psiChar χ a m (etaZpow k) = 1 := by
  have hne : ∀ j : ℤ, etaZpow j ≠ 0 := fun j => (isTP_etaZpow j).ne_zero
  have h1 : ∀ n : ℕ, psiChar χ a m (etaZpow (n : ℤ)) = 1 := by
    intro n
    induction n with
    | zero => simpa [etaZpow_zero] using psiChar_one_arg χ a m
    | succ n ih =>
      rw [Nat.cast_succ, etaZpow_add, psiChar_mul χ a m (hne _) (hne _),
        ih, etaZpow_one, psiChar_eta hd χ a m, mul_one]
  cases k with
  | ofNat n => exact h1 n
  | negSucc n =>
    have hmul : psiChar χ a m (etaZpow (Int.negSucc n)) *
        psiChar χ a m (etaZpow ((n + 1 : ℕ) : ℤ)) = 1 := by
      rw [← psiChar_mul χ a m (hne _) (hne _), ← etaZpow_add,
        show Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0 by omega, etaZpow_zero, psiChar_one_arg]
    rw [h1 (n + 1), mul_one] at hmul
    exact hmul

lemma psiChar_etaZpow_mul {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) (m : ℤ) (k : ℤ)
    (x : ZS3) : psiChar χ a m (etaZpow k * x) = psiChar χ a m x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [psiChar_mul χ a m (isTP_etaZpow k).ne_zero hx, psiChar_etaZpow hd χ a m k, one_mul]

lemma psiChar_of_associated {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) (m : ℤ)
    {x y : ZS3} (h : Associated x y) : psiChar χ a m x = psiChar χ a m y := by
  rcases h with ⟨u, rfl⟩
  rcases (isUnit_iff_signed_etaZpow (u : ZS3)).mp u.isUnit with ⟨s, n, hu⟩
  rw [hu]
  cases s
  · have : x * ((if false = true then 1 else -1) * etaZpow n) = -(etaZpow n * x) := by
      simp only [Bool.false_eq_true, if_false]; ring
    rw [this, psiChar_neg, psiChar_etaZpow_mul hd]
  · have : x * ((if true = true then 1 else -1) * etaZpow n) = etaZpow n * x := by
      simp only [if_true]; ring
    rw [this, psiChar_etaZpow_mul hd]

lemma psiChar_of_isUnit_mul {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) (m : ℤ)
    {u : ZS3} (hu : IsUnit u) (x : ZS3) : psiChar χ a m (u * x) = psiChar χ a m x := by
  rcases hu with ⟨v, rfl⟩
  exact (psiChar_of_associated hd χ a m ⟨v, by rw [mul_comm]⟩).symm

lemma psiChar_toRep {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) (m : ℤ) (x : ZS3) :
    psiChar χ a m (toRep x) = psiChar χ a m x :=
  psiChar_of_associated hd χ a m (toRep_associated x)

lemma psiChar_toRep_mul {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) (m : ℤ)
    {x y : ZS3} (hx : x ≠ 0) (hy : y ≠ 0) :
    psiChar χ a m (toRep (x * y)) = psiChar χ a m x * psiChar χ a m y := by
  rw [psiChar_toRep hd, psiChar_mul χ a m hx hy]

lemma norm_psiChar_apply {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) (m : ℤ)
    {z : ZS3} (hz : z ≠ 0) :
    ‖psiChar χ a m z‖ = if IsCoprime z d then 1 else 0 := by
  rw [psiChar_of_ne_zero χ a m hz, norm_mul, norm_mul, norm_psi_exp, norm_sgnPow a hz,
    mul_one, mul_one, qCharEval, norm_qChar_apply hd χ _]
  by_cases hc : IsCoprime z d
  · simp [hc, isUnit_qModMk_iff.mpr ((isCoprime_posAssoc_iff z d).mpr hc)]
  · simp [hc, mt isUnit_qModMk_iff.mp (mt (isCoprime_posAssoc_iff z d).mp hc)]

lemma norm_psiChar_le_one {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) (m : ℤ) (z : ZS3) :
    ‖psiChar χ a m z‖ ≤ 1 := by
  by_cases hz : z = 0
  · subst hz; simp [psiChar_zero_arg]
  · rw [norm_psiChar_apply hd χ a m hz]; split_ifs <;> norm_num

lemma psiChar_eq_zero_of_not_isCoprime {d : ZS3} (χ : QChar d) (a : Bool) (m : ℤ) {z : ZS3}
    (h : ¬ IsCoprime z d) : psiChar χ a m z = 0 := by
  by_cases hz : z = 0
  · subst hz; exact psiChar_zero_arg χ a m
  · rw [psiChar_of_ne_zero χ a m hz,
      qCharEval_eq_zero_of_not_isCoprime χ (mt (isCoprime_posAssoc_iff z d).mp h), zero_mul,
      zero_mul]

lemma psiChar_ne_zero_iff {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) (m : ℤ) {z : ZS3}
    (hz : z ≠ 0) : psiChar χ a m z ≠ 0 ↔ IsCoprime z d := by
  rw [← norm_ne_zero_iff, norm_psiChar_apply hd χ a m hz]
  split_ifs with h <;> simp [h]

lemma psiChar_sq {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) (m : ℤ) (z : ZS3) :
    psiChar χ a m z ^ 2 = psiChar (χ ^ 2) false (sqFreq χ m) z := by
  by_cases hz : z = 0
  · subst hz; simp [psiChar_zero_arg]
  · rw [psiChar_of_ne_zero χ a m hz, psiChar_of_ne_zero (χ ^ 2) false (sqFreq χ m) hz, mul_pow,
      mul_pow, sgnPow_sq a hz, sgnPow_false, mul_one, mul_one,
      show qCharEval χ (posAssoc z) ^ 2 = qCharEval (χ ^ 2) (posAssoc z) by
        unfold qCharEval; rw [sq, sq, MulChar.mul_apply],
      ← Complex.exp_nat_mul]
    congr 2
    have hω := sqFreq_add_charAngle hd χ m
    push_cast
    have hωC : ((sqFreq χ m : ℤ) : ℂ) + (charAngle (χ ^ 2) : ℂ) =
        2 * ((m : ℂ) + (charAngle χ : ℂ)) := by exact_mod_cast hω
    linear_combination (2 * (Real.pi : ℂ) * (theta z : ℂ) * Complex.I) * hωC

lemma psiChar_zero_of_eta_one {d : ZS3} (hd : d ≠ 0) {χ : QChar d}
    (heps : qCharEval χ eta = 1) (a : Bool) {z : ZS3} (hz : 0 < emb1 z) :
    psiChar χ a 0 z = qCharEval χ z * sgnPow a z := by
  rw [psiChar_of_emb1_pos χ a 0 hz, (charAngle_eq_zero_iff hd χ).mpr heps]
  simp

lemma psiChar_one_false_zero {d : ZS3} (hd : d ≠ 0) {z : ZS3} (hz : z ≠ 0) :
    psiChar (1 : QChar d) false 0 z = if IsCoprime z d then 1 else 0 := by
  rw [psiChar_of_ne_zero _ false 0 hz, charAngle_one hd, qCharEval_one_apply, sgnPow_false]
  simp [isCoprime_posAssoc_iff]

lemma psiChar_changeLevel {d1 d2 : ZS3} (hd2 : d2 ≠ 0) (h : d1 ∣ d2) (χ : QChar d1)
    (a : Bool) (m : ℤ) {z : ZS3} (hz : IsCoprime z d2) :
    psiChar (qChangeLevel h χ) a m z = psiChar χ a m z := by
  by_cases hz0 : z = 0
  · subst hz0; rw [psiChar_zero_arg, psiChar_zero_arg]
  · rw [psiChar_of_ne_zero _ a m hz0, psiChar_of_ne_zero _ a m hz0,
      qChangeLevel_eval_of_isCoprime h χ ((isCoprime_posAssoc_iff z d2).mpr hz),
      charAngle_changeLevel hd2 h χ]

lemma psiChar_im_zero_of_quadratic {d : ZS3} (hd : d ≠ 0) {χ : QChar d}
    (heps : qCharEval χ eta = 1) (hχ2 : χ ^ 2 = 1) (a : Bool) (z : ZS3) :
    (psiChar χ a 0 z).im = 0 := by
  by_cases hz : z = 0
  · subst hz; simp [psiChar_zero_arg]
  · rw [psiChar_of_ne_zero χ a 0 hz, (charAngle_eq_zero_iff hd χ).mpr heps]
    obtain ⟨r1, h1⟩ : ∃ r : ℝ, qCharEval χ (posAssoc z) = (r : ℂ) := by
      unfold qCharEval
      by_cases hu : IsUnit (qModMk d (posAssoc z))
      · have hsq : χ (qModMk d (posAssoc z)) ^ 2 = 1 := by
          have h : (χ ^ 2) (qModMk d (posAssoc z)) = (1 : QChar d) (qModMk d (posAssoc z)) := by
            rw [hχ2]
          rwa [sq, MulChar.mul_apply, MulChar.one_apply hu, ← sq] at h
        have hfac : (χ (qModMk d (posAssoc z)) - 1) * (χ (qModMk d (posAssoc z)) + 1) = 0 := by
          linear_combination hsq
        rcases mul_eq_zero.mp hfac with h | h
        · exact ⟨1, by rw [sub_eq_zero.mp h]; simp⟩
        · exact ⟨-1, by rw [eq_neg_of_add_eq_zero_left h]; simp⟩
      · exact ⟨0, by rw [MulChar.map_nonunit χ hu]; simp⟩
    obtain ⟨r2, h2⟩ : ∃ r : ℝ, sgnPow a z = (r : ℂ) := by
      cases a
      · exact ⟨1, by simp⟩
      · exact ⟨((sgnN z : ℤ) : ℝ), by simp⟩
    rw [h1, h2]
    simp

lemma psiChar_false_add_true {d : ZS3} (χ : QChar d) (m : ℤ) {z : ZS3} (hz : IsRep z) :
    psiChar χ false m z + psiChar χ true m z =
      if IsPrimary z then 2 * psiChar χ false m z else 0 := by
  rw [psiChar_true]
  by_cases hp : IsPrimary z
  · rw [if_pos hp, hp.sgnN_eq_one]; push_cast; ring
  · rw [if_neg hp]
    have hs : sgnN z = -1 := by
      rcases sgnN_eq_one_or_neg_one hz.ne_zero with h | h
      · exact absurd (hz.isPrimary_iff_sgnN.mpr h) hp
      · exact h
    rw [hs]; push_cast; ring

end

end ZS3Mitsui
