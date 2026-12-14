import Mathlib

/-!
# ZS3Arithmetic: arithmetic foundation for Z[sqrt 3] (port of QGold5Arithmetic)

Ring `ZS3 := Zsqrtd 3`, namespace `ZS3Mitsui`. Depends on Mathlib only.

## INTERFACE DIFFERENCES FROM THE TEMPLATE (QGold5Arithmetic) -- read before porting

Renamed, meaning unchanged:
* `QGold` -> `ZS3`; `qgold_norm_eq_zero_iff`, `qgold_norm_ne_zero`, `qgold_mul_star`,
  `qgold_isUnit_iff`, `qgold_div_rem` -> `zs3_norm_eq_zero_iff`, `zs3_norm_ne_zero`,
  `zs3_mul_star`, `zs3_isUnit_iff`, `zs3_div_rem`; instances `instIsDomainZS3`,
  `instEuclideanDomainZS3`.
* `epsUnit` -> `eta` (= ⟨2, 1⟩), `epsZpow` -> `etaZpow`, and every `..._epsZpow...` lemma ->
  `..._etaZpow...` (`isUnit_etaZpow`, `etaZpow_zero`, `etaZpow_one`, `etaZpow_add`,
  `isTP_etaZpow`, `norm_etaZpow`, `isTP_unit_iff_exists_etaZpow`,
  `exists_unique_etaZpow_isPrimary`).
* `isUnit_iff_signed_u0Zpow` -> `isUnit_iff_signed_etaZpow` (units are plus or minus `etaZpow n`).
* `toPrimary` -> `toRep`, one for one: `toRep_zero`, `toRep_isRep` (was `toPrimary_isPrimary`,
  now concludes `IsRep`), `toRep_associated`, `toRep_eq_of_isRep` (alias `toRep_of_isRep`; the
  old `toPrimary_eq_of_isPrimary` is `toRep_eq_of_isPrimary`), `toRep_eq_iff_associated`,
  `qnorm_toRep`, `toRep_one`, `toRep_mul`.
* `exists_unique_primary_associate` -> `exists_unique_rep_associate` (with `IsRep`).

Removed (no analogue in Z[sqrt 3]):
* `phi`, `phiBar` and all their lemmas, `sqrt5_*`; `u0`, `u0Zpow` and their lemmas (there is NO
  unit of norm -1; see `norm_eq_one_of_isUnit`); `epsZpow_eq_u0Zpow`; `qnorm_ne_two`,
  `qnorm_ne_three`, `four_le_qnorm_of_prime` (false here: use `two_le_qnorm_of_prime`).

Restated (same name, different statement or constants):
* Norm: `z.norm` is `Zsqrtd.norm`; `zs3_norm_def : z.norm = z.re ^ 2 - 3 * z.im ^ 2`.
* `emb1 z = z.re + z.im * sqrt 3`, `emb2 z = z.re - z.im * sqrt 3`.
  `emb1_add_emb2 : emb1 z + emb2 z = 2 * z.re` (a real number, no integer cast of a trace),
  `emb1_sub_emb2 : emb1 z - emb2 z = 2 * z.im * sqrt 3`,
  `im_eq_emb_sub : z.im = (emb1 z - emb2 z) / (2 * sqrt 3)`,
  `re_eq_emb_comb : z.re = (emb1 z + emb2 z) / 2`.
* `IsTP z := 0 < z.re ∧ 0 < z.norm` (was `0 < 2 * z.re + z.im ∧ 0 < z.norm`).
* Real constant: `etaR = 2 + sqrt 3` plays the role of `phi ^ 2`. Dictionary:
  `phi ^ 2` -> `etaR`, `phi ^ 4` -> `etaR ^ 2`, `phi ^ (2 * k)` -> `etaR ^ k`.
  `emb1_etaZpow : emb1 (etaZpow k) = etaR ^ k`, `emb2_etaZpow : emb2 (etaZpow k) = etaR ^ (-k)`.
  Available: `etaR_pos`, `one_lt_etaR`, `three_lt_etaR`, `etaR_lt_four`, `etaR_inv`
  (`etaR⁻¹ = 2 - sqrt 3`), `etaR_sq` (`etaR ^ 2 = 4 * etaR - 1`), `etaR_add_inv`, `log_etaR_pos`,
  `sqrt3_pos`, `sqrt3_sq`, `sqrt3_gt` (17/10 < sqrt 3), `sqrt3_lt` (sqrt 3 < 7/4),
  `one_lt_sqrt3`, `sqrt3_lt_two`.
* `unit_gap_lemma : IsUnit u → 1 < emb1 u → etaR ≤ emb1 u`.
* `IsPrimary z := IsRep z ∧ 0 < z.norm` (a DEFINITION CHANGE: `h.1 : IsRep z`, `h.2 : 0 < z.norm`;
  the template shape is the lemma `isPrimary_iff_tp : IsPrimary z ↔ IsTP z ∧ emb2 z ≤ emb1 z ∧
  emb1 z < etaR ^ 2 * emb2 z`; use `h.isTP`, `h.isRep`, `h.emb1_pos`, `h.emb2_pos`).
  IsPrimary is a fundamental domain only for TOTALLY POSITIVE elements modulo `etaZpow k`;
  elements of negative norm have NO primary associate.
* `IsPrimary.emb_bounds`: `sqrt N / etaR < emb2 z ∧ emb2 z ≤ sqrt N ∧ sqrt N ≤ emb1 z ∧
  emb1 z < etaR * sqrt N` with `N = qnorm z` (constant `etaR` in place of `phi ^ 2`).
* `IsPrimary.coord_bounds`: `|z.re| ≤ 2 * sqrt N ∧ |z.im| ≤ 2 * sqrt N` (constant 2, was 4).
* `qPrimaryBox X`: half-width `2 * (Nat.sqrt X + 1)` (was 4 * ...); equal to `qRepBox X`.
* `qPrimaryBall X := (qRepBall X).filter IsPrimary`; `mem_qPrimaryBall` unchanged in shape.
* `qDivisors z` now ranges over IsRep divisors: `mem_qDivisors : d ∈ qDivisors z ↔ IsRep d ∧ d ∣ z`.
  `mem_qPrimeDivisors : p ∈ qPrimeDivisors z ↔ IsRep p ∧ Prime p ∧ p ∣ z`.
* `qLambda z` is defined through `∃ p k, IsRep p ∧ Prime p ∧ 1 ≤ k ∧ Associated (p ^ k) z`
  (IsRep in place of IsPrimary). `qMu`, `qLambda` lemmas keep their names and statements:
  `qMu_zero`, `qMu_one`, `qPrimeDivisors_of_associated`, `qMu_of_associated`, `qMu_abs_le_one`,
  `associated_of_prime_dvd_prime`, `associated_pow_of_associated`, `qLambda_nonneg`,
  `qLambda_of_associated`, `qLambda_prime`, `qLambda_prime_pow`, `qLambda_le_log_qnorm`.
* `main_of_primary_targets`: the hypothesis carries the extra parity condition
  `(z.re + z.im) % 2 ≠ 0` on the primary target, and the conclusion is the frozen Z[sqrt 3]
  statement (with `0 < z.re`, `0 < z.norm`, parity, `(N : ℤ) ≤ z.norm`).

New:
* `two_le_qnorm_of_prime`, `zs3_norm_def`, `qnorm_eq_abs_emb : qnorm z = |emb1 z| * |emb2 z|`.
* `eta`, `norm_eta`, `isUnit_eta`, `emb1_eta`, `emb2_eta`, `isTP_eta`, `etaZpow_neg_mul`,
  `etaZpow_mul_neg`, `etaZpow_natCast`, `emb1Hom_apply`, `emb2Hom_apply`.
* `norm_eq_one_of_isUnit`, `norm_eq_of_associated`, `norm_unit_mul`, `norm_etaZpow_mul`,
  `qnorm_etaZpow_mul`, `emb1_pos_unit_iff_exists_etaZpow`.
* `IsRep z := 0 < emb1 z ∧ |emb2 z| ≤ emb1 z ∧ emb1 z < etaR ^ 2 * |emb2 z|`: representative
  system for ALL nonzero elements modulo units. API: `IsRep.emb1_pos`, `IsRep.ne_zero`,
  `IsRep.emb2_ne_zero`, `IsRep.abs_emb2_pos`, `IsRep.norm_ne_zero`, `IsRep.norm_pos_iff_emb2_pos`,
  `IsRep.isPrimary_iff` (`IsPrimary z ↔ 0 < z.norm`), `IsRep.isPrimary_iff_emb2_pos`,
  `IsRep.isPrimary_iff_sgnN`, `IsRep.isPrimary_or_norm_neg`, `IsRep.qnorm_eq`
  (`qnorm z = emb1 z * |emb2 z|`), `IsRep.emb2_eq_sgnN_mul_abs`, `isRep_one`,
  `isRep_etaZpow_mul_iff`, `exists_unique_etaZpow_isRep`, `IsPrimary.isRep`, `IsPrimary.norm_pos`.
* `IsRep.emb_bounds` (`sqrt N / etaR < |emb2 z| ∧ |emb2 z| ≤ sqrt N ∧ sqrt N ≤ emb1 z ∧
  emb1 z < etaR * sqrt N`), `IsRep.emb_sum_le` (`emb1 z + |emb2 z| ≤ 4 * sqrt N`),
  `IsRep.coord_bounds` (`|z.re| ≤ 2 * sqrt N ∧ |z.im| ≤ 2 * sqrt N`),
  `IsRep.im_bound` (`|z.im| * sqrt 3 ≤ 2 * sqrt N`).
* toRep extras: `toRep_eq_zero_iff`, `toRep_ne_zero`, `norm_toRep`, `toRep_toRep`,
  `toRep_unit_mul`, `toRep_mul_unit`, `toRep_etaZpow_mul`, `toRep_neg`, `toRep_of_isUnit`,
  `toRep_isPrimary_iff`, `toRep_isPrimary_of_norm_pos`, `toRep_isPrimary_of_isTP`,
  `toRep_isTP_of_norm_pos`, `qMu_toRep`, `qLambda_toRep`.
* `sgnN z : ℤ := Int.sign z.norm` (narrow class character): `sgnN_zero`, `sgnN_one`, `sgnN_mul`,
  `sgnN_neg`, `sgnN_pow`, `sgnN_of_isUnit`, `sgnN_etaZpow`, `sgnN_of_associated`,
  `sgnN_unit_mul`, `sgnN_toRep`, `sgnN_eq_one_iff`, `sgnN_eq_neg_one_iff`, `sgnN_eq_zero_iff`,
  `sgnN_eq_one_or_neg_one`, `sgnN_mul_self`, `sgnN_of_isTP`, `sgnN_abs_le_one`,
  `sgnN_mul_qnorm` (`sgnN z * qnorm z = z.norm`), casts `sgnN_cast_mul_qnorm`, `sgnN_cast_mul`,
  `sgnN_ccast_mul`, `sgnN_cast_sq`, `sgnN_cast_abs_le_one`, `sgnN_ccast_norm_le_one`,
  `IsPrimary.sgnN_eq_one`.
* Finsets `qRepBox`, `qRepBall` (`mem_qRepBall : z ∈ qRepBall X ↔ IsRep z ∧ qnorm z ≤ X`),
  `qRepPrimes` (`mem_qRepPrimes`), `qPrimaryBall_subset_qRepBall`,
  `qPrimaryPrimes_subset_qRepPrimes`.
* Parity of `re + im`: `parity_mul`, `parity_unit`, `parity_unit_mul`, `parity_etaZpow_mul`,
  `parity_of_associated`, `parity_toRep`.
-/

namespace ZS3Mitsui

open scoped BigOperators Classical

abbrev ZS3 := Zsqrtd 3

/-! ### Section 1: Basic algebraic properties -/

private theorem three_nonsquare : ∀ n : ℤ, (3 : ℤ) ≠ n * n := by
  intro n h
  have h1 : n ≤ 1 := by
    by_contra hc
    have : 2 ≤ n := by omega
    nlinarith
  have h2 : -1 ≤ n := by
    by_contra hc
    have : n ≤ -2 := by omega
    nlinarith
  interval_cases n <;> norm_num at h

lemma zs3_norm_eq_zero_iff (z : ZS3) : z.norm = 0 ↔ z = 0 :=
  Zsqrtd.norm_eq_zero three_nonsquare z

instance instIsDomainZS3 : IsDomain ZS3 := by
  have : NoZeroDivisors ZS3 := ⟨fun {a b} h => by
    have hn : a.norm * b.norm = 0 := by rw [← Zsqrtd.norm_mul, h, Zsqrtd.norm_zero]
    rcases mul_eq_zero.mp hn with h | h
    · exact Or.inl ((zs3_norm_eq_zero_iff a).mp h)
    · exact Or.inr ((zs3_norm_eq_zero_iff b).mp h)⟩
  exact NoZeroDivisors.to_isDomain ZS3

lemma zs3_norm_ne_zero {z : ZS3} (hz : z ≠ 0) : z.norm ≠ 0 :=
  mt (zs3_norm_eq_zero_iff z).mp hz

lemma zs3_norm_def (z : ZS3) : z.norm = z.re ^ 2 - 3 * z.im ^ 2 := by
  rw [Zsqrtd.norm_def]; ring

lemma zs3_mul_star (z : ZS3) : z * star z = (z.norm : ZS3) :=
  (Zsqrtd.norm_eq_mul_conj z).symm

lemma zs3_isUnit_iff (z : ZS3) : IsUnit z ↔ z.norm.natAbs = 1 :=
  Zsqrtd.norm_eq_one_iff.symm

def qnorm (z : ZS3) : ℕ := z.norm.natAbs

@[simp] lemma qnorm_zero : qnorm 0 = 0 := by simp [qnorm]
@[simp] lemma qnorm_one : qnorm 1 = 1 := by simp [qnorm]
@[simp] lemma qnorm_neg (z : ZS3) : qnorm (-z) = qnorm z := by
  simp [qnorm, Zsqrtd.norm_neg]

lemma qnorm_mul (x y : ZS3) : qnorm (x * y) = qnorm x * qnorm y := by
  simp [qnorm, Zsqrtd.norm_mul, Int.natAbs_mul]

lemma qnorm_pow (x : ZS3) (k : ℕ) : qnorm (x ^ k) = qnorm x ^ k := by
  induction k with
  | zero => simp
  | succ n ih => rw [pow_succ, qnorm_mul, ih, pow_succ]

lemma qnorm_eq_zero_iff (z : ZS3) : qnorm z = 0 ↔ z = 0 := by
  simp [qnorm, zs3_norm_eq_zero_iff]

lemma qnorm_pos_iff (z : ZS3) : 0 < qnorm z ↔ z ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, qnorm_eq_zero_iff]

lemma qnorm_eq_one_iff (z : ZS3) : qnorm z = 1 ↔ IsUnit z :=
  (zs3_isUnit_iff z).symm

lemma qnorm_dvd_of_dvd {a b : ZS3} (h : a ∣ b) : qnorm a ∣ qnorm b := by
  rcases h with ⟨c, rfl⟩
  rw [qnorm_mul]
  exact dvd_mul_right _ _

lemma qnorm_eq_of_associated {a b : ZS3} (h : Associated a b) : qnorm a = qnorm b := by
  rcases h with ⟨u, rfl⟩
  rw [qnorm_mul, (qnorm_eq_one_iff _).mpr u.isUnit, mul_one]

/-- Replaces the template lemma with constant 4, which is false here
(`1 + sqrt 3` is a prime of absolute norm 2). -/
lemma two_le_qnorm_of_prime {p : ZS3} (hp : Prime p) : 2 ≤ qnorm p := by
  have h0 : qnorm p ≠ 0 := (qnorm_eq_zero_iff p).not.mpr hp.ne_zero
  have h1 : qnorm p ≠ 1 := (qnorm_eq_one_iff p).not.mpr hp.not_isUnit
  omega

/-! ### Section 2: Euclidean division -/

private lemma int_round_sq (x n : ℤ) (hn : n ≠ 0) :
    ∃ q : ℤ, 4 * (x - q * n) ^ 2 ≤ n ^ 2 := by
  have hpos : ∀ (y m : ℤ), 0 < m → ∃ q : ℤ, 4 * (y - q * m) ^ 2 ≤ m ^ 2 := by
    intro y m hm
    set r := Int.emod y m
    have hr0 : 0 ≤ r := Int.emod_nonneg y (ne_of_gt hm)
    have hrm : r < m := Int.emod_lt_of_pos y hm
    have hdiv : m * (y / m) + r = y := Int.mul_ediv_add_emod y m
    by_cases hle : 2 * r ≤ m
    · refine ⟨y / m, ?_⟩
      have hsub : y - (y / m) * m = r := by linarith
      rw [hsub]; nlinarith
    · refine ⟨y / m + 1, ?_⟩
      have hsub : y - (y / m + 1) * m = r - m := by linarith
      rw [hsub]; nlinarith
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · rcases hpos x (-n) (by omega) with ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    have heq : x - -q * n = x - q * -n := by ring
    rw [heq]; nlinarith
  · exact hpos x n hgt

lemma zs3_div_rem (a b : ZS3) (hb : b ≠ 0) :
    ∃ q r : ZS3, a = b * q + r ∧ qnorm r < qnorm b := by
  set n : ℤ := b.norm with hn_def
  have hn : n ≠ 0 := zs3_norm_ne_zero hb
  set c : ZS3 := a * star b with hc_def
  rcases int_round_sq c.re n hn with ⟨q1, hq1⟩
  rcases int_round_sq c.im n hn with ⟨q2, hq2⟩
  set q : ZS3 := ⟨q1, q2⟩ with hq_def
  set r : ZS3 := a - b * q with hr_def
  refine ⟨q, r, by rw [hr_def]; ring, ?_⟩
  have hrb : r * star b = ⟨c.re - q1 * n, c.im - q2 * n⟩ := by
    have h1 : r * star b = c - (b * star b) * q := by rw [hr_def, hc_def]; ring
    rw [h1, zs3_mul_star, ← hn_def]
    ext
    · simp [hq_def]; ring
    · simp [hq_def]; ring
  have hnorm_lhs : (r * star b).norm = r.norm * n := by
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj]
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = c.re - q1 * n := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, Y = c.im - q2 * n := ⟨_, rfl⟩
  rw [← hX] at hq1 hrb
  rw [← hY] at hq2 hrb
  have hnorm_rhs : (r * star b).norm = X ^ 2 - 3 * Y ^ 2 := by
    rw [hrb, zs3_norm_def]
  have hn2 : (0 : ℤ) < n ^ 2 := by positivity
  have hlt_sq : |r.norm * n| < n ^ 2 := by
    rw [← hnorm_lhs, hnorm_rhs, abs_lt]
    constructor <;> nlinarith only [hq1, hq2, hn2, sq_nonneg X, sq_nonneg Y]
  have hlt_abs : |r.norm| * |n| < |n| * |n| := by
    rw [← abs_mul, ← sq, sq_abs]; exact hlt_sq
  have hrlt : |r.norm| < |n| := lt_of_mul_lt_mul_right hlt_abs (abs_pos.mpr hn).le
  have h3 : ((qnorm r : ℕ) : ℤ) < ((qnorm b : ℕ) : ℤ) := by
    simpa [qnorm, Int.natCast_natAbs] using hrlt
  exact_mod_cast h3

noncomputable instance instEuclideanDomainZS3 : EuclideanDomain ZS3 where
  quotient := fun a b =>
    if hb : b = 0 then 0 else Classical.choose (zs3_div_rem a b hb)
  remainder := fun a b =>
    if hb : b = 0 then a else Classical.choose (Classical.choose_spec (zs3_div_rem a b hb))
  quotient_zero := fun a => by simp
  quotient_mul_add_remainder_eq := fun a b => by
    by_cases hb : b = 0
    · simp [hb]
    · simp only [dif_neg hb]
      exact (Classical.choose_spec (Classical.choose_spec (zs3_div_rem a b hb))).1.symm
  r := fun a b => qnorm a < qnorm b
  r_wellFounded := InvImage.wf qnorm wellFounded_lt
  remainder_lt := fun a b hb => by
    simp only [dif_neg hb]
    exact (Classical.choose_spec (Classical.choose_spec (zs3_div_rem a b hb))).2
  mul_left_not_lt := fun a b hb => by
    show ¬ qnorm (a * b) < qnorm a
    rw [qnorm_mul]
    have hbp : 1 ≤ qnorm b := (qnorm_pos_iff b).mpr hb
    nlinarith

/-! ### Section 3: sqrt 3, the fundamental unit as a real number, and the two real embeddings -/

lemma sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma sqrt3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by
  have : (17 / 10 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [sqrt3_sq]; norm_num
  nlinarith [sqrt3_pos]

lemma sqrt3_lt : Real.sqrt 3 < 7 / 4 := by
  have : Real.sqrt 3 ^ 2 < (7 / 4 : ℝ) ^ 2 := by rw [sqrt3_sq]; norm_num
  nlinarith [sqrt3_pos]

lemma one_lt_sqrt3 : (1 : ℝ) < Real.sqrt 3 := by linarith [sqrt3_gt]

lemma sqrt3_lt_two : Real.sqrt 3 < 2 := by linarith [sqrt3_lt]

/-- The fundamental unit `2 + sqrt 3` as a real number. -/
noncomputable def etaR : ℝ := 2 + Real.sqrt 3

lemma etaR_pos : 0 < etaR := by unfold etaR; linarith [sqrt3_pos]
lemma one_lt_etaR : 1 < etaR := by unfold etaR; linarith [sqrt3_pos]
lemma three_lt_etaR : 3 < etaR := by unfold etaR; linarith [one_lt_sqrt3]
lemma etaR_lt_four : etaR < 4 := by unfold etaR; linarith [sqrt3_lt_two]

lemma etaR_inv : etaR⁻¹ = 2 - Real.sqrt 3 := by
  have h : etaR * (2 - Real.sqrt 3) = 1 := by
    unfold etaR
    linear_combination -sqrt3_sq
  exact inv_eq_of_mul_eq_one_right h

lemma etaR_sq : etaR ^ 2 = 4 * etaR - 1 := by
  unfold etaR
  linear_combination sqrt3_sq

lemma etaR_add_inv : etaR + etaR⁻¹ = 4 := by rw [etaR_inv]; unfold etaR; ring

lemma log_etaR_pos : 0 < Real.log etaR := Real.log_pos one_lt_etaR

noncomputable def emb1 (z : ZS3) : ℝ := (z.re : ℝ) + (z.im : ℝ) * Real.sqrt 3
noncomputable def emb2 (z : ZS3) : ℝ := (z.re : ℝ) - (z.im : ℝ) * Real.sqrt 3

@[simp] lemma emb1_zero : emb1 0 = 0 := by simp [emb1]
@[simp] lemma emb2_zero : emb2 0 = 0 := by simp [emb2]
@[simp] lemma emb1_one : emb1 1 = 1 := by simp [emb1]
@[simp] lemma emb2_one : emb2 1 = 1 := by simp [emb2]

lemma emb1_add (x y : ZS3) : emb1 (x + y) = emb1 x + emb1 y := by
  simp only [emb1, Zsqrtd.re_add, Zsqrtd.im_add, Int.cast_add]; ring

lemma emb2_add (x y : ZS3) : emb2 (x + y) = emb2 x + emb2 y := by
  simp only [emb2, Zsqrtd.re_add, Zsqrtd.im_add, Int.cast_add]; ring

lemma emb1_neg (x : ZS3) : emb1 (-x) = -emb1 x := by
  simp only [emb1, Zsqrtd.re_neg, Zsqrtd.im_neg, Int.cast_neg]; ring

lemma emb2_neg (x : ZS3) : emb2 (-x) = -emb2 x := by
  simp only [emb2, Zsqrtd.re_neg, Zsqrtd.im_neg, Int.cast_neg]; ring

lemma emb1_sub (x y : ZS3) : emb1 (x - y) = emb1 x - emb1 y := by
  rw [sub_eq_add_neg, emb1_add, emb1_neg, sub_eq_add_neg]

lemma emb2_sub (x y : ZS3) : emb2 (x - y) = emb2 x - emb2 y := by
  rw [sub_eq_add_neg, emb2_add, emb2_neg, sub_eq_add_neg]

lemma emb1_mul (x y : ZS3) : emb1 (x * y) = emb1 x * emb1 y := by
  simp only [emb1, Zsqrtd.re_mul, Zsqrtd.im_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  linear_combination -((x.im : ℝ) * (y.im : ℝ)) * sqrt3_sq

lemma emb2_mul (x y : ZS3) : emb2 (x * y) = emb2 x * emb2 y := by
  simp only [emb2, Zsqrtd.re_mul, Zsqrtd.im_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  linear_combination -((x.im : ℝ) * (y.im : ℝ)) * sqrt3_sq

noncomputable def emb1Hom : ZS3 →+* ℝ where
  toFun := emb1
  map_one' := emb1_one
  map_mul' := emb1_mul
  map_zero' := emb1_zero
  map_add' := emb1_add

noncomputable def emb2Hom : ZS3 →+* ℝ where
  toFun := emb2
  map_one' := emb2_one
  map_mul' := emb2_mul
  map_zero' := emb2_zero
  map_add' := emb2_add

@[simp] lemma emb1Hom_apply (z : ZS3) : emb1Hom z = emb1 z := rfl
@[simp] lemma emb2Hom_apply (z : ZS3) : emb2Hom z = emb2 z := rfl

lemma emb1_pow (x : ZS3) (n : ℕ) : emb1 (x ^ n) = emb1 x ^ n :=
  emb1Hom.map_pow x n

lemma emb2_pow (x : ZS3) (n : ℕ) : emb2 (x ^ n) = emb2 x ^ n :=
  emb2Hom.map_pow x n

lemma emb1_add_emb2 (z : ZS3) : emb1 z + emb2 z = 2 * (z.re : ℝ) := by
  simp only [emb1, emb2]; ring

lemma emb1_sub_emb2 (z : ZS3) : emb1 z - emb2 z = 2 * (z.im : ℝ) * Real.sqrt 3 := by
  simp only [emb1, emb2]; ring

lemma emb1_mul_emb2 (z : ZS3) : emb1 z * emb2 z = (z.norm : ℝ) := by
  simp only [emb1, emb2, Zsqrtd.norm_def, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  linear_combination -((z.im : ℝ) ^ 2) * sqrt3_sq

lemma emb1_inj : Function.Injective emb1 := by
  intro x y h
  have h0 : emb1 (x - y) = 0 := by rw [emb1_sub, h, sub_self]
  have hn : ((x - y).norm : ℝ) = 0 := by rw [← emb1_mul_emb2, h0, zero_mul]
  have hn' : (x - y).norm = 0 := by exact_mod_cast hn
  exact sub_eq_zero.mp ((zs3_norm_eq_zero_iff (x - y)).mp hn')

lemma emb2_inj : Function.Injective emb2 := by
  intro x y h
  have h0 : emb2 (x - y) = 0 := by rw [emb2_sub, h, sub_self]
  have hn : ((x - y).norm : ℝ) = 0 := by rw [← emb1_mul_emb2, h0, mul_zero]
  have hn' : (x - y).norm = 0 := by exact_mod_cast hn
  exact sub_eq_zero.mp ((zs3_norm_eq_zero_iff (x - y)).mp hn')

lemma emb1_ne_zero {z : ZS3} (hz : z ≠ 0) : emb1 z ≠ 0 := by
  intro h; exact hz (emb1_inj (by rw [h, emb1_zero]))

lemma emb2_ne_zero {z : ZS3} (hz : z ≠ 0) : emb2 z ≠ 0 := by
  intro h; exact hz (emb2_inj (by rw [h, emb2_zero]))

lemma im_eq_emb_sub (z : ZS3) : (z.im : ℝ) = (emb1 z - emb2 z) / (2 * Real.sqrt 3) := by
  rw [emb1_sub_emb2, mul_assoc, mul_comm (z.im : ℝ), ← mul_assoc,
    mul_div_cancel_left₀ _ (by positivity [sqrt3_pos] : (2 * Real.sqrt 3) ≠ 0)]

lemma re_eq_emb_comb (z : ZS3) : (z.re : ℝ) = (emb1 z + emb2 z) / 2 := by
  rw [emb1_add_emb2]; ring

lemma qnorm_eq_abs_emb (z : ZS3) : (qnorm z : ℝ) = |emb1 z| * |emb2 z| := by
  rw [← abs_mul, emb1_mul_emb2, qnorm, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-! ### Section 4: Total positivity and the unit group -/

def IsTP (z : ZS3) : Prop := 0 < z.re ∧ 0 < z.norm

lemma isTP_iff_emb (z : ZS3) : IsTP z ↔ 0 < emb1 z ∧ 0 < emb2 z := by
  constructor
  · rintro ⟨htr, hnm⟩
    have hs : 0 < emb1 z + emb2 z := by
      rw [emb1_add_emb2]
      have : (0 : ℝ) < (z.re : ℝ) := by exact_mod_cast htr
      linarith
    have hp : 0 < emb1 z * emb2 z := by rw [emb1_mul_emb2]; exact_mod_cast hnm
    constructor
    · by_contra h; push_neg at h
      have h2 : emb2 z ≤ 0 := by nlinarith
      nlinarith
    · by_contra h; push_neg at h
      have h1 : emb1 z ≤ 0 := by nlinarith
      nlinarith
  · rintro ⟨h1, h2⟩
    constructor
    · have : (0 : ℝ) < 2 * (z.re : ℝ) := by rw [← emb1_add_emb2]; linarith
      have h3 : (0 : ℝ) < (z.re : ℝ) := by linarith
      exact_mod_cast h3
    · have : (0 : ℝ) < (z.norm : ℝ) := by rw [← emb1_mul_emb2]; positivity
      exact_mod_cast this

lemma IsTP.emb1_pos {z : ZS3} (h : IsTP z) : 0 < emb1 z := ((isTP_iff_emb z).mp h).1
lemma IsTP.emb2_pos {z : ZS3} (h : IsTP z) : 0 < emb2 z := ((isTP_iff_emb z).mp h).2
lemma IsTP.ne_zero {z : ZS3} (h : IsTP z) : z ≠ 0 := by
  intro hz; subst hz; simpa using h.1

lemma IsTP.norm_eq_qnorm {z : ZS3} (h : IsTP z) : (qnorm z : ℝ) = emb1 z * emb2 z := by
  rw [emb1_mul_emb2, qnorm, ← Int.cast_natCast, Int.natAbs_of_nonneg h.2.le]

lemma IsTP.add {x y : ZS3} (hx : IsTP x) (hy : IsTP y) : IsTP (x + y) := by
  rw [isTP_iff_emb, emb1_add, emb2_add]
  exact ⟨add_pos hx.emb1_pos hy.emb1_pos, add_pos hx.emb2_pos hy.emb2_pos⟩

lemma IsTP.mul {x y : ZS3} (hx : IsTP x) (hy : IsTP y) : IsTP (x * y) := by
  rw [isTP_iff_emb, emb1_mul, emb2_mul]
  exact ⟨mul_pos hx.emb1_pos hy.emb1_pos, mul_pos hx.emb2_pos hy.emb2_pos⟩

lemma isTP_one : IsTP 1 := by
  rw [isTP_iff_emb, emb1_one, emb2_one]; exact ⟨zero_lt_one, zero_lt_one⟩

/-- The fundamental unit `2 + sqrt 3`. -/
def eta : ZS3 := ⟨2, 1⟩

lemma norm_eta : eta.norm = 1 := by
  simp [eta, Zsqrtd.norm_def]

lemma isUnit_eta : IsUnit eta := (zs3_isUnit_iff eta).mpr (by simp [norm_eta])

lemma emb1_eta : emb1 eta = etaR := by simp [emb1, eta, etaR]
lemma emb2_eta : emb2 eta = etaR⁻¹ := by rw [etaR_inv]; simp [emb2, eta]

lemma isTP_eta : IsTP eta := by
  rw [isTP_iff_emb, emb1_eta, emb2_eta]
  exact ⟨etaR_pos, inv_pos.mpr etaR_pos⟩

noncomputable def etaZpow (k : ℤ) : ZS3 := ((isUnit_eta.unit ^ k : ZS3ˣ) : ZS3)

lemma isUnit_etaZpow (k : ℤ) : IsUnit (etaZpow k) := (isUnit_eta.unit ^ k).isUnit

lemma etaZpow_zero : etaZpow 0 = 1 := by simp [etaZpow]

lemma etaZpow_one : etaZpow 1 = eta := by simp [etaZpow]

lemma etaZpow_add (m n : ℤ) : etaZpow (m + n) = etaZpow m * etaZpow n := by
  simp [etaZpow, zpow_add]

lemma etaZpow_neg_mul (k : ℤ) : etaZpow (-k) * etaZpow k = 1 := by
  rw [← etaZpow_add, neg_add_cancel, etaZpow_zero]

lemma etaZpow_mul_neg (k : ℤ) : etaZpow k * etaZpow (-k) = 1 := by
  rw [← etaZpow_add, add_neg_cancel, etaZpow_zero]

lemma etaZpow_natCast (n : ℕ) : etaZpow (n : ℤ) = eta ^ n := by
  simp [etaZpow]

lemma emb1_etaZpow (k : ℤ) : emb1 (etaZpow k) = etaR ^ k := by
  have h := congrArg Units.val (map_zpow (Units.map (emb1Hom : ZS3 →* ℝ)) isUnit_eta.unit k)
  rw [Units.val_zpow_eq_zpow_val] at h
  simp only [Units.coe_map, IsUnit.unit_spec] at h
  have h2 : emb1 (etaZpow k) = emb1 eta ^ k := h
  rw [h2, emb1_eta]

lemma emb2_etaZpow (k : ℤ) : emb2 (etaZpow k) = etaR ^ (-k) := by
  have h := congrArg Units.val (map_zpow (Units.map (emb2Hom : ZS3 →* ℝ)) isUnit_eta.unit k)
  rw [Units.val_zpow_eq_zpow_val] at h
  simp only [Units.coe_map, IsUnit.unit_spec] at h
  have h2 : emb2 (etaZpow k) = emb2 eta ^ k := h
  rw [zpow_neg, ← inv_zpow, h2, emb2_eta]

lemma isTP_etaZpow (k : ℤ) : IsTP (etaZpow k) := by
  rw [isTP_iff_emb, emb1_etaZpow, emb2_etaZpow]
  exact ⟨zpow_pos etaR_pos _, zpow_pos etaR_pos _⟩

lemma norm_etaZpow (k : ℤ) : (etaZpow k).norm = 1 := by
  have h : ((etaZpow k).norm : ℝ) = 1 := by
    rw [← emb1_mul_emb2, emb1_etaZpow, emb2_etaZpow, ← zpow_add₀ etaR_pos.ne', add_neg_cancel,
      zpow_zero]
  exact_mod_cast h

/-- No unit of `ZS3` has `1 < emb1 u < 2 + sqrt 3`. -/
lemma unit_gap_lemma {u : ZS3} (hu : IsUnit u) (h1 : 1 < emb1 u) : etaR ≤ emb1 u := by
  by_contra hlt
  push_neg at hlt
  have hna : u.norm.natAbs = 1 := (zs3_isUnit_iff u).mp hu
  have hnorm : |emb1 u * emb2 u| = 1 := by
    rw [emb1_mul_emb2]
    have h12 : u.norm = 1 ∨ u.norm = -1 := by
      have := Int.natAbs_eq u.norm; omega
    rcases h12 with h | h <;> simp [h]
  have habs2 : |emb2 u| < 1 := by
    rw [abs_mul, abs_of_pos (by linarith)] at hnorm
    have h2 : |emb2 u| = (emb1 u)⁻¹ := by
      field_simp [(by linarith : emb1 u ≠ 0)] at hnorm ⊢; linarith
    rw [h2]
    exact inv_lt_one_of_one_lt₀ h1
  rcases abs_lt.mp habs2 with ⟨hlo, hhi⟩
  have hs := emb1_add_emb2 u
  have hd := emb1_sub_emb2 u
  have hE : etaR = 2 + Real.sqrt 3 := rfl
  have hre1 : (0 : ℝ) < (u.re : ℝ) := by linarith
  have hre2 : (u.re : ℝ) < 3 := by linarith [sqrt3_lt]
  have him1 : (0 : ℝ) < (u.im : ℝ) := by
    by_contra hc
    push_neg at hc
    nlinarith [sqrt3_pos]
  have him2 : (u.im : ℝ) < 2 := by
    by_contra hc
    push_neg at hc
    nlinarith [sqrt3_gt, sqrt3_lt]
  have hre1' : 0 < u.re := by exact_mod_cast hre1
  have hre2' : u.re < 3 := by exact_mod_cast hre2
  have him1' : 0 < u.im := by exact_mod_cast him1
  have him2' : u.im < 2 := by exact_mod_cast him2
  have him : u.im = 1 := by omega
  have hre : u.re = 1 ∨ u.re = 2 := by omega
  rcases hre with hr | hr
  · have hn := zs3_norm_def u
    rw [hr, him] at hn
    norm_num at hn
    rw [hn] at hna
    exact absurd hna (by decide)
  · have : emb1 u = etaR := by simp [emb1, etaR, hr, him]
    linarith

lemma isUnit_iff_signed_etaZpow (u : ZS3) :
    IsUnit u ↔ ∃ (s : Bool) (n : ℤ), u = (if s then 1 else -1) * etaZpow n := by
  constructor
  · intro hu
    have hne : emb1 u ≠ 0 := emb1_ne_zero hu.ne_zero
    set s : Bool := decide (0 < emb1 u)
    set v : ZS3 := (if s then 1 else -1) * u
    have hv_unit : IsUnit v := by
      dsimp [v]; split_ifs
      · simpa using hu
      · exact (isUnit_one.neg).mul hu
    have hv_pos : 0 < emb1 v := by
      dsimp [v, s]; split_ifs with h
      · simp only [decide_eq_true_eq] at h; simpa [emb1_mul] using h
      · simp only [decide_eq_true_eq, not_lt] at h
        have hlt : emb1 u < 0 := lt_of_le_of_ne h hne
        simp [emb1_neg]; linarith
    set n : ℤ := ⌊Real.log (emb1 v) / Real.log etaR⌋
    set w : ZS3 := v * etaZpow (-n)
    have hw_unit : IsUnit w := hv_unit.mul (isUnit_etaZpow (-n))
    have hw_emb1 : emb1 w = emb1 v * etaR ^ (-n) := by
      rw [emb1_mul, emb1_etaZpow]
    have hfloor_le : (n : ℝ) ≤ Real.log (emb1 v) / Real.log etaR := Int.floor_le _
    have hlt_floor : Real.log (emb1 v) / Real.log etaR < (n : ℝ) + 1 := Int.lt_floor_add_one _
    have hlog_ge : (n : ℝ) * Real.log etaR ≤ Real.log (emb1 v) :=
      (le_div_iff₀ log_etaR_pos).mp hfloor_le
    have hlog_lt : Real.log (emb1 v) < ((n : ℝ) + 1) * Real.log etaR :=
      (div_lt_iff₀ log_etaR_pos).mp hlt_floor
    have hw_ge1 : 1 ≤ emb1 w := by
      rw [hw_emb1, zpow_neg, ← div_eq_mul_inv, one_le_div (zpow_pos etaR_pos n)]
      have h1 : Real.exp ((n : ℝ) * Real.log etaR) ≤ Real.exp (Real.log (emb1 v)) :=
        Real.exp_le_exp.mpr hlog_ge
      rw [Real.exp_log hv_pos] at h1
      have h2 : etaR ^ n = Real.exp ((n : ℝ) * Real.log etaR) := by
        rw [← Real.rpow_intCast etaR n, Real.rpow_def_of_pos etaR_pos, mul_comm]
      linarith
    have hw_lt : emb1 w < etaR := by
      rw [hw_emb1, zpow_neg, ← div_eq_mul_inv, div_lt_iff₀ (zpow_pos etaR_pos n)]
      have h1 : Real.exp (Real.log (emb1 v)) < Real.exp (((n : ℝ) + 1) * Real.log etaR) :=
        Real.exp_lt_exp.mpr hlog_lt
      rw [Real.exp_log hv_pos] at h1
      have h2 : etaR * etaR ^ n = Real.exp (((n : ℝ) + 1) * Real.log etaR) := by
        rw [add_mul, one_mul, Real.exp_add, Real.exp_log etaR_pos,
          ← Real.rpow_intCast etaR n, Real.rpow_def_of_pos etaR_pos, mul_comm (n : ℝ), mul_comm]
      linarith
    have hw_eq1 : emb1 w = 1 := by
      by_contra hne1
      have hgt1 : 1 < emb1 w := lt_of_le_of_ne hw_ge1 (Ne.symm hne1)
      linarith [unit_gap_lemma hw_unit hgt1]
    have hw1 : w = 1 := emb1_inj (by rw [hw_eq1, emb1_one])
    refine ⟨s, n, ?_⟩
    have hv_eq : v = etaZpow n := by
      calc v = v * (etaZpow (-n) * etaZpow n) := by
              rw [← etaZpow_add, neg_add_cancel, etaZpow_zero, mul_one]
        _ = w * etaZpow n := by ring
        _ = etaZpow n := by rw [hw1, one_mul]
    dsimp [v] at hv_eq
    split_ifs at hv_eq ⊢
    · simpa using hv_eq
    · calc u = -(-1 * u) := by ring
        _ = -etaZpow n := by rw [hv_eq]
        _ = -1 * etaZpow n := by ring
  · rintro ⟨s, n, rfl⟩
    split_ifs
    · simpa using isUnit_etaZpow n
    · exact (isUnit_one.neg).mul (isUnit_etaZpow n)

/-- Every unit of `ZS3` has norm `+1` (there is no unit of norm `-1`). -/
lemma norm_eq_one_of_isUnit {u : ZS3} (hu : IsUnit u) : u.norm = 1 := by
  rcases (isUnit_iff_signed_etaZpow u).mp hu with ⟨s, n, rfl⟩
  cases s
  · simp [Zsqrtd.norm_neg, norm_etaZpow]
  · simp [norm_etaZpow]

lemma norm_eq_of_associated {a b : ZS3} (h : Associated a b) : a.norm = b.norm := by
  rcases h with ⟨u, rfl⟩
  rw [Zsqrtd.norm_mul, norm_eq_one_of_isUnit u.isUnit, mul_one]

lemma norm_unit_mul {u : ZS3} (hu : IsUnit u) (z : ZS3) : (u * z).norm = z.norm := by
  rw [Zsqrtd.norm_mul, norm_eq_one_of_isUnit hu, one_mul]

lemma norm_etaZpow_mul (k : ℤ) (z : ZS3) : (etaZpow k * z).norm = z.norm :=
  norm_unit_mul (isUnit_etaZpow k) z

lemma qnorm_etaZpow_mul (k : ℤ) (z : ZS3) : qnorm (etaZpow k * z) = qnorm z := by
  rw [qnorm_mul, (qnorm_eq_one_iff _).mpr (isUnit_etaZpow k), one_mul]

/-- Units with positive first embedding are exactly the powers of `eta`. -/
lemma emb1_pos_unit_iff_exists_etaZpow (u : ZS3) :
    (0 < emb1 u ∧ IsUnit u) ↔ ∃ k : ℤ, u = etaZpow k := by
  constructor
  · rintro ⟨hpos, hu⟩
    rcases (isUnit_iff_signed_etaZpow u).mp hu with ⟨s, n, rfl⟩
    cases s
    · exfalso
      simp only [Bool.false_eq_true, ↓reduceIte, emb1_mul, emb1_neg, emb1_one,
        emb1_etaZpow] at hpos
      have := zpow_pos etaR_pos n
      linarith
    · exact ⟨n, by simp⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(isTP_etaZpow k).emb1_pos, isUnit_etaZpow k⟩

lemma isTP_unit_iff_exists_etaZpow (u : ZS3) :
    (IsTP u ∧ IsUnit u) ↔ ∃ k : ℤ, u = etaZpow k := by
  constructor
  · rintro ⟨htp, hu⟩
    exact (emb1_pos_unit_iff_exists_etaZpow u).mp ⟨htp.emb1_pos, hu⟩
  · rintro ⟨k, rfl⟩
    exact ⟨isTP_etaZpow k, isUnit_etaZpow k⟩

/-! ### Section 5: The representative system `IsRep`, primary elements, unit balancing -/

/-- Representative system for ALL nonzero elements modulo units (two components:
positive norm and negative norm). -/
def IsRep (z : ZS3) : Prop :=
  0 < emb1 z ∧ |emb2 z| ≤ emb1 z ∧ emb1 z < etaR ^ 2 * |emb2 z|

/-- Fundamental domain for totally positive elements modulo the units `etaZpow k`. -/
def IsPrimary (z : ZS3) : Prop := IsRep z ∧ 0 < z.norm

lemma IsRep.emb1_pos {z : ZS3} (h : IsRep z) : 0 < emb1 z := h.1

lemma IsRep.ne_zero {z : ZS3} (h : IsRep z) : z ≠ 0 := by
  intro hz; subst hz; simpa using h.1

lemma IsRep.emb2_ne_zero {z : ZS3} (h : IsRep z) : emb2 z ≠ 0 :=
  ZS3Mitsui.emb2_ne_zero h.ne_zero

lemma IsRep.abs_emb2_pos {z : ZS3} (h : IsRep z) : 0 < |emb2 z| := abs_pos.mpr h.emb2_ne_zero

lemma IsRep.norm_ne_zero {z : ZS3} (h : IsRep z) : z.norm ≠ 0 := zs3_norm_ne_zero h.ne_zero

lemma IsRep.norm_pos_iff_emb2_pos {z : ZS3} (h : IsRep z) : 0 < z.norm ↔ 0 < emb2 z := by
  have h1 := h.1
  have he : (z.norm : ℝ) = emb1 z * emb2 z := (emb1_mul_emb2 z).symm
  constructor
  · intro hn
    have h0 : (0 : ℝ) < (z.norm : ℝ) := by exact_mod_cast hn
    rw [he] at h0
    by_contra hc
    push_neg at hc
    nlinarith
  · intro h2
    have h0 : (0 : ℝ) < (z.norm : ℝ) := by rw [he]; exact mul_pos h1 h2
    exact_mod_cast h0

lemma IsRep.isPrimary_iff {z : ZS3} (h : IsRep z) : IsPrimary z ↔ 0 < z.norm :=
  ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩

lemma IsRep.isPrimary_iff_emb2_pos {z : ZS3} (h : IsRep z) : IsPrimary z ↔ 0 < emb2 z :=
  h.isPrimary_iff.trans h.norm_pos_iff_emb2_pos

lemma IsRep.isPrimary_or_norm_neg {z : ZS3} (h : IsRep z) : IsPrimary z ∨ z.norm < 0 := by
  rcases lt_or_gt_of_ne h.norm_ne_zero with hn | hn
  · exact Or.inr hn
  · exact Or.inl ⟨h, hn⟩

lemma IsPrimary.isRep {z : ZS3} (h : IsPrimary z) : IsRep z := h.1
lemma IsPrimary.norm_pos {z : ZS3} (h : IsPrimary z) : 0 < z.norm := h.2
lemma IsPrimary.ne_zero {z : ZS3} (h : IsPrimary z) : z ≠ 0 := h.1.ne_zero
lemma IsPrimary.emb1_pos {z : ZS3} (h : IsPrimary z) : 0 < emb1 z := h.1.1
lemma IsPrimary.emb2_pos {z : ZS3} (h : IsPrimary z) : 0 < emb2 z :=
  h.1.norm_pos_iff_emb2_pos.mp h.2
lemma IsPrimary.isTP {z : ZS3} (h : IsPrimary z) : IsTP z :=
  (isTP_iff_emb z).mpr ⟨h.emb1_pos, h.emb2_pos⟩

/-- The template's definition of `IsPrimary` (with `phi ^ 4` replaced by `etaR ^ 2`). -/
lemma isPrimary_iff_tp (z : ZS3) :
    IsPrimary z ↔ IsTP z ∧ emb2 z ≤ emb1 z ∧ emb1 z < etaR ^ 2 * emb2 z := by
  constructor
  · intro h
    have h2 := h.1.2
    rw [abs_of_pos h.emb2_pos] at h2
    exact ⟨h.isTP, h2⟩
  · rintro ⟨htp, h1, h2⟩
    refine ⟨⟨htp.emb1_pos, ?_⟩, htp.2⟩
    rw [abs_of_pos htp.emb2_pos]
    exact ⟨h1, h2⟩

private lemma exists_unique_scale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃! k : ℤ, etaR ^ (-k) * b ≤ etaR ^ k * a ∧
      etaR ^ k * a < etaR ^ 2 * (etaR ^ (-k) * b) := by
  have h2log : 0 < 2 * Real.log etaR := by linarith [log_etaR_pos]
  let r : ℝ := Real.log (a / b) / (2 * Real.log etaR)
  let k0 : ℤ := -⌊r⌋
  have hchar : ∀ k : ℤ, (etaR ^ (-k) * b ≤ etaR ^ k * a ∧
      etaR ^ k * a < etaR ^ 2 * (etaR ^ (-k) * b)) ↔ k = k0 := by
    intro k
    have hA : 0 < etaR ^ k * a := mul_pos (zpow_pos etaR_pos _) ha
    have hB : 0 < etaR ^ (-k) * b := mul_pos (zpow_pos etaR_pos _) hb
    have hratio : etaR ^ k * a / (etaR ^ (-k) * b) = etaR ^ (2 * k) * (a / b) := by
      rw [mul_div_mul_comm, ← zpow_sub₀ etaR_pos.ne']
      congr 2; ring
    have hlog_ratio : Real.log (etaR ^ k * a / (etaR ^ (-k) * b)) =
        (2 * (k : ℝ)) * Real.log etaR + Real.log (a / b) := by
      rw [hratio, Real.log_mul (zpow_pos etaR_pos _).ne' (div_pos ha hb).ne',
        ← Real.rpow_intCast etaR (2 * k), Real.log_rpow etaR_pos]
      push_cast; ring
    constructor
    · rintro ⟨hle, hlt⟩
      have hr1 : 1 ≤ etaR ^ k * a / (etaR ^ (-k) * b) := (one_le_div hB).mpr hle
      have hr2 : etaR ^ k * a / (etaR ^ (-k) * b) < etaR ^ 2 := (div_lt_iff₀ hB).mpr hlt
      have hl1 : 0 ≤ Real.log (etaR ^ k * a / (etaR ^ (-k) * b)) := Real.log_nonneg hr1
      have hl2 : Real.log (etaR ^ k * a / (etaR ^ (-k) * b)) < 2 * Real.log etaR := by
        have := Real.log_lt_log (div_pos hA hB) hr2
        rwa [Real.log_pow] at this
      rw [hlog_ratio] at hl1 hl2
      have hfl1 : (-k : ℤ) ≤ ⌊r⌋ := by
        rw [Int.le_floor]
        dsimp [r]
        rw [le_div_iff₀ h2log]
        push_cast; linarith
      have hfl2 : ⌊r⌋ < (-k : ℤ) + 1 := by
        have : r < ((-k : ℤ) : ℝ) + 1 := by
          dsimp [r]
          rw [div_lt_iff₀ h2log]
          push_cast; linarith
        exact Int.floor_lt.mpr (by exact_mod_cast this)
      dsimp [k0]; omega
    · intro hk
      subst hk
      constructor
      · have hle : (⌊r⌋ : ℝ) ≤ r := Int.floor_le r
        have hl1 : 0 ≤ Real.log (etaR ^ k0 * a / (etaR ^ (-k0) * b)) := by
          rw [hlog_ratio]
          dsimp [k0, r] at hle ⊢
          have := (le_div_iff₀ h2log).mp hle
          push_cast; linarith
        have hr1 : 1 ≤ etaR ^ k0 * a / (etaR ^ (-k0) * b) := by
          have := Real.exp_le_exp.mpr hl1
          rwa [Real.exp_zero, Real.exp_log (div_pos hA hB)] at this
        exact (one_le_div hB).mp hr1
      · have hlt : r < (⌊r⌋ : ℝ) + 1 := Int.lt_floor_add_one r
        have hl2 : Real.log (etaR ^ k0 * a / (etaR ^ (-k0) * b)) < 2 * Real.log etaR := by
          rw [hlog_ratio]
          dsimp [k0, r] at hlt ⊢
          have := (div_lt_iff₀ h2log).mp hlt
          push_cast; linarith
        have hr2 : etaR ^ k0 * a / (etaR ^ (-k0) * b) < etaR ^ 2 := by
          have := Real.exp_lt_exp.mpr hl2
          rw [Real.exp_log (div_pos hA hB)] at this
          have hp2 : Real.exp (2 * Real.log etaR) = etaR ^ 2 := by
            have h2 : (2 : ℝ) * Real.log etaR = Real.log (etaR ^ 2) := by
              rw [Real.log_pow]; norm_num
            rw [h2, Real.exp_log (pow_pos etaR_pos 2)]
          linarith
        exact (div_lt_iff₀ hB).mp hr2
  exact ⟨k0, (hchar k0).mpr rfl, fun k hk => (hchar k).mp hk⟩

lemma isRep_etaZpow_mul_iff (k : ℤ) (z : ZS3) :
    IsRep (etaZpow k * z) ↔ 0 < emb1 z ∧ etaR ^ (-k) * |emb2 z| ≤ etaR ^ k * emb1 z ∧
      etaR ^ k * emb1 z < etaR ^ 2 * (etaR ^ (-k) * |emb2 z|) := by
  have hk : 0 < etaR ^ k := zpow_pos etaR_pos k
  unfold IsRep
  rw [emb1_mul, emb2_mul, emb1_etaZpow, emb2_etaZpow, abs_mul,
    abs_of_pos (zpow_pos etaR_pos (-k))]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    by_contra hc
    push_neg at hc
    nlinarith
  · rintro ⟨h1, h2⟩
    exact ⟨mul_pos hk h1, h2⟩

lemma exists_unique_etaZpow_isRep {z : ZS3} (hz : z ≠ 0) (hpos : 0 < emb1 z) :
    ∃! k : ℤ, IsRep (etaZpow k * z) := by
  obtain ⟨k, hk, huniq⟩ := exists_unique_scale hpos (abs_pos.mpr (emb2_ne_zero hz))
  exact ⟨k, (isRep_etaZpow_mul_iff k z).mpr ⟨hpos, hk⟩,
    fun m hm => huniq m ((isRep_etaZpow_mul_iff m z).mp hm).2⟩

lemma exists_unique_etaZpow_isPrimary {z : ZS3} (hz : IsTP z) :
    ∃! k : ℤ, IsPrimary (etaZpow k * z) := by
  obtain ⟨k, hk, huniq⟩ := exists_unique_etaZpow_isRep hz.ne_zero hz.emb1_pos
  exact ⟨k, ⟨hk, by rw [norm_etaZpow_mul]; exact hz.2⟩, fun m hm => huniq m hm.1⟩

lemma exists_unique_rep_associate {z : ZS3} (hz : z ≠ 0) :
    ∃! w : ZS3, IsRep w ∧ Associated w z := by
  have h1ne : emb1 z ≠ 0 := emb1_ne_zero hz
  have hex : ∃ u : ZS3, IsUnit u ∧ 0 < emb1 (u * z) := by
    rcases lt_or_gt_of_ne h1ne with h1 | h1
    · refine ⟨-1, isUnit_one.neg, ?_⟩
      rw [emb1_mul, emb1_neg, emb1_one]; linarith
    · exact ⟨1, isUnit_one, by rwa [one_mul]⟩
  rcases hex with ⟨u, hu, hpos⟩
  have hne : u * z ≠ 0 := mul_ne_zero hu.ne_zero hz
  rcases exists_unique_etaZpow_isRep hne hpos with ⟨k, hk, _⟩
  have hu' : IsUnit (etaZpow k * u) := (isUnit_etaZpow k).mul hu
  have hass_z : Associated (etaZpow k * (u * z)) z := by
    rw [← mul_assoc]
    exact associated_unit_mul_left z _ hu'
  refine ⟨etaZpow k * (u * z), ⟨hk, hass_z⟩, ?_⟩
  rintro w ⟨hw, hw_assoc⟩
  have hassoc : Associated w (etaZpow k * (u * z)) := hw_assoc.trans hass_z.symm
  rcases hassoc with ⟨v, hv⟩
  have hv_pos : 0 < emb1 (v : ZS3) := by
    have he1 : emb1 w * emb1 (v : ZS3) = emb1 (etaZpow k * (u * z)) := by
      rw [← emb1_mul, hv]
    have h3 := hk.1
    rw [← he1] at h3
    have h4 := hw.1
    by_contra hc
    push_neg at hc
    nlinarith
  rcases (emb1_pos_unit_iff_exists_etaZpow (v : ZS3)).mp ⟨hv_pos, v.isUnit⟩ with ⟨m, hm⟩
  have hrep_m : IsRep (etaZpow m * w) := by
    rw [mul_comm, ← hm, hv]; exact hk
  have hrep_0 : IsRep (etaZpow 0 * w) := by
    rw [etaZpow_zero, one_mul]; exact hw
  have hm0 : m = 0 := (exists_unique_etaZpow_isRep hw.ne_zero hw.1).unique hrep_m hrep_0
  subst hm0
  rw [etaZpow_zero] at hm
  rw [← hv, hm, mul_one]

/-- The canonical `IsRep` associate of `z` (and `0` for `z = 0`). Replaces the template's
`toPrimary`. -/
noncomputable def toRep (z : ZS3) : ZS3 :=
  if hz : z = 0 then 0 else Classical.choose (exists_unique_rep_associate hz)

@[simp] lemma toRep_zero : toRep 0 = 0 := by simp [toRep]

lemma toRep_isRep {z : ZS3} (hz : z ≠ 0) : IsRep (toRep z) := by
  simp only [toRep, dif_neg hz]
  exact (Classical.choose_spec (exists_unique_rep_associate hz)).1.1

lemma toRep_associated (z : ZS3) : Associated (toRep z) z := by
  by_cases hz : z = 0
  · subst hz; simp
  · simp only [toRep, dif_neg hz]
    exact (Classical.choose_spec (exists_unique_rep_associate hz)).1.2

lemma toRep_eq_of_isRep {z : ZS3} (hz : IsRep z) : toRep z = z := by
  have hne : z ≠ 0 := hz.ne_zero
  exact (exists_unique_rep_associate hne).unique
    ⟨toRep_isRep hne, toRep_associated z⟩ ⟨hz, Associated.refl z⟩

lemma toRep_of_isRep {z : ZS3} (hz : IsRep z) : toRep z = z := toRep_eq_of_isRep hz

lemma toRep_eq_of_isPrimary {z : ZS3} (hz : IsPrimary z) : toRep z = z :=
  toRep_eq_of_isRep hz.1

lemma toRep_eq_iff_associated {x y : ZS3} :
    toRep x = toRep y ↔ Associated x y := by
  constructor
  · intro h
    exact (toRep_associated x).symm.trans (h ▸ toRep_associated y)
  · intro h
    by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := by
        rcases h with ⟨u, hu⟩; simpa using hu.symm
      subst hy; rfl
    · have hy : y ≠ 0 := fun h0 => hx (by
        rcases h.symm with ⟨u, hu⟩; rw [h0, zero_mul] at hu; exact hu.symm)
      exact (exists_unique_rep_associate hx).unique
        ⟨toRep_isRep hx, toRep_associated x⟩
        ⟨toRep_isRep hy, (toRep_associated y).trans h.symm⟩

lemma toRep_eq_zero_iff (z : ZS3) : toRep z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have := toRep_associated z
    rw [h] at this
    rcases this with ⟨u, hu⟩
    simpa using hu.symm
  · rintro rfl; exact toRep_zero

lemma toRep_ne_zero {z : ZS3} (hz : z ≠ 0) : toRep z ≠ 0 := (toRep_isRep hz).ne_zero

lemma qnorm_toRep (z : ZS3) : qnorm (toRep z) = qnorm z :=
  qnorm_eq_of_associated (toRep_associated z)

lemma norm_toRep (z : ZS3) : (toRep z).norm = z.norm :=
  norm_eq_of_associated (toRep_associated z)

lemma isRep_one : IsRep 1 := by
  refine ⟨by rw [emb1_one]; exact zero_lt_one, by rw [emb1_one, emb2_one, abs_one], ?_⟩
  rw [emb1_one, emb2_one, abs_one, mul_one]
  exact one_lt_pow₀ one_lt_etaR (by norm_num)

lemma isPrimary_one : IsPrimary 1 := ⟨isRep_one, by simp⟩

@[simp] lemma toRep_one : toRep 1 = 1 := toRep_eq_of_isRep isRep_one

@[simp] lemma toRep_toRep (z : ZS3) : toRep (toRep z) = toRep z :=
  toRep_eq_iff_associated.mpr (toRep_associated z)

lemma toRep_mul (x y : ZS3) : toRep (x * y) = toRep (toRep x * toRep y) := by
  rw [toRep_eq_iff_associated]
  exact ((toRep_associated x).mul_mul (toRep_associated y)).symm

lemma toRep_unit_mul {u : ZS3} (hu : IsUnit u) (z : ZS3) : toRep (u * z) = toRep z :=
  toRep_eq_iff_associated.mpr (associated_unit_mul_left z u hu)

lemma toRep_mul_unit {u : ZS3} (hu : IsUnit u) (z : ZS3) : toRep (z * u) = toRep z := by
  rw [mul_comm]; exact toRep_unit_mul hu z

lemma toRep_etaZpow_mul (k : ℤ) (z : ZS3) : toRep (etaZpow k * z) = toRep z :=
  toRep_unit_mul (isUnit_etaZpow k) z

@[simp] lemma toRep_neg (z : ZS3) : toRep (-z) = toRep z := by
  rw [← neg_one_mul]; exact toRep_unit_mul isUnit_one.neg z

lemma toRep_of_isUnit {u : ZS3} (hu : IsUnit u) : toRep u = 1 := by
  have := toRep_mul_unit hu 1
  rwa [one_mul, toRep_one] at this

lemma toRep_isPrimary_iff {z : ZS3} (hz : z ≠ 0) : IsPrimary (toRep z) ↔ 0 < z.norm := by
  rw [(toRep_isRep hz).isPrimary_iff, norm_toRep]

lemma toRep_isPrimary_of_norm_pos {z : ZS3} (h : 0 < z.norm) : IsPrimary (toRep z) := by
  have hz : z ≠ 0 := by
    rintro rfl
    simp at h
  exact (toRep_isPrimary_iff hz).mpr h

lemma toRep_isPrimary_of_isTP {z : ZS3} (h : IsTP z) : IsPrimary (toRep z) :=
  toRep_isPrimary_of_norm_pos h.2

lemma toRep_isTP_of_norm_pos {z : ZS3} (h : 0 < z.norm) : IsTP (toRep z) :=
  (toRep_isPrimary_of_norm_pos h).isTP

/-! ### Section 5b: The sign of the norm (narrow class character) -/

/-- Sign of the norm, with values in `ℤ` (`1`, `-1`, and `0` only at `0`). -/
def sgnN (z : ZS3) : ℤ := Int.sign z.norm

@[simp] lemma sgnN_zero : sgnN 0 = 0 := by simp [sgnN]
@[simp] lemma sgnN_one : sgnN 1 = 1 := by simp [sgnN]

lemma sgnN_mul (x y : ZS3) : sgnN (x * y) = sgnN x * sgnN y := by
  simp [sgnN, Zsqrtd.norm_mul, Int.sign_mul]

@[simp] lemma sgnN_neg (z : ZS3) : sgnN (-z) = sgnN z := by
  simp [sgnN, Zsqrtd.norm_neg]

lemma sgnN_pow (z : ZS3) (k : ℕ) : sgnN (z ^ k) = sgnN z ^ k := by
  induction k with
  | zero => simp
  | succ n ih => rw [pow_succ, sgnN_mul, ih, pow_succ]

lemma sgnN_of_isUnit {u : ZS3} (hu : IsUnit u) : sgnN u = 1 := by
  simp [sgnN, norm_eq_one_of_isUnit hu]

lemma sgnN_etaZpow (k : ℤ) : sgnN (etaZpow k) = 1 := sgnN_of_isUnit (isUnit_etaZpow k)

lemma sgnN_of_associated {x y : ZS3} (h : Associated x y) : sgnN x = sgnN y := by
  unfold sgnN; rw [norm_eq_of_associated h]

lemma sgnN_unit_mul {u : ZS3} (hu : IsUnit u) (z : ZS3) : sgnN (u * z) = sgnN z := by
  rw [sgnN_mul, sgnN_of_isUnit hu, one_mul]

@[simp] lemma sgnN_toRep (z : ZS3) : sgnN (toRep z) = sgnN z :=
  sgnN_of_associated (toRep_associated z)

lemma sgnN_eq_one_iff (z : ZS3) : sgnN z = 1 ↔ 0 < z.norm := Int.sign_eq_one_iff_pos

lemma sgnN_eq_neg_one_iff (z : ZS3) : sgnN z = -1 ↔ z.norm < 0 := Int.sign_eq_neg_one_iff_neg

lemma sgnN_eq_zero_iff (z : ZS3) : sgnN z = 0 ↔ z = 0 := by
  unfold sgnN
  rw [Int.sign_eq_zero_iff_zero, zs3_norm_eq_zero_iff]

lemma sgnN_eq_one_or_neg_one {z : ZS3} (hz : z ≠ 0) : sgnN z = 1 ∨ sgnN z = -1 := by
  rcases lt_or_gt_of_ne (zs3_norm_ne_zero hz) with h | h
  · exact Or.inr ((sgnN_eq_neg_one_iff z).mpr h)
  · exact Or.inl ((sgnN_eq_one_iff z).mpr h)

lemma sgnN_mul_self {z : ZS3} (hz : z ≠ 0) : sgnN z * sgnN z = 1 := by
  rcases sgnN_eq_one_or_neg_one hz with h | h <;> rw [h] <;> norm_num

lemma sgnN_of_isTP {z : ZS3} (h : IsTP z) : sgnN z = 1 := (sgnN_eq_one_iff z).mpr h.2

lemma sgnN_abs_le_one (z : ZS3) : |sgnN z| ≤ 1 := by
  by_cases hz : z = 0
  · subst hz; simp
  · rcases sgnN_eq_one_or_neg_one hz with h | h <;> rw [h] <;> norm_num

/-- `norm z = sgnN z * qnorm z`. -/
lemma sgnN_mul_qnorm (z : ZS3) : sgnN z * (qnorm z : ℤ) = z.norm :=
  Int.sign_mul_natAbs z.norm

lemma sgnN_cast_mul_qnorm (z : ZS3) : ((sgnN z : ℤ) : ℝ) * (qnorm z : ℝ) = (z.norm : ℝ) := by
  exact_mod_cast sgnN_mul_qnorm z

lemma sgnN_cast_mul (x y : ZS3) :
    ((sgnN (x * y) : ℤ) : ℝ) = ((sgnN x : ℤ) : ℝ) * ((sgnN y : ℤ) : ℝ) := by
  rw [sgnN_mul]; push_cast; ring

lemma sgnN_ccast_mul (x y : ZS3) :
    ((sgnN (x * y) : ℤ) : ℂ) = ((sgnN x : ℤ) : ℂ) * ((sgnN y : ℤ) : ℂ) := by
  rw [sgnN_mul]; push_cast; ring

lemma sgnN_cast_sq {z : ZS3} (hz : z ≠ 0) : ((sgnN z : ℤ) : ℝ) ^ 2 = 1 := by
  rw [sq]; exact_mod_cast sgnN_mul_self hz

lemma sgnN_cast_abs_le_one (z : ZS3) : |((sgnN z : ℤ) : ℝ)| ≤ 1 := by
  exact_mod_cast sgnN_abs_le_one z

lemma sgnN_ccast_norm_le_one (z : ZS3) : ‖((sgnN z : ℤ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast sgnN_abs_le_one z

lemma IsRep.isPrimary_iff_sgnN {z : ZS3} (h : IsRep z) : IsPrimary z ↔ sgnN z = 1 := by
  rw [h.isPrimary_iff, sgnN_eq_one_iff]

lemma IsPrimary.sgnN_eq_one {z : ZS3} (h : IsPrimary z) : sgnN z = 1 :=
  (sgnN_eq_one_iff z).mpr h.2

lemma IsRep.emb2_eq_sgnN_mul_abs {z : ZS3} (h : IsRep z) :
    emb2 z = ((sgnN z : ℤ) : ℝ) * |emb2 z| := by
  rcases h.isPrimary_or_norm_neg with hp | hn
  · rw [hp.sgnN_eq_one, abs_of_pos hp.emb2_pos]; simp
  · have h2 : emb2 z < 0 := by
      rcases lt_or_gt_of_ne h.emb2_ne_zero with h2 | h2
      · exact h2
      · exact absurd (h.norm_pos_iff_emb2_pos.mpr h2) (by omega)
    rw [(sgnN_eq_neg_one_iff z).mpr hn, abs_of_neg h2]; simp

/-! ### Section 6: Geometric bounds for representatives and finiteness of norm balls -/

private lemma fund_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : b ≤ a)
    (h2 : a < etaR ^ 2 * b) :
    Real.sqrt (a * b) / etaR < b ∧ b ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ a ∧
      a < etaR * Real.sqrt (a * b) ∧ a + b ≤ 4 * Real.sqrt (a * b) := by
  have hE := etaR_pos
  have hab : 0 < a * b := mul_pos ha hb
  have hs0 : 0 ≤ Real.sqrt (a * b) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt hab.le
  have i1 : Real.sqrt (a * b) / etaR < b := by
    rw [div_lt_iff₀ hE, Real.sqrt_lt' (mul_pos hb hE)]
    nlinarith [mul_lt_mul_of_pos_right h2 hb]
  have i2 : b ≤ Real.sqrt (a * b) := by
    rw [Real.le_sqrt' hb]
    nlinarith [mul_le_mul_of_nonneg_right h1 hb.le]
  have i3 : Real.sqrt (a * b) ≤ a := by
    rw [Real.sqrt_le_iff]
    exact ⟨ha.le, by nlinarith [mul_le_mul_of_nonneg_left h1 ha.le]⟩
  have i4 : a < etaR * Real.sqrt (a * b) := by
    have h : a / etaR < Real.sqrt (a * b) := by
      rw [Real.lt_sqrt (by positivity), div_pow, div_lt_iff₀ (by positivity)]
      nlinarith [mul_lt_mul_of_pos_left h2 ha]
    have := (div_lt_iff₀ hE).mp h
    linarith
  refine ⟨i1, i2, i3, i4, ?_⟩
  have ht := sqrt3_sq
  have hE2 : etaR = 2 + Real.sqrt 3 := rfl
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (a * b) := ⟨_, rfl⟩
  rw [← hs] at hs0 hsq i3 i4 ⊢
  have e : (a - (2 + Real.sqrt 3) * s) * (a - (2 - Real.sqrt 3) * s) =
      a ^ 2 - 4 * a * s + s ^ 2 := by
    linear_combination (-(s ^ 2)) * ht
  have hprod : (a - (2 + Real.sqrt 3) * s) * (a - (2 - Real.sqrt 3) * s) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by rw [← hE2]; linarith)
      (by nlinarith [mul_nonneg hs0 (sub_nonneg.mpr one_lt_sqrt3.le)])
  have h3 : a * (a + b - 4 * s) ≤ 0 := by
    have : a * (a + b - 4 * s) = a ^ 2 - 4 * a * s + s ^ 2 := by rw [hsq]; ring
    linarith
  by_contra hc
  push_neg at hc
  linarith [mul_pos ha (sub_pos.mpr hc)]

lemma IsRep.qnorm_eq {z : ZS3} (h : IsRep z) : (qnorm z : ℝ) = emb1 z * |emb2 z| := by
  rw [qnorm_eq_abs_emb, abs_of_pos h.1]

/-- Embedding bounds for representatives; the constant is `etaR = 2 + sqrt 3`
(the template had `phi ^ 2`). -/
lemma IsRep.emb_bounds {z : ZS3} (hz : IsRep z) :
    Real.sqrt (qnorm z : ℝ) / etaR < |emb2 z| ∧
    |emb2 z| ≤ Real.sqrt (qnorm z : ℝ) ∧
    Real.sqrt (qnorm z : ℝ) ≤ emb1 z ∧
    emb1 z < etaR * Real.sqrt (qnorm z : ℝ) := by
  have h := fund_bounds hz.1 hz.abs_emb2_pos hz.2.1 hz.2.2
  rw [← hz.qnorm_eq] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

lemma IsRep.emb_sum_le {z : ZS3} (hz : IsRep z) :
    emb1 z + |emb2 z| ≤ 4 * Real.sqrt (qnorm z : ℝ) := by
  have h := fund_bounds hz.1 hz.abs_emb2_pos hz.2.1 hz.2.2
  rw [← hz.qnorm_eq] at h
  exact h.2.2.2.2

lemma IsRep.im_bound {z : ZS3} (hz : IsRep z) :
    |(z.im : ℝ)| * Real.sqrt 3 ≤ 2 * Real.sqrt (qnorm z : ℝ) := by
  have hsum := hz.emb_sum_le
  have h1 := hz.1
  have hd := emb1_sub_emb2 z
  have h : |(z.im : ℝ) * Real.sqrt 3| ≤ 2 * Real.sqrt (qnorm z : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (emb2 z), le_abs_self (emb2 z)]
  rwa [abs_mul, abs_of_pos sqrt3_pos] at h

/-- Coordinate bounds for representatives; the constant is `2` (the template had `4`). -/
lemma IsRep.coord_bounds {z : ZS3} (hz : IsRep z) :
    |(z.re : ℝ)| ≤ 2 * Real.sqrt (qnorm z : ℝ) ∧
    |(z.im : ℝ)| ≤ 2 * Real.sqrt (qnorm z : ℝ) := by
  have hsum := hz.emb_sum_le
  have h1 := hz.1
  have hs := emb1_add_emb2 z
  constructor
  · rw [abs_le]
    constructor <;> linarith [neg_abs_le (emb2 z), le_abs_self (emb2 z)]
  · have h := hz.im_bound
    nlinarith [abs_nonneg (z.im : ℝ), one_lt_sqrt3]

lemma IsPrimary.emb_bounds {z : ZS3} (hz : IsPrimary z) :
    Real.sqrt (qnorm z : ℝ) / etaR < emb2 z ∧
    emb2 z ≤ Real.sqrt (qnorm z : ℝ) ∧
    Real.sqrt (qnorm z : ℝ) ≤ emb1 z ∧
    emb1 z < etaR * Real.sqrt (qnorm z : ℝ) := by
  have h := hz.1.emb_bounds
  rwa [abs_of_pos hz.emb2_pos] at h

lemma IsPrimary.coord_bounds {z : ZS3} (hz : IsPrimary z) :
    |(z.re : ℝ)| ≤ 2 * Real.sqrt (qnorm z : ℝ) ∧
    |(z.im : ℝ)| ≤ 2 * Real.sqrt (qnorm z : ℝ) := hz.1.coord_bounds

noncomputable def qRepBox (X : ℕ) : Finset ZS3 :=
  let B : ℤ := 2 * (Nat.sqrt X + 1)
  ((Finset.Icc (-B) B) ×ˢ (Finset.Icc (-B) B)).image (fun p => (⟨p.1, p.2⟩ : ZS3))

/-- Same box as `qRepBox` (name kept from the template; half-width `2 * (Nat.sqrt X + 1)`). -/
noncomputable def qPrimaryBox (X : ℕ) : Finset ZS3 := qRepBox X

noncomputable def qRepBall (X : ℕ) : Finset ZS3 :=
  (qRepBox X).filter (fun z => IsRep z ∧ qnorm z ≤ X)

lemma mem_qRepBall {X : ℕ} {z : ZS3} :
    z ∈ qRepBall X ↔ IsRep z ∧ qnorm z ≤ X := by
  simp only [qRepBall, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨hrep, hle⟩
  obtain ⟨hre, him⟩ := hrep.coord_bounds
  have hsr_le : Real.sqrt (qnorm z : ℝ) ≤ (Nat.sqrt X + 1 : ℝ) := by
    have h1 : (qnorm z : ℝ) ≤ (X : ℝ) := by exact_mod_cast hle
    have h2 : (X : ℝ) < ((Nat.sqrt X + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast Nat.lt_succ_sqrt' X
    have h3 : Real.sqrt (qnorm z : ℝ) ≤ Real.sqrt (((Nat.sqrt X + 1 : ℕ) : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt (h1.trans h2.le)
    rw [Real.sqrt_sq (by positivity)] at h3
    simpa using h3
  set B : ℤ := 2 * (Nat.sqrt X + 1)
  have hreB : |z.re| ≤ B := by
    have : |(z.re : ℝ)| ≤ (B : ℝ) := by
      dsimp [B]; push_cast; linarith
    exact_mod_cast this
  have himB : |z.im| ≤ B := by
    have : |(z.im : ℝ)| ≤ (B : ℝ) := by
      dsimp [B]; push_cast; linarith
    exact_mod_cast this
  rcases abs_le.mp hreB with ⟨hre1, hre2⟩
  rcases abs_le.mp himB with ⟨him1, him2⟩
  simp only [qRepBox, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  exact ⟨z.re, z.im, ⟨⟨hre1, hre2⟩, ⟨him1, him2⟩⟩, by cases z; rfl⟩

noncomputable def qPrimaryBall (X : ℕ) : Finset ZS3 :=
  (qRepBall X).filter (fun z => IsPrimary z)

lemma mem_qPrimaryBall {X : ℕ} {z : ZS3} :
    z ∈ qPrimaryBall X ↔ IsPrimary z ∧ qnorm z ≤ X := by
  simp only [qPrimaryBall, Finset.mem_filter, mem_qRepBall]
  constructor
  · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨hp, hle⟩
  · rintro ⟨hp, hle⟩; exact ⟨⟨hp.1, hle⟩, hp⟩

lemma qPrimaryBall_subset_qRepBall (X : ℕ) : qPrimaryBall X ⊆ qRepBall X :=
  Finset.filter_subset _ _

noncomputable def qRepPrimes (X : ℕ) : Finset ZS3 :=
  (qRepBall X).filter (fun p => Prime p)

lemma mem_qRepPrimes {X : ℕ} {p : ZS3} :
    p ∈ qRepPrimes X ↔ IsRep p ∧ Prime p ∧ qnorm p ≤ X := by
  simp only [qRepPrimes, Finset.mem_filter, mem_qRepBall]
  tauto

noncomputable def qPrimaryPrimes (X : ℕ) : Finset ZS3 :=
  (qPrimaryBall X).filter (fun p => Prime p)

lemma mem_qPrimaryPrimes {X : ℕ} {p : ZS3} :
    p ∈ qPrimaryPrimes X ↔ IsPrimary p ∧ Prime p ∧ qnorm p ≤ X := by
  simp only [qPrimaryPrimes, Finset.mem_filter, mem_qPrimaryBall]
  tauto

lemma qPrimaryPrimes_subset_qRepPrimes (X : ℕ) : qPrimaryPrimes X ⊆ qRepPrimes X := by
  intro p hp
  rw [mem_qPrimaryPrimes] at hp
  exact mem_qRepPrimes.mpr ⟨hp.1.1, hp.2.1, hp.2.2⟩

/-- Divisors of `z` up to units: all `IsRep` divisors (not only the primary ones). -/
noncomputable def qDivisors (z : ZS3) : Finset ZS3 :=
  (qRepBall (qnorm z)).filter (fun d => d ∣ z)

lemma mem_qDivisors {z d : ZS3} (hz : z ≠ 0) :
    d ∈ qDivisors z ↔ IsRep d ∧ d ∣ z := by
  simp only [qDivisors, Finset.mem_filter, mem_qRepBall]
  constructor
  · rintro ⟨⟨hp, _⟩, hd⟩; exact ⟨hp, hd⟩
  · rintro ⟨hp, hd⟩
    refine ⟨⟨hp, ?_⟩, hd⟩
    exact Nat.le_of_dvd ((qnorm_pos_iff z).mpr hz) (qnorm_dvd_of_dvd hd)

/-! ### Section 7: Moebius and von Mangoldt functions on `ZS3` -/

noncomputable def qPrimeDivisors (z : ZS3) : Finset ZS3 :=
  (qDivisors z).filter (fun p => Prime p)

lemma mem_qPrimeDivisors {z p : ZS3} (hz : z ≠ 0) :
    p ∈ qPrimeDivisors z ↔ IsRep p ∧ Prime p ∧ p ∣ z := by
  simp only [qPrimeDivisors, Finset.mem_filter, mem_qDivisors hz]
  tauto

noncomputable def qMu (z : ZS3) : ℤ :=
  if z = 0 then 0
  else if Squarefree z then (-1 : ℤ) ^ (qPrimeDivisors z).card
  else 0

noncomputable def qLambda (z : ZS3) : ℝ :=
  if h : ∃ (p : ZS3) (k : ℕ), IsRep p ∧ Prime p ∧ 1 ≤ k ∧ Associated (p ^ k) z then
    Real.log (qnorm (Classical.choose h) : ℝ)
  else 0

lemma qMu_zero : qMu 0 = 0 := by simp [qMu]

lemma qMu_one : qMu 1 = 1 := by
  have hemp : qPrimeDivisors 1 = ∅ := by
    ext p
    simp only [mem_qPrimeDivisors one_ne_zero, Finset.notMem_empty, iff_false]
    rintro ⟨_, hp, hd⟩
    exact hp.not_isUnit (isUnit_of_dvd_one hd)
  simp [qMu, squarefree_one, hemp]

lemma qPrimeDivisors_of_associated {x y : ZS3} (h : Associated x y) :
    qPrimeDivisors x = qPrimeDivisors y := by
  by_cases hx : x = 0
  · subst hx
    have hy : y = 0 := by rcases h with ⟨u, hu⟩; simpa using hu.symm
    subst hy; rfl
  · have hy : y ≠ 0 := fun h0 => hx (by
      rcases h.symm with ⟨u, hu⟩; rw [h0, zero_mul] at hu; exact hu.symm)
    ext p
    simp only [mem_qPrimeDivisors hx, mem_qPrimeDivisors hy, h.dvd_iff_dvd_right]

lemma qMu_of_associated {x y : ZS3} (h : Associated x y) : qMu x = qMu y := by
  by_cases hx : x = 0
  · subst hx
    have hy : y = 0 := by rcases h with ⟨u, hu⟩; simpa using hu.symm
    subst hy; rfl
  · have hy : y ≠ 0 := fun h0 => hx (by
      rcases h.symm with ⟨u, hu⟩; rw [h0, zero_mul] at hu; exact hu.symm)
    simp only [qMu, ite_eq_right_iff, h.squarefree_iff, qPrimeDivisors_of_associated h]
    split_ifs <;> simp [hx, hy]

lemma qMu_toRep (z : ZS3) : qMu (toRep z) = qMu z := qMu_of_associated (toRep_associated z)

lemma qMu_abs_le_one (z : ZS3) : |qMu z| ≤ 1 := by
  unfold qMu
  split_ifs <;> simp

lemma associated_of_prime_dvd_prime {p q : ZS3} (hp : Prime p) (hq : Prime q) (h : p ∣ q) :
    Associated p q := by
  rcases h with ⟨c, rfl⟩
  have hc : IsUnit c := (hq.irreducible.isUnit_or_isUnit rfl).resolve_left hp.not_isUnit
  exact ⟨hc.unit, rfl⟩

lemma associated_pow_of_associated {a b : ZS3} (h : Associated a b) (k : ℕ) :
    Associated (a ^ k) (b ^ k) := by
  rcases h with ⟨u, rfl⟩
  exact ⟨u ^ k, by rw [mul_pow]; rfl⟩

lemma qLambda_nonneg (z : ZS3) : 0 ≤ qLambda z := by
  unfold qLambda
  split_ifs with h
  · rcases Classical.choose_spec h with ⟨k, _, hp, _, _⟩
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ qnorm _ by
      have := two_le_qnorm_of_prime hp; omega))
  · exact le_rfl

lemma qLambda_of_associated {x y : ZS3} (h : Associated x y) : qLambda x = qLambda y := by
  unfold qLambda
  have hiff : (∃ (p : ZS3) (k : ℕ), IsRep p ∧ Prime p ∧ 1 ≤ k ∧ Associated (p ^ k) x) ↔
      (∃ (p : ZS3) (k : ℕ), IsRep p ∧ Prime p ∧ 1 ≤ k ∧ Associated (p ^ k) y) := by
    constructor
    · rintro ⟨p, k, hp1, hp2, hk, ha⟩; exact ⟨p, k, hp1, hp2, hk, ha.trans h⟩
    · rintro ⟨p, k, hp1, hp2, hk, ha⟩; exact ⟨p, k, hp1, hp2, hk, ha.trans h.symm⟩
  by_cases hx : ∃ (p : ZS3) (k : ℕ), IsRep p ∧ Prime p ∧ 1 ≤ k ∧ Associated (p ^ k) x
  · have hy := hiff.mp hx
    rw [dite_cond_eq_true (eq_true hx), dite_cond_eq_true (eq_true hy)]
    set p1 := Classical.choose hx
    set p2 := Classical.choose hy
    rcases Classical.choose_spec hx with ⟨k1, h1prim, h1p, hk1, ha1⟩
    rcases Classical.choose_spec hy with ⟨k2, h2prim, h2p, hk2, ha2⟩
    have ha12 : Associated (p1 ^ k1) (p2 ^ k2) := (ha1.trans h).trans ha2.symm
    have hdvd : p1 ∣ p2 ^ k2 :=
      (dvd_pow_self p1 (by omega)).trans ha12.dvd
    have hp1p2 : p1 ∣ p2 := h1p.dvd_of_dvd_pow hdvd
    have hass : Associated p1 p2 := associated_of_prime_dvd_prime h1p h2p hp1p2
    rw [qnorm_eq_of_associated hass]
  · rw [dite_cond_eq_false (eq_false hx), dite_cond_eq_false (eq_false (mt hiff.mpr hx))]

lemma qLambda_toRep (z : ZS3) : qLambda (toRep z) = qLambda z :=
  qLambda_of_associated (toRep_associated z)

lemma qLambda_prime {p : ZS3} (hp : Prime p) : qLambda p = Real.log (qnorm p : ℝ) := by
  have hne : p ≠ 0 := hp.ne_zero
  have h1 : qLambda p = qLambda (toRep p) := qLambda_of_associated (toRep_associated p).symm
  rw [h1]
  set q := toRep p
  have hqp : Prime q := (toRep_associated p).prime_iff.mpr hp
  have hqprim : IsRep q := toRep_isRep hne
  have hex : ∃ (r : ZS3) (k : ℕ), IsRep r ∧ Prime r ∧ 1 ≤ k ∧ Associated (r ^ k) q :=
    ⟨q, 1, hqprim, hqp, le_rfl, by simp⟩
  unfold qLambda
  rw [dite_cond_eq_true (eq_true hex)]
  set r := Classical.choose hex
  rcases Classical.choose_spec hex with ⟨k, _, hrp, hk, ha⟩
  have hdvd : r ∣ q := (dvd_pow_self r (by omega)).trans ha.dvd
  have hass : Associated r q := associated_of_prime_dvd_prime hrp hqp hdvd
  rw [qnorm_eq_of_associated hass, qnorm_toRep]

lemma qLambda_prime_pow {p : ZS3} (hp : Prime p) {k : ℕ} (hk : 1 ≤ k) :
    qLambda (p ^ k) = Real.log (qnorm p : ℝ) := by
  have hne : p ≠ 0 := hp.ne_zero
  set q := toRep p
  have hqp : Prime q := (toRep_associated p).prime_iff.mpr hp
  have hqprim : IsRep q := toRep_isRep hne
  have haq : Associated (q ^ k) (p ^ k) := associated_pow_of_associated (toRep_associated p) k
  have hex : ∃ (r : ZS3) (j : ℕ), IsRep r ∧ Prime r ∧ 1 ≤ j ∧ Associated (r ^ j) (p ^ k) :=
    ⟨q, k, hqprim, hqp, hk, haq⟩
  unfold qLambda
  rw [dite_cond_eq_true (eq_true hex)]
  set r := Classical.choose hex
  rcases Classical.choose_spec hex with ⟨j, _, hrp, hj, ha⟩
  have hdvd : r ∣ p ^ k := (dvd_pow_self r (by omega)).trans ha.dvd
  have hrp_dvd : r ∣ p := hrp.dvd_of_dvd_pow hdvd
  have hass : Associated r p := associated_of_prime_dvd_prime hrp hp hrp_dvd
  rw [qnorm_eq_of_associated hass]

lemma qLambda_le_log_qnorm {z : ZS3} (hz : z ≠ 0) :
    qLambda z ≤ Real.log (qnorm z : ℝ) := by
  unfold qLambda
  split_ifs with h
  · rcases Classical.choose_spec h with ⟨k, _, hp, hk, ha⟩
    set p := Classical.choose h
    have hp_pos : (0 : ℝ) < (qnorm p : ℝ) := by
      exact_mod_cast (qnorm_pos_iff p).mpr hp.ne_zero
    have hle : qnorm p ≤ qnorm z := by
      rw [← qnorm_eq_of_associated ha, qnorm_pow]
      exact Nat.le_self_pow (by omega) _
    exact Real.log_le_log hp_pos (by exact_mod_cast hle)
  · exact Real.log_nonneg (by exact_mod_cast (qnorm_pos_iff z).mpr hz)

/-! ### Section 8: Parity of `re + im` and reduction of the main theorem to primary targets -/

lemma parity_mul (x y : ZS3) :
    ((x * y).re + (x * y).im) % 2 = ((x.re + x.im) * (y.re + y.im)) % 2 := by
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul]
  have h : (x.re * y.re + 3 * x.im * y.im + (x.re * y.im + x.im * y.re)) =
      (x.re + x.im) * (y.re + y.im) + 2 * (x.im * y.im) := by ring
  rw [h, Int.add_mul_emod_self_left]

lemma parity_unit {u : ZS3} (hu : IsUnit u) : (u.re + u.im) % 2 = 1 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have h := parity_mul u v
  rw [hv] at h
  simp only [Zsqrtd.re_one, Zsqrtd.im_one, add_zero] at h
  rcases Int.emod_two_eq_zero_or_one (u.re + u.im) with h0 | h1
  · rw [Int.mul_emod, h0, zero_mul] at h
    norm_num at h
  · exact h1

lemma parity_unit_mul {u : ZS3} (hu : IsUnit u) (z : ZS3) :
    ((u * z).re + (u * z).im) % 2 = (z.re + z.im) % 2 := by
  rw [parity_mul, Int.mul_emod, parity_unit hu, one_mul, Int.emod_emod_of_dvd _ (dvd_refl 2)]

lemma parity_etaZpow_mul (k : ℤ) (z : ZS3) :
    ((etaZpow k * z).re + (etaZpow k * z).im) % 2 = (z.re + z.im) % 2 :=
  parity_unit_mul (isUnit_etaZpow k) z

lemma parity_of_associated {x y : ZS3} (h : Associated x y) :
    (x.re + x.im) % 2 = (y.re + y.im) % 2 := by
  rcases h with ⟨u, rfl⟩
  rw [mul_comm]
  exact (parity_unit_mul u.isUnit x).symm

lemma parity_toRep (z : ZS3) : ((toRep z).re + (toRep z).im) % 2 = (z.re + z.im) % 2 :=
  parity_of_associated (toRep_associated z)

lemma main_of_primary_targets
    (hmain : ∃ N : ℕ, ∀ z : ZS3, IsPrimary z → (z.re + z.im) % 2 ≠ 0 → N ≤ qnorm z →
      ∃ p q r : ZS3, Prime p ∧ Prime q ∧ Prime r ∧
        IsTP p ∧ IsTP q ∧ IsTP r ∧ p + q + r = z) :
    ∃ N : ℕ, ∀ z : Zsqrtd 3, 0 < z.re → 0 < z.norm → (z.re + z.im) % 2 ≠ 0 →
      (N : ℤ) ≤ z.norm →
      ∃ p q r : Zsqrtd 3, Prime p ∧ Prime q ∧ Prime r ∧
        0 < p.re ∧ 0 < p.norm ∧ 0 < q.re ∧ 0 < q.norm ∧ 0 < r.re ∧ 0 < r.norm ∧
        p + q + r = z := by
  rcases hmain with ⟨N, hN⟩
  refine ⟨N, fun z htr hnm hpar hge => ?_⟩
  have htp : IsTP z := ⟨htr, hnm⟩
  rcases exists_unique_etaZpow_isPrimary htp with ⟨k, hk, _⟩
  set w : ZS3 := etaZpow k * z with hw_def
  have hw_norm : qnorm w = qnorm z := qnorm_etaZpow_mul k z
  have hw_par : (w.re + w.im) % 2 ≠ 0 := by
    rw [hw_def, parity_etaZpow_mul]; exact hpar
  have hNle : N ≤ qnorm w := by
    rw [hw_norm, qnorm]
    have : (N : ℤ) ≤ (z.norm.natAbs : ℤ) := by
      rw [Int.natAbs_of_nonneg hnm.le]; exact hge
    exact_mod_cast this
  rcases hN w hk hw_par hNle with ⟨p, q, r, hp, hq, hr, hptp, hqtp, hrtp, hsum⟩
  set u : ZS3 := etaZpow (-k) with hu_def
  have hu : IsUnit u := isUnit_etaZpow (-k)
  have hutp : IsTP u := isTP_etaZpow (-k)
  refine ⟨u * p, u * q, u * r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (associated_unit_mul_left p u hu).prime_iff.mpr hp
  · exact (associated_unit_mul_left q u hu).prime_iff.mpr hq
  · exact (associated_unit_mul_left r u hu).prime_iff.mpr hr
  · exact (hutp.mul hptp).1
  · exact (hutp.mul hptp).2
  · exact (hutp.mul hqtp).1
  · exact (hutp.mul hqtp).2
  · exact (hutp.mul hrtp).1
  · exact (hutp.mul hrtp).2
  · calc u * p + u * q + u * r = u * (p + q + r) := by ring
      _ = etaZpow (-k) * (etaZpow k * z) := by rw [hsum]
      _ = (etaZpow (-k) * etaZpow k) * z := by ring
      _ = z := by rw [etaZpow_neg_mul, one_mul]

end ZS3Mitsui
