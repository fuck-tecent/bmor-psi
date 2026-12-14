import Mathlib
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Arithmetic
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3LatticeAnalysis

/-!
# ZS3Lattice: hyperbolic angle, sectors and lattice-point counts in Z[sqrt 3]

Port of Sections 1, 4, 5 of the template QGold5Lattice (Sections 2-3 are in
ZS3LatticeAnalysis). Namespace `ZS3Mitsui`. Names and statements follow HECKE_DESIGN
Sections 1.2 and 4 (L1-L8).

## Dictionary and differences from the template
* `phi ^ 4` -> `etaR ^ 2`; the normalising factor `4 * log phi` -> `2 * log etaR`;
  main-term density `2 * log phi / sqrt 5` -> `log etaR / (2 * sqrt 3)` per norm sign.
* `theta z := log (|emb1 z| / |emb2 z|) / (2 * log etaR)` (absolute values: defined for
  either norm sign). `theta_mul`, `theta_etaZpow_mul` now only need `≠ 0` (the template
  assumed `IsTP`; pass `hx.ne_zero`). `theta_star` keeps the `IsTP` hypothesis and
  `theta_star_of_ne_zero` is the general form.
* Counts hold for moduli `d` of EITHER norm sign and for both cones (`qSector`: totally
  positive, `qSectorNeg`: `0 < emb1 z`, `emb2 z < 0`).
* Error constants. What is proved is the template shape `40 * sqrt (X / qnorm d) + 10`
  (the `..._sharp` theorems). The theorems with the blueprint names are STATED with
  `80 * sqrt (X / qnorm d) + 20` (weakened on purpose, downstream numerals use these).
  Linear bounds are stated as `120`, `120`, `240` (template: `60`).
* `qSectorBox` keeps the template half-width `32 * (⌊sqrt X⌋₊ + 1)`.
* Section 4 is proved once for the lattice `(a + b ω + s1, a - b ω + s2)` with a real
  parameter `1 / 2 ≤ ω` and window `1 / 196 ≤ A ≤ B ≤ 196` (`etaR ^ 4 < 196`); it is public.
  The conjugation swap is `(a, b) ↦ (a, -b)`.

## Public declarations (exact statements)
Section 1.
* `def theta (z : ZS3) : ℝ := Real.log (|emb1 z| / |emb2 z|) / (2 * Real.log etaR)`
* `two_log_etaR_pos : 0 < 2 * Real.log etaR`
* `theta_of_emb1_pos (h : 0 < emb1 z) :
    theta z = Real.log (emb1 z / |emb2 z|) / (2 * Real.log etaR)`
* `theta_of_isTP (hz : IsTP z) : theta z = Real.log (emb1 z / emb2 z) / (2 * Real.log etaR)`
* `def sqrt3Z : ZS3 := ⟨0, 1⟩`; `emb1_sqrt3Z : emb1 sqrt3Z = Real.sqrt 3`;
  `emb2_sqrt3Z : emb2 sqrt3Z = -Real.sqrt 3`; `sqrt3Z_ne_zero`; `qnorm_sqrt3Z : qnorm sqrt3Z = 3`
* `theta_one : theta 1 = 0`
* `theta_mul (hx : x ≠ 0) (hy : y ≠ 0) : theta (x * y) = theta x + theta y`
* `theta_sqrt3Z_mul (z : ZS3) : theta (sqrt3Z * z) = theta z`
* `theta_etaZpow (k : ℤ) : theta (etaZpow k) = (k : ℝ)`
* `theta_etaZpow_mul (k : ℤ) (hx : x ≠ 0) : theta (etaZpow k * x) = (k : ℝ) + theta x`
* `theta_neg (z : ZS3) : theta (-z) = theta z`
* `emb1_div_abs_emb2_eq_etaR_rpow (h1 : 0 < emb1 z) :
    emb1 z / |emb2 z| = etaR ^ (2 * theta z)`
* `emb1_div_emb2_eq_etaR_rpow (hz : IsTP z) : emb1 z / emb2 z = etaR ^ (2 * theta z)`
* `isRep_iff_theta : IsRep z ↔ 0 < emb1 z ∧ 0 ≤ theta z ∧ theta z < 1`
* `isPrimary_iff_theta : IsPrimary z ↔ IsTP z ∧ 0 ≤ theta z ∧ theta z < 1`
* `norm_neg_iff_emb2_neg (h1 : 0 < emb1 z) : z.norm < 0 ↔ emb2 z < 0`
* `emb1_star : emb1 (star z) = emb2 z`; `emb2_star : emb2 (star z) = emb1 z`;
  `isTP_star_iff : IsTP (star z) ↔ IsTP z`; `qnorm_star : qnorm (star z) = qnorm z`;
  `theta_star_of_ne_zero (hz : z ≠ 0) : theta (star z) = -theta z`;
  `theta_star (hz : IsTP z) : theta (star z) = -theta z`
* Involution of the negative cone, `z ↦ -star z`:
  `emb1_neg_star : emb1 (-star z) = -emb2 z`; `emb2_neg_star : emb2 (-star z) = -emb1 z`;
  `qnorm_neg_star : qnorm (-star z) = qnorm z`;
  `theta_neg_star (hz : z ≠ 0) : theta (-star z) = -theta z`;
  `negCone_neg_star_iff :
    (0 < emb1 (-star z) ∧ emb2 (-star z) < 0) ↔ (0 < emb1 z ∧ emb2 z < 0)`
* `def qSectorBox (X : ℝ) : Finset ZS3` (half-width `32 * (⌊Real.sqrt X⌋₊ + 1)`)
* `def qSector (X α β : ℝ) := (qSectorBox X).filter
    (fun z => IsTP z ∧ (qnorm z : ℝ) ≤ X ∧ α ≤ theta z ∧ theta z < β)`
* `def qSectorNeg (X α β : ℝ) := (qSectorBox X).filter
    (fun z => 0 < emb1 z ∧ emb2 z < 0 ∧ (qnorm z : ℝ) ≤ X ∧ α ≤ theta z ∧ theta z < β)`
* `mem_qSectorBox_of (hX : 0 ≤ X) (h1 : 0 < emb1 z) (hle : (qnorm z : ℝ) ≤ X)
    (hta : -2 ≤ theta z) (htb : theta z ≤ 2) : z ∈ qSectorBox X`
* `mem_qSector (hX : 0 ≤ X) (hα : -2 ≤ α) (hβ : β ≤ 2) :
    z ∈ qSector X α β ↔ IsTP z ∧ (qnorm z : ℝ) ≤ X ∧ α ≤ theta z ∧ theta z < β`
* `mem_qSectorNeg (hX : 0 ≤ X) (hα : -2 ≤ α) (hβ : β ≤ 2) : z ∈ qSectorNeg X α β ↔
    0 < emb1 z ∧ emb2 z < 0 ∧ (qnorm z : ℝ) ≤ X ∧ α ≤ theta z ∧ theta z < β`
* `qSector_zero_one_eq_qPrimaryBall (hX : 0 ≤ X) : qSector X 0 1 = qPrimaryBall ⌊X⌋₊`
* `def qRepNegBall (X : ℕ) : Finset ZS3 := (qRepBall X).filter (fun z => z.norm < 0)`
* `mem_qRepNegBall : z ∈ qRepNegBall X ↔ IsRep z ∧ z.norm < 0 ∧ qnorm z ≤ X`
* `qSectorNeg_zero_one_eq_qRepNegBall (hX : 0 ≤ X) : qSectorNeg X 0 1 = qRepNegBall ⌊X⌋₊`
* `disjoint_qSector_qSectorNeg (X α β α' β' : ℝ) :
    Disjoint (qSector X α β) (qSectorNeg X α' β')`
* `disjoint_qPrimaryBall_qRepNegBall (X : ℕ) : Disjoint (qPrimaryBall X) (qRepNegBall X)`
* `qRepBall_eq_union' (X : ℕ) : qRepBall X = qPrimaryBall X ∪ qRepNegBall X`
* `qRepBall_eq_union (hX : 0 ≤ X) : qRepBall ⌊X⌋₊ = qSector X 0 1 ∪ qSectorNeg X 0 1`
* `sum_qRepBall_split {M : Type*} [AddCommMonoid M] (X : ℕ) (f : ZS3 → M) :
    ∑ z ∈ qRepBall X, f z = ∑ z ∈ qPrimaryBall X, f z + ∑ z ∈ qRepNegBall X, f z`

Section 4 (generic lattice, public).
* `shifted_sector_count_ge_one (hω : 1 / 2 ≤ ω) (hRpos : 0 < R) (hA : 1 ≤ A) (hAB : A < B)
    (hB8 : B ≤ 196) (P : ℝ → ℝ → Prop)
    (hP_lo : ∀ u v, 0 < v → u * v ≤ R → A * v < u → u < B * v → P u v)
    (hP_hi : ∀ u v, P u v → 0 < u ∧ 0 < v ∧ u * v ≤ R ∧ A * v ≤ u ∧ u ≤ B * v) :
    ∀ F : Finset (ℤ × ℤ),
      (∀ p, p ∈ F ↔ P (p.1 + p.2 * ω + s1) (p.1 - p.2 * ω + s2)) →
      |(F.card : ℝ) - (R / (4 * ω)) * Real.log (B / A)| ≤ 20 * Real.sqrt R + 5`
* `shifted_sector_count (hω : 1 / 2 ≤ ω) (hRpos : 0 < R) (hAlo : 1 / 196 ≤ A) (hAB : A ≤ B)
    (hBhi : B ≤ 196) : ∀ F : Finset (ℤ × ℤ),
      (∀ p, p ∈ F ↔ let u := p.1 + p.2 * ω + s1; let v := p.1 - p.2 * ω + s2;
        0 < u ∧ 0 < v ∧ u * v ≤ R ∧ A * v ≤ u ∧ u < B * v) →
      |(F.card : ℝ) - (R / (4 * ω)) * Real.log (B / A)| ≤ 40 * Real.sqrt R + 10`
* `zs3_shifted_sector_count (hρ : ρ = 1 ∨ ρ = -1) (hRpos : 0 < R) (hAlo : 1 / 196 ≤ A)
    (hAB : A ≤ B) (hBhi : B ≤ 196) : ∀ F : Finset (ℤ × ℤ),
      (∀ p, p ∈ F ↔ let u := p.1 + p.2 * Real.sqrt 3 + s1;
        let v := ρ * (p.1 - p.2 * Real.sqrt 3 + s2);
        0 < u ∧ 0 < v ∧ u * v ≤ R ∧ A * v ≤ u ∧ u < B * v) →
      |(F.card : ℝ) - (R / (4 * Real.sqrt 3)) * Real.log (B / A)| ≤ 40 * Real.sqrt R + 10`
  (`ρ = -1` is the generic count with `ω = 1 / sqrt 3` and radius `R / 3`.)

Section 5. Throughout `(hX : 0 ≤ X) (hd : d ≠ 0) (r : ZS3) (hα : -1 ≤ α) (hαβ : α ≤ β)
(hβ : β ≤ 2)` for the sector statements and `(X : ℕ) (hd : d ≠ 0) (r : ZS3)` for the balls.
* `etaR_pow_four_lt : etaR ^ 4 < 196`, `log_etaR_lt_three : Real.log etaR < 3`
* `card_sector_congruence_approx :
    |(((qSector X α β).filter (fun z => d ∣ z - r)).card : ℝ) -
      (Real.log etaR / (2 * Real.sqrt 3)) * (β - α) * (X / (qnorm d : ℝ))| ≤
    80 * Real.sqrt (X / (qnorm d : ℝ)) + 20`
* `card_sectorNeg_congruence_approx`: the same with `qSectorNeg X α β`.
* `card_sector_congruence_approx_sharp`, `card_sectorNeg_congruence_approx_sharp`:
  the same two statements with right-hand side `40 * Real.sqrt (X / (qnorm d : ℝ)) + 10`.
* `card_qPrimaryBall_congruence_approx :
    |(((qPrimaryBall X).filter (fun z => d ∣ z - r)).card : ℝ) -
      (Real.log etaR / (2 * Real.sqrt 3)) * ((X : ℝ) / (qnorm d : ℝ))| ≤
    80 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 20`
* `card_qRepNegBall_congruence_approx`: the same with `qRepNegBall X`.
* `card_qPrimaryBall_congruence_approx_sharp`, `card_qRepNegBall_congruence_approx_sharp`:
  the same with right-hand side `40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10`.
* `card_qRepBall_congruence_approx :
    |(((qRepBall X).filter (fun z => d ∣ z - r)).card : ℝ) -
      (Real.log etaR / Real.sqrt 3) * ((X : ℝ) / (qnorm d : ℝ))| ≤
    80 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 20` (this one is not weakened).
* `card_qPrimaryBall_approx (X : ℕ) : |((qPrimaryBall X).card : ℝ) -
    (Real.log etaR / (2 * Real.sqrt 3)) * (X : ℝ)| ≤ 80 * Real.sqrt (X : ℝ) + 20`
* `card_qRepNegBall_approx (X : ℕ)`: the same with `qRepNegBall X`.
* `card_qRepBall_approx (X : ℕ) : |((qRepBall X).card : ℝ) -
    (Real.log etaR / Real.sqrt 3) * (X : ℝ)| ≤ 80 * Real.sqrt (X : ℝ) + 20`
* `card_qPrimaryBall_le_linear (hX : 1 ≤ X) : ((qPrimaryBall X).card : ℝ) ≤ 120 * (X : ℝ)`
* `card_qRepNegBall_le_linear (hX : 1 ≤ X) : ((qRepNegBall X).card : ℝ) ≤ 120 * (X : ℝ)`
* `card_qRepBall_le_linear (hX : 1 ≤ X) : ((qRepBall X).card : ℝ) ≤ 240 * (X : ℝ)`
-/

namespace ZS3Mitsui

open scoped BigOperators Classical
open Complex Real MeasureTheory Finset

noncomputable section

/-! ### Section 1: Hyperbolic angle `theta`, conjugation `star`, and sectors -/

/-- The normalized hyperbolic angle `log (emb1 z / |emb2 z|) / (2 * log etaR)`. For totally
positive `z` this is `log (emb1 z / emb2 z) / (2 * log etaR)`; the absolute values make it
meaningful for either sign of the norm and of `emb1`. -/
def theta (z : ZS3) : ℝ :=
  Real.log (|emb1 z| / |emb2 z|) / (2 * Real.log etaR)

lemma two_log_etaR_pos : 0 < 2 * Real.log etaR := by
  have := log_etaR_pos; linarith

lemma theta_of_emb1_pos {z : ZS3} (h : 0 < emb1 z) :
    theta z = Real.log (emb1 z / |emb2 z|) / (2 * Real.log etaR) := by
  unfold theta; rw [abs_of_pos h]

lemma theta_of_isTP {z : ZS3} (hz : IsTP z) :
    theta z = Real.log (emb1 z / emb2 z) / (2 * Real.log etaR) := by
  unfold theta; rw [abs_of_pos hz.emb1_pos, abs_of_pos hz.emb2_pos]

/-- The element `sqrt 3` of `ZS3` (norm `-3`). -/
def sqrt3Z : ZS3 := ⟨0, 1⟩

lemma emb1_sqrt3Z : emb1 sqrt3Z = Real.sqrt 3 := by simp [emb1, sqrt3Z]
lemma emb2_sqrt3Z : emb2 sqrt3Z = -Real.sqrt 3 := by simp [emb2, sqrt3Z]
lemma sqrt3Z_ne_zero : sqrt3Z ≠ 0 := by
  intro h
  have := congrArg emb1 h
  rw [emb1_sqrt3Z, emb1_zero] at this
  exact sqrt3_pos.ne' this
lemma qnorm_sqrt3Z : qnorm sqrt3Z = 3 := by
  simp [qnorm, sqrt3Z, Zsqrtd.norm_def]

lemma theta_one : theta 1 = 0 := by
  simp [theta, emb1_one, emb2_one]

/-- Additivity of `theta` on arbitrary nonzero elements (the template assumed `IsTP`;
use `hx.ne_zero`). -/
lemma theta_mul {x y : ZS3} (hx : x ≠ 0) (hy : y ≠ 0) :
    theta (x * y) = theta x + theta y := by
  unfold theta
  rw [emb1_mul, emb2_mul, abs_mul, abs_mul, mul_div_mul_comm,
    Real.log_mul
      (div_ne_zero (abs_ne_zero.mpr (emb1_ne_zero hx)) (abs_ne_zero.mpr (emb2_ne_zero hx)))
      (div_ne_zero (abs_ne_zero.mpr (emb1_ne_zero hy)) (abs_ne_zero.mpr (emb2_ne_zero hy))), add_div]

lemma theta_sqrt3Z_mul (z : ZS3) : theta (sqrt3Z * z) = theta z := by
  unfold theta
  rw [emb1_mul, emb2_mul, abs_mul, abs_mul, emb1_sqrt3Z, emb2_sqrt3Z, abs_neg,
    mul_div_mul_left _ _ (abs_ne_zero.mpr sqrt3_pos.ne')]

lemma theta_etaZpow (k : ℤ) : theta (etaZpow k) = (k : ℝ) := by
  unfold theta
  rw [emb1_etaZpow, emb2_etaZpow, abs_of_pos (zpow_pos etaR_pos _),
    abs_of_pos (zpow_pos etaR_pos _), ← zpow_sub₀ etaR_pos.ne']
  have he : k - -k = 2 * k := by ring
  rw [he, ← Real.rpow_intCast etaR (2 * k), Real.log_rpow etaR_pos]
  push_cast
  have hne : Real.log etaR ≠ 0 := log_etaR_pos.ne'
  field_simp [hne]

/-- `theta (etaZpow k * x) = k + theta x` for every nonzero `x`. -/
lemma theta_etaZpow_mul (k : ℤ) {x : ZS3} (hx : x ≠ 0) :
    theta (etaZpow k * x) = (k : ℝ) + theta x := by
  rw [theta_mul (isTP_etaZpow k).ne_zero hx, theta_etaZpow]

lemma theta_neg (z : ZS3) : theta (-z) = theta z := by
  unfold theta
  rw [emb1_neg, emb2_neg, abs_neg, abs_neg]

/-- The ratio of the embeddings in terms of `theta`, for every `z` with `0 < emb1 z`. -/
lemma emb1_div_abs_emb2_eq_etaR_rpow {z : ZS3} (h1 : 0 < emb1 z) :
    emb1 z / |emb2 z| = etaR ^ (2 * theta z) := by
  have hz : z ≠ 0 := by rintro rfl; simp at h1
  have hpos : 0 < emb1 z / |emb2 z| := div_pos h1 (abs_pos.mpr (emb2_ne_zero hz))
  rw [Real.rpow_def_of_pos etaR_pos]
  have hmul : Real.log etaR * (2 * theta z) = Real.log (emb1 z / |emb2 z|) := by
    rw [theta_of_emb1_pos h1]
    have hne : Real.log etaR ≠ 0 := log_etaR_pos.ne'
    field_simp [hne]
  rw [hmul, Real.exp_log hpos]

lemma emb1_div_emb2_eq_etaR_rpow {z : ZS3} (hz : IsTP z) :
    emb1 z / emb2 z = etaR ^ (2 * theta z) := by
  have h := emb1_div_abs_emb2_eq_etaR_rpow hz.emb1_pos
  rwa [abs_of_pos hz.emb2_pos] at h

lemma isRep_iff_theta {z : ZS3} :
    IsRep z ↔ 0 < emb1 z ∧ 0 ≤ theta z ∧ theta z < 1 := by
  constructor
  · intro hz
    have h2 : 0 < |emb2 z| := hz.abs_emb2_pos
    refine ⟨hz.1, ?_, ?_⟩
    · rw [theta_of_emb1_pos hz.1]
      apply div_nonneg _ two_log_etaR_pos.le
      exact Real.log_nonneg ((one_le_div h2).mpr hz.2.1)
    · rw [theta_of_emb1_pos hz.1]
      rw [div_lt_one two_log_etaR_pos]
      have h1 : emb1 z / |emb2 z| < etaR ^ 2 := (div_lt_iff₀ h2).mpr hz.2.2
      have h3 := Real.log_lt_log (div_pos hz.1 h2) h1
      rwa [Real.log_pow] at h3
  · rintro ⟨h1, h0, h1'⟩
    have hz : z ≠ 0 := by rintro rfl; simp at h1
    have h2 : 0 < |emb2 z| := abs_pos.mpr (emb2_ne_zero hz)
    refine ⟨h1, ?_, ?_⟩
    · have hlog : 0 ≤ Real.log (emb1 z / |emb2 z|) := by
        rw [theta_of_emb1_pos h1] at h0
        exact (div_nonneg_iff.mp h0).resolve_right
          (fun h => by linarith [two_log_etaR_pos]) |>.1
      have hdiv : 1 ≤ emb1 z / |emb2 z| := by
        have := Real.exp_le_exp.mpr hlog
        rwa [Real.exp_zero, Real.exp_log (div_pos h1 h2)] at this
      exact (one_le_div h2).mp hdiv
    · have hlog : Real.log (emb1 z / |emb2 z|) < 2 * Real.log etaR := by
        rw [theta_of_emb1_pos h1] at h1'
        exact (div_lt_one two_log_etaR_pos).mp h1'
      have hdiv : emb1 z / |emb2 z| < etaR ^ 2 := by
        have := Real.exp_lt_exp.mpr hlog
        rw [Real.exp_log (div_pos h1 h2)] at this
        have hp4 : Real.exp (2 * Real.log etaR) = etaR ^ 2 := by
          rw [show (2 : ℝ) * Real.log etaR = Real.log (etaR ^ 2) by rw [Real.log_pow]; norm_num,
            Real.exp_log (pow_pos etaR_pos 2)]
        linarith
      exact (div_lt_iff₀ h2).mp hdiv

lemma isPrimary_iff_theta {z : ZS3} :
    IsPrimary z ↔ IsTP z ∧ 0 ≤ theta z ∧ theta z < 1 := by
  constructor
  · intro hz
    exact ⟨hz.isTP, (isRep_iff_theta.mp hz.1).2⟩
  · rintro ⟨htp, h⟩
    exact ⟨isRep_iff_theta.mpr ⟨htp.emb1_pos, h⟩, htp.2⟩

/-- For `0 < emb1 z`: negative norm is the same as negative second embedding. -/
lemma norm_neg_iff_emb2_neg {z : ZS3} (h1 : 0 < emb1 z) : z.norm < 0 ↔ emb2 z < 0 := by
  have he : (z.norm : ℝ) = emb1 z * emb2 z := (emb1_mul_emb2 z).symm
  constructor
  · intro hn
    have h0 : (z.norm : ℝ) < 0 := by exact_mod_cast hn
    rw [he] at h0
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg h1.le hc]
  · intro h2
    have h0 : (z.norm : ℝ) < 0 := by rw [he]; exact mul_neg_of_pos_of_neg h1 h2
    exact_mod_cast h0

lemma emb1_star (z : ZS3) : emb1 (star z) = emb2 z := by
  simp [emb1, emb2, sub_eq_add_neg]

lemma emb2_star (z : ZS3) : emb2 (star z) = emb1 z := by
  simp [emb1, emb2]

lemma isTP_star_iff (z : ZS3) : IsTP (star z) ↔ IsTP z := by
  simp only [isTP_iff_emb, emb1_star, emb2_star, and_comm]

lemma qnorm_star (z : ZS3) : qnorm (star z) = qnorm z := by
  simp [qnorm, Zsqrtd.norm_conj]

/-- `theta (star z) = -theta z` for every nonzero `z`. -/
lemma theta_star_of_ne_zero {z : ZS3} (hz : z ≠ 0) : theta (star z) = -theta z := by
  have h1 := emb1_ne_zero hz
  have h2 := emb2_ne_zero hz
  unfold theta
  rw [emb1_star, emb2_star, Real.log_div (abs_ne_zero.mpr h2) (abs_ne_zero.mpr h1),
    Real.log_div (abs_ne_zero.mpr h1) (abs_ne_zero.mpr h2)]
  ring

lemma theta_star {z : ZS3} (hz : IsTP z) : theta (star z) = -theta z :=
  theta_star_of_ne_zero hz.ne_zero

/-- The involution `z ↦ -star z` preserves the cone `0 < emb1, emb2 < 0` of negative norm
elements (it swaps the embeddings up to sign) and negates `theta`. -/
lemma emb1_neg_star (z : ZS3) : emb1 (-star z) = -emb2 z := by
  rw [emb1_neg, emb1_star]

lemma emb2_neg_star (z : ZS3) : emb2 (-star z) = -emb1 z := by
  rw [emb2_neg, emb2_star]

lemma qnorm_neg_star (z : ZS3) : qnorm (-star z) = qnorm z := by
  rw [qnorm_neg, qnorm_star]

lemma theta_neg_star {z : ZS3} (hz : z ≠ 0) : theta (-star z) = -theta z := by
  rw [theta_neg, theta_star_of_ne_zero hz]

lemma negCone_neg_star_iff (z : ZS3) :
    (0 < emb1 (-star z) ∧ emb2 (-star z) < 0) ↔ (0 < emb1 z ∧ emb2 z < 0) := by
  rw [emb1_neg_star, emb2_neg_star]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- A generous integer box containing every `z` with `0 < emb1 z`, `qnorm z ≤ X` and
`-2 ≤ theta z ≤ 2`. -/
def qSectorBox (X : ℝ) : Finset ZS3 :=
  let B : ℤ := 32 * (⌊Real.sqrt X⌋₊ + 1)
  ((Finset.Icc (-B) B) ×ˢ (Finset.Icc (-B) B)).image (fun p => (⟨p.1, p.2⟩ : ZS3))

/-- Hyperbolic sector `{z | IsTP z ∧ qnorm z ≤ X ∧ α ≤ theta z < β}`. -/
def qSector (X α β : ℝ) : Finset ZS3 :=
  (qSectorBox X).filter (fun z => IsTP z ∧ (qnorm z : ℝ) ≤ X ∧ α ≤ theta z ∧ theta z < β)

/-- Negative-norm hyperbolic sector
`{z | 0 < emb1 z ∧ emb2 z < 0 ∧ qnorm z ≤ X ∧ α ≤ theta z < β}`. -/
def qSectorNeg (X α β : ℝ) : Finset ZS3 :=
  (qSectorBox X).filter
    (fun z => 0 < emb1 z ∧ emb2 z < 0 ∧ (qnorm z : ℝ) ≤ X ∧ α ≤ theta z ∧ theta z < β)

lemma mem_qSectorBox_of {X : ℝ} (hX : 0 ≤ X) {z : ZS3} (h1 : 0 < emb1 z)
    (hle : (qnorm z : ℝ) ≤ X) (hta : -2 ≤ theta z) (htb : theta z ≤ 2) :
    z ∈ qSectorBox X := by
  have hz : z ≠ 0 := by rintro rfl; simp at h1
  have h2 : 0 < |emb2 z| := abs_pos.mpr (emb2_ne_zero hz)
  have hprod : emb1 z * |emb2 z| = (qnorm z : ℝ) := by
    rw [qnorm_eq_abs_emb, abs_of_pos h1]
  have hrat : emb1 z / |emb2 z| = etaR ^ (2 * theta z) := emb1_div_abs_emb2_eq_etaR_rpow h1
  have heta4_lt : etaR ^ (4 : ℝ) < 256 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hlt : etaR ^ 4 < 4 ^ 4 := pow_lt_pow_left₀ etaR_lt_four etaR_pos.le (by norm_num)
    linarith
  have he1_le : emb1 z ≤ 16 * Real.sqrt X := by
    have hsq : (emb1 z) ^ 2 ≤ (16 * Real.sqrt X) ^ 2 := by
      have hr : emb1 z / |emb2 z| ≤ etaR ^ (4 : ℝ) := by
        rw [hrat]
        exact Real.rpow_le_rpow_of_exponent_le one_lt_etaR.le (by linarith)
      have he12 : (emb1 z) ^ 2 = (emb1 z / |emb2 z|) * (emb1 z * |emb2 z|) := by
        field_simp [h2.ne']
      rw [he12, hprod, mul_pow, Real.sq_sqrt hX]
      have h1' : (emb1 z / |emb2 z|) * (qnorm z : ℝ) ≤ 256 * X :=
        mul_le_mul (hr.trans heta4_lt.le) hle (Nat.cast_nonneg _) (by norm_num)
      linarith
    nlinarith [Real.sqrt_nonneg X]
  have he2_le : |emb2 z| ≤ 16 * Real.sqrt X := by
    have hsq : |emb2 z| ^ 2 ≤ (16 * Real.sqrt X) ^ 2 := by
      have hr : |emb2 z| / emb1 z ≤ etaR ^ (4 : ℝ) := by
        have hinv : |emb2 z| / emb1 z = (emb1 z / |emb2 z|)⁻¹ := by
          field_simp [h1.ne', h2.ne']
        rw [hinv, hrat, ← Real.rpow_neg etaR_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le one_lt_etaR.le (by linarith)
      have he22 : |emb2 z| ^ 2 = (|emb2 z| / emb1 z) * (emb1 z * |emb2 z|) := by
        field_simp [h1.ne']
      rw [he22, hprod, mul_pow, Real.sq_sqrt hX]
      have h1' : (|emb2 z| / emb1 z) * (qnorm z : ℝ) ≤ 256 * X :=
        mul_le_mul (hr.trans heta4_lt.le) hle (Nat.cast_nonneg _) (by norm_num)
      linarith
    nlinarith [Real.sqrt_nonneg X, abs_nonneg (emb2 z)]
  have hfl : Real.sqrt X ≤ (⌊Real.sqrt X⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hlo2 := neg_abs_le (emb2 z)
  have hhi2 := le_abs_self (emb2 z)
  have hre : |(z.re : ℝ)| ≤ 32 * ((⌊Real.sqrt X⌋₊ : ℝ) + 1) := by
    have hs := emb1_add_emb2 z
    rw [abs_le]
    constructor <;> linarith
  have him : |(z.im : ℝ)| ≤ 32 * ((⌊Real.sqrt X⌋₊ : ℝ) + 1) := by
    have hd := emb1_sub_emb2 z
    have habs : |(z.im : ℝ) * Real.sqrt 3| ≤ 16 * Real.sqrt X := by
      rw [abs_le]
      constructor <;> linarith
    rw [abs_mul, abs_of_pos sqrt3_pos] at habs
    have hm := mul_nonneg (abs_nonneg (z.im : ℝ)) (sub_nonneg.mpr one_lt_sqrt3.le)
    nlinarith
  set B : ℤ := 32 * (⌊Real.sqrt X⌋₊ + 1)
  have hreB : |z.re| ≤ B := by
    have : |(z.re : ℝ)| ≤ (B : ℝ) := by dsimp [B]; push_cast; linarith
    exact_mod_cast this
  have himB : |z.im| ≤ B := by
    have : |(z.im : ℝ)| ≤ (B : ℝ) := by dsimp [B]; push_cast; linarith
    exact_mod_cast this
  rcases abs_le.mp hreB with ⟨hre1, hre2⟩
  rcases abs_le.mp himB with ⟨him1, him2⟩
  simp only [qSectorBox, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  exact ⟨z.re, z.im, ⟨⟨hre1, hre2⟩, ⟨him1, him2⟩⟩, by cases z; rfl⟩

lemma mem_qSector {X α β : ℝ} (hX : 0 ≤ X) (hα : -2 ≤ α) (hβ : β ≤ 2) {z : ZS3} :
    z ∈ qSector X α β ↔ IsTP z ∧ (qnorm z : ℝ) ≤ X ∧ α ≤ theta z ∧ theta z < β := by
  simp only [qSector, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨htp, hle, hta, htb⟩
  exact mem_qSectorBox_of hX htp.emb1_pos hle (by linarith) (by linarith)

lemma mem_qSectorNeg {X α β : ℝ} (hX : 0 ≤ X) (hα : -2 ≤ α) (hβ : β ≤ 2) {z : ZS3} :
    z ∈ qSectorNeg X α β ↔
      0 < emb1 z ∧ emb2 z < 0 ∧ (qnorm z : ℝ) ≤ X ∧ α ≤ theta z ∧ theta z < β := by
  simp only [qSectorNeg, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨hc, _, hle, hta, htb⟩
  exact mem_qSectorBox_of hX hc hle (by linarith) (by linarith)

lemma qSector_zero_one_eq_qPrimaryBall {X : ℝ} (hX : 0 ≤ X) :
    qSector X 0 1 = qPrimaryBall ⌊X⌋₊ := by
  ext z
  rw [mem_qSector hX (by norm_num) (by norm_num), mem_qPrimaryBall, isPrimary_iff_theta]
  constructor
  · rintro ⟨htp, hle, h0, h1⟩
    exact ⟨⟨htp, h0, h1⟩, Nat.le_floor hle⟩
  · rintro ⟨⟨htp, h0, h1⟩, hle⟩
    exact ⟨htp, (Nat.cast_le.mpr hle).trans (Nat.floor_le hX), h0, h1⟩

/-- Representatives of negative norm with `qnorm z ≤ X`. -/
def qRepNegBall (X : ℕ) : Finset ZS3 := (qRepBall X).filter (fun z => z.norm < 0)

lemma mem_qRepNegBall {X : ℕ} {z : ZS3} :
    z ∈ qRepNegBall X ↔ IsRep z ∧ z.norm < 0 ∧ qnorm z ≤ X := by
  simp only [qRepNegBall, Finset.mem_filter, mem_qRepBall]
  tauto

/-- The negative-norm sector with `theta` in `[0, 1)` is the negative-norm part of `qRepBall`. -/
lemma qSectorNeg_zero_one_eq_qRepNegBall {X : ℝ} (hX : 0 ≤ X) :
    qSectorNeg X 0 1 = qRepNegBall ⌊X⌋₊ := by
  ext z
  rw [mem_qSectorNeg hX (by norm_num) (by norm_num), mem_qRepNegBall, isRep_iff_theta]
  constructor
  · rintro ⟨h1, h2, hle, h0, h1'⟩
    exact ⟨⟨h1, h0, h1'⟩, (norm_neg_iff_emb2_neg h1).mpr h2, Nat.le_floor hle⟩
  · rintro ⟨⟨h1, h0, h1'⟩, hn, hle⟩
    exact ⟨h1, (norm_neg_iff_emb2_neg h1).mp hn,
      (Nat.cast_le.mpr hle).trans (Nat.floor_le hX), h0, h1'⟩

lemma disjoint_qSector_qSectorNeg (X α β α' β' : ℝ) :
    Disjoint (qSector X α β) (qSectorNeg X α' β') := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  have h1 := (Finset.mem_filter.mp hz).2.1
  have h2 := (Finset.mem_filter.mp hz').2.2.1
  linarith [h1.emb2_pos, h2]

lemma disjoint_qPrimaryBall_qRepNegBall (X : ℕ) :
    Disjoint (qPrimaryBall X) (qRepNegBall X) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  have h1 := (mem_qPrimaryBall.mp hz).1.2
  have h2 := (mem_qRepNegBall.mp hz').2.1
  omega

/-- `qRepBall` is the disjoint union of its positive-norm and negative-norm parts. -/
lemma qRepBall_eq_union' (X : ℕ) : qRepBall X = qPrimaryBall X ∪ qRepNegBall X := by
  ext z
  rw [Finset.mem_union, mem_qPrimaryBall, mem_qRepNegBall, mem_qRepBall]
  constructor
  · rintro ⟨hrep, hle⟩
    rcases hrep.isPrimary_or_norm_neg with hp | hn
    · exact Or.inl ⟨hp, hle⟩
    · exact Or.inr ⟨hrep, hn, hle⟩
  · rintro (⟨hp, hle⟩ | ⟨h, _, hle⟩)
    · exact ⟨hp.1, hle⟩
    · exact ⟨h, hle⟩

/-- `qRepBall` is the disjoint union of the positive-norm and the negative-norm sector. -/
lemma qRepBall_eq_union {X : ℝ} (hX : 0 ≤ X) :
    qRepBall ⌊X⌋₊ = qSector X 0 1 ∪ qSectorNeg X 0 1 := by
  rw [qSector_zero_one_eq_qPrimaryBall hX, qSectorNeg_zero_one_eq_qRepNegBall hX]
  exact qRepBall_eq_union' _

lemma sum_qRepBall_split {M : Type*} [AddCommMonoid M] (X : ℕ) (f : ZS3 → M) :
    ∑ z ∈ qRepBall X, f z = ∑ z ∈ qPrimaryBall X, f z + ∑ z ∈ qRepNegBall X, f z := by
  rw [qRepBall_eq_union', Finset.sum_union (disjoint_qPrimaryBall_qRepNegBall X)]


/-! ### Section 4: Shifted hyperbolic lattice counting in `ℤ²` -/

set_option maxHeartbeats 800000 in
/-- Shifted hyperbolic lattice count for the lattice `(a + b ω + s1, a - b ω + s2)` in the
region `0 < v, u v ≤ R, A v ≤ u ≤ B v` (boundary rays arbitrary), `1 ≤ A < B ≤ 196`,
`1 / 2 ≤ ω`. -/
lemma shifted_sector_count_ge_one {ω R A B s1 s2 : ℝ} (hω : 1 / 2 ≤ ω)
    (hRpos : 0 < R) (hA : 1 ≤ A) (hAB : A < B) (hB8 : B ≤ 196)
    (P : ℝ → ℝ → Prop)
    (hP_lo : ∀ u v, 0 < v → u * v ≤ R → A * v < u → u < B * v → P u v)
    (hP_hi : ∀ u v, P u v → 0 < u ∧ 0 < v ∧ u * v ≤ R ∧ A * v ≤ u ∧ u ≤ B * v) :
    ∀ (F : Finset (ℤ × ℤ)),
      (∀ p : ℤ × ℤ, p ∈ F ↔ P ((p.1 : ℝ) + (p.2 : ℝ) * ω + s1) ((p.1 : ℝ) - (p.2 : ℝ) * ω + s2)) →
      |(F.card : ℝ) - (R / (4 * ω)) * Real.log (B / A)| ≤ 20 * Real.sqrt R + 5 := by
  intro F hF
  have h2ω : 0 < 2 * ω := by linarith
  set cA : ℝ := (A - 1) * Real.sqrt (R / A)
  set cB : ℝ := (B - 1) * Real.sqrt (R / B)
  set y0 : ℝ := -(s1 - s2) / (2 * ω)
  set yA : ℝ := (cA - (s1 - s2)) / (2 * ω)
  set yB : ℝ := (cB - (s1 - s2)) / (2 * ω)
  have hB1 : 1 < B := lt_of_le_of_lt hA hAB
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by linarith
  have hcA_nn : 0 ≤ cA := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hcAB : cA ≤ cB := (ray_cutoff_lt hRpos hA hAB).le
  have hy0A : y0 ≤ yA := div_le_div_of_nonneg_right (by linarith) h2ω.le
  have hyAB : yA ≤ yB := div_le_div_of_nonneg_right (by linarith) h2ω.le
  have hy0B : y0 ≤ yB := hy0A.trans hyAB
  -- Every (a, b) ∈ F has b ∈ Icc ⌈y0⌉ ⌊yB⌋
  have hb_mem : ∀ p ∈ F, p.2 ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋ := by
    intro p hp
    have hP := hP_hi _ _ ((hF p).mp hp)
    set u := (p.1 : ℝ) + (p.2 : ℝ) * ω + s1
    set v := (p.1 : ℝ) - (p.2 : ℝ) * ω + s2
    have hdiff : u - v = (p.2 : ℝ) * (2 * ω) + (s1 - s2) := by
      dsimp [u, v]; ring
    have hc_nn : 0 ≤ u - v := by nlinarith [hP.2.1, hP.2.2.2.1]
    have hc_le : u - v ≤ cB := by
      have hv_ge : (u - v) / (B - 1) ≤ v := by
        rw [div_le_iff₀ (by linarith : 0 < B - 1)]; linarith [hP.2.2.2.2]
      have hsq : ((u - v) / (B - 1)) * (((u - v) / (B - 1)) + (u - v)) ≤ R := by
        have h1 : ((u - v) / (B - 1)) * (((u - v) / (B - 1)) + (u - v)) ≤ v * (v + (u - v)) := by
          nlinarith [div_nonneg hc_nn (by linarith : 0 ≤ B - 1)]
        have h2 : v * (v + (u - v)) = u * v := by ring
        linarith [hP.2.2.1]
      have hsq2 : (u - v) ^ 2 ≤ cB ^ 2 := by
        have hlhs : ((u - v) / (B - 1)) * (((u - v) / (B - 1)) + (u - v)) =
            B * (u - v) ^ 2 / (B - 1) ^ 2 := by
          field_simp [(by linarith : B - 1 ≠ 0)]; ring
        rw [hlhs, div_le_iff₀ (pow_pos (by linarith : 0 < B - 1) 2)] at hsq
        have hcB2 : cB ^ 2 = (B - 1) ^ 2 * (R / B) := by
          dsimp [cB]; rw [mul_pow, Real.sq_sqrt (div_pos hRpos hBpos).le]
        rw [hcB2]
        have : B * (u - v) ^ 2 ≤ B * ((B - 1) ^ 2 * (R / B)) := by
          calc B * (u - v) ^ 2 ≤ R * (B - 1) ^ 2 := hsq
            _ = B * ((B - 1) ^ 2 * (R / B)) := by field_simp [hBpos.ne']
        nlinarith
      nlinarith [hcA_nn.trans hcAB]
    refine Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
    · dsimp [y0]; rw [div_le_iff₀ h2ω]; linarith
    · dsimp [yB]; rw [le_div_iff₀ h2ω]; linarith
  -- Fiber decomposition by b ∈ Icc ⌈y0⌉ ⌊yB⌋
  let fiber : ℤ → Finset (ℤ × ℤ) := fun b => F.filter (fun p => p.2 = b)
  have hcard_F : (F.card : ℝ) = ∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋, ((fiber b).card : ℝ) := by
    have hnat : F.card = ∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋, (fiber b).card :=
      Finset.card_eq_sum_card_fiberwise fun p hp => hb_mem p hp
    exact_mod_cast hnat
  -- Fiber error: ≤ 1 when c(b) > 0, and ≤ √R + 1 when c(b) = 0
  have hfiber_approx : ∀ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋,
      |((fiber b).card : ℝ) - sliceLen R A B ((b : ℝ) * (2 * ω) + (s1 - s2))| ≤
        if (b : ℝ) * (2 * ω) + (s1 - s2) = 0 then Real.sqrt R + 1 else 1 := by
    intro b hb
    rcases Finset.mem_Icc.mp hb with ⟨hb1, hb2⟩
    set c : ℝ := (b : ℝ) * (2 * ω) + (s1 - s2)
    have hc0 : 0 ≤ c := by
      have : y0 ≤ (b : ℝ) := Int.ceil_le.mp hb1
      dsimp [y0] at this; rw [div_le_iff₀ h2ω] at this; linarith
    have hcB_le : c ≤ cB := by
      have : (b : ℝ) ≤ yB := Int.le_floor.mp hb2
      dsimp [yB] at this; rw [le_div_iff₀ h2ω] at this; linarith
    set shift : ℝ := s2 - (b : ℝ) * ω
    set L : ℝ := c / (B - 1) - shift
    set U : ℝ := (if A = 1 then hR R c else min (hR R c) (c / (A - 1))) - shift
    have hlen : max 0 (U - L) = sliceLen R A B c := by
      dsimp [U, L]; unfold sliceLen; split_ifs <;> congr 1 <;> ring
    let Pa : ℝ → Prop := fun x => P (x + (b : ℝ) * ω + s1) (x - (b : ℝ) * ω + s2)
    have hPa_hi : ∀ x, Pa x → L ≤ x ∧ x ≤ U := by
      intro x hx
      have hP := hP_hi _ _ hx
      set u := x + (b : ℝ) * ω + s1
      set v := x - (b : ℝ) * ω + s2
      have huv_diff : u - v = c := by dsimp [u, v, c]; ring
      constructor
      · dsimp [L, shift]; rw [sub_le_iff_le_add]
        have hv_eq : x + (s2 - (b : ℝ) * ω) = v := by dsimp [v]; ring
        rw [hv_eq, div_le_iff₀ (by linarith : 0 < B - 1)]; linarith [hP.2.2.2.2]
      · dsimp [U, shift]; rw [le_sub_iff_add_le]
        have hv_eq : x + (s2 - (b : ℝ) * ω) = v := by dsimp [v]; ring
        rw [hv_eq]
        have hv_h : v ≤ hR R c := by
          by_contra hlt; push Not at hlt
          have h1 := hR_sq_add hRpos c
          have hu_eq : u = v + c := by linarith
          have h2 : u * v = v * (v + c) := by rw [hu_eq]; ring
          nlinarith [hR_pos hRpos c, hP.2.1, hP.2.2.1]
        split_ifs with hA1
        · exact hv_h
        · refine le_min hv_h ?_
          have hAgt : 1 < A := lt_of_le_of_ne hA (Ne.symm hA1)
          rw [le_div_iff₀ (by linarith : 0 < A - 1)]; linarith [hP.2.2.2.1]
    have hcard_eq : (fiber b).card =
        ((Finset.Icc (⌊L⌋ - 1) (⌈U⌉ + 1)).filter (fun n : ℤ => Pa (n : ℝ))).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpF, rfl⟩
        have hpa : Pa (p.1 : ℝ) := (hF p).mp hpF
        have hLU := hPa_hi (p.1 : ℝ) hpa
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hpa⟩
        · have hfl : (⌊L⌋ : ℝ) ≤ L := Int.floor_le L
          have : (⌊L⌋ : ℤ) ≤ p.1 := by exact_mod_cast (hfl.trans hLU.1)
          omega
        · have hcl : U ≤ (⌈U⌉ : ℝ) := Int.le_ceil U
          have : p.1 ≤ (⌈U⌉ : ℤ) := by exact_mod_cast (hLU.2.trans hcl)
          omega
      · intro p1 hp1 p2 hp2 heq
        exact Prod.ext heq ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm)
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨_, hpa⟩
        exact ⟨(n, b), Finset.mem_filter.mpr ⟨(hF (n, b)).mpr hpa, rfl⟩, rfl⟩
    by_cases hc_eq : c = 0
    · rw [if_pos hc_eq]
      have hcard_le : ((fiber b).card : ℝ) ≤ max 0 (U - L) + 1 := by
        rw [hcard_eq]
        have hsub : (Finset.Icc (⌊L⌋ - 1) (⌈U⌉ + 1)).filter (fun n : ℤ => Pa (n : ℝ)) ⊆
            (Finset.Icc (⌊L⌋ - 1) (⌈U⌉ + 1)).filter (fun n : ℤ => L ≤ (n : ℝ) ∧ (n : ℝ) ≤ U) := by
          intro n hn
          rcases Finset.mem_filter.mp hn with ⟨h1, h2⟩
          exact Finset.mem_filter.mpr ⟨h1, hPa_hi _ h2⟩
        have hle1 : (((Finset.Icc (⌊L⌋ - 1) (⌈U⌉ + 1)).filter (fun n : ℤ => Pa (n : ℝ))).card : ℝ) ≤
            (((Finset.Icc (⌊L⌋ - 1) (⌈U⌉ + 1)).filter (fun n : ℤ => L ≤ (n : ℝ) ∧ (n : ℝ) ≤ U)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have hap := int_interval_card_approx (L := L) (U := U) (fun x => L ≤ x ∧ x ≤ U)
          (fun x h1 h2 => ⟨h1.le, h2.le⟩) (fun _ h => h)
        dsimp only at hap
        have hap2 : (((Finset.Icc (⌊L⌋ - 1) (⌈U⌉ + 1)).filter
            (fun n : ℤ => L ≤ (n : ℝ) ∧ (n : ℝ) ≤ U)).card : ℝ) - max 0 (U - L) ≤ 1 := by
          convert (abs_le.mp hap).2
        linarith [hle1, hap2]
      rw [hlen] at hcard_le
      have hsl_nn := sliceLen_nonneg R A B c
      have hsl_le := sliceLen_le_sqrt (A := A) hRpos hB1 hc0
      have hfc_nn : (0 : ℝ) ≤ ((fiber b).card : ℝ) := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith
    · rw [if_neg hc_eq]
      have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_eq)
      have hPa_lo : ∀ x, L < x → x < U → Pa x := by
        intro x hxL hxU
        set u := x + (b : ℝ) * ω + s1
        set v := x - (b : ℝ) * ω + s2
        have huv_diff : u - v = c := by dsimp [u, v, c]; ring
        have hv_gt : c / (B - 1) < v := by dsimp [L, shift, v] at hxL ⊢; linarith
        have hv_pos : 0 < v := lt_of_le_of_lt (div_nonneg hc0 (by linarith)) hv_gt
        have hv_lt_h : v < hR R c := by
          dsimp [U, shift, v] at hxU ⊢
          split_ifs at hxU
          · linarith
          · linarith [min_le_left (hR R c) (c / (A - 1))]
        have huv_le : u * v ≤ R := by
          have hu_eq : u = v + c := by linarith
          rw [hu_eq, ← hR_sq_add hRpos c]
          nlinarith [hR_pos hRpos c]
        have hBv : u < B * v := by
          have : c < v * (B - 1) := (div_lt_iff₀ (by linarith : 0 < B - 1)).mp hv_gt
          linarith
        have hAv : A * v < u := by
          by_cases hA1 : A = 1
          · subst hA1; linarith
          · have hAgt : 1 < A := lt_of_le_of_ne hA (Ne.symm hA1)
            have hv_lt_A : v < c / (A - 1) := by
              dsimp [U, shift, v] at hxU ⊢
              rw [if_neg hA1] at hxU
              linarith [min_le_right (hR R c) (c / (A - 1))]
            have : v * (A - 1) < c := (lt_div_iff₀ (by linarith : 0 < A - 1)).mp hv_lt_A
            linarith
        exact hP_lo u v hv_pos huv_le hAv hBv
      have happrox := int_interval_card_approx Pa hPa_lo hPa_hi
      rw [hlen] at happrox
      rwa [hcard_eq]
  -- Bound the fiber-error sum: ≤ card(Icc ⌈y0⌉ ⌊yB⌋) + √R
  let g : ℝ → ℝ := fun y => sliceLen R A B (y * (2 * ω) + (s1 - s2))
  have hsum_fiber_err :
      |(F.card : ℝ) - ∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋, g (b : ℝ)| ≤
        ((Finset.Icc ⌈y0⌉ ⌊yB⌋).card : ℝ) + Real.sqrt R := by
    rw [hcard_F, ← Finset.sum_sub_distrib]
    calc |∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋, (((fiber b).card : ℝ) - g (b : ℝ))|
        ≤ ∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋, |((fiber b).card : ℝ) - g (b : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋,
            (1 + if (b : ℝ) * (2 * ω) + (s1 - s2) = 0 then Real.sqrt R else 0) := by
          refine Finset.sum_le_sum fun b hb => ?_
          have h := hfiber_approx b hb
          dsimp [g]; split_ifs at h ⊢ <;> linarith
      _ = ((Finset.Icc ⌈y0⌉ ⌊yB⌋).card : ℝ) +
            ∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋,
              if (b : ℝ) * (2 * ω) + (s1 - s2) = 0 then Real.sqrt R else 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ((Finset.Icc ⌈y0⌉ ⌊yB⌋).card : ℝ) + Real.sqrt R := by
          have hcard1 : ((Finset.Icc ⌈y0⌉ ⌊yB⌋).filter
              (fun b : ℤ => (b : ℝ) * (2 * ω) + (s1 - s2) = 0)).card ≤ 1 := by
            refine Finset.card_le_one.mpr fun b1 hb1 b2 hb2 => ?_
            have h1 := (Finset.mem_filter.mp hb1).2
            have h2 := (Finset.mem_filter.mp hb2).2
            have hsub : ((b1 : ℝ) - (b2 : ℝ)) * (2 * ω) = 0 := by linarith
            have heq : (b1 : ℝ) = (b2 : ℝ) := by
              rcases mul_eq_zero.mp hsub with h | h
              · linarith
              · exact absurd h h2ω.ne'
            exact_mod_cast heq
          have hsum1 : ∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋,
                (if (b : ℝ) * (2 * ω) + (s1 - s2) = 0 then Real.sqrt R else 0) =
              (((Finset.Icc ⌈y0⌉ ⌊yB⌋).filter
                (fun b : ℤ => (b : ℝ) * (2 * ω) + (s1 - s2) = 0)).card : ℝ) * Real.sqrt R := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rw [hsum1]
          have h1r : (((Finset.Icc ⌈y0⌉ ⌊yB⌋).filter
              (fun b : ℤ => (b : ℝ) * (2 * ω) + (s1 - s2) = 0)).card : ℝ) ≤ 1 := by
            exact_mod_cast hcard1
          nlinarith [Real.sqrt_nonneg R]
  -- Bound card(Icc ⌈y0⌉ ⌊yB⌋) ≤ 14 * √R + 2
  have hcB_le_bound : cB ≤ 14 * Real.sqrt R := by
    have hsrB : Real.sqrt B ≤ 14 := by
      have : Real.sqrt B ^ 2 ≤ 14 ^ 2 := by rw [Real.sq_sqrt hBpos.le]; linarith
      nlinarith [Real.sqrt_nonneg B]
    have hcB_eq : cB = (B - 1) / Real.sqrt B * Real.sqrt R := by
      dsimp [cB]; rw [Real.sqrt_div hRpos.le]; ring
    have hfrac : (B - 1) / Real.sqrt B ≤ Real.sqrt B := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hBpos), Real.mul_self_sqrt hBpos.le]; linarith
    rw [hcB_eq]
    nlinarith [Real.sqrt_nonneg R]
  have hcard_b_le : ((Finset.Icc ⌈y0⌉ ⌊yB⌋).card : ℝ) ≤ 14 * Real.sqrt R + 2 := by
    by_cases hne : ⌈y0⌉ ≤ ⌊yB⌋
    · have hcard : (Finset.Icc ⌈y0⌉ ⌊yB⌋).card = (⌊yB⌋ - ⌈y0⌉ + 1).toNat := by
        rw [Int.card_Icc]; congr 1; omega
      rw [hcard]
      have h1 : (((⌊yB⌋ - ⌈y0⌉ + 1).toNat : ℕ) : ℝ) = (⌊yB⌋ : ℝ) - (⌈y0⌉ : ℝ) + 1 := by
        have hnn : 0 ≤ ⌊yB⌋ - ⌈y0⌉ + 1 := by omega
        have : ((⌊yB⌋ - ⌈y0⌉ + 1).toNat : ℤ) = ⌊yB⌋ - ⌈y0⌉ + 1 := Int.toNat_of_nonneg hnn
        exact_mod_cast this
      rw [h1]
      have hfl := Int.floor_le yB
      have hcl := Int.le_ceil y0
      have hdiff : yB - y0 = cB / (2 * ω) := by dsimp [yB, y0]; ring
      have hdiv : cB / (2 * ω) ≤ 14 * Real.sqrt R := by
        rw [div_le_iff₀ h2ω]
        have h1 : (14 * Real.sqrt R) * 1 ≤ (14 * Real.sqrt R) * (2 * ω) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      linarith
    · rw [Finset.Icc_eq_empty hne, Finset.card_empty]; simp; positivity
  -- Bound |∑ b ∈ Icc ⌈y0⌉ ⌊yB⌋, g b - ∫ y in y0..yB, g y| ≤ 5 * √R
  have hg_nn : ∀ y ∈ Set.Icc y0 yB, 0 ≤ g y := fun _ _ => sliceLen_nonneg _ _ _ _
  have hg_le : ∀ y ∈ Set.Icc y0 yB, g y ≤ Real.sqrt R := fun y hy => by
    apply sliceLen_le_sqrt hRpos hB1
    have := hy.1; dsimp [y0] at this; rw [div_le_iff₀ h2ω] at this; linarith
  have hg_mono_left : MonotoneOn g (Set.Icc y0 yA) := by
    intro y1 hy1 y2 hy2 hle
    by_cases hA1 : A = 1
    · subst hA1
      have hy0A_eq : y0 = yA := by dsimp [y0, yA, cA]; ring
      have heq : y1 = y2 := by linarith [hy1.1, hy1.2, hy2.1, hy2.2]
      rw [heq]
    · have hAgt : 1 < A := lt_of_le_of_ne hA (Ne.symm hA1)
      have hc1 : 0 ≤ y1 * (2 * ω) + (s1 - s2) ∧ y1 * (2 * ω) + (s1 - s2) ≤ cA := by
        have h1 := hy1.1; have h2 := hy1.2
        dsimp [y0, yA] at h1 h2
        rw [div_le_iff₀ h2ω] at h1; rw [le_div_iff₀ h2ω] at h2
        exact ⟨by linarith, by linarith⟩
      have hc2 : 0 ≤ y2 * (2 * ω) + (s1 - s2) ∧ y2 * (2 * ω) + (s1 - s2) ≤ cA := by
        have h1 := hy2.1; have h2 := hy2.2
        dsimp [y0, yA] at h1 h2
        rw [div_le_iff₀ h2ω] at h1; rw [le_div_iff₀ h2ω] at h2
        exact ⟨by linarith, by linarith⟩
      dsimp [g]
      rw [sliceLen_eq_on_left hRpos hAgt hAB hc1.1 hc1.2,
        sliceLen_eq_on_left hRpos hAgt hAB hc2.1 hc2.2]
      have hcoef : 0 ≤ 1 / (A - 1) - 1 / (B - 1) := by
        have := div_le_div_of_nonneg_left zero_le_one (by linarith : 0 < A - 1) (by linarith : A - 1 ≤ B - 1)
        linarith
      have hcdiff : y1 * (2 * ω) + (s1 - s2) ≤ y2 * (2 * ω) + (s1 - s2) := by
        nlinarith [h2ω]
      have hmul := mul_le_mul_of_nonneg_right hcdiff hcoef
      have h1 : (y1 * (2 * ω) + (s1 - s2)) / (A - 1) - (y1 * (2 * ω) + (s1 - s2)) / (B - 1) =
          (y1 * (2 * ω) + (s1 - s2)) * (1 / (A - 1) - 1 / (B - 1)) := by ring
      have h2 : (y2 * (2 * ω) + (s1 - s2)) / (A - 1) - (y2 * (2 * ω) + (s1 - s2)) / (B - 1) =
          (y2 * (2 * ω) + (s1 - s2)) * (1 / (A - 1) - 1 / (B - 1)) := by ring
      linarith
  have hg_anti_right : AntitoneOn g (Set.Icc yA yB) := by
    intro y1 hy1 y2 hy2 hle
    have hc1 : cA ≤ y1 * (2 * ω) + (s1 - s2) ∧ y1 * (2 * ω) + (s1 - s2) ≤ cB := by
      have h1 := hy1.1; have h2 := hy1.2
      dsimp [yA, yB] at h1 h2
      rw [div_le_iff₀ h2ω] at h1; rw [le_div_iff₀ h2ω] at h2
      exact ⟨by linarith, by linarith⟩
    have hc2 : cA ≤ y2 * (2 * ω) + (s1 - s2) ∧ y2 * (2 * ω) + (s1 - s2) ≤ cB := by
      have h1 := hy2.1; have h2 := hy2.2
      dsimp [yA, yB] at h1 h2
      rw [div_le_iff₀ h2ω] at h1; rw [le_div_iff₀ h2ω] at h2
      exact ⟨by linarith, by linarith⟩
    dsimp [g]
    rw [sliceLen_eq_on_right hRpos hA hAB hc1.1 hc1.2,
      sliceLen_eq_on_right hRpos hA hAB hc2.1 hc2.2]
    have hcdiff : y1 * (2 * ω) + (s1 - s2) ≤ y2 * (2 * ω) + (s1 - s2) := by
      nlinarith [h2ω]
    have h1 := hR_antitone hRpos hcdiff
    have h2 : (y1 * (2 * ω) + (s1 - s2)) / (B - 1) ≤ (y2 * (2 * ω) + (s1 - s2)) / (B - 1) :=
      div_le_div_of_nonneg_right hcdiff (by linarith)
    linarith
  have hbound_left := monotoneOn_sum_sub_integral_le hy0A (Real.sqrt_nonneg R) hg_mono_left
    (fun y hy => hg_nn y ⟨hy.1, hy.2.trans hyAB⟩) (fun y hy => hg_le y ⟨hy.1, hy.2.trans hyAB⟩)
  have hbound_right := antitoneOn_sum_sub_integral_le hyAB (Real.sqrt_nonneg R) hg_anti_right
    (fun y hy => hg_nn y ⟨hy0A.trans hy.1, hy.2⟩) (fun y hy => hg_le y ⟨hy0A.trans hy.1, hy.2⟩)
  -- Compare ∑ Icc ⌈y0⌉ ⌊yB⌋ with (∑ Icc ⌈y0⌉ ⌊yA⌋) + (∑ Icc ⌈yA⌉ ⌊yB⌋)
  have hsum_split :
      |(∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋, g (b : ℝ)) -
        ((∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yA⌋, g (b : ℝ)) + (∑ b ∈ Finset.Icc ⌈yA⌉ ⌊yB⌋, g (b : ℝ)))| ≤
      Real.sqrt R := by
    by_cases hAint : ⌊yA⌋ = ⌈yA⌉
    · -- yA is an integer kA: it may appear in both halves
      set kA : ℤ := ⌊yA⌋
      have hkA_eq : (kA : ℝ) = yA := by
        have h1 : (⌊yA⌋ : ℝ) ≤ yA := Int.floor_le yA
        have h2 : yA ≤ (⌈yA⌉ : ℝ) := Int.le_ceil yA
        rw [← hAint] at h2
        linarith
      have hceil_le : ⌈y0⌉ ≤ kA := by
        rw [Int.ceil_le, hkA_eq]; exact hy0A
      have hfloor_ge : kA ≤ ⌊yB⌋ := by
        rw [Int.le_floor, hkA_eq]; exact hyAB
      have hleft_eq : Finset.Icc ⌈y0⌉ ⌊yA⌋ = Finset.Icc ⌈y0⌉ kA := rfl
      have hright_eq : Finset.Icc ⌈yA⌉ ⌊yB⌋ = insert kA (Finset.Icc (kA + 1) ⌊yB⌋) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : kA ∉ Finset.Icc (kA + 1) ⌊yB⌋ := by simp
      have hfull : Finset.Icc ⌈y0⌉ ⌊yB⌋ = Finset.Icc ⌈y0⌉ kA ∪ Finset.Icc (kA + 1) ⌊yB⌋ := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc ⌈y0⌉ kA) (Finset.Icc (kA + 1) ⌊yB⌋) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        rcases Finset.mem_Icc.mp hk1 with ⟨_, h2⟩
        rcases Finset.mem_Icc.mp hk2 with ⟨h1, _⟩
        omega
      rw [hfull, Finset.sum_union hdisj, hleft_eq, hright_eq, Finset.sum_insert hnotmem]
      have hrew : (∑ b ∈ Finset.Icc ⌈y0⌉ kA, g (b : ℝ)) + (∑ b ∈ Finset.Icc (kA + 1) ⌊yB⌋, g (b : ℝ)) -
          ((∑ b ∈ Finset.Icc ⌈y0⌉ kA, g (b : ℝ)) + (g (kA : ℝ) + ∑ b ∈ Finset.Icc (kA + 1) ⌊yB⌋, g (b : ℝ))) =
          -g (kA : ℝ) := by ring
      rw [hrew, abs_neg, abs_of_nonneg (hg_nn yA ⟨hy0A, hyAB⟩ |>.trans_eq (by rw [hkA_eq]))]
      rw [hkA_eq]; exact hg_le yA ⟨hy0A, hyAB⟩
    · -- yA is not an integer, so ⌈yA⌉ = ⌊yA⌋ + 1 and the two halves are disjoint!
      have hstep : ⌈yA⌉ = ⌊yA⌋ + 1 := by
        have h1 : ⌊yA⌋ ≤ ⌈yA⌉ := by
          have : (⌊yA⌋ : ℝ) ≤ (⌈yA⌉ : ℝ) := (Int.floor_le yA).trans (Int.le_ceil yA)
          exact_mod_cast this
        have h2 : ⌈yA⌉ ≤ ⌊yA⌋ + 1 := by
          have : yA < (⌊yA⌋ : ℝ) + 1 := Int.lt_floor_add_one yA
          exact Int.ceil_le.mpr (by push_cast; linarith)
        omega
      have hfull : Finset.Icc ⌈y0⌉ ⌊yB⌋ = Finset.Icc ⌈y0⌉ ⌊yA⌋ ∪ Finset.Icc ⌈yA⌉ ⌊yB⌋ := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]
        have h1 : ⌈y0⌉ ≤ ⌈yA⌉ := Int.ceil_mono hy0A
        have h2 : ⌊yA⌋ ≤ ⌊yB⌋ := Int.floor_mono hyAB
        omega
      have hdisj : Disjoint (Finset.Icc ⌈y0⌉ ⌊yA⌋) (Finset.Icc ⌈yA⌉ ⌊yB⌋) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        rcases Finset.mem_Icc.mp hk1 with ⟨_, h2⟩
        rcases Finset.mem_Icc.mp hk2 with ⟨h1, _⟩
        omega
      rw [hfull, Finset.sum_union hdisj, sub_self, abs_zero]
      exact Real.sqrt_nonneg R
  -- Combine integrals and substitute c = y * √5 + (s1 - s2)
  have hint_full : ∫ y in y0..yB, g y = (R / (4 * ω)) * Real.log (B / A) := by
    have hcomp := intervalIntegral.integral_comp_mul_add (f := sliceLen R A B)
      (a := y0) (b := yB) h2ω.ne' (s1 - s2)
    have h0 : (2 * ω) * y0 + (s1 - s2) = 0 := by
      dsimp [y0]; field_simp [h2ω.ne']; ring
    have hB_end : (2 * ω) * yB + (s1 - s2) = cB := by
      dsimp [yB]; field_simp [h2ω.ne']; ring
    rw [h0, hB_end, integral_sliceLen hRpos hA hAB] at hcomp
    have hcongr : ∫ y in y0..yB, g y = ∫ y in y0..yB, sliceLen R A B ((2 * ω) * y + (s1 - s2)) :=
      intervalIntegral.integral_congr fun y _ => by dsimp [g]; rw [mul_comm]
    rw [hcongr, hcomp, smul_eq_mul]
    ring
  have hi_left : IntervalIntegrable g volume y0 yA := by
    have hm : MonotoneOn g (Set.uIcc y0 yA) := by rw [Set.uIcc_of_le hy0A]; exact hg_mono_left
    exact hm.intervalIntegrable
  have hi_right : IntervalIntegrable g volume yA yB := by
    have ha : AntitoneOn g (Set.uIcc yA yB) := by rw [Set.uIcc_of_le hyAB]; exact hg_anti_right
    exact ha.intervalIntegrable
  have hint_split : ∫ y in y0..yB, g y = (∫ y in y0..yA, g y) + (∫ y in yA..yB, g y) :=
    (intervalIntegral.integral_add_adjacent_intervals hi_left hi_right).symm
  -- Triangle inequality!
  have hsum_int : |(∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋, g (b : ℝ)) - ∫ y in y0..yB, g y| ≤ 5 * Real.sqrt R := by
    rw [hint_split]
    have h1 := abs_add_le
      ((∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋, g (b : ℝ)) -
        ((∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yA⌋, g (b : ℝ)) + (∑ b ∈ Finset.Icc ⌈yA⌉ ⌊yB⌋, g (b : ℝ))))
      (((∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yA⌋, g (b : ℝ)) - ∫ y in y0..yA, g y) +
        ((∑ b ∈ Finset.Icc ⌈yA⌉ ⌊yB⌋, g (b : ℝ)) - ∫ y in yA..yB, g y))
    have h2 := abs_add_le
      ((∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yA⌋, g (b : ℝ)) - ∫ y in y0..yA, g y)
      ((∑ b ∈ Finset.Icc ⌈yA⌉ ⌊yB⌋, g (b : ℝ)) - ∫ y in yA..yB, g y)
    have hrew : (∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋, g (b : ℝ)) -
          ((∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yA⌋, g (b : ℝ)) + (∑ b ∈ Finset.Icc ⌈yA⌉ ⌊yB⌋, g (b : ℝ))) +
        (((∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yA⌋, g (b : ℝ)) - ∫ y in y0..yA, g y) +
          ((∑ b ∈ Finset.Icc ⌈yA⌉ ⌊yB⌋, g (b : ℝ)) - ∫ y in yA..yB, g y)) =
        (∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋, g (b : ℝ)) - ((∫ y in y0..yA, g y) + ∫ y in yA..yB, g y) := by ring
    rw [hrew] at h1
    linarith
  rw [← hint_full]
  have htri := abs_sub_le (F.card : ℝ) (∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋, g (b : ℝ)) (∫ y in y0..yB, g y)
  linarith

/-- Shifted hyperbolic lattice count for the lattice `(a + b ω + s1, a - b ω + s2)`,
`a, b` integers, in the sector `0 < u, 0 < v, u v ≤ R, A v ≤ u < B v`, for all
`1 / 196 ≤ A ≤ B ≤ 196` and `1 / 2 ≤ ω`: main term `R / (4 ω) * log (B / A)`. -/
lemma shifted_sector_count {ω R A B s1 s2 : ℝ} (hω : 1 / 2 ≤ ω)
    (hRpos : 0 < R) (hAlo : 1 / 196 ≤ A) (hAB : A ≤ B) (hBhi : B ≤ 196) :
    ∀ (F : Finset (ℤ × ℤ)),
      (∀ p : ℤ × ℤ, p ∈ F ↔
        let u := (p.1 : ℝ) + (p.2 : ℝ) * ω + s1
        let v := (p.1 : ℝ) - (p.2 : ℝ) * ω + s2
        0 < u ∧ 0 < v ∧ u * v ≤ R ∧ A * v ≤ u ∧ u < B * v) →
      |(F.card : ℝ) - (R / (4 * ω)) * Real.log (B / A)| ≤ 40 * Real.sqrt R + 10 := by
  intro F hF
  have hApos : 0 < A := lt_of_lt_of_le (by norm_num) hAlo
  have hBpos : 0 < B := lt_of_lt_of_le hApos hAB
  by_cases hABeq : A = B
  · subst hABeq
    have hemp : F = ∅ := by
      ext p; simp only [Finset.notMem_empty, iff_false]
      intro hp
      have h := (hF p).mp hp
      dsimp at h
      linarith [h.2.2.2.1, h.2.2.2.2]
    rw [hemp, Finset.card_empty, div_self hApos.ne', Real.log_one]
    simp; positivity
  have hABlt : A < B := lt_of_le_of_ne hAB hABeq
  by_cases hA1 : 1 ≤ A
  · -- Directly use shifted_sector_count_ge_one
    have h := shifted_sector_count_ge_one hω hRpos hA1 hABlt hBhi
      (fun u v => 0 < u ∧ 0 < v ∧ u * v ≤ R ∧ A * v ≤ u ∧ u < B * v)
      (fun u v hv huv hAv hBv => ⟨by nlinarith, hv, huv, hAv.le, hBv⟩)
      (fun u v hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.le⟩)
      F hF
    linarith [Real.sqrt_nonneg R]
  · push Not at hA1
    by_cases hB1 : B ≤ 1
    · -- Swap u and v via (a, b) ↦ (a + b, -b), mapping A ≤ u/v < B to B⁻¹ < v/u ≤ A⁻¹
      set A' : ℝ := B⁻¹
      set B' : ℝ := A⁻¹
      have hA'1 : 1 ≤ A' := one_le_inv₀ hBpos |>.mpr hB1
      have hA'B' : A' < B' := inv_strictAnti₀ hApos hABlt
      have hB'8 : B' ≤ 196 := by
        dsimp [B']
        rw [inv_le_comm₀ hApos (by norm_num)]
        linarith [show (196 : ℝ)⁻¹ = 1 / 196 by norm_num]
      let F' : Finset (ℤ × ℤ) := F.image (fun p => (p.1, -p.2))
      have hF'_card : F'.card = F.card := by
        apply Finset.card_image_of_injective
        intro p1 p2 h
        have h1 : p1.1 = p2.1 := by have h' := congrArg Prod.fst h; exact h'
        have h2 : -p1.2 = -p2.2 := congrArg Prod.snd h
        exact Prod.ext (by omega) (by omega)
      have hF'_mem : ∀ q : ℤ × ℤ, q ∈ F' ↔
          let u := (q.1 : ℝ) + (q.2 : ℝ) * ω + s2
          let v := (q.1 : ℝ) - (q.2 : ℝ) * ω + s1
          0 < u ∧ 0 < v ∧ u * v ≤ R ∧ A' * v < u ∧ u ≤ B' * v := by
        intro q
        simp only [F', Finset.mem_image]
        constructor
        · rintro ⟨p, hp, rfl⟩
          have h := (hF p).mp hp
          dsimp at h ⊢
          have hu_eq : ((p.1 : ℤ) : ℝ) + ((-p.2 : ℤ) : ℝ) * ω + s2 =
              (p.1 : ℝ) - (p.2 : ℝ) * ω + s2 := by
            push_cast; ring
          have hv_eq : ((p.1 : ℤ) : ℝ) - ((-p.2 : ℤ) : ℝ) * ω + s1 =
              (p.1 : ℝ) + (p.2 : ℝ) * ω + s1 := by
            push_cast; ring
          rw [hu_eq, hv_eq]
          refine ⟨h.2.1, h.1, by linarith [h.2.2.1], ?_, ?_⟩
          · dsimp [A']; rw [inv_mul_lt_iff₀ hBpos]; linarith [h.2.2.2.2]
          · dsimp [B']; rw [inv_mul_eq_div, le_div_iff₀ hApos]; linarith [h.2.2.2.1]
        · intro h
          refine ⟨(q.1, -q.2), ?_, Prod.ext (by omega) (by omega)⟩
          rw [hF]
          dsimp at h ⊢
          have hu_eq : ((q.1 : ℤ) : ℝ) + ((-q.2 : ℤ) : ℝ) * ω + s1 =
              (q.1 : ℝ) - (q.2 : ℝ) * ω + s1 := by
            push_cast; ring
          have hv_eq : ((q.1 : ℤ) : ℝ) - ((-q.2 : ℤ) : ℝ) * ω + s2 =
              (q.1 : ℝ) + (q.2 : ℝ) * ω + s2 := by
            push_cast; ring
          rw [hu_eq, hv_eq]
          refine ⟨h.2.1, h.1, by linarith [h.2.2.1], ?_, ?_⟩
          · dsimp [B'] at h
            have hle := h.2.2.2.2
            rw [inv_mul_eq_div, le_div_iff₀ hApos] at hle; linarith
          · dsimp [A'] at h
            have hlt := h.2.2.2.1
            rw [inv_mul_lt_iff₀ hBpos] at hlt; linarith
      have hbound := shifted_sector_count_ge_one (s1 := s2) (s2 := s1) hω hRpos hA'1 hA'B' hB'8
        (fun u v => 0 < u ∧ 0 < v ∧ u * v ≤ R ∧ A' * v < u ∧ u ≤ B' * v)
        (fun u v hv huv hAv hBv => ⟨by nlinarith, hv, huv, hAv, hBv.le⟩)
        (fun u v hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1.le, hp.2.2.2.2⟩)
        F' hF'_mem
      have hlog : Real.log (B' / A') = Real.log (B / A) := by
        dsimp [A', B']
        rw [inv_div_inv]
      rw [hF'_card, hlog] at hbound
      linarith [Real.sqrt_nonneg R]
    · -- A < 1 < B: split F into F1 (A ≤ u/v < 1) and F2 (1 ≤ u/v < B)
      push Not at hB1
      let F1 := F.filter (fun p =>
        ((p.1 : ℝ) + (p.2 : ℝ) * ω + s1) < ((p.1 : ℝ) - (p.2 : ℝ) * ω + s2))
      let F2 := F.filter (fun p =>
        ((p.1 : ℝ) - (p.2 : ℝ) * ω + s2) ≤ ((p.1 : ℝ) + (p.2 : ℝ) * ω + s1))
      have hdisj : Disjoint F1 F2 := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        have h1 := (Finset.mem_filter.mp hp1).2
        have h2 := (Finset.mem_filter.mp hp2).2
        linarith
      have hunion : F = F1 ∪ F2 := by
        ext p; simp only [F1, F2, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hp
          by_cases hlt : ((p.1 : ℝ) + (p.2 : ℝ) * ω + s1) < ((p.1 : ℝ) - (p.2 : ℝ) * ω + s2)
          · left; exact ⟨hp, hlt⟩
          · right; exact ⟨hp, le_of_not_gt hlt⟩
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      have hcard_split : (F.card : ℝ) = (F1.card : ℝ) + (F2.card : ℝ) := by
        rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
      -- Bound F1 via the B ≤ 1 swap argument
      have hF1_mem : ∀ p : ℤ × ℤ, p ∈ F1 ↔
          let u := (p.1 : ℝ) + (p.2 : ℝ) * ω + s1
          let v := (p.1 : ℝ) - (p.2 : ℝ) * ω + s2
          0 < u ∧ 0 < v ∧ u * v ≤ R ∧ A * v ≤ u ∧ u < 1 * v := by
        intro p; simp only [F1, Finset.mem_filter, hF, one_mul]
        constructor
        · rintro ⟨⟨h1, h2, h3, h4, _⟩, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩
        · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨h1, h2, h3, h4, by nlinarith⟩, h5⟩
      have hF2_mem : ∀ p : ℤ × ℤ, p ∈ F2 ↔
          let u := (p.1 : ℝ) + (p.2 : ℝ) * ω + s1
          let v := (p.1 : ℝ) - (p.2 : ℝ) * ω + s2
          0 < u ∧ 0 < v ∧ u * v ≤ R ∧ 1 * v ≤ u ∧ u < B * v := by
        intro p; simp only [F2, Finset.mem_filter, hF, one_mul]
        constructor
        · rintro ⟨⟨h1, h2, h3, _, h5⟩, h4⟩; exact ⟨h1, h2, h3, h4, h5⟩
        · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨h1, h2, h3, by nlinarith, h5⟩, h4⟩
      -- F2 bound
      have hb2 := shifted_sector_count_ge_one hω hRpos le_rfl hB1 hBhi
        (fun u v => 0 < u ∧ 0 < v ∧ u * v ≤ R ∧ 1 * v ≤ u ∧ u < B * v)
        (fun u v hv huv hAv hBv => ⟨by nlinarith, hv, huv, hAv.le, hBv⟩)
        (fun u v hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.le⟩)
        F2 hF2_mem
      -- F1 bound via swap
      let F1' : Finset (ℤ × ℤ) := F1.image (fun p => (p.1, -p.2))
      have hF1'_card : F1'.card = F1.card := by
        apply Finset.card_image_of_injective
        intro p1 p2 h
        have h1 : p1.1 = p2.1 := by have h' := congrArg Prod.fst h; exact h'
        have h2 : -p1.2 = -p2.2 := congrArg Prod.snd h
        exact Prod.ext (by omega) (by omega)
      have hAinv_gt : 1 < A⁻¹ := one_lt_inv₀ hApos |>.mpr hA1
      have hAinv_8 : A⁻¹ ≤ 196 := by
        rw [inv_le_comm₀ hApos (by norm_num)]
        linarith [show (196 : ℝ)⁻¹ = 1 / 196 by norm_num]
      have hF1'_mem : ∀ q : ℤ × ℤ, q ∈ F1' ↔
          let u := (q.1 : ℝ) + (q.2 : ℝ) * ω + s2
          let v := (q.1 : ℝ) - (q.2 : ℝ) * ω + s1
          0 < u ∧ 0 < v ∧ u * v ≤ R ∧ 1 * v < u ∧ u ≤ A⁻¹ * v := by
        intro q
        simp only [F1', Finset.mem_image, one_mul]
        constructor
        · rintro ⟨p, hp, rfl⟩
          have h := (hF1_mem p).mp hp; dsimp at h ⊢
          have hu_eq : ((p.1 : ℤ) : ℝ) + ((-p.2 : ℤ) : ℝ) * ω + s2 =
              (p.1 : ℝ) - (p.2 : ℝ) * ω + s2 := by
            push_cast; ring
          have hv_eq : ((p.1 : ℤ) : ℝ) - ((-p.2 : ℤ) : ℝ) * ω + s1 =
              (p.1 : ℝ) + (p.2 : ℝ) * ω + s1 := by
            push_cast; ring
          rw [hu_eq, hv_eq]
          refine ⟨h.2.1, h.1, by linarith [h.2.2.1], by linarith [h.2.2.2.2], ?_⟩
          rw [inv_mul_eq_div, le_div_iff₀ hApos]; linarith [h.2.2.2.1]
        · intro h
          refine ⟨(q.1, -q.2), ?_, Prod.ext (by omega) (by omega)⟩
          rw [hF1_mem]; dsimp at h ⊢
          have hu_eq : ((q.1 : ℤ) : ℝ) + ((-q.2 : ℤ) : ℝ) * ω + s1 =
              (q.1 : ℝ) - (q.2 : ℝ) * ω + s1 := by
            push_cast; ring
          have hv_eq : ((q.1 : ℤ) : ℝ) - ((-q.2 : ℤ) : ℝ) * ω + s2 =
              (q.1 : ℝ) + (q.2 : ℝ) * ω + s2 := by
            push_cast; ring
          rw [hu_eq, hv_eq]
          refine ⟨h.2.1, h.1, by linarith [h.2.2.1], ?_, by linarith [h.2.2.2.1]⟩
          have hle := h.2.2.2.2
          rw [inv_mul_eq_div, le_div_iff₀ hApos] at hle; linarith
      have hb1 := shifted_sector_count_ge_one (s1 := s2) (s2 := s1) hω hRpos le_rfl hAinv_gt hAinv_8
        (fun u v => 0 < u ∧ 0 < v ∧ u * v ≤ R ∧ 1 * v < u ∧ u ≤ A⁻¹ * v)
        (fun u v hv huv hAv hBv => ⟨by nlinarith, hv, huv, hAv, hBv.le⟩)
        (fun u v hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1.le, hp.2.2.2.2⟩)
        F1' hF1'_mem
      rw [hF1'_card, div_one, Real.log_inv] at hb1
      rw [div_one] at hb2
      have hlog_eq : Real.log (B / A) = -Real.log A + Real.log B := by
        rw [Real.log_div hBpos.ne' hApos.ne']; ring
      rw [hcard_split, hlog_eq]
      have hrew : (F1.card : ℝ) + (F2.card : ℝ) - (R / (4 * ω)) * (-Real.log A + Real.log B) =
          ((F1.card : ℝ) - (R / (4 * ω)) * (-Real.log A)) +
          ((F2.card : ℝ) - (R / (4 * ω)) * Real.log B) := by ring
      rw [hrew]
      exact (abs_add_le _ _).trans (by linarith)
/-- The two lattices needed for `ZS3`: `u = a + b sqrt 3 + s1`, `v = ρ (a - b sqrt 3 + s2)`
with `ρ = 1` or `ρ = -1`. In both cases the count in the sector
`0 < u, 0 < v, u v ≤ R, A v ≤ u < B v` is `R / (4 sqrt 3) * log (B / A)` up to
`40 sqrt R + 10`. (For `ρ = -1` this is the generic count with `ω = 1 / sqrt 3` and
radius `R / 3`.) -/
lemma zs3_shifted_sector_count {R A B s1 s2 ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1)
    (hRpos : 0 < R) (hAlo : 1 / 196 ≤ A) (hAB : A ≤ B) (hBhi : B ≤ 196) :
    ∀ (F : Finset (ℤ × ℤ)),
      (∀ p : ℤ × ℤ, p ∈ F ↔
        let u := (p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 3 + s1
        let v := ρ * ((p.1 : ℝ) - (p.2 : ℝ) * Real.sqrt 3 + s2)
        0 < u ∧ 0 < v ∧ u * v ≤ R ∧ A * v ≤ u ∧ u < B * v) →
      |(F.card : ℝ) - (R / (4 * Real.sqrt 3)) * Real.log (B / A)| ≤
        40 * Real.sqrt R + 10 := by
  intro F hF
  have h3 := sqrt3_pos
  rcases hρ with rfl | rfl
  · have hω : (1 : ℝ) / 2 ≤ Real.sqrt 3 := by linarith [one_lt_sqrt3]
    have hF' : ∀ p : ℤ × ℤ, p ∈ F ↔
        let u := (p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 3 + s1
        let v := (p.1 : ℝ) - (p.2 : ℝ) * Real.sqrt 3 + s2
        0 < u ∧ 0 < v ∧ u * v ≤ R ∧ A * v ≤ u ∧ u < B * v := by
      intro p
      have h := hF p
      simp only [one_mul] at h
      exact h
    exact shifted_sector_count (ω := Real.sqrt 3) (s1 := s1) (s2 := s2) hω hRpos hAlo hAB
      hBhi F hF' 
  · set ω : ℝ := (Real.sqrt 3)⁻¹ with hω_def
    have hω_pos : 0 < ω := inv_pos.mpr h3
    have hω3 : Real.sqrt 3 * ω = 1 := mul_inv_cancel₀ h3.ne'
    have hω : 1 / 2 ≤ ω := by
      have := mul_pos hω_pos (sub_pos.mpr sqrt3_lt_two)
      nlinarith
    let F' : Finset (ℤ × ℤ) := F.image (fun p => (p.2, p.1))
    have hF'_card : F'.card = F.card := by
      apply Finset.card_image_of_injective
      intro p1 p2 h
      have h1 : p1.2 = p2.2 := congrArg Prod.fst h
      have h2 : p1.1 = p2.1 := congrArg Prod.snd h
      exact Prod.ext h2 h1
    have hF'_mem : ∀ q : ℤ × ℤ, q ∈ F' ↔
        let u := (q.1 : ℝ) + (q.2 : ℝ) * ω + s1 * ω
        let v := (q.1 : ℝ) - (q.2 : ℝ) * ω + (-s2) * ω
        0 < u ∧ 0 < v ∧ u * v ≤ R / 3 ∧ A * v ≤ u ∧ u < B * v := by
      intro q
      have hq : q ∈ F' ↔ (q.2, q.1) ∈ F := by
        simp only [F', Finset.mem_image]
        constructor
        · rintro ⟨p, hp, rfl⟩; exact hp
        · intro h; exact ⟨(q.2, q.1), h, rfl⟩
      rw [hq, hF]
      dsimp only
      obtain ⟨U, hU⟩ : ∃ U : ℝ, U = (q.1 : ℝ) + (q.2 : ℝ) * ω + s1 * ω := ⟨_, rfl⟩
      obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (q.1 : ℝ) - (q.2 : ℝ) * ω + (-s2) * ω := ⟨_, rfl⟩
      have hu : (q.2 : ℝ) + (q.1 : ℝ) * Real.sqrt 3 + s1 = Real.sqrt 3 * U := by
        rw [hU]; linear_combination (-(q.2 : ℝ) - s1) * hω3
      have hv : -1 * ((q.2 : ℝ) - (q.1 : ℝ) * Real.sqrt 3 + s2) = Real.sqrt 3 * V := by
        rw [hV]; linear_combination ((q.2 : ℝ) + s2) * hω3
      rw [hu, hv, ← hU, ← hV]
      have e3 : Real.sqrt 3 * U * (Real.sqrt 3 * V) = 3 * (U * V) := by
        linear_combination (U * V) * sqrt3_sq
      have eA : A * (Real.sqrt 3 * V) = Real.sqrt 3 * (A * V) := by ring
      have eB : B * (Real.sqrt 3 * V) = Real.sqrt 3 * (B * V) := by ring
      rw [e3, eA, eB]
      constructor
      · rintro ⟨a1, a2, a3, a4, a5⟩
        exact ⟨(mul_pos_iff_of_pos_left h3).mp a1, (mul_pos_iff_of_pos_left h3).mp a2,
          by linarith, le_of_mul_le_mul_left a4 h3, lt_of_mul_lt_mul_left a5 h3.le⟩
      · rintro ⟨a1, a2, a3, a4, a5⟩
        exact ⟨mul_pos h3 a1, mul_pos h3 a2, by linarith,
          mul_le_mul_of_nonneg_left a4 h3.le, mul_lt_mul_of_pos_left a5 h3⟩
    have hbound := shifted_sector_count (ω := ω) (s1 := s1 * ω) (s2 := (-s2) * ω) hω
      (by positivity : 0 < R / 3) hAlo hAB hBhi F' hF'_mem
    rw [hF'_card] at hbound
    have hmain : R / 3 / (4 * ω) = R / (4 * Real.sqrt 3) := by
      have h4 : (4 : ℝ) * ω ≠ 0 := by positivity
      have h5 : (4 : ℝ) * Real.sqrt 3 ≠ 0 := by positivity
      rw [div_div, div_eq_div_iff (mul_ne_zero (by norm_num) h4) h5]
      linear_combination (-(4 * R * Real.sqrt 3)) * hω3 + (4 * R * ω) * sqrt3_sq
    rw [hmain] at hbound
    have hsq : Real.sqrt (R / 3) ≤ Real.sqrt R :=
      Real.sqrt_le_sqrt (by linarith)
    linarith

/-! ### Section 5: Hyperbolic sector congruence lattice counting -/

lemma etaR_pow_four_lt : etaR ^ 4 < 196 := by
  have h2 : etaR ^ 2 < 14 := by
    rw [etaR_sq]; unfold etaR; linarith [sqrt3_lt]
  have h0 : 0 < etaR ^ 2 := pow_pos etaR_pos 2
  have : etaR ^ 4 = etaR ^ 2 * etaR ^ 2 := by ring
  rw [this]; nlinarith

set_option maxHeartbeats 800000 in
/-- Common core of the congruence counts: `σ = 1` is the totally positive cone, `σ = -1`
the cone `0 < emb1, emb2 < 0`; the modulus `d` is any nonzero element. -/
private lemma card_signed_sector_congruence_approx {X : ℝ} (hX : 0 ≤ X) {d : ZS3} (hd : d ≠ 0)
    (r : ZS3) {α β : ℝ} (hα : -1 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (S : Finset ZS3)
    (hS : ∀ z, z ∈ S ↔ 0 < emb1 z ∧ 0 < σ * emb2 z ∧ (qnorm z : ℝ) ≤ X ∧
      α ≤ theta z ∧ theta z < β) :
    |((S.filter (fun z => d ∣ z - r)).card : ℝ) -
      (Real.log etaR / (2 * Real.sqrt 3)) * (β - α) * (X / (qnorm d : ℝ))| ≤
    40 * Real.sqrt (X / (qnorm d : ℝ)) + 10 := by
  by_cases hX0 : X = 0
  · subst hX0
    have hemp : S.filter (fun z => d ∣ z - r) = ∅ := by
      ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hz _
      rw [hS] at hz
      have hz0 : z ≠ 0 := by rintro rfl; simpa using hz.1
      have hpos : 0 < qnorm z := (qnorm_pos_iff z).mpr hz0
      have hle : (qnorm z : ℝ) ≤ 0 := hz.2.2.1
      have : (0 : ℝ) < (qnorm z : ℝ) := by exact_mod_cast hpos
      linarith
    rw [hemp, Finset.card_empty]; simp
  have hXpos : 0 < X := lt_of_le_of_ne hX (Ne.symm hX0)
  set d0 : ZS3 := toRep d
  have hd0_rep : IsRep d0 := toRep_isRep hd
  have hd0_ne : d0 ≠ 0 := hd0_rep.ne_zero
  have hD1 : 0 < emb1 d0 := hd0_rep.1
  have hD2 : 0 < |emb2 d0| := hd0_rep.abs_emb2_pos
  have hd0_assoc : Associated d0 d := toRep_associated d
  have hd0_norm : qnorm d0 = qnorm d := qnorm_toRep d
  have hdn_pos : (0 : ℝ) < (qnorm d : ℝ) := by exact_mod_cast (qnorm_pos_iff d).mpr hd
  set R : ℝ := X / (qnorm d : ℝ)
  have hRpos : 0 < R := div_pos hXpos hdn_pos
  set γ : ℝ := theta d0
  have hγ_bounds : 0 ≤ γ ∧ γ < 1 := (isRep_iff_theta.mp hd0_rep).2
  obtain ⟨τ, hτ, hτ2⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ emb2 d0 = τ * |emb2 d0| := by
    rcases lt_or_gt_of_ne hd0_rep.emb2_ne_zero with h | h
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [abs_of_pos h]; ring⟩
  have hρ : σ * τ = 1 ∨ σ * τ = -1 := by
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> norm_num
  set A : ℝ := etaR ^ (2 * (α - γ))
  set B : ℝ := etaR ^ (2 * (β - γ))
  have hE4 : etaR ^ (4 : ℝ) ≤ 196 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact etaR_pow_four_lt.le
  have hAlo : 1 / 196 ≤ A := by
    have h1 : etaR ^ (-4 : ℝ) ≤ A :=
      Real.rpow_le_rpow_of_exponent_le one_lt_etaR.le (by linarith)
    have h2 : (1 : ℝ) / 196 ≤ etaR ^ (-4 : ℝ) := by
      rw [Real.rpow_neg etaR_pos.le, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos etaR_pos _) hE4
    exact h2.trans h1
  have hAB : A ≤ B := Real.rpow_le_rpow_of_exponent_le one_lt_etaR.le (by linarith)
  have hBhi : B ≤ 196 :=
    (Real.rpow_le_rpow_of_exponent_le one_lt_etaR.le (by linarith)).trans hE4
  set s1 : ℝ := emb1 r / emb1 d0
  set s2 : ℝ := emb2 r / emb2 d0
  have hS_eq : S.filter (fun z => d ∣ z - r) = S.filter (fun z => d0 ∣ z - r) := by
    ext z; simp only [Finset.mem_filter, hd0_assoc.dvd_iff_dvd_left]
  let S' := S.filter (fun z => d0 ∣ z - r)
  let toW : ZS3 → ℤ × ℤ := fun z =>
    let w := EuclideanDomain.quotient (z - r) d0
    (w.re, w.im)
  let F : Finset (ℤ × ℤ) := S'.image toW
  have hdiv_exact : ∀ z, d0 ∣ z - r → d0 * EuclideanDomain.quotient (z - r) d0 = z - r := by
    intro z hdz
    have hrem : EuclideanDomain.remainder (z - r) d0 = 0 :=
      EuclideanDomain.mod_eq_zero.mpr hdz
    have hq := EuclideanDomain.quotient_mul_add_remainder_eq (z - r) d0
    rw [hrem, add_zero] at hq
    exact hq
  have hF_card : F.card = S'.card := by
    apply Finset.card_image_of_injOn
    intro z1 hz1 z2 hz2 heq
    have h1 := hdiv_exact z1 (Finset.mem_filter.mp hz1).2
    have h2 := hdiv_exact z2 (Finset.mem_filter.mp hz2).2
    have hw_eq : EuclideanDomain.quotient (z1 - r) d0 = EuclideanDomain.quotient (z2 - r) d0 := by
      have hr : (toW z1).1 = (toW z2).1 := congrArg Prod.fst heq
      have hi : (toW z1).2 = (toW z2).2 := congrArg Prod.snd heq
      exact Zsqrtd.ext hr hi
    have hsub : z1 - r = z2 - r := by rw [← h1, ← h2, hw_eq]
    linear_combination hsub
  have hd0_prod : emb1 d0 * |emb2 d0| = (qnorm d : ℝ) := by
    rw [← hd0_norm, hd0_rep.qnorm_eq]
  have hd0_rat : emb1 d0 / |emb2 d0| = etaR ^ (2 * γ) := emb1_div_abs_emb2_eq_etaR_rpow hD1
  have hF_mem : ∀ p : ℤ × ℤ, p ∈ F ↔
      let u := (p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 3 + s1
      let v := (σ * τ) * ((p.1 : ℝ) - (p.2 : ℝ) * Real.sqrt 3 + s2)
      0 < u ∧ 0 < v ∧ u * v ≤ R ∧ A * v ≤ u ∧ u < B * v := by
    intro p
    set w : ZS3 := ⟨p.1, p.2⟩
    set z : ZS3 := r + d0 * w
    have hw1 : emb1 w = (p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 3 := rfl
    have hw2 : emb2 w = (p.1 : ℝ) - (p.2 : ℝ) * Real.sqrt 3 := rfl
    have hu_eq : emb1 z = emb1 d0 * ((p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 3 + s1) := by
      dsimp [z, s1]
      rw [emb1_add, emb1_mul, hw1]
      field_simp [hD1.ne']; ring
    have hv_eq0 : emb2 z = emb2 d0 * ((p.1 : ℝ) - (p.2 : ℝ) * Real.sqrt 3 + s2) := by
      dsimp [z, s2]
      rw [emb2_add, emb2_mul, hw2]
      field_simp [hd0_rep.emb2_ne_zero]; ring
    have hv_eq : σ * emb2 z =
        |emb2 d0| * ((σ * τ) * ((p.1 : ℝ) - (p.2 : ℝ) * Real.sqrt 3 + s2)) := by
      linear_combination σ * hv_eq0 +
        σ * ((p.1 : ℝ) - (p.2 : ℝ) * Real.sqrt 3 + s2) * hτ2
    have habs : |emb2 z| = |σ * emb2 z| := by
      rcases hσ with rfl | rfl <;> simp
    have htoW_z : toW z = p := by
      have hsub : z - r = d0 * w := by dsimp [z]; ring
      have hq : EuclideanDomain.quotient (d0 * w) d0 = w := by
        have hrem : EuclideanDomain.remainder (d0 * w) d0 = 0 :=
          EuclideanDomain.mod_eq_zero.mpr (dvd_mul_right d0 w)
        have hmul := EuclideanDomain.quotient_mul_add_remainder_eq (d0 * w) d0
        rw [hrem, add_zero] at hmul
        exact mul_left_cancel₀ hd0_ne hmul
      dsimp [toW]; rw [hsub, hq]
    have hiff_z : p ∈ F ↔ z ∈ S' := by
      constructor
      · intro hp
        rcases Finset.mem_image.mp hp with ⟨z', hz', hto⟩
        have h1 := hdiv_exact z' (Finset.mem_filter.mp hz').2
        have hw' : EuclideanDomain.quotient (z' - r) d0 = w :=
          Zsqrtd.ext (congrArg Prod.fst hto) (congrArg Prod.snd hto)
        have hz'eq : z' = z := by
          have : z' - r = d0 * w := by rw [← h1, hw']
          dsimp [z]; linear_combination this
        rwa [← hz'eq]
      · intro hz
        exact Finset.mem_image.mpr ⟨z, hz, htoW_z⟩
    rw [hiff_z]
    dsimp only [S']
    rw [Finset.mem_filter, hS]
    have hdvd_z : d0 ∣ z - r := ⟨w, by dsimp [z]; ring⟩
    simp only [hdvd_z, and_true]
    set u := (p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 3 + s1
    set v := (σ * τ) * ((p.1 : ℝ) - (p.2 : ℝ) * Real.sqrt 3 + s2)
    have hpos_iff : (0 < emb1 z ∧ 0 < σ * emb2 z) ↔ 0 < u ∧ 0 < v := by
      rw [hu_eq, hv_eq, mul_pos_iff_of_pos_left hD1, mul_pos_iff_of_pos_left hD2]
    have key : 0 < u → 0 < v →
        (((qnorm z : ℝ) ≤ X ∧ α ≤ theta z ∧ theta z < β) ↔
          (u * v ≤ R ∧ A * v ≤ u ∧ u < B * v)) := by
      intro hu_pos hv_pos
      obtain ⟨hz1, hz2⟩ := hpos_iff.mpr ⟨hu_pos, hv_pos⟩
      have habs2 : |emb2 z| = |emb2 d0| * v := by
        rw [habs, abs_of_pos hz2, hv_eq]
      have hmul : (qnorm d : ℝ) * (u * v) = (qnorm z : ℝ) := by
        rw [qnorm_eq_abs_emb z, abs_of_pos hz1, habs2, hu_eq, ← hd0_prod]; ring
      have hrat_z : emb1 z / |emb2 z| = etaR ^ (2 * γ) * (u / v) := by
        rw [habs2, hu_eq, mul_div_mul_comm, hd0_rat]
      have hphi_z : emb1 z / |emb2 z| = etaR ^ (2 * theta z) :=
        emb1_div_abs_emb2_eq_etaR_rpow hz1
      have hsplitA : etaR ^ (2 * α) = etaR ^ (2 * γ) * A := by
        dsimp [A]; rw [← Real.rpow_add etaR_pos]; congr 1; ring
      have hsplitB : etaR ^ (2 * β) = etaR ^ (2 * γ) * B := by
        dsimp [B]; rw [← Real.rpow_add etaR_pos]; congr 1; ring
      have hnorm_iff : (qnorm z : ℝ) ≤ X ↔ u * v ≤ R := by
        dsimp [R]; rw [le_div_iff₀ hdn_pos, ← hmul, mul_comm]
      have hA_iff : α ≤ theta z ↔ A * v ≤ u := by
        constructor
        · intro hta
          rw [← le_div_iff₀ hv_pos]
          have hpow : etaR ^ (2 * α) ≤ etaR ^ (2 * theta z) :=
            Real.rpow_le_rpow_of_exponent_le one_lt_etaR.le (by linarith)
          rw [← hphi_z, hrat_z, hsplitA] at hpow
          exact le_of_mul_le_mul_left hpow (Real.rpow_pos_of_pos etaR_pos _)
        · intro hAv
          have hpow : etaR ^ (2 * α) ≤ etaR ^ (2 * theta z) := by
            rw [← hphi_z, hrat_z, hsplitA]
            exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hv_pos).mpr hAv)
              (Real.rpow_pos_of_pos etaR_pos _).le
          have hlog := Real.log_le_log (Real.rpow_pos_of_pos etaR_pos _) hpow
          rw [Real.log_rpow etaR_pos, Real.log_rpow etaR_pos] at hlog
          nlinarith [log_etaR_pos]
      have hB_iff : theta z < β ↔ u < B * v := by
        constructor
        · intro htb
          rw [← div_lt_iff₀ hv_pos]
          have hpow : etaR ^ (2 * theta z) < etaR ^ (2 * β) :=
            Real.rpow_lt_rpow_of_exponent_lt one_lt_etaR (by linarith)
          rw [← hphi_z, hrat_z, hsplitB] at hpow
          exact lt_of_mul_lt_mul_left hpow (Real.rpow_pos_of_pos etaR_pos _).le
        · intro hBv
          have hpow : etaR ^ (2 * theta z) < etaR ^ (2 * β) := by
            rw [← hphi_z, hrat_z, hsplitB]
            exact mul_lt_mul_of_pos_left ((div_lt_iff₀ hv_pos).mpr hBv)
              (Real.rpow_pos_of_pos etaR_pos _)
          have hlog := Real.log_lt_log (Real.rpow_pos_of_pos etaR_pos _) hpow
          rw [Real.log_rpow etaR_pos, Real.log_rpow etaR_pos] at hlog
          nlinarith [log_etaR_pos]
      rw [hnorm_iff, hA_iff, hB_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨hu_pos, hv_pos⟩ := hpos_iff.mp ⟨h1, h2⟩
      exact ⟨hu_pos, hv_pos, (key hu_pos hv_pos).mp h3⟩
    · rintro ⟨hu_pos, hv_pos, h3⟩
      obtain ⟨h1, h2⟩ := hpos_iff.mpr ⟨hu_pos, hv_pos⟩
      exact ⟨h1, h2, (key hu_pos hv_pos).mpr h3⟩
  have hbound := zs3_shifted_sector_count hρ hRpos hAlo hAB hBhi F hF_mem
  have hlog : Real.log (B / A) = 2 * (β - α) * Real.log etaR := by
    dsimp [A, B]
    rw [← Real.rpow_sub etaR_pos, Real.log_rpow etaR_pos]
    ring
  rw [hS_eq]
  have hcard : ((S.filter (fun z => d0 ∣ z - r)).card : ℝ) = (F.card : ℝ) := by
    rw [hF_card]
  rw [hcard]
  have hmain : (R / (4 * Real.sqrt 3)) * Real.log (B / A) =
      (Real.log etaR / (2 * Real.sqrt 3)) * (β - α) * R := by
    rw [hlog]; ring
  rw [hmain] at hbound
  exact hbound

/-- Sharp form (constants `40, 10` as in the template) of `card_sector_congruence_approx`. -/
theorem card_sector_congruence_approx_sharp {X : ℝ} (hX : 0 ≤ X) {d : ZS3} (hd : d ≠ 0)
    (r : ZS3) {α β : ℝ} (hα : -1 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2) :
    |(((qSector X α β).filter (fun z => d ∣ z - r)).card : ℝ) -
      (Real.log etaR / (2 * Real.sqrt 3)) * (β - α) * (X / (qnorm d : ℝ))| ≤
    40 * Real.sqrt (X / (qnorm d : ℝ)) + 10 := by
  refine card_signed_sector_congruence_approx hX hd r hα hαβ hβ (σ := 1) (Or.inl rfl) _ ?_
  intro z
  rw [mem_qSector hX (by linarith) hβ, isTP_iff_emb, one_mul, and_assoc]

/-- Sharp form (constants `40, 10`) of `card_sectorNeg_congruence_approx`. -/
theorem card_sectorNeg_congruence_approx_sharp {X : ℝ} (hX : 0 ≤ X) {d : ZS3} (hd : d ≠ 0)
    (r : ZS3) {α β : ℝ} (hα : -1 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2) :
    |(((qSectorNeg X α β).filter (fun z => d ∣ z - r)).card : ℝ) -
      (Real.log etaR / (2 * Real.sqrt 3)) * (β - α) * (X / (qnorm d : ℝ))| ≤
    40 * Real.sqrt (X / (qnorm d : ℝ)) + 10 := by
  refine card_signed_sector_congruence_approx hX hd r hα hαβ hβ (σ := -1) (Or.inr rfl) _ ?_
  intro z
  rw [mem_qSectorNeg hX (by linarith) hβ]
  have h : (0 : ℝ) < -1 * emb2 z ↔ emb2 z < 0 := by
    constructor <;> intro h <;> linarith
  rw [h]

/-- Lattice-point count in the totally positive hyperbolic sector `qSector X α β` in a
residue class `d ∣ z - r`, for every nonzero modulus `d` (of either norm sign). -/
theorem card_sector_congruence_approx {X : ℝ} (hX : 0 ≤ X) {d : ZS3} (hd : d ≠ 0) (r : ZS3)
    {α β : ℝ} (hα : -1 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2) :
    |(((qSector X α β).filter (fun z => d ∣ z - r)).card : ℝ) -
      (Real.log etaR / (2 * Real.sqrt 3)) * (β - α) * (X / (qnorm d : ℝ))| ≤
    80 * Real.sqrt (X / (qnorm d : ℝ)) + 20 := by
  have h := card_sector_congruence_approx_sharp hX hd r hα hαβ hβ
  linarith [Real.sqrt_nonneg (X / (qnorm d : ℝ))]

/-- Lattice-point count in the negative-norm hyperbolic sector `qSectorNeg X α β` in a
residue class `d ∣ z - r`, for every nonzero modulus `d` (of either norm sign). -/
theorem card_sectorNeg_congruence_approx {X : ℝ} (hX : 0 ≤ X) {d : ZS3} (hd : d ≠ 0) (r : ZS3)
    {α β : ℝ} (hα : -1 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2) :
    |(((qSectorNeg X α β).filter (fun z => d ∣ z - r)).card : ℝ) -
      (Real.log etaR / (2 * Real.sqrt 3)) * (β - α) * (X / (qnorm d : ℝ))| ≤
    80 * Real.sqrt (X / (qnorm d : ℝ)) + 20 := by
  have h := card_sectorNeg_congruence_approx_sharp hX hd r hα hαβ hβ
  linarith [Real.sqrt_nonneg (X / (qnorm d : ℝ))]

/-- Sharp form (constants `40, 10`) of `card_qPrimaryBall_congruence_approx`. -/
theorem card_qPrimaryBall_congruence_approx_sharp (X : ℕ) {d : ZS3} (hd : d ≠ 0) (r : ZS3) :
    |(((qPrimaryBall X).filter (fun z => d ∣ z - r)).card : ℝ) -
      (Real.log etaR / (2 * Real.sqrt 3)) * ((X : ℝ) / (qnorm d : ℝ))| ≤
    40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10 := by
  have h := card_sector_congruence_approx_sharp (X := (X : ℝ)) (Nat.cast_nonneg X) hd r
    (α := 0) (β := 1) (by norm_num) (by norm_num) (by norm_num)
  rw [qSector_zero_one_eq_qPrimaryBall (Nat.cast_nonneg X), Nat.floor_natCast] at h
  simpa using h

/-- Sharp form (constants `40, 10`) of `card_qRepNegBall_congruence_approx`. -/
theorem card_qRepNegBall_congruence_approx_sharp (X : ℕ) {d : ZS3} (hd : d ≠ 0) (r : ZS3) :
    |(((qRepNegBall X).filter (fun z => d ∣ z - r)).card : ℝ) -
      (Real.log etaR / (2 * Real.sqrt 3)) * ((X : ℝ) / (qnorm d : ℝ))| ≤
    40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10 := by
  have h := card_sectorNeg_congruence_approx_sharp (X := (X : ℝ)) (Nat.cast_nonneg X) hd r
    (α := 0) (β := 1) (by norm_num) (by norm_num) (by norm_num)
  rw [qSectorNeg_zero_one_eq_qRepNegBall (Nat.cast_nonneg X), Nat.floor_natCast] at h
  simpa using h

/-- Specialization to `qPrimaryBall X` (`α = 0, β = 1`) in a residue class `d ∣ z - r`. -/
theorem card_qPrimaryBall_congruence_approx (X : ℕ) {d : ZS3} (hd : d ≠ 0) (r : ZS3) :
    |(((qPrimaryBall X).filter (fun z => d ∣ z - r)).card : ℝ) -
      (Real.log etaR / (2 * Real.sqrt 3)) * ((X : ℝ) / (qnorm d : ℝ))| ≤
    80 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 20 := by
  have h := card_qPrimaryBall_congruence_approx_sharp X hd r
  linarith [Real.sqrt_nonneg ((X : ℝ) / (qnorm d : ℝ))]

/-- The negative-norm representatives of norm at most `X` in a residue class `d ∣ z - r`. -/
theorem card_qRepNegBall_congruence_approx (X : ℕ) {d : ZS3} (hd : d ≠ 0) (r : ZS3) :
    |(((qRepNegBall X).filter (fun z => d ∣ z - r)).card : ℝ) -
      (Real.log etaR / (2 * Real.sqrt 3)) * ((X : ℝ) / (qnorm d : ℝ))| ≤
    80 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 20 := by
  have h := card_qRepNegBall_congruence_approx_sharp X hd r
  linarith [Real.sqrt_nonneg ((X : ℝ) / (qnorm d : ℝ))]

/-- All representatives (both norm signs) of norm at most `X` in a residue class
`d ∣ z - r`: main term `(log etaR / sqrt 3) * X / qnorm d`. -/
theorem card_qRepBall_congruence_approx (X : ℕ) {d : ZS3} (hd : d ≠ 0) (r : ZS3) :
    |(((qRepBall X).filter (fun z => d ∣ z - r)).card : ℝ) -
      (Real.log etaR / Real.sqrt 3) * ((X : ℝ) / (qnorm d : ℝ))| ≤
    80 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 20 := by
  have h1 := card_qPrimaryBall_congruence_approx_sharp X hd r
  have h2 := card_qRepNegBall_congruence_approx_sharp X hd r
  have hcard : (((qRepBall X).filter (fun z => d ∣ z - r)).card : ℝ) =
      (((qPrimaryBall X).filter (fun z => d ∣ z - r)).card : ℝ) +
      (((qRepNegBall X).filter (fun z => d ∣ z - r)).card : ℝ) := by
    rw [qRepBall_eq_union', Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (disjoint_qPrimaryBall_qRepNegBall X)), Nat.cast_add]
  rw [hcard]
  have hrew : (((qPrimaryBall X).filter (fun z => d ∣ z - r)).card : ℝ) +
      (((qRepNegBall X).filter (fun z => d ∣ z - r)).card : ℝ) -
      (Real.log etaR / Real.sqrt 3) * ((X : ℝ) / (qnorm d : ℝ)) =
      ((((qPrimaryBall X).filter (fun z => d ∣ z - r)).card : ℝ) -
        (Real.log etaR / (2 * Real.sqrt 3)) * ((X : ℝ) / (qnorm d : ℝ))) +
      ((((qRepNegBall X).filter (fun z => d ∣ z - r)).card : ℝ) -
        (Real.log etaR / (2 * Real.sqrt 3)) * ((X : ℝ) / (qnorm d : ℝ))) := by
    ring
  rw [hrew]
  exact (abs_add_le _ _).trans (by linarith)

/-- Specialization to `qPrimaryBall X` with modulus `d = 1`. -/
theorem card_qPrimaryBall_approx (X : ℕ) :
    |((qPrimaryBall X).card : ℝ) - (Real.log etaR / (2 * Real.sqrt 3)) * (X : ℝ)| ≤
    80 * Real.sqrt (X : ℝ) + 20 := by
  have h := card_qPrimaryBall_congruence_approx X (d := 1) one_ne_zero 0
  have hfilt : (qPrimaryBall X).filter (fun z => (1 : ZS3) ∣ z - 0) = qPrimaryBall X := by
    ext z; simp
  rw [hfilt, qnorm_one] at h
  simpa using h

/-- Specialization to `qRepNegBall X` with modulus `d = 1`. -/
theorem card_qRepNegBall_approx (X : ℕ) :
    |((qRepNegBall X).card : ℝ) - (Real.log etaR / (2 * Real.sqrt 3)) * (X : ℝ)| ≤
    80 * Real.sqrt (X : ℝ) + 20 := by
  have h := card_qRepNegBall_congruence_approx X (d := 1) one_ne_zero 0
  have hfilt : (qRepNegBall X).filter (fun z => (1 : ZS3) ∣ z - 0) = qRepNegBall X := by
    ext z; simp
  rw [hfilt, qnorm_one] at h
  simpa using h

/-- Specialization to `qRepBall X` with modulus `d = 1`. -/
theorem card_qRepBall_approx (X : ℕ) :
    |((qRepBall X).card : ℝ) - (Real.log etaR / Real.sqrt 3) * (X : ℝ)| ≤
    80 * Real.sqrt (X : ℝ) + 20 := by
  have h := card_qRepBall_congruence_approx X (d := 1) one_ne_zero 0
  have hfilt : (qRepBall X).filter (fun z => (1 : ZS3) ∣ z - 0) = qRepBall X := by
    ext z; simp
  rw [hfilt, qnorm_one] at h
  simpa using h

lemma log_etaR_lt_three : Real.log etaR < 3 := by
  have h := Real.log_le_sub_one_of_pos etaR_pos
  linarith [etaR_lt_four]

private lemma sqrt_natCast_le_self {X : ℕ} (hX : 1 ≤ X) : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have : Real.sqrt (X : ℝ) ^ 2 ≤ (X : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by linarith)]; nlinarith
  nlinarith [Real.sqrt_nonneg (X : ℝ)]

private lemma half_coef_le_one : Real.log etaR / (2 * Real.sqrt 3) ≤ 1 := by
  rw [div_le_one (by linarith [sqrt3_pos])]; linarith [sqrt3_gt, log_etaR_lt_three]

/-- Linear upper bound on `(qPrimaryBall X).card`. -/
lemma card_qPrimaryBall_le_linear {X : ℕ} (hX : 1 ≤ X) :
    ((qPrimaryBall X).card : ℝ) ≤ 120 * (X : ℝ) := by
  have h := (abs_le.mp (card_qPrimaryBall_approx X)).2
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hsr := sqrt_natCast_le_self hX
  have hcoef := half_coef_le_one
  nlinarith

/-- Linear upper bound on `(qRepNegBall X).card`. -/
lemma card_qRepNegBall_le_linear {X : ℕ} (hX : 1 ≤ X) :
    ((qRepNegBall X).card : ℝ) ≤ 120 * (X : ℝ) := by
  have h := (abs_le.mp (card_qRepNegBall_approx X)).2
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hsr := sqrt_natCast_le_self hX
  have hcoef := half_coef_le_one
  nlinarith

/-- Linear upper bound on `(qRepBall X).card`. -/
lemma card_qRepBall_le_linear {X : ℕ} (hX : 1 ≤ X) :
    ((qRepBall X).card : ℝ) ≤ 240 * (X : ℝ) := by
  have h1 := card_qPrimaryBall_le_linear hX
  have h2 := card_qRepNegBall_le_linear hX
  have hc : ((qRepBall X).card : ℝ) =
      ((qPrimaryBall X).card : ℝ) + ((qRepNegBall X).card : ℝ) := by
    rw [qRepBall_eq_union', Finset.card_union_of_disjoint
      (disjoint_qPrimaryBall_qRepNegBall X), Nat.cast_add]
  linarith

end

end ZS3Mitsui
