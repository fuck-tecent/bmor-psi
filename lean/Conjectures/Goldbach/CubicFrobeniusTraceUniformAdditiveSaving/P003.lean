import Mathlib
import Conjectures.Goldbach.CubicFrobeniusTraceUniformAdditiveSaving.P002

/- Ported and adapted to 4.36.0 from OpenAI Math and contributors. Apache 2.0.
   GaussSum.CubicNormalization
   GaussSum.SexticNormalization
   GaussSum.LocalProductAssembly
   GaussSum.RamifiedTracePhase
-/

namespace OAI

noncomputable section

open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical

namespace ActualEisensteinCubic

section

open EisensteinEmbedding ConcreteTraceCRT PrimitiveTrace

theorem cubicGauss_normalized_cube_breveE
    (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (p : O) (hP : P = Ideal.span {p})
    (hp : p ≠ 0) (hprimary : lambda ^ 2 ∣ p - 1) :
    (gaussSum ((cubicChar P hgood).ringHomComp eisEmbedding)
      (hP.symm ▸ eisTraceModChar ShortDraftTrace.breveE
        ConcreteBreveE.breveE_period_coordinates p hp) /
      (‖eisEmbedding p‖ : ℂ)) ^ 3 =
      -(eisEmbedding p) / (‖eisEmbedding p‖ : ℂ) := by
  subst P
  exact cubicGauss_normalized_cube_eis (Ideal.span {p}) hgood p rfl hprimary
    (eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates p hp)
    (eisTraceModChar_breveE_primitive (Ideal.span {p}) p rfl hp)

end

open EisensteinEmbedding ConcreteTraceCRT

noncomputable def breveGamma2 (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (p : O) (hP : P = Ideal.span {p})
    (hp : p ≠ 0) : ℂ :=
  gaussSum (canonicalSextic P hgood ^ 2)
    (hP.symm ▸ eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates p hp) /
      (‖eisEmbedding p‖ : ℂ)

theorem canonicalSextic_pow_two (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) :
    canonicalSextic P hgood ^ 2 =
      (cubicChar P hgood).ringHomComp eisEmbedding := by
  change ((sexticChar P hgood).ringHomComp eisEmbedding) ^ 2 = _
  rw [MulChar.ringHomComp_pow, (sexticChar_powers P hgood).1]

theorem breveGamma2_cube (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (p : O) (hP : P = Ideal.span {p})
    (hp : p ≠ 0) (hprimary : lambda ^ 2 ∣ p - 1) :
    (breveGamma2 P hgood p hP hp) ^ 3 =
      -(eisEmbedding p) / (‖eisEmbedding p‖ : ℂ) := by
  unfold breveGamma2
  rw [canonicalSextic_pow_two]
  exact cubicGauss_normalized_cube_breveE P hgood p hP hp hprimary

end ActualEisensteinCubic

namespace ShortDraftLocal

open AddChar MulChar

theorem general_inversion_gauss {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (j : ℕ) (a : F) :
    (∑ h : Fˣ, (((χ ^ j)⁻¹ * (χ⁻¹) ^ 2) h) *
      ψ (a * ((h⁻¹ : Fˣ) : F))) =
      gaussSum (χ ^ (j + 2)) (ψ.mulShift a) := by
  classical
  calc
    (∑ h : Fˣ, (((χ ^ j)⁻¹ * (χ⁻¹) ^ 2) h) *
      ψ (a * ((h⁻¹ : Fˣ) : F))) =
        ∑ y : Fˣ, (((χ ^ j)⁻¹ * (χ⁻¹) ^ 2) (y⁻¹)) *
          ψ (a * (y : F)) := by
            apply Fintype.sum_equiv (Equiv.inv Fˣ)
            intro y
            simp
    _ = ∑ y : Fˣ, (χ ^ (j + 2)) y * ψ (a * (y : F)) := by
      congr 1
      funext y
      congr 1
      have hchar : (((χ ^ j)⁻¹ * (χ⁻¹) ^ 2)⁻¹) = χ ^ (j + 2) := by group
      rw [← hchar, MulChar.inv_apply']
    _ = gaussSum (χ ^ (j + 2)) (ψ.mulShift a) := by
      rw [gaussSum_eq_units_sum]
      simp only [AddChar.mulShift_apply]

theorem sextic_fourier_theta_row_general
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (j : ℕ)
    (hχj : χ ^ j ≠ 1) (hχj2 : χ ^ (j + 2) ≠ 1)
    (σ : Fˣ) (ε x : F) :
    (Fintype.card F : ℂ)⁻¹ *
      (∑ h : Fˣ,
        (∑ t : F, (χ ^ j) t * ψ (-(h * t))) *
          (((χ⁻¹) ^ 2) (σ * h)) *
          ψ ((ε * x) * ((h⁻¹ : Fˣ) : F))) =
      ((χ⁻¹) ^ 2) σ *
      ((Fintype.card F : ℂ)⁻¹ *
        gaussSum (χ ^ j) (ψ.mulShift (-1)) *
        gaussSum (χ ^ (j + 2)) ψ * (χ ^ (j + 2))⁻¹ ε) *
      (χ ^ (j + 2))⁻¹ x := by
  classical
  have hsum :
      (∑ h : Fˣ,
        (∑ t : F, (χ ^ j) t * ψ (-(h * t))) *
          (((χ⁻¹) ^ 2) (σ * h)) *
          ψ ((ε * x) * ((h⁻¹ : Fˣ) : F))) =
      ((χ⁻¹) ^ 2) σ * gaussSum (χ ^ j) (ψ.mulShift (-1)) *
        (∑ h : Fˣ,
          (((χ ^ j)⁻¹ * (χ⁻¹) ^ 2) h) *
            ψ ((ε * x) * ((h⁻¹ : Fˣ) : F))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    rw [nontrivial_fourier_coefficient (χ ^ j) ψ hχj h, map_mul]
    simp only [MulChar.mul_apply]
    ring
  rw [hsum, general_inversion_gauss χ ψ j (ε * x),
    gaussSum_mulShift_any (χ ^ (j + 2)) ψ hχj2 (ε * x), map_mul]
  ring

end ShortDraftLocal

namespace ActualEisensteinCubic

section

open AddChar MulChar

theorem canonical_A5_nonexceptional (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (hchar : ringChar (O ⧸ P) ≠ 2)
    (ψ : AddChar (O ⧸ P) ℂ) (j : ℕ)
    (hj0 : j ≠ 0) (hj6 : j < 6) (hj4 : j ≠ 4)
    (σ : (O ⧸ P)ˣ) (ε x : O ⧸ P) :
    let χ := canonicalSextic P hgood
    (Nat.card (O ⧸ P) : ℂ)⁻¹ *
      (∑ h : (O ⧸ P)ˣ,
        (∑ t : O ⧸ P, (χ ^ j) t * ψ (-(h * t))) *
          (((χ⁻¹) ^ 2) (σ * h)) *
          ψ ((ε * x) * ((h⁻¹ : (O ⧸ P)ˣ) : O ⧸ P))) =
      ((χ⁻¹) ^ 2) σ *
      ((Nat.card (O ⧸ P) : ℂ)⁻¹ *
        gaussSum (χ ^ j) (ψ.mulShift (-1)) *
        gaussSum (χ ^ (j + 2)) ψ * (χ ^ (j + 2))⁻¹ ε) *
      (χ ^ (j + 2))⁻¹ x := by
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  let : Fintype (O ⧸ P) := Fintype.ofFinite _
  let χ := canonicalSextic P hgood
  have hχj : χ ^ j ≠ 1 :=
    canonicalSextic_pow_ne_one P hgood hchar hj0 hj6
  have hχj2 : χ ^ (j + 2) ≠ 1 := by
    have hcases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact canonicalSextic_pow_ne_one P hgood hchar
        (by decide : (3:ℕ) ≠ 0) (by decide : (3:ℕ) < 6)
    · exact canonicalSextic_pow_ne_one P hgood hchar
        (by decide : (4:ℕ) ≠ 0) (by decide : (4:ℕ) < 6)
    · exact canonicalSextic_pow_ne_one P hgood hchar
        (by decide : (5:ℕ) ≠ 0) (by decide : (5:ℕ) < 6)
    · have hχ1 : χ ≠ 1 := by
        simpa only [pow_one, χ] using canonicalSextic_pow_ne_one P hgood hchar
          (by decide : (1:ℕ) ≠ 0) (by decide : (1:ℕ) < 6)
      have hχ7 : χ ^ (5 + 2) = χ := by
        calc
          χ ^ (5 + 2) = χ ^ (6 + 1) := by congr 1
          _ = χ ^ 6 * χ := by rw [pow_add, pow_one]
          _ = χ := by rw [canonicalSextic_pow_six P hgood, one_mul]
      rw [hχ7]
      exact hχ1
  dsimp
  rw [Nat.card_eq_fintype_card]
  exact ShortDraftLocal.sextic_fourier_theta_row_general χ ψ j hχj hχj2 σ ε x

end

open ConcreteTraceCRT PrimitiveTrace

theorem canonical_A5_jone_breveE (p : O) (hp : p ≠ 0)
    [(Ideal.span {p}).IsMaximal]
    (hgood : lambda ∉ Ideal.span {p})
    (hchar : ringChar (O ⧸ Ideal.span {p}) ≠ 2)
    (σ : (O ⧸ Ideal.span {p})ˣ) (ε x : O ⧸ Ideal.span {p}) :
    let P := Ideal.span {p}
    let χ := canonicalSextic P hgood
    let ψ := eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates p hp
    (Nat.card (O ⧸ P) : ℂ)⁻¹ *
      (∑ h : (O ⧸ P)ˣ,
        (∑ t : O ⧸ P, χ t * ψ (-(h * t))) *
        (((χ⁻¹) ^ 2) (σ * h)) *
        ψ ((ε * x) * ((h⁻¹ : (O ⧸ P)ˣ) : O ⧸ P))) =
      ((χ⁻¹) ^ 2) σ *
      ((Nat.card (O ⧸ P) : ℂ)⁻¹ *
        gaussSum χ (ψ.mulShift (-1)) * gaussSum (χ ^ 3) ψ * (χ ^ 3) ε) *
      (χ ^ 3) x := by
  exact canonical_A5_jone (Ideal.span {p}) hgood hchar
    (eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates p hp) σ ε x

theorem canonical_A5_jfour_breveE (p : O) (hp : p ≠ 0)
    [(Ideal.span {p}).IsMaximal]
    (hgood : lambda ∉ Ideal.span {p})
    (hchar : ringChar (O ⧸ Ideal.span {p}) ≠ 2)
    (σ : (O ⧸ Ideal.span {p})ˣ) (ε x : O ⧸ Ideal.span {p}) :
    let P := Ideal.span {p}
    let χ := canonicalSextic P hgood
    let ψ := eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates p hp
    (Nat.card (O ⧸ P) : ℂ)⁻¹ *
      (∑ h : (O ⧸ P)ˣ,
        (∑ t : O ⧸ P, (χ ^ 4) t * ψ (-(h * t))) *
        (((χ⁻¹) ^ 2) (σ * h)) *
        ψ ((ε * x) * ((h⁻¹ : (O ⧸ P)ˣ) : O ⧸ P))) =
      (((χ⁻¹) ^ 2) σ) *
      ((Nat.card (O ⧸ P) : ℂ)⁻¹ *
        gaussSum (χ ^ 4) (ψ.mulShift (-1)) *
        (if ε * x = 0 then (Fintype.card (O ⧸ P)ˣ : ℂ) else -1)) := by
  exact canonical_A5_jfour (Ideal.span {p}) hgood hchar
    (eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates p hp)
    (eisTraceModChar_breveE_ne_one (Ideal.span {p}) p rfl hp) σ ε x

theorem canonical_A5_jzero_active_breveE (p : O) (hp : p ≠ 0)
    [(Ideal.span {p}).IsMaximal]
    (hgood : lambda ∉ Ideal.span {p})
    (hchar : ringChar (O ⧸ Ideal.span {p}) ≠ 2)
    (σ : (O ⧸ Ideal.span {p})ˣ) (ε x : O ⧸ Ideal.span {p}) :
    let P := Ideal.span {p}
    let χ := canonicalSextic P hgood
    let ψ := eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates p hp
    (Nat.card (O ⧸ P) : ℂ)⁻¹ *
      (∑ h : (O ⧸ P)ˣ,
        (∑ t : O ⧸ P, (χ ^ 0) t * ψ (-(h * t))) *
        (((χ⁻¹) ^ 2) (σ * h)) *
        ψ ((ε * x) * ((h⁻¹ : (O ⧸ P)ˣ) : O ⧸ P))) =
      -(((χ⁻¹) ^ 2) σ) *
      ((Nat.card (O ⧸ P) : ℂ)⁻¹ *
        ((χ ^ 2)⁻¹ ε * gaussSum (χ ^ 2) ψ * (χ ^ 2)⁻¹ x)) := by
  exact canonical_A5_jzero_active (Ideal.span {p}) hgood hchar
    (eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates p hp)
    (eisTraceModChar_breveE_ne_one (Ideal.span {p}) p rfl hp) σ ε x

end ActualEisensteinCubic

namespace AnalyticBridge

theorem first_poisson_local_ratio_bound
    (c E A1 A2 s J2 J B : ℝ)
    (_hc : 0 ≤ c) (_hE : 0 ≤ E)
    (_hA1 : 0 < A1) (_hA2 : 0 < A2)
    (hs : 0 ≤ s) (hJ2 : 1 ≤ J2) (_hB : 0 ≤ B)
    (hJ : J = s * J2) (hJpos : 0 < J)
    (hJdyad : J ≤ B ^ 2)
    (hlocal : c * E / (A1 * A2) = s / J2 ^ 2) :
    c * E / (A1 * A2) ≤ B ^ 4 / J := by
  have hJ2sq : 1 ≤ J2 ^ 2 := by nlinarith
  have hsJ : s ≤ J := by rw [hJ]; nlinarith
  have hratio : s / J2 ^ 2 ≤ s :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hJself : J ≤ B ^ 4 / J :=
    (le_div_iff₀ hJpos).mpr (by nlinarith [sq_nonneg (B ^ 2 - J)])
  rw [hlocal]
  exact hratio.trans (hsJ.trans hJself)

theorem first_poisson_y_ball
    (L B F K A1 A2 C d c E J h y Y : ℝ)
    (_hL : 0 ≤ L) (_hB : 0 ≤ B) (_hF : 0 ≤ F)
    (hK : 0 < K) (hA1 : 0 < A1) (hA2 : 0 < A2)
    (hC : 0 < C) (hd : 0 ≤ d) (_hc : 0 ≤ c)
    (hE : 0 ≤ E) (hJ : 0 < J) (_hh : 0 ≤ h)
    (hfrequency : h ≤ L ^ 2 * c * d / (K * A1 * A2 * C ^ 2))
    (hy : y ≤ h * F ^ 2 * E)
    (hratio : c * E / (A1 * A2) ≤ B ^ 4 / J)
    (hY : Y = L ^ 2 * B ^ 4 * F ^ 2 * d / (K * C ^ 2 * J)) :
    y ≤ Y := by
  have hfactor : 0 ≤ F ^ 2 * E := by positivity
  calc
    y ≤ h * F ^ 2 * E := hy
    _ ≤ (L ^ 2 * c * d / (K * A1 * A2 * C ^ 2)) * F ^ 2 * E :=
      by convert mul_le_mul_of_nonneg_right hfrequency hfactor using 1 <;> ring
    _ = (L ^ 2 * d * F ^ 2 / (K * C ^ 2)) * (c * E / (A1 * A2)) := by
      field_simp
    _ ≤ (L ^ 2 * d * F ^ 2 / (K * C ^ 2)) * (B ^ 4 / J) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = Y := by rw [hY]; field_simp

theorem restrict_positive_side_to_weight_support
    {Ω : Type*} (S : Finset Ω) (w : Ω → ℂ) (U : Ω → ℂ) :
    (∑ ω ∈ S with w ω ≠ 0, ‖w ω‖ * ‖U ω‖ ^ 2) =
      (∑ ω ∈ S, ‖w ω‖ * ‖U ω‖ ^ 2) := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ω hω
  by_cases hw : w ω = 0 <;> simp [hw]

theorem weighted_cauchy_ball_enlargement
    {Ω Λ : Type*} [DecidableEq Λ]
    (S : Finset Ω) (T : Finset Λ) (label : Ω → Λ)
    (w : Ω → ℂ) (A B : Λ → ℂ)
    (M₁ M₂ : ℝ) (hM₁ : 0 ≤ M₁)
    (hsupport : ∀ ω ∈ S, w ω ≠ 0 → label ω ∈ T)
    (hfiber : ∀ a ∈ T,
      (∑ ω ∈ S with label ω = a, ‖w ω‖) ≤ M₁)
    (hfiber₂ : ∀ a ∈ T,
      (∑ ω ∈ S with label ω = a, ‖w ω‖) ≤ M₂) :
    ‖∑ ω ∈ S, w ω * A (label ω) * star (B (label ω))‖ ^ 2 ≤
      (M₁ * ∑ a ∈ T, ‖A a‖ ^ 2) *
        (M₂ * ∑ a ∈ T, ‖B a‖ ^ 2) := by
  classical
  let S' : Finset Ω := S.filter (fun ω => w ω ≠ 0)
  have hmap : ∀ ω ∈ S', label ω ∈ T := by
    intro ω hω
    exact hsupport ω (Finset.mem_filter.mp hω).1 (Finset.mem_filter.mp hω).2
  have hsum :
      (∑ ω ∈ S', w ω * A (label ω) * star (B (label ω))) =
      (∑ ω ∈ S, w ω * A (label ω) * star (B (label ω))) := by
    dsimp [S']
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ω hω
    by_cases hw : w ω = 0 <;> simp [hw]
  have hfiber' : ∀ a ∈ T,
      (∑ ω ∈ S' with label ω = a, ‖w ω‖) ≤ M₁ := by
    intro a ha
    have heq : (∑ ω ∈ S' with label ω = a, ‖w ω‖) =
        (∑ ω ∈ S with label ω = a, ‖w ω‖) := by
      dsimp [S']
      simp only [Finset.filter_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ω hω
      by_cases hl : label ω = a <;> by_cases hw : w ω = 0 <;> simp [hl, hw]
    rw [heq]
    exact hfiber a ha
  have hfiber₂' : ∀ a ∈ T,
      (∑ ω ∈ S' with label ω = a, ‖w ω‖) ≤ M₂ := by
    intro a ha
    have heq : (∑ ω ∈ S' with label ω = a, ‖w ω‖) =
        (∑ ω ∈ S with label ω = a, ‖w ω‖) := by
      dsimp [S']
      simp only [Finset.filter_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ω hω
      by_cases hl : label ω = a <;> by_cases hw : w ω = 0 <;> simp [hl, hw]
    rw [heq]
    exact hfiber₂ a ha
  rw [← hsum]
  exact reassembled_bilinear_bound S' T T label label w A B M₁ M₂
    hM₁ hmap hmap hfiber' hfiber₂'

theorem weighted_fourier_minkowski
    {Ω : Type*} (S : Finset Ω)
    (b : ℝ → ℂ) (φ : Ω → ℝ → ℂ) (J : ℕ) (H : ℝ)
    (_hH : 0 ≤ H)
    (hint : ∀ ω ∈ S,
      Integrable (fun t : ℝ => b t * φ ω t) volume)
    (hweight : Integrable
      (fun t : ℝ => (1 + ‖t‖) ^ J * ‖b t‖) volume)
    (hφ : ∀ t : ℝ,
      ‖∑ ω ∈ S, φ ω t‖ ≤ H * (1 + ‖t‖) ^ J) :
    ‖∑ ω ∈ S, ∫ t : ℝ, b t * φ ω t‖ ≤
      H * ∫ t : ℝ, (1 + ‖t‖) ^ J * ‖b t‖ := by
  have hR : Integrable
      (fun t : ℝ => H * ((1 + ‖t‖) ^ J * ‖b t‖)) volume :=
    hweight.const_mul H
  calc
    ‖∑ ω ∈ S, ∫ t : ℝ, b t * φ ω t‖ =
        ‖∫ t : ℝ, ∑ ω ∈ S, b t * φ ω t‖ := by
      rw [integral_finsetSum S hint]
    _ ≤ ∫ t : ℝ, ‖∑ ω ∈ S, b t * φ ω t‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, H * ((1 + ‖t‖) ^ J * ‖b t‖) := by
      apply integral_mono_of_nonneg
        (Filter.Eventually.of_forall (by intro t; positivity))
        hR
      filter_upwards [] with t
      rw [← Finset.mul_sum, norm_mul]
      calc
        ‖b t‖ * ‖∑ ω ∈ S, φ ω t‖ ≤
            ‖b t‖ * (H * (1 + ‖t‖) ^ J) :=
          mul_le_mul_of_nonneg_left (hφ t) (norm_nonneg _)
        _ = H * ((1 + ‖t‖) ^ J * ‖b t‖) := by ring
    _ = H * ∫ t : ℝ, (1 + ‖t‖) ^ J * ‖b t‖ := by
      rw [integral_const_mul]

theorem weighted_fourier_minkowski_with_decay
    {Ω : Type*} (S : Finset Ω)
    (b : ℝ → ℂ) (φ : Ω → ℝ → ℂ)
    (A J : ℕ) (R H C : ℝ)
    (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hint : ∀ ω ∈ S,
      Integrable (fun t : ℝ => b t * φ ω t) volume)
    (hweight : Integrable
      (fun t : ℝ => (1 + ‖t‖) ^ J * ‖b t‖) volume)
    (hφ : ∀ t : ℝ,
      ‖∑ ω ∈ S, φ ω t‖ ≤ H * (1 + ‖t‖) ^ J)
    (hcoeff : (1 + R) ^ A *
      (∫ t : ℝ, (1 + ‖t‖) ^ J * ‖b t‖) ≤ C) :
    (1 + R) ^ A *
      ‖∑ ω ∈ S, ∫ t : ℝ, b t * φ ω t‖ ≤ H * C := by
  have hM := weighted_fourier_minkowski S b φ J H hH hint hweight hφ
  calc
    (1 + R) ^ A *
      ‖∑ ω ∈ S, ∫ t : ℝ, b t * φ ω t‖ ≤
        (1 + R) ^ A *
          (H * ∫ t : ℝ, (1 + ‖t‖) ^ J * ‖b t‖) :=
      mul_le_mul_of_nonneg_left hM (by positivity)
    _ = H * ((1 + R) ^ A *
      ∫ t : ℝ, (1 + ‖t‖) ^ J * ‖b t‖) := by ring
    _ ≤ H * C := mul_le_mul_of_nonneg_left hcoeff hH

theorem schwartz_fourier_one_plus_integrable
    (g : 𝓢(ℝ, ℂ)) (J : ℕ) :
    Integrable (fun t : ℝ =>
      (1 + ‖t‖) ^ J * ‖(𝓕 g) t‖) volume := by
  let b := 𝓕 g
  have hI0 : Integrable (fun t : ℝ => ‖b t‖) volume := by
    simpa [b] using b.integrable_pow_mul volume 0
  have hIJ : Integrable
      (fun t : ℝ => ‖t‖ ^ J * ‖b t‖) volume :=
    b.integrable_pow_mul volume J
  have hR : Integrable
      (fun t : ℝ => (2 : ℝ) ^ J *
        (‖b t‖ + ‖t‖ ^ J * ‖b t‖)) volume :=
    (hI0.add hIJ).const_mul _
  have hpoint (t : ℝ) :
      (1 + ‖t‖) ^ J * ‖b t‖ ≤
        (2 : ℝ) ^ J * (‖b t‖ + ‖t‖ ^ J * ‖b t‖) := by
    have hp := add_pow_le (show (0 : ℝ) ≤ 1 by norm_num)
      (norm_nonneg t) J
    have htwo : (2 : ℝ) ^ (J - 1) ≤ (2 : ℝ) ^ J :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le J 1)
    calc
      (1 + ‖t‖) ^ J * ‖b t‖ ≤
          (2 : ℝ) ^ (J - 1) * (1 ^ J + ‖t‖ ^ J) * ‖b t‖ :=
        mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      _ ≤ (2 : ℝ) ^ J * (1 ^ J + ‖t‖ ^ J) * ‖b t‖ := by
        gcongr
      _ = (2 : ℝ) ^ J * (‖b t‖ + ‖t‖ ^ J * ‖b t‖) := by
        simp; ring
  have hcont : Continuous
      (fun t : ℝ => (1 + ‖t‖) ^ J * ‖b t‖) := by
    fun_prop
  exact hR.mono_nonneg hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall (by intro t; positivity))
    (Filter.Eventually.of_forall hpoint)

end AnalyticBridge

namespace JacobiQuadratic

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private def affineDouble (hchar : ringChar F ≠ 2) : F ≃ F where
  toFun x := 2 * x - 1
  invFun t := (t + 1) / 2
  left_inv := by
    intro x
    have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
    field_simp
    ring
  right_inv := by
    intro t
    have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
    field_simp
    ring

private def oneSub : F ≃ F where
  toFun y := 1 - y
  invFun y := 1 - y
  left_inv := by intro y; ring
  right_inv := by intro y; ring

private theorem square_fiber (χ : MulChar F ℂ)
    (hchar : ringChar F ≠ 2) :
    (∑ t : F, χ (1 - t ^ 2)) =
      ∑ y : F, ((quadraticChar F y : ℂ) + 1) * χ (1 - y) := by
  classical
  have hfiber : (∑ t : F, χ (1 - t ^ 2)) =
      ∑ y : F, (#{t : F | t ^ 2 = y}.toFinset : ℂ) * χ (1 - y) := by
    rw [← Finset.sum_fiberwise (s := Finset.univ)
      (g := fun t : F => t ^ 2) (f := fun t : F => χ (1 - t ^ 2))]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_congr rfl (fun t ht => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rw [ht])]
    simp
  rw [hfiber]
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  exact_mod_cast quadraticChar_card_sqrts hchar y

theorem jacobi_quadratic (χ : MulChar F ℂ)
    (hchar : ringChar F ≠ 2) (hχ : χ ≠ 1) :
    jacobiSum χ ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) =
      χ (4 : F) * jacobiSum χ χ := by
  classical
  let q : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hsum0 : (∑ y : F, χ (1 - y)) = 0 := by
    have ht := (Equiv.sum_comp (oneSub (F := F)) χ)
    change (∑ y : F, χ ((oneSub (F := F)) y)) = 0
    exact ht.trans (MulChar.sum_eq_zero_of_ne_one hχ)
  have hfiber := square_fiber χ hchar
  have hsq : (∑ t : F, χ (1 - t ^ 2)) = jacobiSum χ q := by
    rw [hfiber]
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    simp only [one_mul, hsum0, add_zero]
    exact jacobiSum_comm q χ
  have hchange : (∑ t : F, χ (1 - t ^ 2)) =
      ∑ x : F, χ (4 * x * (1 - x)) := by
    have ht := Equiv.sum_comp (affineDouble (F := F) hchar)
      (fun t : F => χ (1 - t ^ 2))
    convert ht.symm using 1
    · apply Finset.sum_congr rfl
      intro x _
      congr 1
      change 4 * x * (1 - x) = 1 - (2 * x - 1) ^ 2
      ring
  calc
    jacobiSum χ q = ∑ x : F, χ (4 * x * (1 - x)) := hsq.symm.trans hchange
    _ = χ (4 : F) * jacobiSum χ χ := by
      rw [jacobiSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      simp only [ map_mul]
      ring

theorem gauss_sextic_relation (χ : MulChar F ℂ) (ψ : AddChar F ℂ)
    (hchar : ringChar F ≠ 2) (hψ : ψ.IsPrimitive)
    (hχ1 : χ ≠ 1) (hχ2 : χ ^ 2 ≠ 1) (hχ4 : χ ^ 4 ≠ 1)
    (hχ3 : χ ^ 3 = (quadraticChar F).ringHomComp (Int.castRingHom ℂ))
    (hχ6 : χ ^ 6 = 1) :
    χ (4 : F) * gaussSum χ ψ * (Fintype.card F : ℂ) =
      gaussSum (χ ^ 3) ψ * gaussSum (χ ^ 2) ψ ^ 2 := by

  let g1 := gaussSum χ ψ
  let g2 := gaussSum (χ ^ 2) ψ
  let g3 := gaussSum (χ ^ 3) ψ
  let g4 := gaussSum (χ ^ 4) ψ
  let J11 := jacobiSum χ χ
  let J13 := jacobiSum χ (χ ^ 3)
  have hprod2 : χ * χ = χ ^ 2 := (pow_two χ).symm
  have hprod4 : χ * χ ^ 3 = χ ^ 4 := by group
  have hJ12 : g2 * J11 = g1 * g1 := by
    have h := jacobiSum_mul_nontrivial (by rw [hprod2]; exact hχ2) ψ
      (χ := χ) (φ := χ)
    rw [hprod2] at h
    exact h
  have hJ13 : g4 * J13 = g1 * g3 := by
    have h := jacobiSum_mul_nontrivial (by rw [hprod4]; exact hχ4) ψ
      (χ := χ) (φ := χ ^ 3)
    rw [hprod4] at h
    exact h
  have hJquad : J13 = χ (4 : F) * J11 := by
    simpa only [J13, J11, hχ3] using jacobi_quadratic χ hchar hχ1
  have hg1ne : g1 ≠ 0 := by
    apply gaussSum_ne_zero_of_nontrivial
    · exact_mod_cast Fintype.card_pos.ne'
    · exact hχ1
    · exact hψ
  have h4inv : χ ^ 4 = (χ ^ 2)⁻¹ := by
    apply (inv_eq_of_mul_eq_one_right ?_).symm
    calc
      χ ^ 2 * χ ^ 4 = χ ^ 6 := by group
      _ = 1 := hχ6
  have h4minus : (χ ^ 4) (-1 : F) = 1 := by
    rw [χ.pow_apply' (by decide : (4 : ℕ) ≠ 0), ← map_pow,
      show (-1 : F) ^ 4 = 1 by ring, map_one]
  have hG4inv : gaussSum (χ ^ 4) ψ⁻¹ = g4 := by
    have h := mul_gaussSum_inv_eq_gaussSum (χ ^ 4) ψ
    rw [h4minus, one_mul] at h
    exact h
  have hG24 : g2 * g4 = (Fintype.card F : ℂ) := by
    have h := gaussSum_mul_gaussSum_eq_card hχ2 hψ
    rw [← h4inv, hG4inv] at h
    exact h
  have hbasic : g1 * g3 * g2 = χ (4 : F) * g4 * g1 ^ 2 := by
    calc
      g1 * g3 * g2 = (g4 * J13) * g2 := by rw [hJ13]
      _ = χ (4 : F) * g4 * (g2 * J11) := by rw [hJquad]; ring
      _ = χ (4 : F) * g4 * g1 ^ 2 := by rw [hJ12]; ring
  have hbasic' : g3 * g2 = χ (4 : F) * g4 * g1 := by
    apply mul_left_cancel₀ hg1ne
    calc
      g1 * (g3 * g2) = g1 * g3 * g2 := by ring
      _ = χ (4 : F) * g4 * g1 ^ 2 := hbasic
      _ = g1 * (χ (4 : F) * g4 * g1) := by ring
  calc
    χ (4 : F) * g1 * (Fintype.card F : ℂ) =
        χ (4 : F) * g1 * (g2 * g4) := by rw [hG24]
    _ = (χ (4 : F) * g4 * g1) * g2 := by ring
    _ = g3 * g2 ^ 2 := by rw [← hbasic']; ring

theorem normalized_gauss_sextic_relation (χ : MulChar F ℂ) (ψ : AddChar F ℂ)
    (hchar : ringChar F ≠ 2) (hψ : ψ.IsPrimitive)
    (hχ1 : χ ≠ 1) (hχ2 : χ ^ 2 ≠ 1) (hχ4 : χ ^ 4 ≠ 1)
    (hχ3 : χ ^ 3 = (quadraticChar F).ringHomComp (Int.castRingHom ℂ))
    (hχ6 : χ ^ 6 = 1)
    (s : ℂ) (hs : s ^ 2 = (Fintype.card F : ℂ)) (hs0 : s ≠ 0) :
    χ (4 : F) * (gaussSum χ ψ / s) * (gaussSum (χ ^ 2) ψ / s) =
      (gaussSum (χ ^ 3) ψ / s) * (gaussSum (χ ^ 2) ψ / s) ^ 3 := by
  have hraw := gauss_sextic_relation χ ψ hchar hψ hχ1 hχ2 hχ4 hχ3 hχ6
  rw [← hs] at hraw
  field_simp
  linear_combination (gaussSum (χ ^ 2) ψ) * hraw

end JacobiQuadratic

end

end OAI

namespace OAI

noncomputable section

open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical

namespace ActualEisensteinCubic

section

open EisensteinEmbedding ConcreteTraceCRT PrimitiveTrace

noncomputable def breveGamma1 (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (p : O) (hP : P = Ideal.span {p})
    (hp : p ≠ 0) : ℂ :=
  gaussSum (canonicalSextic P hgood)
    (hP.symm ▸ eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates p hp) /
      (‖eisEmbedding p‖ : ℂ)

noncomputable def breveGamma3 (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (p : O) (hP : P = Ideal.span {p})
    (hp : p ≠ 0) : ℂ :=
  gaussSum (canonicalSextic P hgood ^ 3)
    (hP.symm ▸ eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates p hp) /
      (‖eisEmbedding p‖ : ℂ)

theorem canonicalSextic_pow_three_quadratic (P : Ideal O)
    [P.IsMaximal] (hgood : lambda ∉ P) :
    canonicalSextic P hgood ^ 3 =
      (quadraticChar (O ⧸ P)).ringHomComp (Int.castRingHom ℂ) := by
  change ((sexticChar P hgood).ringHomComp eisEmbedding) ^ 3 = _
  rw [MulChar.ringHomComp_pow, (sexticChar_powers P hgood).2.1]
  ext x
  change eisEmbedding ((quadraticChar (O ⧸ P) x : ℤ) : O) =
    ((quadraticChar (O ⧸ P) x : ℤ) : ℂ)
  simp

theorem breveGamma1_gamma2_relation (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (hchar : ringChar (O ⧸ P) ≠ 2)
    (p : O) (hP : P = Ideal.span {p}) (hp : p ≠ 0)
    (hprimary : lambda ^ 2 ∣ p - 1) :
    breveGamma1 P hgood p hP hp * breveGamma2 P hgood p hP hp =
      (canonicalSextic P hgood
        (Ideal.Quotient.mk P (4 : O)))⁻¹ *
      breveGamma3 P hgood p hP hp *
        (breveGamma2 P hgood p hP hp) ^ 3 := by
  subst P
  let χ := canonicalSextic (Ideal.span {p}) hgood
  let ψ := eisTraceModChar ShortDraftTrace.breveE
    ConcreteBreveE.breveE_period_coordinates p hp
  let s : ℂ := ‖eisEmbedding p‖
  have hψ : ψ.IsPrimitive :=
    eisTraceModChar_breveE_primitive (Ideal.span {p}) p rfl hp
  have hχ1 : χ ≠ 1 := by
    simpa only [pow_one] using
      (canonicalSextic_pow_ne_one (Ideal.span {p}) hgood hchar
        (by decide : (1 : ℕ) ≠ 0) (by decide : (1 : ℕ) < 6))
  have hχ2 : χ ^ 2 ≠ 1 := canonicalSextic_pow_ne_one (Ideal.span {p}) hgood hchar
    (by decide : (2 : ℕ) ≠ 0) (by decide : (2 : ℕ) < 6)
  have hχ4 : χ ^ 4 ≠ 1 := canonicalSextic_pow_ne_one (Ideal.span {p}) hgood hchar
    (by decide : (4 : ℕ) ≠ 0) (by decide : (4 : ℕ) < 6)
  have hχ3 : χ ^ 3 = (quadraticChar (O ⧸ Ideal.span {p})).ringHomComp
      (Int.castRingHom ℂ) := canonicalSextic_pow_three_quadratic (Ideal.span {p}) hgood
  have hχ6 : χ ^ 6 = 1 := canonicalSextic_pow_six (Ideal.span {p}) hgood
  have hs : s ^ 2 = (Fintype.card (O ⧸ Ideal.span {p}) : ℂ) := by
    have hnormO := primary_generator_mul_conj_eq_card
      (Ideal.span {p}) hgood p rfl hprimary
    have hnormC := congrArg eisEmbedding hnormO
    rw [map_mul, eisEmbedding_conjO, map_natCast] at hnormC
    simpa only [s, ← starRingEnd_apply, Complex.mul_conj',
      Nat.card_eq_fintype_card] using hnormC
  have hs0 : s ≠ 0 := by
    dsimp [s]
    exact_mod_cast (norm_ne_zero_iff.mpr (eisEmbedding_ne_zero hp))
  have hmul := JacobiQuadratic.normalized_gauss_sextic_relation
    χ ψ hchar hψ hχ1 hχ2 hχ4 hχ3 hχ6 s hs hs0
  have hfour : (4 : O ⧸ Ideal.span {p}) ≠ 0 := by
    have htwo : (2 : O ⧸ Ideal.span {p}) ≠ 0 := Ring.two_ne_zero hchar
    convert pow_ne_zero 2 htwo using 1 ; norm_num
  have hχfour : χ (4 : O ⧸ Ideal.span {p}) ≠ 0 :=
    χ.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr hfour)
  change χ 4 * breveGamma1 (Ideal.span {p}) hgood p rfl hp *
    breveGamma2 (Ideal.span {p}) hgood p rfl hp =
    breveGamma3 (Ideal.span {p}) hgood p rfl hp *
      breveGamma2 (Ideal.span {p}) hgood p rfl hp ^ 3 at hmul
  change breveGamma1 (Ideal.span {p}) hgood p rfl hp *
    breveGamma2 (Ideal.span {p}) hgood p rfl hp =
    (χ 4)⁻¹ * breveGamma3 (Ideal.span {p}) hgood p rfl hp *
      breveGamma2 (Ideal.span {p}) hgood p rfl hp ^ 3
  calc
    breveGamma1 (Ideal.span {p}) hgood p rfl hp *
        breveGamma2 (Ideal.span {p}) hgood p rfl hp =
      (χ 4)⁻¹ * (χ 4 * breveGamma1 (Ideal.span {p}) hgood p rfl hp *
        breveGamma2 (Ideal.span {p}) hgood p rfl hp) := by field_simp
    _ = (χ 4)⁻¹ * (breveGamma3 (Ideal.span {p}) hgood p rfl hp *
        breveGamma2 (Ideal.span {p}) hgood p rfl hp ^ 3) := by rw [hmul]
    _ = _ := by ring

end

section

open EisensteinEmbedding ConcreteTraceCRT IdealGaussCRT

private theorem breveE_period_O (x : O) :
    ShortDraftTrace.breveE (eisEmbedding x) = 1 := by
  obtain ⟨a, b, hx⟩ := exists_ab x
  rw [hx]
  change ShortDraftTrace.breveE
    (embedding omega3 omega3_sq (a + b * pb.gen : O)) = 1
  rw [embedding_apply_ab]
  change ShortDraftTrace.breveE
    ((a : ℂ) + (b : ℂ) * ShortDraftTrace.ω₃) = 1
  exact ShortDraftTrace.breveE_period_integer a b

private noncomputable def eisBreveModChar (p : O) (hp : p ≠ 0) :
    AddChar (O ⧸ Ideal.span {p}) ℂ :=
  traceModChar eisEmbedding ShortDraftTrace.breveE 1 p
    (eisEmbedding_ne_zero hp) one_ne_zero (by
      intro x
      simpa only [div_one] using breveE_period_O x)

theorem eisEmbedding_traceLambda :
    eisEmbedding traceLambda = eisLam := by
  have hgen : pb.gen = omega := by
    simpa only [pb, omega] using
      (IsCyclotomicExtension.zeta_spec 3 ℚ K).integralPowerBasis_gen
  change embedding omega3 omega3_sq (1 + 2 * omega : O) = 1 + 2 * omega3
  rw [← hgen]
  simp only [map_add, map_one, map_mul, map_ofNat, embedding_gen]

private theorem eisBreveModChar_eq_mulShift (p : O) (hp : p ≠ 0) :
    eisBreveModChar p hp =
      (eisTraceModChar ShortDraftTrace.breveE
        ConcreteBreveE.breveE_period_coordinates p hp).mulShift
        (Ideal.Quotient.mk (Ideal.span {p}) traceLambda) := by
  apply DFunLike.ext
  intro z
  refine Quotient.inductionOn' z ?_
  intro x
  change ShortDraftTrace.breveE (eisEmbedding x / (eisEmbedding p * 1)) =
    ShortDraftTrace.breveE
      (eisEmbedding (traceLambda * x) / (eisEmbedding p * eisLam))
  congr 1
  rw [map_mul, eisEmbedding_traceLambda]
  field_simp [eisEmbedding_ne_zero hp, eisLam_ne_zero]

end

section

open EisensteinEmbedding ConcreteTraceCRT PrimitiveTrace

noncomputable def breveLocalG (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (p : O) (hP : P = Ideal.span {p})
    (hp : p ≠ 0) : ℂ :=
  (canonicalSextic P hgood (Ideal.Quotient.mk P (4 : O)))⁻¹ *
    breveGamma3 P hgood p hP hp

theorem breveGamma1_gamma2_eq_neg_alpha_G (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (hchar : ringChar (O ⧸ P) ≠ 2)
    (p : O) (hP : P = Ideal.span {p}) (hp : p ≠ 0)
    (hprimary : lambda ^ 2 ∣ p - 1) :
    breveGamma1 P hgood p hP hp * breveGamma2 P hgood p hP hp =
      (-(eisEmbedding p) / (‖eisEmbedding p‖ : ℂ)) *
        breveLocalG P hgood p hP hp := by
  rw [breveGamma1_gamma2_relation P hgood hchar p hP hp hprimary,
    breveGamma2_cube P hgood p hP hp hprimary]
  unfold breveLocalG
  ring

end

open EisensteinEmbedding ConcreteTraceCRT ConcreteBreveE

noncomputable def breveGamma2Product
    (a b : O) (ha : a ≠ 0) (hb : b ≠ 0)
    [haMax : (Ideal.span {a}).IsMaximal]
    [hbMax : (Ideal.span {b}).IsMaximal]
    (hgooda : lambda ∉ Ideal.span {a})
    (hgoodb : lambda ∉ Ideal.span {b}) : ℂ := by
  letI : Finite (O ⧸ (Ideal.span {a}) * (Ideal.span {b})) :=
    finite_quotient_product ha hb
  letI : Fintype (O ⧸ (Ideal.span {a}) * (Ideal.span {b})) := Fintype.ofFinite _
  let χa := canonicalSextic (Ideal.span {a}) hgooda
  let χb := canonicalSextic (Ideal.span {b}) hgoodb
  exact (∑ x : O ⧸ (Ideal.span {a}) * (Ideal.span {b}),
    (χa ^ 2) (Ideal.Quotient.factor
      (Ideal.mul_le_left : (Ideal.span {a}) * (Ideal.span {b}) ≤ Ideal.span {a}) x) *
    (χb ^ 2) (Ideal.Quotient.factor
      (Ideal.mul_le_right : (Ideal.span {a}) * (Ideal.span {b}) ≤ Ideal.span {b}) x) *
    eisTraceProdChar ShortDraftTrace.breveE breveE_period_coordinates
      a b ha hb x) / (‖eisEmbedding (a * b)‖ : ℂ)

theorem breveGamma2Product_crt
    (a b : O) (ha : a ≠ 0) (hb : b ≠ 0)
    [haMax : (Ideal.span {a}).IsMaximal]
    [hbMax : (Ideal.span {b}).IsMaximal]
    (hgooda : lambda ∉ Ideal.span {a})
    (hgoodb : lambda ∉ Ideal.span {b})
    (hcop : IsCoprime (Ideal.span {a}) (Ideal.span {b})) :
    breveGamma2Product a b ha hb hgooda hgoodb =
      (canonicalSextic (Ideal.span {a}) hgooda
        (Ideal.Quotient.mk (Ideal.span {a}) b)) ^ 2 *
      (canonicalSextic (Ideal.span {b}) hgoodb
        (Ideal.Quotient.mk (Ideal.span {b}) a)) ^ 2 *
      breveGamma2 (Ideal.span {a}) hgooda a rfl ha *
      breveGamma2 (Ideal.span {b}) hgoodb b rfl hb := by
  let : Finite (O ⧸ (Ideal.span {a}) * (Ideal.span {b})) :=
    finite_quotient_product ha hb
  let : Fintype (O ⧸ (Ideal.span {a}) * (Ideal.span {b})) := Fintype.ofFinite _
  let : Finite (O ⧸ Ideal.span {a}) := finite_quotient_span ha
  let : Fintype (O ⧸ Ideal.span {a}) := Fintype.ofFinite _
  let : Finite (O ⧸ Ideal.span {b}) := finite_quotient_span hb
  let : Fintype (O ⧸ Ideal.span {b}) := Fintype.ofFinite _
  let χa := canonicalSextic (Ideal.span {a}) hgooda
  let χb := canonicalSextic (Ideal.span {b}) hgoodb
  have hsum := gauss_sum_breveE_actual_O a b ha hb hcop (χa ^ 2) (χb ^ 2)
  have hnorm : (‖eisEmbedding (a * b)‖ : ℂ) =
      (‖eisEmbedding a‖ : ℂ) * (‖eisEmbedding b‖ : ℂ) := by
    rw [map_mul, norm_mul]
    norm_cast
  change (∑ x : O ⧸ (Ideal.span {a}) * (Ideal.span {b}),
    (χa ^ 2) (Ideal.Quotient.factor
      (Ideal.mul_le_left : (Ideal.span {a}) * (Ideal.span {b}) ≤ Ideal.span {a}) x) *
    (χb ^ 2) (Ideal.Quotient.factor
      (Ideal.mul_le_right : (Ideal.span {a}) * (Ideal.span {b}) ≤ Ideal.span {b}) x) *
    eisTraceProdChar ShortDraftTrace.breveE breveE_period_coordinates a b ha hb x) /
      (‖eisEmbedding (a * b)‖ : ℂ) = _
  rw [hsum, hnorm]
  simp only [χa.pow_apply' (by decide : (2 : ℕ) ≠ 0),
    χb.pow_apply' (by decide : (2 : ℕ) ≠ 0)]
  unfold breveGamma2
  ring

end ActualEisensteinCubic

namespace ConcreteBreveE

open EisensteinEmbedding ConcreteTraceCRT

noncomputable def normalizedTraceGauss
    (a : O) (ha : a ≠ 0) (χ : MulChar (O ⧸ Ideal.span {a}) ℂ) : ℂ := by
  letI : Finite (O ⧸ Ideal.span {a}) := finite_quotient_span ha
  letI : Fintype (O ⧸ Ideal.span {a}) := Fintype.ofFinite _
  exact gaussSum χ (eisTraceModChar ShortDraftTrace.breveE
    breveE_period_coordinates a ha) / (‖eisEmbedding a‖ : ℂ)

noncomputable def normalizedTraceGaussProduct
    (a b : O) (ha : a ≠ 0) (hb : b ≠ 0)
    (χa : MulChar (O ⧸ Ideal.span {a}) ℂ)
    (χb : MulChar (O ⧸ Ideal.span {b}) ℂ) : ℂ := by
  letI : Finite (O ⧸ (Ideal.span {a}) * (Ideal.span {b})) :=
    finite_quotient_product ha hb
  letI : Fintype (O ⧸ (Ideal.span {a}) * (Ideal.span {b})) := Fintype.ofFinite _
  exact (∑ x : O ⧸ (Ideal.span {a}) * (Ideal.span {b}),
    χa (Ideal.Quotient.factor
      (Ideal.mul_le_left : (Ideal.span {a}) * (Ideal.span {b}) ≤ Ideal.span {a}) x) *
    χb (Ideal.Quotient.factor
      (Ideal.mul_le_right : (Ideal.span {a}) * (Ideal.span {b}) ≤ Ideal.span {b}) x) *
    eisTraceProdChar ShortDraftTrace.breveE breveE_period_coordinates
      a b ha hb x) / (‖eisEmbedding (a * b)‖ : ℂ)

theorem normalizedTraceGaussProduct_crt
    (a b : O) (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : IsCoprime (Ideal.span {a}) (Ideal.span {b}))
    (χa : MulChar (O ⧸ Ideal.span {a}) ℂ)
    (χb : MulChar (O ⧸ Ideal.span {b}) ℂ) :
    normalizedTraceGaussProduct a b ha hb χa χb =
      χa (Ideal.Quotient.mk (Ideal.span {a}) b) *
      χb (Ideal.Quotient.mk (Ideal.span {b}) a) *
      normalizedTraceGauss a ha χa * normalizedTraceGauss b hb χb := by
  let : Finite (O ⧸ (Ideal.span {a}) * (Ideal.span {b})) :=
    finite_quotient_product ha hb
  let : Fintype (O ⧸ (Ideal.span {a}) * (Ideal.span {b})) := Fintype.ofFinite _
  let : Finite (O ⧸ Ideal.span {a}) := finite_quotient_span ha
  let : Fintype (O ⧸ Ideal.span {a}) := Fintype.ofFinite _
  let : Finite (O ⧸ Ideal.span {b}) := finite_quotient_span hb
  let : Fintype (O ⧸ Ideal.span {b}) := Fintype.ofFinite _
  have hsum := gauss_sum_breveE_actual_O a b ha hb hcop χa χb
  have hnorm : (‖eisEmbedding (a * b)‖ : ℂ) =
      (‖eisEmbedding a‖ : ℂ) * (‖eisEmbedding b‖ : ℂ) := by
    rw [map_mul, norm_mul]
    norm_cast
  change (∑ x : O ⧸ (Ideal.span {a}) * (Ideal.span {b}),
    χa (Ideal.Quotient.factor
      (Ideal.mul_le_left : (Ideal.span {a}) * (Ideal.span {b}) ≤ Ideal.span {a}) x) *
    χb (Ideal.Quotient.factor
      (Ideal.mul_le_right : (Ideal.span {a}) * (Ideal.span {b}) ≤ Ideal.span {b}) x) *
    eisTraceProdChar ShortDraftTrace.breveE breveE_period_coordinates a b ha hb x) /
      (‖eisEmbedding (a * b)‖ : ℂ) = _
  rw [hsum, hnorm]
  unfold normalizedTraceGauss
  ring

end ConcreteBreveE

namespace FixedRayActiveSet

open scoped BigOperators

private theorem sum_zero_and_units {F : Type*} [Field F] [Fintype F]
    (f : F → ℂ) :
    (∑ x : F, f x) = f 0 + ∑ u : Fˣ, f (u : F) := by
  classical
  calc
    (∑ x : F, f x) = f 0 +
        ∑ x ∈ (Finset.univ : Finset F).erase 0, f x := by
          simpa only [add_comm] using
            (Finset.sum_erase_add (Finset.univ : Finset F) f
              (Finset.mem_univ (0 : F))).symm
    _ = f 0 + ∑ x : {x : F // x ≠ 0}, f x := by
      congr 1
      apply Finset.sum_subtype
      intro x
      simp
    _ = f 0 + ∑ u : Fˣ, f (u : F) := by
      congr 1
      apply (Fintype.sum_equiv (unitsEquivNeZero : Fˣ ≃ {x : F // x ≠ 0})
        (fun u : Fˣ => f (u : F))
        (fun x : {x : F // x ≠ 0} => f x) ?_).symm
      intro u
      rfl

theorem product_sum_by_active_set
    {ι : Type*} [Fintype ι]
    (F : ι → Type*) [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    (f : ∀ i, F i → ℂ) :
    (∑ h : ∀ i, F i, ∏ i, f i (h i)) =
      ∑ A ∈ (Finset.univ : Finset ι).powerset,
        (∏ i ∈ A, ∑ u : (F i)ˣ, f i (u : F i)) *
          (∏ i ∈ (Finset.univ : Finset ι) \ A, f i 0) := by
  classical
  calc
    (∑ h : ∀ i, F i, ∏ i, f i (h i)) =
        ∏ i, ∑ h : F i, f i h := by
          simpa using (Fintype.prod_sum (fun i (h : F i) => f i h)).symm
    _ = ∏ i, ((∑ u : (F i)ˣ, f i (u : F i)) + f i 0) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [sum_zero_and_units]
      ring
    _ = _ := Finset.prod_add
      (fun i => ∑ u : (F i)ˣ, f i (u : F i))
      (fun i => f i 0) Finset.univ

theorem branch_zero_of_local_mask
    {ι : Type*} [DecidableEq ι] (I A : Finset ι)
    (scalar dual inactive : ι → ℂ)
    (i : ι) (hi : i ∈ A) (hzero : dual i = 0) :
    (∏ k ∈ A, scalar k * dual k) *
      (∏ k ∈ I \ A, inactive k) = 0 := by
  have hprod : (∏ k ∈ A, scalar k * dual k) = 0 :=
    Finset.prod_eq_zero hi (by rw [hzero, mul_zero])
  rw [hprod, zero_mul]

theorem admissible_branch_count
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι → ℕ) :
    ((Finset.univ : Finset ι).powerset.filter
      (fun A => (Finset.univ.filter (fun i => j i ≠ 0)) ⊆ A)).card
      ≤ 2 ^ Fintype.card ι := by
  calc
    _ ≤ (Finset.univ : Finset ι).powerset.card := Finset.card_filter_le _ _
    _ = 2 ^ Fintype.card ι := by simp

private theorem branch_zero_outside_admissible
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι → ℕ) (scalar dual inactive : ι → ℂ)
    (hzero : ∀ i, j i ≠ 0 → inactive i = 0)
    (A : Finset ι)
    (hnot : ¬ (Finset.univ.filter (fun i => j i ≠ 0)) ⊆ A) :
    (∏ i ∈ A, scalar i * dual i) *
      (∏ i ∈ (Finset.univ : Finset ι) \ A, inactive i) = 0 := by
  obtain ⟨i, hiM, hiA⟩ := Finset.not_subset.mp hnot
  have hj : j i ≠ 0 := (Finset.mem_filter.mp hiM).2
  have hi : i ∈ (Finset.univ : Finset ι) \ A := by simp [hiA]
  have hprod : (∏ k ∈ (Finset.univ : Finset ι) \ A, inactive k) = 0 :=
    Finset.prod_eq_zero hi (hzero i hj)
  rw [hprod, mul_zero]

theorem assemble_local_A5
    {ι : Type*} [Fintype ι]
    (F : ι → Type*) [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    (j : ι → ℕ) (f : ∀ i, F i → ℂ)
    (scalar dual : ι → ℂ)
    (hzero : ∀ i, j i ≠ 0 → f i 0 = 0)
    (hactive : ∀ i, (∑ u : (F i)ˣ, f i (u : F i)) =
      scalar i * dual i) :
    (∑ h : ∀ i, F i, ∏ i, f i (h i)) =
      ∑ A ∈ ((Finset.univ : Finset ι).powerset.filter
        (fun A => (Finset.univ.filter (fun i => j i ≠ 0)) ⊆ A)),
        (∏ i ∈ A, scalar i * dual i) *
          (∏ i ∈ (Finset.univ : Finset ι) \ A, f i 0) := by
  classical
  rw [product_sum_by_active_set]
  have hreplace : ∀ A : Finset ι,
      (∏ i ∈ A, ∑ u : (F i)ˣ, f i (u : F i)) =
        ∏ i ∈ A, scalar i * dual i := by
    intro A
    apply Finset.prod_congr rfl
    intro i _
    exact hactive i
  conv_lhs =>
    arg 2
    ext A
    rw [hreplace A]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro A hA
  by_cases hAdmissible : (Finset.univ.filter (fun i => j i ≠ 0)) ⊆ A
  · simp [hAdmissible]
  · simp [hAdmissible,
      branch_zero_outside_admissible j scalar dual (fun i => f i 0)
        (fun i hj => hzero i hj)
        A hAdmissible]

end FixedRayActiveSet

namespace CubeInversion

theorem cube_index_filter_complex (m : ℕ) :
    (∑ h ∈ m.divisors, (ArithmeticFunction.moebius h : ℂ)) =
      if m = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f m)
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  exact_mod_cast h

theorem cube_coefficient_filter
    (m : ℕ) (c W : ℕ → ℂ)
    (hc : ∀ a b, c (a * b) = c a * c b) :
    (∑ h ∈ m.divisors,
      (ArithmeticFunction.moebius h : ℂ) * c h * c (m / h) * W m) =
      if m = 1 then c m * W m else 0 := by
  have heq (h : ℕ) (hh : h ∈ m.divisors) :
      c h * c (m / h) = c m := by
    rw [← hc]
    congr 1
    exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hh)
  calc
    (∑ h ∈ m.divisors,
      (ArithmeticFunction.moebius h : ℂ) * c h * c (m / h) * W m) =
      (∑ h ∈ m.divisors,
        (ArithmeticFunction.moebius h : ℂ)) * (c m * W m) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro h hh
        calc
          (ArithmeticFunction.moebius h : ℂ) * c h * c (m / h) * W m =
              (ArithmeticFunction.moebius h : ℂ) * (c h * c (m / h)) * W m := by ring
          _ = (ArithmeticFunction.moebius h : ℂ) * (c m * W m) := by
              rw [heq h hh]
              ring
    _ = if m = 1 then c m * W m else 0 := by
      rw [cube_index_filter_complex]
      split_ifs <;> simp

theorem finite_cube_inversion
    (S : Finset ℕ) (hS : 1 ∈ S) (c W : ℕ → ℂ)
    (hc : ∀ a b, c (a * b) = c a * c b) :
    (∑ m ∈ S, ∑ h ∈ m.divisors,
      (ArithmeticFunction.moebius h : ℂ) * c h * c (m / h) * W m) =
        c 1 * W 1 := by
  simp_rw [cube_coefficient_filter (c := c) (W := W) (hc := hc)]
  simp [hS]

theorem finite_cube_inversion_with_columns {N : Type*} [DecidableEq N]
    (columns : Finset N) (S : Finset ℕ) (hS : 1 ∈ S)
    (a : N → ℂ) (c : ℕ → ℂ) (W : N → ℕ → ℂ)
    (hc : ∀ x y, c (x * y) = c x * c y) :
    (∑ n ∈ columns, a n *
      (∑ m ∈ S, ∑ h ∈ m.divisors,
        (ArithmeticFunction.moebius h : ℂ) * c h * c (m / h) * W n m)) =
      ∑ n ∈ columns, a n * (c 1 * W n 1) := by
  apply Finset.sum_congr rfl
  intro n hn
  rw [finite_cube_inversion S hS c (W n) hc]

end CubeInversion

namespace ActualEisensteinCubic

open EisensteinEmbedding ConcreteTraceCRT PrimitiveTrace

noncomputable def breveGammaMinus1 (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (p : O) (hP : P = Ideal.span {p})
    (hp : p ≠ 0) : ℂ :=
  gaussSum (canonicalSextic P hgood)⁻¹
    (hP.symm ▸ eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates p hp) /
      (‖eisEmbedding p‖ : ℂ)

private theorem canonicalSextic_order_six (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (hchar : ringChar (O ⧸ P) ≠ 2) :
    orderOf (canonicalSextic P hgood) = 6 := by
  let Φ : MulChar (O ⧸ P) O →* MulChar (O ⧸ P) ℂ :=
    MulChar.ringHomCompHom eisEmbedding
  have hΦ : Function.Injective Φ := by
    intro x y h
    apply MulChar.ext
    intro t
    apply eisEmbedding_injective
    exact congrArg (fun f : MulChar (O ⧸ P) ℂ => f t) h
  change orderOf (Φ (sexticChar P hgood)) = 6
  rw [orderOf_injective Φ hΦ, sexticChar_order P hgood hchar]

theorem breveGamma1_gammaMinus1 (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (hchar : ringChar (O ⧸ P) ≠ 2)
    (p : O) (hP : P = Ideal.span {p}) (hp : p ≠ 0)
    (hprimary : lambda ^ 2 ∣ p - 1) :
    breveGamma1 P hgood p hP hp * breveGammaMinus1 P hgood p hP hp =
      canonicalSextic P hgood (Ideal.Quotient.mk P (-1 : O)) := by
  subst P
  let χ := canonicalSextic (Ideal.span {p}) hgood
  let ψ := eisTraceModChar ShortDraftTrace.breveE
    ConcreteBreveE.breveE_period_coordinates p hp
  let s : ℂ := ‖eisEmbedding p‖
  have hψ : ψ.IsPrimitive :=
    eisTraceModChar_breveE_primitive (Ideal.span {p}) p rfl hp
  have hχ1 : χ ≠ 1 := by
    simpa only [pow_one] using
      (canonicalSextic_pow_ne_one (Ideal.span {p}) hgood hchar
        (by decide : (1 : ℕ) ≠ 0) (by decide : (1 : ℕ) < 6))
  have hχ6 : χ ^ 6 = 1 := canonicalSextic_pow_six (Ideal.span {p}) hgood
  have horder : orderOf χ = 6 :=
    canonicalSextic_order_six (Ideal.span {p}) hgood hchar
  have hχ5 : χ ^ 5 = χ⁻¹ := by
    apply (inv_eq_of_mul_eq_one_right ?_).symm
    calc
      χ * χ ^ 5 = χ ^ 6 := by group
      _ = 1 := hχ6
  have hprod := gaussSum_mul_gaussSum_pow_orderOf_sub_one hχ1 hψ
  rw [horder, show 6 - 1 = 5 by decide, hχ5] at hprod
  have hs : s ^ 2 = (Fintype.card (O ⧸ Ideal.span {p}) : ℂ) := by
    have hnormO := primary_generator_mul_conj_eq_card
      (Ideal.span {p}) hgood p rfl hprimary
    have hnormC := congrArg eisEmbedding hnormO
    rw [map_mul, eisEmbedding_conjO, map_natCast] at hnormC
    simpa only [s, ← starRingEnd_apply, Complex.mul_conj',
      Nat.card_eq_fintype_card] using hnormC
  have hs0 : s ≠ 0 := by
    dsimp [s]
    exact_mod_cast (norm_ne_zero_iff.mpr (eisEmbedding_ne_zero hp))
  change (gaussSum χ ψ / s) * (gaussSum χ⁻¹ ψ / s) = χ (-1)
  field_simp
  rw [hs]
  simpa only [mul_comm] using hprod

end ActualEisensteinCubic

namespace PowerExtraction

theorem from_mean_square_and_prime_rows
    (D ε J A : ℝ) (hD : 1 ≤ D) (hε : 0 ≤ ε)
    (hA : 0 ≤ A)
    (hJ : D ^ ((11 / 60 : ℝ) - ε) ≤ J)
    (hmean : J * A ^ 2 ≤
      2 * D ^ ((21 / 10 : ℝ) + ε) +
      2 * J * D ^ (49 / 30 : ℝ)) :
    A ≤ 2 * D ^ ((23 / 24 : ℝ) + ε) := by
  let E : ℝ := (23 / 24 : ℝ) + ε
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hJpos : 0 < J := lt_of_lt_of_le (Real.rpow_pos_of_pos hDpos _) hJ
  have hpow :
      D ^ ((21 / 10 : ℝ) + ε) ≤
        J * D ^ ((23 / 12 : ℝ) + 2 * ε) := by
    calc
      D ^ ((21 / 10 : ℝ) + ε) =
          D ^ ((11 / 60 : ℝ) - ε) * D ^ ((23 / 12 : ℝ) + 2 * ε) := by
            rw [← Real.rpow_add hDpos]
            congr 1
            ring
      _ ≤ J * D ^ ((23 / 12 : ℝ) + 2 * ε) :=
          mul_le_mul_of_nonneg_right hJ (by positivity)
  have herr : D ^ (49 / 30 : ℝ) ≤
      D ^ ((23 / 12 : ℝ) + 2 * ε) := by
    apply Real.rpow_le_rpow_of_exponent_le hD
    linarith
  have hsq : A ^ 2 ≤ 4 * D ^ ((23 / 12 : ℝ) + 2 * ε) := by
    have hmain : J * A ^ 2 ≤
        4 * J * D ^ ((23 / 12 : ℝ) + 2 * ε) := by
      calc
        J * A ^ 2 ≤
            2 * D ^ ((21 / 10 : ℝ) + ε) +
            2 * J * D ^ (49 / 30 : ℝ) := hmean
        _ ≤ 2 * (J * D ^ ((23 / 12 : ℝ) + 2 * ε)) +
            2 * J * D ^ ((23 / 12 : ℝ) + 2 * ε) := by
              gcongr
        _ = 4 * J * D ^ ((23 / 12 : ℝ) + 2 * ε) := by ring
    nlinarith
  have hexp : (23 / 12 : ℝ) + 2 * ε = E * 2 := by
    dsimp [E]
    ring
  have hpow2 : (D ^ E) ^ 2 = D ^ ((23 / 12 : ℝ) + 2 * ε) := by
    calc
      (D ^ E) ^ 2 = D ^ (E * 2) := (Real.rpow_mul_natCast hDpos.le E 2).symm
      _ = D ^ ((23 / 12 : ℝ) + 2 * ε) := by rw [hexp]
  have htwo : 0 ≤ 2 * D ^ E := by positivity
  apply (sq_le_sq₀ hA htwo).mp
  rw [mul_pow, hpow2]
  nlinarith

end PowerExtraction

end

end OAI

namespace OAI

noncomputable section

open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical

namespace ActualEisensteinCubic

open ConcreteTraceCRT
open scoped ComplexConjugate

theorem canonicalSextic_inverse_eq_conj_on_units (P : Ideal O)
    [P.IsMaximal] (hgood : lambda ∉ P) (u : (O ⧸ P)ˣ) :
    (canonicalSextic P hgood (u : O ⧸ P))⁻¹ =
      star (canonicalSextic P hgood (u : O ⧸ P)) := by
  let χ := canonicalSextic P hgood
  have hχ6 : χ ^ 6 = 1 := canonicalSextic_pow_six P hgood
  have hval : χ (u : O ⧸ P) ^ 6 = 1 := by
    rw [← χ.pow_apply_coe 6 u, hχ6, MulChar.one_apply_coe]
  exact Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hval (by decide))

theorem breveLocalG_eq_conjugate (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (hchar : ringChar (O ⧸ P) ≠ 2)
    (p : O) (hP : P = Ideal.span {p}) (hp : p ≠ 0) :
    breveLocalG P hgood p hP hp =
      star (canonicalSextic P hgood (Ideal.Quotient.mk P (4 : O))) *
        breveGamma3 P hgood p hP hp := by
  have htwo : (2 : O ⧸ P) ≠ 0 := Ring.two_ne_zero hchar
  have hfour : (4 : O ⧸ P) ≠ 0 := by
    convert pow_ne_zero 2 htwo using 1 ; norm_num
  have hunit : IsUnit (4 : O ⧸ P) := isUnit_iff_ne_zero.mpr hfour
  let u : (O ⧸ P)ˣ := hunit.unit
  have hu : (u : O ⧸ P) = Ideal.Quotient.mk P (4 : O) := hunit.unit_spec
  unfold breveLocalG
  rw [← hu, canonicalSextic_inverse_eq_conj_on_units P hgood u]

end ActualEisensteinCubic

namespace FourierBridge
open scoped ContDiff FourierTransform SchwartzMap

theorem coupled_double_log_separation
    {ι : Type*} [Fintype ι]
    (W : ι → ℝ → ℂ) (F₁ F₂ V₁ V₂ : ℝ → ℂ)
    (R₁ R₂ : ℝ) (a₁ a₂ y : ι → ℝ)
    (hV₁c : HasCompactSupport V₁) (hV₁s : ContDiff ℝ ∞ V₁)
    (hF₁s : ContDiff ℝ ∞ F₁)
    (hV₂c : HasCompactSupport V₂) (hV₂s : ContDiff ℝ ∞ V₂)
    (hF₂s : ContDiff ℝ ∞ F₂)
    (hactive₁ : (∏ j : ι, W j (y j)) ≠ 0 →
      V₁ (∑ j : ι, a₁ j * y j) = 1)
    (hactive₂ : (∏ j : ι, W j (y j)) ≠ 0 →
      V₂ (∑ j : ι, a₂ j * y j) = 1) :
    (∏ j : ι, W j (y j)) *
      F₁ (R₁ * Real.exp (∑ j : ι, a₁ j * y j)) *
      F₂ (R₂ * Real.exp (∑ j : ι, a₂ j * y j)) =
      ∫ t₁ : ℝ,
        (∫ t₂ : ℝ,
          (∏ j : ι,
            W j (y j) * logPhase t₁ (a₁ j * y j) *
              logPhase t₂ (a₂ j * y j)) *
            (𝓕 (logProfile V₂ F₂ R₂ 1 hV₂c hV₂s hF₂s)) t₂) *
          (𝓕 (logProfile V₁ F₁ R₁ 1 hV₁c hV₁s hF₁s)) t₁ := by
  classical
  let P : ℂ := ∏ j : ι, W j (y j)
  let Z₁ : ℂ := F₁ (R₁ * Real.exp (∑ j : ι, a₁ j * y j))
  let Z₂ : ℂ := F₂ (R₂ * Real.exp (∑ j : ι, a₂ j * y j))
  let b₁ := 𝓕 (logProfile V₁ F₁ R₁ 1 hV₁c hV₁s hF₁s)
  let b₂ := 𝓕 (logProfile V₂ F₂ R₂ 1 hV₂c hV₂s hF₂s)
  let Q (t₁ : ℝ) : ℂ :=
    ∏ j : ι, W j (y j) * logPhase t₁ (a₁ j * y j)
  let T (t₁ t₂ : ℝ) : ℂ :=
    ∏ j : ι,
      W j (y j) * logPhase t₁ (a₁ j * y j) *
        logPhase t₂ (a₂ j * y j)
  have hsep₁ : P * Z₁ = ∫ t₁ : ℝ, Q t₁ * b₁ t₁ := by
    simpa [P, Z₁, Q, b₁] using
      coupled_log_separation W F₁ V₁ R₁ a₁ y
        hV₁c hV₁s hF₁s hactive₁
  have hsep₂ (t₁ : ℝ) :
      Q t₁ * Z₂ = ∫ t₂ : ℝ, T t₁ t₂ * b₂ t₂ := by
    let W' : ι → ℝ → ℂ :=
      fun j z => W j z * logPhase t₁ (a₁ j * z)
    have hP : (∏ j : ι, W' j (y j)) = Q t₁ := rfl
    have hactive₂' : (∏ j : ι, W' j (y j)) ≠ 0 →
        V₂ (∑ j : ι, a₂ j * y j) = 1 := by
      intro hW'
      have hprod : (∏ j : ι, W j (y j)) ≠ 0 := by
        intro hz
        have hz' : (∏ j : ι, W' j (y j)) = 0 := by
          rw [show (∏ j : ι, W' j (y j)) =
            (∏ j : ι, W j (y j)) *
              (∏ j : ι, logPhase t₁ (a₁ j * y j)) by
                simp [W', Finset.prod_mul_distrib]]
          simp [hz]
        exact hW' hz'
      exact hactive₂ hprod
    simpa [W', Q, T, Z₂, b₂] using
      coupled_log_separation W' F₂ V₂ R₂ a₂ y
        hV₂c hV₂s hF₂s hactive₂'
  calc
    P * Z₁ * Z₂ = (∫ t₁ : ℝ, Q t₁ * b₁ t₁) * Z₂ := by rw [hsep₁]
    _ = ∫ t₁ : ℝ, (Q t₁ * b₁ t₁) * Z₂ := by rw [integral_mul_const]
    _ = ∫ t₁ : ℝ, (Q t₁ * Z₂) * b₁ t₁ := by
      apply integral_congr_ae
      filter_upwards [] with t₁
      ring
    _ = ∫ t₁ : ℝ,
          (∫ t₂ : ℝ, T t₁ t₂ * b₂ t₂) * b₁ t₁ := by
      apply integral_congr_ae
      filter_upwards [] with t₁
      rw [hsep₂ t₁]

end FourierBridge

namespace AnalyticBridge

theorem double_weighted_fourier_minkowski
    {Ω : Type*} (S : Finset Ω)
    (b₁ b₂ : ℝ → ℂ) (φ : Ω → ℝ → ℝ → ℂ)
    (J₁ J₂ : ℕ) (H : ℝ) (hH : 0 ≤ H)
    (hinner : ∀ t₁ : ℝ, ∀ ω ∈ S,
      Integrable (fun t₂ : ℝ => b₂ t₂ * φ ω t₁ t₂) volume)
    (houter : ∀ ω ∈ S,
      Integrable (fun t₁ : ℝ =>
        b₁ t₁ * (∫ t₂ : ℝ, b₂ t₂ * φ ω t₁ t₂)) volume)
    (hweight₁ : Integrable
      (fun t₁ : ℝ => (1 + ‖t₁‖) ^ J₁ * ‖b₁ t₁‖) volume)
    (hweight₂ : Integrable
      (fun t₂ : ℝ => (1 + ‖t₂‖) ^ J₂ * ‖b₂ t₂‖) volume)
    (hφ : ∀ t₁ t₂ : ℝ,
      ‖∑ ω ∈ S, φ ω t₁ t₂‖ ≤
        H * (1 + ‖t₁‖) ^ J₁ * (1 + ‖t₂‖) ^ J₂) :
    ‖∑ ω ∈ S,
        ∫ t₁ : ℝ,
          b₁ t₁ * (∫ t₂ : ℝ, b₂ t₂ * φ ω t₁ t₂)‖ ≤
      H *
        (∫ t₁ : ℝ, (1 + ‖t₁‖) ^ J₁ * ‖b₁ t₁‖) *
        (∫ t₂ : ℝ, (1 + ‖t₂‖) ^ J₂ * ‖b₂ t₂‖) := by
  let I₂ : ℝ := ∫ t₂ : ℝ, (1 + ‖t₂‖) ^ J₂ * ‖b₂ t₂‖
  have hI₂ : 0 ≤ I₂ :=
    integral_nonneg (fun t₂ => by positivity)
  have hinnerbound (t₁ : ℝ) :
      ‖∑ ω ∈ S, ∫ t₂ : ℝ, b₂ t₂ * φ ω t₁ t₂‖ ≤
        (H * (1 + ‖t₁‖) ^ J₁) * I₂ := by
    apply weighted_fourier_minkowski S b₂ (fun ω t₂ => φ ω t₁ t₂)
      J₂ (H * (1 + ‖t₁‖) ^ J₁) (by positivity)
      (hinner t₁) hweight₂
    intro t₂
    convert hφ t₁ t₂ using 1
  have houterbound :
      ‖∑ ω ∈ S,
          ∫ t₁ : ℝ,
            b₁ t₁ * (∫ t₂ : ℝ, b₂ t₂ * φ ω t₁ t₂)‖ ≤
        (H * I₂) *
          (∫ t₁ : ℝ, (1 + ‖t₁‖) ^ J₁ * ‖b₁ t₁‖) := by
    apply weighted_fourier_minkowski S b₁
      (fun ω t₁ => ∫ t₂ : ℝ, b₂ t₂ * φ ω t₁ t₂)
      J₁ (H * I₂) (mul_nonneg hH hI₂)
      houter hweight₁
    intro t₁
    convert hinnerbound t₁ using 1 ; ring
  simpa [I₂, mul_assoc, mul_comm, mul_left_comm] using houterbound

end AnalyticBridge

namespace FourierBridge
open scoped FourierTransform SchwartzMap

theorem logPhase_norm (t y : ℝ) : ‖logPhase t y‖ = 1 := by
  simpa [logPhase] using
    Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t * y)

theorem logPhase_continuous_left (y : ℝ) :
    Continuous (fun t : ℝ => logPhase t y) := by
  unfold logPhase
  fun_prop

end FourierBridge



namespace PowerExtraction

theorem from_finite_sixth_power_rows
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (rows : Finset α) (primes : Finset β) (row : β → α)
    (A : α → ℂ) (untwisted : α) (D ε : ℝ)
    (hD : 1 ≤ D) (hε : 0 ≤ ε)
    (hrows : primes.image row ⊆ rows)
    (hinj : Set.InjOn row (primes : Set β))
    (happrox : ∀ p ∈ primes,
      ‖A untwisted - A (row p)‖ ≤ D ^ (49 / 60 : ℝ))
    (hcount : D ^ ((11 / 60 : ℝ) - ε) ≤ (primes.card : ℝ))
    (hmean : (∑ u ∈ rows, ‖A u‖ ^ 2) ≤
      D ^ ((21 / 10 : ℝ) + ε)) :
    ‖A untwisted‖ ≤ 2 * D ^ ((23 / 24 : ℝ) + ε) := by
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hextract := ShortDraft.complex_row_extraction rows primes row A untwisted
    (D ^ (49 / 60 : ℝ)) (D ^ ((21 / 10 : ℝ) + ε))
    (by positivity) hrows hinj happrox hmean
  have herror : (D ^ (49 / 60 : ℝ)) ^ 2 = D ^ (49 / 30 : ℝ) := by
    calc
      (D ^ (49 / 60 : ℝ)) ^ 2 = D ^ ((49 / 60 : ℝ) * 2) :=
        (Real.rpow_mul_natCast hDpos.le _ 2).symm
      _ = D ^ (49 / 30 : ℝ) := by congr 1; norm_num
  rw [herror] at hextract
  exact from_mean_square_and_prime_rows D ε (primes.card : ℝ)
    ‖A untwisted‖ hD hε (norm_nonneg _) hcount hextract

end PowerExtraction

namespace ActualEisensteinCubic

section

open AddChar MulChar

private noncomputable def localA5Kernel (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (ψ : AddChar (O ⧸ P) ℂ)
    (j : ℕ) (σ : (O ⧸ P)ˣ) (ε x h : O ⧸ P) : ℂ :=
  let χ := canonicalSextic P hgood
  let q : ℂ := Nat.card (O ⧸ P)
  if h = 0 then (if j = 0 then 1 - q⁻¹ else 0)
  else q⁻¹ *
    (∑ t : O ⧸ P, (χ ^ j) t * ψ (-(h * t))) *
    (((χ⁻¹) ^ 2) ((σ : O ⧸ P) * h)) *
    ψ ((ε * x) * h⁻¹)

private theorem localA5Kernel_zero (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (ψ : AddChar (O ⧸ P) ℂ)
    (j : ℕ) (σ : (O ⧸ P)ˣ) (ε x : O ⧸ P) :
    localA5Kernel P hgood ψ j σ ε x 0 =
      if j = 0 then 1 - (Nat.card (O ⧸ P) : ℂ)⁻¹ else 0 := by
  simp [localA5Kernel]

private theorem localA5Kernel_active_eq_raw (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (ψ : AddChar (O ⧸ P) ℂ)
    (j : ℕ) (σ : (O ⧸ P)ˣ) (ε x : O ⧸ P) :
    (∑ u : (O ⧸ P)ˣ, localA5Kernel P hgood ψ j σ ε x u) =
    (Nat.card (O ⧸ P) : ℂ)⁻¹ *
      (∑ u : (O ⧸ P)ˣ,
        (∑ t : O ⧸ P,
          (canonicalSextic P hgood ^ j) t * ψ (-(u * t))) *
        (((canonicalSextic P hgood)⁻¹) ^ 2) (σ * u) *
        ψ ((ε * x) * ((u⁻¹ : (O ⧸ P)ˣ) : O ⧸ P))) := by
  classical
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  let : Fintype (O ⧸ P) := Fintype.ofFinite _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have hu : (u : O ⧸ P) ≠ 0 := Units.ne_zero u
  simp only [localA5Kernel, ite_eq_right hu,
    Units.val_inv_eq_inv_val]
  ring

private noncomputable def localA5Output (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (ψ : AddChar (O ⧸ P) ℂ)
    (j : ℕ) (σ : (O ⧸ P)ˣ) (ε x : O ⧸ P) : ℂ :=
  let χ := canonicalSextic P hgood
  let q : ℂ := Nat.card (O ⧸ P)
  if j = 0 then
    -(((χ⁻¹) ^ 2) σ) *
      (q⁻¹ * ((χ ^ 2)⁻¹ ε * gaussSum (χ ^ 2) ψ * (χ ^ 2)⁻¹ x))
  else if j = 4 then
    (((χ⁻¹) ^ 2) σ) *
      (q⁻¹ * gaussSum (χ ^ 4) (ψ.mulShift (-1)) *
        (if ε * x = 0 then (Fintype.card (O ⧸ P)ˣ : ℂ) else -1))
  else
    ((χ⁻¹) ^ 2) σ *
      (q⁻¹ * gaussSum (χ ^ j) (ψ.mulShift (-1)) *
        gaussSum (χ ^ (j + 2)) ψ * (χ ^ (j + 2))⁻¹ ε) *
      (χ ^ (j + 2))⁻¹ x

private theorem localA5Kernel_active_eq_output (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (hchar : ringChar (O ⧸ P) ≠ 2)
    (ψ : AddChar (O ⧸ P) ℂ) (hψ : ψ ≠ 1)
    (j : ℕ) (hj6 : j < 6)
    (σ : (O ⧸ P)ˣ) (ε x : O ⧸ P) :
    (∑ u : (O ⧸ P)ˣ, localA5Kernel P hgood ψ j σ ε x u) =
      localA5Output P hgood ψ j σ ε x := by
  rw [localA5Kernel_active_eq_raw]
  by_cases hj0 : j = 0
  · subst j
    simpa only [localA5Output, ite_true] using
      canonical_A5_jzero_active P hgood hchar ψ hψ σ ε x
  by_cases hj4 : j = 4
  · subst j
    simpa [localA5Output] using
      canonical_A5_jfour P hgood hchar ψ hψ σ ε x
  simpa only [localA5Output, ite_eq_right hj0, ite_eq_right hj4] using
    canonical_A5_nonexceptional P hgood hchar ψ j hj0 hj6 hj4 σ ε x

theorem actual_local_product_assembly
    {ι : Type*} [Fintype ι]
    (p : ι → O) [∀ i, (Ideal.span {p i}).IsMaximal]
    (hp : ∀ i, p i ≠ 0)
    (hgood : ∀ i, lambda ∉ Ideal.span {p i})
    (hchar : ∀ i, ringChar (O ⧸ Ideal.span {p i}) ≠ 2)
    (j : ι → ℕ) (hj6 : ∀ i, j i < 6)
    (σ : ∀ i, (O ⧸ Ideal.span {p i})ˣ)
    (ε x : ∀ i, O ⧸ Ideal.span {p i}) :
    (∑ h : ∀ i, O ⧸ Ideal.span {p i},
      ∏ i, localA5Kernel (Ideal.span {p i}) (hgood i)
        (ConcreteTraceCRT.eisTraceModChar ShortDraftTrace.breveE
          ConcreteBreveE.breveE_period_coordinates (p i) (hp i))
        (j i) (σ i) (ε i) (x i) (h i)) =
      ∑ A ∈ ((Finset.univ : Finset ι).powerset.filter
        (fun A => (Finset.univ.filter (fun i => j i ≠ 0)) ⊆ A)),
        (∏ i ∈ A, localA5Output (Ideal.span {p i}) (hgood i)
          (ConcreteTraceCRT.eisTraceModChar ShortDraftTrace.breveE
            ConcreteBreveE.breveE_period_coordinates (p i) (hp i))
          (j i) (σ i) (ε i) (x i)) *
        (∏ i ∈ (Finset.univ : Finset ι) \ A,
          localA5Kernel (Ideal.span {p i}) (hgood i)
            (ConcreteTraceCRT.eisTraceModChar ShortDraftTrace.breveE
              ConcreteBreveE.breveE_period_coordinates (p i) (hp i))
            (j i) (σ i) (ε i) (x i) 0) := by
  classical
  let (i : ι) : Field (O ⧸ Ideal.span {p i}) := Ideal.Quotient.field _
  let (i : ι) : Fintype (O ⧸ Ideal.span {p i}) := Fintype.ofFinite _
  let f : ∀ i, (O ⧸ Ideal.span {p i}) → ℂ := fun i h =>
    localA5Kernel (Ideal.span {p i}) (hgood i)
      (ConcreteTraceCRT.eisTraceModChar ShortDraftTrace.breveE
        ConcreteBreveE.breveE_period_coordinates (p i) (hp i))
      (j i) (σ i) (ε i) (x i) h
  let D : ι → ℂ := fun i => localA5Output (Ideal.span {p i}) (hgood i)
    (ConcreteTraceCRT.eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates (p i) (hp i))
    (j i) (σ i) (ε i) (x i)
  have hzero : ∀ i, j i ≠ 0 → f i 0 = 0 := by
    intro i hj
    simp only [f, localA5Kernel_zero, ite_eq_right hj]
  have hactive : ∀ i, (∑ u : (O ⧸ Ideal.span {p i})ˣ,
      f i (u : O ⧸ Ideal.span {p i})) = 1 * D i := by
    intro i
    simp only [one_mul, f, D]
    exact localA5Kernel_active_eq_output (Ideal.span {p i})
      (hgood i) (hchar i)
      (ConcreteTraceCRT.eisTraceModChar ShortDraftTrace.breveE
        ConcreteBreveE.breveE_period_coordinates (p i) (hp i))
      (PrimitiveTrace.eisTraceModChar_breveE_ne_one
        (Ideal.span {p i}) (p i) rfl (hp i))
      (j i) (hj6 i) (σ i) (ε i) (x i)
  have h := FixedRayActiveSet.assemble_local_A5
    (fun i => O ⧸ Ideal.span {p i}) j f (fun _ => 1) D hzero hactive
  simpa only [f, D, one_mul] using h

theorem actual_crt_product_assembly
    {ι : Type*} [Fintype ι]
    (p : ι → O) [∀ i, (Ideal.span {p i}).IsMaximal]
    [Fintype (O ⧸ ⨅ i, Ideal.span {p i})]
    (hdistinct : Function.Injective (fun i => Ideal.span {p i}))
    (hp : ∀ i, p i ≠ 0)
    (hgood : ∀ i, lambda ∉ Ideal.span {p i})
    (hchar : ∀ i, ringChar (O ⧸ Ideal.span {p i}) ≠ 2)
    (j : ι → ℕ) (hj6 : ∀ i, j i < 6)
    (σ : ∀ i, (O ⧸ Ideal.span {p i})ˣ)
    (ε x : ∀ i, O ⧸ Ideal.span {p i}) :
    let P : ι → Ideal O := fun i => Ideal.span {p i}
    let e : (O ⧸ ⨅ i, P i) ≃+* ∀ i, O ⧸ P i :=
      Ideal.quotientInfRingEquivPiQuotient P (by
        intro i k hik
        exact Ideal.isCoprime_of_isMaximal (hdistinct.ne hik))
    (∑ z : O ⧸ ⨅ i, P i,
      ∏ i, localA5Kernel (P i) (hgood i)
        (ConcreteTraceCRT.eisTraceModChar ShortDraftTrace.breveE
          ConcreteBreveE.breveE_period_coordinates (p i) (hp i))
        (j i) (σ i) (ε i) (x i) (e z i)) =
      ∑ A ∈ ((Finset.univ : Finset ι).powerset.filter
        (fun A => (Finset.univ.filter (fun i => j i ≠ 0)) ⊆ A)),
        (∏ i ∈ A, localA5Output (P i) (hgood i)
          (ConcreteTraceCRT.eisTraceModChar ShortDraftTrace.breveE
            ConcreteBreveE.breveE_period_coordinates (p i) (hp i))
          (j i) (σ i) (ε i) (x i)) *
        (∏ i ∈ (Finset.univ : Finset ι) \ A,
          localA5Kernel (P i) (hgood i)
            (ConcreteTraceCRT.eisTraceModChar ShortDraftTrace.breveE
              ConcreteBreveE.breveE_period_coordinates (p i) (hp i))
            (j i) (σ i) (ε i) (x i) 0) := by
  classical
  let P : ι → Ideal O := fun i => Ideal.span {p i}
  have hcop : Pairwise (fun i k => IsCoprime (P i) (P k)) := by
    intro i k hik
    exact Ideal.isCoprime_of_isMaximal (hdistinct.ne hik)
  let e : (O ⧸ ⨅ i, P i) ≃+* ∀ i, O ⧸ P i :=
    Ideal.quotientInfRingEquivPiQuotient P hcop
  have hsum :
      (∑ z : O ⧸ ⨅ i, P i,
        ∏ i, localA5Kernel (P i) (hgood i)
          (ConcreteTraceCRT.eisTraceModChar ShortDraftTrace.breveE
            ConcreteBreveE.breveE_period_coordinates (p i) (hp i))
          (j i) (σ i) (ε i) (x i) (e z i)) =
      ∑ h : ∀ i, O ⧸ P i,
        ∏ i, localA5Kernel (P i) (hgood i)
          (ConcreteTraceCRT.eisTraceModChar ShortDraftTrace.breveE
            ConcreteBreveE.breveE_period_coordinates (p i) (hp i))
          (j i) (σ i) (ε i) (x i) (h i) := by
    apply Fintype.sum_equiv e.toEquiv
    intro z
    rfl
  dsimp only
  rw [hsum]
  exact actual_local_product_assembly p hp hgood hchar j hj6 σ ε x

noncomputable abbrev crtIntersectionFintype
    {ι : Type*} [Fintype ι]
    (p : ι → O) [∀ i, (Ideal.span {p i}).IsMaximal]
    (hdistinct : Function.Injective (fun i => Ideal.span {p i})) :
    Fintype (O ⧸ ⨅ i, Ideal.span {p i}) := by
  classical
  letI (i : ι) : Fintype (O ⧸ Ideal.span {p i}) := Fintype.ofFinite _
  have hcop : Pairwise
      (fun i k => IsCoprime (Ideal.span {p i}) (Ideal.span {p k})) := by
    intro i k hik
    exact Ideal.isCoprime_of_isMaximal (hdistinct.ne hik)
  let e := Ideal.quotientInfRingEquivPiQuotient
    (fun i => Ideal.span {p i}) hcop
  exact Fintype.ofEquiv (∀ i, O ⧸ Ideal.span {p i}) e.symm.toEquiv

theorem actual_crt_product_assembly_finite
    {ι : Type*} [Fintype ι]
    (p : ι → O) [∀ i, (Ideal.span {p i}).IsMaximal]
    (hdistinct : Function.Injective (fun i => Ideal.span {p i}))
    (hp : ∀ i, p i ≠ 0)
    (hgood : ∀ i, lambda ∉ Ideal.span {p i})
    (hchar : ∀ i, ringChar (O ⧸ Ideal.span {p i}) ≠ 2)
    (j : ι → ℕ) (hj6 : ∀ i, j i < 6)
    (σ : ∀ i, (O ⧸ Ideal.span {p i})ˣ)
    (ε x : ∀ i, O ⧸ Ideal.span {p i}) :
    letI : Fintype (O ⧸ ⨅ i, Ideal.span {p i}) :=
      crtIntersectionFintype p hdistinct
    let P : ι → Ideal O := fun i => Ideal.span {p i}
    let e : (O ⧸ ⨅ i, P i) ≃+* ∀ i, O ⧸ P i :=
      Ideal.quotientInfRingEquivPiQuotient P (by
        intro i k hik
        exact Ideal.isCoprime_of_isMaximal (hdistinct.ne hik))
    (∑ z : O ⧸ ⨅ i, P i,
      ∏ i, localA5Kernel (P i) (hgood i)
        (ConcreteTraceCRT.eisTraceModChar ShortDraftTrace.breveE
          ConcreteBreveE.breveE_period_coordinates (p i) (hp i))
        (j i) (σ i) (ε i) (x i) (e z i)) =
      ∑ A ∈ ((Finset.univ : Finset ι).powerset.filter
        (fun A => (Finset.univ.filter (fun i => j i ≠ 0)) ⊆ A)),
        (∏ i ∈ A, localA5Output (P i) (hgood i)
          (ConcreteTraceCRT.eisTraceModChar ShortDraftTrace.breveE
            ConcreteBreveE.breveE_period_coordinates (p i) (hp i))
          (j i) (σ i) (ε i) (x i)) *
        (∏ i ∈ (Finset.univ : Finset ι) \ A,
          localA5Kernel (P i) (hgood i)
            (ConcreteTraceCRT.eisTraceModChar ShortDraftTrace.breveE
              ConcreteBreveE.breveE_period_coordinates (p i) (hp i))
            (j i) (σ i) (ε i) (x i) 0) := by
  classical
  let : Fintype (O ⧸ ⨅ i, Ideal.span {p i}) :=
    crtIntersectionFintype p hdistinct
  exact actual_crt_product_assembly p hdistinct hp hgood hchar j hj6 σ ε x

end

theorem canonicalSextic_sixth_power_mask (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (a : O) :
    canonicalSextic P hgood (Ideal.Quotient.mk P (a ^ 6)) =
      if a ∈ P then 0 else 1 := by
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  rw [map_pow, ShortDraftSextic.sextic_power_is_unit_mask
    (canonicalSextic P hgood) (canonicalSextic_pow_six P hgood)]
  by_cases ha : a ∈ P
  · simp [ha, isUnit_iff_ne_zero, Ideal.Quotient.eq_zero_iff_mem]
  · simp [ha, isUnit_iff_ne_zero, Ideal.Quotient.eq_zero_iff_mem]

end ActualEisensteinCubic

namespace PoissonFirstLocal

private def localA (ε : Bool) (p : ℕ) : ℕ := if ε then p else 1
private def localC (parityBit ε₁ ε₂ : Bool) (p : ℕ) : ℕ :=
  if localE parityBit ε₁ ε₂ = 0 then 1 else p
private def localCorrectionE (parityBit ε₁ ε₂ : Bool) (p : ℕ) : ℕ :=
  if parityBit then localA ε₁ p * localA ε₂ p else 1
private def localS (parityBit : Bool) (p : ℕ) : ℕ := if parityBit then p else 1
private def localJ2 (parityBit ε₁ ε₂ : Bool) (p : ℕ) : ℕ :=
  if !parityBit && ε₁ && ε₂ then p else 1

theorem first_poisson_local_scale_identity
    (parityBit ε₁ ε₂ : Bool) (p : ℕ) :
    localC parityBit ε₁ ε₂ p * localCorrectionE parityBit ε₁ ε₂ p *
        (localJ2 parityBit ε₁ ε₂ p) ^ 2 =
      localA ε₁ p * localA ε₂ p * localS parityBit p := by
  cases parityBit <;> cases ε₁ <;> cases ε₂ <;>
    simp [localC, localCorrectionE, localJ2, localS, localA,
      localE, bit,
      show (1 : ZMod 6) ≠ 0 by decide,

      show (3 : ZMod 6) ≠ 0 by decide,
      ] <;> ring_nf <;>
      (intro h; exfalso; revert h; decide)

theorem first_poisson_global_scale_identity
    (P : Finset ℕ) (parityBit ε₁ ε₂ : ℕ → Bool) :
    (∏ p ∈ P, localC (parityBit p) (ε₁ p) (ε₂ p) p) *
      (∏ p ∈ P, localCorrectionE (parityBit p) (ε₁ p) (ε₂ p) p) *
      (∏ p ∈ P, localJ2 (parityBit p) (ε₁ p) (ε₂ p) p) ^ 2 =
    (∏ p ∈ P, localA (ε₁ p) p) *
      (∏ p ∈ P, localA (ε₂ p) p) *
      (∏ p ∈ P, localS (parityBit p) p) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    simp only [Finset.prod_insert hp]
    calc
      (localC (parityBit p) (ε₁ p) (ε₂ p) p *
          ∏ q ∈ P, localC (parityBit q) (ε₁ q) (ε₂ q) q) *
        (localCorrectionE (parityBit p) (ε₁ p) (ε₂ p) p *
          ∏ q ∈ P, localCorrectionE (parityBit q) (ε₁ q) (ε₂ q) q) *
        (localJ2 (parityBit p) (ε₁ p) (ε₂ p) p *
          ∏ q ∈ P, localJ2 (parityBit q) (ε₁ q) (ε₂ q) q) ^ 2 =
        (localC (parityBit p) (ε₁ p) (ε₂ p) p *
          localCorrectionE (parityBit p) (ε₁ p) (ε₂ p) p *
          localJ2 (parityBit p) (ε₁ p) (ε₂ p) p ^ 2) *
        ((∏ q ∈ P, localC (parityBit q) (ε₁ q) (ε₂ q) q) *
          (∏ q ∈ P, localCorrectionE (parityBit q) (ε₁ q) (ε₂ q) q) *
          (∏ q ∈ P, localJ2 (parityBit q) (ε₁ q) (ε₂ q) q) ^ 2) := by ring
      _ = (localA (ε₁ p) p * localA (ε₂ p) p * localS (parityBit p) p) *
        ((∏ q ∈ P, localA (ε₁ q) q) *
          (∏ q ∈ P, localA (ε₂ q) q) *
          (∏ q ∈ P, localS (parityBit q) q)) := by
        rw [first_poisson_local_scale_identity, ih]
      _ = (localA (ε₁ p) p * ∏ q ∈ P, localA (ε₁ q) q) *
          (localA (ε₂ p) p * ∏ q ∈ P, localA (ε₂ q) q) *
          (localS (parityBit p) p * ∏ q ∈ P, localS (parityBit q) q) := by ring

end PoissonFirstLocal

end

end OAI

namespace OAI

noncomputable section

open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical

namespace TraceLambdaPhase

open EisensteinEmbedding ConcreteTraceCRT Complex
open scoped ComplexConjugate

theorem eisLam_sq : eisLam ^ 2 = (-3 : ℂ) := by
  change (1 + 2 * omega3) ^ 2 = -3
  linear_combination 4 * omega3_sq

theorem exp_minus_four_pi_div_three :
    Complex.exp (-(4 : ℂ) * Real.pi * Complex.I / 3) = omega3 := by
  have hshift : Complex.exp (-(4 : ℂ) * Real.pi * Complex.I / 3) =
      Complex.exp ((2 : ℂ) * Real.pi * Complex.I / 3) := by
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨-1, ?_⟩
    push_cast
    ring
  rw [hshift]
  have harg : ((2 : ℂ) * Real.pi * Complex.I / 3) =
      (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I]
  have htwo : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [htwo, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  unfold omega3
  push_cast
  ring

theorem breveE_traceLambda_square :
    ShortDraftTrace.breveE (1 / (eisLam * eisLam)) = omega3 := by
  have harg : (1 : ℂ) / (eisLam * eisLam) = -(1 : ℂ) / 3 := by
    rw [← pow_two, eisLam_sq]
    ring
  rw [harg]
  change Complex.exp (2 * Real.pi * Complex.I *
    ((-(1 : ℂ) / 3) + conj (-(1 : ℂ) / 3))) = omega3
  have hconj : conj (-(1 : ℂ) / 3) = -(1 : ℂ) / 3 := by
    simp only [map_div₀, map_neg, map_one, map_ofNat]
  rw [hconj]
  convert exp_minus_four_pi_div_three using 1 ; ring_nf

end TraceLambdaPhase

namespace ActualEisensteinCubic

open EisensteinEmbedding ConcreteTraceCRT ConcreteBreveE TraceLambdaPhase

theorem traceLambda_ne_zero : traceLambda ≠ 0 := by
  intro h
  have hh := congrArg eisEmbedding h
  rw [eisEmbedding_traceLambda, map_zero] at hh
  exact eisLam_ne_zero hh

private theorem traceLambda_span_eq_lambda :
    Ideal.span {traceLambda} = Ideal.span {lambda} := by
  rw [traceLambda_eq_unit_mul_lambda]
  exact Ideal.span_singleton_mul_left_unit neg_omega_isUnit lambda

theorem traceLambda_quotient_card :
    Nat.card (O ⧸ Ideal.span {traceLambda}) = 3 := by
  rw [traceLambda_span_eq_lambda]
  exact ActualEisensteinSieve.lambda_card

private theorem traceLambda_quotient_maximal :
    (Ideal.span {traceLambda}).IsMaximal := by
  rw [traceLambda_span_eq_lambda]
  exact ActualEisensteinSieve.lambda_maximal

noncomputable def quadraticGammaTraceLambda : ℂ := by
  let c : O := traceLambda
  let hc : c ≠ 0 := traceLambda_ne_zero
  letI : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
  letI : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
  let ψ := eisTraceModChar ShortDraftTrace.breveE breveE_period_coordinates c hc
  exact (∑ x : O ⧸ Ideal.span {c}, ψ (x ^ 2)) / (‖eisEmbedding c‖ : ℂ)

theorem quadraticGammaTraceLambda_eq_I : quadraticGammaTraceLambda = Complex.I := by
  let c : O := traceLambda
  let hc : c ≠ 0 := traceLambda_ne_zero
  let : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
  let : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
  let ψ := eisTraceModChar ShortDraftTrace.breveE breveE_period_coordinates c hc
  have hcard : Fintype.card (O ⧸ Ideal.span {c}) = 3 := by
    simpa only [Nat.card_eq_fintype_card] using traceLambda_quotient_card
  let e : ZMod 3 ≃+* (O ⧸ Ideal.span {c}) :=
    ZMod.ringEquivOfPrime _ Nat.prime_three hcard
  have hphase : ψ 1 = omega3 := by
    change ShortDraftTrace.breveE
      (eisEmbedding 1 / (eisEmbedding c * eisLam)) = omega3
    rw [map_one, show eisEmbedding c = eisLam from eisEmbedding_traceLambda]
    exact breveE_traceLambda_square
  have hsum : (∑ x : O ⧸ Ideal.span {c}, ψ (x ^ 2)) = 1 + 2 * omega3 := by
    have hreindex := (e.toEquiv.sum_comp (fun x : O ⧸ Ideal.span {c} => ψ (x ^ 2))).symm
    rw [hreindex]
    have hfin : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [hfin]
    rw [Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
      Finset.sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))),
      Finset.sum_singleton]
    have h2sq : (2 : ZMod 3) ^ 2 = 1 := by decide
    have he2 : e (2 : ZMod 3) ^ 2 = 1 := by
      rw [← map_pow, h2sq, map_one]
    change ψ (e (0 : ZMod 3) ^ 2) +
      (ψ (e (1 : ZMod 3) ^ 2) + ψ (e (2 : ZMod 3) ^ 2)) =
        1 + 2 * omega3
    simp only [map_zero, map_one, zero_pow (by decide : 2 ≠ 0),
      one_pow, he2, map_zero_eq_one, hphase]
    ring
  have hLam : eisLam = (Real.sqrt 3 : ℝ) * Complex.I := by
    unfold eisLam omega3
    ring
  have hnorm : ‖eisEmbedding c‖ = Real.sqrt 3 := by
    rw [show eisEmbedding c = eisLam from eisEmbedding_traceLambda, hLam,
      norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 (by norm_num))]
  unfold quadraticGammaTraceLambda
  change (∑ x : O ⧸ Ideal.span {c}, ψ (x ^ 2)) /
      (‖eisEmbedding c‖ : ℂ) = Complex.I
  rw [hsum, hnorm]
  change eisLam / ((Real.sqrt 3 : ℝ) : ℂ) = Complex.I
  rw [hLam]
  field_simp

end ActualEisensteinCubic

namespace PoissonFirstLocal
open scoped Classical

def quotientUnitMask {R : Type*} [CommRing R] (z : R) : ℂ :=
  if IsUnit z then 1 else 0

private theorem quotientUnitMask_mul {R : Type*} [CommRing R]
    (a b : R) :
    quotientUnitMask (a * b) =
      quotientUnitMask a * quotientUnitMask b := by
  classical
  by_cases ha : IsUnit a <;> by_cases hb : IsUnit b <;>
    simp [quotientUnitMask, (Commute.all a b).isUnit_mul_iff, ha, hb]

def oldFactorRing {R : Type*} [CommRing R]
    (side parityBit ε₁ ε₂ : Bool) (z : R) (χ : MulChar R ℂ) : ℂ :=
  let q := χ z
  quotientUnitMask z * q ^ (4 * bit (if side then ε₂ else ε₁)) *
    q ^ (if side then cExp₂ parityBit ε₁ ε₂ else cExp₁ parityBit ε₁ ε₂) *
    q ^ EExp parityBit ε₁ ε₂

def newFactorRing {R : Type*} [CommRing R]
    (parityBit ε₁ ε₂ : Bool) (z : R) (χ : MulChar R ℂ) : ℂ :=
  if retained parityBit ε₁ ε₂ then (χ z) ^ 4 else quotientUnitMask z

theorem first_local_identity_ring {R : Type*} [CommRing R]
    (side parityBit ε₁ ε₂ : Bool)
    (z : R) (χ : MulChar R ℂ) (hχ : χ ^ 6 = 1) :
    oldFactorRing side parityBit ε₁ ε₂ z χ =
      newFactorRing parityBit ε₁ ε₂ z χ := by
  let q := χ z
  by_cases hu : IsUnit z
  · have h6 : q ^ 6 = 1 := by
      dsimp [q]
      rw [← MulChar.pow_apply' χ (by decide : 6 ≠ 0), hχ]
      simp [MulChar.one_apply, hu]
    have hmask : quotientUnitMask z = 1 := by
      simp [quotientUnitMask, hu]
    change quotientUnitMask z * q ^ (4 * bit (if side then ε₂ else ε₁)) *
      q ^ (if side then cExp₂ parityBit ε₁ ε₂ else cExp₁ parityBit ε₁ ε₂) *
      q ^ EExp parityBit ε₁ ε₂ =
        (if retained parityBit ε₁ ε₂ then q ^ 4 else quotientUnitMask z)
    rw [hmask, one_mul, ← pow_add, ← pow_add]
    cases side
    · change q ^ (totalExp₁ parityBit ε₁ ε₂) =
        (if retained parityBit ε₁ ε₂ then q ^ 4 else 1)
      rw [pow_eq_pow_mod _ h6, (exponent_table parityBit ε₁ ε₂).1]
      split_ifs <;> simp
    · change q ^ (totalExp₂ parityBit ε₁ ε₂) =
        (if retained parityBit ε₁ ε₂ then q ^ 4 else 1)
      rw [pow_eq_pow_mod _ h6, (exponent_table parityBit ε₁ ε₂).2]
      split_ifs <;> simp
  · have hz : q = 0 := MulChar.map_nonunit χ hu
    simp [oldFactorRing, newFactorRing, quotientUnitMask, hu]

theorem first_prime_product_identity_ring
    {R : Type*} [CommRing R]
    (side : Bool) (P : Finset R)
    (parityBit ε₁ ε₂ : R → Bool)
    (χ : MulChar R ℂ) (hχ : χ ^ 6 = 1) :
    (∏ z ∈ P, oldFactorRing side (parityBit z) (ε₁ z) (ε₂ z) z χ) =
      (χ (∏ z ∈ P with retained (parityBit z) (ε₁ z) (ε₂ z), z)) ^ 4 *
      quotientUnitMask
        (∏ z ∈ P with ¬retained (parityBit z) (ε₁ z) (ε₂ z), z) := by
  classical
  calc
    (∏ z ∈ P, oldFactorRing side (parityBit z) (ε₁ z) (ε₂ z) z χ) =
      ∏ z ∈ P, newFactorRing (parityBit z) (ε₁ z) (ε₂ z) z χ := by
        apply Finset.prod_congr rfl
        intro z hz
        exact first_local_identity_ring side (parityBit z) (ε₁ z) (ε₂ z) z χ hχ
    _ = (∏ z ∈ P with retained (parityBit z) (ε₁ z) (ε₂ z),
          (χ z) ^ 4) *
        (∏ z ∈ P with ¬retained (parityBit z) (ε₁ z) (ε₂ z),
          quotientUnitMask z) := by
        simp only [newFactorRing]
        exact Finset.prod_ite _ _
    _ = _ := by
      have hchar (S : Finset R) :
          (∏ z ∈ S, (χ z) ^ 4) = (χ (∏ z ∈ S, z)) ^ 4 := by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert z S hz ih => simp [hz, ih, map_mul, mul_pow]
      have hmask (S : Finset R) :
          (∏ z ∈ S, quotientUnitMask z) =
            quotientUnitMask (∏ z ∈ S, z) := by
        induction S using Finset.induction_on with
        | empty => simp [quotientUnitMask]
        | @insert z S hz ih =>
            simp [hz, ih, quotientUnitMask_mul]
      rw [hchar, hmask]

end PoissonFirstLocal

namespace ActualEisensteinCubic

section

open EisensteinEmbedding ConcreteTraceCRT ConcreteBreveE TraceLambdaPhase

noncomputable def quadraticGammaNegTraceLambda : ℂ := by
  let c : O := -traceLambda
  let hc : c ≠ 0 := neg_ne_zero.mpr traceLambda_ne_zero
  letI : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
  letI : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
  let ψ := eisTraceModChar ShortDraftTrace.breveE breveE_period_coordinates c hc
  exact (∑ x : O ⧸ Ideal.span {c}, ψ (x ^ 2)) / (‖eisEmbedding c‖ : ℂ)

theorem quadraticGammaNegTraceLambda_eq_neg_I :
    quadraticGammaNegTraceLambda = -Complex.I := by
  let c : O := -traceLambda
  let hc : c ≠ 0 := neg_ne_zero.mpr traceLambda_ne_zero
  let : Finite (O ⧸ Ideal.span {c}) := finite_quotient_span hc
  let : Fintype (O ⧸ Ideal.span {c}) := Fintype.ofFinite _
  let ψ := eisTraceModChar ShortDraftTrace.breveE breveE_period_coordinates c hc
  have hspan : Ideal.span {c} = Ideal.span {traceLambda} := by
    change Ideal.span {-traceLambda} = Ideal.span {traceLambda}
    rw [show -traceLambda = (-1 : O) * traceLambda by ring]
    exact Ideal.span_singleton_mul_left_unit isUnit_neg_one traceLambda
  have hcard : Fintype.card (O ⧸ Ideal.span {c}) = 3 := by
    have hcardNat : Nat.card (O ⧸ Ideal.span {c}) = 3 := by
      rw [hspan]
      exact traceLambda_quotient_card
    simpa only [Nat.card_eq_fintype_card] using hcardNat
  let e : ZMod 3 ≃+* (O ⧸ Ideal.span {c}) :=
    ZMod.ringEquivOfPrime _ Nat.prime_three hcard
  have hphase : ψ 1 = omega3⁻¹ := by
    change ShortDraftTrace.breveE
      (eisEmbedding 1 / (eisEmbedding c * eisLam)) = omega3⁻¹
    rw [map_one, show eisEmbedding c = -eisLam by
      simp only [c, map_neg, eisEmbedding_traceLambda]]
    have harg : (1 : ℂ) / (-eisLam * eisLam) =
        -((1 : ℂ) / (eisLam * eisLam)) := by ring
    rw [harg, ShortDraftTrace.breveE.map_neg_eq_inv,
      breveE_traceLambda_square]
  have hsum : (∑ x : O ⧸ Ideal.span {c}, ψ (x ^ 2)) =
      1 + 2 * omega3⁻¹ := by
    have hreindex := (e.toEquiv.sum_comp (fun x : O ⧸ Ideal.span {c} => ψ (x ^ 2))).symm
    rw [hreindex]
    have hfin : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [hfin]
    rw [Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
      Finset.sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))),
      Finset.sum_singleton]
    have h2sq : (2 : ZMod 3) ^ 2 = 1 := by decide
    have he2 : e (2 : ZMod 3) ^ 2 = 1 := by
      rw [← map_pow, h2sq, map_one]
    change ψ (e (0 : ZMod 3) ^ 2) +
      (ψ (e (1 : ZMod 3) ^ 2) + ψ (e (2 : ZMod 3) ^ 2)) =
        1 + 2 * omega3⁻¹
    simp only [map_zero, map_one, zero_pow (by decide : 2 ≠ 0),
      one_pow, he2, map_zero_eq_one, hphase]
    ring
  have hωcube : omega3 ^ 3 = 1 := by
    linear_combination (omega3 - 1) * omega3_sq
  have hωinv : omega3⁻¹ = omega3 ^ 2 := by
    apply inv_eq_of_mul_eq_one_right
    simpa only [← pow_succ'] using hωcube
  have hsumval : 1 + 2 * omega3⁻¹ = -eisLam := by
    rw [hωinv]
    dsimp [eisLam]
    linear_combination 2 * omega3_sq
  have hLam : eisLam = (Real.sqrt 3 : ℝ) * Complex.I := by
    unfold eisLam omega3
    ring
  have hnorm : ‖eisEmbedding c‖ = Real.sqrt 3 := by
    rw [show eisEmbedding c = -eisLam by
      simp only [c, map_neg, eisEmbedding_traceLambda], norm_neg, hLam,
      norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 (by norm_num))]
  unfold quadraticGammaNegTraceLambda
  change (∑ x : O ⧸ Ideal.span {c}, ψ (x ^ 2)) /
      (‖eisEmbedding c‖ : ℂ) = -Complex.I
  rw [hsum, hsumval, hnorm, hLam]
  field_simp

end

noncomputable def finiteSquarefreeRow
    {ι : Type*} (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
    (hgood : ∀ i, lambda ∉ P i) (S : Finset ι) (u : O) : ℂ :=
  ∏ i ∈ S, canonicalSextic (P i) (hgood i) (Ideal.Quotient.mk (P i) u)

theorem finiteSquarefreeRow_sixth_power
    {ι : Type*} (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
    (hgood : ∀ i, lambda ∉ P i) (S : Finset ι) (a : O) :
    finiteSquarefreeRow P hgood S (a ^ 6) =
      if ∃ i ∈ S, a ∈ P i then 0 else 1 := by
  classical
  simp only [finiteSquarefreeRow]
  by_cases hex : ∃ i ∈ S, a ∈ P i
  · obtain ⟨i, hi, hai⟩ := hex
    rw [ite_eq_left ⟨i, hi, hai⟩]
    apply Finset.prod_eq_zero hi
    rw [canonicalSextic_sixth_power_mask]
    simp [hai]
  · rw [ite_eq_right hex]
    apply Finset.prod_eq_one
    intro i hi
    rw [canonicalSextic_sixth_power_mask]
    simp [show a ∉ P i by intro hai; exact hex ⟨i, hi, hai⟩]

theorem finiteSquarefreeRow_difference
    {ι N : Type*} [DecidableEq N]
    (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
    (hgood : ∀ i, lambda ∉ P i)
    (columns : Finset N) (support : N → Finset ι)
    (weight : N → ℂ) (a : O) :
    (∑ n ∈ columns, weight n) -
      (∑ n ∈ columns,
        weight n * finiteSquarefreeRow P hgood (support n) (a ^ 6)) =
      ∑ n ∈ columns.filter (fun n => ∃ i ∈ support n, a ∈ P i), weight n := by
  classical
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  rw [finiteSquarefreeRow_sixth_power]
  by_cases h : ∃ i ∈ support n, a ∈ P i <;> simp [h]

theorem finiteSquarefreeRow_difference_norm
    {ι N : Type*} [DecidableEq N]
    (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
    (hgood : ∀ i, lambda ∉ P i)
    (columns : Finset N) (support : N → Finset ι)
    (weight : N → ℂ) (a : O) :
    ‖(∑ n ∈ columns, weight n) -
      (∑ n ∈ columns,
        weight n * finiteSquarefreeRow P hgood (support n) (a ^ 6))‖ ≤
      ∑ n ∈ columns.filter (fun n => ∃ i ∈ support n, a ∈ P i), ‖weight n‖ := by
  rw [finiteSquarefreeRow_difference]
  exact norm_sum_le _ _

theorem first_local_identity_canonicalSextic
    (P : Ideal O) [P.IsMaximal] (hgood : lambda ∉ P)
    (side parityBit ε₁ ε₂ : Bool) (z : O ⧸ P) :
    PoissonFirstLocal.oldFactorRing side parityBit ε₁ ε₂ z
        (canonicalSextic P hgood) =
      PoissonFirstLocal.newFactorRing parityBit ε₁ ε₂ z
        (canonicalSextic P hgood) := by
  exact PoissonFirstLocal.first_local_identity_ring
    side parityBit ε₁ ε₂ z (canonicalSextic P hgood)
    (canonicalSextic_pow_six P hgood)

theorem first_prime_product_canonicalSextic
    (P : Ideal O) [P.IsMaximal] (hgood : lambda ∉ P)
    (S : Finset (O ⧸ P))
    (parityBit ε₁ ε₂ : O ⧸ P → Bool) (side : Bool) :
    (∏ z ∈ S,
      PoissonFirstLocal.oldFactorRing side
        (parityBit z) (ε₁ z) (ε₂ z) z
        (canonicalSextic P hgood)) =
      (canonicalSextic P hgood
        (∏ z ∈ S with
          PoissonFirstLocal.retained (parityBit z) (ε₁ z) (ε₂ z), z)) ^ 4 *
      PoissonFirstLocal.quotientUnitMask
        (∏ z ∈ S with
          ¬PoissonFirstLocal.retained (parityBit z) (ε₁ z) (ε₂ z), z) := by
  exact PoissonFirstLocal.first_prime_product_identity_ring side S
    parityBit ε₁ ε₂ (canonicalSextic P hgood)
    (canonicalSextic_pow_six P hgood)

end ActualEisensteinCubic

namespace AnalyticBridge

theorem first_poisson_y_ball_of_scale_identity
    (L B F K A1 A2 C d c E s J2 J h y Y : ℝ)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hK : 0 < K) (hA1 : 0 < A1) (hA2 : 0 < A2)
    (hC : 0 < C) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hE : 0 ≤ E) (hs : 0 ≤ s) (hJ2 : 1 ≤ J2)
    (hJ : J = s * J2) (hJpos : 0 < J)
    (hJdyad : J ≤ B ^ 2) (hh : 0 ≤ h)
    (hscale : c * E * J2 ^ 2 = A1 * A2 * s)
    (hfrequency : h ≤ L ^ 2 * c * d / (K * A1 * A2 * C ^ 2))
    (hy : y ≤ h * F ^ 2 * E)
    (hY : Y = L ^ 2 * B ^ 4 * F ^ 2 * d / (K * C ^ 2 * J)) :
    y ≤ Y := by
  have hdenA : A1 * A2 ≠ 0 := (mul_pos hA1 hA2).ne'
  have hdenJ2 : J2 ^ 2 ≠ 0 := by positivity
  have hratioeq : c * E / (A1 * A2) = s / J2 ^ 2 := by
    apply (div_eq_div_iff hdenA hdenJ2).mpr
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hscale
  have hratio := first_poisson_local_ratio_bound c E A1 A2 s J2 J B
    hc hE hA1 hA2 hs hJ2 hB hJ hJpos hJdyad hratioeq
  exact first_poisson_y_ball L B F K A1 A2 C d c E J h y Y
    hL hB hF hK hA1 hA2 hC hd hc hE hJpos hh
    hfrequency hy hratio hY

end AnalyticBridge

namespace ShortDraftCusp

variable {R : Type*} [CommRing R]

private def cuspMatrix (a b c d : R) : Matrix (Fin 2) (Fin 2) R := !![a,b;c,d]
private def unramifiedH (u : R) : Matrix (Fin 2) (Fin 2) R := U u * E
private def unramifiedHInv (u : R) : Matrix (Fin 2) (Fin 2) R := !![0,1;-1,u]

theorem A3_principal_matrix (a b c d : R) :
    cuspMatrix a b c d * (1 : Matrix (Fin 2) (Fin 2) R) =
      !![a,b;c,d] := by
  simp [cuspMatrix]

theorem A3_ramified_inverse (u : R) :
    L u * L (-u) = (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [lower_add]
  simp [L, Matrix.one_fin_two]

theorem A3_ramified_inverse_left (u : R) :
    L (-u) * L u = (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [lower_add]
  simp [L, Matrix.one_fin_two]

theorem A3_ramified_matrix (a b c d u : R) :
    cuspMatrix a b c d * L (-u) =
      !![a - u * b,b;c - u * d,d] := by
  simp [cuspMatrix, L, mul_comm, sub_eq_add_neg]

theorem A3_unramified_H (u : R) :
    unramifiedH u = !![u,-1;1,0] := by
  simp [unramifiedH, U, E]

theorem A3_unramified_inverse_right (u : R) :
    unramifiedH u * unramifiedHInv u =
      (1 : Matrix (Fin 2) (Fin 2) R) := by
  simp [unramifiedH, unramifiedHInv, U, E, Matrix.one_fin_two]

theorem A3_unramified_inverse_left (u : R) :
    unramifiedHInv u * unramifiedH u =
      (1 : Matrix (Fin 2) (Fin 2) R) := by
  simp [unramifiedH, unramifiedHInv, U, E, Matrix.one_fin_two]

theorem A3_unramified_matrix (a b c d u : R) :
    cuspMatrix a b c d * unramifiedHInv u =
      !![-b,a + u * b;-d,c + u * d] := by
  simp [cuspMatrix, unramifiedHInv, mul_comm]

theorem A3_ramified_det_relation (a b c d u : R)
    (hdet : a * d - b * c = 1) :
    a * (c - u * d) - c * (a - u * b) = -u := by
  calc
    a * (c - u * d) - c * (a - u * b) =
        -u * (a * d - b * c) := by ring
    _ = -u := by rw [hdet]; ring

theorem A3_ramified_reciprocity_congr (a b cprime d u : R)
    (hdet : a * d - b * (u * cprime) = 1) :
    (a - u * b) * cprime = 1 + a * (cprime - d) := by
  calc
    (a - u * b) * cprime =
        a * cprime + (a * d - b * (u * cprime)) - a * d := by ring
    _ = 1 + a * (cprime - d) := by rw [hdet]; ring

theorem A3_unramified_det_relation (a b c d : R)
    (hdet : a * d - b * c = 1) :
    (-b) * c = 1 - a * d := by linear_combination hdet

theorem A3_unramified_inverse_congr (a b c d : R)
    (hdet : a * d - b * c = 1) :
    a * d = 1 + b * c := by linear_combination hdet

end ShortDraftCusp

namespace ActualEisensteinCubic

open EisensteinEmbedding ConcreteTraceCRT Complex

theorem breveE_quarter_trace (a b : ℤ) :
    ShortDraftTrace.breveE
      ((((a : ℂ) + (b : ℂ) * omega3) / eisLam) / 4) =
      Complex.I ^ b := by
  have htrace := ShortDraftTrace.trace_div_lam omega3 omega3_sq
    ShortDraftTrace.omega_conj a b
  have hconj : ∀ z : ℂ, star (z / 4) = star z / 4 := by
    intro z
    simp
  change Complex.exp (2 * Real.pi * Complex.I *
    (((((a : ℂ) + (b : ℂ) * omega3) / eisLam) / 4) +
      star (((((a : ℂ) + (b : ℂ) * omega3) / eisLam) / 4)))) = _
  rw [hconj]
  have hL : ((a : ℂ) + (b : ℂ) * omega3) / eisLam +
      star (((a : ℂ) + (b : ℂ) * omega3) / eisLam) = (b : ℂ) := by
    simpa only [eisLam, Complex.star_def] using htrace
  have harg : 2 * Real.pi * Complex.I *
      (((((a : ℂ) + (b : ℂ) * omega3) / eisLam) / 4) +
        (star (((a : ℂ) + (b : ℂ) * omega3) / eisLam)) / 4) =
      (b : ℂ) * (Real.pi / 2 * Complex.I) := by
    rw [← add_div, hL]
    ring
  rw [harg, Complex.exp_int_mul, Complex.exp_pi_div_two_mul_I]

noncomputable def breveGaussianFourTerms (a b : ℤ) : ℂ :=
  let c : ℂ := (a : ℂ) + (b : ℂ) * omega3
  (ShortDraftTrace.breveE (0 : ℂ) +
      ShortDraftTrace.breveE (((-c) / eisLam) / 4) +
      ShortDraftTrace.breveE (((-c * omega3 ^ 2) / eisLam) / 4) +
      ShortDraftTrace.breveE (((-c * (1 + omega3) ^ 2) / eisLam) / 4)) / 2

theorem breveGaussianFourTerms_formula (a b : ℤ) :
    breveGaussianFourTerms a b =
      (1 + Complex.I ^ (-b) + Complex.I ^ a + Complex.I ^ (b-a)) / 2 := by
  let c : ℂ := (a : ℂ) + (b : ℂ) * omega3
  have hfirst : ShortDraftTrace.breveE (((-c) / eisLam) / 4) =
      Complex.I ^ (-b) := by
    have hc : -c = ((-a : ℤ) : ℂ) + ((-b : ℤ) : ℂ) * omega3 := by
      dsimp [c]
      push_cast
      ring
    rw [hc]
    exact breveE_quarter_trace (-a) (-b)
  have hsecond : ShortDraftTrace.breveE
      (((-c * omega3 ^ 2) / eisLam) / 4) = Complex.I ^ a := by
    have hc : -c * omega3 ^ 2 = ((a-b : ℤ) : ℂ) + (a : ℂ) * omega3 := by
      dsimp [c]
      push_cast
      linear_combination -(a : ℂ) * omega3_sq -
        (b : ℂ) * (omega3 - 1) * omega3_sq
    rw [hc]
    exact breveE_quarter_trace (a-b) a
  have hthird : ShortDraftTrace.breveE
      (((-c * (1 + omega3) ^ 2) / eisLam) / 4) =
      Complex.I ^ (b-a) := by
    have hω : (1 + omega3) ^ 2 = omega3 := by
      linear_combination omega3_sq
    have hc : -c * (1 + omega3) ^ 2 =
        (b : ℂ) + ((b-a : ℤ) : ℂ) * omega3 := by
      rw [hω]
      dsimp [c]
      push_cast
      linear_combination -(b : ℂ) * omega3_sq
    rw [hc]
    exact breveE_quarter_trace b (b-a)
  dsimp [breveGaussianFourTerms]
  rw [hfirst, hsecond, hthird]
  simp only [map_zero_eq_one]

end ActualEisensteinCubic

end

end OAI
