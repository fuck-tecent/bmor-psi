import Conjectures.Goldbach.AlreadFourTerm.Higher.HeightFramework
import Conjectures.Goldbach.AlreadFourTerm.Abc.WittCoordinates

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 Lean4 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/-! 按数域次数归一化根基与高度，估计多项式在有限素位的贡献。 -/

/- P.M15746 · PolynomialValueRadicals.CoeffLePow -/
section
noncomputable section
namespace Corollaries
open Polynomial
theorem w824009 {A B f: ℤ[X]} (hf: f ≠ 0) (hAB: A*B = f) {e H: ℕ} (he: f.natDegree ≤ e)
    (hH: ∀ i, |f.coeff i| ≤ (H: ℤ)) (i: ℕ): |A.coeff i| ≤ ((2^e*(e+1)*H: ℕ): ℤ) := by
  set v := Int.castRingHom ℂ
  have w573381: Function.Injective v := Int.cast_injective
  have hA: A ≠ 0 := by rintro rfl; exact hf (by simp [← hAB])
  have hB: B ≠ 0 := by rintro rfl; exact hf (by simp [← hAB])
  have hL0: 1 ≤ (B.map v).mahlerMeasure := by
    apply one_le_mahlerMeasure_of_one_le_norm_leadingCoeff
    rw [leadingCoeff_map_of_injective w573381]
    have: (1: ℤ) ≤ |B.leadingCoeff| := Int.one_le_abs (leadingCoeff_ne_zero.mpr hB)
    simpa [v, Complex.norm_intCast] using (show (1: ℝ) ≤ |(B.leadingCoeff: ℝ)| by exact_mod_cast this)
  have h1 := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i (A.map v) (B.map v) hL0
  rw [← Polynomial.map_mul, hAB, natDegree_map_eq_of_injective w573381, coeff_map] at h1
  have hM: (f.map v).mahlerMeasure ≤ ((e+1)*H: ℕ) := by
    refine (mahlerMeasure_le_sum_norm_coeff _).trans ?_
    rw [Polynomial.sum_def, support_map_of_injective _ w573381]
    calc ∑ n ∈ f.support, ‖(f.map v).coeff n‖ ≤ ∑ _n ∈ f.support, (H: ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [coeff_map]
          simpa [v, Complex.norm_intCast] using (show |(f.coeff n: ℝ)| ≤ H by exact_mod_cast hH n)
      _ ≤ ((e+1)*H: ℕ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have: f.support.card ≤ e+1 := f.card_supp_le_succ_natDegree.trans (by omega)
          push_cast
          gcongr
          exact_mod_cast this
  have hL1: A.natDegree ≤ e := by
    have := natDegree_mul hA hB
    rw [hAB] at this
    omega
  have hch: (A.natDegree.choose i: ℝ) ≤ 2^e := by
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hL1)
  have h2: ‖(v (A.coeff i))‖ ≤ 2^e*(((e+1)*H: ℕ): ℝ) :=
    h1.trans (mul_le_mul hch hM (mahlerMeasure_nonneg _) (by positivity))
  have h3: |(A.coeff i: ℝ)| ≤ ((2^e*(e+1)*H: ℕ): ℝ) := by
    simpa [v, Complex.norm_intCast, mul_assoc] using h2
  exact_mod_cast h3
end Corollaries
end
end

/- P.M42899 · PowerFreeValueCounts.CastRingHomSeparableCondition -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
def w372658 {F: Type} [Field F] [NumberField F] (f: ℚ[X]) (x: F): ℝ :=
  (∑ᶠ (v: HeightOneSpectrum (𝓞 F)) (_: 1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F
def w958199 (F: Type) [Field F] [NumberField F] (f: ℚ[X]) (ε C: ℝ): Prop :=
  ∀ x: F, aeval x f ≠ 0 → ((f.natDegree: ℝ) - 1 - ε)*ht x ≤ w372658 f x+C
def IsAlgClosedCharZeroCondition (f: ℚ[X]) (d: ℕ) (ε: ℝ) (err: ℝ → ℝ): Prop :=
  ∀ (F: Type) [Field F] [NumberField F], finrank ℚ F = d → w958199 F f ε (err (log |(discr F: ℝ)|))
def w194214: Prop :=
  ∀ f: ℚ[X], f.Separable → ∀ d: ℕ, ∀ ε > (0: ℝ), ∃ A: ℝ, IsAlgClosedCharZeroCondition f d ε (fun L => A*(1+L))
def w814531: Prop :=
  ∀ f: ℚ[X], f.Separable → ∀ d: ℕ, ∀ ε > (0: ℝ), ∃ C: ℝ, IsAlgClosedCharZeroCondition f d ε (fun L => L / d+C)
def w607939 (F: Type) [Field F] [NumberField F]: Prop :=
  ∀ ε > (0: ℝ), ∃ C: ℝ, ∀ x: F, x ≠ 0 → x ≠ 1 → ht x ≤ (1+ε)*logarithmicRadical x+C
def w368095 (F: Type) [Field F] [NumberField F]: Prop :=
  ∀ f: ℚ[X], f.Separable → ∀ ε > (0: ℝ), ∃ C: ℝ, w958199 F f ε C
def w808530 (f: ℤ[X]) (a b: ℤ): ℤ :=
  ∑ i ∈ Finset.range (f.natDegree+1), f.coeff i*a^i*b^(f.natDegree - i)
def w043987: Prop :=
  ∀ f: ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0: ℝ), ∃ c > (0: ℝ), ∀ a b: ℤ, IsCoprime a b →
    b*w808530 f a b ≠ 0 →
      c*max |(a: ℝ)| |(b: ℝ)| ^ ((f.natDegree: ℝ) - 1 - ε) ≤ (naturalRadical (b*w808530 f a b).natAbs: ℝ)
end Corollaries
end
end

/- P.M95130 · PolynomialValueRadicals.QualitativeNaturalAbcCondition -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
def w152246: Prop := Uniform → w194214
def w366731: Prop := w162257 → w814531
def w568676: Prop := ∀ (F: Type) [Field F] [NumberField F], w607939 F → w368095 F
def w686732: Prop := w194214 → w043987
def w643302 (F: Type) [Field F] [NumberField F] (δ B: ℝ): Prop :=
  ∀ y: F, y ≠ 0 → y ≠ 1 → ht y ≤ (1+δ)*(logarithmicRadical y+B)
def w734400 (f: ℚ[X]): Prop :=
  ∀ ε > (0: ℝ), ∃ δ > (0: ℝ), ∃ C: ℝ,
    ∀ (F: Type) [Field F] [NumberField F] (B: ℝ), w643302 F δ B → w958199 F f ε (B+C)
def w619906: Prop := ∀ f: ℚ[X], f.Separable → w734400 f
def w166684 {F: Type} [Field F] [NumberField F] (y: F): ℝ :=
  (∑ᶠ (v: HeightOneSpectrum (𝓞 F)) (_: v.valuation F y < 1), log (Ideal.absNorm v.asIdeal)) / finrank ℚ F
def w303577 (f: ℚ[X]): ℕ := {z: ℂ | aeval z f = 0 ∧ ∀ q: ℚ, (q: ℂ) ≠ z}.ncard
def w730685: Prop :=
  ∀ (F: Type) [Field F] [NumberField F] (δ B: ℝ), 0 ≤ δ → w643302 F δ B → -log 2 ≤ B
def w024095: Prop :=
  ∀ (F: Type) [Field F] [NumberField F] (y: F), y ≠ 0 → w166684 y ≤ ht y
def w813360: Prop :=
  ∀ p q: ℚ[X], IsCoprime p q → ∃ c: ℝ, ∀ (F: Type) [Field F] [NumberField F] (x: F), aeval x q ≠ 0 →
    |ht (aeval x p / aeval x q) - ((max p.natDegree q.natDegree: ℕ): ℝ)*ht x| ≤ c
def w715564: Prop :=
  ∀ (F: Type) [Field F] [NumberField F] (n: ℕ), n ≠ 0 →
    (∑ᶠ (v: HeightOneSpectrum (𝓞 F)) (_: (n: 𝓞 F) ∈ v.asIdeal), log (Ideal.absNorm v.asIdeal)) / finrank ℚ F
      ≤ log n
def w585986: Prop :=
  ∀ f g: ℚ[X], f ≠ 0 → g ∣ f → ∀ ε: ℝ, ∃ C: ℝ, ∀ (F: Type) [Field F] [NumberField F] (B: ℝ),
    -log 2 ≤ B → w958199 F f ε B → w958199 F g ε (B+C)
def w680394: Prop :=
  ∀ l: Finset ℚ, 2 ≤ l.card → ∃ a c: ℚ → ℕ, (∀ i ∈ l, a i = 0 ∨ c i = 0) ∧
    (∏ i ∈ l, (X - Polynomial.C i)^a i).natDegree = (∏ i ∈ l, (X - Polynomial.C i)^c i).natDegree ∧
    (∏ i ∈ l, (X - Polynomial.C i)^a i) ≠ ∏ i ∈ l, (X - Polynomial.C i)^c i ∧
    ((∏ i ∈ l, (X - Polynomial.C i)^a i) - ∏ i ∈ l, (X - Polynomial.C i)^c i).natDegree+l.card =
      (∏ i ∈ l, (X - Polynomial.C i)^a i).natDegree+1
def w971506: Prop :=
  ∀ (c: ℚ) (l: Finset ℚ), c ≠ 0 → w734400 (Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i))
def w847558: Prop :=
  ∀ p g: ℚ[X], 1 ≤ p.natDegree → g.Separable → (∀ z: ℂ, aeval z (derivative p) = 0 → aeval (aeval z p) g = 0) →
    ∃ G: ℚ[X], g.comp p = derivative p*G ∧ G.Separable ∧ ∃ N: ℕ, g.comp p ∣ G^N
def w443743: Prop :=
  ∀ p g G: ℚ[X], 1 ≤ p.natDegree → g.comp p = derivative p*G → G ≠ 0 → (∃ N: ℕ, g.comp p ∣ G^N) →
    w734400 g → w734400 G
def w632361: Prop :=
  ∀ f: ℚ[X], f.Separable → w303577 f = 0 →
    ∃ (c: ℚ) (l: Finset ℚ), c ≠ 0 ∧ f = Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i)
def w150445: Prop :=
  ∀ f: ℚ[X], f.Separable → 0 < w303577 f → ∃ p g G: ℚ[X], 1 ≤ p.natDegree ∧ g.Separable ∧
    w303577 g < w303577 f ∧ g.comp p = derivative p*G ∧ G ≠ 0 ∧
    (∃ N: ℕ, g.comp p ∣ G^N) ∧ f ∣ G
def w554633: Prop :=
  w024095 → w813360 → w715564 → w730685 → w680394 → w971506
def w780265: Prop := w024095 → w813360 → w715564 → w585986
def w949175: Prop :=
  w024095 → w813360 → w715564 → w730685 → w443743
def w689424: Prop := w847558 → w150445
def w323832: Prop :=
  w730685 → w585986 → w971506 → w443743 → w632361 → w150445 → w619906
def w972858: Prop := w619906 → w152246
def w012766: Prop := w619906 → w366731
def w759448: Prop := w619906 → w568676
def w707597 (m: ℤ): Prop := ∀ p: ℕ, p.Prime → (p: ℤ) ∣ m → (p: ℤ)^2 ∣ m
def w345509 (m: ℕ): ℕ := m.primeFactors.sup id
def w837410 (f: ℤ[X]): ℕ :=
  {z: ℂ | (f.map (Int.castRingHom ℂ)).rootMultiplicity z = 1}.ncard
def w819816: Prop :=
  ∀ f: ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0: ℝ), ∃ c > (0: ℝ), ∀ a b: ℤ, IsCoprime a b →
    w808530 f a b ≠ 0 →
      c*max |(a: ℝ)| |(b: ℝ)| ^ ((f.natDegree: ℝ) - 2 - ε) ≤ (naturalRadical (w808530 f a b).natAbs: ℝ)
def w966583: Prop :=
  ∀ f: ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0: ℝ), ∃ c > (0: ℝ), ∀ n: ℤ, n ≠ 0 →
    f.eval n ≠ 0 → c * |(n: ℝ)| ^ ((f.natDegree: ℝ) - 1 - ε) ≤ (naturalRadical (f.eval n).natAbs: ℝ)
def w523275: Prop :=
  ∀ f: ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∃ c > (0: ℝ), ∃ N: ℕ, ∀ n: ℤ,
    (N: ℤ) ≤ |n| → c*log |(n: ℝ)| ≤ (w345509 (f.eval n).natAbs: ℝ)
def w721004: Prop :=
  ∀ f: ℤ[X], 3 ≤ w837410 f → {n: ℤ | f.eval n ≠ 0 ∧ w707597 (f.eval n)}.Finite
def w920976: Prop :=
  {q: ℤ × ℤ | q.2 ≠ 0 ∧ IsCoprime q.1 q.2 ∧ ∀ k: ℕ, k < 5 → q.1+k*q.2 ≠ 0 ∧ w707597 (q.1+k*q.2)}.Finite
def w626247: Prop :=
  ∀ α: ℝ, IsAlgebraic ℚ α → Irrational α → ∀ ε > (0: ℝ), ∃ c > (0: ℝ), ∀ (a: ℤ) (b: ℕ), 0 < b →
    c / (b: ℝ)^(2+ε) ≤ |α - a / b|
def w497051 (F: Type) [Field F] [NumberField F]: Prop :=
  ∀ (ι: Type) [Fintype ι] (f: ι → ℚ[X]) (m: ι → ℕ) (S: Finset (HeightOneSpectrum (𝓞 F))),
    (∀ i, (f i).Separable) → Pairwise (fun i j => IsCoprime (f i) (f j)) → (∀ i, 1 ≤ m i) →
    2 < ∑ i, ((f i).natDegree: ℝ)*(1 - 1 / (m i: ℝ)) →
    {x: F | ∀ v: HeightOneSpectrum (𝓞 F), v ∉ S → v.valuation F x ≤ 1 → ∀ i,
      v.valuation F (aeval x (f i)) = 1 ∨ v.valuation F (aeval x (f i)) ≤ WithZero.exp (-(m i: ℤ))}.Finite
def w182815 (x y m n: ℕ): Prop :=
  2 ≤ x ∧ x < y ∧ 3 ≤ n ∧ n < m ∧ ∑ i ∈ Finset.range m, x^i = ∑ i ∈ Finset.range n, y^i
def w051039: Prop := {t: ℕ × ℕ × ℕ × ℕ | w182815 t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite
def w823349: Prop := w043987 → w819816
def w811217: Prop := w043987 → w966583
def w963795: Prop := w966583 → w523275
def w477104: Prop := w043987 → w721004
def w529561: Prop := w043987 → w920976
def w226789: Prop := w043987 → w626247
def w172917: Prop := ∀ (F: Type) [Field F] [NumberField F], w368095 F → w497051 F
def w991637: Prop := QualitativeNaturalAbc → w721004 → w051039
end Corollaries
end
end

/- P.M16620 · PolynomialValueRadicals.CastRingHomSeparableCondition -/
section
noncomputable section
namespace Corollaries
open NumberField Real Polynomial AbcStatement
def w793295 (K: ℕ → ℕ → ℕ → ℕ): Prop :=
  ∀ f: ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n: ℕ, (∀ i, |f.coeff i| ≤ (H: ℤ)) →
    ∀ a b: ℤ, IsCoprime a b → b*w808530 f a b ≠ 0 →
      max |(a: ℝ)| |(b: ℝ)| ^ ((f.natDegree: ℝ) - 1 - 1 / ((n: ℝ)+1)) ≤
        (K f.natDegree H n: ℝ)*(naturalRadical (b*w808530 f a b).natAbs: ℝ)
def w324264 (K: ℕ → ℕ → ℕ → ℕ): Prop :=
  ∀ f: ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n: ℕ, (∀ i, |f.coeff i| ≤ (H: ℤ)) →
    ∀ a b: ℤ, IsCoprime a b → w808530 f a b ≠ 0 →
      max |(a: ℝ)| |(b: ℝ)| ^ ((f.natDegree: ℝ) - 2 - 1 / ((n: ℝ)+1)) ≤
        (K f.natDegree H n: ℝ)*(naturalRadical (w808530 f a b).natAbs: ℝ)
def w437712 (K: ℕ → ℕ → ℕ → ℕ): Prop :=
  ∀ f: ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n: ℕ, (∀ i, |f.coeff i| ≤ (H: ℤ)) →
    ∀ m: ℤ, m ≠ 0 → f.eval m ≠ 0 →
      |(m: ℝ)| ^ ((f.natDegree: ℝ) - 1 - 1 / ((n: ℝ)+1)) ≤
        (K f.natDegree H n: ℝ)*(naturalRadical (f.eval m).natAbs: ℝ)
def w385720 (D C: ℕ → ℕ → ℕ → ℕ): Prop :=
  ∀ f: ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n: ℕ, (∀ i, |f.coeff i| ≤ (H: ℤ)) →
    ∀ (F: Type) [Field F] [NumberField F] (B: ℝ),
      w643302 F (1 / ((D f.natDegree H n: ℝ)+1)) B →
        w958199 F (f.map (Int.castRingHom ℚ)) (1 / ((n: ℝ)+1)) (B+C f.natDegree H n)
def w295008 (A: ℕ → ℕ → ℕ → ℕ → ℕ): Prop :=
  ∀ f: ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H d n: ℕ, (∀ i, |f.coeff i| ≤ (H: ℤ)) →
    IsAlgClosedCharZeroCondition (f.map (Int.castRingHom ℚ)) d (1 / ((n: ℝ)+1)) (fun L => (A f.natDegree H d n: ℝ)*(1+L))
def w300303 (C: ℕ → ℕ → ℕ → ℕ → ℕ): Prop :=
  ∀ f: ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H d n: ℕ, (∀ i, |f.coeff i| ≤ (H: ℤ)) →
    IsAlgClosedCharZeroCondition (f.map (Int.castRingHom ℚ)) d (1 / ((n: ℝ)+1)) (fun L => L / d+(C f.natDegree H d n: ℝ))
def w000510 (F: Type) [Field F] [NumberField F] (K: ℕ → ℕ): Prop :=
  ∀ n: ℕ, ∀ x: F, x ≠ 0 → x ≠ 1 → ht x ≤ (1+1 / ((n: ℝ)+1))*logarithmicRadical x+K n
def w114378 (F: Type) [Field F] [NumberField F] (C: ℕ → ℕ → ℕ → ℕ): Prop :=
  ∀ f: ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n: ℕ, (∀ i, |f.coeff i| ≤ (H: ℤ)) →
    w958199 F (f.map (Int.castRingHom ℚ)) (1 / ((n: ℝ)+1)) (C f.natDegree H n)
end Corollaries
end
end

/- P.M38485 · PolynomialValueRadicals.AbcStatementLeB -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
variable {F: Type} [Field F] [NumberField F]
theorem w949976 {y: F} (hy: y ≠ 0) :
    {v: HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}.Finite := by
  refine (HeightOneSpectrum.Support.finite (𝓞 F) y⁻¹).subset fun v w573381 => ?_
  exact ((v.valuation F).val_lt_one_iff hy).1 w573381
theorem w843610 (x: F) :
    {v: HeightOneSpectrum (𝓞 F) | 1 < v.valuation F x}.Finite :=
  HeightOneSpectrum.Support.finite (𝓞 F) x
theorem w584144 {n: ℕ} (hn: n ≠ 0) :
    {v: HeightOneSpectrum (𝓞 F) | (n: 𝓞 F) ∈ v.asIdeal}.Finite := by
  refine (w949976 (y := ((n: 𝓞 F): F)) ?_).subset fun v w573381 => ?_
  · exact_mod_cast hn
  · exact (v.valuation_lt_one_iff_mem (K := F) _).2 w573381
theorem w981489 {P Q R: HeightOneSpectrum (𝓞 F) → Prop}
    (hQ: {v | Q v}.Finite) (hR: {v | R v}.Finite) (h: ∀ v, P v → Q v ∨ R v) :
    (∑ᶠ (v: HeightOneSpectrum (𝓞 F)) (_: P v), log (Ideal.absNorm v.asIdeal)) ≤
      (∑ᶠ (v: HeightOneSpectrum (𝓞 F)) (_: Q v), log (Ideal.absNorm v.asIdeal)) +
        ∑ᶠ (v: HeightOneSpectrum (𝓞 F)) (_: R v), log (Ideal.absNorm v.asIdeal) := by
  classical
  have hP: {v | P v}.Finite := (hQ.union hR).subset fun v w573381 => h v w573381
  have hl: ∀ v: HeightOneSpectrum (𝓞 F), 0 ≤ log (Ideal.absNorm v.asIdeal: ℝ) :=
    fun v => log_natCast_nonneg _
  change (∑ᶠ v ∈ {v | P v}, _) ≤ (∑ᶠ v ∈ {v | Q v}, _) + ∑ᶠ v ∈ {v | R v}, _
  rw [finsum_mem_eq_finite_toFinset_sum _ hP, finsum_mem_eq_finite_toFinset_sum _ hQ,
    finsum_mem_eq_finite_toFinset_sum _ hR, ← Finset.sum_union_inter]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => hl v)
    (Finset.sum_nonneg fun v _ => hl v)
  intro v w573381
  simpa [Finset.mem_union] using h v (by simpa using w573381)
theorem w500851 (hL1: w024095) (x: F) :
    (∑ᶠ (v: HeightOneSpectrum (𝓞 F)) (_: 1 < v.valuation F x), log (Ideal.absNorm v.asIdeal)) /
      finrank ℚ F ≤ ht x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [ht, Height.logHeight₁_zero]
  have h := hL1 F x⁻¹ (inv_ne_zero hx)
  rw [w166684, ht, Height.logHeight₁_inv] at h
  rw [ht]
  convert h using 3
  funext v
  rw [(v.valuation F).one_lt_val_iff hx]
private lemma w657273 (v: HeightOneSpectrum (𝓞 F)) {q: ℚ} (hq: (q.den: 𝓞 F) ∉ v.asIdeal) :
    v.valuation F (algebraMap ℚ F q) ≤ 1 := by
  have hd: v.valuation F (algebraMap (𝓞 F) F q.den) = 1 := v.valuation_eq_one_iff_notMem.2 hq
  have e: algebraMap ℚ F q = algebraMap (𝓞 F) F q.num / algebraMap (𝓞 F) F q.den := by
    simp [Rat.cast_def]
  rw [e, map_div₀, hd, div_one]
  exact v.valuation_le_one _
theorem w712286 (P: ℚ[X]) :
    ∃ n: ℕ, n ≠ 0 ∧ ∀ (F: Type) [Field F] [NumberField F] (x: F) (v: HeightOneSpectrum (𝓞 F)),
      (n: 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x P) ≤ 1 := by
  classical
  refine ⟨∏ i ∈ Finset.range (P.natDegree+1), (P.coeff i).den,
    Finset.prod_ne_zero_iff.2 fun i _ => (P.coeff i).den_nz, fun F _ _ x v hn hx => ?_⟩
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i hi => ?_
  have hden: ((P.coeff i).den: 𝓞 F) ∉ v.asIdeal := fun h => hn <| by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun j => (P.coeff j).den) hi
    rw [hm, Nat.cast_mul]
    exact v.asIdeal.mul_mem_right _ h
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (w657273 v hden) (pow_le_one' hx i)
theorem w680288 (hH: w813360) {q: ℚ[X]} (hq: q ≠ 0) :
    ∃ H: ℝ, ∀ (F: Type) [Field F] [NumberField F] (x: F), aeval x q = 0 → ht x ≤ H := by
  obtain ⟨c, hc⟩ := hH q 1 isCoprime_one_right
  refine ⟨c, fun F _ _ x hx => ?_⟩
  have h := hc F x (by simp)
  have hL0: q.natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, aeval_C] at hx
    exact hq (by rw [eq_C_of_natDegree_eq_zero h0, (map_eq_zero_iff _ (algebraMap ℚ F).injective).1 hx,
      C_0])
  have hL2: 0 ≤ ht x := div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have h0: ht (0: F) = 0 := by simp [ht, Height.logHeight₁_zero]
  simp only [hx, map_one, div_one, h0, natDegree_one, Nat.zero_le, max_eq_left, zero_sub, abs_neg] at h
  calc ht x ≤ q.natDegree*ht x :=
        le_mul_of_one_le_left hL2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hL0)
    _ ≤ |q.natDegree*ht x| := le_abs_self _
    _ ≤ c := h
end Corollaries
end
end

/- P.M53361 · PolynomialValueRadicals.NumberFieldLeFinrank -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
private lemma w799126 {K: Type} [Field K] (v: AbsoluteValue K ℝ) (m: ℤ) :
    v (m: K) ≤ |(m: ℝ)| := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · push_cast
    rw [Nat.abs_cast]
    exact v.apply_nat_le_self n
  · push_cast
    rw [map_neg_eq_map, abs_neg, Nat.abs_cast]
    exact v.apply_nat_le_self n
open Height AdmissibleAbsValues Finset in
private lemma w123090 {K: Type} [Field K] [CharZero K]
    [AdmissibleAbsValues K] {ι ι' : Type} [Finite ι'] [Nonempty ι'] (q: ι' → MvPolynomial ι K)
    {D: ℕ} (hD: D ≠ 0) {B: ℝ} (hB: 0 ≤ B) {M: ℕ} (hM: ∀ j, #(q j).support ≤ M)
    (hq: ∀ j, ∀ s ∈ (q j).support, ∃ m: ℤ, (D: K)*(q j).coeff s = m ∧ |(m: ℝ)| ≤ B) :
    mulHeightBound q ≤ (M*B)^totalWeight K := by
  have hD' : (D: K) ≠ 0 := Nat.cast_ne_zero.mpr hD
  have hL0 (v: AbsoluteValue K ℝ): 0 < v D := v.pos hD'
  have hc (v: AbsoluteValue K ℝ) (c: K): v c = (v D)⁻¹*v ((D: K)*c) := by
    rw [map_mul, inv_mul_cancel_left₀ (hL0 v).ne']
  have hL2 (v: AbsoluteValue K ℝ) :
      ⨆ j, (AddMonoidAlgebra.coeff (q j)).sum (fun _ c ↦ v c) ≤ M*B*(v D)⁻¹ := by
    have h₀: 0 ≤ B*(v D)⁻¹ := mul_nonneg hB (inv_nonneg.mpr (hL0 v).le)
    refine Real.iSup_le (fun j ↦ ?_) (by rw [mul_assoc]; positivity)
    calc (AddMonoidAlgebra.coeff (q j)).sum (fun _ c ↦ v c)
        = ∑ s ∈ (q j).support, v ((q j).coeff s) := rfl
      _ ≤ ∑ s ∈ (q j).support, B*(v D)⁻¹ := by
          refine sum_le_sum fun s hs ↦ ?_
          obtain ⟨m, hm, w172686⟩ := hq j s hs
          rw [hc v, hm, mul_comm]
          gcongr
          exact (w799126 v m).trans w172686
      _ = #(q j).support*(B*(v D)⁻¹) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ M*(B*(v D)⁻¹) := by gcongr; exact_mod_cast hM j
      _ = M*B*(v D)⁻¹ := by ring
  have hL1 (v: nonarchAbsVal (K := K)) :
      ⨆ j, max (⨆ s: (q j).support, v.val ((q j).coeff s)) 1 ≤ (v.val D)⁻¹ := by
    have w573381 := isNonarchimedean _ v.prop
    have hD1: v.val (D: K) ≤ 1 := w573381.apply_natCast_le_one (by simp) (by simp)
    have h1: 1 ≤ (v.val D)⁻¹ := (one_le_inv₀ (hL0 v.val)).mpr hD1
    refine Real.iSup_le (fun j ↦ max_le (Real.iSup_le (fun s ↦ ?_) (by positivity)) h1)
      (by positivity)
    obtain ⟨m, hm, -⟩ := hq j s s.prop
    rw [hc v.val, hm]
    calc (v.val D)⁻¹*v.val (m: K) ≤ (v.val D)⁻¹*1 := by
          gcongr
          exact w573381.apply_intCast_le_one (by simp) (by simp) (fun x ↦ by simp)
      _ = (v.val D)⁻¹ := mul_one _
  have hg: (fun v: nonarchAbsVal (K := K) ↦ (v.val D)⁻¹).HasFiniteMulSupport :=
    (hasFiniteMulSupport hD').inv
  have hf: (fun v: nonarchAbsVal (K := K) ↦
      ⨆ j, max (⨆ s: (q j).support, v.val ((q j).coeff s)) 1).HasFiniteMulSupport := by
    refine Set.Finite.subset hg fun v w573381 ↦ ?_
    obtain ⟨j⟩ := ‹Nonempty ι'›
    have h1: 1 ≤ ⨆ j, max (⨆ s: (q j).support, v.val ((q j).coeff s)) 1 :=
      Finite.le_ciSup_of_le j (le_max_right _ _)
    exact ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne h1 (Ne.symm w573381)) (hL1 v))
  calc mulHeightBound q
      = (archAbsVal.map fun v ↦ ⨆ j, (AddMonoidAlgebra.coeff (q j)).sum (fun _ c ↦ v c)).prod *
          ∏ᶠ v: nonarchAbsVal, ⨆ j, max (⨆ s: (q j).support, v.val ((q j).coeff s)) 1 :=
        mulHeightBound_eq q
    _ ≤ (archAbsVal.map fun v: AbsoluteValue K ℝ ↦ M*B*(v (D: K))⁻¹).prod *
          ∏ᶠ v: nonarchAbsVal (K := K), (v.val (D: K))⁻¹ := by
        refine mul_le_mul ?_ ?_ ?_ ?_
        · exact Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ ↦ Real.iSup_nonneg fun j ↦ Finsupp.sum_nonneg fun _ _ ↦ by positivity)
            fun v _ ↦ hL2 v
        · exact finprod_le_finprod₀ hf
            (fun v ↦ Real.iSup_nonneg fun j ↦ le_max_of_le_right zero_le_one) hg hL1
        · exact finprod_nonneg fun v ↦ Real.iSup_nonneg fun j ↦ le_max_of_le_right zero_le_one
        · exact Multiset.prod_map_nonneg fun v _ ↦ by have := hL0 v; positivity
    _ = (M*B)^totalWeight K *
          ((archAbsVal.map fun v: AbsoluteValue K ℝ ↦ v (D: K)).prod *
            ∏ᶠ v: nonarchAbsVal (K := K), v.val (D: K))⁻¹ := by
        rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
          Multiset.prod_map_inv, finprod_inv_distrib, mul_inv, mul_assoc]
        rfl
    _ = (M*B)^totalWeight K := by rw [product_formula hD', inv_one, mul_one]
open Finset in
theorem w586569 {ι ι' : Type} [Finite ι] [Finite ι'] (p: ι' → MvPolynomial ι ℚ) :
    ∃ K: ℝ, ∀ (F: Type) [Field F] [NumberField F],
      log (max (Height.mulHeightBound (fun j => MvPolynomial.map (algebraMap ℚ F) (p j))) 1) ≤
        K*finrank ℚ F := by
  classical
  have := Fintype.ofFinite ι'
  rcases isEmpty_or_nonempty ι' with hι' | hι'
  · refine ⟨0, fun F _ _ ↦ ?_⟩
    rw [show (fun j ↦ MvPolynomial.map (algebraMap ℚ F) (p j)) = 0 from Subsingleton.elim _ _,
      Height.max_mulHeightBound_zero_one_eq_one]
    simp
  set D: ℕ := ∏ j, ∏ s ∈ (p j).support, ((p j).coeff s).den
  have hD0: D ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ prod_ne_zero_iff.mpr fun s _ ↦ ((p j).coeff s).den_nz
  set M: ℕ := ∑ j, #(p j).support
  set B: ℝ := ∑ j, ∑ s ∈ (p j).support, |(((D: ℚ)*(p j).coeff s: ℚ): ℝ)|
  have hB0: 0 ≤ B := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨log (max (M*B) 1), fun F _ _ ↦ ?_⟩
  have hsupp (j: ι'): (MvPolynomial.map (algebraMap ℚ F) (p j)).support = (p j).support :=
    MvPolynomial.support_map_of_injective _ (algebraMap ℚ F).injective
  have key: Height.mulHeightBound (fun j ↦ MvPolynomial.map (algebraMap ℚ F) (p j)) ≤
      (M*B)^Height.totalWeight F :=
    w123090 (fun j ↦ MvPolynomial.map (algebraMap ℚ F) (p j))
    hD0 hB0 (M := M) (fun j ↦ by
      rw [hsupp]
      exact single_le_sum (f := fun j ↦ #(p j).support) (fun _ _ ↦ Nat.zero_le _) (mem_univ j))
    (fun j s hs ↦ by
      rw [hsupp] at hs
      obtain ⟨k, hk⟩ : ((p j).coeff s).den ∣ D :=
        (dvd_prod_of_mem _ hs).trans (dvd_prod_of_mem (fun j ↦ ∏ s ∈ (p j).support,
          ((p j).coeff s).den) (mem_univ j))
      have hq: (D: ℚ)*(p j).coeff s = ((k*((p j).coeff s).num: ℤ): ℚ) := by
        rw [hk]
        push_cast
        rw [← Rat.mul_den_eq_num]
        ring
      refine ⟨k*((p j).coeff s).num, ?_, ?_⟩
      · rw [MvPolynomial.coeff_map, ← map_natCast (algebraMap ℚ F), ← map_mul, hq, map_intCast]
      · have h1: |((k*((p j).coeff s).num: ℤ): ℝ)| =
            |(((D: ℚ)*(p j).coeff s: ℚ): ℝ)| := by
          rw [hq, Rat.cast_intCast]
        rw [h1]
        exact (single_le_sum (f := fun s ↦ |(((D: ℚ)*(p j).coeff s: ℚ): ℝ)|)
          (fun _ _ ↦ abs_nonneg _) hs).trans
          (single_le_sum (f := fun j ↦ ∑ s ∈ (p j).support, |(((D: ℚ)*(p j).coeff s: ℚ): ℝ)|)
            (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ j)))
  have hL3: max (Height.mulHeightBound (fun j ↦ MvPolynomial.map (algebraMap ℚ F) (p j))) 1 ≤
      max (M*B) 1^Height.totalWeight F :=
    max_le (key.trans (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hB0) (le_max_left _ _) _))
      (one_le_pow₀ (le_max_right _ _))
  calc log (max (Height.mulHeightBound (fun j ↦ MvPolynomial.map (algebraMap ℚ F) (p j))) 1)
      ≤ log (max (M*B) 1^Height.totalWeight F) :=
        log_le_log (lt_of_lt_of_le one_pos (le_max_right _ _)) hL3
    _ = log (max (M*B) 1)*finrank ℚ F := by
        rw [log_pow, totalWeight_eq_finrank, mul_comm]
end Corollaries
end
end

/- P.M64121 · PolynomialValueRadicals.HcritAlgebraMap -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
private lemma w626392 {P Q: ℂ[X]} (hQ: Q.Separable)
    (hP: derivative P ≠ 0) {z: ℂ} (hz: (Q.comp P).IsRoot z) :
    (derivative P).rootMultiplicity z = (Q.comp P).rootMultiplicity z - 1 := by
  set α := P.eval z
  have hα: Q.IsRoot α := by simpa [IsRoot, eval_comp, α] using hz
  set g₁ := Q /ₘ (X - C α)
  have hL5: (X - C α)*g₁ = Q := mul_divByMonic_eq_iff_isRoot.mpr hα
  have hg₁: g₁.eval α ≠ 0 := by
    intro h
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr h
    have hsq: (X - C α)*(X - C α) ∣ Q := ⟨q, by rw [← hL5, hq]; ring⟩
    exact not_isUnit_X_sub_C α (hQ.squarefree _ hsq)
  have hPα: derivative (P - C α) = derivative P := by simp
  have hL10: P - C α ≠ 0 := fun h ↦ hP (by rw [← hPα, h, derivative_zero])
  have hL4: ¬ (g₁.comp P).IsRoot z := by simpa [IsRoot, eval_comp] using hg₁
  have hL7: g₁.comp P ≠ 0 := fun h ↦ hL4 (by rw [h]; simp [IsRoot])
  have hF: Q.comp P = (P - C α)*g₁.comp P := by
    rw [← hL5, mul_comp, sub_comp, X_comp, C_comp]
  have hL9: (P - C α).IsRoot z := by simp [IsRoot, α]
  rw [← hPα, derivative_rootMultiplicity_of_root hL9, hF,
    rootMultiplicity_mul (mul_ne_zero hL10 hL7), rootMultiplicity_eq_zero hL4, add_zero]
theorem w210770: w847558 := by
  intro p g hp hg w854758
  set φ := algebraMap ℚ ℂ
  have hp' : derivative p ≠ 0 := by
    intro h
    have := congrArg natDegree (eq_C_of_derivative_eq_zero h)
    rw [natDegree_C] at this
    omega
  have hF0: g.comp p ≠ 0 := by
    rw [Ne, comp_eq_zero_iff, not_or, not_and]
    refine ⟨hg.ne_zero, fun _ h ↦ ?_⟩
    have := congrArg natDegree h
    rw [natDegree_C] at this
    omega
  set P := p.map φ
  set Q := g.map φ
  have hL0: (g.comp p).map φ = Q.comp P := Polynomial.map_comp _ _ _
  have hL2: (derivative p).map φ = derivative P := (derivative_map _ _).symm
  have hL8: ∀ z, (derivative P).IsRoot z → (Q.comp P).IsRoot z := by
    intro z hz
    have := w854758 z (by rwa [aeval_def, eval₂_eq_eval_map, hL2])
    simpa [IsRoot, eval_comp, P, Q, φ, eval_map_algebraMap] using this
  have hP' : derivative P ≠ 0 := by rw [← hL2]; exact Polynomial.map_ne_zero hp'
  have hQ: Q.Separable := hg.map
  have hL1: Q.comp P ≠ 0 := by rw [← hL0]; exact Polynomial.map_ne_zero hF0
  have key := fun z hz ↦ w626392 hQ hP' (z := z) hz
  have hdvd: derivative P ∣ Q.comp P := by
    classical
    rw [IsAlgClosed.dvd_iff_roots_le_roots hP' hL1, Multiset.le_iff_count]
    intro z
    simp only [count_roots]
    by_cases hz: (derivative P).IsRoot z
    · rw [key z (hL8 z hz)]
      omega
    · rw [rootMultiplicity_eq_zero hz]
      omega
  obtain ⟨G, hG⟩ := (map_dvd_map' φ (x := derivative p) (y := g.comp p)).mp
    (by rw [hL2, hL0]; exact hdvd)
  have hFG: Q.comp P = derivative P*G.map φ := by rw [← hL0, hG, Polynomial.map_mul, hL2]
  have hL6: G.map φ ≠ 0 := fun h ↦ hL1 (by rw [hFG, h, mul_zero])
  have hL3: ∀ z, (G.map φ).rootMultiplicity z = if (Q.comp P).IsRoot z then 1 else 0 := by
    intro z
    have hm := rootMultiplicity_mul (x := z) (hFG ▸ hL1)
    rw [← hFG] at hm
    split_ifs with hz
    · have h1 := key z hz
      have h2: 0 < (Q.comp P).rootMultiplicity z := (rootMultiplicity_pos hL1).2 hz
      omega
    · rw [rootMultiplicity_eq_zero hz] at hm
      omega
  refine ⟨G, hG, ?_, (g.comp p).natDegree, ?_⟩
  · classical
    rw [← separable_map φ, ← nodup_roots_iff_of_splits hL6 (IsAlgClosed.splits _),
      Multiset.nodup_iff_count_le_one]
    intro z
    rw [count_roots, hL3]
    split_ifs <;> omega
  · classical
    rw [← map_dvd_map' φ, Polynomial.map_pow, hL0,
      IsAlgClosed.dvd_iff_roots_le_roots hL1 (pow_ne_zero _ hL6), Multiset.le_iff_count]
    intro z
    rw [roots_pow, Multiset.count_nsmul, count_roots (G.map φ), hL3]
    split_ifs with hz
    · calc _ ≤ Multiset.card (Q.comp P).roots := Multiset.count_le_card _ _
        _ ≤ (Q.comp P).natDegree := card_roots' _
        _ = _ := by rw [← hL0, natDegree_map, mul_one]
    · rw [count_roots, rootMultiplicity_eq_zero hz]
      simp
end Corollaries
end
end

/- P.M73820 · PolynomialValueRadicals.UnfoldSum -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
variable {F: Type} [Field F] [NumberField F]
private theorem w276814 {y: F} (hy: y ≠ 0) (v: HeightOneSpectrum (𝓞 F))
    (w573381: v.valuation F y < 1) :
    (Ideal.absNorm v.asIdeal: ℝ) ≤ ‖FinitePlace.embedding v y⁻¹‖ := by
  rw [FinitePlace.norm_embedding', map_inv₀]
  have hx0: v.valuation F y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hL0: (v.valuation F y)⁻¹ ≠ 0 := inv_ne_zero hx0
  have hx1: 1 < (v.valuation F y)⁻¹ := (one_lt_inv₀ (zero_lt_iff.2 hx0)).2 w573381
  rw [WithZeroMulInt.toNNReal_neg_apply _ hL0]
  have hk: 1 ≤ (WithZero.unzero hL0).toAdd := by
    have h1: (1: Multiplicative ℤ) < WithZero.unzero hL0 := by
      rw [← WithZero.coe_lt_coe, WithZero.coe_unzero]
      exact hx1
    exact h1
  have hN: (1: ℝ) ≤ Ideal.absNorm v.asIdeal := by
    exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le
  push_cast
  simpa [WithZero.toAdd_unzero_eq_log] using zpow_le_zpow_right₀ hN hk
private theorem w675905 {y: F} (hy: y ≠ 0) (v: HeightOneSpectrum (𝓞 F))
    (w573381: v.valuation F y < 1) :
    log (Ideal.absNorm v.asIdeal) ≤ log⁺ ‖FinitePlace.embedding v y⁻¹‖ := by
  have hN: (0: ℝ) < Ideal.absNorm v.asIdeal := by
    exact_mod_cast zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)
  exact (log_le_log hN (w276814 hy v w573381)).trans (le_max_right _ _)
theorem w414061: w024095 := by
  intro F _ _ y hy
  classical
  unfold w166684 ht
  have hd: (0: ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  refine div_le_div_of_nonneg_right ?_ hd.le
  rw [← Height.logHeight₁_inv, NumberField.logHeight₁_eq]
  refine le_add_of_nonneg_of_le
    (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) ?_
  rw [← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := F)).symm]
  simp_rw [FinitePlace.equivHeightOneSpectrum_symm_apply]
  have hg: (Function.support fun v: HeightOneSpectrum (𝓞 F) =>
      log⁺ ‖FinitePlace.embedding v y⁻¹‖).Finite := by
    refine ((FinitePlace.hasFiniteMulSupport (inv_ne_zero hy)).preimage
      (FinitePlace.equivHeightOneSpectrum (K := F)).symm.injective.injOn).subset fun v w573381 h => ?_
    exact w573381 (by simp [FinitePlace.equivHeightOneSpectrum_symm_apply] at h; simp [h])
  have key: ∀ v: HeightOneSpectrum (𝓞 F), (∑ᶠ (_: v.valuation F y < 1), log (Ideal.absNorm v.asIdeal)) ≤
      log⁺ ‖FinitePlace.embedding v y⁻¹‖ := fun v => by
    rw [finsum_eq_if]
    split_ifs with w573381
    · exact w675905 hy v w573381
    · exact posLog_nonneg
  refine finsum_le_finsum (hg.subset fun v w573381 => ?_) hg key
  have hv' : v.valuation F y < 1 := by
    by_contra h
    exact w573381 (by simp [finsum_eq_if, h])
  have hN: 0 < log (Ideal.absNorm v.asIdeal) := by
    exact log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
  exact (hN.trans_le (w675905 hy v hv')).ne'
end Corollaries
end
end

/- P.M77053 · PolynomialValueRadicals.HeightOneSpectrumAsIdeal -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
theorem w442970: w715564 := by
  intro F _ _ n hn
  set s: Set (HeightOneSpectrum (𝓞 F)) := {v | (n: 𝓞 F) ∈ v.asIdeal}
  have hI: Ideal.span {(n: 𝓞 F)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hn
  have hs: s.Finite := by
    refine (Ideal.finite_factors hI).subset fun v w573381 => ?_
    exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr w573381)
  have hd: (0: ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  change (∑ᶠ v ∈ s, log (Ideal.absNorm v.asIdeal: ℝ)) / finrank ℚ F ≤ log n
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, div_le_iff₀ hd]
  have hL0: ∀ v ∈ hs.toFinset, (Ideal.absNorm v.asIdeal: ℝ) ≠ 0 := fun v _ => by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  rw [← Real.log_prod hL0, mul_comm, ← Real.log_pow]
  have hle: Ideal.span {(n: 𝓞 F)} ≤ ∏ v ∈ hs.toFinset, v.asIdeal := by
    refine Ideal.le_of_dvd (Finset.prod_dvd_of_coprime (fun v _ w _ hvw => ?_) fun v w573381 => ?_)
    · have := v.isMaximal
      have := w.isMaximal
      exact Ideal.isCoprime_of_isMaximal fun h => hvw (HeightOneSpectrum.ext h)
    · exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr
        ((Set.Finite.mem_toFinset hs).mp w573381))
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hdvd
  have hpos: 0 < n^finrank ℚ F := pow_pos (Nat.pos_of_ne_zero hn) _
  have hL1: (0: ℝ) < ∏ v ∈ hs.toFinset, (Ideal.absNorm v.asIdeal: ℝ) := by
    refine Finset.prod_pos fun v w573381 => ?_
    exact lt_of_le_of_ne (Nat.cast_nonneg _) (hL0 v w573381).symm
  apply Real.log_le_log hL1
  exact_mod_cast Nat.le_of_dvd hpos hdvd
end Corollaries
end
end

/- P.M86493 · PolynomialValueRadicals.HcountNeZero -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
theorem w390546: w632361 := by
  intro f hf w725415
  have hL0: f ≠ 0 := hf.ne_zero
  set g: ℂ[X] := f.map (algebraMap ℚ ℂ) with hg
  have hg0: g ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).mpr hL0
  have hL1: ∀ z: ℂ, z ∈ g.roots ↔ aeval z f = 0 := fun z => by
    rw [mem_roots hg0, IsRoot.def, hg, eval_map_algebraMap]
  have hfin: {z: ℂ | aeval z f = 0 ∧ ∀ q: ℚ, (q: ℂ) ≠ z}.Finite :=
    g.roots.toFinset.finite_toSet.subset fun z hz => by
      simpa only [Finset.mem_coe, Multiset.mem_toFinset, hL1] using hz.1
  have hempty := (Set.ncard_eq_zero hfin).mp w725415
  have hL2: ∀ z ∈ g.roots, ∃ q ∈ f.roots, algebraMap ℚ ℂ q = z := by
    intro z hz
    by_contra h
    push Not at h
    have hmem: z ∈ {z: ℂ | aeval z f = 0 ∧ ∀ q: ℚ, (q: ℂ) ≠ z} := by
      refine ⟨(hL1 z).mp hz, fun q hq => h q ?_ (by simpa using hq)⟩
      rw [mem_roots hL0, IsRoot.def]
      apply (algebraMap ℚ ℂ).injective
      rw [← aeval_algebraMap_apply_eq_algebraMap_eval, map_zero, (by simpa using hq: algebraMap ℚ ℂ q = z)]
      exact (hL1 z).mp hz
    rw [hempty] at hmem
    exact hmem
  have hle: g.roots ≤ f.roots.map (algebraMap ℚ ℂ) := by
    rw [Multiset.le_iff_subset (nodup_roots (hf.map))]
    intro z hz
    obtain ⟨q, hq, rfl⟩ := hL2 z hz
    exact Multiset.mem_map_of_mem _ hq
  have hcard: Multiset.card f.roots = f.natDegree := by
    refine le_antisymm (card_roots' f) ?_
    calc f.natDegree = g.natDegree := (natDegree_map _).symm
      _ = Multiset.card g.roots := (IsAlgClosed.card_roots_eq_natDegree).symm
      _ ≤ Multiset.card (f.roots.map (algebraMap ℚ ℂ)) := Multiset.card_le_card hle
      _ = Multiset.card f.roots := Multiset.card_map _ _
  refine ⟨f.leadingCoeff, f.roots.toFinset, leadingCoeff_ne_zero.mpr hL0, ?_⟩
  rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, (nodup_roots hf).dedup]
  exact (C_leadingCoeff_mul_prod_multiset_X_sub_C hcard).symm
end Corollaries
end
end

/- P.M47507 · PolynomialValueRadicals.MemIntegerIffAlgebraCompatibleSmul -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
def w196375 (P: ℚ[X]) (e H: ℕ): Prop :=
  P.natDegree ≤ e ∧ ∀ i, ∃ z: ℤ, |z| ≤ (H: ℤ) ∧ (z: ℚ) = P.coeff i
def w367886 (P: ℚ[X]) (e H: ℕ): Prop :=
  ∃ m: ℕ, 0 < m ∧ m ≤ H ∧ w196375 (Polynomial.C (m: ℚ)*P) e H
private theorem w552000 {F: Type} [Field F] [NumberField F] (x: F): 0 ≤ ht x := by
  unfold ht
  positivity
theorem w196375.mono {P: ℚ[X]} {e e' H H' : ℕ} (h: w196375 P e H) (he: e ≤ e') (hH: H ≤ H') :
    w196375 P e' H' := by
  refine ⟨h.1.trans he, fun i => ?_⟩
  obtain ⟨z, hz, hq⟩ := h.2 i
  exact ⟨z, hz.trans (by exact_mod_cast hH), hq⟩
theorem w367886.mono {P: ℚ[X]} {e e' H H' : ℕ} (h: w367886 P e H) (he: e ≤ e') (hH: H ≤ H') :
    w367886 P e' H' := by
  obtain ⟨m, hm0, w701725, hz⟩ := h
  exact ⟨m, hm0, w701725.trans hH, hz.mono he hH⟩
theorem w196375.w671067 {P: ℚ[X]} {e H: ℕ} (h: w196375 P e H) (hH: 1 ≤ H): w367886 P e H :=
  ⟨1, one_pos, hH, by simpa using h⟩
theorem w876849 (f: ℤ[X]) {H: ℕ} (h: ∀ i, |f.coeff i| ≤ (H: ℤ)) :
    w196375 (f.map (Int.castRingHom ℚ)) f.natDegree H :=
  ⟨natDegree_map_le, fun i => ⟨f.coeff i, h i, by simp⟩⟩
theorem w429269 {F: Type} [Field F] [NumberField F] {δ δ' B: ℝ} (h0: 0 ≤ δ) (hδ: δ ≤ δ')
    (h: w643302 F δ B): w643302 F δ' B := by
  intro y hy0 hy1
  have hy := h y hy0 hy1
  have hn: 0 ≤ logarithmicRadical y+B := by
    by_contra hneg
    have: (1+δ)*(logarithmicRadical y+B) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith [w552000 y]
  exact hy.trans (mul_le_mul_of_nonneg_right (by linarith) hn)
theorem w818579 {F: Type} [Field F] [NumberField F] {f: ℚ[X]} {ε C C' : ℝ} (hC: C ≤ C')
    (h: w958199 F f ε C): w958199 F f ε C' :=
  fun x hx => (h x hx).trans (by linarith)
theorem w800978 {F: Type} [Field F] [NumberField F] {f: ℚ[X]} {ε ε' C: ℝ} (hε: ε ≤ ε')
    (h: w958199 F f ε C): w958199 F f ε' C := by
  intro x hx
  exact (mul_le_mul_of_nonneg_right (by linarith) (w552000 x)).trans (h x hx)
theorem w323470 {f: ℚ[X]} (hf: f.Separable) :
    w303577 f ≤ f.natDegree := by
  classical
  have hP0: f.map (algebraMap ℚ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hf.ne_zero
  have hL0: {z: ℂ | aeval z f = 0} = ↑(f.map (algebraMap ℚ ℂ)).roots.toFinset := by
    ext z
    simp [mem_roots hP0, eval_map_algebraMap]
  have hcard: {z: ℂ | aeval z f = 0}.ncard = f.natDegree := by
    rw [hL0, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (nodup_roots hf.map),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]
  rw [w303577, ← hcard]
  exact Set.ncard_le_ncard (fun z hz => hz.1) (hL0 ▸ Finset.finite_toSet _)
theorem w367886.w712286 {P: ℚ[X]} {e H: ℕ} (h: w367886 P e H) :
    ∃ n: ℕ, 0 < n ∧ n ≤ H ∧ ∀ (F: Type) [Field F] [NumberField F] (x: F) (v: HeightOneSpectrum (𝓞 F)),
      (n: 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x P) ≤ 1 := by
  obtain ⟨m, hm0, w701725, w795580, hcoeff⟩ := h
  refine ⟨m, hm0, w701725, fun F _ _ x v hm hx => ?_⟩
  have hvm: v.valuation F (m: F) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 F) F), v.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.2 hm
  have hint: aeval x (Polynomial.C (m: ℚ)*P) ∈ (v.valuation F).integer := by
    rw [aeval_eq_sum_range]
    refine Subring.sum_mem _ fun i _ => ?_
    obtain ⟨z, -, hz⟩ := hcoeff i
    rw [← hz, algebra_compatible_smul F, map_intCast, smul_eq_mul]
    refine Subring.mul_mem _ ?_ (Subring.pow_mem _ hx _)
    rw [Valuation.mem_integer_iff, ← map_intCast (algebraMap (𝓞 F) F)]
    exact v.valuation_le_one _
  rw [Valuation.mem_integer_iff, map_mul, aeval_C, map_natCast, map_mul, hvm, one_mul] at hint
  exact hint
end Corollaries
end
end

/- P.M89681 · PolynomialValueRadicals.Corollaries12 -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
private lemma w923762 {F: Type} [Field F] [NumberField F] {f: ℚ[X]} {ε C C' : ℝ} (h: C ≤ C')
    (H: w958199 F f ε C): w958199 F f ε C' :=
  fun x hx => (H x hx).trans (by linarith)
private lemma w201750 {F: Type} [Field F] [NumberField F] {δ K: ℝ} (hδ: 0 < δ)
    (H: ∀ y: F, y ≠ 0 → y ≠ 1 → ht y ≤ (1+δ)*logarithmicRadical y+K): w643302 F δ (K / (1+δ)) := by
  intro y hy0 hy1
  have h1: (1+δ) ≠ 0 := by positivity
  rw [mul_add, mul_div_cancel₀ K h1]
  exact H y hy0 hy1
private lemma w441119 (F: Type) [Field F] [NumberField F]: 0 ≤ log |(discr F: ℝ)| := by
  apply Real.log_nonneg
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)
private lemma w991041 (m: ℕ): (0: ℝ) < 1 / ((m: ℝ)+1) := by positivity
def w949699 (D C: ℕ → ℕ → ℕ → ℕ) (A: ℕ → ℕ → ℕ) (e H d n: ℕ): ℕ := A d (D e H n)+C e H n
def w647893 (D C: ℕ → ℕ → ℕ → ℕ) (C' : ℕ → ℕ → ℕ) (e H d n: ℕ): ℕ := C' d (D e H n)+C e H n
def w830267 (D C: ℕ → ℕ → ℕ → ℕ) (K: ℕ → ℕ) (e H n: ℕ): ℕ := K (D e H n)+C e H n
theorem w600890 {D C: ℕ → ℕ → ℕ → ℕ} {A: ℕ → ℕ → ℕ} (hM: w385720 D C)
    (hA: ∀ d m: ℕ, RelativeAt d (1 / ((m: ℝ)+1)) (A d m)): w295008 (w949699 D C A) := by
  intro f hf H d n hH F _ _ hd
  set m := D f.natDegree H n
  set δ: ℝ := 1 / ((m: ℝ)+1) with w930953
  have hδ: 0 < δ := w991041 m
  set L := log |(discr F: ℝ)|
  have hL: 0 ≤ L := w441119 F
  have habc: w643302 F δ ((A d m: ℝ)*(1+L) / (1+δ)) := w201750 hδ (hA d m F hd)
  refine w923762 ?_ (hM f hf H n hH F _ habc)
  have h1: (A d m: ℝ)*(1+L) / (1+δ) ≤ (A d m: ℝ)*(1+L) :=
    div_le_self (by positivity) (by linarith)
  have h2: (C f.natDegree H n: ℝ) ≤ (C f.natDegree H n: ℝ)*(1+L) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  simp only [w949699, Nat.cast_add]
  nlinarith
end Corollaries
end
end

/- P.M57221 · PolynomialValueRadicals.NumDen -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
private lemma w848680 (v: HeightOneSpectrum (𝓞 ℚ)) (m: ℤ): v.valuation ℚ (m: ℚ) ≤ 1 := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ) m]
  exact v.valuation_le_one _
private lemma w054670 (v: HeightOneSpectrum (𝓞 ℚ)) (m: ℤ) :
    v.valuation ℚ (m: ℚ) < 1 ↔ (m: 𝓞 ℚ) ∈ v.asIdeal := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ) m]
  exact v.valuation_lt_one_iff_mem _
private lemma w215682 {p: ℕ} (hp: p.Prime) :
    ∃ v: HeightOneSpectrum (𝓞 ℚ), (p: 𝓞 ℚ) ∈ v.asIdeal ∧ Ideal.absNorm v.asIdeal = p := by
  have hI: Ideal.absNorm (Ideal.span {(p: 𝓞 ℚ)}) = p := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
  have hL0: Ideal.span {(p: 𝓞 ℚ)} ≠ ⊤ := fun h => hp.one_lt.ne' (by rw [← hI, h, Ideal.absNorm_top])
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hL0
  have hdvd: Ideal.absNorm M ∣ p := hI ▸ Ideal.absNorm_dvd_absNorm_of_le hle
  have hM1: Ideal.absNorm M ≠ 1 := fun h => hM.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  have hMp: Ideal.absNorm M = p := ((Nat.dvd_prime hp).1 hdvd).resolve_left hM1
  have hL5: M ≠ ⊥ := fun h => hp.ne_zero (by rw [← hMp, h, Ideal.absNorm_bot])
  exact ⟨⟨M, hM.isPrime, hL5⟩, hle (Ideal.mem_span_singleton_self _), hMp⟩
private lemma w326299 {y: ℚ} (hy0: y ≠ 0) (hy1: y ≠ 1) :
    log (naturalRadical (y.num*y.den*(y.num - y.den)).natAbs) ≤ logarithmicRadical y := by
  classical
  set m := (y.num*(y.den: ℤ)*(y.num - y.den)).natAbs with hm
  set S: Set (HeightOneSpectrum (𝓞 ℚ)) := {v | v.valuation ℚ y ≠ 1 ∨ v.valuation ℚ (y - 1) ≠ 1} with hS
  have hfin: S.Finite := by
    refine (((w949976 hy0).union (w843610 y)).union
      ((w949976 (sub_ne_zero.2 hy1)).union
        (w843610 (y - 1)))).subset fun v w573381 => ?_
    rcases w573381 with h | h
    · exact Or.inl (lt_or_gt_of_ne h)
    · exact Or.inr (lt_or_gt_of_ne h)
  have hcop: IsCoprime y.num (y.den: ℤ) := Int.isCoprime_iff_gcd_eq_one.2 y.reduced
  have hmem: ∀ p ∈ m.primeFactors, ∃ v ∈ hfin.toFinset, Ideal.absNorm v.asIdeal = p := by
    intro p hp
    obtain ⟨v, w710571, hvp⟩ := w215682 (Nat.prime_of_mem_primeFactors hp)
    refine ⟨v, hfin.mem_toFinset.2 ?_, hvp⟩
    by_contra w573381
    simp only [hS, Set.mem_ofPred_eq, not_or, not_not] at w573381
    obtain ⟨c, hc⟩ := Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp)
    have hL4: ((y.num*y.den*(y.num - y.den): ℤ): 𝓞 ℚ) ∈ v.asIdeal := by
      rw [hc, Int.cast_mul, Int.cast_natCast]
      exact v.asIdeal.mul_mem_right _ w710571
    have h1 := (w054670 v _).2 hL4
    have hnum: (y.num: ℚ) = y*((y.den: ℤ): ℚ) := by rw [Int.cast_natCast, Rat.mul_den_eq_num]
    have e: ((y.num*y.den*(y.num - y.den): ℤ): ℚ) = y*(y - 1)*((y.den: ℤ): ℚ)^3 := by
      rw [Int.cast_mul, Int.cast_mul, Int.cast_sub, hnum]
      ring
    rw [e, map_mul, map_mul, map_pow, w573381.1, w573381.2, one_mul, one_mul] at h1
    have hden: v.valuation ℚ ((y.den: ℤ): ℚ) < 1 := by
      by_contra h
      have h' := le_antisymm (w848680 v _) (not_lt.1 h)
      rw [h', one_pow] at h1
      exact lt_irrefl _ h1
    have hL6: v.valuation ℚ (y.num: ℚ) < 1 := by
      rw [hnum, map_mul, w573381.1, one_mul]
      exact hden
    obtain ⟨u, w, huw⟩ := hcop
    have hL2: ((u*y.num+w*y.den: ℤ): 𝓞 ℚ) ∈ v.asIdeal := by
      rw [Int.cast_add, Int.cast_mul, Int.cast_mul]
      exact add_mem (v.asIdeal.mul_mem_left _ ((w054670 v _).1 hL6))
        (v.asIdeal.mul_mem_left _ ((w054670 v _).1 hden))
    rw [huw, Int.cast_one] at hL2
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 hL2)
  have hsum: logarithmicRadical y = ∑ v ∈ hfin.toFinset, log (Ideal.absNorm v.asIdeal: ℝ) := by
    rw [logarithmicRadical, Module.finrank_self, Nat.cast_one, div_one]
    change (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal: ℝ)) = _
    exact finsum_mem_eq_finite_toFinset_sum _ hfin
  have hL1: log (naturalRadical m: ℝ) = ∑ p ∈ m.primeFactors, log (p: ℝ) := by
    rw [naturalRadical, Nat.cast_prod, Real.log_prod fun p hp => ?_]
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [hL1, hsum]
  calc ∑ p ∈ m.primeFactors, log (p: ℝ)
      ≤ ∑ p ∈ hfin.toFinset.image (fun v => Ideal.absNorm v.asIdeal), log (p: ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => log_natCast_nonneg p
        obtain ⟨v, w573381, rfl⟩ := hmem p hp
        exact Finset.mem_image_of_mem _ w573381
    _ ≤ ∑ v ∈ hfin.toFinset, log (Ideal.absNorm v.asIdeal: ℝ) :=
        Finset.sum_image_le_of_nonneg fun p _ => log_natCast_nonneg p
private lemma w283554 {a b: ℤ} (hb: 0 < b) (hab: IsCoprime a b) (ha: a ≠ 0) (hL0: a ≠ b) :
    ∃ x z: ℕ, 0 < x ∧ 0 < z ∧ x.Coprime z ∧ max a.natAbs b.natAbs ≤ x+z ∧
      x*z*(x+z) = (a*b*(a - b)).natAbs := by
  obtain ⟨u, w, huw⟩ := hab
  rcases lt_trichotomy a 0 with h | h | h
  · obtain ⟨x, rfl⟩ : ∃ x: ℕ, a = -(x: ℤ) := ⟨a.natAbs, by omega⟩
    obtain ⟨z, rfl⟩ : ∃ z: ℕ, b = z := ⟨b.natAbs, by omega⟩
    refine ⟨x, z, by omega, by omega, Nat.isCoprime_iff_coprime.1 ⟨-u, w, by linear_combination huw⟩, by omega, ?_⟩
    rw [show -(x: ℤ)*z*(-(x: ℤ) - z) = ((x*z*(x+z): ℕ): ℤ) by push_cast; ring, Int.natAbs_natCast]
  · exact absurd h ha
  · rcases lt_or_gt_of_ne hL0 with h' | h'
    · obtain ⟨x, rfl⟩ : ∃ x: ℕ, a = x := ⟨a.natAbs, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z: ℕ, b = x+z := ⟨(b - x).natAbs, by omega⟩
      refine ⟨x, z, by omega, by omega, Nat.isCoprime_iff_coprime.1 ⟨u+w, w, by linear_combination huw⟩,
        by omega, ?_⟩
      rw [show (x: ℤ)*(x+z)*(x - (x+z)) = -((x*z*(x+z): ℕ): ℤ) by push_cast; ring,
        Int.natAbs_neg, Int.natAbs_natCast]
    · obtain ⟨x, rfl⟩ : ∃ x: ℕ, b = x := ⟨b.natAbs, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z: ℕ, a = x+z := ⟨(a - x).natAbs, by omega⟩
      refine ⟨x, z, by omega, by omega, Nat.isCoprime_iff_coprime.1 ⟨u+w, u, by linear_combination huw⟩,
        by omega, ?_⟩
      rw [show ((x: ℤ)+z)*x*(x+z - x) = ((x*z*(x+z): ℕ): ℤ) by push_cast; ring,
        Int.natAbs_natCast]
theorem w744114 {δ: ℝ} {K: ℕ} (hδ: 0 ≤ δ) (hK: NaturalInequalityAt δ K): w643302 ℚ δ (log ((K: ℝ)+1)) := by
  intro y hy0 hy1
  have hcop: IsCoprime y.num (y.den: ℤ) := Int.isCoprime_iff_gcd_eq_one.2 y.reduced
  have hL0: y.num ≠ y.den := fun h => hy1 (by
    rw [← Rat.num_div_den y, h, Int.cast_natCast, div_self (Nat.cast_ne_zero.2 y.den_nz)])
  obtain ⟨x, z, hx, hz, hxz, hmax, w728137⟩ :=
    w283554 (Int.natCast_pos.2 y.den_pos) hcop (Rat.num_ne_zero.2 hy0) hL0
  have hw := hK x z (x+z) hx hz hxz rfl
  rw [w728137] at hw
  have hL1 := w326299 hy0 hy1
  set R: ℕ := naturalRadical (y.num*y.den*(y.num - y.den)).natAbs with hR
  have hL3: (0: ℝ) < R := by
    rw [hR, naturalRadical, Nat.cast_prod]
    exact Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hK1: (0: ℝ) < (K: ℝ)+1 := by positivity
  have hL7: ht y ≤ log ((x+z: ℕ): ℝ) := by
    rw [ht, Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max]
    refine Real.log_le_log (Nat.cast_pos.2 (lt_of_lt_of_le y.den_pos (le_max_right _ _))) ?_
    rw [Int.natAbs_natCast] at hmax
    exact_mod_cast hmax
  have h1: log ((x+z: ℕ): ℝ) ≤ log (((K: ℝ)+1)*(R: ℝ)^(1+δ)) :=
    Real.log_le_log (by exact_mod_cast (by omega: 0 < x+z))
      (hw.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  rw [Real.log_mul hK1.ne' (by positivity), Real.log_rpow hL3] at h1
  have hl: 0 ≤ log ((K: ℝ)+1) := Real.log_nonneg (by linarith [K.cast_nonneg (α := ℝ)])
  nlinarith [mul_le_mul_of_nonneg_left hL1 (by linarith: (0: ℝ) ≤ 1+δ), mul_nonneg hδ hl]
end Corollaries
end
end

/- P.M80872 · PolynomialValueRadicals.NegNeZeroOneNeZero -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
private theorem w398625 (F: Type) [Field F] [NumberField F] (hP: w715564) :
    logarithmicRadical (-1: F) ≤ log 2 := by
  have hL0: ∀ v: HeightOneSpectrum (𝓞 F),
      (v.valuation F (-1: F) ≠ 1 ∨ v.valuation F ((-1: F) - 1) ≠ 1) ↔ ((2: ℕ): 𝓞 F) ∈ v.asIdeal := by
    intro v
    have h1: v.valuation F (-1: F) = 1 := by simp
    have h2: v.valuation F ((-1: F) - 1) = v.valuation F (((2: ℕ): 𝓞 F): F) := by
      rw [show (-1: F) - 1 = -(((2: ℕ): 𝓞 F): F) by simp; norm_num; rfl, Valuation.map_neg]
    rw [h2, h1]
    have hle := HeightOneSpectrum.valuation_le_one (K := F) v ((2: ℕ): 𝓞 F)
    rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F)]
    constructor
    · rintro (h | h)
      · exact absurd rfl h
      · exact lt_of_le_of_ne hle h
    · exact fun h => Or.inr h.ne
  have h := hP F 2 two_ne_zero
  simp only [Nat.cast_ofNat] at h ⊢
  unfold logarithmicRadical
  convert h using 2
  refine finsum_congr fun v => ?_
  have := hL0 v
  simp only [Nat.cast_ofNat] at this
  rw [propext this]
theorem w291459: w730685 := by
  intro F _ _ δ B hδ w548096
  have hL1: (-1: F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hne1: (-1: F) ≠ 1 := by
    intro h
    have h2: ((2: ℕ): F) = 0 := by push_cast; linear_combination -h
    exact two_ne_zero (Nat.cast_eq_zero.mp h2)
  have hh := w548096 (-1) hL1 hne1
  have hL2: ht (-1: F) = 0 := by
    simp [ht, Height.logHeight₁_neg, Height.logHeight₁_one]
  have hn := w398625 F w442970
  rw [hL2] at hh
  have hpos: (0: ℝ) < 1+δ := by linarith
  have: 0 ≤ logarithmicRadical (-1: F)+B := nonneg_of_mul_nonneg_right hh hpos
  linarith
end Corollaries
end
end

/- P.M03717 · PolynomialValueRadicals.ArithmeticAbelianHeights -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
def w859182 (e H: ℕ): ℕ := (2*e+1)^(2*e+1)*(H+1)^(2*e)
theorem w474134 {e e' H H' : ℕ} (he: e ≤ e') (hH: H ≤ H'): w859182 e H ≤ w859182 e' H' := by
  unfold w859182
  refine Nat.mul_le_mul ?_ ?_
  · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
theorem w102044: Primrec₂ w859182 := by
  have hL9: Primrec₂ ((· ^ ·): ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hL4: Primrec fun p: ℕ × ℕ => 2*p.1 := Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst
  have hL11: Primrec fun p: ℕ × ℕ => 2*p.1+1 := Primrec.nat_add.comp hL4 (Primrec.const 1)
  exact Primrec.nat_mul.comp (hL9.comp hL11 hL11)
    (hL9.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)) hL4)
private lemma w196375.v768555 {p: ℚ[X]} {e H: ℕ} (h: w196375 p e H) :
    ∃ P: ℤ[X], P.map (Int.castRingHom ℚ) = p ∧ ∀ i, |P.coeff i| ≤ (H: ℤ) := by
  have hl: p ∈ lifts (Int.castRingHom ℚ) := (lifts_iff_coeff_lifts p).mpr fun n => by
    obtain ⟨z, -, hz⟩ := h.2 n
    exact ⟨z, by simpa using hz⟩
  obtain ⟨P, hP⟩ := mem_lifts p |>.mp hl
  refine ⟨P, hP, fun i => ?_⟩
  obtain ⟨z, hz, hzi⟩ := h.2 i
  have hc: ((P.coeff i: ℤ): ℚ) = z := by
    rw [hzi, ← hP, coeff_map, eq_intCast]
  rw [show P.coeff i = z by exact_mod_cast hc]
  exact hz
private lemma w418946 {p q: ℚ[X]} (hpq: IsCoprime p q) {N: ℕ}
    (hL22: max p.natDegree q.natDegree = N) (hN: 1 ≤ N): p.resultant q N N ≠ 0 := by
  rcases le_total q.natDegree p.natDegree with h | h
  · have hL7: p.natDegree = N := by omega
    have hp0: p ≠ 0 := by rintro rfl;    simp at hL7; omega
    have key := resultant_add_right_deg   (f := p) (g := q) (m := N) (n := q.natDegree)
      (k := N - q.natDegree) le_rfl
    rw [Nat.add_sub_cancel' (by omega)]   at key
    rw [key, ← hL7, coeff_natDegree]
    exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hp0)) (resultant_ne_zero p q hpq)
  · have hL12: q.natDegree = N := by omega
    have hL15: q ≠ 0 := by rintro rfl; simp at hL12; omega
    have key := resultant_add_left_deg    (f := p) (g := q) (m := p.natDegree) (n := N)
      (k := N - p.natDegree) le_rfl
    rw [Nat.add_sub_cancel' (by omega)]   at key
    rw [key, ← hL12, coeff_natDegree]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hL15)))
      (resultant_ne_zero p q hpq)
private lemma w746803 {Y: ℤ[X]} {R: ℤ} (hR: R ≠ 0) {e B: ℕ} (hd: Y.natDegree ≤ e)
    (hL1: |R| ≤ (B: ℤ)) (hL0: ∀ i, |Y.coeff i| ≤ (B: ℤ)) :
    w367886 (C ((R: ℚ)⁻¹)*Y.map (Int.castRingHom ℚ)) e B := by
  have hL10: (R: ℚ) ≠ 0 := by exact_mod_cast hR
  refine ⟨R.natAbs, Int.natAbs_pos.mpr hR, ?_, ?_, fun i => ?_⟩
  · have: (R.natAbs: ℤ) ≤ B := by rw [Int.natCast_natAbs]; exact hL1
    exact_mod_cast this
  · refine natDegree_C_mul_le _ _ |>.trans ?_
    refine natDegree_C_mul_le _ _ |>.trans ?_
    exact (natDegree_map_le).trans hd
  · have hm: ((R.natAbs: ℕ): ℚ) = |(R: ℚ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rcases lt_or_gt_of_ne hR with h | h
    · refine ⟨-Y.coeff i, by rw [abs_neg]; exact hL0 i, ?_⟩
      have hL21: (R: ℚ) < 0 := by exact_mod_cast h
      rw [coeff_C_mul, coeff_C_mul, coeff_map, eq_intCast, hm, abs_of_neg hL21]
      field_simp
      push_cast
      ring
    · refine ⟨Y.coeff i, hL0 i, ?_⟩
      have hL14: (0: ℚ) < R := by exact_mod_cast h
      rw [coeff_C_mul, coeff_C_mul, coeff_map, eq_intCast, hm, abs_of_pos hL14]
      field_simp
theorem w097680 {p q f: ℚ[X]} {e H H' : ℕ} (hpq: IsCoprime p q) (hp: w196375 p e H)
    (hq: w196375 q e H) (hN: 1 ≤ max p.natDegree q.natDegree)
    (hf: w196375 f (2*max p.natDegree q.natDegree - 1) H') :
    ∃ c d: ℚ[X], c.natDegree ≤ max p.natDegree q.natDegree - 1 ∧
      d.natDegree ≤ max p.natDegree q.natDegree - 1 ∧ c*p+d*q = f ∧
      w367886 c e (w859182 e H*(H' + 1)) ∧ w367886 d e (w859182 e H*(H' + 1)) := by
  have hNe: max p.natDegree q.natDegree ≤ e := max_le hp.1 hq.1
  have hL6: p.natDegree ≤ max p.natDegree q.natDegree := le_max_left _ _
  have hL8: q.natDegree ≤ max p.natDegree q.natDegree := le_max_right _ _
  have hres := w418946 hpq rfl hN
  generalize max p.natDegree q.natDegree = N at hN hf hNe hL6 hL8 hres ⊢
  obtain ⟨P, hPp, w550723⟩ := hp.v768555
  obtain ⟨Q, hQq, w465117⟩ := hq.v768555
  obtain ⟨F, hFf, hFH⟩ := hf.v768555
  have hinj: Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hL17: P.natDegree ≤ N := by rw [← natDegree_map_eq_of_injective hinj, hPp]; exact hL6
  have hL16: Q.natDegree ≤ N := by rw [← natDegree_map_eq_of_injective hinj, hQq]; exact hL8
  have hL13: F ∈ degreeLT ℤ (N+N) := by
    have h1: F.natDegree ≤ 2*N - 1 := by rw [← natDegree_map_eq_of_injective hinj, hFf]; exact hf.1
    rw [mem_degreeLT]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (show F.natDegree < N+N by omega))
  have hR: P.resultant Q N N ≠ 0 := by
    intro h0
    rw [← hPp, ← hQq, resultant_map_map, h0, map_zero] at hres
    exact hres rfl
  obtain ⟨Y, w850221⟩ : ∃ Y, Y = adjSylvester (m := N) (n := N) P Q ⟨F, hL13⟩ := ⟨_, rfl⟩
  have hY: P*(Y.2: ℤ[X])+Q*(Y.1: ℤ[X]) = C (P.resultant Q N N)*F := by
    have := congrArg (fun g => (g ⟨F, hL13⟩).1) (sylvesterMap_comp_adjSylvester P Q hL17 hL16)
    rw [LinearMap.comp_apply, ← w850221] at this
    simpa [Algebra.smul_def] using this
  have hL5: ∀ k l, |P.sylvester Q N N k l| ≤ (H: ℤ) := by
    intro k l
    refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) l <;>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
      split_ifs <;> simp [w550723, w465117]
  set A := (N+N).factorial*(H+1)^(N+N) with w948971
  have hadj: ∀ i j, |(P.sylvester Q N N).adjugate i j| ≤ (A: ℤ) := by
    intro i j
    rw [Matrix.adjugate_apply]
    have h := Matrix.det_le (A := (P.sylvester Q N N).updateRow j (Pi.single i 1))
      (abv := AbsoluteValue.abs) (x := ((H+1: ℕ): ℤ)) ?_
    · simpa [w948971, Fintype.card_fin, nsmul_eq_mul] using h
    · intro k l
      simp only [AbsoluteValue.abs_apply, Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · simp
        · simp only [abs_zero]; positivity
      · exact (hL5 k l).trans (by push_cast; omega)
  have hRA: |P.resultant Q N N| ≤ (A: ℤ) := by
    have h := Matrix.det_le (A := P.sylvester Q N N) (abv := AbsoluteValue.abs) (x := ((H+1: ℕ): ℤ))
      fun k l => (hL5 k l).trans (by push_cast; omega)
    simpa [resultant, w948971, Fintype.card_fin, nsmul_eq_mul] using h
  have hL19: ∀ j, (((degreeLT.basis ℤ N).prod (degreeLT.basis ℤ N)).reindex finSumFinEquiv).repr Y j =
      ∑ l, (P.sylvester Q N N).adjugate j l*F.coeff l := by
    intro j
    rw [w850221, adjSylvester, ← LinearMap.toMatrix_mulVec_repr (degreeLT.basis ℤ (N+N))
      (((degreeLT.basis ℤ N).prod (degreeLT.basis ℤ N)).reindex finSumFinEquiv), LinearMap.toMatrix_toLin]
    simp [Matrix.mulVec, dotProduct]
  have hL0: ∀ j, |(((degreeLT.basis ℤ N).prod (degreeLT.basis ℤ N)).reindex finSumFinEquiv).repr Y j| ≤
      (((N+N)*A*H' : ℕ): ℤ) := by
    intro j
    rw [hL19]
    calc |∑ l, (P.sylvester Q N N).adjugate j l*F.coeff l|
        ≤ ∑ l, |(P.sylvester Q N N).adjugate j l*F.coeff l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l: Fin (N+N), (A: ℤ)*H' := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]; exact mul_le_mul (hadj j l) (hFH l) (abs_nonneg _) (by positivity)
      _ = (((N+N)*A*H' : ℕ): ℤ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hL3: ∀ (Z: degreeLT ℤ N) k, N ≤ k → (Z: ℤ[X]).coeff k = 0 := fun Z k hk =>
    coeff_eq_zero_of_degree_lt ((mem_degreeLT.mp Z.2).trans_le (by exact_mod_cast hk))
  have hL2: ∀ Z: degreeLT ℤ N, (Z: ℤ[X]).natDegree ≤ N - 1 := fun Z =>
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk => hL3 Z k (by omega)
  have hK: (N+N)*A ≤ w859182 e H := by
    unfold w859182
    rw [w948971, ← mul_assoc]
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (by omega) (by omega))
    calc (N+N)*(N+N).factorial ≤ (N+N)*(N+N)^(N+N) :=
          Nat.mul_le_mul le_rfl (Nat.factorial_le_pow _)
      _ = (N+N)^(N+N+1) := by ring
      _ ≤ (2*e+1)^(N+N+1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2*e+1)^(2*e+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hB: ∀ z: ℤ, |z| ≤ (((N+N)*A*H' : ℕ): ℤ) → |z| ≤ ((w859182 e H*(H' + 1): ℕ): ℤ) := by
    intro z hz
    refine hz.trans ?_
    have: (N+N)*A*H' ≤ w859182 e H*(H' + 1) :=
      (Nat.mul_le_mul hK le_rfl).trans (Nat.mul_le_mul le_rfl (Nat.le_succ _))
    exact_mod_cast this
  have hL1: |P.resultant Q N N| ≤ ((w859182 e H*(H' + 1): ℕ): ℤ) := by
    refine hRA.trans ?_
    have: A ≤ w859182 e H*(H' + 1) :=
      (Nat.le_mul_of_pos_left A (by omega)).trans (hK.trans (Nat.le_mul_of_pos_right _ (by omega)))
    exact_mod_cast this
  have hL18: ∀ k, |(Y.2: ℤ[X]).coeff k| ≤ ((w859182 e H*(H' + 1): ℕ): ℤ) := by
    intro k
    by_cases hk: k < N
    · refine hB _ ?_
      have h := hL0 (finSumFinEquiv (Sum.inr ⟨k, hk⟩))
      rwa [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_repr_inr,
        degreeLT.basis_repr] at h
    · rw [hL3 Y.2 k (by omega), abs_zero]; positivity
  have hL20: ∀ k, |(Y.1: ℤ[X]).coeff k| ≤ ((w859182 e H*(H' + 1): ℕ): ℤ) := by
    intro k
    by_cases hk: k < N
    · refine hB _ ?_
      have h := hL0 (finSumFinEquiv (Sum.inl ⟨k, hk⟩))
      rwa [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_repr_inl,
        degreeLT.basis_repr] at h
    · rw [hL3 Y.1 k (by omega), abs_zero]; positivity
  have hL10: ((P.resultant Q N N: ℤ): ℚ) ≠ 0 := by exact_mod_cast hR
  refine ⟨C ((P.resultant Q N N: ℚ)⁻¹)*(Y.2: ℤ[X]).map (Int.castRingHom ℚ),
    C ((P.resultant Q N N: ℚ)⁻¹)*(Y.1: ℤ[X]).map (Int.castRingHom ℚ),
    natDegree_C_mul_le _ _ |>.trans (natDegree_map_le.trans (hL2 Y.2)),
    natDegree_C_mul_le _ _ |>.trans (natDegree_map_le.trans (hL2 Y.1)), ?_,
    w746803 hR ((hL2 Y.2).trans (by omega)) hL1 hL18,
    w746803 hR ((hL2 Y.1).trans (by omega)) hL1 hL20⟩
  have h := congrArg (Polynomial.map (Int.castRingHom ℚ)) hY
  simp only [Polynomial.map_add, Polynomial.map_mul, hPp, hQq, hFf, eq_intCast, Polynomial.map_intCast] at h
  calc C ((P.resultant Q N N: ℚ)⁻¹)*(Y.2: ℤ[X]).map (Int.castRingHom ℚ)*p +
        C ((P.resultant Q N N: ℚ)⁻¹)*(Y.1: ℤ[X]).map (Int.castRingHom ℚ)*q =
        C ((P.resultant Q N N: ℚ)⁻¹)*(p*(Y.2: ℤ[X]).map (Int.castRingHom ℚ) +
          q*(Y.1: ℤ[X]).map (Int.castRingHom ℚ)) := by ring
    _ = f := by rw [h, ← C_eq_intCast, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hL10, C_1, one_mul]
end Corollaries
end
end

/- P.M11159 · PolynomialValueRadicals.Corollaries2 -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
def w813098 (e H: ℕ): ℕ := (2*H*H+1)^(e*e)
theorem w823223 {e e' H H' : ℕ} (he: e ≤ e') (hH: H ≤ H'): w813098 e H ≤ w813098 e' H' := by
  unfold w813098
  calc (2*H*H+1)^(e*e) ≤ (2*H' * H' + 1)^(e*e) := by gcongr
    _ ≤ (2*H' * H' + 1)^(e' * e') := Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul he he)
theorem w539480: Primrec₂ w813098 := by
  have hL10: Primrec₂ ((· ^ ·): ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hb: Primrec fun H: ℕ => 2*H*H+1 :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) Primrec.id)
  exact hL10.comp (hb.comp Primrec.snd) (Primrec.nat_mul.comp Primrec.fst Primrec.fst)
private theorem w822604 {n e H: ℕ} (h1: 1 ≤ n) (hn: n ≤ e) :
    (H*H)^(n - 1)*((2*H*H)^(n - 1))^(n - 1) ≤ w813098 e H := by
  have hH: H*H ≤ 2*H*H+1 := by nlinarith
  have hL17: 2*H*H ≤ 2*H*H+1 := Nat.le_succ _
  calc (H*H)^(n - 1)*((2*H*H)^(n - 1))^(n - 1)
      ≤ (2*H*H+1)^(n - 1)*((2*H*H+1)^(n - 1))^(n - 1) := by gcongr
    _ = (2*H*H+1)^((n - 1)*(n - 1+1)) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ w813098 e H := Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul (by omega) (by omega))
private theorem w296981 (P Q: ℚ[X]) :
    (derivative P*Q).coeff (P.natDegree+Q.natDegree - 1) =
      P.natDegree*P.leadingCoeff*Q.leadingCoeff := by
  rcases Nat.eq_zero_or_pos P.natDegree with h | h
  · rw [derivative_of_natDegree_zero h, zero_mul, coeff_zero, h]
    simp
  · obtain ⟨m, hm⟩ : ∃ m, P.natDegree = m+1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    have h1: (derivative P).natDegree ≤ m := by
      have := natDegree_derivative_le P
      omega
    have hidx: P.natDegree+Q.natDegree - 1 = m+Q.natDegree := by omega
    rw [hidx, coeff_mul_add_eq_of_natDegree_le h1 le_rfl, coeff_derivative, leadingCoeff,
      leadingCoeff, hm]
    push_cast
    ring
private theorem w615337 (P Q: ℚ[X]) (hP: P ≠ 0) (hQ: Q ≠ 0)
    (h: P.natDegree ≠ Q.natDegree) :
    (derivative P*Q - P*derivative Q).natDegree = P.natDegree+Q.natDegree - 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rcases Nat.eq_zero_or_pos P.natDegree with h0 | h0
      · simp [derivative_of_natDegree_zero h0]
      · exact natDegree_mul_le.trans (by have := natDegree_derivative_le P; omega)
    · rcases Nat.eq_zero_or_pos Q.natDegree with h0 | h0
      · simp [derivative_of_natDegree_zero h0]
      · exact natDegree_mul_le.trans (by have := natDegree_derivative_le Q; omega)
  · rw [coeff_sub, w296981, mul_comm P, add_comm P.natDegree,
      w296981]
    have hL2: (P.natDegree: ℚ) ≠ Q.natDegree := by exact_mod_cast h
    rw [show (P.natDegree: ℚ)*P.leadingCoeff*Q.leadingCoeff -
        Q.natDegree*Q.leadingCoeff*P.leadingCoeff =
        (P.natDegree - Q.natDegree)*(P.leadingCoeff*Q.leadingCoeff) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hL2)
      (mul_ne_zero (leadingCoeff_ne_zero.mpr hP) (leadingCoeff_ne_zero.mpr hQ))
private theorem w531853 (l: Finset ℚ) (e: ℚ → ℕ) :
    (∏ j ∈ l, (X - C j))*derivative (∏ i ∈ l, (X - C i)^e i) =
      (∏ i ∈ l, (X - C i)^e i) * ∑ i ∈ l, C (e i: ℚ) * ∏ j ∈ l.erase i, (X - C j) := by
  rw [derivative_prod_finset, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [derivative_X_sub_C_pow, ← Finset.mul_prod_erase l (fun j => X - C j) hi,
    ← Finset.mul_prod_erase l (fun j => (X - C j)^e j) hi]
  rcases Nat.eq_zero_or_pos (e i) with h | h
  · simp [h]
  · obtain ⟨m, hm⟩ : ∃ m, e i = m+1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    rw [hm, Nat.add_sub_cancel, pow_succ]
    ring
private def w101871 (q: ℚ) (A B: ℕ): Prop :=
  ∃ a: ℤ, ∃ b: ℕ, 0 < b ∧ a.natAbs ≤ A ∧ b ≤ B ∧ q = a / b
private theorem w101871.intermediateFieldGt {x y: ℚ} {A B: ℕ} (hx: w101871 x A B) (hy: w101871 y A B) :
    w101871 (x - y) (2*A*B) (B*B) := by
  obtain ⟨a, b, hb, ha, w224255, rfl⟩ := hx
  obtain ⟨a', b', hb', ha', w703027, rfl⟩ := hy
  refine ⟨a*b' - a' * b, b*b', Nat.mul_pos hb hb', ?_, Nat.mul_le_mul w224255 w703027, ?_⟩
  · calc (a*b' - a' * b).natAbs ≤ (a*b').natAbs+(a' * b).natAbs := Int.natAbs_sub_le _ _
      _ = a.natAbs*b' + a'.natAbs*b := by simp [Int.natAbs_mul]
      _ ≤ A*B+A*B := Nat.add_le_add (Nat.mul_le_mul ha w703027) (Nat.mul_le_mul ha' w224255)
      _ = 2*A*B := by ring
  · rw [div_sub_div _ _ (by positivity) (by positivity)]
    push_cast
    ring
private theorem w101871.mul {x y: ℚ} {A B A' B' : ℕ} (hx: w101871 x A B) (hy: w101871 y A' B') :
    w101871 (x*y) (A*A') (B*B') := by
  obtain ⟨a, b, hb, ha, w224255, rfl⟩ := hx
  obtain ⟨a', b', hb', ha', w703027, rfl⟩ := hy
  refine ⟨a*a', b*b', Nat.mul_pos hb hb', ?_, Nat.mul_le_mul w224255 w703027, ?_⟩
  · rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha ha'
  · push_cast; rw [div_mul_div_comm]
private theorem w101871.v227210 {s: Finset ℚ} {f: ℚ → ℚ} {A B: ℕ} (h: ∀ j ∈ s, w101871 (f j) A B) :
    w101871 (∏ j ∈ s, f j) (A^s.card) (B^s.card) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, 1, one_pos, by simp, by simp, by simp⟩
  | cons j s hj ih =>
    rw [Finset.prod_cons, Finset.card_cons, pow_succ', pow_succ']
    exact (h j (Finset.mem_cons_self j s)).mul (ih fun i hi => h i (Finset.mem_cons_of_mem hi))
private theorem w101871.v308409 {x: ℚ} {A B: ℕ} (hx: w101871 x A B) (h0: x ≠ 0): w101871 x⁻¹ B A := by
  obtain ⟨a, b, hb, ha, w224255, rfl⟩ := hx
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · have hn: n ≠ 0 := by rintro rfl; simp at h0
    exact ⟨b, n, Nat.pos_of_ne_zero hn, by simpa using w224255, by simpa using ha, by push_cast; rw [inv_div]⟩
  · have hn: n ≠ 0 := by rintro rfl; simp at h0
    refine ⟨-b, n, Nat.pos_of_ne_zero hn, by simpa using w224255, by simpa using ha, ?_⟩
    push_cast
    rw [inv_div, div_neg, neg_div]
private theorem w175970 {i: ℚ} {H: ℕ} (h: w367886 (X - C i) 1 H): w101871 i H H := by
  obtain ⟨m, hm0, w701725, -, hz⟩ := h
  obtain ⟨z, w787437, hz⟩ := hz 0
  refine ⟨-z, m, hm0, ?_, w701725, ?_⟩
  · rwa [Int.natAbs_neg, ← Int.ofNat_le, Int.natCast_natAbs]
  · have hm: (m: ℚ) ≠ 0 := by positivity
    simp only [coeff_C_mul, coeff_sub, coeff_X_zero, coeff_C_zero] at hz
    push_cast
    rw [eq_div_iff hm, hz]
    ring
theorem w218895 {l: Finset ℚ} {e H: ℕ} (hl: 2 ≤ l.card) (hle: l.card ≤ e)
    (hs: ∀ i ∈ l, w367886 (X - Polynomial.C i) 1 H) :
    ∃ a c: ℚ → ℕ, (∀ i ∈ l, a i = 0 ∨ c i = 0) ∧
      (∏ i ∈ l, (X - Polynomial.C i)^a i).natDegree = (∏ i ∈ l, (X - Polynomial.C i)^c i).natDegree ∧
      (∏ i ∈ l, (X - Polynomial.C i)^a i) ≠ ∏ i ∈ l, (X - Polynomial.C i)^c i ∧
      ((∏ i ∈ l, (X - Polynomial.C i)^a i) - ∏ i ∈ l, (X - Polynomial.C i)^c i).natDegree+l.card =
        (∏ i ∈ l, (X - Polynomial.C i)^a i).natDegree+1 ∧
      ∀ i ∈ l, a i+c i ≤ w813098 e H := by
  obtain ⟨r, hr⟩ : ∃ r: ℚ → ℚ, r = fun i => (∏ j ∈ l.erase i, (i - j))⁻¹ := ⟨_, rfl⟩
  have hL8: ∑ i ∈ l, C (r i) * ∏ j ∈ l.erase i, (X - C j) = 1 := by
    rw [← Lagrange.sum_basis (s := l) (v := id) (Set.injOn_id _) (Finset.card_pos.mp (by omega))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Lagrange.basis, Lagrange.basisDivisor, id]
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_inv_distrib, hr]
  have hL15: ∀ i ∈ l, w101871 (r i) ((H*H)^(l.card - 1)) ((2*H*H)^(l.card - 1)) := by
    intro i hi
    rw [hr, ← Finset.card_erase_of_mem hi]
    refine (w101871.v227210 fun j hj => (w175970 (hs i hi)).intermediateFieldGt
      (w175970 (hs j (Finset.mem_of_mem_erase hj)))).v308409 ?_
    exact Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (Finset.ne_of_mem_erase hj).symm
  choose! u v hL7 hu w847921 huv using hL15
  obtain ⟨d, hd⟩ : ∃ d: ℕ, d = ∏ i ∈ l, v i := ⟨_, rfl⟩
  have hL12: (d: ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hd ▸ Finset.prod_ne_zero_iff.mpr fun i hi => (hL7 i hi).ne')
  have hk: ∀ i ∈ l, ∃ z: ℤ, (z: ℚ) = d*r i ∧ z.natAbs ≤ w813098 e H := by
    intro i hi
    refine ⟨u i*((∏ j ∈ l.erase i, v j: ℕ): ℤ), ?_, ?_⟩
    · have h0: (v i: ℚ) ≠ 0 := by exact_mod_cast (hL7 i hi).ne'
      rw [hd, ← Finset.mul_prod_erase l v hi, huv i hi]
      push_cast
      field_simp
    · rw [Int.natAbs_mul, Int.natAbs_natCast]
      refine (Nat.mul_le_mul (hu i hi) (Finset.prod_le_pow_card _ _ _ fun j hj =>
        w847921 j (Finset.mem_of_mem_erase hj))).trans ?_
      rw [Finset.card_erase_of_mem hi]
      exact w822604 (by omega) hle
  choose! k hk w777486 using hk
  obtain ⟨a, ha⟩ : ∃ a: ℚ → ℕ, a = fun i => (k i).toNat := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c: ℚ → ℕ, c = fun i => (-k i).toNat := ⟨_, rfl⟩
  have hac: ∀ i, (a i: ℚ) - c i = k i := fun i => by
    rw [ha, hc]; exact_mod_cast Int.toNat_sub_toNat_neg (k i)
  have hL13: ∀ i ∈ l, a i+c i ≤ w813098 e H := fun i hi => by
    simpa only [ha, hc, Int.toNat_add_toNat_neg_eq_natAbs] using w777486 i hi
  refine ⟨a, c, fun i _ => by rw [ha, hc]; dsimp only; omega, ?_⟩
  have h1 := w531853 l a
  have h2 := w531853 l c
  have hL0: (∏ i ∈ l, (X - C i)^a i).Monic :=
    monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C i).pow _
  have hL1: (∏ i ∈ l, (X - C i)^c i).Monic :=
    monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C i).pow _
  have hfm: (∏ j ∈ l, (X - C j)).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C i
  have hL11: (∏ j ∈ l, (X - C j)).natDegree = l.card := by
    rw [natDegree_prod_of_monic (h := fun i _ => monic_X_sub_C i)]; simp
  generalize ∏ i ∈ l, (X - C i)^a i = A at h1 hL0 ⊢
  generalize ∏ i ∈ l, (X - C i)^c i = D at h2 hL1 ⊢
  generalize ∏ j ∈ l, (X - C j) = f at h1 h2 hfm hL11
  have hW: f*(derivative A*D - A*derivative D) = C (d: ℚ)*(A*D) := by
    calc f*(derivative A*D - A*derivative D)
        = (f*derivative A)*D - A*(f*derivative D) := by ring
      _ = A*D*(∑ i ∈ l, C (a i: ℚ) * ∏ j ∈ l.erase i, (X - C j) -
            ∑ i ∈ l, C (c i: ℚ) * ∏ j ∈ l.erase i, (X - C j)) := by rw [h1, h2]; ring
      _ = A*D*(C (d: ℚ) * ∑ i ∈ l, C (r i) * ∏ j ∈ l.erase i, (X - C j)) := by
          congr 1
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← sub_mul, ← C_sub, hac, hk i hi, C_mul, mul_assoc]
      _ = C (d: ℚ)*(A*D) := by rw [hL8]; ring
  have hL5: C (d: ℚ) ≠ 0 := C_ne_zero.mpr hL12
  have hL4: A*D ≠ 0 := (hL0.mul hL1).ne_zero
  have hL3: derivative A*D - A*derivative D ≠ 0 := fun h0 =>
    mul_ne_zero hL5 hL4 (by rw [h0, mul_zero] at hW; exact hW.symm)
  have hL14: f.natDegree+(derivative A*D - A*derivative D).natDegree =
      A.natDegree+D.natDegree := by
    have := congrArg natDegree hW
    rwa [natDegree_mul hfm.ne_zero hL3, natDegree_mul hL5 hL4, natDegree_C, zero_add,
      natDegree_mul hL0.ne_zero hL1.ne_zero] at this
  have hL6: A.natDegree = D.natDegree := by
    by_contra hL2
    have := w615337 A D hL0.ne_zero hL1.ne_zero hL2
    omega
  have hAD: A ≠ D := fun h => hL3 (by rw [h]; ring)
  have hB: A - D ≠ 0 := sub_ne_zero.mpr hAD
  have hL16: (A - D).natDegree < A.natDegree :=
    natDegree_lt_natDegree hB (degree_sub_lt_left
      (by rw [degree_eq_natDegree hL0.ne_zero, degree_eq_natDegree hL1.ne_zero, hL6])
      hL0.ne_zero (by rw [hL0.leadingCoeff, hL1.leadingCoeff]))
  have hL9: derivative A*D - A*derivative D =
      derivative (A - D)*D - (A - D)*derivative D := by rw [derivative_sub]; ring
  rw [hL9, w615337 (A - D) D hB hL1.ne_zero (by omega)] at hL14
  exact ⟨hL6, hAD, by omega, hL13⟩
end Corollaries
end
end

/- P.M25604 · PolynomialValueRadicals.CNePolynomial -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
private theorem w032567 {g: ℤ[X]} {H: ℕ} (hg: g ≠ 0) (hH: ∀ j, |g.coeff j| ≤ (H: ℤ))
    {q: ℚ} (hq: (g.map (Int.castRingHom ℚ)).IsRoot q): |q.num| ≤ (H: ℤ) ∧ (q.den: ℤ) ≤ H := by
  set p: ℤ[X] := Polynomial.C (q.den: ℤ)*X+Polynomial.C (-q.num) with hp
  have hL5: (q.den: ℤ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hL2: p.map (Int.castRingHom ℚ) = Polynomial.C (q.den: ℚ)*(X - Polynomial.C q) := by
    have hn: (q.num: ℚ) = q.den*q := by rw [mul_comm, Rat.mul_den_eq_num]
    rw [hp, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_X]
    simp only [eq_intCast, Int.cast_neg, Int.cast_natCast]
    rw [hn, mul_sub, ← C_mul, C_neg, ← sub_eq_add_neg]
  have hdvd: p.map (Int.castRingHom ℚ) ∣ g.map (Int.castRingHom ℚ) := by
    rw [hL2, (isUnit_C.mpr (by exact_mod_cast q.den_ne_zero: (q.den: ℚ) ≠ 0).isUnit).mul_left_dvd]
    exact dvd_iff_isRoot.mpr hq
  have hprim: p.IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    rw [C_dvd_iff_dvd_coeff] at hr
    have h1: r ∣ (q.den: ℤ) := by
      simpa only [hp, coeff_add, coeff_C_mul, coeff_X_one, coeff_C, mul_one, one_ne_zero, ite_false, add_zero] using hr 1
    have h0: r ∣ q.num := by
      simpa only [hp, coeff_add, coeff_C_mul, coeff_X_zero, coeff_C, mul_zero, ite_true, zero_add,
        dvd_neg] using hr 0
    have hcop: IsCoprime q.num (q.den: ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact q.reduced
    exact hcop.isUnit_of_dvd' h0 h1
  obtain ⟨h, rfl⟩ := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast p g hprim).mpr hdvd
  have hh: h ≠ 0 := right_ne_zero_of_mul hg
  have hlc: (p*h).leadingCoeff = q.den*h.leadingCoeff := by
    rw [leadingCoeff_mul, hp, leadingCoeff_linear hL5]
  have hL1: 1 ≤ |h.leadingCoeff| := Int.one_le_abs (leadingCoeff_ne_zero.mpr hh)
  have hnn: (0: ℤ) ≤ q.den := by positivity
  refine ⟨?_, ?_⟩
  · rcases eq_or_ne q.num 0 with h0 | h0
    · rw [h0, abs_zero]; positivity
    have hL6: (p*h).trailingCoeff = -q.num*h.trailingCoeff := by
      rw [trailingCoeff_mul]
      congr 1
      rw [trailingCoeff, natTrailingDegree_eq_zero.mpr (Or.inr (by simpa [hp] using h0))]
      simp [hp]
    have hL0: 1 ≤ |h.trailingCoeff| := Int.one_le_abs (trailingCoeff_nonzero_iff_nonzero.mpr hh)
    calc |q.num| ≤ |q.num| * |h.trailingCoeff| := le_mul_of_one_le_right (abs_nonneg _) hL0
      _ = |(p*h).trailingCoeff| := by rw [hL6, abs_mul, abs_neg]
      _ ≤ H := hH _
  · calc (q.den: ℤ) ≤ q.den * |h.leadingCoeff| := le_mul_of_one_le_right hnn hL1
      _ = |(p*h).leadingCoeff| := by rw [hlc, abs_mul, abs_of_nonneg hnn]
      _ ≤ H := hH _
theorem w530775 {f: ℚ[X]} {e H: ℕ} (hf: f.Separable) (h0: w303577 f = 0)
    (hs: w367886 f e H) :
    ∃ (c: ℚ) (l: Finset ℚ), c ≠ 0 ∧ f = Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i) ∧ l.card ≤ e ∧
      ∀ i ∈ l, w367886 (X - Polynomial.C i) 1 H := by
  obtain ⟨m, hm0, w701725, w795580, hcoeff⟩ := hs
  have hm: (m: ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hlift: Polynomial.C (m: ℚ)*f ∈ lifts (Int.castRingHom ℚ) :=
    (lifts_iff_coeff_lifts _).mpr fun n =>
      let ⟨z, _, hz⟩ := hcoeff n; ⟨z, by rw [eq_intCast]; exact hz⟩
  obtain ⟨g, hg⟩ := (mem_lifts _).mp hlift
  have hL3: ∀ j, |g.coeff j| ≤ (H: ℤ) := by
    intro j
    obtain ⟨z, w787437, hz⟩ := hcoeff j
    have: (g.coeff j: ℚ) = z := by rw [hz, ← hg, coeff_map]; rfl
    rw [Int.cast_inj.mp this]
    exact w787437
  have hg0: g ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero, eq_comm, mul_eq_zero, C_eq_zero] at hg
    exact hg.elim hm hf.ne_zero
  obtain ⟨c, l, hc, hfl⟩ := w390546 f hf h0
  refine ⟨c, l, hc, hfl, ?_, ?_⟩
  · rw [natDegree_C_mul hm, hfl, natDegree_C_mul hc, natDegree_finsetProd_X_sub_C_eq_card] at w795580
    exact w795580
  intro i hi
  have hL4: (g.map (Int.castRingHom ℚ)).IsRoot i := by
    rw [hg, IsRoot.def, eval_mul, hfl, eval_mul, eval_prod,
      Finset.prod_eq_zero hi (by simp), mul_zero, mul_zero]
  obtain ⟨hnum, hden⟩ := w032567 hg0 hL3 hL4
  refine ⟨i.den, i.den_pos, by exact_mod_cast hden, ?_, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
  · intro j
    have hni: (i.den: ℚ)*i = i.num := by rw [mul_comm]; exact Rat.mul_den_eq_num i
    rcases j with _ | _ | j
    · exact ⟨-i.num, by rw [abs_neg]; exact hnum, by simp [hni]⟩
    · exact ⟨i.den, by simpa using hden, by simp⟩
    · exact ⟨0, by simp, by simp [coeff_X]⟩
end Corollaries
end
end

/- P.M49596 · PolynomialValueRadicals.HdHb -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
private theorem w765871 {P: ℚ[X]} {e H: ℕ} :
    w196375 P e H ↔ P.natDegree ≤ e ∧ (∃ f: ℤ[X], f.map (Int.castRingHom ℚ) = P) ∧
      ∀ i, |P.coeff i| ≤ (H: ℚ) := by
  constructor
  · rintro ⟨hd, hc⟩
    refine ⟨hd, ?_, fun i => ?_⟩
    · have hl: P ∈ lifts (Int.castRingHom ℚ) := by
        rw [lifts_iff_coeff_lifts]
        intro n
        obtain ⟨z, -, hz⟩ := hc n
        exact ⟨z, by simpa using hz⟩
      exact (mem_lifts P).1 hl
    · obtain ⟨z, hz, hz'⟩ := hc i
      rw [← hz']
      exact_mod_cast hz
  · rintro ⟨hd, ⟨f, rfl⟩, hb⟩
    refine ⟨hd, fun i => ⟨f.coeff i, ?_, by simp⟩⟩
    have h := hb i
    simp only [coeff_map, eq_intCast] at h
    exact_mod_cast h
private theorem w424005: w196375 (1: ℚ[X]) 0 1 := by
  refine w765871.2 ⟨by simp, ⟨1, Polynomial.map_one _⟩, fun i => ?_⟩
  rw [coeff_one]
  split_ifs <;> simp
private theorem w755980 {P Q: ℚ[X]} {e H H' : ℕ} (hd: P.natDegree ≤ e)
    (hP: ∀ i, |P.coeff i| ≤ (H: ℚ)) (hQ: ∀ i, |Q.coeff i| ≤ (H' : ℚ)) (k: ℕ) :
    |(P*Q).coeff k| ≤ (((e+1)*H*H' : ℕ): ℚ) := by
  rw [as_sum_range' P (e+1) (Nat.lt_succ_of_le hd), Finset.sum_mul, finsetSum_coeff]
  calc |∑ i ∈ Finset.range (e+1), (monomial i (P.coeff i)*Q).coeff k|
      ≤ ∑ i ∈ Finset.range (e+1), |(monomial i (P.coeff i)*Q).coeff k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (e+1), (H: ℚ)*H' := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul', abs_mul]
        split_ifs
        · exact mul_le_mul (hP i) (hQ _) (abs_nonneg _) (Nat.cast_nonneg _)
        · simp only [abs_zero, mul_zero]
          positivity
    _ = (((e+1)*H*H' : ℕ): ℚ) := by simp; ring
theorem w196375.add {P Q: ℚ[X]} {e H H' : ℕ} (hP: w196375 P e H) (hQ: w196375 Q e H') :
    w196375 (P+Q) e (H+H') := by
  obtain ⟨hd, ⟨f, hf⟩, hb⟩ := w765871.1 hP
  obtain ⟨hd', ⟨g, hg⟩, hb'⟩ := w765871.1 hQ
  refine w765871.2 ⟨(natDegree_add_le _ _).trans (max_le hd hd'), ⟨f+g, by rw [Polynomial.map_add, hf, hg]⟩,
    fun i => ?_⟩
  rw [coeff_add]
  push_cast
  exact (abs_add_le _ _).trans (add_le_add (hb i) (hb' i))
theorem w196375.intermediateFieldGt {P Q: ℚ[X]} {e H H' : ℕ} (hP: w196375 P e H) (hQ: w196375 Q e H') :
    w196375 (P - Q) e (H+H') := by
  obtain ⟨hd, ⟨f, hf⟩, hb⟩ := w765871.1 hP
  obtain ⟨hd', ⟨g, hg⟩, hb'⟩ := w765871.1 hQ
  refine w765871.2 ⟨(natDegree_sub_le _ _).trans (max_le hd hd'), ⟨f - g, by rw [Polynomial.map_sub, hf, hg]⟩,
    fun i => ?_⟩
  rw [coeff_sub]
  push_cast
  exact (abs_sub _ _).trans (add_le_add (hb i) (hb' i))
theorem w196375.v338785 {P: ℚ[X]} {e H: ℕ} (hP: w196375 P e H) (c: ℤ) :
    w196375 (Polynomial.C (c: ℚ)*P) e (c.natAbs*H) := by
  obtain ⟨hd, ⟨f, hf⟩, hb⟩ := w765871.1 hP
  refine w765871.2 ⟨(natDegree_C_mul_le _ _).trans hd,
    ⟨Polynomial.C c*f, by rw [Polynomial.map_mul, map_C, hf]; simp⟩, fun i => ?_⟩
  rw [coeff_C_mul, abs_mul]
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
theorem w196375.mul {P Q: ℚ[X]} {e e' H H' : ℕ} (hP: w196375 P e H) (hQ: w196375 Q e' H') :
    w196375 (P*Q) (e+e') ((e+1)*H*H') := by
  obtain ⟨hd, ⟨f, hf⟩, hb⟩ := w765871.1 hP
  obtain ⟨hd', ⟨g, hg⟩, hb'⟩ := w765871.1 hQ
  exact w765871.2 ⟨natDegree_mul_le.trans (add_le_add hd hd'),
    ⟨f*g, by rw [Polynomial.map_mul, hf, hg]⟩, w755980 hd hb hb'⟩
theorem w196375.pow {P: ℚ[X]} {e H: ℕ} (hP: w196375 P e H) (k: ℕ) :
    w196375 (P^k) (e*k) (((e+1)*H)^k) := by
  induction k with
  | zero => simpa using w424005
  | succ k ih =>
    rw [pow_succ']
    convert hP.mul ih using 2 <;> ring
theorem w196375.comp {P Q: ℚ[X]} {e e' H H' : ℕ} (hP: w196375 P e H) (hQ: w196375 Q e' H') :
    w196375 (P.comp Q) (e*e') ((e+1)*H*((e' + 1)*H' + 1)^e) := by
  obtain ⟨hd, ⟨f, hf⟩, hb⟩ := w765871.1 hP
  obtain ⟨hd', ⟨g, hg⟩, -⟩ := w765871.1 hQ
  refine w765871.2 ⟨natDegree_comp_le.trans (Nat.mul_le_mul hd hd'),
    ⟨f.comp g, by rw [Polynomial.map_comp, hf, hg]⟩, fun k => ?_⟩
  have hc: P.comp Q = ∑ i ∈ Finset.range (e+1), Polynomial.C (P.coeff i)*Q^i :=
    eval₂_eq_sum_range' Polynomial.C (Nat.lt_succ_of_le hd) Q
  rw [hc, finsetSum_coeff]
  calc |∑ i ∈ Finset.range (e+1), (Polynomial.C (P.coeff i)*Q^i).coeff k|
      ≤ ∑ i ∈ Finset.range (e+1), |(Polynomial.C (P.coeff i)*Q^i).coeff k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (e+1), (H: ℚ)*(((e' + 1)*H' + 1)^e: ℕ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [coeff_C_mul, abs_mul]
        refine mul_le_mul (hb i) ?_ (abs_nonneg _) (Nat.cast_nonneg _)
        refine ((w765871.1 (hQ.pow i)).2.2 k).trans ?_
        exact_mod_cast (Nat.pow_le_pow_left (Nat.le_succ _) i).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
    _ = (((e+1)*H*((e' + 1)*H' + 1)^e: ℕ): ℚ) := by simp; ring
theorem w196375.v367928 {P: ℚ[X]} {e H: ℕ} (hP: w196375 P e H) :
    w196375 (Polynomial.derivative P) e (e*H) := by
  obtain ⟨hd, ⟨f, hf⟩, hb⟩ := w765871.1 hP
  refine w765871.2 ⟨(natDegree_derivative_le P).trans ((Nat.sub_le _ _).trans hd),
    ⟨Polynomial.derivative f, by rw [← derivative_map, hf]⟩, fun i => ?_⟩
  rw [coeff_derivative, abs_mul]
  by_cases hi: i+1 ≤ e
  · have h1: |(i: ℚ)+1| = ((i+1: ℕ): ℚ) := by
      push_cast
      exact abs_of_nonneg (by positivity)
    rw [h1]
    calc |P.coeff (i+1)| * ((i+1: ℕ): ℚ) ≤ (H: ℚ)*(e: ℚ) :=
          mul_le_mul (hb _) (by exact_mod_cast hi) (by positivity) (Nat.cast_nonneg _)
      _ = ((e*H: ℕ): ℚ) := by push_cast; ring
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp only [abs_zero, zero_mul]
    positivity
end Corollaries
end
end

/- P.M80520 · PolynomialValueRadicals.Corollaries8 -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
def w948698 (e H: ℕ): ℕ := 2^e*(e+1)*H
theorem w445892 {e e' H H' : ℕ} (he: e ≤ e') (hH: H ≤ H'): w948698 e H ≤ w948698 e' H' :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) he) (by omega)) hH
theorem w122146: Primrec₂ w948698 := by
  have hL3: Primrec₂ ((· ^ ·): ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (hL3.comp (Primrec.const 2) Primrec.fst)
    (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))) Primrec.snd
private theorem w001194 (p: ℚ[X]) :
    ∃ (P: ℤ[X]) (b: ℤ), b ≠ 0 ∧ P.map (Int.castRingHom ℚ) = C (b: ℚ)*p := by
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) p, b,
    nonZeroDivisors.ne_zero hb, ?_⟩
  rw [← algebraMap_int_eq, h, ← Int.cast_smul_eq_zsmul ℚ, smul_eq_C_mul]
theorem w346685 {f g: ℚ[X]} {e H: ℕ} (hL0: f ≠ 0) (hf: w367886 f e H) (hgf: g ∣ f) :
    ∃ c: ℚ, c ≠ 0 ∧ w196375 (Polynomial.C c*g) e (w948698 e H) := by
  obtain ⟨m, hm0, -, w258830, w171211⟩ := hf
  have hm: (m: ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
  obtain ⟨F, hF⟩ : C (m: ℚ)*f ∈ lifts (Int.castRingHom ℚ) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    obtain ⟨z, -, hz⟩ := w171211 n
    exact ⟨z, hz⟩
  replace hF: F.map (Int.castRingHom ℚ) = C (m: ℚ)*f := hF
  have hFc: ∀ i, |F.coeff i| ≤ (H: ℤ) := fun i => by
    obtain ⟨z, hz, w100591⟩ := w171211 i
    have h: (F.coeff i: ℚ) = z := by rw [w100591, ← hF, coeff_map, eq_intCast]
    rwa [Int.cast_inj.1 h]
  have hfe: f.natDegree ≤ e := by rwa [natDegree_C_mul hm] at w258830
  have hL4: F.natDegree ≤ e := by
    rw [← natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) F, hF]
    exact w258830
  have hF0: F ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero, eq_comm, mul_eq_zero, C_eq_zero] at hF
    exact hF.elim hm hL0
  have hg0: g ≠ 0 := by
    rintro rfl
    exact hL0 (zero_dvd_iff.1 hgf)
  obtain ⟨P, b, hb, hP⟩ := w001194 g
  have hP0: P ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero, eq_comm, mul_eq_zero, C_eq_zero, Int.cast_eq_zero] at hP
    exact hP.elim hb hg0
  set A := P.primPart
  have hcont: (P.content: ℚ) ≠ 0 := Int.cast_ne_zero.mpr (mt content_eq_zero_iff.mp hP0)
  have hL2: P.map (Int.castRingHom ℚ) = C (P.content: ℚ)*A.map (Int.castRingHom ℚ) := by
    conv_lhs => rw [eq_C_content_mul_primPart P]
    simp [A]
  set c: ℚ := (P.content: ℚ)⁻¹*b
  have hc: c ≠ 0 := mul_ne_zero (inv_ne_zero hcont) (Int.cast_ne_zero.mpr hb)
  have hL1: A.map (Int.castRingHom ℚ) = C c*g := by
    rw [C_mul, mul_assoc, ← hP, hL2, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hcont, C_1, one_mul]
  have hdvd: A.map (Int.castRingHom ℚ) ∣ F.map (Int.castRingHom ℚ) := by
    rw [hL1, hF]
    exact (isUnit_C.2 hc.isUnit).mul_left_dvd.2 (hgf.trans (dvd_mul_left _ _))
  obtain ⟨B, hB⟩ := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast A F (isPrimitive_primPart P)).mpr hdvd
  refine ⟨c, hc, show _ ∧ _ from ⟨?_, fun i => ⟨A.coeff i, ?_, ?_⟩⟩⟩
  · rw [natDegree_C_mul hc]
    exact (natDegree_le_of_dvd hgf hL0).trans hfe
  · exact w824009 hF0 hB.symm hL4 hFc i
  · rw [← hL1, coeff_map, eq_intCast]
end Corollaries
end
end

/- P.M97804 · PolynomialValueRadicals.LogBound -/
section
noncomputable section
namespace Corollaries
open NumberField IsDedekindDomain Real Module Polynomial AbcStatement
private lemma absIntCastBound {K: Type} [Field K] (v: AbsoluteValue K ℝ) (m: ℤ) :
    v (m: K) ≤ |(m: ℝ)| := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · push_cast
    rw [Nat.abs_cast]
    exact v.apply_nat_le_self n
  · push_cast
    rw [map_neg_eq_map, abs_neg, Nat.abs_cast]
    exact v.apply_nat_le_self n
open Height AdmissibleAbsValues Finset in
private lemma scaledCoefficientHeight {K: Type} [Field K] [CharZero K]
    [AdmissibleAbsValues K] {ι ι' : Type} [Finite ι'] [Nonempty ι'] (q: ι' → MvPolynomial ι K)
    {D: ℕ} (hD: D ≠ 0) {B: ℝ} (hB: 0 ≤ B) {M: ℕ} (hM: ∀ j, #(q j).support ≤ M)
    (hq: ∀ j, ∀ s ∈ (q j).support, ∃ m: ℤ, (D: K)*(q j).coeff s = m ∧ |(m: ℝ)| ≤ B) :
    mulHeightBound q ≤ (M*B)^totalWeight K := by
  have hD' : (D: K) ≠ 0 := Nat.cast_ne_zero.mpr hD
  have hL0 (v: AbsoluteValue K ℝ): 0 < v D := v.pos hD'
  have hc (v: AbsoluteValue K ℝ) (c: K): v c = (v D)⁻¹*v ((D: K)*c) := by
    rw [map_mul, inv_mul_cancel_left₀ (hL0 v).ne']
  have hL2 (v: AbsoluteValue K ℝ) :
      ⨆ j, (AddMonoidAlgebra.coeff (q j)).sum (fun _ c ↦ v c) ≤ M*B*(v D)⁻¹ := by
    have h₀: 0 ≤ B*(v D)⁻¹ := mul_nonneg hB (inv_nonneg.mpr (hL0 v).le)
    refine Real.iSup_le (fun j ↦ ?_) (by rw [mul_assoc]; positivity)
    calc (AddMonoidAlgebra.coeff (q j)).sum (fun _ c ↦ v c)
        = ∑ s ∈ (q j).support, v ((q j).coeff s) := rfl
      _ ≤ ∑ s ∈ (q j).support, B*(v D)⁻¹ := by
          refine sum_le_sum fun s hs ↦ ?_
          obtain ⟨m, hm, w172686⟩ := hq j s hs
          rw [hc v, hm, mul_comm]
          gcongr
          exact (absIntCastBound v m).trans w172686
      _ = #(q j).support*(B*(v D)⁻¹) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ M*(B*(v D)⁻¹) := by gcongr; exact_mod_cast hM j
      _ = M*B*(v D)⁻¹ := by ring
  have hL1 (v: nonarchAbsVal (K := K)) :
      ⨆ j, max (⨆ s: (q j).support, v.val ((q j).coeff s)) 1 ≤ (v.val D)⁻¹ := by
    have w573381 := isNonarchimedean _ v.prop
    have hD1: v.val (D: K) ≤ 1 := w573381.apply_natCast_le_one (by simp) (by simp)
    have h1: 1 ≤ (v.val D)⁻¹ := (one_le_inv₀ (hL0 v.val)).mpr hD1
    refine Real.iSup_le (fun j ↦ max_le (Real.iSup_le (fun s ↦ ?_) (by positivity)) h1)
      (by positivity)
    obtain ⟨m, hm, -⟩ := hq j s s.prop
    rw [hc v.val, hm]
    calc (v.val D)⁻¹*v.val (m: K) ≤ (v.val D)⁻¹*1 := by
          gcongr
          exact w573381.apply_intCast_le_one (by simp) (by simp) (fun x ↦ by simp)
      _ = (v.val D)⁻¹ := mul_one _
  have hg: (fun v: nonarchAbsVal (K := K) ↦ (v.val D)⁻¹).HasFiniteMulSupport :=
    (hasFiniteMulSupport hD').inv
  have hf: (fun v: nonarchAbsVal (K := K) ↦
      ⨆ j, max (⨆ s: (q j).support, v.val ((q j).coeff s)) 1).HasFiniteMulSupport := by
    refine Set.Finite.subset hg fun v w573381 ↦ ?_
    obtain ⟨j⟩ := ‹Nonempty ι'›
    have h1: 1 ≤ ⨆ j, max (⨆ s: (q j).support, v.val ((q j).coeff s)) 1 :=
      Finite.le_ciSup_of_le j (le_max_right _ _)
    exact ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne h1 (Ne.symm w573381)) (hL1 v))
  calc mulHeightBound q
      = (archAbsVal.map fun v ↦ ⨆ j, (AddMonoidAlgebra.coeff (q j)).sum (fun _ c ↦ v c)).prod *
          ∏ᶠ v: nonarchAbsVal, ⨆ j, max (⨆ s: (q j).support, v.val ((q j).coeff s)) 1 :=
        mulHeightBound_eq q
    _ ≤ (archAbsVal.map fun v: AbsoluteValue K ℝ ↦ M*B*(v (D: K))⁻¹).prod *
          ∏ᶠ v: nonarchAbsVal (K := K), (v.val (D: K))⁻¹ := by
        refine mul_le_mul ?_ ?_ ?_ ?_
        · exact Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ ↦ Real.iSup_nonneg fun j ↦ Finsupp.sum_nonneg fun _ _ ↦ by positivity)
            fun v _ ↦ hL2 v
        · exact finprod_le_finprod₀ hf
            (fun v ↦ Real.iSup_nonneg fun j ↦ le_max_of_le_right zero_le_one) hg hL1
        · exact finprod_nonneg fun v ↦ Real.iSup_nonneg fun j ↦ le_max_of_le_right zero_le_one
        · exact Multiset.prod_map_nonneg fun v _ ↦ by have := hL0 v; positivity
    _ = (M*B)^totalWeight K *
          ((archAbsVal.map fun v: AbsoluteValue K ℝ ↦ v (D: K)).prod *
            ∏ᶠ v: nonarchAbsVal (K := K), v.val (D: K))⁻¹ := by
        rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
          Multiset.prod_map_inv, finprod_inv_distrib, mul_inv, mul_assoc]
        rfl
    _ = (M*B)^totalWeight K := by rw [product_formula hD', inv_one, mul_one]
theorem w313640 {ι ι' : Type} [Fintype ι] [Fintype ι']
    (p: ι' → MvPolynomial ι ℚ) {D S Hc: ℕ} (hD: 0 < D)
    (hL5: ∀ j s, ∃ z: ℤ, |z| ≤ (Hc: ℤ) ∧ (z: ℚ) = D*(p j).coeff s)
    (hsupp: ∀ j, (p j).support.card ≤ S) (F: Type) [Field F] [NumberField F] :
    log (max (Height.mulHeightBound (fun j => MvPolynomial.map (algebraMap ℚ F) (p j))) 1) ≤
      log (((Fintype.card ι' * S)^2*Hc: ℕ)+1)*finrank ℚ F := by
  classical
  rcases isEmpty_or_nonempty ι' with hι' | hι'
  · rw [show (fun j ↦ MvPolynomial.map (algebraMap ℚ F) (p j)) = 0 from Subsingleton.elim _ _,
      Height.max_mulHeightBound_zero_one_eq_one, log_one]
    exact mul_nonneg (log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
  have hL6 (j: ι'): (MvPolynomial.map (algebraMap ℚ F) (p j)).support = (p j).support :=
    MvPolynomial.support_map_of_injective _ (algebraMap ℚ F).injective
  have key: Height.mulHeightBound (fun j ↦ MvPolynomial.map (algebraMap ℚ F) (p j)) ≤
      ((S: ℝ)*Hc)^Height.totalWeight F :=
    scaledCoefficientHeight (fun j ↦ MvPolynomial.map (algebraMap ℚ F) (p j)) hD.ne'
      (Nat.cast_nonneg Hc) (M := S) (fun j ↦ by rw [hL6]; exact hsupp j) (fun j s _ ↦ by
        obtain ⟨z, hz, w904699⟩ := hL5 j s
        refine ⟨z, ?_, by exact_mod_cast hz⟩
        rw [MvPolynomial.coeff_map, ← map_natCast (algebraMap ℚ F), ← map_mul, ← w904699, map_intCast])
  have hL3: S*Hc ≤ (Fintype.card ι' * S)^2*Hc :=
    Nat.mul_le_mul_right _
      ((Nat.le_mul_of_pos_left S Fintype.card_pos).trans (Nat.le_self_pow two_ne_zero _))
  have hN: max ((S: ℝ)*Hc) 1 ≤ (((Fintype.card ι' * S)^2*Hc: ℕ): ℝ)+1 := by
    refine max_le ?_ (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have h: ((S*Hc: ℕ): ℝ) ≤ (((Fintype.card ι' * S)^2*Hc: ℕ): ℝ) := by exact_mod_cast hL3
    rw [Nat.cast_mul] at h
    linarith
  have hL4: max (Height.mulHeightBound (fun j ↦ MvPolynomial.map (algebraMap ℚ F) (p j))) 1 ≤
      max ((S: ℝ)*Hc) 1^Height.totalWeight F :=
    max_le (key.trans (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _))
      (one_le_pow₀ (le_max_right _ _))
  calc log (max (Height.mulHeightBound (fun j ↦ MvPolynomial.map (algebraMap ℚ F) (p j))) 1)
      ≤ log (max ((S: ℝ)*Hc) 1^Height.totalWeight F) :=
        log_le_log (lt_of_lt_of_le one_pos (le_max_right _ _)) hL4
    _ = log (max ((S: ℝ)*Hc) 1)*finrank ℚ F := by
        rw [log_pow, totalWeight_eq_finrank, mul_comm]
    _ ≤ log (((Fintype.card ι' * S)^2*Hc: ℕ)+1)*finrank ℚ F :=
        mul_le_mul_of_nonneg_right (log_le_log (lt_of_lt_of_le one_pos (le_max_right _ _)) hN)
          (Nat.cast_nonneg _)
end Corollaries
end
end
