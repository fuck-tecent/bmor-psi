import Mathlib
import Conjectures.Goldbach.CubicFrobeniusTraceUniformAdditiveSaving.CubicCharacter
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.HeckeDefs
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.HeckeAbel
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.HeckeAnalytic
import Conjectures.Goldbach.CubicFrobeniusTraceUniformAdditiveSaving.PrimeTrace
import Conjectures.Goldbach.CubicFrobeniusTraceUniformAdditiveSaving.LogarithmicDerivative

/- Character.Twist -/
section

open NumberField HeathBrown2001 CMGold Finset

noncomputable section

namespace CubicTrace

theorem eis_norm_modEq {x y : EisInt} {d : ℕ} (h : (d : EisInt) ∣ x - y) :
    x.norm ≡ y.norm [ZMOD (d : ℤ)] := by
  obtain ⟨w, hw⟩ := h
  have h₁ := congrArg EisInt.a hw
  have h₂ := congrArg EisInt.b hw
  simp only [EisInt.sub_a, EisInt.mul_a, EisInt.natCast_eq, zero_mul, sub_zero] at h₁
  simp only [EisInt.sub_b, EisInt.mul_b, EisInt.natCast_eq, zero_mul, add_zero, sub_zero] at h₂
  have ha : x.a ≡ y.a [ZMOD (d : ℤ)] :=
    (Int.modEq_iff_dvd.mpr ⟨w.a, h₁⟩).symm
  have hb : x.b ≡ y.b [ZMOD (d : ℤ)] :=
    (Int.modEq_iff_dvd.mpr ⟨w.b, h₂⟩).symm
  exact ((ha.pow 2).sub (ha.mul hb)).add (hb.pow 2)

variable (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

theorem absNorm_span_int (x : 𝓞 K) :
    (Ideal.absNorm (Ideal.span {x}) : ℤ) = Algebra.norm ℤ x := by
  rw [Ideal.absNorm_span_singleton, ← eisIso_symm_norm K, Int.natCast_natAbs,
    abs_of_nonneg (EisInt.norm_nonneg _)]

theorem absNorm_span_zmod (q : ℕ) (x : 𝓞 K) :
    (Ideal.absNorm (Ideal.span {x}) : ZMod q) = (Algebra.norm ℤ x : ZMod q) := by
  rw [← absNorm_span_int K, Int.cast_natCast]

theorem absNorm_span_congr {q : ℕ} {x y : 𝓞 K} (h : (q : 𝓞 K) ∣ x - y) :
    (Ideal.absNorm (Ideal.span {x}) : ZMod q) = (Ideal.absNorm (Ideal.span {y}) : ZMod q) := by
  rw [absNorm_span_zmod, absNorm_span_zmod, ← eisIso_symm_norm K, ← eisIso_symm_norm K y,
    ZMod.intCast_eq_intCast_iff]
  apply eis_norm_modEq
  have hh := map_dvd (eisIso K).symm h
  rw [map_natCast, map_sub] at hh
  exact hh

variable (q : ℕ) (χ : DirichletCharacter ℂ q)

def twist : Ideal (𝓞 K) →*₀ ℂ where
  toFun I := ξ₃ K I * χ (Ideal.absNorm I : ZMod q)
  map_zero' := by rw [map_zero, zero_mul]
  map_one' := by rw [map_one, map_one, Nat.cast_one, map_one, one_mul]
  map_mul' I J := by
    rw [map_mul, map_mul, Nat.cast_mul, map_mul, mul_mul_mul_comm]

theorem twist_apply (I : Ideal (𝓞 K)) :
    twist K q χ I = ξ₃ K I * χ (Ideal.absNorm I : ZMod q) := rfl

theorem norm_twist_le (I : Ideal (𝓞 K)) : ‖twist K q χ I‖ ≤ 1 := by
  rw [twist_apply, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_ξ₃_le K I)).trans (χ.norm_le_one _)

theorem twist_periodic {x y : 𝓞 K}
    (h : x - y ∈ Ideal.span ({((6 * q : ℕ) : 𝓞 K)} : Set (𝓞 K))) :
    twist K q χ (Ideal.span {x}) = twist K q χ (Ideal.span {y}) := by
  have hd := Ideal.mem_span_singleton.mp h
  rw [Nat.cast_mul, Nat.cast_ofNat] at hd
  have h₆ : (6 : 𝓞 K) ∣ x - y := dvd_trans (dvd_mul_right _ _) hd
  have hq : (q : 𝓞 K) ∣ x - y := dvd_trans (dvd_mul_left _ _) hd
  rw [twist_apply, twist_apply, ξ₃_periodic K (Ideal.mem_span_singleton.mpr h₆),
    absNorm_span_congr K hq]

theorem exists_twist_nontrivial [NeZero q] :
    ∃ u : 𝓞 K, (Algebra.norm ℤ u : ZMod (6 * q)) = 1 ∧
      twist K q χ (Ideal.span {u}) = EisInt.zeta3 := by
  obtain ⟨u, hd, hu⟩ := exists_ξ₃_norm_one_dvd K q (NeZero.pos q)
  have hd' : (q : ℤ) ∣ Algebra.norm ℤ u - 1 :=
    dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_left _ _) hd
  have hq : (Algebra.norm ℤ u : ZMod q) = 1 := by
    simpa only [Int.cast_one] using ((ZMod.intCast_eq_intCast_iff_dvd_sub
      (1 : ℤ) (Algebra.norm ℤ u) q).mpr hd').symm
  refine ⟨u, ?_, ?_⟩
  · simpa only [Int.cast_one] using ((ZMod.intCast_eq_intCast_iff_dvd_sub
      (1 : ℤ) (Algebra.norm ℤ u) (6 * q)).mpr hd).symm
  · rw [twist_apply, hu, absNorm_span_zmod, hq, map_one, mul_one]

theorem qDirCoeff_twist (n : ℕ) :
    qDirCoeff (twist K q χ) n = qDirCoeff (ξ₃ K) n * χ (n : ZMod q) := by
  rw [qDirCoeff, qDirCoeff, sum_mul]
  refine sum_congr rfl (fun I hI => ?_)
  rw [twist_apply, (mem_idealLayer.mp hI).2]

theorem qPrimeCoeff_twist (n : ℕ) :
    qPrimeCoeff (twist K q χ) n = qPrimeCoeff (ξ₃ K) n * χ (n : ZMod q) := by
  rw [qPrimeCoeff, qPrimeCoeff, sum_mul]
  refine sum_congr rfl (fun I hI => ?_)
  rw [twist_apply, (mem_idealLayer.mp hI).2, mul_assoc]

end CubicTrace

end

end

/- Character.Fourier -/
section

open NumberField CMGold Finset

noncomputable section

namespace CubicTrace

variable {q : ℕ} [NeZero q]

theorem stdAddChar_mul_nat (j : ZMod q) (n : ℕ) :
    ZMod.stdAddChar (j * (n : ZMod q)) =
      Complex.exp (((2 * Real.pi * (j.val / (q : ℝ)) * (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
  have he : j * (n : ZMod q) = ((j.val * n : ℕ) : ZMod q) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [he, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  push_cast
  congr 1
  ring

def normedDft (φ : ZMod q → ℂ) (j : ZMod q) : ℂ := (q : ℂ)⁻¹ * ZMod.dft φ j

theorem norm_normedDft_le (φ : ZMod q → ℂ) (hφ : ∀ j, ‖φ j‖ ≤ 1) (j : ZMod q) :
    ‖normedDft φ j‖ ≤ 1 := by
  have hd : ‖ZMod.dft φ j‖ ≤ (q : ℝ) := by
    rw [ZMod.dft_apply]
    calc
      _ ≤ ∑ k : ZMod q, ‖ZMod.stdAddChar (-(k * j)) • φ k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : ZMod q, (1 : ℝ) := by
        refine sum_le_sum fun k _ => ?_
        rw [norm_smul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]
        exact hφ k
      _ = (q : ℝ) := by simp
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [normedDft, norm_mul, norm_inv, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (q : ℝ)⁻¹)).trans
    (inv_mul_cancel₀ hq.ne').le

theorem periodic_expansion (φ : ZMod q → ℂ) (n : ℕ) :
    φ n = ∑ j : ZMod q, normedDft φ j *
      Complex.exp (((2 * Real.pi * (j.val / (q : ℝ)) * (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
  calc
    φ n = (ZMod.dft.symm (ZMod.dft φ)) (n : ZMod q) := by
      rw [LinearEquiv.symm_apply_apply]
    _ = _ := by
      rw [ZMod.invDFT_apply, smul_sum]
      refine sum_congr rfl (fun j _ => ?_)
      rw [smul_eq_mul, smul_eq_mul, normedDft, stdAddChar_mul_nat]
      ring

theorem sum_periodic_expansion (S : Finset ℕ) (f : ℕ → ℂ) (φ : ZMod q → ℂ) :
    ∑ n ∈ S, f n * φ (n : ZMod q) =
      ∑ j : ZMod q, normedDft φ j * ∑ n ∈ S, f n *
        Complex.exp (((2 * Real.pi * (j.val / (q : ℝ)) * (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
  simp_rw [periodic_expansion, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => sum_congr rfl (fun n _ => ?_))
  ring

theorem norm_periodic_twist_of_additive (S : Finset ℕ) (f : ℕ → ℂ) (φ : ZMod q → ℂ)
    (hφ : ∀ j, ‖φ j‖ ≤ 1) {M : ℝ}
    (hf : ∀ a : ℝ, ‖∑ n ∈ S, f n *
      Complex.exp (((2 * Real.pi * a * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤ M) :
    ‖∑ n ∈ S, f n * φ (n : ZMod q)‖ ≤ (q : ℝ) * M := by
  rw [sum_periodic_expansion]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : ZMod q, M := by
      refine sum_le_sum (fun j _ => ?_)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_normedDft_le φ hφ j)).trans (hf _)
    _ = _ := by simp

variable (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

theorem twist_dirBound_of_additive {C δ : ℝ}
    (h : ∀ X : ℕ, 1 ≤ X → ∀ a : ℝ, ‖∑ n ∈ Icc 1 X, qDirCoeff (ξ₃ K) n *
      Complex.exp (((2 * Real.pi * a * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤
        C * (X : ℝ) ^ (1 - δ)) (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) :
    DirBound (twist K m χ) δ (C * (m : ℝ)) := by
  intro N hN
  change ‖qDirSum (twist K m χ) N‖ ≤ _
  rw [qDirSum_eq_sum_qDirCoeff]
  simp_rw [qDirCoeff_twist]
  rw [mul_comm C, mul_assoc]
  exact norm_periodic_twist_of_additive (Icc 1 N) _ χ χ.norm_le_one (h N hN)

theorem twist_dirBound_of_saving (h : ∃ C : ℝ, 0 < C ∧
    ∀ X : ℕ, 1 ≤ X → ∀ a : ℝ, ‖∑ n ∈ Icc 1 X, qDirCoeff (ξ₃ K) n *
      Complex.exp (((2 * Real.pi * a * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤
        C * (X : ℝ) ^ (15 / 16 : ℝ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m),
      DirBound (twist K m χ) (1 / 16) (C * (m : ℝ)) := by
  obtain ⟨C, _, hC⟩ := h
  refine ⟨max 1 C, le_max_left _ _, fun m _ χ => ?_⟩
  apply twist_dirBound_of_additive K
  intro X hX a
  rw [show (1 : ℝ) - 1 / 16 = 15 / 16 by norm_num]
  exact (hC X hX a).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end CubicTrace

end

end

/- Character.Analytic -/
section

open NumberField CMGold

noncomputable section

namespace CubicTrace

variable (K : Type) [Field K] [NumberField K]

def ShortHeckeHyp : Prop :=
  ∀ {m : ℕ} [NeZero m] (ξ : Ideal (𝓞 K) →*₀ ℂ), (∀ I, ‖ξ I‖ ≤ 1) →
    (∀ x y : 𝓞 K, x - y ∈ Ideal.span {(m : 𝓞 K)} →
      ξ (Ideal.span {x}) = ξ (Ideal.span {y})) →
    ∀ L : ℂ → ℂ, AnalyticOnNhd ℂ L {s : ℂ | (23 : ℝ) / 24 < s.re} →
      (∀ s : ℂ, 2 < s.re → L s = LSeries (qDirCoeff ξ) s) →
      ∀ z : ℂ, (23 : ℝ) / 24 < z.re → L z ≠ 0

variable [IsCyclotomicExtension {3} ℚ K]

theorem twist_analytic (q : ℕ) (χ : DirichletCharacter ℂ q) {D : ℝ}
    (hD : 1 ≤ D) (hb : DirBound (twist K q χ) (1 / 16) D) :
    AnalyticOnNhd ℂ (qLFunction (twist K q χ)) {s : ℂ | (23 : ℝ) / 24 < s.re} := by
  intro s hs
  change (23 : ℝ) / 24 < s.re at hs
  exact qLFunction_analyticAt (by norm_num) (by norm_num) hD hb
    (s := s) (by linarith only [hs])

theorem twist_no_zero_of_dirBound (hh : ShortHeckeHyp K) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) {D : ℝ} (hD : 1 ≤ D)
    (hb : DirBound (twist K q χ) (1 / 16) D) :
    ∀ z : ℂ, (23 : ℝ) / 24 < z.re → qLFunction (twist K q χ) z ≠ 0 := by
  have : NeZero (6 * q) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne q)⟩
  exact hh (m := 6 * q) (twist K q χ) (norm_twist_le K q χ)
    (fun _ _ h => twist_periodic K q χ h) _ (twist_analytic K q χ hD hb)
    (fun s hs => qLFunction_eq_LSeries (norm_twist_le K q χ) (by linarith only [hs]))

end CubicTrace

end

end

/- Character.DirBound -/
section

open NumberField CMGold

noncomputable section

namespace CubicTrace

variable (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

theorem twist_dirBound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      DirBound (twist K q χ) (1 / 16) (C * (q : ℝ)) :=
  twist_dirBound_of_saving K (cubic_additive_saving K)

theorem twist_no_zero (hh : ShortHeckeHyp K) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    ∀ z : ℂ, (23 : ℝ) / 24 < z.re → qLFunction (twist K q χ) z ≠ 0 := by
  obtain ⟨C, hC, h⟩ := twist_dirBound K
  have hq : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  exact twist_no_zero_of_dirBound K hh q χ (one_le_mul_of_one_le_of_one_le hC hq) (h q χ)

end CubicTrace

end

end

/- Perron.Twisted -/
section

open NumberField CMGold Finset
noncomputable section
namespace CubicTrace

theorem twisted_prime_power (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] (hh : ShortHeckeHyp K) :
    ∃ C A δ : ℝ, 1 ≤ C ∧ 1 ≤ A ∧ 0 < δ ∧ δ < 1 ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ), 1 ≤ X →
        ‖∑ n ∈ Icc 1 X, qPrimeCoeff (ξ₃ K) n * χ (n : ZMod q)‖ ≤
          C * (q : ℝ) ^ A * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨B, hB, hb⟩ := qPrime_power K
  obtain ⟨C, hC, hc⟩ := twist_dirBound K
  refine ⟨B*C, 1, 1/192, one_le_mul_of_one_le_of_one_le hB hC, le_rfl,
    by norm_num, by norm_num, fun q _ χ X hX => ?_⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have h := hb (twist K q χ) (norm_twist_le K q χ)
    (one_le_mul_of_one_le_of_one_le hC hq) (hc q χ) (twist_no_zero K hh q χ) X hX
  simpa only [qPrimeCoeff_twist, Real.rpow_one, mul_assoc] using h

end CubicTrace
end

end
