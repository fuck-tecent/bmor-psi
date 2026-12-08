import Mathlib
import Main
import Conjectures.Goldbach.KcTargetLem23CharacterSumsV2

open Filter Finset Real
open scoped Topology BigOperators

namespace KcFew132

theorem ev_power (a b c : ℝ) (hab : a < b) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, L ^ a ≤ c * L ^ b := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop (1 / c)
  filter_upwards [ht, eventually_ge_atTop (1 : ℝ)] with L hL hL1
  have hL0 : 0 < L := by linarith
  have hm := mul_le_mul_of_nonneg_left hL hc.le
  have h1 : 1 ≤ c * L ^ (b - a) := by simpa [hc.ne'] using hm
  have hm' := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hL0.le a)
  calc L ^ a ≤ c * L ^ (b - a) * L ^ a := by simpa using hm'
    _ = c * L ^ b := by rw [mul_assoc, ← Real.rpow_add hL0]; congr 1; ring

theorem ev_poly_exp (a c : ℝ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, L ^ a ≤ c * Real.exp L := by
  filter_upwards [(isLittleO_rpow_exp_atTop a).bound hc,
    eventually_ge_atTop (1 : ℝ)] with L hL hL1
  have hL0 : 0 < L := by linarith
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL0 a),
    abs_of_pos (Real.exp_pos L)] using hL

theorem ev_subexp (a c : ℝ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, L ^ a ≤ c * Real.exp (L ^ ((4 : ℝ) / 5)) := by
  have hh := (tendsto_rpow_atTop (show 0 < ((4 : ℝ) / 5) by norm_num)).eventually
    (ev_poly_exp (a / ((4 : ℝ) / 5)) c hc)
  filter_upwards [hh, eventually_ge_atTop (1 : ℝ)] with L hL hL1
  have hL0 : 0 < L := by linarith
  rwa [← Real.rpow_mul hL0.le,
    show (4 : ℝ) / 5 * (a / (4 / 5)) = a by ring] at hL

theorem ev_shift_poly (B : ℝ) (hB : 0 < B) :
    ∀ᶠ L : ℝ in atTop, 2 * (L + 1) ^ (2 * B) ≤ Real.exp L := by
  have hc : 0 < 1 / (2 * (2 : ℝ) ^ (2 * B)) := by positivity
  filter_upwards [ev_poly_exp (2 * B) _ hc,
    eventually_ge_atTop (1 : ℝ)] with L hL hL1
  have hL0 : 0 < L := by linarith
  have hpow : (L + 1) ^ (2 * B) ≤ (2 : ℝ) ^ (2 * B) * L ^ (2 * B) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hL0.le]
    exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have hh := mul_le_mul_of_nonneg_left hL (show 0 ≤ 2 * (2 : ℝ) ^ (2 * B) by positivity)
  have he : 2 * (2 : ℝ) ^ (2 * B) * (1 / (2 * (2 : ℝ) ^ (2 * B)) * Real.exp L) =
      Real.exp L := by field_simp
  rw [he] at hh
  nlinarith

theorem log_argument {X P : ℝ} {q : ℕ} [NeZero q]
    (hX : 5 ≤ Real.log X) (hX0 : 0 < X) (hP : 3 ≤ P)
    (hq : (q : ℝ) ≤ X ^ 3) (hPX : P ≤ 4 * X) :
    0 ≤ Real.log (6 * (q : ℝ) * P) ∧
      Real.log (6 * (q : ℝ) * P) ≤ 6 * Real.log X := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hP0 : 0 < P := by linarith
  have harg : 0 < 6 * (q : ℝ) * P := by positivity
  refine ⟨Real.log_nonneg (by nlinarith), ?_⟩
  have hm : 6 * (q : ℝ) * P ≤ 24 * X ^ 4 := by
    calc _ ≤ 6 * X ^ 3 * (4 * X) := by gcongr
      _ = _ := by ring
  have hh := Real.log_le_log harg hm
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ hX0.ne'), Real.log_pow] at hh
  have h24 : Real.log 24 ≤ 5 := by
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h24' : Real.log 24 ≤ Real.log ((2 : ℝ) ^ 5) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h24'
    norm_num at h24'
    linarith
  norm_num at hh
  linarith

theorem uniform_prime_bound {C : ℝ} (hC : 0 < C)
    (hb : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ P : ℝ, 3 ≤ P → ∀ u v : ℕ, u ≤ v → P ≤ (u : ℝ) → (v : ℝ) ≤ 2 * P → ∀ t : ℝ,
        ‖∑ p ∈ (Finset.Icc u v).filter Nat.Prime,
          χ (p : ZMod q) * Complex.exp ((Real.log (p : ℝ) : ℂ) * (t : ℂ) * Complex.I)‖ ≤
          C * Real.sqrt (3 * P) * (Real.log (6 * (q : ℝ) * P)) ^ 2 * (1 + |t|))
    {X A P : ℝ} (hX : 5 ≤ Real.log X) (hX0 : 0 < X) (hA : 0 < A)
    (hconst : 4 * C * 6 ^ 2 ≤ (Real.log X) ^ 2)
    (hP : (Real.log X) ^ (4 * A + 8) ≤ P) (hP3 : 3 ≤ P) (hPX : P ≤ 4 * X)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hq : (q : ℝ) ≤ X ^ 3) (u v : ℕ) (huv : u ≤ v)
    (hu : P ≤ (u : ℝ)) (hv : (v : ℝ) ≤ 2 * P) (t : ℝ) (ht : |t| ≤ (Real.log X) ^ A) :
    ‖∑ p ∈ (Finset.Icc u v).filter Nat.Prime,
      χ (p : ZMod q) * Complex.exp ((Real.log (p : ℝ) : ℂ) * (t : ℂ) * Complex.I)‖ ≤
      P * (Real.log X) ^ (-A) := by
  obtain ⟨hell0, hell⟩ := log_argument hX hX0 hP3 hq hPX
  exact (hb q χ hχ P hP3 u v huv hu hv t).trans
    (KcCharacterFinal.scalar_bound hC (by norm_num : (0 : ℝ) < 6) hX hA
      hconst hP hell0 hell (abs_nonneg t) ht)

theorem cpow_phase (p : ℕ) (hp : p.Prime) (t : ℝ) :
    (p : ℂ) ^ ((t : ℂ) * Complex.I) =
      Complex.exp ((Real.log (p : ℝ) : ℂ) * (t : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero)]
  have hlog : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by simp, Complex.ofReal_log (Nat.cast_nonneg p)]
  rw [hlog, mul_assoc]

theorem real_interval_eq {A B H : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (hBH : B ≤ H) :
    (Finset.Icc 1 (Nat.ceil H)).filter (fun p : ℕ => p.Prime ∧ A < (p : ℝ) ∧ (p : ℝ) ≤ B) =
      (Finset.Icc (Nat.floor A + 1) (Nat.floor B)).filter Nat.Prime := by
  classical
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hp1, hpH⟩, hprime, hAp, hpB⟩
    refine ⟨⟨?_, (Nat.le_floor_iff (hA.trans hAB)).mpr hpB⟩, hprime⟩
    exact Nat.succ_le_of_lt ((Nat.floor_lt hA).mpr hAp)
  · rintro ⟨⟨hAp, hpB⟩, hprime⟩
    have hpB' : (p : ℝ) ≤ B := (Nat.le_floor_iff (hA.trans hAB)).mp hpB
    refine ⟨⟨by omega, by exact_mod_cast hpB'.trans (hBH.trans (Nat.le_ceil H))⟩, hprime, ?_, hpB'⟩
    exact (Nat.floor_lt hA).mp (by omega)

theorem cardinal_absorb {L F ε a : ℝ} (hL : 2 ≤ L) (hε : 0 < ε) (ha : 1 ≤ a)
    (hF : L ^ (a / ε) ≤ F) : 1 ≤ (1 / 2 : ℝ) * F ^ ε := by
  have hL0 : 0 < L := by linarith
  have hF0 : 0 < F := (Real.rpow_pos_of_pos hL0 _).trans_le hF
  have hm := Real.rpow_le_rpow (Real.rpow_nonneg hL0.le _) hF hε.le
  rw [← Real.rpow_mul hL0.le, div_mul_cancel₀ _ hε.ne'] at hm
  have hLa : L ≤ L ^ a := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L) ha
  linarith

theorem large_P {L A P : ℝ} (hL : 5 ≤ L) (hA : 0 < A)
    (hP : L ^ (4 * A + 8) ≤ P) : 3 ≤ P := by
  have h1 : L ≤ L ^ (4 * A + 8) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L)
      (show (1 : ℝ) ≤ 4 * A + 8 by linarith)
  linarith

set_option maxHeartbeats 1000000 in
theorem marked_bound {C : ℝ} (hC : 0 < C)
    (hb : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ P : ℝ, 3 ≤ P → ∀ u v : ℕ, u ≤ v → P ≤ (u : ℝ) → (v : ℝ) ≤ 2 * P → ∀ t : ℝ,
        ‖∑ p ∈ (Finset.Icc u v).filter Nat.Prime,
          χ (p : ZMod q) * Complex.exp ((Real.log (p : ℝ) : ℂ) * (t : ℂ) * Complex.I)‖ ≤
          C * Real.sqrt (3 * P) * (Real.log (6 * (q : ℝ) * P)) ^ 2 * (1 + |t|))
    {X K P : ℝ} (hX : 5 ≤ Real.log X) (hX0 : 0 < X) (hK : 1 ≤ K)
    (hconst : 4 * C * 6 ^ 2 ≤ (Real.log X) ^ 2)
    (hP : (Real.log X) ^ (4 * (K + 1) + 8) ≤ P) (hPX : P ≤ 4 * X)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hq : (q : ℝ) ≤ X ^ 3) (k₁ k₂ : ℕ) (hk : k₁ < k₂)
    (hk₂ : k₂ ≤ Nat.ceil ((Real.log X) ^ K)) (j : ℤ)
    (hj : |(j : ℝ)| ≤ (Real.log X) ^ (2 * K + 1) + 1) :
    ‖∑ p ∈ (Finset.Icc 1 (Nat.ceil (8 * X))).filter (fun p : ℕ => p.Prime ∧
        P * (1 + (k₁ : ℝ) / (Nat.ceil ((Real.log X) ^ K) : ℝ)) < (p : ℝ) ∧
        (p : ℝ) ≤ P * (1 + (k₂ : ℝ) / (Nat.ceil ((Real.log X) ^ K) : ℝ))),
      χ (p : ZMod q) * (p : ℂ) ^
        ((((j : ℝ) * (Real.log X) ^ (-K - 1) : ℝ) : ℂ) * Complex.I)‖ ≤
      P * (Real.log X) ^ (-K) := by
  classical
  let L := Real.log X
  let H := Nat.ceil (L ^ K)
  have hL : 5 ≤ L := hX
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hP3 : 3 ≤ P := large_P hL (by linarith) hP
  have hP0 : 0 < P := by linarith
  have hHpos : 0 < (H : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hL0 K) (Nat.le_ceil _)
  have hk₂' : (k₂ : ℝ) ≤ H := by exact_mod_cast hk₂
  have hk₁' : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk.le
  let A := P * (1 + (k₁ : ℝ) / (H : ℝ))
  let B := P * (1 + (k₂ : ℝ) / (H : ℝ))
  have hPA : P ≤ A := by dsimp [A]; nlinarith [div_nonneg (Nat.cast_nonneg k₁) hHpos.le]
  have hAB : A ≤ B := by dsimp [A, B]; gcongr
  have hB2 : B ≤ 2 * P := by
    have hh : (k₂ : ℝ) / (H : ℝ) ≤ 1 := (div_le_one hHpos).mpr hk₂'
    dsimp [B]
    nlinarith
  have hA0 : 0 ≤ A := hP0.le.trans hPA
  have hBH : B ≤ 8 * X := by linarith
  have hs := real_interval_eq hA0 hAB hBH
  change ((Finset.Icc 1 (Nat.ceil (8 * X))).filter (fun p : ℕ => p.Prime ∧ A < (p : ℝ) ∧ (p : ℝ) ≤ B)) = _ at hs
  change ‖∑ p ∈ (Finset.Icc 1 (Nat.ceil (8 * X))).filter (fun p : ℕ => p.Prime ∧ A < (p : ℝ) ∧ (p : ℝ) ≤ B),
    χ (p : ZMod q) * (p : ℂ) ^ ((((j : ℝ) * L ^ (-K - 1) : ℝ) : ℂ) * Complex.I)‖ ≤ P * L ^ (-K)
  rw [hs]
  by_cases huv : Nat.floor A + 1 ≤ Nat.floor B
  · have hu : P ≤ ((Nat.floor A + 1 : ℕ) : ℝ) := by
      have hh : A < ((Nat.floor A + 1 : ℕ) : ℝ) := by simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one A
      linarith
    have hv : ((Nat.floor B : ℕ) : ℝ) ≤ 2 * P := (Nat.floor_le (hA0.trans hAB)).trans hB2
    have ht : |(j : ℝ) * L ^ (-K - 1)| ≤ L ^ (K + 1) := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hL0 _)]
      have hm := mul_le_mul_of_nonneg_right hj (Real.rpow_nonneg hL0.le (-K - 1))
      have he : (L ^ (2 * K + 1) + 1) * L ^ (-K - 1) = L ^ K + L ^ (-K - 1) := by
        rw [add_mul, one_mul, ← Real.rpow_add hL0]
        congr 1
        ring
      rw [he] at hm
      have hsmall : L ^ (-K - 1) ≤ L ^ K :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have hbig : 2 * L ^ K ≤ L ^ (K + 1) := by
        rw [Real.rpow_add_one hL0.ne']
        nlinarith [Real.rpow_pos_of_pos hL0 K]
      linarith
    have hh := uniform_prime_bound hC hb hX hX0 (by linarith : 0 < K + 1)
      hconst hP hP3 hPX q χ hχ hq _ _ huv hu hv ((j : ℝ) * L ^ (-K - 1)) ht
    have he : (∑ p ∈ (Finset.Icc (Nat.floor A + 1) (Nat.floor B)).filter Nat.Prime,
        χ (p : ZMod q) * (p : ℂ) ^ ((((j : ℝ) * L ^ (-K - 1) : ℝ) : ℂ) * Complex.I)) =
      ∑ p ∈ (Finset.Icc (Nat.floor A + 1) (Nat.floor B)).filter Nat.Prime,
        χ (p : ZMod q) * Complex.exp ((Real.log (p : ℝ) : ℂ) *
          (((j : ℝ) * L ^ (-K - 1) : ℝ) : ℂ) * Complex.I) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [cpow_phase p (Finset.mem_filter.mp hp).2]
    rw [he]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) hP0.le)
  · rw [Finset.Icc_eq_empty_of_lt (by omega : Nat.floor B < Nat.floor A + 1)]
    simp only [Finset.filter_empty, Finset.sum_empty, norm_zero]
    positivity

end KcFew132


namespace KcFew132

open Finset
open scoped Classical

theorem primitive_principal_level {q : ℕ} (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hprincipal : χ = 1) :
    q = 1 := by
  letI : NeZero q := ⟨by omega⟩
  have hc := (DirichletCharacter.isPrimitive_def χ).mp hχ
  rw [hprincipal, DirichletCharacter.conductor_one] at hc
  exact hc.symm

theorem card_le_one (T : Finset (Σ q : ℕ, DirichletCharacter ℂ q))
    (hT : ∀ x ∈ T, 1 ≤ x.1 ∧ x.2.IsPrimitive ∧ x.2 = 1) :
    T.card ≤ 1 := by
  have heq : ∀ x ∈ T, x = (⟨1, 1⟩ : Σ q : ℕ, DirichletCharacter ℂ q) := by
    rintro ⟨q, χ⟩ hx
    obtain ⟨hq, hprimitive, hprincipal⟩ := hT ⟨q, χ⟩ hx
    have hq1 := primitive_principal_level hq χ hprimitive hprincipal
    change q = 1 at hq1
    subst q
    exact congrArg (Sigma.mk 1) hprincipal
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact (heq x hx).trans (heq y hy).symm


end KcFew132


namespace KcFew132

open Filter Real

theorem eventually_mark_threshold (A : ℝ) (hA : 0 < A) :
    ∀ᶠ L : ℝ in atTop,
      L ^ (-(A + 2)) ≤ (1 / 2 : ℝ) * (L + 1) ^ (-A - 1) := by
  filter_upwards [eventually_ge_atTop (max 1 ((2 : ℝ) ^ (A + 2)))] with L hL
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := by linarith
  have hpow : (2 : ℝ) ^ (A + 2) ≤ L := (le_max_right _ _).trans hL
  have htwo : 2 * (2 : ℝ) ^ (A + 1) ≤ L := by
    have he : (2 : ℝ) ^ (A + 2) = 2 * (2 : ℝ) ^ (A + 1) := by
      calc
        _ = (2 : ℝ) ^ (1 + (A + 1)) := by congr 1; ring
        _ = _ := by
          simpa only [Real.rpow_one] using
            (Real.rpow_add (by norm_num : (0 : ℝ) < 2) 1 (A + 1))
    rwa [← he]
  have hmul : 2 * (L + 1) ^ (A + 1) ≤ L ^ (A + 2) := calc
    _ ≤ 2 * (2 * L) ^ (A + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    _ = (2 * (2 : ℝ) ^ (A + 1)) * L ^ (A + 1) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hL0.le]
      ring
    _ ≤ L * L ^ (A + 1) := mul_le_mul_of_nonneg_right htwo (by positivity)
    _ = L ^ (A + 2) := by
      have he : L ^ (1 + (A + 1)) = L * L ^ (A + 1) := by
        simpa only [Real.rpow_one] using Real.rpow_add hL0 1 (A + 1)
      rw [← he]
      congr 1
      ring
  calc
    _ = (L ^ (A + 2))⁻¹ := Real.rpow_neg hL0.le _
    _ ≤ (2 * (L + 1) ^ (A + 1))⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).mpr hmul
    _ = _ := by
      rw [show -A - 1 = -(A + 1) by ring,
        Real.rpow_neg (by linarith : (0 : ℝ) ≤ L + 1), mul_inv_rev]
      norm_num
      ring


end KcFew132
