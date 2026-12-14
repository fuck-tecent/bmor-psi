import Mathlib
import Conjectures.Erdos.P1201

/-! The quantitative Halász mean-value theorem `halasz_general_mean_value` comes from the
verified library module `Conjectures.Erdos.P1201` (namespace `OAI.TwoPointCorrelations`).
This file only converts its distance, range of `t` and error terms to the requested form. -/

namespace EpsMrtHalaszAux

open OAI.TwoPointCorrelations Filter

theorem primesUpTo_eq (N : ℕ) : primesUpTo N = Nat.primesLE N := by
  ext p
  simp [primesUpTo, Nat.mem_primesLE]

theorem dist_eq (f : ℕ → ℂ) (t : ℝ) (N : ℕ) :
    squaredDistance f (mrtArchimedeanTwist t) N =
      Finset.sum (Nat.primesLE N) (fun p : ℕ =>
        (1 - (f p * star (Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) /
          (p : ℝ)) := by
  unfold squaredDistance mrtArchimedeanTwist
  rw [primesUpTo_eq]
  rfl

theorem term_nonneg (f : ℕ → ℂ) (hfb : ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) (t : ℝ) (p : ℕ)
    (hp : p.Prime) :
    0 ≤ (1 - (f p * star (Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) /
      (p : ℝ) := by
  apply div_nonneg _ (Nat.cast_nonneg p)
  have h1 : (f p * star (Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re ≤
      ‖f p * star (Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))‖ :=
    Complex.re_le_norm _
  have h2 : ‖f p * star (Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))‖ ≤ 1 := by
    rw [norm_mul, norm_star, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hfb p hp.pos
  linarith

theorem mplus_le (M : ℝ) (hM : 0 ≤ M) :
    (M + 1) * Real.exp (-M) ≤ 2 * Real.exp (-M / 4) := by
  have h1 : 3 * M / 4 + 1 ≤ Real.exp (3 * M / 4) := Real.add_one_le_exp _
  have h2 : M + 1 ≤ 2 * Real.exp (3 * M / 4) := by linarith
  calc (M + 1) * Real.exp (-M) ≤ 2 * Real.exp (3 * M / 4) * Real.exp (-M) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 2 * Real.exp (3 * M / 4 + -M) := by rw [mul_assoc, Real.exp_add]
    _ = 2 * Real.exp (-M / 4) := by
        congr 2
        ring

theorem loglog_le (N : ℕ) (X : ℝ) (hX : 10 ≤ X) (hN : (N:ℝ) ≤ X) (hN2 : X / 2 ≤ N) :
    Real.log (Real.log N) / Real.log N ≤ 3 / (Real.log X) ^ (1/4 : ℝ) := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log X := ⟨_, rfl⟩
  rw [← hL]
  have hX0 : 0 < X := by linarith
  have hN0 : (0:ℝ) < N := by linarith
  have hN1 : (1:ℝ) < N := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos hN1
  have hL1 : 1 < L := by
    rw [hL]
    have h := Real.exp_one_lt_d9
    have h2 : Real.exp 1 < X := by linarith
    have h3 := Real.log_lt_log (Real.exp_pos 1) h2
    rwa [Real.log_exp] at h3
  have hLN : Real.log N ≤ L := by rw [hL]; exact Real.log_le_log hN0 hN
  have hLN2 : L / 2 ≤ Real.log N := by
    have h1 : Real.log (X/2) ≤ Real.log N := Real.log_le_log (by positivity) hN2
    rw [Real.log_div hX0.ne' (by norm_num)] at h1
    have h4 : Real.log 4 ≤ L := by rw [hL]; exact Real.log_le_log (by norm_num) (by linarith)
    have h5 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
    rw [← hL] at h1
    linarith
  have hll : Real.log (Real.log N) ≤ Real.log L := Real.log_le_log hlogN hLN
  have hw : 0 < L ^ (3/4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hlw : Real.log (L ^ (3/4 : ℝ)) = (3/4) * Real.log L := Real.log_rpow (by linarith) _
  have hlogL : Real.log L ≤ (4/3) * L ^ (3/4 : ℝ) := by
    have := Real.log_le_sub_one_of_pos hw
    rw [hlw] at this
    linarith
  have hq : 0 < L ^ (1/4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hprod : L ^ (3/4 : ℝ) * L ^ (1/4 : ℝ) = L := by
    rw [← Real.rpow_add (by linarith)]
    norm_num
  rw [div_le_div_iff₀ hlogN hq]
  calc Real.log (Real.log N) * L ^ (1/4 : ℝ) ≤ Real.log L * L ^ (1/4 : ℝ) :=
        mul_le_mul_of_nonneg_right hll hq.le
    _ ≤ (4/3) * L ^ (3/4 : ℝ) * L ^ (1/4 : ℝ) := mul_le_mul_of_nonneg_right hlogL hq.le
    _ = (4/3) * L := by rw [mul_assoc, hprod]
    _ ≤ 3 * Real.log N := by linarith

theorem main : ∃ B : ℝ, 0 < B ∧ ∀ X : ℝ, 10 ≤ X → ∀ f : ℕ → ℂ,
    f 1 = 1 → (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) →
    (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b) →
    ∀ M₁ : ℝ, M₁ = sInf {v : ℝ | ∃ t : ℝ, |t| ≤ X ∧
      v = Finset.sum (Nat.primesLE ⌊X⌋₊) (fun p : ℕ =>
        (1 - (f p * star (Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) /
          (p : ℝ))} →
    ‖Finset.sum (Finset.Icc 1 ⌊X⌋₊) f‖ ≤
      B * X * (Real.exp (-M₁ / 4) + 1 / (Real.log X) ^ (1 / 4 : ℝ)) := by
  obtain ⟨C, X₀, hC, hHal⟩ := halasz_general_mean_value
  have hev : ∀ᶠ x : ℝ in atTop, Real.log x ^ 8 / (1 * x + 0) < 1 :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 8 one_ne_zero).eventually (gt_mem_nhds one_pos)
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp hev
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = max (max T0 (X₀ + 1)) 10 := ⟨_, rfl⟩
  have hT10 : 10 ≤ T := by rw [hT]; exact le_max_right _ _
  have hTT0 : T0 ≤ T := by rw [hT]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hTX0 : X₀ + 1 ≤ T := by rw [hT]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = max (3 * C) (Real.log T ^ (1/4 : ℝ)) := ⟨_, rfl⟩
  have hB3 : 3 * C ≤ B := by rw [hB]; exact le_max_left _ _
  have hBT : Real.log T ^ (1/4 : ℝ) ≤ B := by rw [hB]; exact le_max_right _ _
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB3
  refine ⟨B, hB0, ?_⟩
  intro X hX f hf1 hfb hfm M₁ hM₁
  have hX0 : 0 < X := by linarith
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌊X⌋₊ := ⟨_, rfl⟩
  rw [← hNdef]
  rw [← hNdef] at hM₁
  have hNX : (N:ℝ) ≤ X := by rw [hNdef]; exact Nat.floor_le hX0.le
  have hXN : X < N + 1 := by rw [hNdef]; exact Nat.lt_floor_add_one X
  have hN9 : (9:ℝ) ≤ N := by linarith
  have hL0 : 0 < Real.log X := Real.log_pos (by linarith)
  have hq : 0 < Real.log X ^ (1/4 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hE : 0 < Real.exp (-M₁ / 4) := Real.exp_pos _
  have htriv : ‖Finset.sum (Finset.Icc 1 N) f‖ ≤ N := by
    calc ‖Finset.sum (Finset.Icc 1 N) f‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖f n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (1:ℝ) := by
          apply Finset.sum_le_sum
          intro n hn
          rw [Finset.mem_Icc] at hn
          exact hfb n (by omega)
      _ = N := by simp
  by_cases hbig : T ≤ X
  · have hX₀N : X₀ ≤ N := by linarith
    have hbdd : BddBelow {v : ℝ | ∃ t : ℝ, |t| ≤ X ∧
        v = Finset.sum (Nat.primesLE N) (fun p : ℕ =>
          (1 - (f p * star (Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) /
            (p : ℝ))} := by
      refine ⟨0, ?_⟩
      rintro v ⟨t, -, rfl⟩
      apply Finset.sum_nonneg
      intro p hp
      exact term_nonneg f hfb t p (Nat.prime_of_mem_primesLE hp)
    have hM0 : 0 ≤ M₁ := by
      rw [hM₁]
      apply Real.sInf_nonneg
      rintro v ⟨t, -, rfl⟩
      apply Finset.sum_nonneg
      intro p hp
      exact term_nonneg f hfb t p (Nat.prime_of_mem_primesLE hp)
    have hN0 : (0:ℝ) < N := by linarith
    have hlogN : Real.log N ≤ Real.log X := Real.log_le_log hN0 hNX
    have hlogN1 : 1 < Real.log N := by
      have h := Real.exp_one_lt_d9
      have h2 : Real.exp 1 < N := by linarith
      have h3 := Real.log_lt_log (Real.exp_pos 1) h2
      rwa [Real.log_exp] at h3
    have h8 : Real.log X ^ 8 < X := by
      have := hT0 X (le_trans hTT0 hbig)
      rw [one_mul, add_zero, div_lt_one hX0] at this
      exact this
    have h8' : Real.log N ^ 8 ≤ Real.log X ^ 8 := pow_le_pow_left₀ (by linarith) hlogN 8
    have hdist : ∀ t ∈ Set.Icc (-(Real.log (N : ℝ) ^ 8)) (Real.log (N : ℝ) ^ 8),
        M₁ ≤ squaredDistance f (mrtArchimedeanTwist t) N := by
      intro t ht
      have htX : |t| ≤ X := by
        rw [abs_le]
        constructor <;> linarith [ht.1, ht.2]
      rw [dist_eq, hM₁]
      apply csInf_le hbdd
      exact ⟨t, htX, rfl⟩
    have hmult : Multiplicative f := fun a b ha hb hab => hfm a b ha hb hab
    have hob : OneBounded f := fun n hn => hfb n hn
    have hH := hHal N hX₀N f hf1 hmult hob M₁ hM0 hdist
    have h1 := mplus_le M₁ hM0
    have h2 := loglog_le N X hX hNX (by linarith)
    have hll0 : 0 < Real.log (Real.log N) := Real.log_pos hlogN1
    have hpos1 : 0 ≤ (M₁ + 1) * Real.exp (-M₁) + Real.log (Real.log N) / Real.log N := by
      have : 0 ≤ (M₁ + 1) * Real.exp (-M₁) := by positivity
      have : 0 ≤ Real.log (Real.log N) / Real.log N := div_nonneg hll0.le (by linarith)
      linarith
    have hinv : 0 < 1 / Real.log X ^ (1/4 : ℝ) := by positivity
    calc ‖Finset.sum (Finset.Icc 1 N) f‖
        ≤ C * N * ((M₁ + 1) * Real.exp (-M₁) + Real.log (Real.log N) / Real.log N) := hH
      _ ≤ C * X * (2 * Real.exp (-M₁ / 4) + 3 / Real.log X ^ (1/4 : ℝ)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hNX hC.le) (by linarith) hpos1
          positivity
      _ ≤ 3 * C * X * (Real.exp (-M₁ / 4) + 1 / Real.log X ^ (1/4 : ℝ)) := by
          have hCX : 0 ≤ C * X := by positivity
          have e : 3 / Real.log X ^ (1/4 : ℝ) = 3 * (1 / Real.log X ^ (1/4 : ℝ)) := by ring
          rw [e]
          have hle : 2 * Real.exp (-M₁ / 4) + 3 * (1 / Real.log X ^ (1/4 : ℝ)) ≤
              3 * (Real.exp (-M₁ / 4) + 1 / Real.log X ^ (1/4 : ℝ)) := by linarith
          calc C * X * (2 * Real.exp (-M₁ / 4) + 3 * (1 / Real.log X ^ (1/4 : ℝ)))
              ≤ C * X * (3 * (Real.exp (-M₁ / 4) + 1 / Real.log X ^ (1/4 : ℝ))) :=
                mul_le_mul_of_nonneg_left hle hCX
            _ = 3 * C * X * (Real.exp (-M₁ / 4) + 1 / Real.log X ^ (1/4 : ℝ)) := by ring
      _ ≤ B * X * (Real.exp (-M₁ / 4) + 1 / Real.log X ^ (1/4 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB3 hX0.le)
          positivity
  · push_neg at hbig
    have hLle : Real.log X ^ (1/4:ℝ) ≤ B := by
      have h : Real.log X ^ (1/4:ℝ) ≤ Real.log T ^ (1/4:ℝ) :=
        Real.rpow_le_rpow hL0.le (Real.log_le_log hX0 hbig.le) (by norm_num)
      exact le_trans h hBT
    calc ‖Finset.sum (Finset.Icc 1 N) f‖ ≤ N := htriv
      _ ≤ X := hNX
      _ = B * X * (1 / B) := by field_simp
      _ ≤ B * X * (1 / Real.log X ^ (1/4:ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact one_div_le_one_div_of_le hq hLle
      _ ≤ B * X * (Real.exp (-M₁ / 4) + 1 / Real.log X ^ (1/4:ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith

end EpsMrtHalaszAux

open EpsMrtHalaszAux in
theorem Conjectures.Erdos.EpsMrtHalaszBound : (letI := Classical.propDecidable;
∃ B : ℝ, 0 < B ∧ ∀ X : ℝ, 10 ≤ X → ∀ f : ℕ → ℂ,
  f 1 = 1 → (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) →
  (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b) →
  let M₁ : ℝ := sInf {v : ℝ | ∃ t : ℝ, |t| ≤ X ∧
    v = Finset.sum (Nat.primesLE ⌊X⌋₊) (fun p : ℕ =>
      (1 - (f p * star (Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) / (p : ℝ))}
  ‖Finset.sum (Finset.Icc 1 ⌊X⌋₊) f‖ ≤
    B * X * (Real.exp (-M₁ / 4) + 1 / (Real.log X) ^ (1 / 4 : ℝ))) := by
  obtain ⟨B, hB, h⟩ := main
  refine ⟨B, hB, ?_⟩
  intro X hX f hf1 hfb hfm M₁
  exact h X hX f hf1 hfb hfm M₁ rfl
