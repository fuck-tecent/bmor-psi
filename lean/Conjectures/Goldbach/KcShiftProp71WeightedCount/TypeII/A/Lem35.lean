import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.Pair

/-! Block H-A: Lemma 3.5 (fixed pair) of the fixed-shift paper (owner KSA), with the
consequences of `x` large for the data of Theorem 2.3 shared by Lemmas 3.2, 3.5, 3.6. -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShiftTII.HA

open KcShiftTII

/-- Consequences of `x` large for the data of Theorem 2.3. -/
lemma data_setup {x θ₂ δ C ζ ζβ B₀ : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    {M₁ M₂ a b c₂ d₂ : ℕ} {α β : ℕ → ℂ} (hB : 2 ≤ B₀) (hδ : 0 < δ) (hxpos : 0 < x)
    (hL20 : Real.exp 20 ≤ Real.log x) (hLN : 2 * ((N.natAbs : ℝ) + 1) ≤ Real.log x)
    (hLk : 32 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x)
    (hD : TIIData x N k lam B₀ θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β) :
    1 < Real.log x ∧ 3 ≤ 4 * M₁ * M₂ ∧
    (∀ m ∈ Finset.Ioc a b, ∀ n ∈ Finset.Ioc c₂ d₂, 1 ≤ m * n ∧ m * n ≤ 4 * M₁ * M₂) ∧
    Real.log ((4 * M₁ * M₂ : ℕ) : ℝ) ≤ 2 * Real.log x ∧
    (∀ Y a', a' ∈ AY x N k lam Y → (a' : ℝ) ≤ ((4 * M₁ * M₂ : ℕ) : ℝ) ^ (1 / 8 : ℝ)) ∧
    (∀ Y a' p, a' ∈ AY x N k lam Y → p.Prime → p ∣ a' →
      Real.log x ^ B₀ < (p : ℝ) ∧ (N.natAbs : ℝ) < p) ∧
    (∀ m, ‖α m‖ ≤ Real.log x ^ C) ∧ (∀ n, ‖β n‖ ≤ Real.log x ^ C) ∧
    (M₁ : ℝ) * (M₂ : ℝ) ≤ x ∧ 1 ≤ M₁ ∧ 1 ≤ M₂ := by
  obtain ⟨hF, hR, hCo⟩ := hD
  obtain ⟨hM₁, hM₂, hX1, hX2, haM, hbM, hcM, hdM⟩ := hR
  have he20 : (21 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
  have hL1 : 1 < Real.log x := by linarith
  have hx1 : 1 ≤ x := by
    have := Real.add_one_le_exp (Real.log x)
    rw [Real.exp_log hxpos] at this; linarith
  have hx4 : 4 ≤ x := by
    have := Real.add_one_le_exp (Real.log x)
    rw [Real.exp_log hxpos] at this; linarith
  have hM₁1 : 1 ≤ M₁ := by
    have : (1 : ℝ) ≤ M₁ := le_trans (Real.one_le_rpow hx1 hδ.le) hM₁
    exact_mod_cast this
  have hM₂1 : 1 ≤ M₂ := by
    have : (1 : ℝ) ≤ M₂ := le_trans (Real.one_le_rpow hx1 hδ.le) hM₂
    exact_mod_cast this
  have hB0 : 0 < B₀ := by linarith
  have hT3 : 3 ≤ 4 * M₁ * M₂ := by nlinarith
  have hTR : ((4 * M₁ * M₂ : ℕ) : ℝ) = 4 * ((M₁ : ℝ) * (M₂ : ℝ)) := by push_cast; ring
  refine ⟨hL1, hT3, ?_, ?_, ?_, ?_, hCo.1, hCo.2.1, hX2, hM₁1, hM₂1⟩
  · intro m hm n hn
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp hm
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    calc m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * M₁ * M₂ := by ring
  · have hT0 : (0 : ℝ) < ((4 * M₁ * M₂ : ℕ) : ℝ) := by
      have : (0 : ℝ) < 3 := by norm_num
      exact lt_of_lt_of_le this (by exact_mod_cast hT3)
    have hle : ((4 * M₁ * M₂ : ℕ) : ℝ) ≤ x ^ 2 := by
      rw [hTR]; nlinarith
    calc Real.log ((4 * M₁ * M₂ : ℕ) : ℝ) ≤ Real.log (x ^ 2) := Real.log_le_log hT0 hle
      _ = 2 * Real.log x := by rw [Real.log_pow]; push_cast; ring
  · intro Y a' ha'
    have h1 := AY_le_exp hF hB0 hL1 ha'
    have h2 : 2 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x * (3 / 32) := by nlinarith
    have h3 : Real.exp (2 * (k : ℝ) * Real.log x ^ θ₂) ≤ x ^ (3 / 32 : ℝ) := by
      rw [Real.rpow_def_of_pos hxpos]; exact Real.exp_le_exp.mpr h2
    have h4 : x ^ (3 / 32 : ℝ) = (x ^ (3 / 4 : ℝ)) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_mul hxpos.le]; norm_num
    have h5 : (x ^ (3 / 4 : ℝ)) ^ (1 / 8 : ℝ) ≤ ((4 * M₁ * M₂ : ℕ) : ℝ) ^ (1 / 8 : ℝ) := by
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      rw [hTR]
      have : (0 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by positivity
      linarith
    linarith
  · intro Y a' p ha' hp hpa
    have h1 := (AY_prime_mark hF hB0 hL1 ha' hp hpa).1
    have hLpos : 0 < Real.log x := by linarith
    have h2 : Real.log x ^ B₀ ≤ Real.exp (lam 1) := by
      rw [Real.rpow_def_of_pos hLpos]
      exact Real.exp_le_exp.mpr (by linarith [hF.1])
    have h3 : Real.log x ≤ Real.log x ^ B₀ := by
      have := Real.rpow_le_rpow_of_exponent_le hL1.le (show (1 : ℝ) ≤ B₀ by linarith)
      rwa [Real.rpow_one] at this
    exact ⟨lt_of_le_of_lt h2 h1, by linarith⟩

/-- The constant of the pair bound. -/
lemma pow_C_four {L C : ℝ} (hL : 0 < L) : (L ^ C) ^ 4 = L ^ (4 * C) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]; norm_num; ring_nf

/-- Lemma 3.5(ii) for one pair, with an explicit constant. -/
lemma fixed_pair_core {C₃₁ : ℝ} (hC : 0 < C₃₁)
    (h31 : ∀ T : ℕ, 3 ≤ T → ∀ a k ℓ : ℕ, Squarefree a →
      a.primeFactors.card = k → ℓ ∣ a → 1 ≤ ℓ → (ℓ : ℝ) ≤ (T : ℝ) ^ (1 / 8 : ℝ) → ∀ u₀ : ℤ,
      ∑ u ∈ (Finset.Icc 1 T).filter (fun u : ℕ => (u : ℤ) % (ℓ : ℤ) = u₀ % (ℓ : ℤ)),
          ((u.divisors.card : ℝ) ^ 2) ≤
        C₃₁ * (8 : ℝ) ^ k * ((T : ℝ) / (ℓ : ℝ)) * Real.log (T : ℝ) ^ 3)
    {x θ₂ δ C ζ ζβ B₀ : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    {M₁ M₂ a b c₂ d₂ : ℕ} {α β : ℕ → ℂ} (hB : 2 ≤ B₀) (hδ : 0 < δ) (hxpos : 0 < x)
    (hL20 : Real.exp 20 ≤ Real.log x) (hLN : 2 * ((N.natAbs : ℝ) + 1) ≤ Real.log x)
    (hLk : 32 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x)
    (hD : TIIData x N k lam B₀ θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β)
    {Y : ℕ} (hY : 1 ≤ Y) {a' b' : ℕ} (ha' : a' ∈ AY x N k lam Y) (hb' : b' ∈ AY x N k lam Y)
    (t : ℤ) :
    (∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
        if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N
        then ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ else 0) ≤
      32 * C₃₁ * (8 : ℝ) ^ k * (Nat.gcd a' b' : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) *
        Real.log x ^ (4 * C + 3) := by
  classical
  obtain ⟨hL1, hT3, hmn, hlogT, hAT, _, hα, hβ, _, _, _⟩ :=
    data_setup hB hδ hxpos hL20 hLN hLk hD
  have hF := hD.1
  have hB0 : 0 < B₀ := by linarith
  set T := 4 * M₁ * M₂ with hT
  set L := Real.log x with hLdef
  have hLpos : 0 < L := by linarith
  have e : ∀ m r n s : ℕ, ((b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N) =
      ((b' : ℤ) * ((m * n : ℕ) : ℤ) - (a' : ℤ) * ((r * s : ℕ) : ℤ) = t * N) := by
    intro m r n s; push_cast; ring_nf
  simp only [e]
  have h4 := sum4_le (fun u l => (b' : ℤ) * (u : ℤ) - (a' : ℤ) * (l : ℤ) = t * N)
    (Finset.Ioc a b) (Finset.Ioc c₂ d₂) T hmn (fun m => ‖α m‖) (fun n => ‖β n‖) (L ^ C)
    (fun m => ⟨norm_nonneg _, hα m⟩) (fun n => ⟨norm_nonneg _, hβ n⟩)
  refine le_trans h4 ?_
  obtain ⟨⟨haY, _⟩, hasq, hacard, _⟩ := AY_facts hF hB0 hL1 ha'
  obtain ⟨⟨hbY, _⟩, hbsq, hbcard, _⟩ := AY_facts hF hB0 hL1 hb'
  have hp := pair_tau_bound hC h31 T hT3 a' b' k hasq hacard hbsq hbcard
    (hAT Y a' ha') (hAT Y b' hb') t N
  rw [pow_C_four hLpos]
  have hLC : 0 ≤ L ^ (4 * C) := by positivity
  refine le_trans (mul_le_mul_of_nonneg_left hp hLC) ?_
  have hYR : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have haYR : (Y : ℝ) ≤ a' := by exact_mod_cast haY
  have hbYR : (Y : ℝ) ≤ b' := by exact_mod_cast hbY
  have hinv : (1 / (a' : ℝ) + 1 / (b' : ℝ)) / 2 ≤ 1 / (Y : ℝ) := by
    have h1 : 1 / (a' : ℝ) ≤ 1 / (Y : ℝ) := one_div_le_one_div_of_le (by linarith) haYR
    have h2 : 1 / (b' : ℝ) ≤ 1 / (Y : ℝ) := one_div_le_one_div_of_le (by linarith) hbYR
    linarith
  have hlogT0 : 0 ≤ Real.log (T : ℝ) := by
    apply Real.log_nonneg; exact_mod_cast (show 1 ≤ T by omega)
  have hlog3 : Real.log (T : ℝ) ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ hlogT0 hlogT 3
  have hTR : (T : ℝ) = 4 * ((M₁ : ℝ) * (M₂ : ℝ)) := by rw [hT]; push_cast; ring
  have hg0 : (0 : ℝ) ≤ (Nat.gcd a' b' : ℝ) := Nat.cast_nonneg _
  have hL43 : L ^ (4 * C + 3) = L ^ (4 * C) * L ^ 3 := by
    rw [Real.rpow_add hLpos]; norm_num
  rw [hL43]
  have hX0 : (0 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by positivity
  calc L ^ (4 * C) * (C₃₁ * 8 ^ k * (T : ℝ) * Real.log (T : ℝ) ^ 3 * (Nat.gcd a' b' : ℝ) *
        ((1 / (a' : ℝ) + 1 / (b' : ℝ)) / 2))
      ≤ L ^ (4 * C) * (C₃₁ * 8 ^ k * (T : ℝ) * (2 * L) ^ 3 * (Nat.gcd a' b' : ℝ) *
        (1 / (Y : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hLC
        apply mul_le_mul _ hinv (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_right _ hg0
        exact mul_le_mul_of_nonneg_left hlog3 (by positivity)
    _ = 32 * C₃₁ * 8 ^ k * (Nat.gcd a' b' : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) *
        (L ^ (4 * C) * L ^ 3) := by
        rw [hTR]; ring

/-- Prime factors of elements of `A_Y` do not divide `N`; hence `gcd(a, N) = 1`. -/
lemma AY_coprime_N {N : ℤ} {a' : ℕ} (hN : N ≠ 0)
    (hmark : ∀ p, p.Prime → p ∣ a' → (N.natAbs : ℝ) < p) : Nat.Coprime a' N.natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpN
  have h1 := hmark p hp hpa
  have h2 : p ≤ N.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hN) hpN
  have : (p : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast h2
  linarith

theorem lem35 : Lem35Stmt := by
  intro θ₂ ζ δ C ζβ B₀ k hθ hθ2 hθζ hζ1 hδ hδ2 hC hB₀ hk N hN
  obtain ⟨C₃₁, hC31, h31⟩ := tau_sq_prog
  refine ⟨32 * C₃₁ * (8 : ℝ) ^ k, by positivity, ?_⟩
  obtain ⟨x₀, hx₀3, hx₀⟩ := x_large (ζ := ζ) N hθ (by linarith) hθζ hk
  refine ⟨x₀, hx₀3, fun x hx => ?_⟩
  obtain ⟨hxpos, hL20, hLN, _, hLk⟩ := hx₀ x hx
  intro lam M₁ M₂ a b c₂ d₂ α β hD Y hY a' ha' b' hb' t
  obtain ⟨_, _, _, _, _, hmark, _⟩ := data_setup hB₀ hδ hxpos hL20 hLN hLk hD
  refine ⟨?_, ?_⟩
  · rintro ⟨u, l, hul⟩
    have hcop : Nat.Coprime (Nat.gcd a' b') N.natAbs :=
      Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left a' b')
        (AY_coprime_N hN
          (fun p hp hpa => (hmark Y a' p ha' hp hpa).2))
    have hdvd : ((Nat.gcd a' b' : ℕ) : ℤ) ∣ t * N := by
      rw [← hul]
      exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a' b')) _)
        (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a' b')) _)
    have h1 : Nat.gcd a' b' ∣ t.natAbs * N.natAbs := by
      rw [← Int.natAbs_mul]; exact Int.natCast_dvd.mp hdvd
    exact Int.natCast_dvd.mpr (hcop.dvd_of_dvd_mul_right h1)
  · have := fixed_pair_core hC31 h31 hB₀ hδ hxpos hL20 hLN hLk hD hY ha' hb' t
    refine le_trans this (le_of_eq ?_)
    ring

end KcShiftTII.HA
