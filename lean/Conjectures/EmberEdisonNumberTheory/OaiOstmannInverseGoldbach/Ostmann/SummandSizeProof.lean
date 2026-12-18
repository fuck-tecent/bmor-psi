import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ExponentialSampling
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SummandSquareComparison
import Mathlib.Data.Nat.Sqrt
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FallingFactorialError

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/SummandPolynomialBootstrap.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

 theorem constant_log_linear_small (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, C * (1 + Real.log x) ≤ x := by
  have hs := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).const_mul_left C).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hs, eventually_ge_atTop (max 1 (2 * C))] with x hx hxl
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hxl
  have hx0 : 0 ≤ x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hh : C * Real.log x ≤ x / 2 := by
    simpa only [Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hC hlog), abs_of_nonneg hx0,
      one_div, div_eq_mul_inv, one_mul, mul_comm] using hx
  have hlarge := (le_max_right 1 (2 * C)).trans hxl
  nlinarith

 theorem EventuallyPrimeSumset.summand_polynomial_bootstrap {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) (hB : B.Infinite) :
    ∀ᶠ t : ℕ in atTop,
      ((summandPrefix A (t ^ 12)).card : ℝ) ≤ (t : ℝ) ^ 8 := by
  obtain ⟨N₀, hcomp⟩ := h.summand_square_comparison hB.nonempty
  let K : ℝ := N₀ + 8067
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hsmall := tendsto_natCast_atTop_atTop.eventually (constant_log_linear_small K hK)
  have htend : Tendsto (fun t : ℕ => t ^ 6) atTop atTop := tendsto_pow_atTop (by norm_num)
  filter_upwards [htend.eventually hcomp, h.exponential_sample_population hB,
    hsmall, eventually_ge_atTop (2 : ℕ)] with t hc hp hs ht
  have htp : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  have hlog : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg ht1
  have hlog6 : Real.log (2 * ((t ^ 6 : ℕ) : ℝ)) ≤ 7 * Real.log (t : ℝ) := by
    have htwo := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ t by exact_mod_cast ht)
    rw [Nat.cast_pow, Real.log_mul (by norm_num) (pow_pos htp 6).ne', Real.log_pow]
    norm_num
    linarith
  have hfrac : 3 * ((t ^ 6 : ℕ) : ℝ) /
      ((summandPrefix B (exponentialSample t)).card : ℝ) ≤ 1 := by
    have hcard : (0 : ℝ) < (summandPrefix B (exponentialSample t)).card :=
      by exact_mod_cast hp.2.1.card_pos
    apply (div_le_iff₀ hcard).mpr
    simpa only [Nat.cast_pow, one_mul] using hp.2.2
  have hbound := hc (exponentialSample t) hp.1 hp.2.1
  have hlogY := (exponentialSample_log t).2
  have hsum : Real.log (exponentialSample t : ℝ) +
      3 * ((t ^ 6 : ℕ) : ℝ) / ((summandPrefix B (exponentialSample t)).card : ℝ) ≤
        3 * (t : ℝ) := by linarith
  have hsum0 : 0 ≤ Real.log (exponentialSample t : ℝ) +
      3 * ((t ^ 6 : ℕ) : ℝ) / ((summandPrefix B (exponentialSample t)).card : ℝ) := by
    have := (exponentialSample_log t).1
    positivity
  have hmain : 384 * ((t ^ 6 : ℕ) : ℝ) * Real.log (2 * ((t ^ 6 : ℕ) : ℝ)) *
      (Real.log (exponentialSample t : ℝ) +
        3 * ((t ^ 6 : ℕ) : ℝ) / ((summandPrefix B (exponentialSample t)).card : ℝ)) ≤
          8064 * (t : ℝ) ^ 7 * Real.log (t : ℝ) := by
    calc
      _ ≤ 384 * ((t ^ 6 : ℕ) : ℝ) * (7 * Real.log (t : ℝ)) * (3 * (t : ℝ)) := by
        gcongr
      _ = _ := by push_cast; ring
  have ht6 : (1 : ℝ) ≤ (t : ℝ) ^ 6 := one_le_pow₀ ht1
  have ht67 : (t : ℝ) ^ 6 ≤ (t : ℝ) ^ 7 := by
    simpa only [pow_succ] using le_mul_of_one_le_right (pow_nonneg htp.le 6) ht1
  have hboundary : (N₀ : ℝ) + 2 * ((t ^ 6 : ℕ) : ℝ) + 1 ≤ K * (t : ℝ) ^ 7 := by
    have hfirst : (N₀ : ℝ) + 2 * (t : ℝ) ^ 6 + 1 ≤ (N₀ + 3 : ℝ) * (t : ℝ) ^ 6 := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N₀) (sub_nonneg.mpr ht6)]
    push_cast
    calc
      _ ≤ (N₀ + 3 : ℝ) * (t : ℝ) ^ 6 := hfirst
      _ ≤ (N₀ + 3 : ℝ) * (t : ℝ) ^ 7 := mul_le_mul_of_nonneg_left ht67 (by positivity)
      _ ≤ K * (t : ℝ) ^ 7 := by dsimp [K]; gcongr; norm_num
  have hmainK : 8064 * (t : ℝ) ^ 7 * Real.log (t : ℝ) ≤
      K * (t : ℝ) ^ 7 * Real.log (t : ℝ) := by
    dsimp [K]
    gcongr
    have := Nat.cast_nonneg (α := ℝ) N₀
    linarith
  have hfinal : ((summandPrefix A (t ^ 12)).card : ℝ) ≤
      K * (t : ℝ) ^ 7 * (1 + Real.log (t : ℝ)) := by
    have hb : ((summandPrefix A (t ^ 12)).card : ℝ) ≤
        (N₀ : ℝ) + 2 * ((t ^ 6 : ℕ) : ℝ) + 1 +
          8064 * (t : ℝ) ^ 7 * Real.log (t : ℝ) := by
      simpa only [← pow_mul, show (6 : ℕ) * 2 = 12 by norm_num] using
        hbound.trans (add_le_add_right hmain _)
    nlinarith [hboundary, hmainK]
  calc
    _ ≤ K * (t : ℝ) ^ 7 * (1 + Real.log (t : ℝ)) := hfinal
    _ = (t : ℝ) ^ 7 * (K * (1 + Real.log (t : ℝ))) := by ring
    _ ≤ (t : ℝ) ^ 7 * t := mul_le_mul_of_nonneg_left hs (pow_nonneg htp.le 7)
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/SummandPolynomialLower.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

 theorem EventuallyPrimeSumset.summand_polynomial_lower {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) (hA : A.Infinite) :
    ∀ᶠ t : ℕ in atTop,
      (t : ℝ) ^ 3 ≤ ((summandPrefix A (t ^ 12)).card : ℝ) := by
  have htend : Tendsto (fun t : ℕ => t ^ 12) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hsmall := tendsto_natCast_atTop_atTop.eventually
    (constant_log_linear_small 48 (by norm_num))
  filter_upwards [h.symm.summand_polynomial_bootstrap hA,
    htend.eventually h.coverage_product_lower, hsmall,
    eventually_ge_atTop (2 : ℕ)] with t hu hl hs ht
  have htp : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hlog : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  let a : ℝ := (summandPrefix A (t ^ 12)).card
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hlogs : 4 * Real.log ((t ^ 12 : ℕ) : ℝ) ≤ t := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
    change 48 * (1 + Real.log (t : ℝ)) ≤ (t : ℝ) at hs
    linarith
  have hlogp : 0 < 4 * Real.log ((t ^ 12 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    positivity
  have hp : (t : ℝ) ^ 12 ≤ a * (t : ℝ) ^ 8 * (4 * Real.log ((t ^ 12 : ℕ) : ℝ)) := by
    apply (div_le_iff₀ hlogp).mp
    simpa only [Nat.cast_pow] using hl.trans (mul_le_mul_of_nonneg_left hu ha)
  have hh : (t : ℝ) ^ 12 ≤ a * (t : ℝ) ^ 8 * t :=
    hp.trans (mul_le_mul_of_nonneg_left hlogs (mul_nonneg ha (pow_nonneg htp.le 8)))
  have hcancel : (t : ℝ) ^ 9 * (t : ℝ) ^ 3 ≤ (t : ℝ) ^ 9 * a := by
    calc
      _ = (t : ℝ) ^ 12 := by ring
      _ ≤ _ := hh
      _ = _ := by ring
  exact (mul_le_mul_iff_right₀ (pow_pos htp 9)).mp hcancel

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/SummandSquareUpper.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

 theorem EventuallyPrimeSumset.summand_square_upper {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) (hB : B.Infinite) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop,
      ((summandPrefix A (q ^ 2)).card : ℝ) ≤ C * q * Real.log (q : ℝ) ^ 2 := by
  obtain ⟨N₀, hcomp⟩ := h.summand_square_comparison hB.nonempty
  refine ⟨N₀ + 19203, by positivity, ?_⟩
  have htend : Tendsto (fun q : ℕ => q ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hloglarge := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hcomp, htend.eventually (h.symm.summand_polynomial_lower hB),
    hloglarge, eventually_ge_atTop (3 : ℕ)] with q hc hp hl hq
  have hqp : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  change 1 ≤ Real.log (q : ℝ) at hl
  have hp' : (q : ℝ) ^ 6 ≤ ((summandPrefix B (q ^ 24)).card : ℝ) := by
    simpa only [← pow_mul, Nat.cast_pow] using hp
  have h3q : 3 * (q : ℝ) ≤ (q : ℝ) ^ 6 := by
    have hq5 : (q : ℝ) ≤ (q : ℝ) ^ 5 := le_self_pow₀ hq1 (by norm_num)
    have h3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
    calc
      _ ≤ (q : ℝ) ^ 5 * q := mul_le_mul_of_nonneg_right (h3.trans hq5) hqp.le
      _ = _ := by ring
  have hbp : (0 : ℝ) < (summandPrefix B (q ^ 24)).card := (by positivity : 0 < (q : ℝ) ^ 6).trans_le hp'
  have hbne : (summandPrefix B (q ^ 24)).Nonempty :=
    Finset.card_pos.mp (by exact_mod_cast hbp)
  have hfrac : 3 * (q : ℝ) / ((summandPrefix B (q ^ 24)).card : ℝ) ≤ 1 :=
    (div_le_iff₀ hbp).mpr (by simpa using h3q.trans hp')
  have hlog2 : Real.log (2 * (q : ℝ)) ≤ 2 * Real.log (q : ℝ) := by
    rw [Real.log_mul (by norm_num) hqp.ne']
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ q by exact_mod_cast (by omega : 2 ≤ q))
    linarith
  have hlogY : Real.log ((q ^ 24 : ℕ) : ℝ) +
      3 * (q : ℝ) / ((summandPrefix B (q ^ 24)).card : ℝ) ≤ 25 * Real.log (q : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
    linarith
  have hbound := hc (q ^ 24) (one_le_pow₀ (by omega : 1 ≤ q)) hbne
  have hmain : 384 * (q : ℝ) * Real.log (2 * (q : ℝ)) *
      (Real.log ((q ^ 24 : ℕ) : ℝ) +
        3 * (q : ℝ) / ((summandPrefix B (q ^ 24)).card : ℝ)) ≤
          19200 * q * Real.log (q : ℝ) ^ 2 := by
    calc
      _ ≤ 384 * (q : ℝ) * (2 * Real.log (q : ℝ)) * (25 * Real.log (q : ℝ)) := by
        gcongr
      _ = _ := by ring
  have hlogSq : 1 ≤ Real.log (q : ℝ) ^ 2 := by nlinarith
  have hboundary : (N₀ : ℝ) + 2 * q + 1 ≤
      (N₀ + 3 : ℝ) * q * Real.log (q : ℝ) ^ 2 := by
    calc
      _ ≤ (N₀ + 3 : ℝ) * q := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N₀) (sub_nonneg.mpr hq1)]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hlogSq
  have hh := hbound.trans (add_le_add_right hmain _)
  nlinarith [hboundary]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/SummandSqrtUpper.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

 theorem EventuallyPrimeSumset.summand_sqrt_upper {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) (hB : B.Infinite) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ((summandPrefix A N).card : ℝ) ≤ C * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 := by
  obtain ⟨C, hC, hupper⟩ := h.summand_square_upper hB
  have htend : Tendsto (fun N : ℕ => N.sqrt + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b ^ 2)] with N hN
    have hh := Nat.le_sqrt'.mpr hN
    omega
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [htend.eventually hupper, eventually_ge_atTop (2 : ℕ)] with N hu hN
  let q := N.sqrt + 1
  have hqp : (0 : ℝ) < q := by dsimp [q]; positivity
  have hqN : q ≤ N := by
    dsimp [q]
    have hh := Nat.sqrt_lt_self (by omega : 1 < N)
    omega
  have hNN : N ≤ q ^ 2 := (Nat.lt_succ_sqrt' N).le
  have hprefix : summandPrefix A N ⊆ summandPrefix A (q ^ 2) := by
    intro a ha
    obtain ⟨ha, han⟩ := mem_summandPrefix A N a |>.mp ha
    exact mem_summandPrefix A (q ^ 2) a |>.mpr ⟨ha, han.trans hNN⟩
  have hc : ((summandPrefix A N).card : ℝ) ≤ (summandPrefix A (q ^ 2)).card := by
    exact_mod_cast Finset.card_le_card hprefix
  have hroot : (q : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    have hh : (N.sqrt : ℝ) ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' N)
    have hone : 1 ≤ Real.sqrt (N : ℝ) :=
      (Real.le_sqrt (by norm_num) (Nat.cast_nonneg N)).mpr (by exact_mod_cast (by omega : 1 ≤ N))
    dsimp [q]
    push_cast
    linarith
  have hlog : Real.log (q : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hqp (by exact_mod_cast hqN)
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by dsimp [q]; norm_cast; omega)
  calc
    _ ≤ ((summandPrefix A (q ^ 2)).card : ℝ) := hc
    _ ≤ C * q * Real.log (q : ℝ) ^ 2 := hu
    _ ≤ C * (2 * Real.sqrt (N : ℝ)) * Real.log (N : ℝ) ^ 2 := by gcongr
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/SummandSqrtLower.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

 theorem EventuallyPrimeSumset.summand_sqrt_lower {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) (hA : A.Infinite) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c * Real.sqrt (N : ℝ) / Real.log (N : ℝ) ^ 3 ≤ ((summandPrefix A N).card : ℝ) := by
  obtain ⟨C, hC, hupper⟩ := h.symm.summand_sqrt_upper hA
  refine ⟨1 / (4 * C), by positivity, ?_⟩
  filter_upwards [hupper, h.coverage_product_lower, eventually_ge_atTop (2 : ℕ)]
    with N hu hl hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hroot : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNp
  let a : ℝ := (summandPrefix A N).card
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hh : (N : ℝ) ≤ a * (C * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2) *
      (4 * Real.log (N : ℝ)) :=
    (div_le_iff₀ (by positivity : 0 < 4 * Real.log (N : ℝ))).mp
      (hl.trans (mul_le_mul_of_nonneg_left hu ha))
  have hc : Real.sqrt (N : ℝ) ≤ 4 * C * a * Real.log (N : ℝ) ^ 3 := by
    apply (mul_le_mul_iff_right₀ hroot).mp
    calc
      Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = N := by nlinarith [Real.sq_sqrt hNp.le]
      _ ≤ _ := hh
      _ = Real.sqrt (N : ℝ) * (4 * C * a * Real.log (N : ℝ) ^ 3) := by ring
  change (1 / (4 * C)) * Real.sqrt (N : ℝ) / Real.log (N : ℝ) ^ 3 ≤ a
  apply (div_le_iff₀ (pow_pos hlog 3)).mpr
  rw [one_div, inv_mul_eq_div]
  apply (div_le_iff₀ (by positivity : 0 < 4 * C)).mpr
  nlinarith [hc]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/SummandSizeProof.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

 theorem publishedSummandSizeBound : PublishedSummandSizeBound := by
  intro A B hA hB h
  obtain ⟨aA, haA, hAl⟩ := h.summand_sqrt_lower hA
  obtain ⟨aB, haB, hBl⟩ := h.symm.summand_sqrt_lower hB
  obtain ⟨CA, hCA, hAu⟩ := h.summand_sqrt_upper hB
  obtain ⟨CB, hCB, hBu⟩ := h.symm.summand_sqrt_upper hA
  let a := min aA aB
  let C := max CA CB
  refine ⟨a, C, lt_min haA haB, lt_max_of_lt_left hCA, ?_⟩
  have hev : ∀ᶠ N : ℕ in atTop,
      a * Real.sqrt (N : ℝ) / Real.log (N : ℝ) ^ 3 ≤ (summandPrefix A N).card ∧
      (summandPrefix A N).card ≤ C * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 ∧
      a * Real.sqrt (N : ℝ) / Real.log (N : ℝ) ^ 3 ≤ (summandPrefix B N).card ∧
      (summandPrefix B N).card ≤ C * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 := by
    filter_upwards [hAl, hBl, hAu, hBu, eventually_ge_atTop (2 : ℕ)] with N hAl hBl hAu hBu hN
    have hl : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply le_trans ?_ hAl
      dsimp [a]
      gcongr
      exact min_le_left _ _
    · apply le_trans hAu
      dsimp [C]
      gcongr
      exact le_max_left _ _
    · apply le_trans ?_ hBl
      dsimp [a]
      gcongr
      exact min_le_right _ _
    · apply le_trans hBu
      dsimp [C]
      gcongr
      exact le_max_right _ _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  exact ⟨N₀, fun N hN _ => hN₀ N hN⟩

end Ostmann

end OAI

end
