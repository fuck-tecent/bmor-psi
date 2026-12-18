import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternMixedPrimeSelectedNormRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternPrimeNorm
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSeparatedModulusRange
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternHalfLogGoodIdealIntegral
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternGiantSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkKernel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingIntegerRanges
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRecursiveProductBounds
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternLogIntegrand
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingFrequencyBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MixedExternalSupportedEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularOffDiagonal
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkMajorant
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRestoredEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedFinalPairDecay
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGiantLiveSupport

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternGiantErrorRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter


theorem movingPattern_giant_error_rate (n : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ c : ℕ, c ≤ 4 * n * 2 ^ n → ∀ E U : ℝ,
      0 ≤ E → E ≤ Real.exp (C * L) → 0 ≤ U → U ≤ Real.exp (Real.exp ((12 / 1000 : ℝ) * L)) →
      ((2 : ℝ) ^ c * E ^ (4 * n * 2 ^ n - c) * U ^ c) *
        (Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) +
          Real.exp (-Real.exp ((1225 / 100000 : ℝ) * L))) ≤
        Real.exp (-Real.exp ((2 / 1000 : ℝ) * L)) := by
  let J := 4 * n * 2 ^ n
  let K : ℝ := ((J ^ 2 + J : ℕ) : ℝ) * C
  let H : ℝ := K + J + 1
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  filter_upwards [arithmetic_error_absorption (12 / 1000) (1225 / 100000) (2 / 1000)
    H 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with L herr hL c hc E U hE hEC hU hUC
  have hL0 : 0 ≤ L := by linarith
  have hExp : 1 ≤ Real.exp ((12 / 1000 : ℝ) * L) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have hprior : (2 : ℝ) ^ c * E ^ (J - c) ≤ Real.exp (K * L) := by
    calc
      _ ≤ (max 2 E) ^ J := movingPattern_loss_le n c hc E hE
      _ ≤ (max 2 (Real.exp (C * L))) ^ J :=
        pow_le_pow_left₀ (by positivity) (max_le_max_left _ hEC) J
      _ ≤ (2 : ℝ) ^ (J ^ 2) * (max 2 (Real.exp (C * L))) ^ J :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      _ ≤ _ := movingPattern_total_cost_le_exp n C L hC hL
  have hU' : U ^ c ≤ Real.exp ((J : ℝ) * Real.exp ((12 / 1000 : ℝ) * L)) := by
    calc
      _ ≤ (Real.exp (Real.exp ((12 / 1000 : ℝ) * L))) ^ c := pow_le_pow_left₀ hU hUC c
      _ ≤ (Real.exp (Real.exp ((12 / 1000 : ℝ) * L))) ^ J :=
        pow_le_pow_right₀ (Real.one_le_exp_iff.mpr (Real.exp_pos _).le) hc
      _ = _ := (Real.exp_nat_mul _ J).symm
  let mass := (2 : ℝ) ^ c * E ^ (J - c) * U ^ c
  have hmass0 : 0 ≤ mass := by dsimp only [mass]; positivity
  have hmass : mass ≤ Real.exp (K * L + (J : ℝ) * Real.exp ((12 / 1000 : ℝ) * L)) := by
    simpa only [Real.exp_add] using mul_le_mul hprior hU' (pow_nonneg hU _) (Real.exp_nonneg _)
  have htwo : (2 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hdouble : 2 * mass ≤ Real.exp (H * L + H * L * Real.exp ((12 / 1000 : ℝ) * L)) := by
    apply (mul_le_mul htwo hmass hmass0 (Real.exp_nonneg _)).trans
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hJL : (J : ℝ) ≤ (J : ℝ) * L := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
    have hHJ : (J : ℝ) ≤ H := by dsimp only [H]; linarith
    have hJHL : (J : ℝ) ≤ H * L := hJL.trans (mul_le_mul_of_nonneg_right hHJ hL0)
    have he := mul_le_mul_of_nonneg_right hJHL (Real.exp_nonneg ((12 / 1000 : ℝ) * L))
    dsimp only [H] at *
    nlinarith
  have hsmall : Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) ≤
      Real.exp (-Real.exp ((1225 / 100000 : ℝ) * L)) := by
    apply Real.exp_le_exp.mpr
    have hh : (1225 / 100000 : ℝ) * L ≤ (125 / 10000 : ℝ) * L := by linarith
    linarith [Real.exp_le_exp.mpr hh]
  change mass * _ ≤ _
  calc
    _ ≤ (2 * mass) * Real.exp (-Real.exp ((1225 / 100000 : ℝ) * L)) := by
      have h := mul_le_mul_of_nonneg_left hsmall hmass0
      nlinarith only [h]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hdouble (Real.exp_nonneg _)).trans
      (by simpa only [pow_one, one_mul, neg_mul] using herr)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternInternalError.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap


theorem movingPattern_internal_arithmetic_error_rate (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (A Wwin B D E : ℝ) (hA : 0 ≤ A) (hWwin : 0 ≤ Wwin) (hE : 0 ≤ E) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (p : Fin m → ℕ) (c : ℕ) (U α β amp lo hi : ℝ),
      c ≤ 4 * n * 2 ^ n → 1 ≤ U →
      Real.log U ≤ Real.exp ((12 / 1000 : ℝ) * L) →
      0 ≤ α → α ≤ Real.exp (E * L - Real.exp ((39 / 10000 : ℝ) * L)) →
      0 ≤ β → β ≤ Real.exp (E * L - Real.exp ((1 / 100 : ℝ) * L)) →
      0 ≤ amp → amp ≤ 4 → lo ≤ hi → hi - lo ≤ Real.exp (Wwin * m) →
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      ((amp * ∏ i, (p i : ℝ) ^ (2 ^ (n + 1))) *
        (movingFourierVariationBudget ψ (Real.exp (A * m)) lo hi n *
          (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2) *
        movingInternalArithmeticError n c (2 ^ n * (r₀ + m + 4 * n + 4))
          (Real.exp (A * m)) U α β (Real.exp ((1 / 100 : ℝ) * L)) ≤
        Real.exp (-Real.exp ((2 / 1000 : ℝ) * L)) := by
  obtain ⟨C, hC, hcost⟩ := movingPattern_pointwise_cost_budget ψ n r₀ k A Wwin B D hA hWwin
  let H : ℝ := (2 ^ n : ℕ) * ((r₀ + 4 * n + 4 : ℕ) + (k : ℝ) ^ 4)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hAk : 0 ≤ A * (k : ℝ) ^ 4 := by positivity
  filter_upwards [moving_internal_error_with_cost n (4 * n * 2 ^ n)
    (A * (k : ℝ) ^ 4) H E 1 C hAk hH hE (by norm_num) (by linarith),
    eventually_ge_atTop (1 : ℝ)] with L herr hL
  dsimp only
  intro p c U α β amp lo hi hc hU hUlog hα0 hα hβ0 hβ hamp0 hamp hhi hwidth hp
  let m := spectatorBulkCount k L
  let d := 2 ^ n * (r₀ + m + 4 * n + 4)
  let F := Real.exp (A * m)
  have hL0 : 0 ≤ L := by linarith
  have hm := spectatorBulkCount_upper k L hL0
  have hF : 1 ≤ F := Real.one_le_exp_iff.mpr (mul_nonneg hA (Nat.cast_nonneg _))
  have hFreq : Real.log F ≤ A * (k : ℝ) ^ 4 * L := by
    rw [Real.log_exp]
    nlinarith [mul_le_mul_of_nonneg_left hm hA]
  have hdeg : (d : ℝ) ≤ H * L := by
    dsimp only [d, H]
    push_cast
    have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ (2 : ℝ) ^ n by positivity)
    have hbase := mul_le_mul_of_nonneg_left hL (show 0 ≤ (2 : ℝ) ^ n * (r₀ + 4 * n + 4) by positivity)
    nlinarith
  have hs := herr d F U α β hF hU hα0 hα hβ0 hFreq hdeg hUlog hβ
  have hmono := movingInternalArithmeticError_mono_card n c (4 * n * 2 ^ n) d F U α β
    (Real.exp ((1 / 100 : ℝ) * L)) hc hF hU hα0 hβ0 (Real.exp_nonneg _)
  have he0 := movingInternalArithmeticError_nonneg n (4 * n * 2 ^ n) d F U α β
    (Real.exp ((1 / 100 : ℝ) * L)) hF hU hα0 hβ0 (Real.exp_nonneg _)
  let cost := (amp * ∏ i, (p i : ℝ) ^ (2 ^ (n + 1))) *
    (movingFourierVariationBudget ψ F lo hi n *
      (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2
  have hcost0 : 0 ≤ cost := by dsimp only [cost]; positivity
  have hprod : (∏ i, (p i : ℝ) ^ (2 ^ n)) ^ 2 = ∏ i, (p i : ℝ) ^ (2 ^ (n + 1)) := by
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_mul, pow_succ]
  have hcb : cost ≤ Real.exp (C * L ^ 2 + C * L * Real.exp ((1 / 1000 : ℝ) * L)) := by
    apply le_trans _ (hcost L hL p F lo hi (Real.exp_nonneg _) le_rfl hhi hwidth hp)
    rw [hprod]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hamp (Finset.prod_nonneg fun _ _ => by positivity))
      (sq_nonneg _)
  have hbudget : (1 : ℝ) ≤ (2 : ℝ) ^ ((4 * n * 2 ^ n) ^ 2) *
      (max 2 (Real.exp ((1 : ℝ) * L))) ^ (4 * n * 2 ^ n) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (le_trans (by norm_num) (le_max_left _ _)))
  have hcb' := hcb.trans (le_mul_of_one_le_left (Real.exp_nonneg _) hbudget)
  exact ((mul_le_mul_of_nonneg_left hmono hcost0).trans
    (mul_le_mul_of_nonneg_right hcb' he0)).trans hs

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingDiagonalNumericalRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap

theorem diagonalOuterMajorant_eventually (B D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ diagonal : Bool,
      2 * Real.exp 1 * diagonalOuterMajorant B D diagonal ≤
        Real.exp ((49 / 1000 : ℝ) * L) := by
  have ht : Tendsto (fun L : ℝ => Real.exp ((49 / 1000 : ℝ) * L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
  filter_upwards [ht.eventually_ge_atTop
    (max (2 * Real.exp 1 * diagonalOuterMajorant B D false)
      (2 * Real.exp 1 * diagonalOuterMajorant B D true))] with L hL diagonal
  cases diagonal
  · exact (le_max_left _ _).trans hL
  · exact (le_max_right _ _).trans hL


theorem movingPattern_diagonal_pointwise_rate (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (A Wwin B D Cprior Cmass : ℝ)
    (hA : 0 ≤ A) (hWwin : 0 ≤ Wwin) (_hB : 0 ≤ B) (_hD : 0 ≤ D)
    (hCprior : 1 ≤ Cprior) (hCmass : 0 ≤ Cmass) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (p : Fin m → ℕ) (c : ℕ) (E U α β amp lo hi rG K z : ℝ) (diagonal : Bool),
      let κE := (2 : ℝ) ^ c * E ^ (4 * n * 2 ^ n - c)
      let κ := (2 : ℝ) ^ c * (Real.exp (Cprior * L)) ^ (4 * n * 2 ^ n - c)
      let cost := (amp * ∏ i, (p i : ℝ) ^ (2 ^ (n + 1))) *
        (movingFourierVariationBudget ψ (Real.exp (A * m)) lo hi n *
          (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2
      c ≤ 4 * n * 2 ^ n → 0 ≤ E → E ≤ Real.exp (Cprior * L) →
      1 ≤ U → Real.log U ≤ Real.exp ((12 / 1000 : ℝ) * L) →
      0 ≤ α → α ≤ Real.exp (Cmass * L - Real.exp ((39 / 10000 : ℝ) * L)) →
      0 ≤ β → β ≤ Real.exp (Cmass * L - Real.exp ((1 / 100 : ℝ) * L)) →
      0 ≤ amp → amp ≤ 4 → lo ≤ hi → hi - lo ≤ Real.exp (Wwin * m) →
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ rG → 0 ≤ K →
      z ≤ (κE * U ^ c) * (Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) +
          Real.exp (-Real.exp ((1225 / 100000 : ℝ) * L))) +
        diagonalOuterMajorant B D diagonal * ((2 * Real.exp 1 *
          (κE * (cost * movingInternalArithmeticError n c (2 ^ n * (r₀ + m + 4 * n + 4))
            (Real.exp (A * m)) U α β (Real.exp ((1 / 100 : ℝ) * L)) + K +
            (Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
              2 * Real.exp (-Real.exp ((2 / 1000 : ℝ) * L)))))) / rG) →
      z ≤ κ * (K + Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
        4 * Real.exp (-Real.exp ((2 / 1000 : ℝ) * L))) := by
  filter_upwards [movingPattern_internal_arithmetic_error_rate ψ n r₀ k A Wwin B D Cmass
      hA hWwin hCmass, movingPattern_giant_error_rate n Cprior hCprior,
    diagonalOuterMajorant_eventually B D, eventually_ge_atTop (0 : ℝ)]
    with L hinternal hgiant houter hL
  dsimp only
  intro p c E U α β amp lo hi rG K z diagonal hc hE hEup hU hUlog
    hα hαup hβ hβup hamp hampup hhi hwidth hp hrG hK hz
  let κE := (2 : ℝ) ^ c * E ^ (4 * n * 2 ^ n - c)
  let κ := (2 : ℝ) ^ c * (Real.exp (Cprior * L)) ^ (4 * n * 2 ^ n - c)
  let e₁ := Real.exp (-Real.exp ((125 / 100000 : ℝ) * L))
  let e₂ := Real.exp (-Real.exp ((2 / 1000 : ℝ) * L))
  let err := ((amp * ∏ i, (p i : ℝ) ^ (2 ^ (n + 1))) *
    (movingFourierVariationBudget ψ (Real.exp (A * spectatorBulkCount k L)) lo hi n *
      (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2) *
    movingInternalArithmeticError n c (2 ^ n * (r₀ + spectatorBulkCount k L + 4 * n + 4))
      (Real.exp (A * spectatorBulkCount k L)) U α β (Real.exp ((1 / 100 : ℝ) * L))
  have hint : err ≤ e₂ := hinternal p c U α β amp lo hi hc hU hUlog hα hαup hβ hβup
    hamp hampup hhi hwidth hp
  have hUup : U ≤ Real.exp (Real.exp ((12 / 1000 : ℝ) * L)) := by
    rw [← Real.exp_log (by linarith : 0 < U)]
    exact Real.exp_le_exp.mpr hUlog
  have hg := hgiant c hc E U hE hEup (by linarith) hUup
  have hκE : 0 ≤ κE := by dsimp only [κE]; positivity
  have hκmono : κE ≤ κ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hE hEup _) (by positivity)
  have hκ : 1 ≤ κ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_pow₀ (Real.one_le_exp_iff.mpr (mul_nonneg (by linarith) hL)))
  have hrG0 : 0 < rG := (Real.exp_pos _).trans_le hrG
  have hscale : diagonalOuterMajorant B D diagonal * (2 * Real.exp 1) / rG ≤ 1 := by
    apply (div_le_one hrG0).mpr
    nlinarith only [(houter diagonal).trans hrG]
  have herr0 : 0 ≤ err := by
    apply mul_nonneg (by positivity)
    exact movingInternalArithmeticError_nonneg n c _ _ U α β _
      (Real.one_le_exp_iff.mpr (mul_nonneg hA (Nat.cast_nonneg _))) hU hα hβ (Real.exp_nonneg _)
  have hb0 : 0 ≤ err + K + (e₁ + 2 * e₂) := by dsimp only [e₁, e₂]; positivity
  have hstep :
      diagonalOuterMajorant B D diagonal *
        ((2 * Real.exp 1 * (κE * (err + K + (e₁ + 2 * e₂)))) / rG) ≤
      κ * (K + e₁ + 3 * e₂) := by
    calc
      _ = (diagonalOuterMajorant B D diagonal * (2 * Real.exp 1) / rG) *
          (κE * (err + K + (e₁ + 2 * e₂))) := by ring
      _ ≤ κE * (err + K + (e₁ + 2 * e₂)) :=
        mul_le_of_le_one_left (mul_nonneg hκE hb0) hscale
      _ ≤ κE * (K + e₁ + 3 * e₂) :=
        mul_le_mul_of_nonneg_left (by linarith) hκE
      _ ≤ κ * (K + e₁ + 3 * e₂) :=
        mul_le_mul_of_nonneg_right hκmono (by dsimp only [e₁, e₂]; positivity)
  have hrest := add_le_add hg hstep
  have hh : z ≤ e₂ + κ * (K + e₁ + 3 * e₂) := hz.trans hrest
  have he₂ : e₂ ≤ κ * e₂ := le_mul_of_one_le_left (Real.exp_nonneg _) hκ
  change z ≤ κ * (K + e₁ + 4 * e₂)
  nlinarith only [hh, he₂]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternPriorArithmetic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem allFrequencyList_subtype_mem (S : Finset ℤ) (n : ℕ)
    (t : FrequencyTree S n) (s : ℤ)
    (hs : s ∈ allFrequencyList n (frequencyTreeMap Subtype.val n t)) : s ∈ S := by
  induction n with
  | zero =>
    have heq : s = Subtype.val t := by simpa only [frequencyTreeMap, allFrequencyList, List.mem_singleton] using hs
    simpa only [heq] using (Subtype.property t)
  | succ n ih =>
    simp only [frequencyTreeMap, allFrequencyList, List.mem_cons, List.mem_append] at hs
    rcases hs with heq | hs | hs
    · simpa only [heq] using (Subtype.property t.1)
    · exact ih t.2.1 hs
    · exact ih t.2.2 hs


theorem movingPattern_prior_arithmetic_support {A B C I : Type*} {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (μ : ℕ → A → ℝ) (ν : B → A → ℝ)
    (prime : A → ℕ) (hinj : Function.Injective prime) (hprime : ∀ a, (prime a).Prime)
    (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
    (tier : A → ℕ) (tierB : B → ℕ) (tierC : C → ℕ)
    (hμtier : ∀ j, j < n → ∀ a, μ j a ≠ 0 → tier a = j)
    (hνtier : ∀ j a, ν j a ≠ 0 → tier a = tierB j) (hB : ∀ b, n ≤ tierB b)
    (htierC : ∀ i, tierC (pattern i) = movingSampleTier i.2)
    (S : Finset ℤ) (V lo : ℕ) (ft : FrequencyTree (S × S) n)
    (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ V) (hVlo : V ≤ lo)
    (hμlo : ∀ j a, μ j a ≠ 0 → lo < prime a)
    (hνlo : ∀ j a, ν j a ≠ 0 → lo < prime a)
    (p : I → ℕ) (hp : ∀ i, (p i).Prime) (hplo : ∀ i, p i ≤ lo)
    (t : Bool → FrequencyTree ℤ n)
    (small : Bool → TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (hf : ∀ b, ∀ s ∈ allFrequencyList n (t b), s ≠ 0)
    (hfreq : ∀ b, ∀ s ∈ allFrequencyList n (t b), s.natAbs ≤ V)
    (x : Fin (N + 1) → A)
    (hx : productPrior (fun i => Sum.elim ν
      (fun c => μ (movingSampleTier (rep c).val.2)) (e i)) x ≠ 0) :
    (∀ i, IsCoprime (prime (x i) : ℤ) (frequencyModelBase S n ft : ℤ)) ∧
    (∀ i j, (prime (x j) : ZMod (p i)) ≠ 0) ∧
    (∀ i j, (Sum.elim tierB tierC) (e i) ≠ (Sum.elim tierB tierC) (e j) →
      prime (x i) ≠ prime (x j)) ∧
    (∀ b c, prime (x (e.symm (.inl b))) ≠ prime (x (e.symm (.inr c)))) ∧
    (∀ c b, (movingPatternFinBulkData e n m t small slot perm pattern b).Frequencies
      (fun s => (s : ZMod (prime (x (e.symm (.inr c))))) ≠ 0)) := by
  have hlarge := movingPattern_prior_lower e μ ν prime pattern rep lo hμlo hνlo x hx
  have hlargeV (i) : V < prime (x i) := hVlo.trans_lt (hlarge i)
  have hcop := movingPattern_prior_frequency_coprime e μ ν prime hprime pattern rep S V ft hS
    (fun j a ha => hVlo.trans_lt (hμlo j a ha))
    (fun j a ha => hVlo.trans_lt (hνlo j a ha)) x hx
  have hsep := movingPattern_prior_prime_separation e μ ν pattern rep tier tierB prime hinj
    hμtier hνtier hB x hx
  have htierEq : tierC = fun c => movingSampleTier (rep c).val.2 := by
    funext c
    have h := htierC (rep c).val
    simpa only [(rep c).property] using h
  refine ⟨?_, ?_, ?_, hsep.2, ?_⟩
  · intro i
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast, Int.natAbs_natCast]
    exact hcop i
  · intro i j hz
    have hd := (ZMod.natCast_eq_zero_iff (prime (x j)) (p i)).mp hz
    have heq := (Nat.prime_dvd_prime_iff_eq (hp i) (hprime _)).mp hd
    have hlt := (hplo i).trans_lt (hlarge j)
    omega
  · simpa only [htierEq] using hsep.1
  · intro c b
    let T := movingPatternFinBulkData e n m t small slot perm pattern b
    exact T.small_frequency_residues (fun i => prime (x i)) (fun i => hprime _)
      V hlargeV (movingPatternFinBulkData_frequencies e t small slot perm pattern _ hf b)
      (movingPatternFinBulkData_frequencies e t small slot perm pattern _ hfreq b) (e.symm (.inr c))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternDiagonalArithmetic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped Classical BigOperators SchwartzMap

theorem PublishedProgressionInput.movingPattern_original_diagonal_arithmetic_rate
    (P : PublishedProgressionInput) (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (A Wwin Bφ Dφ Cmass : ℝ)
    (hA : 0 ≤ A) (hWwin : 0 ≤ Wwin) (hCmass : 1 ≤ Cmass)
    (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (lo hi : ℝ) (_hlo : 1 ≤ lo) (_hhi : lo ≤ hi),
      hi - lo ≤ Real.exp (Wwin * m) →
      ∀ (Bidx Cidx : Type) [Fintype Bidx] [Fintype Cidx] (Cell : Type) [Fintype Cell] (N : ℕ)
        (e : Fin (N + 1) ≃ Bidx ⊕ Cidx) (tierB : Bidx → ℕ) (tierC : Cidx → ℕ)
        (t : Bool → FrequencyTree ℤ n)
        (Sfreq : Finset ℤ) (ft : FrequencyTree (Sfreq × Sfreq) n) (Nfreq Vleaf : ℕ) (D : ℝ)
        (small : TreeLeafTuple (List Bidx) n)
        (slot : (TreeLeafIndex n × Fin m) ↪ Bidx)
        (pattern : Bool × MovingSampleIndex n → Cidx)
        (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
        (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime) [Nonempty primes]
        (childBound pivotBound : ℕ → ℕ)
        (_hfreq : ∀ b, ∀ s ∈ allFrequencyList n (t b), s ≠ 0)
        (f : ℤ → ℂ)
        (outside : List ℕ) [NeZero ((frequencyModelBase Sfreq n ft) ^ (n - 1 + 2))]
        (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
        (_hc : Pairwise (fun i j => (bulkResidueModuli ((frequencyModelBase Sfreq n ft) ^ (n - 1 + 2)) p i).Coprime (bulkResidueModuli ((frequencyModelBase Sfreq n ft) ^ (n - 1 + 2)) p j)))
        [NeZero (∏ i, bulkResidueModuli ((frequencyModelBase Sfreq n ft) ^ (n - 1 + 2)) p i)]
        (Dq : ∀ i, (ZMod (p i))ˣ) (sets : ∀ i, Finset (ZMod (p i)))
        (X : ℝ) (_j₀ : TreeLeafIndex n × Fin m)
        (φ : ℝ → ℝ) (G : ℕ → ℝ)
        (u v : (TreeLeafIndex n × Fin m) → Cell → ℝ)
        (deleted : (Fin (N + 1) → primes) →
          (TreeLeafIndex n × Fin m) → Finset ℕ)
        (initial : (TreeLeafIndex n × Fin m) → Finset ℕ)
        (μ : ℕ → primes → ℝ) (ν : Bidx → primes → ℝ)
        (active : Fin (movingPatternRegularSlots e n m small slot).length → Bool)
        (sreg : ℤ) (setsReg : ∀ q : ℕ, Finset (ZMod q))
        (Jleft Jright : ℝ) (diagonal : Bool)
        (Eprior αall βint Vint Uall : ℝ) (uG vG rG sG center : ℝ),
      let reg := (movingPatternRegularSlots e n m small slot).get
      let data := movingPatternFinBulkData e n m t (fun _ => small) slot (Equiv.refl _) pattern
      let A₀ := ((2 : ℝ) ^ (2 ^ n * m) * 2 * 3 ^ (2 ^ n * m)) *
        (frequencyLeafWeight (pairedFrequencyLeaf Sfreq Vleaf) n ft *
          ((frequencySplitList Sfreq n ft).map (pairFrequencySupportBound D)).prod)
      let M := ∏ i, bulkResidueModuli ((frequencyModelBase Sfreq n ft) ^ (n - 1 + 2)) p i
      let S := fun j => primeCellSupport M (fun c : Cell × (ZMod M)ˣ => c.2.val.val)
        (fun c => u j c.1) (fun c => v j c.1)
      let amp := 2 * (‖movingDataWeight (fun {_} _ => f) ((fun _ _ _ _ _ => 1) false) (data false)‖ *
        ‖movingDataWeight (fun {_} _ => f) ((fun _ _ _ _ _ => 1) true) (data true)‖)
      let law := fun i => Sum.elim ν (fun c => μ (movingSampleTier (rep c).val.2)) (e i)
      let cost := (amp * ∏ i, (p i : ℝ) ^ (2 ^ (n + 1))) *
        (movingFourierVariationBudget ψ (Real.exp (A * m)) lo hi n *
          (2 * Bφ + Dφ * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2
      1 ≤ uG → 1 ≤ rG → uG ≤ vG → rG ≤ sG → vG ≤ uG + 1 → sG ≤ rG + 1 → vG ≤ center + 1 →
      (∀ i ∈ flattenMovingSlots n small, i ∉ Set.range slot) →
      (∀ i, n ≤ tierB i) → (∀ i, tierC (pattern i) = movingSampleTier i.2) →
      MovingLeafLengthLE n small r₀ →
      t = (fun b => frequencyTreeMap Subtype.val n (frequencyPairProjection Sfreq n b ft)) →
      (∀ s ∈ Sfreq, s ≠ 0) → (∀ s ∈ Sfreq, s.natAbs ≤ Nfreq) →
      (∀ s, ‖f s‖ ≤ if s.natAbs ≤ Vleaf then 1 else 0) →
      0 ≤ D → (∀ q : ℕ, q ≠ 0 → q ≤ Nfreq ^ 2 → (q.divisors.card : ℝ) ≤ D) →
      0 < m → (∀ i, 3 ≤ p i) →
      (∀ b, ∀ s ∈ allFrequencyList n (t b), |(s : ℝ)| ≤ Real.exp (A * m)) →
      (∀ i, (sets i).Nonempty) → (∀ i, (sets i).card < p i) →
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      M ≤ bulkProgressionCutoff L →
      (∀ x, |φ x| ≤ Bφ) → (∀ x y, |φ x - φ y| ≤ Dφ * |x - y|) →
      (∀ x, 1 ≤ |x| → φ x = 0) →
      (Fintype.card Cell : ℝ) ≤ Real.exp (Real.exp ((14 / 10000 : ℝ) * L)) →
      (∀ j c, 1 ≤ u j c) → (∀ j c, Real.exp ((39 / 10000 : ℝ) * L) ≤ u j c) →
      (∀ j c, u j c ≤ v j c) → (∀ j c, v j c ≤ u j c + 1) →
      (∀ j c d, c ≠ d → v j c ≤ u j d ∨ v j d ≤ u j c) →
      (∀ j c, (M : ℝ) ≤ Real.exp (u j c)) →
      (∀ j, S j ⊆ primes) →
      (∀ x, productPrior law x ≠ 0 →
        ∀ j, ((deleted x j).card : ℝ) ≤ Real.exp (Cmass * L)) →
      (∀ j, Real.exp (-Cmass * L) ≤ ∑ q ∈ S j, (q : ℝ)⁻¹) →
      (∀ x : Fin (N + 1) → primes, productPrior law x ≠ 0 →
        ∀ j i, i ∉ Set.range (movingPatternBulkEmbedding e slot) → (x i : ℕ) ∈ deleted x j) →
      (∀ q ∈ outside, q.Prime) →
      (∀ x, productPrior law x ≠ 0 → ∀ j q, q ∈ outside → q ∈ deleted x j) →
      ∀ _c₀ : Cell × (ZMod M)ˣ,
      (∀ j, initial j ⊆ S j) →
      (∀ x, productPrior law x ≠ 0 → ∀ j, S j \ deleted x j ⊆ initial j) →
      (∀ j, ν (slot j) = primeSubsetPrior primes (initial j)) →
      (∀ j q, 0 ≤ μ j q) → (∀ j q, 0 ≤ ν j q) →
      (∀ j, ∑ q, μ j q = 1) → (∀ j, ∑ q, ν j q = 1) →
      0 ≤ Eprior → 0 ≤ αall → 0 ≤ βint → 0 < Vint → 1 ≤ Uall →
      (∀ j (q : primes), (q : ℝ) * μ j q ≤ Eprior) →
      (∀ j q, μ j q ≤ αall) → (∀ j q, ν j q ≤ αall) →
      (∀ c q, μ (movingSampleTier (rep c).val.2) q ≤ βint) →
      (∀ c q, μ (movingSampleTier (rep c).val.2) q ≠ 0 → Real.exp Vint ≤ (q : ℝ)) →
      (∀ q : primes, (q : ℝ) ≤ Uall) →
      (∀ j, active j = false → reg j ∉ Set.range (movingPatternBulkEmbedding e slot)) →
      Function.Injective p →
      (∀ q ∈ outside, ∃ i, p i = q) →
      (Nfreq : ℝ) ≤ Real.exp (A * m) →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ center →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ rG →
      ∀ (tier : primes → ℕ) (lower cutoff : ℕ),
      Nfreq ≤ lower → Nfreq < cutoff → cutoff ≤ lower →
      (∀ j, j < n → ∀ q, μ j q ≠ 0 → tier q = j) →
      (∀ j q, ν j q ≠ 0 → tier q = tierB j) →
      (∀ j q, μ j q ≠ 0 → lower < (q : ℕ)) →
      (∀ j q, ν j q ≠ 0 → lower < (q : ℕ)) →
      (∀ q : primes, (q : ℝ) ≤ Real.exp (Real.exp ((11 / 1000 : ℝ) * L))) →
      (∀ i, cutoff ≤ p i ∧ p i ≤ lower) →
      (∀ z, selectedPageZero P (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q →
        ∀ j a, μ j a ≠ 0 → (a : ℕ) ≠ q) →
      (∀ z, selectedPageZero P (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q → ∀ i, p i ≠ q) →
      (∀ z, selectedPageZero P (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q →
        ∀ j a, ν j a ≠ 0 → (a : ℕ) ≠ q) →
      sreg ≠ 0 → sreg.natAbs ≤ Nfreq →
      (∀ q, q.Prime → (setsReg q).Nonempty ∧ (setsReg q).card < q) →
      ‖∑ x, movingOriginalPatternWeight e μ ν (fun q : primes => (q : ℕ)) n pattern
        (movingOriginalPatternDiagonalObservable e t small slot pattern primes hprimes
          p (fun i => normalizedResidueTransform (sets i)) Dq reg active sreg
          (fun x => movingRegularOther (fun i => (x i : ℕ)) outside
            (movingPatternRegularSlots e n m small slot))
          (normalizedResidueFamily setsReg) f outside childBound pivotBound ψ X lo hi φ G
          Jleft Jright diagonal uG vG rG sG center) x‖ ≤
        (((2 : ℝ) ^ Fintype.card Cidx * Eprior ^ (4 * n * 2 ^ n - Fintype.card Cidx)) *
          Uall ^ Fintype.card Cidx) *
          (Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) +
            Real.exp (-Real.exp ((1225 / 100000 : ℝ) * L))) +
      diagonalOuterMajorant Bφ Dφ diagonal * ((2 * Real.exp 1 * (((2 : ℝ) ^ Fintype.card Cidx * Eprior ^ (4 * n * 2 ^ n - Fintype.card Cidx)) *
        (cost * movingInternalArithmeticError n (Fintype.card Cidx)
          (2 ^ n * (r₀ + m + 4 * n + 4)) (Real.exp (A * m)) Uall αall βint Vint +
        ((((((SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt lo) ^ (2 ^ n) *
          Bφ ^ (2 ^ n - 1)) ^ 2) * A₀) * 2 ^ Fintype.card (TreeLeafIndex n × Fin m)) + Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
          2 * Real.exp (-Real.exp ((2 / 1000 : ℝ) * L)))))) / rG) := by
  filter_upwards [P.movingPattern_diagonal_ideal_integral_rate ψ n r₀ k A Wwin Bφ Dφ Cmass
    hA hWwin hCmass hBφ hDφ,
    P.movingPattern_original_diagonal_prime_ranges ψ n r₀ k A Wwin Bφ Dφ hA hWwin hBφ hDφ]
    with L hideal hcompare
  dsimp only
  intro lo hi hlo hhi hwindow Bidx Cidx _ _ Cell _ N e tierB tierC t Sfreq ft Nfreq Vleaf D
    small slot pattern rep primes hprimes _ childBound pivotBound hfreq f outside _ p _ hc _
    Dq sets X j₀ φ G u v deleted initial μ ν active sreg setsReg Jleft Jright diagonal
    Eprior αall βint Vint Uall uG vG rG sG center
    huG hrG huvG hrsG hvG hsG hcenter
    hsmall hB htier hsmallLen ht hS hN hleaf hD hdiv hm hp hV hsets hsetsp hpupper hMQ hφ hlip hφout
    hcard hu hulow huv hshort hsep hMcell hSS hdel hmass hdelbase hout hdelout
    c₀ hsub hretain hν hμ0 hν0 hμmass hνmass hEprior hαall hβint hVint hUall
    hμbound hμall hνall hμmax hμmin hvalues hfixed
    hinjp houtp hNupper hcenterlow hrGlow tier lower cutoff hNlo hNcut hcutlo
    hμtier hνtier hμlo hνlo hupper hprange hdeleteμ hdeletep hdeleteν hsreg hsregN hsetsReg
  let m := spectatorBulkCount k L
  let slots := movingPatternRegularSlots e n m small slot
  let reg := slots.get
  have hsmall' : ∀ b : Bool, ∀ i ∈ flattenMovingSlots n small, i ∉ Set.range slot :=
    fun _ => hsmall
  have hsmallLen' : ∀ b : Bool, MovingLeafLengthLE n small r₀ := fun _ => hsmallLen
  have hfreqN (b : Bool) (s : ℤ) (hs : s ∈ allFrequencyList n (t b)) : s.natAbs ≤ Nfreq := by
    rw [ht] at hs
    exact hN s (allFrequencyList_subtype_mem Sfreq n _ s hs)
  have hsupport (x : Fin (N + 1) → primes)
      (hx : productPrior (fun i => Sum.elim ν
        (fun c => μ (movingSampleTier (rep c).val.2)) (e i)) x ≠ 0) :=
    movingPattern_prior_arithmetic_support e μ ν (fun q : primes => (q : ℕ))
      Subtype.val_injective (fun q => hprimes _ q.property) pattern rep tier tierB tierC
      hμtier hνtier hB htier Sfreq Nfreq lower ft (fun s hs => ⟨hS s hs, hN s hs⟩)
      hNlo hμlo hνlo p (fun i => Fact.out) (fun i => (hprange i).2) t
      (fun _ => small) slot (Equiv.refl _) hfreq hfreqN x hx
  have hfreqp (i : Fin m) (b : Bool) : movingGiantFrequencyUnits (p i) n (t b) :=
    movingGiantFrequencyUnits_of_bounds (t b) (fun s hs =>
      ⟨hfreq b s hs, (hfreqN b s hs).trans_lt (hNcut.trans_le (hprange i).1)⟩)
  have hIdeal := hideal lo hi hlo hhi hwindow Bidx Cidx Cell N e tierB tierC t Sfreq ft Nfreq Vleaf D
    (fun _ => small) slot pattern rep primes hprimes childBound pivotBound hfreq (fun _ {_} _ => f)
    outside p hc (fun i _ => Dq i) sets (giantProgressionCutoff L) X j₀ φ G u v deleted initial μ ν
    (Fin slots.length) reg active Jleft Jright diagonal Eprior αall βint Vint Uall uG vG rG sG center
    huG hrG huvG hrsG hvG hsG hcenter hsmall' hB htier hsmallLen' ht hS hN (fun _ s _ => hleaf s) hD hdiv hm
    hp hfreqp
    (fun x hx i _ => (hsupport x hx).1 i)
    (fun x hx i _ j _ => (hsupport x hx).2.1 i (e.symm (.inl j)))
    (fun x hx i c => (hsupport x hx).2.1 i (e.symm (.inr c))) hV hsets hsetsp hpupper hMQ hφ hlip hφout
    hcard hu hulow huv hshort hsep hMcell hSS hdel hmass hdelbase hout hdelout
    c₀ hsub hretain hν hμ0 hν0 hμmass hνmass hEprior hαall hβint hVint hUall
    hμbound hμall hνall hμmax hμmin hvalues hfixed
    (fun _ _ _ _ x hx _ => (hsupport x hx).2.2.1)
    (fun _ _ _ _ x hx _ => (hsupport x hx).2.2.2.1)
    (fun _ _ _ _ x hx _ => (hsupport x hx).2.2.2.2)
  have hf (s : ℤ) : ‖f s‖ ≤ 1 := (hleaf s).trans (by split_ifs <;> norm_num)
  have hspect (i : Fin m) (z : ZMod (p i)) : ‖normalizedResidueTransform (sets i) z‖ ≤ (p i : ℝ) :=
    normalizedResidueTransform_norm_le_prime (sets i) (hsets i) (hsetsp i) z
  have hc := hcompare Bidx Cidx N e tierB tierC t small slot pattern rep primes hprimes μ ν p
    hinjp (fun i => normalizedResidueTransform (sets i)) Dq active sreg setsReg f outside
    childBound pivotBound Sfreq ft Nfreq hfreq X lo hi hlo hhi φ G Jleft Jright diagonal
    Eprior Uall uG vG rG sG center hμ0 hν0 hμmass hνmass hEprior (by linarith)
    hμbound hvalues hB htier hfreqN hf (fun i => normalizedResidueTransform_zero (sets i))
    hspect houtp hNupper hwindow hpupper hφ hlip hφout hcenterlow huvG hvG hcenter
    hrGlow hrsG hsG ht (fun s hs => ⟨hS s hs, hN s hs⟩) tier lower cutoff hNlo hNcut hcutlo
    hμtier hνtier hμlo hνlo hupper hprange hsmallLen hdeleteμ hdeletep hdeleteν hsreg hsregN hsetsReg
  exact hc.trans (add_le_add (le_refl _) hIdeal)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternDiagonalSharp.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped Classical BigOperators SchwartzMap

theorem PublishedProgressionInput.movingPattern_original_diagonal_sharp
    (P : PublishedProgressionInput) (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (A Wwin Bφ Dφ Cmass Cprior : ℝ)
    (hA : 0 ≤ A) (hWwin : 0 ≤ Wwin) (hCmass : 1 ≤ Cmass)
    (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ) (hCprior : 1 ≤ Cprior) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (lo hi : ℝ) (_hlo : 1 ≤ lo) (_hhi : lo ≤ hi),
      hi - lo ≤ Real.exp (Wwin * m) →
      ∀ (Bidx Cidx : Type) [Fintype Bidx] [Fintype Cidx] (Cell : Type) [Fintype Cell] (N : ℕ)
        (e : Fin (N + 1) ≃ Bidx ⊕ Cidx) (tierB : Bidx → ℕ) (tierC : Cidx → ℕ)
        (t : Bool → FrequencyTree ℤ n)
        (Sfreq : Finset ℤ) (ft : FrequencyTree (Sfreq × Sfreq) n) (Nfreq Vleaf : ℕ) (D : ℝ)
        (small : TreeLeafTuple (List Bidx) n)
        (slot : (TreeLeafIndex n × Fin m) ↪ Bidx)
        (pattern : Bool × MovingSampleIndex n → Cidx)
        (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
        (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime) [Nonempty primes]
        (childBound pivotBound : ℕ → ℕ)
        (_hfreq : ∀ b, ∀ s ∈ allFrequencyList n (t b), s ≠ 0)
        (f : ℤ → ℂ)
        (outside : List ℕ) [NeZero ((frequencyModelBase Sfreq n ft) ^ (n - 1 + 2))]
        (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
        (_hc : Pairwise (fun i j => (bulkResidueModuli ((frequencyModelBase Sfreq n ft) ^ (n - 1 + 2)) p i).Coprime (bulkResidueModuli ((frequencyModelBase Sfreq n ft) ^ (n - 1 + 2)) p j)))
        [NeZero (∏ i, bulkResidueModuli ((frequencyModelBase Sfreq n ft) ^ (n - 1 + 2)) p i)]
        (Dq : ∀ i, (ZMod (p i))ˣ) (sets : ∀ i, Finset (ZMod (p i)))
        (X : ℝ) (_j₀ : TreeLeafIndex n × Fin m)
        (φ : ℝ → ℝ) (G : ℕ → ℝ)
        (u v : (TreeLeafIndex n × Fin m) → Cell → ℝ)
        (deleted : (Fin (N + 1) → primes) →
          (TreeLeafIndex n × Fin m) → Finset ℕ)
        (initial : (TreeLeafIndex n × Fin m) → Finset ℕ)
        (μ : ℕ → primes → ℝ) (ν : Bidx → primes → ℝ)
        (active : Fin (movingPatternRegularSlots e n m small slot).length → Bool)
        (sreg : ℤ) (setsReg : ∀ q : ℕ, Finset (ZMod q))
        (Jleft Jright : ℝ) (diagonal : Bool)
        (Eprior αall βint Vint Uall : ℝ) (uG vG rG sG center : ℝ),
      let reg := (movingPatternRegularSlots e n m small slot).get
      let A₀ := ((2 : ℝ) ^ (2 ^ n * m) * 2 * 3 ^ (2 ^ n * m)) *
        (frequencyLeafWeight (pairedFrequencyLeaf Sfreq Vleaf) n ft *
          ((frequencySplitList Sfreq n ft).map (pairFrequencySupportBound D)).prod)
      let M := ∏ i, bulkResidueModuli ((frequencyModelBase Sfreq n ft) ^ (n - 1 + 2)) p i
      let S := fun j => primeCellSupport M (fun c : Cell × (ZMod M)ˣ => c.2.val.val)
        (fun c => u j c.1) (fun c => v j c.1)
      let law := fun i => Sum.elim ν (fun c => μ (movingSampleTier (rep c).val.2)) (e i)
      1 ≤ uG → 1 ≤ rG → uG ≤ vG → rG ≤ sG → vG ≤ uG + 1 → sG ≤ rG + 1 → vG ≤ center + 1 →
      (∀ i ∈ flattenMovingSlots n small, i ∉ Set.range slot) →
      (∀ i, n ≤ tierB i) → (∀ i, tierC (pattern i) = movingSampleTier i.2) →
      MovingLeafLengthLE n small r₀ →
      t = (fun b => frequencyTreeMap Subtype.val n (frequencyPairProjection Sfreq n b ft)) →
      (∀ s ∈ Sfreq, s ≠ 0) → (∀ s ∈ Sfreq, s.natAbs ≤ Nfreq) →
      (∀ s, ‖f s‖ ≤ if s.natAbs ≤ Vleaf then 1 else 0) →
      0 ≤ D → (∀ q : ℕ, q ≠ 0 → q ≤ Nfreq ^ 2 → (q.divisors.card : ℝ) ≤ D) →
      0 < m → (∀ i, 3 ≤ p i) →
      (∀ b, ∀ s ∈ allFrequencyList n (t b), |(s : ℝ)| ≤ Real.exp (A * m)) →
      (∀ i, (sets i).Nonempty) → (∀ i, (sets i).card < p i) →
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      M ≤ bulkProgressionCutoff L →
      (∀ x, |φ x| ≤ Bφ) → (∀ x y, |φ x - φ y| ≤ Dφ * |x - y|) →
      (∀ x, 1 ≤ |x| → φ x = 0) →
      (Fintype.card Cell : ℝ) ≤ Real.exp (Real.exp ((14 / 10000 : ℝ) * L)) →
      (∀ j c, 1 ≤ u j c) → (∀ j c, Real.exp ((39 / 10000 : ℝ) * L) ≤ u j c) →
      (∀ j c, u j c ≤ v j c) → (∀ j c, v j c ≤ u j c + 1) →
      (∀ j c d, c ≠ d → v j c ≤ u j d ∨ v j d ≤ u j c) →
      (∀ j c, (M : ℝ) ≤ Real.exp (u j c)) →
      (∀ j, S j ⊆ primes) →
      (∀ x, productPrior law x ≠ 0 →
        ∀ j, ((deleted x j).card : ℝ) ≤ Real.exp (Cmass * L)) →
      (∀ j, Real.exp (-Cmass * L) ≤ ∑ q ∈ S j, (q : ℝ)⁻¹) →
      (∀ x : Fin (N + 1) → primes, productPrior law x ≠ 0 →
        ∀ j i, i ∉ Set.range (movingPatternBulkEmbedding e slot) → (x i : ℕ) ∈ deleted x j) →
      (∀ q ∈ outside, q.Prime) →
      (∀ x, productPrior law x ≠ 0 → ∀ j q, q ∈ outside → q ∈ deleted x j) →
      ∀ _c₀ : Cell × (ZMod M)ˣ,
      (∀ j, initial j ⊆ S j) →
      (∀ x, productPrior law x ≠ 0 → ∀ j, S j \ deleted x j ⊆ initial j) →
      (∀ j, ν (slot j) = primeSubsetPrior primes (initial j)) →
      (∀ j q, 0 ≤ μ j q) → (∀ j q, 0 ≤ ν j q) →
      (∀ j, ∑ q, μ j q = 1) → (∀ j, ∑ q, ν j q = 1) →
      0 ≤ Eprior → 0 ≤ αall → 0 ≤ βint → 0 < Vint → 1 ≤ Uall →
      (∀ j (q : primes), (q : ℝ) * μ j q ≤ Eprior) →
      (∀ j q, μ j q ≤ αall) → (∀ j q, ν j q ≤ αall) →
      (∀ c q, μ (movingSampleTier (rep c).val.2) q ≤ βint) →
      (∀ c q, μ (movingSampleTier (rep c).val.2) q ≠ 0 → Real.exp Vint ≤ (q : ℝ)) →
      (∀ q : primes, (q : ℝ) ≤ Uall) →
      (∀ j, active j = false → reg j ∉ Set.range (movingPatternBulkEmbedding e slot)) →
      Function.Injective p →
      (∀ q ∈ outside, ∃ i, p i = q) →
      (Nfreq : ℝ) ≤ Real.exp (A * m) →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ center →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ rG →
      ∀ (tier : primes → ℕ) (lower cutoff : ℕ),
      Nfreq ≤ lower → Nfreq < cutoff → cutoff ≤ lower →
      (∀ j, j < n → ∀ q, μ j q ≠ 0 → tier q = j) →
      (∀ j q, ν j q ≠ 0 → tier q = tierB j) →
      (∀ j q, μ j q ≠ 0 → lower < (q : ℕ)) →
      (∀ j q, ν j q ≠ 0 → lower < (q : ℕ)) →
      (∀ q : primes, (q : ℝ) ≤ Real.exp (Real.exp ((11 / 1000 : ℝ) * L))) →
      (∀ i, cutoff ≤ p i ∧ p i ≤ lower) →
      (∀ z, selectedPageZero P (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q →
        ∀ j a, μ j a ≠ 0 → (a : ℕ) ≠ q) →
      (∀ z, selectedPageZero P (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q → ∀ i, p i ≠ q) →
      (∀ z, selectedPageZero P (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q →
        ∀ j a, ν j a ≠ 0 → (a : ℕ) ≠ q) →
      sreg ≠ 0 → sreg.natAbs ≤ Nfreq →
      (∀ q, q.Prime → (setsReg q).Nonempty ∧ (setsReg q).card < q) →
      Eprior ≤ Real.exp (Cprior * L) →
      Real.log Uall ≤ Real.exp ((12 / 1000 : ℝ) * L) →
      αall ≤ Real.exp (Cmass * L - Real.exp ((39 / 10000 : ℝ) * L)) →
      βint ≤ Real.exp (Cmass * L - Real.exp ((1 / 100 : ℝ) * L)) →
      Vint = Real.exp ((1 / 100 : ℝ) * L) →
      ‖∑ x, movingOriginalPatternWeight e μ ν (fun q : primes => (q : ℕ)) n pattern
        (movingOriginalPatternDiagonalObservable e t small slot pattern primes hprimes
          p (fun i => normalizedResidueTransform (sets i)) Dq reg active sreg
          (fun x => movingRegularOther (fun i => (x i : ℕ)) outside
            (movingPatternRegularSlots e n m small slot))
          (normalizedResidueFamily setsReg) f outside childBound pivotBound ψ X lo hi φ G
          Jleft Jright diagonal uG vG rG sG center) x‖ ≤
      ((2 : ℝ) ^ Fintype.card Cidx *
        (Real.exp (Cprior * L)) ^ (4 * n * 2 ^ n - Fintype.card Cidx)) *
      ((((SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt lo) ^ (2 ^ n) *
        Bφ ^ (2 ^ n - 1)) ^ 2) * A₀ * 2 ^ Fintype.card (TreeLeafIndex n × Fin m) +
        Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
        4 * Real.exp (-Real.exp ((2 / 1000 : ℝ) * L))) := by
  filter_upwards [P.movingPattern_original_diagonal_arithmetic_rate ψ n r₀ k A Wwin Bφ Dφ Cmass
    hA hWwin hCmass hBφ hDφ,
    movingPattern_diagonal_pointwise_rate ψ n r₀ k A Wwin Bφ Dφ Cprior Cmass
      hA hWwin hBφ hDφ hCprior (by linarith)] with L hmain hrate
  dsimp only
  intro lo hi hlo hhi hwindow Bidx Cidx _ _ Cell _ N e tierB tierC t Sfreq ft Nfreq Vleaf D
    small slot pattern rep primes hprimes _ childBound pivotBound hfreq f outside _ p _ hc _
    Dq sets X j₀ φ G u v deleted initial μ ν active sreg setsReg Jleft Jright diagonal
    Eprior αall βint Vint Uall uG vG rG sG center
    huG hrG huvG hrsG hvG hsG hcenter
    hsmall hB htier hsmallLen ht hS hN hleaf hD hdiv hm hp hV hsets hsetsp hpupper hMQ hφ hlip hφout
    hcard hu hulow huv hshort hsep hMcell hSS hdel hmass hdelbase hout hdelout
    c₀ hsub hretain hν hμ0 hν0 hμmass hνmass hEprior hαall hβint hVint hUall
    hμbound hμall hνall hμmax hμmin hvalues hfixed
    hinjp houtp hNupper hcenterlow hrGlow tier lower cutoff hNlo hNcut hcutlo
    hμtier hνtier hμlo hνlo hupper hprange hdeleteμ hdeletep hdeleteν hsreg hsregN hsetsReg hEup hUlog hαup hβup hVeq
  let m := spectatorBulkCount k L
  let data := movingPatternFinBulkData e n m t (fun _ => small) slot (Equiv.refl _) pattern
  let amp := 2 * (‖movingDataWeight (fun {_} _ => f) (fun _ _ _ _ => 1) (data false)‖ *
    ‖movingDataWeight (fun {_} _ => f) (fun _ _ _ _ => 1) (data true)‖)
  let A₀ := ((2 : ℝ) ^ (2 ^ n * m) * 2 * 3 ^ (2 ^ n * m)) *
    (frequencyLeafWeight (pairedFrequencyLeaf Sfreq Vleaf) n ft *
      ((frequencySplitList Sfreq n ft).map (pairFrequencySupportBound D)).prod)
  let K := (((SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt lo) ^ (2 ^ n) *
    Bφ ^ (2 ^ n - 1)) ^ 2) * A₀ * 2 ^ Fintype.card (TreeLeafIndex n × Fin m)
  have hh := hmain lo hi hlo hhi hwindow Bidx Cidx Cell N e tierB tierC t Sfreq ft Nfreq Vleaf D
    small slot pattern rep primes hprimes childBound pivotBound hfreq f outside p hc Dq sets X j₀ φ G
    u v deleted initial μ ν active sreg setsReg Jleft Jright diagonal Eprior αall βint Vint Uall
    uG vG rG sG center huG hrG huvG hrsG hvG hsG hcenter hsmall hB htier hsmallLen ht hS hN hleaf
    hD hdiv hm hp hV hsets hsetsp hpupper hMQ hφ hlip hφout hcard hu hulow huv hshort hsep hMcell
    hSS hdel hmass hdelbase hout hdelout c₀ hsub hretain hν hμ0 hν0 hμmass hνmass hEprior hαall
    hβint hVint hUall hμbound hμall hνall hμmax hμmin hvalues hfixed hinjp houtp hNupper hcenterlow
    hrGlow tier lower cutoff hNlo hNcut hcutlo hμtier hνtier hμlo hνlo hupper hprange
    hdeleteμ hdeletep hdeleteν hsreg hsregN hsetsReg
  have hone (b : Bool) : ‖movingDataWeight (fun {_} _ => f) (fun _ _ _ _ => 1) (data b)‖ ≤ 1 :=
    movingDataWeight_unit_norm_le_one (fun {_} _ => f)
      (fun s _ => (hleaf s).trans (by split_ifs <;> norm_num)) (data b)
  have hamp0 : 0 ≤ amp := by dsimp only [amp]; positivity
  have hamp : amp ≤ 4 := by
    have h := mul_le_mul (hone false) (hone true) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    dsimp only [amp]
    linarith
  have hK : 0 ≤ K := by
    have hf := frequencyLeafWeight_nonneg (pairedFrequencyLeaf Sfreq Vleaf)
      (fun _ => by unfold pairedFrequencyLeaf; split_ifs <;> norm_num) n ft
    have hs : 0 ≤ ((frequencySplitList Sfreq n ft).map (pairFrequencySupportBound D)).prod := by
      apply List.prod_nonneg
      intro a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      exact pairFrequencySupportBound_nonneg D b
    dsimp only [K, A₀]
    positivity
  apply hrate p (Fintype.card Cidx) Eprior Uall αall βint amp lo hi rG K _ diagonal
    (movingPattern_class_card_le n pattern rep) hEprior hEup hUall hUlog hαall hαup hβint hβup
    hamp0 hamp hhi hwindow hpupper hrGlow hK
  simpa only [hVeq, add_assoc] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingRecursiveTemplateCaps.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap

noncomputable def movingCellPivotExponent (G c : ℕ → ℝ) (n : ℕ) : ℝ :=
  G (n + 1) - 1 + ((2 ^ n * 4 : ℕ) : ℝ) * (c n - 1)


theorem movingFrequencyCoefficient_recursive_cell_cap {σ I : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ)
    (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi W : ℝ) (hX : 0 < X)
    (hwindow : X * hi ≤ Real.exp W)
    (φ : ℝ → ℝ) (G c : ℕ → ℝ) (hout : ∀ t, 1 ≤ |t| → φ t = 0)
    (hμ : ∀ j x, μ j x ≠ 0 → Real.exp (c j - 1) ≤ (value x : ℝ))
    (n : ℕ) (a : TreeLeafTuple (Fin 4 → σ) n)
    (ha : movingCompensationPrior (μ n) n a ≠ 0)
    (s : ℤ) (small bulk : TreeLeafTuple (List σ) n) (p XR : ℕ)
    (hpbound : Real.exp (G (n + 1) - 1) ≤ (p : ℝ))
    (h : movingFrequencyCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q F g Dq S ψ X lo hi) φ G n s
      (appendMovingSlotLeaves n (movingCompensationSlots n a) small) bulk p XR ≠ 0) :
    XR * MovingSlotReversal.naturalProduct value
      (flattenMovingSlots n small ++ flattenMovingSlots n bulk) ≤
      ⌈Real.exp (movingProductExponent (movingCellPivotExponent G c) W n -
        movingCellPivotExponent G c n)⌉₊ := by
  let T := movingCellPivotExponent G c
  have hmin (j : ℕ) (b : TreeLeafTuple (Fin 4 → σ) j)
      (hb : movingCompensationPrior (μ j) j b ≠ 0) (p' : ℕ) (hp' : 0 < p')
      (hφ' : φ (Real.log p' - G (j + 1)) ≠ 0) :=
    movingInsertedPivot_product_lower value (μ j) (c j) (G (j + 1)) φ
      (hμ j) hout j b hb p' hp' hφ'
  have hb := movingFrequencyCoefficient_recursive_product_bound value outside μ
    childBound pivotBound V q F g Dq S ψ X lo hi W hX hwindow φ G T hmin n s
    (appendMovingSlotLeaves n (movingCompensationSlots n a) small) bulk p XR h
  rw [movingNaturalProduct_append_leaves] at hb
  let U := MovingSlotReversal.naturalProduct value
    (flattenMovingSlots n (movingCompensationSlots n a))
  let R := XR * MovingSlotReversal.naturalProduct value
    (flattenMovingSlots n small ++ flattenMovingSlots n bulk)
  have hid : p * XR * (U * MovingSlotReversal.naturalProduct value
      (flattenMovingSlots n small ++ flattenMovingSlots n bulk)) = (p * U) * R := by
    dsimp only [R]; ring
  rw [hid, Nat.cast_mul] at hb
  have hlow := movingCompensation_pivot_lower_of_bound value (μ n) (c n) (G (n + 1))
    (hμ n) n a ha p hpbound
  have hreal : (R : ℝ) ≤ Real.exp (movingProductExponent T W n - T n) := by
    rw [Real.exp_sub]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    have hh := (mul_le_mul_of_nonneg_right hlow (Nat.cast_nonneg R)).trans hb
    simpa only [T, movingCellPivotExponent, mul_comm] using hh
  exact_mod_cast hreal.trans (Nat.le_ceil _)


theorem movingTemplateCoefficient_recursive_cell_cap {σ I : Type} [Fintype σ]
    (value : σ → ℕ) (outside : List ℕ) (μ : ℕ → σ → ℝ)
    (childBound pivotBound V : ℕ → ℕ)
    (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi W : ℝ) (hX : 0 < X)
    (hwindow : X * hi ≤ Real.exp W)
    (φ : ℝ → ℝ) (G c : ℕ → ℝ) (hout : ∀ t, 1 ≤ |t| → φ t = 0)
    (hμ : ∀ j x, μ j x ≠ 0 → Real.exp (c j - 1) ≤ (value x : ℝ))
    (n r m : ℕ) (u : TreeLeafIndex n × Fin 4 → σ) (hu : (∏ i, μ n (u i)) ≠ 0)
    (s : ℤ) (y : MovingRegularSlot n r m → σ) (p XR : ℕ)
    (hpbound : Real.exp (G (n + 1) - 1) ≤ (p : ℝ))
    (h : movingTemplateCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q F g Dq S ψ X lo hi) φ G n (4 + r) m s
      (movingRestoreSample n r m u y) p XR ≠ 0) :
    XR * (∏ i, value (y i)) ≤
      ⌈Real.exp (movingProductExponent (movingCellPivotExponent G c) W n -
        movingCellPivotExponent G c n)⌉₊ := by
  let a := (movingTemplateCompensationEquiv σ n).symm u
  have he : movingTemplateCompensationEquiv σ n a = u := Equiv.apply_symm_apply _ _
  have ha : movingCompensationPrior (μ n) n a ≠ 0 := by
    rw [← movingTemplateCompensationEquiv_prior, he]
    exact hu
  rw [← he, movingTemplateCoefficient_restored] at h
  have hc := movingFrequencyCoefficient_recursive_cell_cap value outside μ childBound pivotBound V
    q F g Dq S ψ X lo hi W hX hwindow φ G c hout hμ n a ha s _ _ p XR hpbound h
  rwa [movingTemplateMapped_product] at hc

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingProductFrequency.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann


noncomputable def movingProductFrequencyExponent (T : ℕ → ℝ)
    (W Y m : ℝ) (n : ℕ) : ℝ :=
  movingProductExponent T W n - Y + (2 : ℝ) ^ n * Real.sqrt (4 * m)

noncomputable def movingProductNaturalCutoff (T : ℕ → ℝ)
    (W Y m : ℝ) (n : ℕ) : ℕ :=
  ⌊Real.exp (movingProductFrequencyExponent T W Y m n)⌋₊

theorem movingProductExponent_monotone (T : ℕ → ℝ) (W : ℝ)
    (hgap : ∀ n, 2 * T n ≤ movingProductExponent T W n) :
    Monotone (movingProductExponent T W) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [movingProductExponent]
  linarith [hgap n]

theorem movingProductNaturalCutoff_monotone (T : ℕ → ℝ) (W Y m : ℝ)
    (hgap : ∀ n, 2 * T n ≤ movingProductExponent T W n) :
    Monotone (movingProductNaturalCutoff T W Y m) := by
  intro i j hij
  apply Nat.floor_mono
  apply Real.exp_le_exp.mpr
  have hE := movingProductExponent_monotone T W hgap hij
  have hpow : (2 : ℝ) ^ i ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hij
  have hs := mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg (4 * m))
  dsimp only [movingProductFrequencyExponent]
  linarith

theorem movingProductFrequency_reserve (T : ℕ → ℝ) (W Y m : ℝ) (n : ℕ) :
    movingProductFrequencyExponent T W Y m (n + 1) -
      (movingProductFrequencyExponent T W Y m n + movingProductExponent T W n - 2 * T n) =
      (2 : ℝ) ^ n * Real.sqrt (4 * m) := by
  simp only [movingProductFrequencyExponent, movingProductExponent, pow_succ]
  ring


theorem movingProductNaturalCutoff_scale (T : ℕ → ℝ) (W Y m : ℝ) (n : ℕ)
    (hm : 64 ≤ m) (hY : Y ≤ W)
    (hgap : ∀ j, 2 * T j ≤ movingProductExponent T W j)
    (hH : 0 ≤ movingProductExponent T W n - T n)
    (M : ℕ) (hM : Real.exp (T n) ≤ (M : ℝ)) :
    2 * movingProductNaturalCutoff T W Y m n *
        ⌈Real.exp (movingProductExponent T W n - T n)⌉₊ ≤
      movingProductNaturalCutoff T W Y m (n + 1) * M := by
  let E := movingProductExponent T W n
  let F := movingProductFrequencyExponent T W Y m n
  let F' := movingProductFrequencyExponent T W Y m (n + 1)
  have hroot : 8 ≤ Real.sqrt (4 * m) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hpow : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hpow' : 1 ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog4 : Real.log (4 : ℝ) ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hE' : W ≤ movingProductExponent T W (n + 1) :=
    movingProductExponent_monotone T W hgap (Nat.zero_le _)
  have hF' : Real.log 2 ≤ F' := by
    dsimp only [F', movingProductFrequencyExponent]
    nlinarith [Real.sqrt_nonneg (4 * m)]
  have hreserve := movingProductFrequency_reserve T W Y m n
  have hmargin : Real.log 4 + F + E - T n ≤ F' + T n - Real.log 2 := by
    dsimp only [F, F', E] at *
    nlinarith [Real.sqrt_nonneg (4 * m)]
  have hHceil : (⌈Real.exp (E - T n)⌉₊ : ℝ) ≤ 2 * Real.exp (E - T n) := by
    have hc := (Nat.ceil_lt_add_one (Real.exp_pos (E - T n)).le).le
    have he := Real.one_le_exp hH
    dsimp only [E] at *
    linarith
  have hV : (movingProductNaturalCutoff T W Y m n : ℝ) ≤ Real.exp F :=
    Nat.floor_le (Real.exp_pos F).le
  have hV' : Real.exp F' / 2 ≤ (movingProductNaturalCutoff T W Y m (n + 1) : ℝ) := by
    have hh := (natural_exp_cutoff_bounds F' hF').2.2
    change Real.exp F' ≤ 2 * (movingProductNaturalCutoff T W Y m (n + 1) : ℝ) at hh
    linarith
  have hscaled : (2 : ℝ) * movingProductNaturalCutoff T W Y m n *
      (⌈Real.exp (E - T n)⌉₊ : ℝ) ≤
        (movingProductNaturalCutoff T W Y m (n + 1) : ℝ) * M := by
    calc
      _ ≤ (2 * Real.exp F) * (2 * Real.exp (E - T n)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hV (by norm_num)) hHceil
          (Nat.cast_nonneg _) (by positivity)
      _ = Real.exp (Real.log 4 + F + E - T n) := by
        rw [show Real.log 4 + F + E - T n = Real.log 4 + (F + (E - T n)) by ring,
          Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
        ring
      _ ≤ Real.exp (F' + T n - Real.log 2) := Real.exp_le_exp.mpr hmargin
      _ = (Real.exp F' / 2) * Real.exp (T n) := by
        rw [Real.exp_sub, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        ring
      _ ≤ _ := mul_le_mul hV' hM (Real.exp_nonneg _) (Nat.cast_nonneg _)
  exact_mod_cast hscaled

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingProductInitialCutoff.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter

theorem movingProductNaturalCutoff_zero_translate (T : ℕ → ℝ) (W Y m D : ℝ) :
    movingProductNaturalCutoff T (W - D) (Y - D) m 0 =
      movingProductNaturalCutoff T W Y m 0 := by
  unfold movingProductNaturalCutoff movingProductFrequencyExponent
  simp only [movingProductExponent]
  congr 2
  ring

theorem movingProductFrequency_mono_mass (T : ℕ → ℝ) (W Y a b : ℝ) (n : ℕ)
    (hab : a ≤ b) :
    movingProductFrequencyExponent T W Y a n ≤ movingProductFrequencyExponent T W Y b n := by
  have hh := Real.sqrt_le_sqrt (show 4 * a ≤ 4 * b by linarith)
  have hmul := mul_le_mul_of_nonneg_left hh (show 0 ≤ (2 : ℝ) ^ n by positivity)
  unfold movingProductFrequencyExponent
  linarith


theorem movingProductNaturalCutoff_zero_window (T : ℕ → ℝ)
    (W Y Δ m H : ℝ) (hW : W - Y ≤ Δ + H)
    (hwidth : H ≤ Real.sqrt m) :
    (movingProductNaturalCutoff T W Y (m / 4) 0 : ℝ) ≤
      Real.exp (Δ + Real.sqrt (4 * m)) := by
  have hs : Real.sqrt (4 * m) = 2 * Real.sqrt m := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hq : 4 * (m / 4) = m := by ring
  have he : movingProductFrequencyExponent T W Y (m / 4) 0 ≤
      Δ + Real.sqrt (4 * m) := by
    simp only [movingProductFrequencyExponent, movingProductExponent, pow_zero, one_mul, hq]
    rw [hs]
    linarith
  exact (Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr he)

theorem eventually_initial_product_reserve (H : ℝ) :
    ∀ᶠ m : ℝ in atTop, 64 ≤ m / 4 ∧ H ≤ Real.sqrt m := by
  filter_upwards [eventually_ge_atTop (256 : ℝ),
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop H)] with m hm hH
  exact ⟨by linarith, hH⟩

theorem movingProductNaturalCutoff_card_bound (T : ℕ → ℝ)
    (W Y m A : ℝ) (n : ℕ)
    (hF : 0 ≤ movingProductFrequencyExponent T W Y m n)
    (hA : movingProductFrequencyExponent T W Y m n + Real.log 3 ≤ A) :
    ((transferFrequencyRange (movingProductNaturalCutoff T W Y m n)).card : ℝ) ≤
      Real.exp A := by
  have hv : (movingProductNaturalCutoff T W Y m n : ℝ) ≤
      Real.exp (movingProductFrequencyExponent T W Y m n) :=
    Nat.floor_le (Real.exp_pos _).le
  have he := Real.one_le_exp hF
  rw [card_transferFrequencyRange]
  push_cast
  calc
    _ ≤ 3 * Real.exp (movingProductFrequencyExponent T W Y m n) := by linarith
    _ = Real.exp (movingProductFrequencyExponent T W Y m n + Real.log 3) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      ring
    _ ≤ _ := Real.exp_le_exp.mpr hA

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/GroupedBulkSymmetrization.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem selectedBulkAverage_statistic {B A : Type*} [Fintype B] [Fintype A]
    (n m : ℕ) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (ν : B → A → ℝ) (hν : ∀ j k, ν (slot j) = ν (slot k))
    (G W : (B → A) → ℂ)
    (hG : ∀ e y, G (selectedBulkSample slot e y) = G y) :
    (∑ y, ((∏ i, ν i (y i) : ℝ) : ℂ) * G y *
      mixedBulkSymmetrize n m slot (fun _ y _ _ => W y) 0 y 0 0) =
      ∑ y, ((∏ i, ν i (y i) : ℝ) : ℂ) * G y * W y := by
  have hc : (Fintype.card (Equiv.Perm (TreeLeafIndex n × Fin m)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hs (e : Equiv.Perm (TreeLeafIndex n × Fin m)) :
      (∑ y, ((∏ i, ν i (y i) : ℝ) : ℂ) * G y * W (selectedBulkSample slot e y)) =
        ∑ y, ((∏ i, ν i (y i) : ℝ) : ℂ) * G y * W y := by
    have h := selectedBulkSample_sum slot e ν hν (fun y => G y * W y)
    simpa only [hG, mul_assoc] using h
  unfold mixedBulkSymmetrize finiteFamilyAverage
  simp only [Finset.mul_sum]
  simp_rw [show ∀ (y : B → A) (e : Equiv.Perm (TreeLeafIndex n × Fin m)),
    ((∏ i, ν i (y i) : ℝ) : ℂ) * G y *
      ((Fintype.card (Equiv.Perm (TreeLeafIndex n × Fin m)) : ℂ)⁻¹ *
        W (selectedBulkSample slot e⁻¹ y)) =
    (Fintype.card (Equiv.Perm (TreeLeafIndex n × Fin m)) : ℂ)⁻¹ *
      (((∏ i, ν i (y i) : ℝ) : ℂ) * G y * W (selectedBulkSample slot e⁻¹ y)) by intros; ring]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hs]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp


theorem groupedCoefficient_bulk_average {B A K : Type*} [Fintype B] [Fintype A]
    (n m : ℕ) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (ν : B → A → ℝ) (hν : ∀ j k, ν (slot j) = ν (slot k))
    (key : (B → A) → K) (hkey : ∀ e y, key (selectedBulkSample slot e y) = key y)
    (W : (B → A) → ℂ) (k : K) :
    groupedCoefficient key (fun y => ((∏ i, ν i (y i) : ℝ) : ℂ) *
      mixedBulkSymmetrize n m slot (fun _ y _ _ => W y) 0 y 0 0) k =
    groupedCoefficient key (fun y => ((∏ i, ν i (y i) : ℝ) : ℂ) * W y) k := by
  have h := selectedBulkAverage_statistic n m slot ν hν
    (fun y => if key y = k then 1 else 0) W (fun e y => by rw [hkey e y])
  simpa only [groupedCoefficient, mul_ite, mul_one, mul_zero, ite_mul, zero_mul] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingGroupedBulkAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem grouped_three_bulk_average {B A X S K : Type*}
    [Fintype B] [Fintype A] [Fintype X] [Fintype S]
    (n m : ℕ) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (ν : B → A → ℝ) (hν : ∀ j k, ν (slot j) = ν (slot k)) (ρ : X → ℝ)
    (key : X → (B → A) → S → K)
    (hkey : ∀ x s e y, key x (selectedBulkSample slot e y) s = key x y s)
    (W : X → (B → A) → S → ℂ) (k : K) :
    groupedCoefficient (fun a : X × ((B → A) × S) => key a.1 a.2.1 a.2.2)
      (fun a => ((ρ a.1 * ∏ i, ν i (a.2.1 i) : ℝ) : ℂ) *
        mixedBulkSymmetrize n m slot (fun _ y _ _ => W a.1 y a.2.2) 0 a.2.1 0 0) k =
    groupedCoefficient (fun a : X × ((B → A) × S) => key a.1 a.2.1 a.2.2)
      (fun a => ((ρ a.1 * ∏ i, ν i (a.2.1 i) : ℝ) : ℂ) * W a.1 a.2.1 a.2.2) k := by
  unfold groupedCoefficient
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun y s => if key x y s = k then _ else 0)]
  apply Finset.sum_congr rfl
  intro s _
  have h := groupedCoefficient_bulk_average n m slot ν hν (fun y => key x y s)
    (hkey x s) (fun y => W x y s) k
  have hh := congrArg (fun z : ℂ => (ρ x : ℂ) * z) h
  simpa only [groupedCoefficient, Complex.ofReal_mul, Finset.mul_sum, mul_ite,
    mul_zero, mul_assoc] using hh

theorem movingAmplitude_grouped_bulk_average
    (P Pg : Finset ℕ) (n r m : ℕ) (V : ℕ → ℕ)
    (ρ : Pg → ℝ) (ν : MovingRegularSlot n r m → P → ℝ)
    (hν : ∀ j k : TreeLeafIndex n × Fin m,
      ν (movingTemplateBulk n r m j) = ν (movingTemplateBulk n r m k))
    (W : MovingAmplitudeIndex P Pg n r m V → ℂ) (k : ℕ × ℕ × ℤ) :
    groupedCoefficient
      (fun a : MovingAmplitudeIndex P Pg n r m V => ((a.1 : ℕ), (∏ i, (a.2.1 i : ℕ)), a.2.2.val))
      (fun a => (movingAmplitudePrior Pg n r m V ρ ν a : ℂ) *
        mixedBulkSymmetrize n m (movingTemplateBulk n r m)
          (fun _ y _ _ => W (a.1, y, a.2.2)) 0 a.2.1 0 0) k =
    groupedCoefficient
      (fun a : MovingAmplitudeIndex P Pg n r m V => ((a.1 : ℕ), (∏ i, (a.2.1 i : ℕ)), a.2.2.val))
      (fun a => (movingAmplitudePrior Pg n r m V ρ ν a : ℂ) * W a) k := by
  have hkey (x : Pg) (s : transferFrequencyRange (V n))
      (e : Equiv.Perm (TreeLeafIndex n × Fin m)) (y : MovingRegularSlot n r m → P) :
      ((x : ℕ), (∏ i, (selectedBulkSample (A := P) (movingTemplateBulk n r m) e y i : ℕ)), s.val) =
        ((x : ℕ), (∏ i, (y i : ℕ)), s.val) := by
    exact Prod.ext rfl (Prod.ext
      ((selectedBulkPerm (movingTemplateBulk n r m) e).symm.prod_comp (fun i => (y i : ℕ))) rfl)
  have h := grouped_three_bulk_average
    (B := MovingRegularSlot n r m) (A := P) (X := Pg)
    (S := transferFrequencyRange (V n)) (K := ℕ × ℕ × ℤ)
    n m (movingTemplateBulk n r m) ν hν ρ
    (fun x y s => ((x : ℕ), (∏ i, (y i : ℕ)), s.val)) hkey
    (fun x y s => W (x, y, s)) k
  convert h using 1 <;> simp only [movingAmplitudePrior, groupedCoefficient, MovingAmplitudeIndex, finite_univ_canonical, Prod.eta]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingTemplateSymmetrizedDiagonal.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem movingTemplate_symmetrized_harmonic_diagonal_le
    (P Pg : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPg : ∀ p ∈ Pg, p.Prime)
    (outside : List ℕ) (μ : ℕ → P → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (F : MovingSlotState P → ℤ → ℂ) (hF : ∀ x, F x 0 = 0)
    (φ : ℝ → ℝ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (G : ℕ → ℝ)
    (cg : ℝ)
    (n r m : ℕ) (Q : MovingRegularSlot n r m → Finset ℕ)
    (hν : ∀ j k : TreeLeafIndex n × Fin m,
      primeSubsetPrior P (Q (movingTemplateBulk n r m j)) =
        primeSubsetPrior P (Q (movingTemplateBulk n r m k)))
    (u : TreeLeafIndex n × Fin 4 → P) (p : ℕ)
    (hvg : ∀ q : Pg, V n < (q : ℕ)) (hvr : ∀ q : P, V n < (q : ℕ))
    (hsep : ∀ q : Pg, ∀ a : P, (q : ℕ) ≠ (a : ℕ))
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) :
    let A := Pg × ((MovingRegularSlot n r m → P) × transferFrequencyRange (V n))
    let X := fun a : A => (a.1 : ℕ)
    let y := fun a : A => a.2.1
    let v := fun a : A => (a.2.2 : ℤ)
    let _ : ∀ a, Fact (X a).Prime := fun a => ⟨hPg _ a.1.property⟩
    let _ : ∀ a i, Fact (y a i : ℕ).Prime := fun a i => ⟨hP _ (y a i).property⟩
    let α := fun a : A => smoothGiantPrior Pg φ cg a.1 *
      ∏ i, primeSubsetPrior P (Q i) (y a i)
    let C := fun a : A => movingTemplateCoefficient (fun q : P => (q : ℕ)) outside μ
      childBound pivotBound V F φ G n (4 + r) m (v a)
        (movingRestoreSample n r m u (y a)) p (X a)
    let Csym := fun a : A => mixedBulkSymmetrize n m (movingTemplateBulk n r m)
      (fun _ z _ _ => C (a.1, z, a.2.2)) 0 (y a) 0 0
    let θ := fun a : A => (Real.exp (smoothGiantLogNormalizer Pg φ cg) / X a) *
      ((Fintype.card (MovingRegularSlot n r m)).factorial : ℝ) *
        (∏ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹) * ((∏ i, (y a i : ℕ)) : ℝ)⁻¹
    let D := p * (∏ i, (u i : ℕ)) * outside.prod
    (pivotDiagonal (fun a => X a * ∏ i, (y a i : ℕ)) v
      (fun a => (α a : ℂ) * C a *
        movingRegularTransform (movingOneGiantModuli (X a) (fun i => (y a i : ℕ)))
          (movingOneGiantFactors (X a) (fun i => (y a i : ℕ)) greg ggiant favorable) D (v a))).re ≤
      ∑ a, α a * θ a *
        ‖Csym a * primeProductTransform greg (D * X a) (∏ i, (y a i : ℕ)) (v a)‖ ^ 2 := by
  intro A X y v instX instY α C Csym θ D
  let g := fun q : ℕ => Real.exp (smoothGiantLogNormalizer Pg φ cg) / q
  have hg q : 0 ≤ g q := div_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _)
  have hα a : 0 ≤ α a :=
    mul_nonneg (smoothGiantPrior_nonneg Pg φ cg hφ0 a.1)
      (Finset.prod_nonneg (fun i _ => primeSubsetPrior_nonneg P (Q i) (y a i)))
  have hpoint a : α a ≤ g (X a) * ∏ i, primeSubsetPrior P (Q i) (y a i) := by
    apply mul_le_mul_of_nonneg_right _
      (Finset.prod_nonneg (fun i _ => primeSubsetPrior_nonneg P (Q i) (y a i)))
    change Real.exp (smoothGiantLogNormalizer Pg φ cg) * φ (Real.log (a.1 : ℕ) - cg) /
      (a.1 : ℕ) ≤ Real.exp (smoothGiantLogNormalizer Pg φ cg) / (a.1 : ℕ)
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (Real.exp_nonneg _) (hφ1 _)) (Nat.cast_nonneg _)
  have hrow (a b : A) (hx : X a = X b) (hy : y a = y b) (hv : v a = v b) : a = b :=
    Prod.ext (Subtype.ext hx) (Prod.ext hy (Subtype.ext hv))
  have hc a (ha : (α a : ℂ) * C a ≠ 0) : C a ≠ 0 := right_ne_zero_of_mul ha
  have hinjC a (ha : C a ≠ 0) : Function.Injective (y a) := by
    have hs := movingTemplateCoefficient_restored_support (fun q : P => (q : ℕ)) outside μ
      childBound pivotBound V F φ G n r m (v a) u (y a) p (X a) ha
    intro i j hij
    by_contra hne
    have hh := hs.2.2.1 (show (Sum.inr i : Unit ⊕ MovingRegularSlot n r m) ≠ .inr j from
      fun he => hne (Sum.inr.inj he))
    change (y a i : ℕ).Coprime (y a j : ℕ) at hh
    rw [hij] at hh
    exact (hP _ (y a j).property).ne_one (by simpa only [Nat.coprime_self] using hh)
  have hinj a (ha : (α a : ℂ) * C a ≠ 0) := hinjC a (hc a ha)
  have hnewinj a (ha : (α a : ℂ) * Csym a ≠ 0) : Function.Injective (y a) := by
    obtain ⟨e, he⟩ := mixedBulkSymmetrize_ne_zero n m (movingTemplateBulk n r m)
      (fun _ z _ _ => C (a.1, z, a.2.2)) 0 (y a) 0 0 (right_ne_zero_of_mul ha)
    have hi := hinjC (a.1, selectedBulkSample (movingTemplateBulk n r m) e (y a), a.2.2) he
    exact (selectedBulkSample_injective_iff (movingTemplateBulk n r m) e id (y a)).mp hi
  have hgroup (k : ℕ × ℕ × ℤ) :
      groupedCoefficient (fun a => (X a, (∏ i, (y a i : ℕ)), v a))
        (fun a => (α a : ℂ) * C a) k =
      groupedCoefficient (fun a => (X a, (∏ i, (y a i : ℕ)), v a))
        (fun a => (α a : ℂ) * Csym a) k := by
    exact (movingAmplitude_grouped_bulk_average P Pg n r m V
      (smoothGiantPrior Pg φ cg) (fun i => primeSubsetPrior P (Q i)) hν C k).symm
  have hz a (ha : (α a : ℂ) * C a ≠ 0) : v a ≠ 0 := by
    intro he
    apply hc a ha
    simpa only [C, movingTemplateCoefficient, he] using
      movingFrequencyCoefficient_zero (fun q : P => (q : ℕ)) outside μ
        childBound pivotBound V F hF φ G n
        (treeLeafMap (List.map (movingRestoreSample n r m u (y a))) n
          (movingTemplateSmall n (4 + r) m))
        (treeLeafMap (List.map (movingRestoreSample n r m u (y a))) n
          (bulkSlotLeaves n m (movingTemplateBulk n (4 + r) m))) p (X a)
  have h := movingOneGiant_harmonic_grouped_diagonal_le P hP Q X
    (fun a => hPg _ a.1.property) y v α C Csym hα g hg hrow hpoint hinj hz
    (fun a _ => ((mem_transferFrequencyRange _ _).mp a.2.2.property).trans_lt (hvg a.1))
    (fun a _ i => ((mem_transferFrequencyRange _ _).mp a.2.2.property).trans_lt (hvr (y a i)))
    (fun a b _ _ i => hsep a.1 (y b i)) hgroup hnewinj greg ggiant favorable D
  simpa only [g, θ, Nat.cast_prod] using h

end Ostmann

end OAI

end
