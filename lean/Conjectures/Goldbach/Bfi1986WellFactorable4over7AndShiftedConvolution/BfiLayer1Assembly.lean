import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiEvenSplit
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiLayer1Sw

/-!
Layer 1E (`BfiLayer1Assembly`): Complete unconditional assembly of Layer 1 (`bfi_part1_of_typeII_bound`),
reducing Part 1 of the frozen theorem (BFI 1986 well-factorable level `4/7 - ε`, UNCONDITIONAL,
ZERO GRH, arbitrary nonzero signed `a : ℤ`) to the clean Type II bilinear bound `TypeIIBilBoundBfiAt`
with `X^(1/3 - ε/40) ≤ K₁ ≤ X^(1/2)`, `‖α m‖ ≤ τ(m)^2`, `‖β k‖ ≤ τ(k)^2`, and
unconditional `HasLogSW K₁ ((Real.log X) ^ B_L) β`.
-/

namespace Bfi47

open Finset ArithmeticFunction Filter
open scoped BigOperators Classical

noncomputable section

/-- The clean odd-modulus Type II bilinear target for BFI `4/7 - ε` at log-SW exponent `B_L ≥ 1`. -/
def TypeIIBilBoundBfiAt (a : ℤ) (ε A B_L : ℝ) : Prop :=
  ∀ (b_bv : ℝ), 0 < b_bv →
    ∃ X₀ : ℝ, Real.exp 20 ≤ X₀ ∧
      ∀ (x Q : ℝ) (w : ℕ → ℝ),
        X₀ ≤ x →
        let X : ℕ := ⌊x⌋₊
        let D₀ : ℝ := x ^ ((1 : ℝ) / 2) / (Real.log x) ^ b_bv
        D₀ < Q → Q ≤ x ^ ((4 : ℝ) / 7 - ε) → IsWf Q w →
        ∀ (v : ℕ), ((2 ^ v : ℕ) : ℝ) ≤ 96 * (Real.log x) ^ (A + 5) →
        ∀ (M₁ M₂ K₁ K₂ : ℕ) (α β : ℕ → ℂ),
          1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 8 * M₁ →
          1 ≤ K₁ → K₁ ≤ K₂ → K₂ ≤ 8 * K₁ →
          (X : ℝ) ^ ((1 : ℝ) / 3 - ε / 40) ≤ (K₁ : ℝ) →
          (K₁ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) →
          (X : ℝ) ^ (1 - ε / 40) ≤ ((M₁ * K₁ : ℕ) : ℝ) →
          M₁ * K₁ ≤ X →
          (∀ m, m ∉ Finset.Icc M₁ M₂ → α m = 0) →
          (∀ m ∈ Finset.Icc M₁ M₂, ‖α m‖ ≤ (m.divisors.card : ℝ) ^ 2) →
          (∀ k, k ∉ Finset.Icc K₁ K₂ → β k = 0) →
          (∀ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ≤ (k.divisors.card : ℝ) ^ 2) →
          HasLogSW K₁ ((Real.log (X : ℝ)) ^ B_L) β →
          ‖∑ d' ∈ (Finset.Icc 1 ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊).filter
              (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs ∧ D₀ < ((2 ^ v * d' : ℕ) : ℝ)),
            (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv α β)‖ ≤
          x / (Real.log x) ^ (A + 15)

/-! ### 1. Elementary asymptotic, dyadic restriction, and convolution helpers -/

private theorem eventually_log_rpow_le_rpow_l1 (c δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, (Real.log x) ^ c ≤ x ^ δ := by
  have ho := (isLittleO_log_rpow_rpow_atTop c hδ).bound zero_lt_one
  filter_upwards [ho, eventually_ge_atTop (Real.exp 2)] with x hx hxe
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hxe
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith [Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)])
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog c),
    Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le δ), one_mul] at hx
  exact hx

private theorem nat_log_nonneg (k : ℕ) : 0 ≤ Real.log (k : ℝ) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0)

private theorem nat_log_monotone : Monotone (fun k : ℕ => Real.log (k : ℝ)) := by
  intro k₁ k₂ hle
  rcases eq_or_ne k₁ 0 with rfl | hk₁
  · simpa using nat_log_nonneg k₂
  · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk₁) (by exact_mod_cast hle)

/-- Restrict a function `f : ℕ → ℂ` to `dyadBlock U i`. -/
def dyadRestrict (U i : ℕ) (f : ℕ → ℂ) : ℕ → ℂ :=
  fun n => if n ∈ dyadBlock U i then f n else 0

private theorem dyadRestrict_eq_ite_Icc (U i : ℕ) (f : ℕ → ℂ) (n : ℕ) :
    dyadRestrict U i f n =
      if n ∈ Finset.Icc (2 ^ i) (min U (2 ^ (i + 1) - 1)) then f n else 0 := by
  unfold dyadRestrict
  have hiff : n ∈ dyadBlock U i ↔ n ∈ Finset.Icc (2 ^ i) (min U (2 ^ (i + 1) - 1)) := by
    rw [mem_dyadBlock_iff, Finset.mem_Icc, le_min_iff]
    have hpow : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
    have hpow1 : 1 ≤ 2 ^ (i + 1) := Nat.one_le_pow (i + 1) 2 (by decide)
    omega
  by_cases h : n ∈ dyadBlock U i
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]

private theorem dyadRestrict_supp_Icc (U i : ℕ) (f : ℕ → ℂ) :
    ∀ n, n ∉ Finset.Icc (2 ^ i) (2 * 2 ^ i) → dyadRestrict U i f n = 0 := by
  intro n hn
  rw [dyadRestrict_eq_ite_Icc]
  refine ite_eq_right fun h => hn ?_
  have hI := Finset.mem_Icc.mp h
  have h2 : min U (2 ^ (i + 1) - 1) ≤ 2 * 2 ^ i := by
    have : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ']
    omega
  exact Finset.mem_Icc.mpr ⟨hI.1, hI.2.trans h2⟩

private theorem dyadRestrict_zero (U i : ℕ) (f : ℕ → ℂ) : dyadRestrict U i f 0 = 0 := by
  refine dyadRestrict_supp_Icc U i f 0 ?_
  simp only [Finset.mem_Icc]; have := Nat.one_le_pow i 2 (by decide); omega

private theorem sum_dyadRestrict_eq {U : ℕ} (hU : 1 ≤ U) (f : ℕ → ℂ) {n : ℕ} (hn : n ∈ Finset.Icc 1 U) :
    ∑ i ∈ Finset.range (Nat.log 2 U + 1), dyadRestrict U i f n = f n := by
  obtain ⟨hn1, hnU⟩ := Finset.mem_Icc.mp hn
  have hi_mem : Nat.log 2 n ∈ Finset.range (Nat.log 2 U + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hnU))
  rw [Finset.sum_eq_single (Nat.log 2 n)]
  · simp [dyadRestrict, dyadBlock, hn1, hnU]
  · intro i _ hne
    unfold dyadRestrict dyadBlock
    refine ite_eq_right fun h => hne ?_
    exact (Finset.mem_filter.mp h).2.symm
  · intro hnot; exact absurd hi_mem hnot

private theorem sum_dyadRestrict_trunc_moebius {v X : ℕ} (hX : 1 ≤ X)
    (χ : DirichletCharacter ℂ (2 ^ v)) {n : ℕ} (hn : n ∈ Finset.Icc 1 X) :
    ∑ i ∈ Finset.range (Nat.log 2 (Nat.sqrt X) + 1),
      dyadRestrict (Nat.sqrt X) i
        (fun k => χ (k : ZMod (2 ^ v)) * (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k : ℂ)) n =
      χ (n : ZMod (2 ^ v)) * (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) n : ℂ) := by
  by_cases hle : n ≤ Nat.sqrt X
  · have hsqrt1 : 1 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega)
    exact sum_dyadRestrict_eq hsqrt1 _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, hle⟩)
  · have htm : Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) n = 0 := by
      change (if n ≤ Nat.sqrt X then (moebius n : ℝ) else 0) = 0
      rw [ite_eq_right hle]
    rw [htm, Complex.ofReal_zero, mul_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    unfold dyadRestrict dyadBlock
    refine ite_eq_right fun h => hle (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2

private theorem dirConv_const_mul_left (c : ℂ) (f g : ℕ → ℂ) (n : ℕ) :
    dirConv (fun k => c * f k) g n = c * dirConv f g n := by
  unfold dirConv; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

private theorem dirConv_const_mul_right (c : ℂ) (f g : ℕ → ℂ) (n : ℕ) :
    dirConv f (fun k => c * g k) n = c * dirConv f g n := by
  rw [dirConv_comm, dirConv_const_mul_left, dirConv_comm]

private theorem dirConv_congr_left {f₁ f₂ g : ℕ → ℂ} {X : ℕ}
    (h : ∀ n ∈ Finset.Icc 1 X, f₁ n = f₂ n) {n : ℕ} (hn : n ∈ Finset.Icc 1 X) :
    dirConv f₁ g n = dirConv f₂ g n := by
  unfold dirConv
  refine Finset.sum_congr rfl fun p hp => ?_
  have hmul := (Nat.mem_divisorsAntidiagonal.mp hp).1
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  have hp1_pos : 1 ≤ p.1 := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hmul; exact hn0 hmul.symm)
  have hp2_pos : 1 ≤ p.2 := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmul; exact hn0 hmul.symm)
  have hp1_le : p.1 ≤ X := (Nat.le_mul_of_pos_right p.1 hp2_pos).trans (hmul.le.trans (Finset.mem_Icc.mp hn).2)
  rw [h p.1 (Finset.mem_Icc.mpr ⟨hp1_pos, hp1_le⟩)]

private theorem dirConv_congr_right {f g₁ g₂ : ℕ → ℂ} {X : ℕ}
    (h : ∀ n ∈ Finset.Icc 1 X, g₁ n = g₂ n) {n : ℕ} (hn : n ∈ Finset.Icc 1 X) :
    dirConv f g₁ n = dirConv f g₂ n := by
  rw [dirConv_comm, dirConv_congr_left h hn, dirConv_comm]

private theorem hasLogSW_weaken {K : ℕ} {L₁ L₂ : ℝ} {β : ℕ → ℂ}
    (hL₁ : 1 ≤ L₁) (hle : L₁ ≤ L₂) (h : HasLogSW K L₂ β) : HasLogSW K L₁ β := by
  intro A B c q hAB hc1 hcL hq1 hqodd hqL χ hχ
  have hcL₂ : (c : ℝ) ≤ L₂ ^ 4 := hcL.trans (pow_le_pow_left₀ (by linarith) hle 4)
  refine (h A B c q hAB hc1 hcL₂ hq1 hqodd (hqL.trans hle) χ hχ).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by linarith) hle 4)

private theorem hasLogSW_congr {K : ℕ} {L : ℝ} {β₁ β₂ : ℕ → ℂ}
    (heq : ∀ n, β₁ n = β₂ n) (h : HasLogSW K L β₁) : HasLogSW K L β₂ := by
  intro A B c q hAB hc1 hcL hq1 hqodd hqL χ hχ
  have hsum : ∑ k ∈ (Finset.Icc A B).filter (fun k => c ∣ k), β₂ k * χ (k : ZMod q) =
      ∑ k ∈ (Finset.Icc A B).filter (fun k => c ∣ k), β₁ k * χ (k : ZMod q) :=
    Finset.sum_congr rfl fun k _ => by rw [heq k]
  rw [hsum]
  exact h A B c q hAB hc1 hcL hq1 hqodd hqL χ hχ

/-! ### 2. Commutative-monoid 4-factor splitting with support, divisor norm, and `HasLogSW` -/

private theorem subset_af_props {X : ℕ} (hX : 2 ≤ X)
    (f : Fin 4 → ℕ → ℂ) (N : Fin 4 → ℕ)
    (hN1 : ∀ j, 1 ≤ N j)
    (hf_supp : ∀ j m, m ∉ Finset.Icc (N j) (2 * N j) → f j m = 0)
    (hf_norm : ∀ j m, ‖f j m‖ ≤ (if j = 0 then 1 + Real.log (X : ℝ) else 1))
    (T : Finset (Fin 4)) (hTne : T.Nonempty) (hTcard : T.card ≤ 3) :
    let hf0 : ∀ j, f j 0 = 0 := fun j => hf_supp j 0 (by simp [Finset.mem_Icc]; have := hN1 j; omega)
    let F : Fin 4 → ArithmeticFunction ℂ := fun j => ⟨f j, hf0 j⟩
    (∀ m, m ∉ Finset.Icc (∏ j ∈ T, N j) (2 ^ T.card * ∏ j ∈ T, N j) →
      (∏ j ∈ T, F j : ArithmeticFunction ℂ) m = 0) ∧
    (∀ m, ‖(∏ j ∈ T, F j : ArithmeticFunction ℂ) m‖ ≤ (1 + Real.log (X : ℝ)) * (m.divisors.card : ℝ) ^ 2) := by
  intro hf0 F
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have h1log : 1 ≤ 1 + Real.log (X : ℝ) := by linarith
  have hmul_eq : ∀ (A B : ArithmeticFunction ℂ) (n : ℕ), (A * B) n = dirConv A B n :=
    fun _ _ _ => ArithmeticFunction.mul_apply
  let Cw : Fin 4 → ℝ := fun j => if j = 0 then 1 + Real.log (X : ℝ) else 1
  have hCw_nn : ∀ j, 0 ≤ Cw j := fun j => by dsimp only [Cw]; split_ifs <;> linarith
  have hCw_le : ∀ j, Cw j ≤ 1 + Real.log (X : ℝ) := fun j => by dsimp only [Cw]; split_ifs <;> linarith
  have h2_supp : ∀ a b : Fin 4, ∀ m,
      m ∉ Finset.Icc (N a * N b) (4 * (N a * N b)) → dirConv (f a) (f b) m = 0 := by
    intro a b m hm
    refine dirConv_supp_mul (hf_supp a) (hf_supp b) m fun h => hm ?_
    have hI := Finset.mem_Icc.mp h
    exact Finset.mem_Icc.mpr ⟨hI.1, by linarith [show 2 * N a * (2 * N b) = 4 * (N a * N b) by ring]⟩
  have h2_norm_raw : ∀ a b : Fin 4, ∀ m,
      ‖dirConv (f a) (f b) m‖ ≤ (Cw a * Cw b) * (m.divisors.card : ℝ) ^ 1 := by
    intro a b m
    exact norm_dirConv_le_mul_divisors (Cf := Cw a) (Cg := Cw b) (pf := 0) (pg := 0)
      (hCw_nn a) (hCw_nn b) (fun k => by simpa [Cw] using hf_norm a k) (fun k => by simpa [Cw] using hf_norm b k) m
  have hcase : T.card = 1 ∨ T.card = 2 ∨ T.card = 3 := by
    have := Finset.card_pos.mpr hTne; omega
  rcases hcase with hc1 | hc2 | hc3
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
    simp only [Finset.prod_singleton, Finset.card_singleton, pow_one]
    refine ⟨hf_supp a, fun m => ?_⟩
    by_cases hm0 : m = 0
    · subst hm0; change ‖f a 0‖ ≤ _; rw [hf0 a, norm_zero]; positivity
    · have ht1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm0⟩
      exact ((hf_norm a m).trans (hCw_le a)).trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht1))
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc2
    have hcard2 : ({a, b} : Finset (Fin 4)).card = 2 := Finset.card_pair hab
    have hprodF : ∏ j ∈ ({a, b} : Finset (Fin 4)), F j = F a * F b := Finset.prod_pair hab
    have hprodN : ∏ j ∈ ({a, b} : Finset (Fin 4)), N j = N a * N b := Finset.prod_pair hab
    rw [hcard2, hprodF, hprodN]
    have hprod_le : Cw a * Cw b ≤ 1 + Real.log (X : ℝ) := by
      dsimp only [Cw]
      by_cases ha0 : a = 0
      · have hb0 : b ≠ 0 := fun h => hab (ha0.trans h.symm)
        rw [ite_eq_left ha0, ite_eq_right hb0, mul_one]
      · rw [ite_eq_right ha0, one_mul]; split_ifs <;> linarith
    refine ⟨fun m hm => ?_, fun m => ?_⟩
    · rw [hmul_eq]; exact h2_supp a b m (by simpa [show (2 : ℕ) ^ 2 = 4 by decide] using hm)
    · rw [hmul_eq]
      have h1 := h2_norm_raw a b m
      by_cases hm0 : m = 0
      · subst hm0; simp [dirConv]
      · have ht1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm0⟩
        have ht12 : (m.divisors.card : ℝ) ^ 1 ≤ (m.divisors.card : ℝ) ^ 2 := pow_le_pow_right₀ ht1 (by decide)
        exact h1.trans (mul_le_mul hprod_le ht12 (by positivity) (by linarith))
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hc3
    have hnot_ab : a ∉ ({b, c} : Finset (Fin 4)) := by simp [hab, hac]
    have hcard3 : ({a, b, c} : Finset (Fin 4)).card = 3 := by
      rw [Finset.card_insert_of_notMem hnot_ab, Finset.card_pair hbc]
    have hprodF : ∏ j ∈ ({a, b, c} : Finset (Fin 4)), F j = F a * (F b * F c) := by
      rw [Finset.prod_insert hnot_ab, Finset.prod_pair hbc]
    have hprodN : ∏ j ∈ ({a, b, c} : Finset (Fin 4)), N j = N a * (N b * N c) := by
      rw [Finset.prod_insert hnot_ab, Finset.prod_pair hbc]
    rw [hcard3, hprodF, hprodN]
    have hprod_le : Cw a * (Cw b * Cw c) ≤ 1 + Real.log (X : ℝ) := by
      dsimp only [Cw]
      by_cases ha0 : a = 0
      · have hb0 : b ≠ 0 := fun h => hab (ha0.trans h.symm)
        have hc0 : c ≠ 0 := fun h => hac (ha0.trans h.symm)
        rw [ite_eq_left ha0, ite_eq_right hb0, ite_eq_right hc0]; ring_nf; linarith
      · rw [ite_eq_right ha0, one_mul]
        by_cases hb0 : b = 0
        · have hc0 : c ≠ 0 := fun h => hbc (hb0.trans h.symm)
          rw [ite_eq_left hb0, ite_eq_right hc0, mul_one]
        · rw [ite_eq_right hb0, one_mul]; split_ifs <;> linarith
    refine ⟨fun m hm => ?_, fun m => ?_⟩
    · rw [hmul_eq]
      have hbc_eq : ∀ u, ((F b * F c : ArithmeticFunction ℂ) : ℕ → ℂ) u = dirConv (f b) (f c) u :=
        fun u => hmul_eq (F b) (F c) u
      have hconv_eq : dirConv (F a : ℕ → ℂ) ((F b * F c : ArithmeticFunction ℂ) : ℕ → ℂ) m =
          dirConv (f a) (dirConv (f b) (f c)) m := by
        unfold dirConv; exact Finset.sum_congr rfl fun p _ => by rw [hbc_eq]; rfl
      rw [hconv_eq]
      refine dirConv_supp_mul (hf_supp a) (h2_supp b c) m fun h => hm ?_
      have hI := Finset.mem_Icc.mp h
      exact Finset.mem_Icc.mpr ⟨hI.1, by linarith [show 2 * N a * (4 * (N b * N c)) = 2 ^ 3 * (N a * (N b * N c)) by ring]⟩
    · rw [hmul_eq]
      have hbc_eq : ∀ u, ((F b * F c : ArithmeticFunction ℂ) : ℕ → ℂ) u = dirConv (f b) (f c) u :=
        fun u => hmul_eq (F b) (F c) u
      have hconv_eq : dirConv (F a : ℕ → ℂ) ((F b * F c : ArithmeticFunction ℂ) : ℕ → ℂ) m =
          dirConv (f a) (dirConv (f b) (f c)) m := by
        unfold dirConv; exact Finset.sum_congr rfl fun p _ => by rw [hbc_eq]; rfl
      rw [hconv_eq]
      have h3 := norm_dirConv_le_mul_divisors (Cf := Cw a) (Cg := Cw b * Cw c) (pf := 0) (pg := 1)
        (hCw_nn a) (mul_nonneg (hCw_nn b) (hCw_nn c))
        (fun u => by simpa [Cw] using hf_norm a u) (h2_norm_raw b c) m
      exact h3.trans (mul_le_mul_of_nonneg_right hprod_le (by positivity))

private theorem four_factor_split_spec {X : ℕ} {L L_in : ℝ}
    (hX : 2 ≤ X) (hL1 : 1 ≤ L) (hLLin : L ≤ L_in)
    (hdom_lift : 512 * (1 + Real.log (X : ℝ)) ^ 5 * L ^ 16 ≤ L_in ^ 4)
    (f : Fin 4 → ℕ → ℂ) (N : Fin 4 → ℕ)
    (hN1 : ∀ j, 1 ≤ N j) (hNX : ∀ j, N j ≤ X)
    (hf_supp : ∀ j m, m ∉ Finset.Icc (N j) (2 * N j) → f j m = 0)
    (hf_norm : ∀ j m, ‖f j m‖ ≤ (if j = 0 then 1 + Real.log (X : ℝ) else 1))
    (hf_sw : ∀ j, (X : ℝ) ^ ((1 : ℝ) / 10) ≤ (N j : ℝ) → HasLogSW (N j) L_in (f j))
    (S : Finset (Fin 4)) (hSne : S.Nonempty) (hScard : S.card ≤ 3)
    (hbig : ∃ j ∈ S, (X : ℝ) ^ ((1 : ℝ) / 10) ≤ (N j : ℝ)) :
    let K₁ : ℕ := ∏ j ∈ S, N j
    let M₁ : ℕ := ∏ j ∈ Sᶜ, N j
    ∃ α_raw β_raw : ℕ → ℂ,
      (∀ n, dirConv (dirConv (f 0) (f 1)) (dirConv (f 2) (f 3)) n = dirConv α_raw β_raw n) ∧
      (∀ m, m ∉ Finset.Icc M₁ (8 * M₁) → α_raw m = 0) ∧
      (∀ m, ‖α_raw m‖ ≤ (1 + Real.log (X : ℝ)) * (m.divisors.card : ℝ) ^ 2) ∧
      (∀ k, k ∉ Finset.Icc K₁ (8 * K₁) → β_raw k = 0) ∧
      (∀ k, ‖β_raw k‖ ≤ (1 + Real.log (X : ℝ)) * (k.divisors.card : ℝ) ^ 2) ∧
      HasLogSW K₁ L β_raw := by
  intro K₁ M₁
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hf0 : ∀ j, f j 0 = 0 := fun j => hf_supp j 0 (by simp [Finset.mem_Icc]; have := hN1 j; omega)
  let F : Fin 4 → ArithmeticFunction ℂ := fun j => ⟨f j, hf0 j⟩
  have hmul_eq : ∀ (A B : ArithmeticFunction ℂ) (n : ℕ), (A * B) n = dirConv A B n :=
    fun _ _ _ => ArithmeticFunction.mul_apply
  let A_af : ArithmeticFunction ℂ := ∏ j ∈ Sᶜ, F j
  let B_af : ArithmeticFunction ℂ := ∏ j ∈ S, F j
  have hSc_card : Sᶜ.card ≤ 3 := by
    have hc := Finset.card_compl S
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
    simp only [Fintype.card_fin] at hc; omega
  have hSc_ne : Sᶜ.Nonempty := Finset.card_pos.mp (by
    have hc := Finset.card_compl S; simp only [Fintype.card_fin] at hc; omega)
  have hA_pr := subset_af_props hX f N hN1 hf_supp hf_norm Sᶜ hSc_ne hSc_card
  have hB_pr := subset_af_props hX f N hN1 hf_supp hf_norm S hSne hScard
  refine ⟨A_af, B_af, ?_, ?_, hA_pr.2, ?_, hB_pr.2, ?_⟩
  · intro n
    have hprod_all : (F 0 * F 1) * (F 2 * F 3) = ∏ j : Fin 4, F j := by
      simp [Fin.prod_univ_four, mul_assoc]
    have hsplit : ∏ j : Fin 4, F j = A_af * B_af := by
      dsimp only [A_af, B_af]; exact (Finset.prod_compl_mul_prod S F).symm
    have heval := congrArg (fun (G : ArithmeticFunction ℂ) => G n) (hprod_all.trans hsplit)
    rw [hmul_eq, hmul_eq] at heval
    have h01 : ∀ u, ((F 0 * F 1 : ArithmeticFunction ℂ) : ℕ → ℂ) u = dirConv (f 0) (f 1) u :=
      fun u => hmul_eq (F 0) (F 1) u
    have h23 : ∀ u, ((F 2 * F 3 : ArithmeticFunction ℂ) : ℕ → ℂ) u = dirConv (f 2) (f 3) u :=
      fun u => hmul_eq (F 2) (F 3) u
    have hlhs : dirConv ((F 0 * F 1 : ArithmeticFunction ℂ) : ℕ → ℂ) ((F 2 * F 3 : ArithmeticFunction ℂ) : ℕ → ℂ) n =
        dirConv (dirConv (f 0) (f 1)) (dirConv (f 2) (f 3)) n := by
      unfold dirConv; exact Finset.sum_congr rfl fun p _ => by rw [h01, h23]; rfl
    rw [← hlhs]; exact heval
  · intro m hm
    refine hA_pr.1 m fun h => hm ?_
    have hI := Finset.mem_Icc.mp h
    have hpow : 2 ^ Sᶜ.card ≤ 8 := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hSc_card).trans (by decide)
    exact Finset.mem_Icc.mpr ⟨hI.1, hI.2.trans (Nat.mul_le_mul_right M₁ hpow)⟩
  · intro k hk
    refine hB_pr.1 k fun h => hk ?_
    have hI := Finset.mem_Icc.mp h
    have hpow : 2 ^ S.card ≤ 8 := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hScard).trans (by decide)
    exact Finset.mem_Icc.mpr ⟨hI.1, hI.2.trans (Nat.mul_le_mul_right K₁ hpow)⟩
  · obtain ⟨jstar, hjstar_mem, hjstar_big⟩ := hbig
    have hsw_star : HasLogSW (N jstar) L_in (f jstar) := hf_sw jstar hjstar_big
    let R := S.erase jstar
    have hR_card : R.card ≤ 2 := by rw [Finset.card_erase_of_mem hjstar_mem]; omega
    by_cases hR_empty : R = ∅
    · have hS_eq : S = {jstar} := by
        ext j; constructor
        · intro hj
          by_contra hne
          have : j ∈ R := Finset.mem_erase.mpr ⟨by simpa using hne, hj⟩
          rw [hR_empty] at this; exact Finset.notMem_empty j this
        · intro hj; rwa [Finset.mem_singleton.mp hj]
      have hK_eq : K₁ = N jstar := by dsimp only [K₁]; rw [hS_eq, Finset.prod_singleton]
      have hB_eq : ∀ n, (B_af : ℕ → ℂ) n = f jstar n := by
        intro n; dsimp only [B_af]; rw [hS_eq, Finset.prod_singleton]; rfl
      rw [hK_eq]
      exact hasLogSW_congr (fun n => (hB_eq n).symm) (hasLogSW_weaken hL1 hLLin hsw_star)
    · have hR_ne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hR_empty
      have hR_pr := subset_af_props hX f N hN1 hf_supp hf_norm R hR_ne (by omega)
      have hB_factor : ∀ n, (B_af : ℕ → ℂ) n = dirConv (∏ j ∈ R, F j : ArithmeticFunction ℂ) (f jstar) n := by
        intro n
        have h1 : B_af = (∏ j ∈ R, F j) * F jstar := by
          dsimp only [B_af, R]; rw [mul_comm]; exact (Finset.mul_prod_erase S F hjstar_mem).symm
        rw [h1, hmul_eq]; rfl
      refine hasLogSW_congr (fun n => (hB_factor n).symm) ?_
      let NR : ℕ := ∏ j ∈ R, N j
      let F_len : ℕ := 2 ^ R.card * NR
      have hNR1 : 1 ≤ NR := Finset.one_le_prod' fun j _ => hN1 j
      have hF1 : 1 ≤ F_len := Nat.mul_pos (Nat.pow_pos (by decide)) hNR1
      have hK_eq : K₁ = NR * N jstar := by
        dsimp only [K₁, NR, R]; rw [mul_comm]; exact (Finset.mul_prod_erase S N hjstar_mem).symm
      have hNR_le : NR ≤ X ^ 2 := by
        have h1 : NR ≤ ∏ _j ∈ R, X := Finset.prod_le_prod' fun j _ => hNX j
        rw [Finset.prod_const] at h1
        exact h1.trans (Nat.pow_le_pow_right (by omega) hR_card)
      have hF_le : F_len ≤ 4 * X ^ 2 := by
        dsimp only [F_len]
        have hp4 : 2 ^ R.card ≤ 4 := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hR_card).trans (by decide)
        exact Nat.mul_le_mul hp4 hNR_le
      have hlogF : 1 + Real.log (F_len : ℝ) ≤ 3 * (1 + Real.log (X : ℝ)) := by
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        have h1 : Real.log (F_len : ℝ) ≤ Real.log ((4 * X ^ 2 : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast hF1) (by exact_mod_cast hF_le)
        have h2 : Real.log ((4 * X ^ 2 : ℕ) : ℝ) = 2 * Real.log 2 + 2 * Real.log (X : ℝ) := by
          have heq : ((4 * X ^ 2 : ℕ) : ℝ) = (2 : ℝ) ^ 2 * (X : ℝ) ^ 2 := by push_cast; ring
          rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
          push_cast; ring
        linarith
      have hdom : (1 + Real.log (X : ℝ)) * (1 + Real.log (F_len : ℝ)) ^ 4 * L ^ 16 *
            ((F_len : ℝ) * (N jstar : ℝ)) ≤ (K₁ : ℝ) * L_in ^ 4 := by
        have hlogF_nn : 0 ≤ 1 + Real.log (F_len : ℝ) := by
          have := Real.log_nonneg (by exact_mod_cast hF1 : (1 : ℝ) ≤ (F_len : ℝ)); linarith
        have hlog4 : (1 + Real.log (F_len : ℝ)) ^ 4 ≤ 81 * (1 + Real.log (X : ℝ)) ^ 4 := by
          have := pow_le_pow_left₀ hlogF_nn hlogF 4
          linarith [show (3 * (1 + Real.log (X : ℝ))) ^ 4 = 81 * (1 + Real.log (X : ℝ)) ^ 4 by ring]
        have hFH : (F_len : ℝ) * (N jstar : ℝ) ≤ 4 * (K₁ : ℝ) := by
          have hp4 : 2 ^ R.card ≤ 4 := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hR_card).trans (by decide)
          have hnat : F_len * N jstar ≤ 4 * K₁ := by
            dsimp only [F_len]; rw [hK_eq, mul_assoc]; exact Nat.mul_le_mul_right _ hp4
          exact_mod_cast hnat
        calc (1 + Real.log (X : ℝ)) * (1 + Real.log (F_len : ℝ)) ^ 4 * L ^ 16 * ((F_len : ℝ) * (N jstar : ℝ))
            ≤ (1 + Real.log (X : ℝ)) * (81 * (1 + Real.log (X : ℝ)) ^ 4) * L ^ 16 * (4 * (K₁ : ℝ)) := by gcongr
          _ = (K₁ : ℝ) * (324 * (1 + Real.log (X : ℝ)) ^ 5 * L ^ 16) := by ring
          _ ≤ (K₁ : ℝ) * (512 * (1 + Real.log (X : ℝ)) ^ 5 * L ^ 16) := by gcongr; norm_num
          _ ≤ (K₁ : ℝ) * L_in ^ 4 := mul_le_mul_of_nonneg_left hdom_lift (Nat.cast_nonneg K₁)
      exact hasLogSW_dirConv_lift hF1 hL1 hLLin (by linarith) hdom
        (fun m hm => hR_pr.1 m fun h => hm (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp h).1; omega, (Finset.mem_Icc.mp h).2⟩))
        (fun m _ => hR_pr.2 m) hsw_star

/-! ### 3. Modular 2-variable and 4-variable Heath–Brown box bounds -/

set_option maxHeartbeats 800000 in
private theorem hb2_two_var_bound {a : ℤ} {v X Qv : ℕ} {ε' L L_in E_err E_tii : ℝ}
    (hX4 : 4 ≤ X) (hQvX : Qv ≤ X) (hε' : 0 < ε') (hε'_le : ε' ≤ 1 / 100)
    (hQv_pow : (Qv : ℝ) ≤ (X : ℝ) ^ ((4 : ℝ) / 7 - ε' / 2))
    (hL1 : 1 ≤ L) (hLLin : L ≤ L_in) (hE_err : 0 ≤ E_err) (hE_tii : 0 ≤ E_tii)
    (S_d : Finset ℕ) (w : ℕ → ℝ) (lam_eff : ℕ → ℝ) (χ : DirichletCharacter ℂ (2 ^ v))
    (hSd_odd : ∀ F : ℕ → ℂ,
      ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' F =
      ∑ d' ∈ (Finset.Icc 1 Qv).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs),
        (lam_eff d' : ℂ) * centeredErrZ a X d' F)
    (hCallSmall : ∀ (Y_raw : ℕ) (F : ℕ → ℂ),
      (Y_raw : ℝ) ≤ 64 * (X : ℝ) ^ (1 - (ε' / 2) / 40) →
      (∀ n, Y_raw < n → F n = 0) →
      (∀ n, ‖F n‖ ≤ (n.divisors.card : ℝ) ^ 5 * (1 + Real.log (X : ℝ))) →
      ‖∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' F‖ ≤ E_err)
    (hCallTypeI : ∀ (M K₁ K₂ : ℕ) (α : ℕ → ℂ) (wt : ℕ → ℝ),
      M ≤ X → 1 ≤ K₁ → K₂ ≤ X →
      (M : ℝ) ≤ 64 * (X : ℝ) ^ ((3 : ℝ) / 7 + (ε' / 2) / 4) →
      (∀ m, m ∉ Finset.Icc 1 M → α m = 0) →
      (∀ m, ‖α m‖ ≤ (m.divisors.card : ℝ) ^ 5 * (1 + Real.log (X : ℝ))) →
      (∀ k, 0 ≤ wt k) → Monotone wt → wt K₂ ≤ 1 + Real.log (X : ℝ) →
      ‖∑ d' ∈ (Finset.Icc 1 Qv).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs),
        (lam_eff d' : ℂ) * centeredErrZ a X d'
          (dirConv α (fun k => if k ∈ Finset.Icc K₁ K₂ then χ (k : ZMod (2 ^ v)) * (wt k : ℂ) else 0))‖ ≤ E_err)
    (hCallTII : ∀ (M₁ K₁ : ℕ) (α_raw β_raw : ℕ → ℂ),
      1 ≤ M₁ → 1 ≤ K₁ →
      (X : ℝ) ^ ((1 : ℝ) / 3 - ε' / 40) ≤ (K₁ : ℝ) →
      (K₁ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) →
      (X : ℝ) ^ (1 - ε' / 40) ≤ ((M₁ * K₁ : ℕ) : ℝ) →
      M₁ * K₁ ≤ X →
      (∀ m, m ∉ Finset.Icc M₁ (8 * M₁) → α_raw m = 0) →
      (∀ m, ‖α_raw m‖ ≤ (1 + Real.log (X : ℝ)) * (m.divisors.card : ℝ) ^ 2) →
      (∀ k, k ∉ Finset.Icc K₁ (8 * K₁) → β_raw k = 0) →
      (∀ k, ‖β_raw k‖ ≤ (1 + Real.log (X : ℝ)) * (k.divisors.card : ℝ) ^ 2) →
      HasLogSW K₁ L β_raw →
      ‖∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv α_raw β_raw)‖ ≤ E_tii)
    (hSW_mu : ∀ i : ℕ, 2 ^ i ≤ Nat.sqrt X → (X : ℝ) ^ ((1 : ℝ) / 10) ≤ ((2 ^ i : ℕ) : ℝ) →
      HasLogSW (2 ^ i) L_in (dyadRestrict (Nat.sqrt X) i
        (fun k => χ (k : ZMod (2 ^ v)) * (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k : ℂ)))) :
    let fLog : ℕ → ℂ := fun k => χ (k : ZMod (2 ^ v)) * (Real.log (k : ℝ) : ℂ)
    let fMu : ℕ → ℂ := fun k => χ (k : ZMod (2 ^ v)) *
      (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k : ℂ)
    ‖∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv fLog fMu)‖ ≤
      ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * (E_err + E_tii) := by
  intro fLog fMu
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  let LX : ℕ := Nat.log 2 X + 1
  let LS : ℕ := Nat.log 2 (Nat.sqrt X) + 1
  have hLS_le : LS ≤ LX := Nat.succ_le_succ (Nat.log_mono_right (Nat.sqrt_le_self X))
  have hnorm_fLog : ∀ i n, ‖dyadRestrict X i fLog n‖ ≤ 1 + Real.log (X : ℝ) := by
    intro i n; unfold dyadRestrict; split_ifs with h
    · dsimp only [fLog]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hI := mem_dyadBlock_iff.mp h
      have hnn := nat_log_nonneg n; rw [abs_of_nonneg hnn]
      refine (mul_le_of_le_one_left hnn (χ.norm_le_one _)).trans ?_
      have := Real.log_le_log (by exact_mod_cast (by have := hI.1; omega : 0 < n) : (0 : ℝ) < (n : ℝ))
        (by exact_mod_cast hI.2.1 : (n : ℝ) ≤ (X : ℝ)); linarith
    · rw [norm_zero]; linarith
  have hnorm_fMu : ∀ i n, ‖dyadRestrict (Nat.sqrt X) i fMu n‖ ≤ 1 := by
    intro i n; unfold dyadRestrict; split_ifs
    · dsimp only [fMu]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have htm : |Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) n| ≤ 1 := by
        change |if n ≤ Nat.sqrt X then (moebius n : ℝ) else 0| ≤ 1
        split_ifs
        · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
        · simp
      exact (mul_le_of_le_one_left (abs_nonneg _) (χ.norm_le_one _)).trans htm
    · rw [norm_zero]; exact zero_le_one
  have hexp2 : ∀ n ∈ Finset.Icc 1 X,
      dirConv fLog fMu n =
      ∑ p ∈ Finset.range LX ×ˢ Finset.range LS,
        dirConv (dyadRestrict X p.1 fLog) (dyadRestrict (Nat.sqrt X) p.2 fMu) n := by
    intro n hn
    rw [dirConv_congr_left (fun k hk => (sum_dyadRestrict_eq (by omega) fLog hk).symm) hn,
      dirConv_congr_right (fun k hk => (sum_dyadRestrict_trunc_moebius (by omega) χ hk).symm) hn,
      dirConv_sum_left]
    simp_rw [dirConv_sum_right]; rw [Finset.sum_product]
  have hswap2 :
      ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv fLog fMu) =
      ∑ p ∈ Finset.range LX ×ˢ Finset.range LS,
        ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) *
          centeredErrZ a X d' (dirConv (dyadRestrict X p.1 fLog) (dyadRestrict (Nat.sqrt X) p.2 fMu)) := by
    have hpt : ∀ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv fLog fMu) =
        ∑ p ∈ Finset.range LX ×ˢ Finset.range LS, (w (2 ^ v * d') : ℂ) *
          centeredErrZ a X d' (dirConv (dyadRestrict X p.1 fLog) (dyadRestrict (Nat.sqrt X) p.2 fMu)) := by
      intro d' _; rw [centeredErrZ_congr hexp2, centeredErrZ_sum, Finset.mul_sum]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  rw [hswap2]
  have hbox2 : ∀ p ∈ Finset.range LX ×ˢ Finset.range LS,
      ‖∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) *
        centeredErrZ a X d' (dirConv (dyadRestrict X p.1 fLog) (dyadRestrict (Nat.sqrt X) p.2 fMu))‖ ≤
      E_err + E_tii := by
    intro p hp
    have hsq1 : Nat.sqrt X ≠ 0 := by have := Nat.le_sqrt.mpr (by omega : 1 * 1 ≤ X); omega
    have hp2_le : 2 ^ p.2 ≤ Nat.sqrt X :=
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by have := Finset.mem_range.mp (Finset.mem_product.mp hp).2; dsimp only [LS] at this; omega)).trans
        (Nat.pow_log_le_self 2 hsq1)
    let N₀ := 2 ^ p.1
    let N₁ := 2 ^ p.2
    have hN₀1 : 1 ≤ N₀ := Nat.one_le_pow p.1 2 (by decide)
    have hN₁1 : 1 ≤ N₁ := Nat.one_le_pow p.2 2 (by decide)
    let g₀ := dyadRestrict X p.1 fLog
    let g₁ := dyadRestrict (Nat.sqrt X) p.2 fMu
    by_cases hgt : X < N₀ * N₁
    · have hz : ∀ n ∈ Finset.Icc 1 X, dirConv g₀ g₁ n = 0 := fun n hn =>
        dirConv_supp_mul (dyadRestrict_supp_Icc X p.1 fLog) (dyadRestrict_supp_Icc (Nat.sqrt X) p.2 fMu) n
          (by
            intro hmem; have hI := Finset.mem_Icc.mp hmem
            have hle := (Finset.mem_Icc.mp hn).2; dsimp only [N₀, N₁] at hgt; omega)
      have hsum0 : ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv g₀ g₁) = 0 :=
        Finset.sum_eq_zero fun d' _ => by rw [centeredErrZ_congr hz]; unfold centeredErrZ; simp
      rw [hsum0, norm_zero]; positivity
    · push Not at hgt
      by_cases hsm : ((N₀ * N₁ : ℕ) : ℝ) < (X : ℝ) ^ (1 - (ε' / 2) / 40)
      · have hsupp_Y : ∀ n, 4 * (N₀ * N₁) < n → dirConv g₀ g₁ n = 0 := fun n hn =>
          dirConv_supp_mul (dyadRestrict_supp_Icc X p.1 fLog) (dyadRestrict_supp_Icc (Nat.sqrt X) p.2 fMu) n
            (by
              intro hmem; have hI := Finset.mem_Icc.mp hmem
              dsimp only [N₀, N₁] at hn
              have h4 : 2 * 2 ^ p.1 * (2 * 2 ^ p.2) = 4 * (2 ^ p.1 * 2 ^ p.2) := by ring
              omega)
        have hnorm5 : ∀ n, ‖dirConv g₀ g₁ n‖ ≤ (n.divisors.card : ℝ) ^ 5 * (1 + Real.log (X : ℝ)) := by
          intro n
          have h1 := norm_dirConv_le_mul_divisors (Cf := 1 + Real.log (X : ℝ)) (Cg := 1) (pf := 0) (pg := 0)
            (by linarith) zero_le_one (fun k => by simpa using hnorm_fLog p.1 k)
            (fun k => by simpa using hnorm_fMu p.2 k) n
          by_cases hn0 : n = 0
          · subst hn0; simp [dirConv]
          · have ht1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
              exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn0⟩
            have ht15 : (n.divisors.card : ℝ) ^ 1 ≤ (n.divisors.card : ℝ) ^ 5 := pow_le_pow_right₀ ht1 (by decide)
            calc ‖dirConv g₀ g₁ n‖ ≤ (1 + Real.log (X : ℝ)) * (n.divisors.card : ℝ) ^ 1 := by simpa using h1
              _ ≤ (1 + Real.log (X : ℝ)) * (n.divisors.card : ℝ) ^ 5 := by gcongr
              _ = (n.divisors.card : ℝ) ^ 5 * (1 + Real.log (X : ℝ)) := mul_comm _ _
        have hYpow : ((4 * (N₀ * N₁) : ℕ) : ℝ) ≤ 64 * (X : ℝ) ^ (1 - (ε' / 2) / 40) := by
          have h4eq : ((4 * (N₀ * N₁) : ℕ) : ℝ) = 4 * ((N₀ * N₁ : ℕ) : ℝ) := by push_cast; ring
          rw [h4eq]; linarith [show (0 : ℝ) ≤ (X : ℝ) ^ (1 - (ε' / 2) / 40) by positivity]
        exact (hCallSmall (4 * (N₀ * N₁)) (dirConv g₀ g₁) hYpow hsupp_Y hnorm5).trans (by linarith)
      · push Not at hsm
        by_cases hI : ((2 * N₁ : ℕ) : ℝ) ≤ 64 * (X : ℝ) ^ ((3 : ℝ) / 7 + (ε' / 2) / 4)
        · have hcomm : ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv g₀ g₁) =
              ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv g₁ g₀) :=
            Finset.sum_congr rfl fun d' _ =>
              congrArg ((w (2 ^ v * d') : ℂ) * ·) (centeredErrZ_congr fun n _ => dirConv_comm g₀ g₁ n)
          rw [hcomm, hSd_odd]
          let M_I := min X (2 * N₁)
          let K₁_I := 2 ^ p.1
          let K₂_I := min X (2 ^ (p.1 + 1) - 1)
          have hsum_eq : ∑ d' ∈ (Finset.Icc 1 Qv).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs),
                (lam_eff d' : ℂ) * centeredErrZ a X d' (dirConv g₁ g₀) =
              ∑ d' ∈ (Finset.Icc 1 Qv).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs),
                (lam_eff d' : ℂ) * centeredErrZ a X d'
                  (dirConv g₁ (fun k => if k ∈ Finset.Icc K₁_I K₂_I then χ (k : ZMod (2 ^ v)) * (Real.log (k : ℝ) : ℂ) else 0)) :=
            Finset.sum_congr rfl fun d' _ =>
              congrArg ((lam_eff d' : ℂ) * ·)
                (centeredErrZ_congr fun n hn => dirConv_congr_right (fun k _ => dyadRestrict_eq_ite_Icc X p.1 fLog k) hn)
          rw [hsum_eq]
          have hM_supp : ∀ m, m ∉ Finset.Icc 1 M_I → g₁ m = 0 := by
            intro m hm
            refine dyadRestrict_supp_Icc (Nat.sqrt X) p.2 fMu m fun h => hm ?_
            have hI' := Finset.mem_Icc.mp h
            have hsq2 : 2 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega)
            have hm_leX : m ≤ X := hI'.2.trans ((Nat.mul_le_mul_left 2 hp2_le).trans
              ((Nat.mul_le_mul_right (Nat.sqrt X) hsq2).trans (Nat.sqrt_le X)))
            exact Finset.mem_Icc.mpr ⟨by omega, le_min hm_leX hI'.2⟩
          have hM_norm : ∀ m, ‖g₁ m‖ ≤ (m.divisors.card : ℝ) ^ 5 * (1 + Real.log (X : ℝ)) := by
            intro m
            by_cases hm0 : m = 0
            · subst hm0; dsimp only [g₀, g₁]; rw [dyadRestrict_zero, norm_zero]; positivity
            · have ht1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
                exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm0⟩
              exact (hnorm_fMu p.2 m).trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht1) (by linarith))
          have hwK₂ : Real.log (K₂_I : ℝ) ≤ 1 + Real.log (X : ℝ) := by
            have h1 : 0 < K₂_I := by
              have hp1 : 1 ≤ 2 ^ (p.1 + 1) := Nat.one_le_pow (p.1 + 1) 2 (by decide)
              dsimp only [K₂_I]; omega
            have := Real.log_le_log (by exact_mod_cast h1)
              (by exact_mod_cast min_le_left X (2 ^ (p.1 + 1) - 1) : (K₂_I : ℝ) ≤ (X : ℝ))
            linarith
          exact (hCallTypeI M_I K₁_I K₂_I g₁ (fun k => Real.log (k : ℝ)) (min_le_left _ _) hN₀1 (min_le_left _ _)
            ((by exact_mod_cast min_le_right X (2 * N₁) : (M_I : ℝ) ≤ ((2 * N₁ : ℕ) : ℝ)).trans hI)
            hM_supp hM_norm nat_log_nonneg nat_log_monotone hwK₂).trans (by linarith)
        · push Not at hI
          have hK_lo : (X : ℝ) ^ ((1 : ℝ) / 3 - ε' / 40) ≤ (N₁ : ℝ) := by
            have h1 : (X : ℝ) ^ ((3 : ℝ) / 7 + (ε' / 2) / 4) < (N₁ : ℝ) := by
              have h2 : (2 : ℝ) * (N₁ : ℝ) > 64 * (X : ℝ) ^ ((3 : ℝ) / 7 + (ε' / 2) / 4) := by exact_mod_cast hI
              linarith [show (0 : ℝ) < (X : ℝ) ^ ((3 : ℝ) / 7 + (ε' / 2) / 4) by positivity]
            exact (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)).trans h1.le
          have hK_hi : (N₁ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [← Real.sqrt_eq_rpow]
            exact (by exact_mod_cast hp2_le : (N₁ : ℝ) ≤ (Nat.sqrt X : ℝ)).trans
              ((Real.le_sqrt (Nat.cast_nonneg _) hX_pos.le).mpr (by rw [sq]; exact_mod_cast Nat.sqrt_le X))
          have hMK_lo : (X : ℝ) ^ (1 - ε' / 40) ≤ ((N₀ * N₁ : ℕ) : ℝ) :=
            (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)).trans hsm
          have hN₁_big : (X : ℝ) ^ ((1 : ℝ) / 10) ≤ (N₁ : ℝ) :=
            (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)).trans hK_lo
          have hβsw : HasLogSW N₁ L g₁ := hasLogSW_weaken hL1 hLLin (hSW_mu p.2 hp2_le hN₁_big)
          have h1norm : ∀ m, ‖g₀ m‖ ≤ (1 + Real.log (X : ℝ)) * (m.divisors.card : ℝ) ^ 2 := by
            intro m
            by_cases hm0 : m = 0
            · subst hm0; dsimp only [g₀, g₁]; rw [dyadRestrict_zero, norm_zero]; positivity
            · have ht1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
                exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm0⟩
              exact (hnorm_fLog p.1 m).trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht1))
          have h2norm : ∀ k, ‖g₁ k‖ ≤ (1 + Real.log (X : ℝ)) * (k.divisors.card : ℝ) ^ 2 := by
            intro k
            by_cases hk0 : k = 0
            · subst hk0; dsimp only [g₁]; rw [dyadRestrict_zero, norm_zero]; positivity
            · have ht1 : (1 : ℝ) ≤ (k.divisors.card : ℝ) := by
                exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk0⟩
              exact (hnorm_fMu p.2 k).trans (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ ht1))
          exact (hCallTII N₀ N₁ g₀ g₁ hN₀1 hN₁1 hK_lo hK_hi hMK_lo hgt
            (fun m hm => dyadRestrict_supp_Icc X p.1 fLog m fun h => hm (Finset.mem_Icc.mpr
              ⟨(Finset.mem_Icc.mp h).1, by have := (Finset.mem_Icc.mp h).2; omega⟩))
            h1norm
            (fun k hk => dyadRestrict_supp_Icc (Nat.sqrt X) p.2 fMu k fun h => hk (Finset.mem_Icc.mpr
              ⟨(Finset.mem_Icc.mp h).1, by have := (Finset.mem_Icc.mp h).2; omega⟩))
            h2norm hβsw).trans (by linarith)
  calc ‖∑ p ∈ Finset.range LX ×ˢ Finset.range LS, _‖
      ≤ ∑ p ∈ Finset.range LX ×ˢ Finset.range LS, ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ Finset.range LX ×ˢ Finset.range LS, (E_err + E_tii) := Finset.sum_le_sum hbox2
    _ = ((Finset.range LX ×ˢ Finset.range LS).card : ℝ) * (E_err + E_tii) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (LX : ℝ) ^ 2 * (E_err + E_tii) := by
        have hc : ((Finset.range LX ×ˢ Finset.range LS).card : ℝ) ≤ (LX : ℝ) ^ 2 := by
          rw [Finset.card_product, Finset.card_range, Finset.card_range]
          have : LX * LS ≤ LX * LX := Nat.mul_le_mul_left LX hLS_le
          have hcast : ((LX * LS : ℕ) : ℝ) ≤ ((LX * LX : ℕ) : ℝ) := by exact_mod_cast this
          linarith [show ((LX * LX : ℕ) : ℝ) = (LX : ℝ) ^ 2 by push_cast; ring]
        exact mul_le_mul_of_nonneg_right hc (by positivity)

set_option maxHeartbeats 800000 in
private theorem hb2_four_var_bound {a : ℤ} {v X Qv : ℕ} {ε' L L_in E_err E_tii : ℝ}
    (hX4 : 4 ≤ X) (hQvX : Qv ≤ X) (hε' : 0 < ε') (hε'_le : ε' ≤ 1 / 100)
    (hL1 : 1 ≤ L) (hLLin : L ≤ L_in)
    (hdom_lift : 512 * (1 + Real.log (X : ℝ)) ^ 5 * L ^ 16 ≤ L_in ^ 4)
    (hE_err : 0 ≤ E_err) (hE_tii : 0 ≤ E_tii)
    (S_d : Finset ℕ) (w : ℕ → ℝ) (lam_eff : ℕ → ℝ) (χ : DirichletCharacter ℂ (2 ^ v))
    (hSd_odd : ∀ F : ℕ → ℂ,
      ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' F =
      ∑ d' ∈ (Finset.Icc 1 Qv).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs),
        (lam_eff d' : ℂ) * centeredErrZ a X d' F)
    (hCallSmall : ∀ (Y_raw : ℕ) (F : ℕ → ℂ),
      (Y_raw : ℝ) ≤ 64 * (X : ℝ) ^ (1 - (ε' / 2) / 40) →
      (∀ n, Y_raw < n → F n = 0) →
      (∀ n, ‖F n‖ ≤ (n.divisors.card : ℝ) ^ 5 * (1 + Real.log (X : ℝ))) →
      ‖∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' F‖ ≤ E_err)
    (hCallTypeI : ∀ (M K₁ K₂ : ℕ) (α : ℕ → ℂ) (wt : ℕ → ℝ),
      M ≤ X → 1 ≤ K₁ → K₂ ≤ X →
      (M : ℝ) ≤ 64 * (X : ℝ) ^ ((3 : ℝ) / 7 + (ε' / 2) / 4) →
      (∀ m, m ∉ Finset.Icc 1 M → α m = 0) →
      (∀ m, ‖α m‖ ≤ (m.divisors.card : ℝ) ^ 5 * (1 + Real.log (X : ℝ))) →
      (∀ k, 0 ≤ wt k) → Monotone wt → wt K₂ ≤ 1 + Real.log (X : ℝ) →
      ‖∑ d' ∈ (Finset.Icc 1 Qv).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs),
        (lam_eff d' : ℂ) * centeredErrZ a X d'
          (dirConv α (fun k => if k ∈ Finset.Icc K₁ K₂ then χ (k : ZMod (2 ^ v)) * (wt k : ℂ) else 0))‖ ≤ E_err)
    (hCallTII : ∀ (M₁ K₁ : ℕ) (α_raw β_raw : ℕ → ℂ),
      1 ≤ M₁ → 1 ≤ K₁ →
      (X : ℝ) ^ ((1 : ℝ) / 3 - ε' / 40) ≤ (K₁ : ℝ) →
      (K₁ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) →
      (X : ℝ) ^ (1 - ε' / 40) ≤ ((M₁ * K₁ : ℕ) : ℝ) →
      M₁ * K₁ ≤ X →
      (∀ m, m ∉ Finset.Icc M₁ (8 * M₁) → α_raw m = 0) →
      (∀ m, ‖α_raw m‖ ≤ (1 + Real.log (X : ℝ)) * (m.divisors.card : ℝ) ^ 2) →
      (∀ k, k ∉ Finset.Icc K₁ (8 * K₁) → β_raw k = 0) →
      (∀ k, ‖β_raw k‖ ≤ (1 + Real.log (X : ℝ)) * (k.divisors.card : ℝ) ^ 2) →
      HasLogSW K₁ L β_raw →
      ‖∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv α_raw β_raw)‖ ≤ E_tii)
    (hSW_log : ∀ i : ℕ, 2 ^ i ≤ X → (X : ℝ) ^ ((1 : ℝ) / 10) ≤ ((2 ^ i : ℕ) : ℝ) →
      HasLogSW (2 ^ i) L_in (dyadRestrict X i (fun k => χ (k : ZMod (2 ^ v)) * (Real.log (k : ℝ) : ℂ))))
    (hSW_one : ∀ i : ℕ, 2 ^ i ≤ X → (X : ℝ) ^ ((1 : ℝ) / 10) ≤ ((2 ^ i : ℕ) : ℝ) →
      HasLogSW (2 ^ i) L_in (dyadRestrict X i (fun k => χ (k : ZMod (2 ^ v)))))
    (hSW_mu : ∀ i : ℕ, 2 ^ i ≤ Nat.sqrt X → (X : ℝ) ^ ((1 : ℝ) / 10) ≤ ((2 ^ i : ℕ) : ℝ) →
      HasLogSW (2 ^ i) L_in (dyadRestrict (Nat.sqrt X) i
        (fun k => χ (k : ZMod (2 ^ v)) * (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k : ℂ)))) :
    let fLog : ℕ → ℂ := fun k => χ (k : ZMod (2 ^ v)) * (Real.log (k : ℝ) : ℂ)
    let fOne : ℕ → ℂ := fun k => χ (k : ZMod (2 ^ v))
    let fMu : ℕ → ℂ := fun k => χ (k : ZMod (2 ^ v)) *
      (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k : ℂ)
    ‖∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) *
      centeredErrZ a X d' (dirConv (dirConv fLog fMu) (dirConv fOne fMu))‖ ≤
      ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 4 * (E_err + E_tii) := by
  intro fLog fOne fMu
  let ε₂ : ℝ := ε' / 2
  have hε₂ : 0 < ε₂ := by dsimp only [ε₂]; positivity
  have hε₂_le : ε₂ ≤ 1 / 100 := by dsimp only [ε₂]; linarith
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  let LX : ℕ := Nat.log 2 X + 1
  let LS : ℕ := Nat.log 2 (Nat.sqrt X) + 1
  have hLS_le : LS ≤ LX := Nat.succ_le_succ (Nat.log_mono_right (Nat.sqrt_le_self X))
  have hnorm_fLog : ∀ i n, ‖dyadRestrict X i fLog n‖ ≤ 1 + Real.log (X : ℝ) := by
    intro i n; unfold dyadRestrict; split_ifs with h
    · dsimp only [fLog]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hI := mem_dyadBlock_iff.mp h
      have hnn := nat_log_nonneg n; rw [abs_of_nonneg hnn]
      refine (mul_le_of_le_one_left hnn (χ.norm_le_one _)).trans ?_
      have := Real.log_le_log (by exact_mod_cast (by have := hI.1; omega : 0 < n) : (0 : ℝ) < (n : ℝ))
        (by exact_mod_cast hI.2.1 : (n : ℝ) ≤ (X : ℝ)); linarith
    · rw [norm_zero]; linarith
  have hnorm_fOne : ∀ i n, ‖dyadRestrict X i fOne n‖ ≤ 1 := by
    intro i n; unfold dyadRestrict; split_ifs
    · exact χ.norm_le_one _
    · rw [norm_zero]; exact zero_le_one
  have hnorm_fMu : ∀ i n, ‖dyadRestrict (Nat.sqrt X) i fMu n‖ ≤ 1 := by
    intro i n; unfold dyadRestrict; split_ifs
    · dsimp only [fMu]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have htm : |Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) n| ≤ 1 := by
        change |if n ≤ Nat.sqrt X then (moebius n : ℝ) else 0| ≤ 1
        split_ifs
        · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
        · simp
      exact (mul_le_of_le_one_left (abs_nonneg _) (χ.norm_le_one _)).trans htm
    · rw [norm_zero]; exact zero_le_one
  let Idx4 := (Finset.range LX ×ˢ Finset.range LS) ×ˢ (Finset.range LX ×ˢ Finset.range LS)
  let boxF : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ → ℂ := fun q =>
    dirConv (dirConv (dyadRestrict X q.1.1 fLog) (dyadRestrict (Nat.sqrt X) q.1.2 fMu))
            (dirConv (dyadRestrict X q.2.1 fOne) (dyadRestrict (Nat.sqrt X) q.2.2 fMu))
  have hexp4 : ∀ n ∈ Finset.Icc 1 X,
      dirConv (dirConv fLog fMu) (dirConv fOne fMu) n = ∑ q ∈ Idx4, boxF q n := by
    intro n hn
    have hL : ∀ k ∈ Finset.Icc 1 X, dirConv fLog fMu k =
        ∑ p ∈ Finset.range LX ×ˢ Finset.range LS,
          dirConv (dyadRestrict X p.1 fLog) (dyadRestrict (Nat.sqrt X) p.2 fMu) k := by
      intro k hk
      rw [dirConv_congr_left (fun u hu => (sum_dyadRestrict_eq (by omega) fLog hu).symm) hk,
        dirConv_congr_right (fun u hu => (sum_dyadRestrict_trunc_moebius (by omega) χ hu).symm) hk,
        dirConv_sum_left]
      simp_rw [dirConv_sum_right]; rw [Finset.sum_product]
    have hR : ∀ k ∈ Finset.Icc 1 X, dirConv fOne fMu k =
        ∑ p ∈ Finset.range LX ×ˢ Finset.range LS,
          dirConv (dyadRestrict X p.1 fOne) (dyadRestrict (Nat.sqrt X) p.2 fMu) k := by
      intro k hk
      rw [dirConv_congr_left (fun u hu => (sum_dyadRestrict_eq (by omega) fOne hu).symm) hk,
        dirConv_congr_right (fun u hu => (sum_dyadRestrict_trunc_moebius (by omega) χ hu).symm) hk,
        dirConv_sum_left]
      simp_rw [dirConv_sum_right]; rw [Finset.sum_product]
    rw [dirConv_congr_left hL hn, dirConv_congr_right hR hn, dirConv_sum_left]
    simp_rw [dirConv_sum_right]
    dsimp only [Idx4, boxF]
    conv_rhs => rw [Finset.sum_product]
  have hswap4 :
      ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv (dirConv fLog fMu) (dirConv fOne fMu)) =
      ∑ q ∈ Idx4, ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (boxF q) := by
    have hpt : ∀ d' ∈ S_d,
        (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv (dirConv fLog fMu) (dirConv fOne fMu)) =
        ∑ q ∈ Idx4, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (boxF q) := by
      intro d' _; rw [centeredErrZ_congr hexp4, centeredErrZ_sum, Finset.mul_sum]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  rw [hswap4]
  have hbox4 : ∀ q ∈ Idx4,
      ‖∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (boxF q)‖ ≤ E_err + E_tii := by
    intro q hq
    have hq1 := Finset.mem_product.mp (Finset.mem_product.mp hq).1
    have hq2 := Finset.mem_product.mp (Finset.mem_product.mp hq).2
    have hsq1 : Nat.sqrt X ≠ 0 := by have := Nat.le_sqrt.mpr (by omega : 1 * 1 ≤ X); omega
    have h0X : 2 ^ q.1.1 ≤ X :=
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by have := Finset.mem_range.mp hq1.1; dsimp only [LX] at this; omega)).trans
        (Nat.pow_log_le_self 2 (by omega))
    have h1S : 2 ^ q.1.2 ≤ Nat.sqrt X :=
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by have := Finset.mem_range.mp hq1.2; dsimp only [LS] at this; omega)).trans
        (Nat.pow_log_le_self 2 hsq1)
    have h2X : 2 ^ q.2.1 ≤ X :=
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by have := Finset.mem_range.mp hq2.1; dsimp only [LX] at this; omega)).trans
        (Nat.pow_log_le_self 2 (by omega))
    have h3S : 2 ^ q.2.2 ≤ Nat.sqrt X :=
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by have := Finset.mem_range.mp hq2.2; dsimp only [LS] at this; omega)).trans
        (Nat.pow_log_le_self 2 hsq1)
    let N : Fin 4 → ℕ := ![2 ^ q.1.1, 2 ^ q.1.2, 2 ^ q.2.1, 2 ^ q.2.2]
    let f : Fin 4 → ℕ → ℂ := ![dyadRestrict X q.1.1 fLog, dyadRestrict (Nat.sqrt X) q.1.2 fMu,
      dyadRestrict X q.2.1 fOne, dyadRestrict (Nat.sqrt X) q.2.2 fMu]
    have hN1 : ∀ j : Fin 4, 1 ≤ N j := fun j => by fin_cases j <;> exact Nat.one_le_pow _ 2 (by decide)
    have hNX : ∀ j : Fin 4, N j ≤ X := fun j => by
      fin_cases j
      · exact h0X
      · exact h1S.trans (Nat.sqrt_le_self X)
      · exact h2X
      · exact h3S.trans (Nat.sqrt_le_self X)
    have hf_supp : ∀ (j : Fin 4) m, m ∉ Finset.Icc (N j) (2 * N j) → f j m = 0 := fun j => by
      fin_cases j
      · exact dyadRestrict_supp_Icc X q.1.1 fLog
      · exact dyadRestrict_supp_Icc (Nat.sqrt X) q.1.2 fMu
      · exact dyadRestrict_supp_Icc X q.2.1 fOne
      · exact dyadRestrict_supp_Icc (Nat.sqrt X) q.2.2 fMu
    have hf_norm : ∀ (j : Fin 4) m, ‖f j m‖ ≤ (if j = 0 then 1 + Real.log (X : ℝ) else 1) := by
      intro j m; fin_cases j
      · exact hnorm_fLog q.1.1 m
      · exact hnorm_fMu q.1.2 m
      · exact hnorm_fOne q.2.1 m
      · exact hnorm_fMu q.2.2 m
    have hf_sw : ∀ j : Fin 4, (X : ℝ) ^ ((1 : ℝ) / 10) ≤ (N j : ℝ) → HasLogSW (N j) L_in (f j) := fun j => by
      fin_cases j
      · exact hSW_log q.1.1 h0X
      · exact hSW_mu q.1.2 h1S
      · exact hSW_one q.2.1 h2X
      · exact hSW_mu q.2.2 h3S
    have hboxF_eq : boxF q = dirConv (dirConv (f 0) (f 1)) (dirConv (f 2) (f 3)) := rfl
    rw [hboxF_eq]
    let Nprod : ℕ := N 0 * N 1 * N 2 * N 3
    by_cases hgt : X < Nprod
    · have h01 : ∀ m, m ∉ Finset.Icc (N 0 * N 1) (2 * N 0 * (2 * N 1)) → dirConv (f 0) (f 1) m = 0 :=
        dirConv_supp_mul (hf_supp 0) (hf_supp 1)
      have h23 : ∀ m, m ∉ Finset.Icc (N 2 * N 3) (2 * N 2 * (2 * N 3)) → dirConv (f 2) (f 3) m = 0 :=
        dirConv_supp_mul (hf_supp 2) (hf_supp 3)
      have hz : ∀ n ∈ Finset.Icc 1 X, dirConv (dirConv (f 0) (f 1)) (dirConv (f 2) (f 3)) n = 0 := fun n hn =>
        dirConv_supp_mul h01 h23 n (by
          simp only [Finset.mem_Icc]
          have : N 0 * N 1 * (N 2 * N 3) = Nprod := by dsimp only [Nprod]; ring
          have := (Finset.mem_Icc.mp hn).2; omega)
      have hsum0 : ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) *
          centeredErrZ a X d' (dirConv (dirConv (f 0) (f 1)) (dirConv (f 2) (f 3))) = 0 :=
        Finset.sum_eq_zero fun d' _ => by rw [centeredErrZ_congr hz]; unfold centeredErrZ; simp
      rw [hsum0, norm_zero]; positivity
    · push Not at hgt
      by_cases hsm : (Nprod : ℝ) < (X : ℝ) ^ (1 - ε₂ / 40)
      · have h01 : ∀ m, m ∉ Finset.Icc (N 0 * N 1) (4 * (N 0 * N 1)) → dirConv (f 0) (f 1) m = 0 := fun m hm =>
          dirConv_supp_mul (hf_supp 0) (hf_supp 1) m fun h => hm (Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp h).1, by linarith [(Finset.mem_Icc.mp h).2, show 2 * N 0 * (2 * N 1) = 4 * (N 0 * N 1) by ring]⟩)
        have h23 : ∀ m, m ∉ Finset.Icc (N 2 * N 3) (4 * (N 2 * N 3)) → dirConv (f 2) (f 3) m = 0 := fun m hm =>
          dirConv_supp_mul (hf_supp 2) (hf_supp 3) m fun h => hm (Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp h).1, by linarith [(Finset.mem_Icc.mp h).2, show 2 * N 2 * (2 * N 3) = 4 * (N 2 * N 3) by ring]⟩)
        have hsupp_Y : ∀ n, 16 * Nprod < n → dirConv (dirConv (f 0) (f 1)) (dirConv (f 2) (f 3)) n = 0 := fun n hn =>
          dirConv_supp_mul h01 h23 n (by
            simp only [Finset.mem_Icc]
            have : 4 * (N 0 * N 1) * (4 * (N 2 * N 3)) = 16 * Nprod := by dsimp only [Nprod]; ring
            omega)
        have hnorm5 : ∀ n, ‖dirConv (dirConv (f 0) (f 1)) (dirConv (f 2) (f 3)) n‖ ≤
            (n.divisors.card : ℝ) ^ 5 * (1 + Real.log (X : ℝ)) := by
          intro n
          have hb01 := fun m => norm_dirConv_le_mul_divisors (Cf := 1 + Real.log (X : ℝ)) (Cg := 1) (pf := 0) (pg := 0)
            (by linarith) zero_le_one (fun k => by simpa using hf_norm 0 k) (fun k => by simpa using hf_norm 1 k) m
          have hb23 := fun m => norm_dirConv_le_mul_divisors (Cf := 1) (Cg := 1) (pf := 0) (pg := 0)
            zero_le_one zero_le_one (fun k => by simpa using hf_norm 2 k) (fun k => by simpa using hf_norm 3 k) m
          have hb4 := norm_dirConv_le_mul_divisors (Cf := 1 + Real.log (X : ℝ)) (Cg := 1) (pf := 1) (pg := 1)
            (by linarith) zero_le_one (fun m => by simpa using hb01 m) (fun m => by simpa using hb23 m) n
          by_cases hn0 : n = 0
          · subst hn0; simp [dirConv]
          · have ht1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
              exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn0⟩
            have ht35 : (n.divisors.card : ℝ) ^ 3 ≤ (n.divisors.card : ℝ) ^ 5 := pow_le_pow_right₀ ht1 (by decide)
            calc ‖dirConv (dirConv (f 0) (f 1)) (dirConv (f 2) (f 3)) n‖
                ≤ (1 + Real.log (X : ℝ)) * (n.divisors.card : ℝ) ^ 3 := by simpa using hb4
              _ ≤ (1 + Real.log (X : ℝ)) * (n.divisors.card : ℝ) ^ 5 := by gcongr
              _ = (n.divisors.card : ℝ) ^ 5 * (1 + Real.log (X : ℝ)) := mul_comm _ _
        have hYpow : ((16 * Nprod : ℕ) : ℝ) ≤ 64 * (X : ℝ) ^ (1 - ε₂ / 40) := by
          push_cast; linarith [show (0 : ℝ) ≤ (X : ℝ) ^ (1 - ε₂ / 40) by positivity]
        exact (hCallSmall (16 * Nprod) _ hYpow hsupp_Y hnorm5).trans (by linarith)
      · push Not at hsm
        let r : Fin 4 → ℝ := fun j => Real.log (N j : ℝ) / Real.log (X : ℝ)
        have hr_lo : ∀ j, 0 ≤ r j := fun j =>
          div_nonneg (Real.log_nonneg (by exact_mod_cast hN1 j)) hlogX_pos.le
        have hprod_r : ∀ T : Finset (Fin 4), ((∏ j ∈ T, N j : ℕ) : ℝ) = (X : ℝ) ^ (∑ j ∈ T, r j) := by
          intro T
          have hpos_p : (0 : ℝ) < ((∏ j ∈ T, N j : ℕ) : ℝ) := by exact_mod_cast Finset.prod_pos fun j _ => hN1 j
          have hlog_p : Real.log ((∏ j ∈ T, N j : ℕ) : ℝ) = (∑ j ∈ T, r j) * Real.log (X : ℝ) := by
            rw [Nat.cast_prod, Real.log_prod (fun j _ => by exact_mod_cast (show N j ≠ 0 by have := hN1 j; omega)),
              Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by dsimp only [r]; field_simp [hlogX_pos.ne']
          rw [← Real.exp_log hpos_p, hlog_p, Real.rpow_def_of_pos hX_pos, mul_comm]
        have hr_sum_eq : (Nprod : ℝ) = (X : ℝ) ^ (∑ j : Fin 4, r j) := by
          have heq : Nprod = ∏ j : Fin 4, N j := by dsimp only [Nprod]; simp [Fin.prod_univ_four, mul_assoc]
          rw [heq]; exact hprod_r Finset.univ
        have hr_sum_lo : 1 - ε₂ / 40 ≤ ∑ j : Fin 4, r j := by
          have h1 := Real.log_le_log (by positivity) (hsm.trans_eq hr_sum_eq)
          rw [Real.log_rpow hX_pos, Real.log_rpow hX_pos] at h1
          exact le_of_mul_le_mul_right h1 hlogX_pos
        have hr_sum_hi : ∑ j : Fin 4, r j ≤ 1 := by
          have h1 := Real.log_le_log (by positivity)
            (hr_sum_eq.symm.trans_le (by exact_mod_cast hgt : (Nprod : ℝ) ≤ (X : ℝ)))
          rw [Real.log_rpow hX_pos] at h1; nlinarith
        by_cases hr0 : (4 : ℝ) / 7 - ε₂ / 4 < r 0
        · -- Case C1: `r 0 > 4/7 - ε₂/4` -> Type I with `g = f 0 = χ·log`!
          have hM_prod : ((N 1 * N 2 * N 3 : ℕ) : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 7 + ε₂ / 4) := by
            have hN0_gt : (X : ℝ) ^ ((4 : ℝ) / 7 - ε₂ / 4) < (N 0 : ℝ) := by
              have h1 : ((4 : ℝ) / 7 - ε₂ / 4) * Real.log (X : ℝ) < Real.log (N 0 : ℝ) := (lt_div_iff₀ hlogX_pos).mp hr0
              have hN0_pos : (0 : ℝ) < (N 0 : ℝ) := by exact_mod_cast (by have := hN1 0; omega : 0 < N 0)
              rw [Real.rpow_def_of_pos hX_pos, mul_comm, ← Real.exp_log hN0_pos]
              exact Real.exp_lt_exp.mpr h1
            have hmul : (N 0 : ℝ) * ((N 1 * N 2 * N 3 : ℕ) : ℝ) ≤ (X : ℝ) := by
              have : N 0 * (N 1 * N 2 * N 3) = Nprod := by dsimp only [Nprod]; ring
              rw [← Nat.cast_mul, this]; exact_mod_cast hgt
            have hpow : (X : ℝ) ^ ((4 : ℝ) / 7 - ε₂ / 4) * (X : ℝ) ^ ((3 : ℝ) / 7 + ε₂ / 4) = (X : ℝ) := by
              rw [← Real.rpow_add hX_pos]; norm_num
            have h1 : (X : ℝ) ^ ((4 : ℝ) / 7 - ε₂ / 4) * ((N 1 * N 2 * N 3 : ℕ) : ℝ) ≤
                (X : ℝ) ^ ((4 : ℝ) / 7 - ε₂ / 4) * (X : ℝ) ^ ((3 : ℝ) / 7 + ε₂ / 4) := by
              rw [hpow]; exact (mul_le_mul_of_nonneg_right hN0_gt.le (Nat.cast_nonneg _)).trans hmul
            exact le_of_mul_le_mul_left h1 (by positivity)
          let α_I := dirConv (f 1) (dirConv (f 2) (f 3))
          let α_tr : ℕ → ℂ := fun m => if m ≤ X then α_I m else 0
          let M_I := min X (8 * (N 1 * N 2 * N 3))
          let K₁_I := 2 ^ q.1.1
          let K₂_I := min X (2 ^ (q.1.1 + 1) - 1)
          have hsum_tr : ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) *
                centeredErrZ a X d' (dirConv (dirConv (f 0) (f 1)) (dirConv (f 2) (f 3))) =
              ∑ d' ∈ (Finset.Icc 1 Qv).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs),
                (lam_eff d' : ℂ) * centeredErrZ a X d'
                  (dirConv α_tr (fun k => if k ∈ Finset.Icc K₁_I K₂_I then χ (k : ZMod (2 ^ v)) * (Real.log (k : ℝ) : ℂ) else 0)) := by
            rw [hSd_odd]
            refine Finset.sum_congr rfl fun d' _ =>
              congrArg ((lam_eff d' : ℂ) * ·) (centeredErrZ_congr fun n hn => ?_)
            calc dirConv (dirConv (f 0) (f 1)) (dirConv (f 2) (f 3)) n
                = dirConv (f 0) α_I n := dirConv_assoc (f 0) (f 1) (dirConv (f 2) (f 3)) n
              _ = dirConv α_I (f 0) n := dirConv_comm (f 0) α_I n
              _ = dirConv α_tr (f 0) n :=
                  dirConv_congr_left (fun m hm => by dsimp only [α_tr]; rw [ite_eq_left (Finset.mem_Icc.mp hm).2]) hn
              _ = dirConv α_tr (fun k => if k ∈ Finset.Icc K₁_I K₂_I then χ (k : ZMod (2 ^ v)) * (Real.log (k : ℝ) : ℂ) else 0) n :=
                  dirConv_congr_right (fun k _ => dyadRestrict_eq_ite_Icc X q.1.1 fLog k) hn
          rw [hsum_tr]
          have hα_supp : ∀ m, m ∉ Finset.Icc 1 M_I → α_tr m = 0 := by
            intro m hm; dsimp only [α_tr]
            by_cases hmX : m ≤ X
            · rw [ite_eq_left hmX]
              have h23 : ∀ u, u ∉ Finset.Icc (N 2 * N 3) (4 * (N 2 * N 3)) → dirConv (f 2) (f 3) u = 0 := fun u hu =>
                dirConv_supp_mul (hf_supp 2) (hf_supp 3) u fun h => hu (Finset.mem_Icc.mpr
                  ⟨(Finset.mem_Icc.mp h).1, by linarith [(Finset.mem_Icc.mp h).2, show 2 * N 2 * (2 * N 3) = 4 * (N 2 * N 3) by ring]⟩)
              refine dirConv_supp_mul (hf_supp 1) h23 m fun h => hm ?_
              have hI' := Finset.mem_Icc.mp h
              have h1le : 1 ≤ m := le_trans (Nat.mul_pos (hN1 1) (Nat.mul_pos (hN1 2) (hN1 3))) hI'.1
              have hm8 : m ≤ 8 * (N 1 * N 2 * N 3) := by
                linarith [hI'.2, show 2 * N 1 * (4 * (N 2 * N 3)) = 8 * (N 1 * N 2 * N 3) by ring]
              exact Finset.mem_Icc.mpr ⟨h1le, le_min hmX hm8⟩
            · rw [ite_eq_right hmX]
          have hα_norm : ∀ m, ‖α_tr m‖ ≤ (m.divisors.card : ℝ) ^ 5 * (1 + Real.log (X : ℝ)) := by
            intro m; dsimp only [α_tr]; split_ifs
            · have hb23 := fun u => norm_dirConv_le_mul_divisors (Cf := 1) (Cg := 1) (pf := 0) (pg := 0)
                zero_le_one zero_le_one (fun k => by simpa using hf_norm 2 k) (fun k => by simpa using hf_norm 3 k) u
              have hb123 := norm_dirConv_le_mul_divisors (Cf := 1) (Cg := 1) (pf := 0) (pg := 1)
                zero_le_one zero_le_one (fun k => by simpa using hf_norm 1 k) (fun u => by simpa using hb23 u) m
              by_cases hm0 : m = 0
              · subst hm0; simp [α_I, dirConv]
              · have ht1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
                  exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm0⟩
                have ht25 : (m.divisors.card : ℝ) ^ 2 ≤ (m.divisors.card : ℝ) ^ 5 := pow_le_pow_right₀ ht1 (by decide)
                calc ‖α_I m‖ ≤ (m.divisors.card : ℝ) ^ 2 := by simpa [α_I] using hb123
                  _ ≤ (m.divisors.card : ℝ) ^ 5 * (1 + Real.log (X : ℝ)) :=
                      ht25.trans (le_mul_of_one_le_right (by positivity) (by linarith))
            · rw [norm_zero]; positivity
          have hwK₂ : Real.log (K₂_I : ℝ) ≤ 1 + Real.log (X : ℝ) := by
            have h1 : 0 < K₂_I := by
              have hp1 : 1 ≤ 2 ^ (q.1.1 + 1) := Nat.one_le_pow (q.1.1 + 1) 2 (by decide)
              dsimp only [K₂_I]; omega
            have := Real.log_le_log (by exact_mod_cast h1)
              (by exact_mod_cast min_le_left X (2 ^ (q.1.1 + 1) - 1) : (K₂_I : ℝ) ≤ (X : ℝ))
            linarith
          have hM_bound : (M_I : ℝ) ≤ 64 * (X : ℝ) ^ ((3 : ℝ) / 7 + ε₂ / 4) := by
            calc (M_I : ℝ) ≤ ((8 * (N 1 * N 2 * N 3) : ℕ) : ℝ) := by exact_mod_cast min_le_right _ _
              _ = 8 * ((N 1 * N 2 * N 3 : ℕ) : ℝ) := by push_cast; ring
              _ ≤ 8 * (X : ℝ) ^ ((3 : ℝ) / 7 + ε₂ / 4) := mul_le_mul_of_nonneg_left hM_prod (by norm_num)
              _ ≤ 64 * (X : ℝ) ^ ((3 : ℝ) / 7 + ε₂ / 4) := by linarith [show (0 : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 7 + ε₂ / 4) by positivity]
          exact (hCallTypeI M_I K₁_I K₂_I α_tr (fun k => Real.log (k : ℝ)) (min_le_left _ _) (hN1 0) (min_le_left _ _)
            hM_bound hα_supp hα_norm nat_log_nonneg nat_log_monotone hwK₂).trans (by linarith)
        · push Not at hr0
          by_cases hr2 : (4 : ℝ) / 7 - ε₂ / 4 < r 2
          · -- Case C2: `r 2 > 4/7 - ε₂/4` -> Type I with `g = f 2 = χ·1`!
            have hM_prod : ((N 0 * N 1 * N 3 : ℕ) : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 7 + ε₂ / 4) := by
              have hN2_gt : (X : ℝ) ^ ((4 : ℝ) / 7 - ε₂ / 4) < (N 2 : ℝ) := by
                have h1 : ((4 : ℝ) / 7 - ε₂ / 4) * Real.log (X : ℝ) < Real.log (N 2 : ℝ) := (lt_div_iff₀ hlogX_pos).mp hr2
                have hN2_pos : (0 : ℝ) < (N 2 : ℝ) := by exact_mod_cast (by have := hN1 2; omega : 0 < N 2)
                rw [Real.rpow_def_of_pos hX_pos, mul_comm, ← Real.exp_log hN2_pos]
                exact Real.exp_lt_exp.mpr h1
              have hmul : (N 2 : ℝ) * ((N 0 * N 1 * N 3 : ℕ) : ℝ) ≤ (X : ℝ) := by
                have : N 2 * (N 0 * N 1 * N 3) = Nprod := by dsimp only [Nprod]; ring
                rw [← Nat.cast_mul, this]; exact_mod_cast hgt
              have hpow : (X : ℝ) ^ ((4 : ℝ) / 7 - ε₂ / 4) * (X : ℝ) ^ ((3 : ℝ) / 7 + ε₂ / 4) = (X : ℝ) := by
                rw [← Real.rpow_add hX_pos]; norm_num
              have h1 : (X : ℝ) ^ ((4 : ℝ) / 7 - ε₂ / 4) * ((N 0 * N 1 * N 3 : ℕ) : ℝ) ≤
                  (X : ℝ) ^ ((4 : ℝ) / 7 - ε₂ / 4) * (X : ℝ) ^ ((3 : ℝ) / 7 + ε₂ / 4) := by
                rw [hpow]; exact (mul_le_mul_of_nonneg_right hN2_gt.le (Nat.cast_nonneg _)).trans hmul
              exact le_of_mul_le_mul_left h1 (by positivity)
            let α_I := dirConv (dirConv (f 0) (f 1)) (f 3)
            let α_tr : ℕ → ℂ := fun m => if m ≤ X then α_I m else 0
            let M_I := min X (8 * (N 0 * N 1 * N 3))
            let K₁_I := 2 ^ q.2.1
            let K₂_I := min X (2 ^ (q.2.1 + 1) - 1)
            have hsum_tr : ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) *
                  centeredErrZ a X d' (dirConv (dirConv (f 0) (f 1)) (dirConv (f 2) (f 3))) =
                ∑ d' ∈ (Finset.Icc 1 Qv).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs),
                  (lam_eff d' : ℂ) * centeredErrZ a X d'
                    (dirConv α_tr (fun k => if k ∈ Finset.Icc K₁_I K₂_I then χ (k : ZMod (2 ^ v)) * ((1 : ℝ) : ℂ) else 0)) := by
              rw [hSd_odd]
              refine Finset.sum_congr rfl fun d' _ =>
                congrArg ((lam_eff d' : ℂ) * ·) (centeredErrZ_congr fun n hn => ?_)
              have h23c : dirConv (f 2) (f 3) = dirConv (f 3) (f 2) := funext (dirConv_comm (f 2) (f 3))
              calc dirConv (dirConv (f 0) (f 1)) (dirConv (f 2) (f 3)) n
                  = dirConv (dirConv (f 0) (f 1)) (dirConv (f 3) (f 2)) n := by rw [h23c]
                _ = dirConv α_I (f 2) n := (dirConv_assoc (dirConv (f 0) (f 1)) (f 3) (f 2) n).symm
                _ = dirConv α_tr (f 2) n :=
                    dirConv_congr_left (fun m hm => by dsimp only [α_tr]; rw [ite_eq_left (Finset.mem_Icc.mp hm).2]) hn
                _ = dirConv α_tr (fun k => if k ∈ Finset.Icc K₁_I K₂_I then χ (k : ZMod (2 ^ v)) * ((1 : ℝ) : ℂ) else 0) n :=
                    dirConv_congr_right (fun k _ => by
                      change dyadRestrict X q.2.1 fOne k = _
                      rw [dyadRestrict_eq_ite_Icc]; dsimp only [fOne]; split_ifs <;> simp) hn
            rw [hsum_tr]
            have hα_supp : ∀ m, m ∉ Finset.Icc 1 M_I → α_tr m = 0 := by
              intro m hm; dsimp only [α_tr]
              by_cases hmX : m ≤ X
              · rw [ite_eq_left hmX]
                have h01 : ∀ u, u ∉ Finset.Icc (N 0 * N 1) (4 * (N 0 * N 1)) → dirConv (f 0) (f 1) u = 0 := fun u hu =>
                  dirConv_supp_mul (hf_supp 0) (hf_supp 1) u fun h => hu (Finset.mem_Icc.mpr
                    ⟨(Finset.mem_Icc.mp h).1, by linarith [(Finset.mem_Icc.mp h).2, show 2 * N 0 * (2 * N 1) = 4 * (N 0 * N 1) by ring]⟩)
                refine dirConv_supp_mul h01 (hf_supp 3) m fun h => hm ?_
                have hI' := Finset.mem_Icc.mp h
                have h1le : 1 ≤ m := le_trans (Nat.mul_pos (Nat.mul_pos (hN1 0) (hN1 1)) (hN1 3)) hI'.1
                have hm8 : m ≤ 8 * (N 0 * N 1 * N 3) := by
                  linarith [hI'.2, show 4 * (N 0 * N 1) * (2 * N 3) = 8 * (N 0 * N 1 * N 3) by ring]
                exact Finset.mem_Icc.mpr ⟨h1le, le_min hmX hm8⟩
              · rw [ite_eq_right hmX]
            have hα_norm : ∀ m, ‖α_tr m‖ ≤ (m.divisors.card : ℝ) ^ 5 * (1 + Real.log (X : ℝ)) := by
              intro m; dsimp only [α_tr]; split_ifs
              · have hb01 := fun u => norm_dirConv_le_mul_divisors (Cf := 1 + Real.log (X : ℝ)) (Cg := 1) (pf := 0) (pg := 0)
                  (by linarith) zero_le_one (fun k => by simpa using hf_norm 0 k) (fun k => by simpa using hf_norm 1 k) u
                have hb013 := norm_dirConv_le_mul_divisors (Cf := 1 + Real.log (X : ℝ)) (Cg := 1) (pf := 1) (pg := 0)
                  (by linarith) zero_le_one (fun u => by simpa using hb01 u) (fun k => by simpa using hf_norm 3 k) m
                by_cases hm0 : m = 0
                · subst hm0; simp [α_I, dirConv]
                · have ht1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
                    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm0⟩
                  have ht25 : (m.divisors.card : ℝ) ^ 2 ≤ (m.divisors.card : ℝ) ^ 5 := pow_le_pow_right₀ ht1 (by decide)
                  calc ‖α_I m‖ ≤ (1 + Real.log (X : ℝ)) * (m.divisors.card : ℝ) ^ 2 := by simpa [α_I] using hb013
                    _ ≤ (1 + Real.log (X : ℝ)) * (m.divisors.card : ℝ) ^ 5 := by gcongr
                    _ = (m.divisors.card : ℝ) ^ 5 * (1 + Real.log (X : ℝ)) := mul_comm _ _
              · rw [norm_zero]; positivity
            have hM_bound : (M_I : ℝ) ≤ 64 * (X : ℝ) ^ ((3 : ℝ) / 7 + ε₂ / 4) := by
              calc (M_I : ℝ) ≤ ((8 * (N 0 * N 1 * N 3) : ℕ) : ℝ) := by exact_mod_cast min_le_right _ _
                _ = 8 * ((N 0 * N 1 * N 3 : ℕ) : ℝ) := by push_cast; ring
                _ ≤ 8 * (X : ℝ) ^ ((3 : ℝ) / 7 + ε₂ / 4) := mul_le_mul_of_nonneg_left hM_prod (by norm_num)
                _ ≤ 64 * (X : ℝ) ^ ((3 : ℝ) / 7 + ε₂ / 4) := by linarith [show (0 : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 7 + ε₂ / 4) by positivity]
            exact (hCallTypeI M_I K₁_I K₂_I α_tr (fun _ => (1 : ℝ)) (min_le_left _ _) (hN1 2) (min_le_left _ _)
              hM_bound hα_supp hα_norm (fun _ => zero_le_one) monotone_const (by linarith)).trans (by linarith)
          · -- Case C3: ALL FOUR `r j ≤ 4/7 - ε₂/4` -> `four_reals_subset_in_interval` -> Type II!
            push Not at hr2
            have hr_hi : ∀ j : Fin 4, r j ≤ (4 : ℝ) / 7 - ε₂ / 4 := by
              intro j; fin_cases j
              · exact hr0
              · have hsq : (N 1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
                  rw [← Real.sqrt_eq_rpow]
                  exact (by exact_mod_cast h1S : (N 1 : ℝ) ≤ (Nat.sqrt X : ℝ)).trans
                    ((Real.le_sqrt (Nat.cast_nonneg _) hX_pos.le).mpr (by rw [sq]; exact_mod_cast Nat.sqrt_le X))
                have h1 : r 1 ≤ 1 / 2 := by
                  dsimp only [r]; rw [div_le_iff₀ hlogX_pos]
                  have := Real.log_le_log (by exact_mod_cast (by have := hN1 1; omega : 0 < N 1)) hsq
                  rwa [Real.log_rpow hX_pos] at this
                exact h1.trans (by linarith only [hε₂_le])
              · exact hr2
              · have hsq : (N 3 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
                  rw [← Real.sqrt_eq_rpow]
                  exact (by exact_mod_cast h3S : (N 3 : ℝ) ≤ (Nat.sqrt X : ℝ)).trans
                    ((Real.le_sqrt (Nat.cast_nonneg _) hX_pos.le).mpr (by rw [sq]; exact_mod_cast Nat.sqrt_le X))
                have h1 : r 3 ≤ 1 / 2 := by
                  dsimp only [r]; rw [div_le_iff₀ hlogX_pos]
                  have := Real.log_le_log (by exact_mod_cast (by have := hN1 3; omega : 0 < N 3)) hsq
                  rwa [Real.log_rpow hX_pos] at this
                exact h1.trans (by linarith only [hε₂_le])
            obtain ⟨S, hSne, hScard, hS_lo, hS_hi⟩ :=
              four_reals_subset_in_interval hε₂ hε₂_le r hr_lo hr_hi hr_sum_lo hr_sum_hi
            have hbig : ∃ j ∈ S, (X : ℝ) ^ ((1 : ℝ) / 10) ≤ (N j : ℝ) := by
              obtain ⟨jstar, hjstar, hmax⟩ := Finset.exists_max_image S r hSne
              refine ⟨jstar, hjstar, ?_⟩
              have hsum_le : ∑ j ∈ S, r j ≤ (S.card : ℝ) * r jstar := by
                calc ∑ j ∈ S, r j ≤ ∑ _j ∈ S, r jstar := Finset.sum_le_sum hmax
                  _ = (S.card : ℝ) * r jstar := by rw [Finset.sum_const, nsmul_eq_mul]
              have hS3 : (S.card : ℝ) ≤ 3 := by exact_mod_cast hScard
              have hr_big : (1 : ℝ) / 10 ≤ r jstar := by
                have := mul_le_mul_of_nonneg_right hS3 (hr_lo jstar); linarith
              have hlog_big : ((1 : ℝ) / 10) * Real.log (X : ℝ) ≤ Real.log (N jstar : ℝ) :=
                (le_div_iff₀ hlogX_pos).mp hr_big
              have hNj_pos : (0 : ℝ) < (N jstar : ℝ) := by exact_mod_cast (by have := hN1 jstar; omega : 0 < N jstar)
              rw [Real.rpow_def_of_pos hX_pos, mul_comm, ← Real.exp_log hNj_pos]
              exact Real.exp_le_exp.mpr hlog_big
            obtain ⟨α_raw, β_raw, hconv_eq, hαs, hαn, hβs, hβn, hβsw⟩ :=
              four_factor_split_spec (by omega) hL1 hLLin hdom_lift f N hN1 hNX hf_supp hf_norm hf_sw S hSne hScard hbig
            let K₁ : ℕ := ∏ j ∈ S, N j
            let M₁ : ℕ := ∏ j ∈ Sᶜ, N j
            have hK₁_ge1 : 1 ≤ K₁ := Finset.one_le_prod' fun j _ => hN1 j
            have hM₁_ge1 : 1 ≤ M₁ := Finset.one_le_prod' fun j _ => hN1 j
            have hMK_eq : M₁ * K₁ = Nprod := by
              dsimp only [M₁, K₁, Nprod]
              rw [Finset.prod_compl_mul_prod S N]; simp [Fin.prod_univ_four, mul_assoc]
            have hK_lo : (X : ℝ) ^ ((1 : ℝ) / 3 - ε' / 40) ≤ (K₁ : ℝ) := by
              rw [hprod_r S]; exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hS_lo, show ε₂ = ε' / 2 from rfl, hε'])
            have hK_hi : (K₁ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [hprod_r S]; exact Real.rpow_le_rpow_of_exponent_le hX1 hS_hi
            have hMK_lo : (X : ℝ) ^ (1 - ε' / 40) ≤ ((M₁ * K₁ : ℕ) : ℝ) := by
              rw [hMK_eq]; exact (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [show ε₂ = ε' / 2 from rfl, hε'])).trans hsm
            have hcongr_ab : ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) *
                  centeredErrZ a X d' (dirConv (dirConv (f 0) (f 1)) (dirConv (f 2) (f 3))) =
                ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv α_raw β_raw) :=
              Finset.sum_congr rfl fun d' _ =>
                congrArg ((w (2 ^ v * d') : ℂ) * ·) (centeredErrZ_congr fun n _ => hconv_eq n)
            rw [hcongr_ab]
            exact (hCallTII M₁ K₁ α_raw β_raw hM₁_ge1 hK₁_ge1 hK_lo hK_hi hMK_lo (hMK_eq.symm ▸ hgt)
              hαs hαn hβs hβn hβsw).trans (by linarith)
  calc ‖∑ q ∈ Idx4, _‖
      ≤ ∑ q ∈ Idx4, ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ _q ∈ Idx4, (E_err + E_tii) := Finset.sum_le_sum hbox4
    _ = (Idx4.card : ℝ) * (E_err + E_tii) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (LX : ℝ) ^ 4 * (E_err + E_tii) := by
        have hc : (Idx4.card : ℝ) ≤ (LX : ℝ) ^ 4 := by
          dsimp only [Idx4]
          simp_rw [Finset.card_product, Finset.card_range]
          have h1 : LX * LS ≤ LX * LX := Nat.mul_le_mul_left LX hLS_le
          have h2 : (LX * LS) * (LX * LS) ≤ (LX * LX) * (LX * LX) := Nat.mul_le_mul h1 h1
          have hcast : (((LX * LS) * (LX * LS) : ℕ) : ℝ) ≤ (((LX * LX) * (LX * LX) : ℕ) : ℝ) := by exact_mod_cast h2
          linarith [show (((LX * LX) * (LX * LX) : ℕ) : ℝ) = (LX : ℝ) ^ 4 by push_cast; ring]
        exact mul_le_mul_of_nonneg_right hc (by positivity)

/-! ### 4. Main Layer 1 Assembly Theorem -/

set_option maxHeartbeats 800000 in
/-- Complete unconditional Layer 1 reduction: given `TypeIIBilBoundBfiAt a ε' A B_L` for some `B_L ≥ 1`
(where `ε' = min ε (1/100)`), Part 1 of the frozen BFI 1986 theorem holds unconditionally! -/
theorem bfi_part1_of_typeII_bound (a : ℤ) (ha : a ≠ 0) (ε A : ℝ) (hε : 0 < ε) (hA : 0 < A)
    (hTypeII : ∃ B_L : ℝ, 1 ≤ B_L ∧ TypeIIBilBoundBfiAt a (min ε (1 / 100)) A B_L) :
    ∃ C_bfi : ℝ, 0 < C_bfi ∧
      ∀ (x Q : ℝ) (w : ℕ → ℝ),
        3 ≤ x → 1 ≤ Q → Q ≤ x ^ ((4 : ℝ) / 7 - ε) → IsWf Q w →
        |wfSum a x Q w| ≤ C_bfi * x / (Real.log x) ^ A := by
  let ε' : ℝ := min ε (1 / 100)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ 1 / 100 := min_le_right _ _
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  let ε₂ : ℝ := ε' / 2
  have hε₂ : 0 < ε₂ := by dsimp only [ε₂]; positivity
  have hε₂_le : ε₂ ≤ 1 / 100 := by dsimp only [ε₂]; linarith
  obtain ⟨B_L, hBL1, hTII⟩ := hTypeII
  have hBL_pos : 0 < B_L := by linarith
  let B_L_in : ℝ := 4 * B_L + 4
  have hBLin_pos : 0 < B_L_in := by dsimp only [B_L_in]; positivity
  obtain ⟨C_sm, hCsm, hSmall⟩ := small_product_sum_bound a hε₂ hε₂_le
  obtain ⟨C_I, hCI, hTypeI⟩ := typeI_sum_bound a hε₂
  obtain ⟨X_mu, hXmu_ge, hMuSW⟩ := exists_hasLogSW_moebius_single (A + 6) B_L_in (by positivity) hBLin_pos
  suffices hε'_res : ∃ C : ℝ, 0 < C ∧
      ∀ (x Q : ℝ) (w : ℕ → ℝ),
        3 ≤ x → 1 ≤ Q → Q ≤ x ^ ((4 : ℝ) / 7 - ε') → IsWf Q w →
        |wfSum a x Q w| ≤ C * x / (Real.log x) ^ A by
    obtain ⟨C, hC, hbound⟩ := hε'_res
    refine ⟨C, hC, fun x Q w hx3 hQ1 hQle hw => hbound x Q w hx3 hQ1 ?_ hw⟩
    exact hQle.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  refine wf_of_odd_slice_char_bound a ha ε' A hε' hA ?_
  intro b_bv hb_bv
  obtain ⟨X_tii, hXtii_ge, hTII_b⟩ := hTII b_bv hb_bv
  have hev : ∀ᶠ x : ℝ in atTop,
      max X_tii (max (2 * X_mu) (Real.exp 20001)) ≤ x ∧
      (x / 2 : ℝ) ≤ (⌊x⌋₊ : ℝ) ∧
      (1 : ℝ) ≤ x ^ ((1 : ℝ) / 2) / (Real.log x) ^ b_bv ∧
      x ^ ((4 : ℝ) / 7 - ε') ≤ (x / 2) ^ ((4 : ℝ) / 7 - ε₂) ∧
      96 * (Real.log x) ^ (A + 5) ≤ 96 * (Real.log (x / 2)) ^ (A + 6) ∧
      4 * (96 * (Real.log x) ^ (A + 5)) * ((Real.log x) ^ B_L_in) ^ 9 * (1 + Real.log x) ≤
        (x / 2) ^ ((1 : ℝ) / 10) ∧
      (Nat.log 2 ⌊x⌋₊ + 1 : ℝ) ≤ 2 * Real.log x ∧
      2 * (2 * Real.log x) ^ 4 * (1 + Real.log x) ^ 2 ≤ (Real.log x) ^ 9 ∧
      2 * (2 * Real.log x) ^ 4 * (C_sm * (1 + Real.log x) ^ 3 +
          C_I * (96 * (Real.log x) ^ (A + 5)) * (1 + Real.log x) ^ 2) *
          (Real.log x) ^ (A + 5) ≤ (1 / 2 : ℝ) * (x / 2) ^ (ε₂ / 50) := by
    have h0 : ∀ᶠ x : ℝ in atTop, max X_tii (max (2 * X_mu) (Real.exp 20001)) ≤ x := eventually_ge_atTop _
    have h1 : ∀ᶠ x : ℝ in atTop, (x / 2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
      have := Nat.lt_floor_add_one x; linarith
    have h1b : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ x ^ ((1 : ℝ) / 2) / (Real.log x) ^ b_bv := by
      filter_upwards [eventually_ge_atTop (Real.exp 20),
        eventually_log_rpow_le_rpow_l1 b_bv ((1 : ℝ) / 2) (by norm_num)] with x hx hle
      have hlog : 0 < Real.log x := by
        have := Real.log_le_log (Real.exp_pos 20) hx; rw [Real.log_exp] at this; linarith
      exact (one_le_div (by positivity)).mpr hle
    have h1c : ∀ᶠ x : ℝ in atTop, x ^ ((4 : ℝ) / 7 - ε') ≤ (x / 2) ^ ((4 : ℝ) / 7 - ε₂) := by
      have ht : Tendsto (fun x : ℝ => x ^ ε₂) atTop atTop := tendsto_rpow_atTop hε₂
      filter_upwards [(tendsto_atTop.mp ht) 2, eventually_ge_atTop (4 : ℝ)] with x hx h4
      have hxpos : 0 < x := by linarith
      have h2pow : (2 : ℝ) ^ ((4 : ℝ) / 7 - ε₂) ≤ 2 := by
        have h1' : (2 : ℝ) ^ ((4 : ℝ) / 7 - ε₂) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        simpa using h1'
      rw [Real.div_rpow hxpos.le (by norm_num), le_div_iff₀ (by positivity)]
      calc x ^ ((4 : ℝ) / 7 - ε') * (2 : ℝ) ^ ((4 : ℝ) / 7 - ε₂)
          ≤ x ^ ((4 : ℝ) / 7 - ε') * x ^ ε₂ := mul_le_mul_of_nonneg_left (h2pow.trans hx) (by positivity)
        _ = x ^ ((4 : ℝ) / 7 - ε₂) := by rw [← Real.rpow_add hxpos]; congr 1; dsimp only [ε₂]; ring
    have h1d : ∀ᶠ x : ℝ in atTop, 96 * (Real.log x) ^ (A + 5) ≤ 96 * (Real.log (x / 2)) ^ (A + 6) := by
      let B0 : ℝ := max 20 ((2 : ℝ) ^ (⌈A + 6⌉₊ + 1))
      filter_upwards [eventually_ge_atTop (Real.exp B0)] with x hx
      have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos B0) hx
      have hlog : B0 ≤ Real.log x := by rw [← Real.log_exp B0]; exact Real.log_le_log (Real.exp_pos B0) hx
      have hlog20 : 20 ≤ Real.log x := (le_max_left _ _).trans hlog
      have hlog_half : Real.log (x / 2) = Real.log x - Real.log 2 := Real.log_div hxpos.ne' (by norm_num)
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hhalf_pos : 0 < Real.log (x / 2) := by linarith
      have h2pow_le : (2 : ℝ) ^ (A + 5) ≤ Real.log (x / 2) := by
        have h1' : (2 : ℝ) ^ (A + 5) ≤ (2 : ℝ) ^ ((⌈A + 6⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.le_ceil (A + 6)])
        have h2' : (2 : ℝ) ^ ((⌈A + 6⌉₊ : ℕ) : ℝ) = (2 : ℝ) ^ (⌈A + 6⌉₊) := Real.rpow_natCast 2 _
        have h3' : (2 : ℝ) ^ (⌈A + 6⌉₊ + 1) = 2 * (2 : ℝ) ^ (⌈A + 6⌉₊) := by rw [pow_succ']
        have h4' : (2 : ℝ) ^ (⌈A + 6⌉₊ + 1) ≤ Real.log x := (le_max_right _ _).trans hlog
        linarith
      have hstep : (Real.log x) ^ (A + 5) ≤ (Real.log (x / 2)) ^ (A + 6) := by
        calc (Real.log x) ^ (A + 5)
            ≤ (2 * Real.log (x / 2)) ^ (A + 5) := Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
          _ = (2 : ℝ) ^ (A + 5) * (Real.log (x / 2)) ^ (A + 5) := Real.mul_rpow (by norm_num) hhalf_pos.le
          _ ≤ Real.log (x / 2) * (Real.log (x / 2)) ^ (A + 5) := mul_le_mul_of_nonneg_right h2pow_le (by positivity)
          _ = (Real.log (x / 2)) ^ (A + 6) := by
              conv_lhs => lhs; rw [← Real.rpow_one (Real.log (x / 2))]
              rw [← Real.rpow_add hhalf_pos]; congr 1; ring
      exact mul_le_mul_of_nonneg_left hstep (by norm_num)
    have h2 : ∀ᶠ x : ℝ in atTop,
        4 * (96 * (Real.log x) ^ (A + 5)) * ((Real.log x) ^ B_L_in) ^ 9 * (1 + Real.log x) ≤
        (x / 2) ^ ((1 : ℝ) / 10) := by
      have hlo := eventually_log_rpow_le_rpow_l1 (A + 5 + 9 * B_L_in + 2) ((1 : ℝ) / 10) (by norm_num)
      filter_upwards [eventually_ge_atTop (Real.exp 2000), hlo] with x hx hlp
      have hlog : 2000 ≤ Real.log x := by rw [← Real.log_exp 2000]; exact Real.log_le_log (Real.exp_pos 2000) hx
      have hlog_pos : 0 < Real.log x := by linarith
      have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2000) hx
      have hpow9 : ((Real.log x) ^ B_L_in) ^ 9 = (Real.log x) ^ (9 * B_L_in) := by
        rw [← Real.rpow_natCast _ 9, ← Real.rpow_mul hlog_pos.le]; congr 1; push_cast; ring
      have h2_10 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 10) := by
        have h1' : (1 / 2 : ℝ) ^ (1 : ℝ) ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 10) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        simpa using h1'
      have hx_half : (1 / 2 : ℝ) * x ^ ((1 : ℝ) / 10) ≤ (x / 2) ^ ((1 : ℝ) / 10) := by
        have hxeq : x / 2 = (1 / 2 : ℝ) * x := by ring
        rw [hxeq, Real.mul_rpow (by norm_num) hx_pos.le]
        exact mul_le_mul_of_nonneg_right h2_10 (Real.rpow_nonneg hx_pos.le _)
      have hcomb : 4 * (96 * (Real.log x) ^ (A + 5)) * ((Real.log x) ^ B_L_in) ^ 9 * (1 + Real.log x) ≤
          (1 / 2 : ℝ) * (Real.log x) ^ (A + 5 + 9 * B_L_in + 2) := by
        rw [hpow9]
        have hsplit : (Real.log x) ^ (A + 5 + 9 * B_L_in + 2) =
            (Real.log x) ^ (A + 5) * (Real.log x) ^ (9 * B_L_in) * Real.log x * Real.log x := by
          rw [show A + 5 + 9 * B_L_in + 2 = (A + 5) + (9 * B_L_in) + 2 by ring,
            Real.rpow_add hlog_pos, Real.rpow_add hlog_pos, Real.rpow_two]; ring
        rw [hsplit]
        have hprod_nn : 0 ≤ (Real.log x) ^ (A + 5) * (Real.log x) ^ (9 * B_L_in) * Real.log x := by positivity
        calc 4 * (96 * (Real.log x) ^ (A + 5)) * (Real.log x) ^ (9 * B_L_in) * (1 + Real.log x)
            ≤ 4 * (96 * (Real.log x) ^ (A + 5)) * (Real.log x) ^ (9 * B_L_in) * (2 * Real.log x) := by gcongr; linarith
          _ = 768 * ((Real.log x) ^ (A + 5) * (Real.log x) ^ (9 * B_L_in) * Real.log x) := by ring
          _ ≤ ((1 / 2 : ℝ) * Real.log x) * ((Real.log x) ^ (A + 5) * (Real.log x) ^ (9 * B_L_in) * Real.log x) :=
              mul_le_mul_of_nonneg_right (by linarith) hprod_nn
          _ = (1 / 2 : ℝ) * ((Real.log x) ^ (A + 5) * (Real.log x) ^ (9 * B_L_in) * Real.log x * Real.log x) := by ring
      exact hcomb.trans ((mul_le_mul_of_nonneg_left hlp (by norm_num)).trans hx_half)
    have h4 : ∀ᶠ x : ℝ in atTop, (Nat.log 2 ⌊x⌋₊ + 1 : ℝ) ≤ 2 * Real.log x := by
      filter_upwards [eventually_ge_atTop (Real.exp 20)] with x hx
      have hlog : 20 ≤ Real.log x := by rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos 20) hx
      have hx1 : (1 : ℝ) ≤ x := by linarith [Real.add_one_lt_exp (show (20 : ℝ) ≠ 0 by norm_num)]
      have hX1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
      have hpow : (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊) ≤ x :=
        (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊) ≤ (⌊x⌋₊ : ℝ)).trans
          (Nat.floor_le (by linarith))
      have hlog_le := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlog_le
      have hlog2 : (6 / 10 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    have h5 : ∀ᶠ x : ℝ in atTop,
        2 * (2 * Real.log x) ^ 4 * (1 + Real.log x) ^ 2 ≤ (Real.log x) ^ 9 := by
      filter_upwards [eventually_ge_atTop (Real.exp 200)] with x hx
      have hlog : 200 ≤ Real.log x := by rw [← Real.log_exp 200]; exact Real.log_le_log (Real.exp_pos 200) hx
      have h1l : (1 + Real.log x) ^ 2 ≤ (2 * Real.log x) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h69 : 128 * (Real.log x) ^ 6 ≤ (Real.log x) ^ 9 := by
        have : (Real.log x) ^ 9 = (Real.log x) ^ 3 * (Real.log x) ^ 6 := by ring
        rw [this]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ Real.log x) 6,
          show (128 : ℝ) ≤ (Real.log x) ^ 3 by nlinarith]
      calc 2 * (2 * Real.log x) ^ 4 * (1 + Real.log x) ^ 2
          ≤ 2 * (2 * Real.log x) ^ 4 * (2 * Real.log x) ^ 2 := by gcongr
        _ = 128 * (Real.log x) ^ 6 := by ring
        _ ≤ (Real.log x) ^ 9 := h69
    have h6 : ∀ᶠ x : ℝ in atTop,
        2 * (2 * Real.log x) ^ 4 * (C_sm * (1 + Real.log x) ^ 3 +
          C_I * (96 * (Real.log x) ^ (A + 5)) * (1 + Real.log x) ^ 2) *
          (Real.log x) ^ (A + 5) ≤ (1 / 2 : ℝ) * (x / 2) ^ (ε₂ / 50) := by
      let C_tot : ℝ := 256 * (C_sm + 96 * C_I + 1)
      let B1 : ℝ := max 100 (4 * C_tot)
      have hlo := eventually_log_rpow_le_rpow_l1 (2 * A + 18) (ε₂ / 50) (by positivity)
      filter_upwards [eventually_ge_atTop (Real.exp B1), hlo] with x hx hlp
      have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos B1) hx
      have hlog : B1 ≤ Real.log x := by rw [← Real.log_exp B1]; exact Real.log_le_log (Real.exp_pos B1) hx
      have hlog100 : 100 ≤ Real.log x := (le_max_left _ _).trans hlog
      have hlogC : 4 * C_tot ≤ Real.log x := (le_max_right _ _).trans hlog
      have hlog_pos : 0 < Real.log x := by linarith
      have hhalf_pow : (1 / 4 : ℝ) * x ^ (ε₂ / 50) ≤ (1 / 2 : ℝ) * (x / 2) ^ (ε₂ / 50) := by
        have h1' : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (ε₂ / 50) := by
          have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by linarith : ε₂ / 50 ≤ 1)
          simpa using this
        have h2' : (1 / 2 : ℝ) * x ^ (ε₂ / 50) ≤ (x / 2) ^ (ε₂ / 50) := by
          have hxeq : x / 2 = (1 / 2 : ℝ) * x := by ring
          rw [hxeq, Real.mul_rpow (by norm_num) hx_pos.le]
          exact mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hx_pos.le _)
        linarith
      have h1l3 : (1 + Real.log x) ^ 3 ≤ 8 * (Real.log x) ^ 3 := by
        have := pow_le_pow_left₀ (by linarith) (show 1 + Real.log x ≤ 2 * Real.log x by linarith) 3
        linarith [show (2 * Real.log x) ^ 3 = 8 * (Real.log x) ^ 3 by ring]
      have h1l2 : (1 + Real.log x) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
        have := pow_le_pow_left₀ (by linarith) (show 1 + Real.log x ≤ 2 * Real.log x by linarith) 2
        linarith [show (2 * Real.log x) ^ 2 = 4 * (Real.log x) ^ 2 by ring]
      have hpowA1 : (Real.log x) ^ 3 ≤ (Real.log x) ^ (A + 5) * (Real.log x) ^ 3 :=
        le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by linarith) (by positivity))
      have hpow23 : (Real.log x) ^ 2 ≤ (Real.log x) ^ 3 := pow_le_pow_right₀ (by linarith) (by decide)
      have hmid : C_sm * (1 + Real.log x) ^ 3 + C_I * (96 * (Real.log x) ^ (A + 5)) * (1 + Real.log x) ^ 2 ≤
          8 * (C_sm + 96 * C_I + 1) * (Real.log x) ^ (A + 5) * (Real.log x) ^ 3 := by
        have ha1 : C_sm * (1 + Real.log x) ^ 3 ≤ 8 * C_sm * (Real.log x) ^ (A + 5) * (Real.log x) ^ 3 := by
          have := mul_le_mul_of_nonneg_left (h1l3.trans (mul_le_mul_of_nonneg_left hpowA1 (by norm_num))) hCsm.le; linarith
        have ha2 : C_I * (96 * (Real.log x) ^ (A + 5)) * (1 + Real.log x) ^ 2 ≤
            8 * (96 * C_I) * (Real.log x) ^ (A + 5) * (Real.log x) ^ 3 := by
          have h2a := h1l2.trans (mul_le_mul_of_nonneg_left hpow23 (by norm_num))
          have h2b := mul_le_mul_of_nonneg_left h2a (show (0 : ℝ) ≤ C_I * (96 * (Real.log x) ^ (A + 5)) by positivity)
          have hnn : 0 ≤ C_I * (96 * (Real.log x) ^ (A + 5)) * (Real.log x) ^ 3 := by positivity
          linarith
        have hnn : 0 ≤ (Real.log x) ^ (A + 5) * (Real.log x) ^ 3 := by positivity
        linarith
      have hlhs : 2 * (2 * Real.log x) ^ 4 * (C_sm * (1 + Real.log x) ^ 3 +
            C_I * (96 * (Real.log x) ^ (A + 5)) * (1 + Real.log x) ^ 2) * (Real.log x) ^ (A + 5) ≤
          (1 / 4 : ℝ) * (Real.log x) ^ (2 * A + 18) := by
        have hsplit : (Real.log x) ^ (2 * A + 18) =
            (Real.log x) ^ (A + 5) * (Real.log x) ^ (A + 5) * (Real.log x) ^ 7 * Real.log x := by
          rw [show 2 * A + 18 = (A + 5) + (A + 5) + ((7 : ℕ) : ℝ) + 1 by push_cast; ring,
            Real.rpow_add hlog_pos, Real.rpow_add hlog_pos, Real.rpow_add hlog_pos,
            Real.rpow_natCast, Real.rpow_one]
        calc _ ≤ 2 * (2 * Real.log x) ^ 4 * (8 * (C_sm + 96 * C_I + 1) * (Real.log x) ^ (A + 5) * (Real.log x) ^ 3) *
                  (Real.log x) ^ (A + 5) := by gcongr
          _ = C_tot * ((Real.log x) ^ (A + 5) * (Real.log x) ^ (A + 5) * (Real.log x) ^ 7) := by dsimp only [C_tot]; ring
          _ ≤ ((1 / 4 : ℝ) * Real.log x) * ((Real.log x) ^ (A + 5) * (Real.log x) ^ (A + 5) * (Real.log x) ^ 7) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (1 / 4 : ℝ) * (Real.log x) ^ (2 * A + 18) := by rw [hsplit]; ring
      exact hlhs.trans ((mul_le_mul_of_nonneg_left hlp (by norm_num)).trans hhalf_pow)
    filter_upwards [h0, h1, h1b, h1c, h1d, h2, h4, h5, h6] with x h0 h1 h1b h1c h1d h2 h4 h5 h6
    exact ⟨h0, h1, h1b, h1c, h1d, h2, h4, h5, h6⟩
  obtain ⟨X_ev, hX_ev⟩ := eventually_atTop.mp hev
  refine ⟨max X_ev (Real.exp 20001), (Real.exp_le_exp.mpr (by norm_num)).trans (le_max_right _ _), ?_⟩
  intro x Q w hxX₀ D₀ hD₀Q hQle hw v hv_le χ
  obtain ⟨hmax_le, hx_fl, hD₀_ge1, hQ_shift, hv_shift, hmono_dom, hlog2_le, hpoly_tii, hpoly_err⟩ :=
    hX_ev x ((le_max_left _ _).trans hxX₀)
  have hx_tii : X_tii ≤ x := (le_max_left _ _).trans hmax_le
  have hx_2mu : 2 * X_mu ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hmax_le
  have hx_e20001 : Real.exp 20001 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hmax_le
  set X : ℕ := ⌊x⌋₊
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 20001) hx_e20001
  have hX_ge_half : x / 2 ≤ (X : ℝ) := hx_fl
  have hX_le_x : (X : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hX_mu : X_mu ≤ (X : ℝ) := by linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hX_ge4 : 4 ≤ X := by
    have : (4 : ℝ) ≤ x / 2 := by linarith [Real.add_one_lt_exp (show (20001 : ℝ) ≠ 0 by norm_num)]
    exact_mod_cast (this.trans hX_ge_half)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogx_ge : 20001 ≤ Real.log x := by rw [← Real.log_exp 20001]; exact Real.log_le_log (Real.exp_pos 20001) hx_e20001
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlog_half_ge : 20000 ≤ Real.log (x / 2) := by
    rw [Real.log_div hx_pos.ne' (by norm_num)]; linarith [Real.log_two_lt_d9]
  have hlogX_ge20000 : 20000 ≤ Real.log (X : ℝ) :=
    hlog_half_ge.trans (Real.log_le_log (by linarith) hX_ge_half)
  have hlogX_le : Real.log (X : ℝ) ≤ Real.log x := Real.log_le_log hX_pos hX_le_x
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hQ1 : 1 ≤ Q := hD₀_ge1.trans hD₀Q.le
  set Qv : ℕ := ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊
  have hQv_le_Xpow : (Qv : ℝ) ≤ (X : ℝ) ^ ((4 : ℝ) / 7 - ε₂) := by
    have h2v1 : (1 : ℝ) ≤ ((2 ^ v : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow v 2 (by decide)
    calc (Qv : ℝ) ≤ Q / ((2 ^ v : ℕ) : ℝ) := Nat.floor_le (by positivity)
      _ ≤ Q := div_le_self (by linarith) h2v1
      _ ≤ x ^ ((4 : ℝ) / 7 - ε') := hQle
      _ ≤ (x / 2) ^ ((4 : ℝ) / 7 - ε₂) := hQ_shift
      _ ≤ (X : ℝ) ^ ((4 : ℝ) / 7 - ε₂) := Real.rpow_le_rpow (by linarith) hX_ge_half (by dsimp only [ε₂]; linarith)
  have hQv_le_X : Qv ≤ X := by
    have h1' : (X : ℝ) ^ ((4 : ℝ) / 7 - ε₂) ≤ (X : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hX1 (show (4 : ℝ) / 7 - ε₂ ≤ 1 by dsimp only [ε₂]; linarith)
      rwa [Real.rpow_one] at this
    exact_mod_cast (hQv_le_Xpow.trans h1')
  set S_d := (Finset.Icc 1 Qv).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs ∧ D₀ < ((2 ^ v * d' : ℕ) : ℝ))
  let lam_eff : ℕ → ℝ := fun d' =>
    if d' ∈ Finset.Icc 1 Qv ∧ Odd d' ∧ D₀ < ((2 ^ v * d' : ℕ) : ℝ) then w (2 ^ v * d') else 0
  have hlam_eff_le : ∀ d', |lam_eff d'| ≤ 1 := by
    intro d'; dsimp only [lam_eff]; split_ifs with h
    · refine hw.abs_le_one hQ1 (Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.pow_pos (by decide)) (Finset.mem_Icc.mp h.1).1, ?_⟩)
      refine Nat.le_floor ?_
      have hd_le : (d' : ℝ) ≤ Q / ((2 ^ v : ℕ) : ℝ) :=
        (by exact_mod_cast (Finset.mem_Icc.mp h.1).2 : (d' : ℝ) ≤ (Qv : ℝ)).trans (Nat.floor_le (by positivity))
      exact_mod_cast (le_div_iff₀' (by positivity : (0 : ℝ) < ((2 ^ v : ℕ) : ℝ))).mp hd_le
    · simp
  have hSd_all : ∀ F : ℕ → ℂ,
      ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' F =
      ∑ d' ∈ (Finset.Icc 1 Qv).filter (fun d' => Nat.Coprime d' a.natAbs),
        (lam_eff d' : ℂ) * centeredErrZ a X d' F := by
    intro F
    have hfilt : S_d = ((Finset.Icc 1 Qv).filter (fun d' => Nat.Coprime d' a.natAbs)).filter
        (fun d' => d' ∈ Finset.Icc 1 Qv ∧ Odd d' ∧ D₀ < ((2 ^ v * d' : ℕ) : ℝ)) := by
      ext d'; simp only [S_d, Finset.mem_filter]; tauto
    rw [hfilt, Finset.sum_filter]
    exact Finset.sum_congr rfl fun d' _ => by dsimp only [lam_eff]; split_ifs <;> simp
  have hSd_odd : ∀ F : ℕ → ℂ,
      ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' F =
      ∑ d' ∈ (Finset.Icc 1 Qv).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs),
        (lam_eff d' : ℂ) * centeredErrZ a X d' F := by
    intro F
    have hfilt : S_d = ((Finset.Icc 1 Qv).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs)).filter
        (fun d' => d' ∈ Finset.Icc 1 Qv ∧ Odd d' ∧ D₀ < ((2 ^ v * d' : ℕ) : ℝ)) := by
      ext d'; simp only [S_d, Finset.mem_filter]; tauto
    rw [hfilt, Finset.sum_filter]
    exact Finset.sum_congr rfl fun d' _ => by dsimp only [lam_eff]; split_ifs <;> simp
  let E_err : ℝ := C_sm * (X : ℝ) ^ (1 - ε₂ / 50) * (1 + Real.log (X : ℝ)) ^ 3 +
    C_I * ((2 ^ v : ℕ) : ℝ) * (X : ℝ) ^ (1 - ε₂ / 2) * (1 + Real.log (X : ℝ)) ^ 2
  let E_tii : ℝ := (1 + Real.log (X : ℝ)) ^ 2 * (x / (Real.log x) ^ (A + 15))
  let L : ℝ := (Real.log (X : ℝ)) ^ B_L
  let L_in : ℝ := (Real.log (X : ℝ)) ^ B_L_in
  have hL1 : 1 ≤ L := Real.one_le_rpow (by linarith) hBL_pos.le
  have hLLin : L ≤ L_in := Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [B_L_in]; linarith)
  have hdom_lift : 512 * (1 + Real.log (X : ℝ)) ^ 5 * L ^ 16 ≤ L_in ^ 4 := by
    have h16 : L ^ 16 = (Real.log (X : ℝ)) ^ (16 * B_L) := by
      dsimp only [L]; rw [← Real.rpow_natCast _ 16, ← Real.rpow_mul hlogX_pos.le]; congr 1; push_cast; ring
    have h4 : L_in ^ 4 = (Real.log (X : ℝ)) ^ (16 * B_L) * (Real.log (X : ℝ)) ^ 16 := by
      dsimp only [L_in, B_L_in]
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hlogX_pos.le, ← Real.rpow_natCast (Real.log (X : ℝ)) 16,
        ← Real.rpow_add hlogX_pos]; congr 1; push_cast; ring
    rw [h16, h4]
    have h1l : (1 + Real.log (X : ℝ)) ^ 5 ≤ (2 * Real.log (X : ℝ)) ^ 5 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 5
    have h516 : 512 * (2 * Real.log (X : ℝ)) ^ 5 ≤ (Real.log (X : ℝ)) ^ 16 := by
      have h1 : 512 * (2 * Real.log (X : ℝ)) ^ 5 = 16384 * (Real.log (X : ℝ)) ^ 5 := by ring
      have h2 : (Real.log (X : ℝ)) ^ 16 = (Real.log (X : ℝ)) ^ 11 * (Real.log (X : ℝ)) ^ 5 := by ring
      have h3' : (16384 : ℝ) ≤ (Real.log (X : ℝ)) ^ 11 := by
        have : (Real.log (X : ℝ)) ^ 1 ≤ (Real.log (X : ℝ)) ^ 11 := pow_le_pow_right₀ (by linarith) (by decide)
        linarith [pow_one (Real.log (X : ℝ))]
      rw [h1, h2]; gcongr
    calc 512 * (1 + Real.log (X : ℝ)) ^ 5 * (Real.log (X : ℝ)) ^ (16 * B_L)
        ≤ 512 * (2 * Real.log (X : ℝ)) ^ 5 * (Real.log (X : ℝ)) ^ (16 * B_L) := by gcongr
      _ ≤ (Real.log (X : ℝ)) ^ 16 * (Real.log (X : ℝ)) ^ (16 * B_L) := by gcongr
      _ = (Real.log (X : ℝ)) ^ (16 * B_L) * (Real.log (X : ℝ)) ^ 16 := mul_comm _ _
  have hhv_X : ((2 ^ v : ℕ) : ℝ) ≤ 96 * (Real.log (X : ℝ)) ^ (A + 6) :=
    hv_le.trans (hv_shift.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) (Real.log_le_log (by linarith) hX_ge_half) (by positivity)) (by norm_num)))
  have hmono_dom_X : 4 * ((2 ^ v : ℕ) : ℝ) * L_in ^ 9 * (1 + Real.log (X : ℝ)) ≤ (X : ℝ) ^ ((1 : ℝ) / 10) := by
    have hLin_le : L_in ≤ (Real.log x) ^ B_L_in := Real.rpow_le_rpow hlogX_pos.le hlogX_le hBLin_pos.le
    calc 4 * ((2 ^ v : ℕ) : ℝ) * L_in ^ 9 * (1 + Real.log (X : ℝ))
        ≤ 4 * (96 * (Real.log x) ^ (A + 5)) * ((Real.log x) ^ B_L_in) ^ 9 * (1 + Real.log x) := by gcongr
      _ ≤ (x / 2) ^ ((1 : ℝ) / 10) := hmono_dom
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (by linarith) hX_ge_half (by norm_num)
  have hCallSmall : ∀ (Y_raw : ℕ) (F : ℕ → ℂ),
      (Y_raw : ℝ) ≤ 64 * (X : ℝ) ^ (1 - ε₂ / 40) →
      (∀ n, Y_raw < n → F n = 0) →
      (∀ n, ‖F n‖ ≤ (n.divisors.card : ℝ) ^ 5 * (1 + Real.log (X : ℝ))) →
      ‖∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' F‖ ≤ E_err := by
    intro Y_raw F hYpow hFsupp hFnorm
    let F_tr : ℕ → ℂ := fun n => if n ≤ X then F n else 0
    have hcongr : ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' F =
        ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' F_tr :=
      Finset.sum_congr rfl fun d' _ => by
        congr 1; exact centeredErrZ_congr fun n hn => by dsimp only [F_tr]; rw [ite_eq_left (Finset.mem_Icc.mp hn).2]
    rw [hcongr, hSd_all]
    have hQ47 : (Qv : ℝ) ≤ (X : ℝ) ^ ((4 : ℝ) / 7) :=
      hQv_le_Xpow.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
    have h1 := hSmall X (min X Y_raw) Qv F_tr lam_eff (by omega) (min_le_left _ _) hQv_le_X
      ((by exact_mod_cast min_le_right X Y_raw : ((min X Y_raw : ℕ) : ℝ) ≤ (Y_raw : ℝ)).trans hYpow) hQ47
      (fun n hn => by
        dsimp only [F_tr]; by_cases hXle : n ≤ X
        · rw [ite_eq_left hXle]; exact hFsupp n (by omega)
        · rw [ite_eq_right hXle])
      (fun n => by
        dsimp only [F_tr]; by_cases hXle : n ≤ X
        · rw [ite_eq_left hXle]; exact hFnorm n
        · rw [ite_eq_right hXle, norm_zero]; positivity) hlam_eff_le
    exact h1.trans (by dsimp only [E_err]; linarith [show 0 ≤ C_I * ((2 ^ v : ℕ) : ℝ) * (X : ℝ) ^ (1 - ε₂ / 2) * (1 + Real.log (X : ℝ)) ^ 2 by positivity])
  have hCallTypeI : ∀ (M K₁ K₂ : ℕ) (α : ℕ → ℂ) (wt : ℕ → ℝ),
      M ≤ X → 1 ≤ K₁ → K₂ ≤ X →
      (M : ℝ) ≤ 64 * (X : ℝ) ^ ((3 : ℝ) / 7 + ε₂ / 4) →
      (∀ m, m ∉ Finset.Icc 1 M → α m = 0) →
      (∀ m, ‖α m‖ ≤ (m.divisors.card : ℝ) ^ 5 * (1 + Real.log (X : ℝ))) →
      (∀ k, 0 ≤ wt k) → Monotone wt → wt K₂ ≤ 1 + Real.log (X : ℝ) →
      ‖∑ d' ∈ (Finset.Icc 1 Qv).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs),
        (lam_eff d' : ℂ) * centeredErrZ a X d'
          (dirConv α (fun k => if k ∈ Finset.Icc K₁ K₂ then χ (k : ZMod (2 ^ v)) * (wt k : ℂ) else 0))‖ ≤ E_err := by
    intro M K₁ K₂ α wt hMX hK₁ hK₂ hMpow hαs hαn hwn hwm hwK₂
    have hTI := hTypeI v X Qv M K₁ K₂ χ α wt lam_eff (by omega) hQv_le_X hMX hK₁ hK₂ hMpow hQv_le_Xpow
      hαs hαn hwn hwm hwK₂ hlam_eff_le
    exact hTI.trans (by dsimp only [E_err]; linarith [show 0 ≤ C_sm * (X : ℝ) ^ (1 - ε₂ / 50) * (1 + Real.log (X : ℝ)) ^ 3 by positivity])
  have hCallTII : ∀ (M₁ K₁ : ℕ) (α_raw β_raw : ℕ → ℂ),
      1 ≤ M₁ → 1 ≤ K₁ →
      (X : ℝ) ^ ((1 : ℝ) / 3 - ε' / 40) ≤ (K₁ : ℝ) →
      (K₁ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) →
      (X : ℝ) ^ (1 - ε' / 40) ≤ ((M₁ * K₁ : ℕ) : ℝ) →
      M₁ * K₁ ≤ X →
      (∀ m, m ∉ Finset.Icc M₁ (8 * M₁) → α_raw m = 0) →
      (∀ m, ‖α_raw m‖ ≤ (1 + Real.log (X : ℝ)) * (m.divisors.card : ℝ) ^ 2) →
      (∀ k, k ∉ Finset.Icc K₁ (8 * K₁) → β_raw k = 0) →
      (∀ k, ‖β_raw k‖ ≤ (1 + Real.log (X : ℝ)) * (k.divisors.card : ℝ) ^ 2) →
      HasLogSW K₁ L β_raw →
      ‖∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv α_raw β_raw)‖ ≤ E_tii := by
    intro M₁ K₁ α_raw β_raw hM₁ hK₁ hK_lo hK_hi hMK_lo hMK_hi hαs hαn hβs hβn hβsw
    let sR : ℝ := 1 + Real.log (X : ℝ)
    have hsR_ge1 : 1 ≤ sR := by dsimp only [sR]; linarith
    have hsR_pos : 0 < sR := by linarith
    let invS : ℂ := ((sR⁻¹ : ℝ) : ℂ)
    have hinvS_norm : ‖invS‖ ≤ 1 := by
      dsimp only [invS]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsR_pos)]
      exact inv_le_one_of_one_le₀ hsR_ge1
    let α' : ℕ → ℂ := fun m => invS * α_raw m
    let β' : ℕ → ℂ := fun k => invS * β_raw k
    have hscale_conv : ∀ n, dirConv α_raw β_raw n = ((sR ^ 2 : ℝ) : ℂ) * dirConv α' β' n := by
      intro n; dsimp only [α', β']; rw [dirConv_const_mul_left, dirConv_const_mul_right]
      have h1 : ((sR ^ 2 : ℝ) : ℂ) * (invS * (invS * dirConv α_raw β_raw n)) =
          (((sR ^ 2 * sR⁻¹ * sR⁻¹ : ℝ)) : ℂ) * dirConv α_raw β_raw n := by dsimp only [invS]; push_cast; ring
      have h2 : sR ^ 2 * sR⁻¹ * sR⁻¹ = 1 := by field_simp [hsR_pos.ne']
      rw [h1, h2, Complex.ofReal_one, one_mul]
    have hsum_scale :
        ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv α_raw β_raw) =
        ((sR ^ 2 : ℝ) : ℂ) * ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv α' β') := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d' _ => ?_
      rw [centeredErrZ_congr (fun n _ => hscale_conv n), centeredErrZ_const_mul]; ring
    rw [hsum_scale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg sR)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg sR)
    exact hTII_b x Q w hx_tii hD₀Q hQle hw v hv_le M₁ (8 * M₁) K₁ (8 * K₁) α' β'
      hM₁ (by omega) le_rfl hK₁ (by omega) le_rfl hK_lo hK_hi hMK_lo hMK_hi
      (fun m hm => by dsimp only [α']; rw [hαs m hm, mul_zero])
      (fun m _ => by
        dsimp only [α', invS]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsR_pos)]
        calc sR⁻¹ * ‖α_raw m‖ ≤ sR⁻¹ * (sR * (m.divisors.card : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (hαn m) (by positivity)
          _ = (m.divisors.card : ℝ) ^ 2 := by field_simp [hsR_pos.ne'])
      (fun k hk => by dsimp only [β']; rw [hβs k hk, mul_zero])
      (fun k _ => by
        dsimp only [β', invS]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsR_pos)]
        calc sR⁻¹ * ‖β_raw k‖ ≤ sR⁻¹ * (sR * (k.divisors.card : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (hβn k) (by positivity)
          _ = (k.divisors.card : ℝ) ^ 2 := by field_simp [hsR_pos.ne'])
      (hβsw.scale hinvS_norm)
  have hSW_log : ∀ i : ℕ, 2 ^ i ≤ X → (X : ℝ) ^ ((1 : ℝ) / 10) ≤ ((2 ^ i : ℕ) : ℝ) →
      HasLogSW (2 ^ i) L_in (dyadRestrict X i (fun k => χ (k : ZMod (2 ^ v)) * (Real.log (k : ℝ) : ℂ))) := by
    intro i hiX hbig
    have hA1 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
    have hAB : 2 ^ i ≤ min X (2 ^ (i + 1) - 1) := le_min hiX (by rw [pow_succ']; omega)
    have hBX : min X (2 ^ (i + 1) - 1) ≤ X := min_le_left _ _
    have hwB : Real.log ((min X (2 ^ (i + 1) - 1) : ℕ) : ℝ) ≤ 1 + Real.log (X : ℝ) := by
      have h1 : 0 < min X (2 ^ (i + 1) - 1) := by omega
      have := Real.log_le_log (by exact_mod_cast h1)
        (by exact_mod_cast hBX : ((min X (2 ^ (i + 1) - 1) : ℕ) : ℝ) ≤ (X : ℝ)); linarith
    exact hasLogSW_congr (fun k => (dyadRestrict_eq_ite_Icc X i _ k).symm)
      (hasLogSW_monotone_single (by omega) hA1 hAB hBX (hL1.trans hLLin) (hmono_dom_X.trans hbig) χ
        nat_log_nonneg nat_log_monotone hwB)
  have hSW_one : ∀ i : ℕ, 2 ^ i ≤ X → (X : ℝ) ^ ((1 : ℝ) / 10) ≤ ((2 ^ i : ℕ) : ℝ) →
      HasLogSW (2 ^ i) L_in (dyadRestrict X i (fun k => χ (k : ZMod (2 ^ v)))) := by
    intro i hiX hbig
    have hA1 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
    have hAB : 2 ^ i ≤ min X (2 ^ (i + 1) - 1) := le_min hiX (by rw [pow_succ']; omega)
    have hsw := hasLogSW_monotone_single (by omega) hA1 hAB (min_le_left _ _) (hL1.trans hLLin)
      (hmono_dom_X.trans hbig) χ (w := fun _ => 1) (fun _ => zero_le_one) monotone_const (by linarith)
    refine hasLogSW_congr (fun k => ?_) hsw
    rw [dyadRestrict_eq_ite_Icc]; split_ifs <;> simp
  have hSW_mu : ∀ i : ℕ, 2 ^ i ≤ Nat.sqrt X → (X : ℝ) ^ ((1 : ℝ) / 10) ≤ ((2 ^ i : ℕ) : ℝ) →
      HasLogSW (2 ^ i) L_in (dyadRestrict (Nat.sqrt X) i
        (fun k => χ (k : ZMod (2 ^ v)) * (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k : ℂ))) := by
    intro i hisq hbig
    have hA1 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
    have hAB : 2 ^ i ≤ min (Nat.sqrt X) (2 ^ (i + 1) - 1) := le_min hisq (by rw [pow_succ']; omega)
    have hB2H : min (Nat.sqrt X) (2 ^ (i + 1) - 1) ≤ 2 * 2 ^ i := by
      have : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ']
      exact (min_le_right _ _).trans (by omega)
    exact hasLogSW_congr (fun k => (dyadRestrict_eq_ite_Icc (Nat.sqrt X) i _ k).symm)
      (hMuSW X v (2 ^ i) (2 ^ i) (min (Nat.sqrt X) (2 ^ (i + 1) - 1)) χ hX_mu hhv_X hbig hA1 hAB hB2H
        ((min_le_left _ _).trans (Nat.sqrt_le_self X)))
  have hTerm2 := hb2_two_var_bound hX_ge4 hQv_le_X hε' hε'_le hQv_le_Xpow hL1 hLLin
    (by dsimp only [E_err]; positivity) (by dsimp only [E_tii]; positivity)
    S_d w lam_eff χ hSd_odd hCallSmall hCallTypeI hCallTII hSW_mu
  have hTerm4 := hb2_four_var_bound hX_ge4 hQv_le_X hε' hε'_le hL1 hLLin hdom_lift
    (by dsimp only [E_err]; positivity) (by dsimp only [E_tii]; positivity)
    S_d w lam_eff χ hSd_odd hCallSmall hCallTypeI hCallTII hSW_log hSW_one hSW_mu
  -- Combine via twisted Heath–Brown `k = 2` identity:
  let fLog : ℕ → ℂ := fun k => χ (k : ZMod (2 ^ v)) * (Real.log (k : ℝ) : ℂ)
  let fOne : ℕ → ℂ := fun k => χ (k : ZMod (2 ^ v))
  let fMu : ℕ → ℂ := fun k => χ (k : ZMod (2 ^ v)) *
    (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k : ℂ)
  have hhb_eq :
      ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ)) =
      2 * (∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv fLog fMu)) -
      (∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv (dirConv fLog fMu) (dirConv fOne fMu))) := by
    have hpt : ∀ d' ∈ S_d,
        (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ)) =
        2 * ((w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv fLog fMu)) -
        ((w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv (dirConv fLog fMu) (dirConv fOne fMu))) := by
      intro d' _
      have hc := centeredErrZ_congr (a := a) (X := X) (d := d')
        (fun n hn => twisted_vonMangoldt_eq_hbTwo (Finset.mem_Icc.mp hn).2 χ)
      rw [hc, centeredErrZ_sub, centeredErrZ_const_mul]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hhb_eq]
  let LX : ℕ := Nat.log 2 X + 1
  have hLX_le : (LX : ℝ) ≤ 2 * Real.log x := by dsimp only [LX]; push_cast; exact hlog2_le
  have hLX_ge1 : (1 : ℝ) ≤ (LX : ℝ) := by dsimp only [LX]; exact_mod_cast Nat.succ_pos _
  have hLX24 : (LX : ℝ) ^ 2 ≤ (LX : ℝ) ^ 4 := pow_le_pow_right₀ hLX_ge1 (by decide)
  have hLX4 : (LX : ℝ) ^ 4 ≤ (2 * Real.log x) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hLX_le 4
  have hcomb : ‖2 * (∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv fLog fMu)) -
        (∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv (dirConv fLog fMu) (dirConv fOne fMu)))‖ ≤
      3 * (LX : ℝ) ^ 4 * E_err + 3 * (LX : ℝ) ^ 4 * E_tii := by
    have h1 := norm_sub_le (2 * ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv fLog fMu))
      (∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv (dirConv fLog fMu) (dirConv fOne fMu)))
    rw [norm_mul, Complex.norm_ofNat] at h1
    have hnn : 0 ≤ E_err + E_tii := by dsimp only [E_err, E_tii]; positivity
    have h2 : 2 * ((LX : ℝ) ^ 2 * (E_err + E_tii)) ≤ 2 * ((LX : ℝ) ^ 4 * (E_err + E_tii)) := by gcongr
    linarith [hTerm2, hTerm4]
  have hPartA : 3 * (LX : ℝ) ^ 4 * E_err ≤ (3 / 4 : ℝ) * (x / (Real.log x) ^ (A + 5)) := by
    have hX_pow : (X : ℝ) ^ (1 - ε₂ / 2) ≤ (X : ℝ) ^ (1 - ε₂ / 50) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hE_le : E_err ≤ (X : ℝ) ^ (1 - ε₂ / 50) *
        (C_sm * (1 + Real.log x) ^ 3 + C_I * (96 * (Real.log x) ^ (A + 5)) * (1 + Real.log x) ^ 2) := by
      dsimp only [E_err]
      have h1 : C_sm * (X : ℝ) ^ (1 - ε₂ / 50) * (1 + Real.log (X : ℝ)) ^ 3 ≤
          (X : ℝ) ^ (1 - ε₂ / 50) * (C_sm * (1 + Real.log x) ^ 3) := by
        have : (1 + Real.log (X : ℝ)) ^ 3 ≤ (1 + Real.log x) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
        have h' := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ C_sm * (X : ℝ) ^ (1 - ε₂ / 50) by positivity)
        linarith
      have h2 : C_I * ((2 ^ v : ℕ) : ℝ) * (X : ℝ) ^ (1 - ε₂ / 2) * (1 + Real.log (X : ℝ)) ^ 2 ≤
          (X : ℝ) ^ (1 - ε₂ / 50) * (C_I * (96 * (Real.log x) ^ (A + 5)) * (1 + Real.log x) ^ 2) := by
        have ha1 : (1 + Real.log (X : ℝ)) ^ 2 ≤ (1 + Real.log x) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        calc C_I * ((2 ^ v : ℕ) : ℝ) * (X : ℝ) ^ (1 - ε₂ / 2) * (1 + Real.log (X : ℝ)) ^ 2
            ≤ C_I * (96 * (Real.log x) ^ (A + 5)) * (X : ℝ) ^ (1 - ε₂ / 50) * (1 + Real.log x) ^ 2 := by gcongr
          _ = (X : ℝ) ^ (1 - ε₂ / 50) * (C_I * (96 * (Real.log x) ^ (A + 5)) * (1 + Real.log x) ^ 2) := by ring
      linarith
    have hX_split : (X : ℝ) ^ (1 - ε₂ / 50) = (X : ℝ) / (X : ℝ) ^ (ε₂ / 50) := by
      rw [Real.rpow_sub hX_pos, Real.rpow_one]
    have hpoly3 : 3 * (LX : ℝ) ^ 4 * (C_sm * (1 + Real.log x) ^ 3 +
          C_I * (96 * (Real.log x) ^ (A + 5)) * (1 + Real.log x) ^ 2) * (Real.log x) ^ (A + 5) ≤
        (3 / 4 : ℝ) * (X : ℝ) ^ (ε₂ / 50) := by
      have hhalf_X : (x / 2) ^ (ε₂ / 50) ≤ (X : ℝ) ^ (ε₂ / 50) :=
        Real.rpow_le_rpow (by linarith) hX_ge_half (by positivity)
      have h32 : 3 * (LX : ℝ) ^ 4 ≤ (3 / 2 : ℝ) * (2 * (2 * Real.log x) ^ 4) := by linarith
      calc _ ≤ (3 / 2 : ℝ) * (2 * (2 * Real.log x) ^ 4 * (C_sm * (1 + Real.log x) ^ 3 +
                C_I * (96 * (Real.log x) ^ (A + 5)) * (1 + Real.log x) ^ 2) * (Real.log x) ^ (A + 5)) := by
              have hnn : 0 ≤ (C_sm * (1 + Real.log x) ^ 3 +
                  C_I * (96 * (Real.log x) ^ (A + 5)) * (1 + Real.log x) ^ 2) * (Real.log x) ^ (A + 5) := by positivity
              linarith [mul_le_mul_of_nonneg_right h32 hnn]
        _ ≤ (3 / 2 : ℝ) * ((1 / 2 : ℝ) * (x / 2) ^ (ε₂ / 50)) :=
              mul_le_mul_of_nonneg_left hpoly_err (by norm_num)
        _ ≤ (3 / 4 : ℝ) * (X : ℝ) ^ (ε₂ / 50) := by linarith
    have hpowA_pos : (0 : ℝ) < (Real.log x) ^ (A + 5) := by positivity
    have hXeps_pos : (0 : ℝ) < (X : ℝ) ^ (ε₂ / 50) := by positivity
    calc 3 * (LX : ℝ) ^ 4 * E_err
        ≤ 3 * (LX : ℝ) ^ 4 * ((X : ℝ) / (X : ℝ) ^ (ε₂ / 50) *
            (C_sm * (1 + Real.log x) ^ 3 + C_I * (96 * (Real.log x) ^ (A + 5)) * (1 + Real.log x) ^ 2)) := by
          rw [← hX_split]; exact mul_le_mul_of_nonneg_left hE_le (by positivity)
      _ = (3 * (LX : ℝ) ^ 4 * (C_sm * (1 + Real.log x) ^ 3 +
            C_I * (96 * (Real.log x) ^ (A + 5)) * (1 + Real.log x) ^ 2) * (Real.log x) ^ (A + 5)) /
          (X : ℝ) ^ (ε₂ / 50) * ((X : ℝ) / (Real.log x) ^ (A + 5)) := by
          field_simp [hXeps_pos.ne', hpowA_pos.ne']
      _ ≤ ((3 / 4 : ℝ) * (X : ℝ) ^ (ε₂ / 50)) / (X : ℝ) ^ (ε₂ / 50) * (x / (Real.log x) ^ (A + 5)) := by gcongr
      _ = (3 / 4 : ℝ) * (x / (Real.log x) ^ (A + 5)) := by field_simp [hXeps_pos.ne']
  have hPartB : 3 * (LX : ℝ) ^ 4 * E_tii ≤ (1 / 4 : ℝ) * (x / (Real.log x) ^ (A + 5)) := by
    dsimp only [E_tii]
    have h1l : (1 + Real.log (X : ℝ)) ^ 2 ≤ (1 + Real.log x) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hlogX_pos]) (by linarith only [hlogX_le]) 2
    have hcoef : 3 * (LX : ℝ) ^ 4 * (1 + Real.log (X : ℝ)) ^ 2 ≤ (1 / 4 : ℝ) * (Real.log x) ^ 10 := by
      have h1 : 3 * (LX : ℝ) ^ 4 * (1 + Real.log (X : ℝ)) ^ 2 ≤
          (3 / 2 : ℝ) * (2 * (2 * Real.log x) ^ 4 * (1 + Real.log x) ^ 2) := by
        have hm := mul_le_mul hLX4 h1l (by positivity) (by positivity)
        linarith only [hm]
      have h2 : (3 / 2 : ℝ) * (Real.log x) ^ 9 ≤ (1 / 4 : ℝ) * (Real.log x) ^ 10 := by
        have hpow : (Real.log x) ^ 10 = Real.log x * (Real.log x) ^ 9 := by ring
        rw [hpow]; nlinarith only [hlogx_ge, pow_nonneg hlogx_pos.le 9]
      have h3 := mul_le_mul_of_nonneg_left hpoly_tii (show (0 : ℝ) ≤ 3 / 2 by norm_num)
      linarith only [h1, h2, h3]
    have hpow15 : (Real.log x) ^ (A + 15) = (Real.log x) ^ 10 * (Real.log x) ^ (A + 5) := by
      rw [← Real.rpow_natCast (Real.log x) 10, ← Real.rpow_add hlogx_pos]; congr 1; push_cast; ring
    have h10_ne : (Real.log x) ^ 10 ≠ 0 := by positivity
    calc 3 * (LX : ℝ) ^ 4 * ((1 + Real.log (X : ℝ)) ^ 2 * (x / (Real.log x) ^ (A + 15)))
        = (3 * (LX : ℝ) ^ 4 * (1 + Real.log (X : ℝ)) ^ 2) * (x / (Real.log x) ^ (A + 15)) := by ring
      _ ≤ ((1 / 4 : ℝ) * (Real.log x) ^ 10) * (x / (Real.log x) ^ (A + 15)) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (1 / 4 : ℝ) * (x / (Real.log x) ^ (A + 5)) := by rw [hpow15]; field_simp [h10_ne]
  linarith only [hcomb, hPartA, hPartB]

end
end Bfi47
