import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.EntropyFunctionalEqThm
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.EntropyFunctionalEqParity

/-!
# Tao-Teravainen (2018) Entropy Functional Equation and Parity-Flip Reduction

Main exports in `namespace MrtTt2018` (pure Mathlib plus Tao2016 Entropy and LogMeasure, no Main):
- `liouville3` and `fLog3` (from `EntropyFunctionalEqBase`, matching `Core.lean` definitionally),
- `approx_func_eq` (from `EntropyFunctionalEqThm`, Theorem 3.1 conditional entropy decrement
  plus Hoeffding with `λ(p)^3 = -1` sign flip),
- `Comparison3Prop` (Tao-Teravainen 1710.02112 Theorem 3.2 `W`-tricked comparison statement),
- `DyadicPrimeSupplyProp` (explicit dyadic prime-band lower bound hypothesis),
- `logAvg3_small_of_comparison` (deducing `logAvg3 x = o(log x)` via 1-step vs 2-step parity
  flip, Abel summation, and elementary Turan-Kubilius).
-/

namespace MrtTt2018

open scoped BigOperators
open Finset Real Tao2016Chowla

noncomputable section

/-! ### Section 1: Theorem 3.2 comparison statement and dyadic prime-supply hypothesis -/

/-- Tao-Teravainen (1710.02112) Theorem 3.2 `W`-tricked comparison statement for three-point
Liouville correlations `fLog3 x`, using `W = primorialW w` (definitionally identical to
`GrhRoughModelPrimes.primorial w`). -/
def Comparison3Prop : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ w : ℕ, 2 ≤ w ∧
      let W := primorialW w
      ∃ H₀ : ℕ, 1 ≤ H₀ ∧
        ∀ H : ℕ, H₀ ≤ H →
          ∀ b : ℕ, b < W → Nat.Coprime b W →
            ∃ X₀ : ℝ, 3 ≤ X₀ ∧
              ∀ x : ℝ, X₀ ≤ x →
                |(1 / (H : ℝ)) * ∑ h ∈ Finset.Icc 1 H,
                  (((Nat.totient W : ℝ) / (W : ℝ)) *
                    ArithmeticFunction.vonMangoldt (W * h + b) - 1) *
                    fLog3 x (W * h + b)| ≤ ε

/-- Explicit dyadic prime-band lower bound hypothesis (immediately discharged from
`Tao2016.primeBand_card_lower 1 le_rfl` or any Chebyshev prime lower bound). -/
abbrev DyadicPrimeSupplyProp : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
    c * ((2 ^ m : ℕ) : ℝ) / (m : ℝ) ≤ ((dyadicPrimes m).card : ℝ)

/-! ### Section 2: Elementary growth and finite-threshold helpers -/

lemma cube_le_two_pow {k : ℕ} (hk : 10 ≤ k) : k ^ 3 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h4 : 4 * n ^ 2 ≤ n ^ 3 := by
      rw [show n ^ 3 = n * n ^ 2 by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    have hstep : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by
      have hexp : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
      have h3n : 3 * n + 1 ≤ n ^ 2 := by nlinarith only [hn]
      omega
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega

lemma log_le_four_fourth_root {u : ℝ} (hu : 1 ≤ u) :
    Real.log u ≤ 4 * Real.sqrt (Real.sqrt u) := by
  set s : ℝ := Real.sqrt (Real.sqrt u)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hs4 : s ^ 4 = u := by
    have h1 : s ^ 2 = Real.sqrt u := Real.sq_sqrt (Real.sqrt_nonneg u)
    have h2 : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt (by linarith)
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (Real.sqrt u) ^ 2 := by rw [h1]
      _ = u := h2
  have hlog_eq : Real.log u = 4 * Real.log s := by
    rw [← hs4, Real.log_pow]; norm_num
  have hlog_s : Real.log s ≤ s := by linarith [Real.log_le_sub_one_of_pos hs_pos]
  linarith

lemma natLog2_le_two_log {k : ℕ} (hk : 2 ≤ k) :
    (Nat.log 2 k : ℝ) ≤ 2 * Real.log (k : ℝ) := by
  have hpow : (2 : ℝ) ^ Nat.log 2 k ≤ (k : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : k ≠ 0)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 k)]

lemma exists_common_threshold {ι : Type*} (s : Finset ι)
    (P : ι → ℝ → Prop) (h : ∀ i ∈ s, ∃ X : ℝ, 3 ≤ X ∧ ∀ x : ℝ, X ≤ x → P i x) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ i ∈ s, ∀ x : ℝ, X₀ ≤ x → P i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨3, le_rfl, fun _ hi => absurd hi (Finset.notMem_empty _)⟩
  | @insert a t hat ih =>
    obtain ⟨Xa, hXa3, hPa⟩ := h a (Finset.mem_insert_self a t)
    obtain ⟨Xt, hXt3, hPt⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨max Xa Xt, le_trans hXa3 (le_max_left _ _), fun i hi x hx => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact hPa x (le_trans (le_max_left _ _) hx)
    · exact hPt i hit x (le_trans (le_max_right _ _) hx)

lemma prime_recip_sum_ge_of_supply {c : ℝ} (hc : 0 < c) {m₀ m₁ m₂ : ℕ}
    (hm₀ : 2 ≤ m₀) (h1 : m₀ ≤ m₁) (_h12 : m₁ ≤ m₂)
    (hps : ∀ m : ℕ, m₀ ≤ m → c * ((2 ^ m : ℕ) : ℝ) / (m : ℝ) ≤ ((dyadicPrimes m).card : ℝ)) :
    (c / 2) * harmIco m₁ m₂ ≤
      ∑ m ∈ Finset.Ico m₁ m₂, ∑ p ∈ dyadicPrimes m, (1 : ℝ) / (p : ℝ) := by
  unfold harmIco
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hmI => ?_
  have hm_ge : m₀ ≤ m := le_trans h1 (Finset.mem_Ico.mp hmI).1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have hcard := hps m hm_ge
  have hterm : ∀ p ∈ dyadicPrimes m, (1 : ℝ) / (2 * ((2 ^ m : ℕ) : ℝ)) ≤ (1 : ℝ) / (p : ℝ) := by
    intro p hp
    have hhi : p ≤ 2 ^ (m + 1) := (mem_dyadicPrimes.mp hp).2.1
    have hpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_dyadicPrimes.mp hp).2.2.pos
    have hle : (p : ℝ) ≤ 2 * ((2 ^ m : ℕ) : ℝ) := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      exact_mod_cast (this ▸ hhi)
    exact one_div_le_one_div_of_le hpos hle
  calc
    c / 2 * (1 / (m : ℝ))
      = (c * ((2 ^ m : ℕ) : ℝ) / (m : ℝ)) * (1 / (2 * ((2 ^ m : ℕ) : ℝ))) := by
        field_simp [hm_pos.ne', h2m_pos.ne']
    _ ≤ ((dyadicPrimes m).card : ℝ) * (1 / (2 * ((2 ^ m : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ _p ∈ dyadicPrimes m, (1 : ℝ) / (2 * ((2 ^ m : ℕ) : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ dyadicPrimes m, (1 : ℝ) / (p : ℝ) := Finset.sum_le_sum hterm

/-! ### Section 4: Main theorem `logAvg3_small_of_comparison` -/

set_option maxHeartbeats 400000 in
/-- Tao-Teravainen (2018) parity-flip reduction: combining Theorem 3.1 (`approx_func_eq`),
Theorem 3.2 (`Comparison3Prop`), and a dyadic prime-band lower bound (`DyadicPrimeSupplyProp`)
yields `∑_{1 ≤ n ≤ ⌊x⌋} liouville3 1 n / n = o(log x)`. -/
theorem logAvg3_small_of_comparison
    (hComp : Comparison3Prop)
    (hPrimeSupply : DyadicPrimeSupplyProp) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, liouville3 1 n / (n : ℝ)| ≤ ε * Real.log x := by
  intro ε hε
  obtain ⟨c, hc, m₀, hm₀, hps⟩ := hPrimeSupply
  let δ : ℝ := min (c * ε / 200) (1 / 100)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le : δ ≤ c * ε / 200 := min_le_left _ _
  -- Step 1: obtain `w, W, H₀` from `Comparison3Prop` at accuracy `δ`
  obtain ⟨w, hw, H₀, hH₀, hcomp_w⟩ := hComp δ hδ
  set W : ℕ := primorialW w
  have hW2 : 2 ≤ W := primorialW_ge_two hw
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
  have hφ_pos : (0 : ℝ) < (Nat.totient W : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  -- Step 2: choose `mLo < mHi` for Turan-Kubilius prime set `Q`
  let mLo : ℕ := max m₀ (max (w + 2) (Nat.ceil (128 / δ) + 2))
  have hmLo_ge2 : 2 ≤ mLo := le_trans hm₀ (le_max_left _ _)
  have hmLo_m0 : m₀ ≤ mLo := le_max_left _ _
  have hw_lt : w < 2 ^ mLo := by
    have h1 : w + 2 ≤ mLo := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : mLo < 2 ^ mLo := Nat.lt_two_pow_self
    omega
  have h2mLo_ge : 128 / δ ≤ ((2 ^ mLo : ℕ) : ℝ) := by
    have h1 : Nat.ceil (128 / δ) ≤ mLo := by
      have : Nat.ceil (128 / δ) + 2 ≤ mLo :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      omega
    have h2 : (mLo : ℝ) ≤ ((2 ^ mLo : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self.le
    exact ((Nat.le_ceil _).trans (by exact_mod_cast h1)).trans h2
  let B_Q : ℝ := max (2 / c) (max ((64 / δ) ^ 2 / (c / 2)) ((200 / (c * δ)) ^ 2 + 10))
  obtain ⟨mHi, hmLH, hTQ_ge⟩ := exists_harmIco_ge mLo hmLo_ge2 B_Q
  let Q : Finset ℕ := (Finset.Ico mLo mHi).biUnion dyadicPrimes
  let SQ : ℝ := ∑ p ∈ Q, (1 : ℝ) / (p : ℝ)
  have hSQ_eq : SQ = ∑ m ∈ Finset.Ico mLo mHi, ∑ p ∈ dyadicPrimes m, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_biUnion (fun i _ j _ hij => disjoint_dyadicPrimes hij)
  have hSQ_ge_TQ : (c / 2) * harmIco mLo mHi ≤ SQ := by
    rw [hSQ_eq]; exact prime_recip_sum_ge_of_supply hc hm₀ hmLo_m0 hmLH.le hps
  have hTQ_pos : 0 < harmIco mLo mHi := by
    have : 2 / c ≤ B_Q := le_max_left _ _
    have : 0 < 2 / c := by positivity
    linarith
  have hSQ1 : 1 ≤ SQ := by
    have h1 : 2 / c ≤ harmIco mLo mHi := le_trans (le_max_left _ _) hTQ_ge
    have h2 : (c / 2) * (2 / c) = 1 := by field_simp [hc.ne']
    nlinarith [hSQ_ge_TQ, h1, h2]
  have hSQ_pos : 0 < SQ := by linarith
  -- Step 3: choose `m₁` large relative to `w, W, H₀, mHi, Q, SQ, δ`
  let Cerr : ℝ := 20 * (W : ℝ) + 128 * (w : ℝ) + 4 * ((W : ℝ) ^ 2 / (Nat.totient W : ℝ)) + 1
  have hCerr_pos : 0 < Cerr := by positivity
  let K_min : ℕ :=
    max (W * (H₀ + 1))
      (max (Nat.ceil ((Cerr / δ) ^ 2) + 4)
        (max (W * (W + 1) * 2 ^ mHi)
          (Nat.ceil (5 * (W : ℝ) * ((W : ℝ) + 1) * ((Q.card : ℝ) + SQ) ^ 2) + 1)))
  let m₁ : ℕ :=
    max m₀
      (max (2 * mHi + 4)
        (max (2 * Nat.ceil (72 / δ) + 24)
          (max (mHi + Nat.ceil (14 * ((W : ℝ) / (Nat.totient W : ℝ)) * (mHi : ℝ) / δ) + 2)
            (K_min + 4))))
  have hm₁_m0 : m₀ ≤ m₁ := le_max_left _ _
  have hm₁_ge2 : 2 ≤ m₁ := le_trans hm₀ hm₁_m0
  have hmH1 : 2 * mHi + 2 ≤ m₁ := by
    have : 2 * mHi + 4 ≤ m₁ := le_trans (le_max_left _ _) (le_max_right _ _); omega
  have h2m1_ge_K : K_min ≤ 2 ^ m₁ := by
    have h1 : K_min + 4 ≤ m₁ :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
    have h2 : m₁ < 2 ^ m₁ := Nat.lt_two_pow_self
    omega
  -- Step 4: choose `m₂ > m₁` with `harmIco m₁ m₂` huge
  let B_out : ℝ := max 16 ((24 / δ) ^ 2 + 1)
  obtain ⟨m₂, hm12, hTout_ge⟩ := exists_harmIco_ge m₁ hm₁_ge2 B_out
  have hT16 : 16 ≤ harmIco m₁ m₂ := le_trans (le_max_left _ _) hTout_ge
  have hU_lo : (1 / 4 : ℝ) * harmIco m₁ m₂ ≤ UWeight (2 ^ m₁) (2 ^ m₂) :=
    (UWeight_bounds hm₁_ge2 hm12.le).1
  have hU_hi : UWeight (2 ^ m₁) (2 ^ m₂) ≤ 2 * harmIco m₁ m₂ :=
    (UWeight_bounds hm₁_ge2 hm12.le).2
  have hU1 : 1 ≤ UWeight (2 ^ m₁) (2 ^ m₂) := by linarith
  -- Step 5: gather a single finite threshold `X₀` for all `k, b, a'` and `a = 1`
  let R : Finset ℕ := (Finset.range W).filter (fun b => Nat.Coprime b W)
  let Iorig : Finset ℕ := (Finset.Ioc (2 ^ m₁) (2 ^ m₂)).filter (fun a => Nat.Coprime a W)
  have hcomp_all :
      ∃ Xc : ℝ, 3 ≤ Xc ∧ ∀ kb ∈ (Finset.Icc (2 ^ m₁) (2 ^ m₂)) ×ˢ R, ∀ x : ℝ, Xc ≤ x →
        |(1 / ((kb.1 / W : ℕ) : ℝ)) * ∑ h ∈ Finset.Icc 1 (kb.1 / W),
          (((Nat.totient W : ℝ) / (W : ℝ)) *
            ArithmeticFunction.vonMangoldt (W * h + kb.2) - 1) *
            fLog3 x (W * h + kb.2)| ≤ δ := by
    refine exists_common_threshold ((Finset.Icc (2 ^ m₁) (2 ^ m₂)) ×ˢ R) _ fun kb hkb => ?_
    rcases Finset.mem_product.mp hkb with ⟨hk, hb⟩
    have hk_lo : 2 ^ m₁ ≤ kb.1 := (Finset.mem_Icc.mp hk).1
    have hH_ge : H₀ ≤ kb.1 / W := by
      refine (Nat.le_div_iff_mul_le (by omega : 0 < W)).mpr ?_
      have h1 : W * (H₀ + 1) ≤ K_min := le_max_left _ _
      nlinarith [h1, h2m1_ge_K, hk_lo]
    rcases Finset.mem_filter.mp hb with ⟨hbW, hbcop⟩
    exact hcomp_w (kb.1 / W) hH_ge kb.2 (Finset.mem_range.mp hbW) hbcop
  obtain ⟨Xc, hXc3, hXc⟩ := hcomp_all
  obtain ⟨Xa1, hXa1_3, hXa1⟩ := approx_func_eq (a := 1) (m₁ := m₁) (m₂ := m₂) le_rfl (by omega) hm12 hδ
  have hafe_fin :
      ∃ Xa : ℝ, 3 ≤ Xa ∧ ∀ a' ∈ Iorig, ∀ x : ℝ, Xa ≤ x →
        ∑ m ∈ Finset.Ico mLo mHi,
          ∑ p ∈ (dyadicPrimes m).filter (fun p => ¬ p ∣ a'),
            (1 / (p : ℝ)) * |fLog3 x a' + fLog3 x (a' * p)| ≤
          6 * Real.sqrt (harmIco mLo mHi) + δ := by
    refine exists_common_threshold Iorig _ fun a' ha' => ?_
    have ha1 : 1 ≤ a' := by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha').1).1; omega
    exact approx_func_eq ha1 (by omega) hmLH hδ
  obtain ⟨Xa, hXa3, hXa⟩ := hafe_fin
  let X₀ : ℝ := max (max Xc Xa1) (max Xa (Real.exp 2))
  refine ⟨X₀, le_trans hXc3 (le_trans (le_max_left _ _) (le_max_left _ _)), fun x hx => ?_⟩
  have hxXc : Xc ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxXa1 : Xa1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxXa : Xa ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxE2 : Real.exp 2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx3 : 3 ≤ x := le_trans hXc3 hxXc
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hf2 : ∀ a : ℕ, |fLog3 x a| ≤ 2 := fun a => by
    have h1 := abs_fLog3_le hx3 a
    have hlog2 : 2 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith)).mpr hxE2
    have h2 : 1 / Real.log x ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  -- Step 6: verify hypotheses of `comp1_one_step` and `comp2_two_step`
  have hpart : ∀ k ∈ Finset.Icc (2 ^ m₁) (2 ^ m₂),
      |∑ a ∈ Finset.Icc 1 k,
        (ArithmeticFunction.vonMangoldt a -
          (if Nat.Coprime a W then (W : ℝ) / (Nat.totient W : ℝ) else 0)) * fLog3 x a| ≤
        2 * δ * (k : ℝ) := by
    intro k hk
    have hk_lo : 2 ^ m₁ ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_K : K_min ≤ k := h2m1_ge_K.trans hk_lo
    have hkW : W ≤ k := by
      have : W * (H₀ + 1) ≤ K_min := le_max_left _ _
      nlinarith [hH₀]
    have hcum := cumul_sum_comparison_of_wtricked hw hkW hδ.le (fLog3 x) hf2 fun b hb hbc =>
      hXc (k, b) (Finset.mem_product.mpr ⟨hk, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb, hbc⟩⟩) x hxXc
    have hk2 : 2 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hsqrt_k : 1 ≤ Real.sqrt (k : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 1 ≤ k))
    have hlogk_le : Real.log (k : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (k : ℝ)) :=
      log_le_four_fourth_root (by exact_mod_cast (by omega : 1 ≤ k))
    have hlog2k_le : Real.log ((2 * k : ℕ) : ℝ) ≤ 5 * Real.sqrt (k : ℝ) := by
      have h1 : Real.log ((2 * k : ℕ) : ℝ) = Real.log 2 + Real.log (k : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hk_pos.ne']
      have h2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
      have h3 : Real.sqrt (Real.sqrt (k : ℝ)) ≤ Real.sqrt (k : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨Real.sqrt_nonneg _, by nlinarith only [hsqrt_k]⟩
      linarith only [h1, h2, h3, hlogk_le, hsqrt_k]
    have hlogk_sq : ((Nat.log 2 k : ℝ) + 1) * Real.log (k : ℝ) ≤ 64 * Real.sqrt (k : ℝ) := by
      have h1 := natLog2_le_two_log hk2
      have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
      have h2 : ((Nat.log 2 k : ℝ) + 1) * Real.log (k : ℝ) ≤
          (2 * (4 * Real.sqrt (Real.sqrt (k : ℝ))) + 1) * (4 * Real.sqrt (Real.sqrt (k : ℝ))) := by
        gcongr; linarith only [h1, hlogk_le]
      have hss : Real.sqrt (Real.sqrt (k : ℝ)) * Real.sqrt (Real.sqrt (k : ℝ)) = Real.sqrt (k : ℝ) :=
        Real.mul_self_sqrt (Real.sqrt_nonneg _)
      have hss1 : 1 ≤ Real.sqrt (Real.sqrt (k : ℝ)) :=
        Real.le_sqrt_of_sq_le (by linarith only [hsqrt_k])
      nlinarith only [h2, hss, hss1]
    have herr_le :
        4 * (W : ℝ) * Real.log ((2 * k : ℕ) : ℝ) +
          2 * (w : ℝ) * ((Nat.log 2 k : ℝ) + 1) * Real.log (k : ℝ) +
          4 * ((W : ℝ) ^ 2 / (Nat.totient W : ℝ)) ≤ Cerr * Real.sqrt (k : ℝ) := by
      have h1 : 4 * (W : ℝ) * Real.log ((2 * k : ℕ) : ℝ) ≤ 20 * (W : ℝ) * Real.sqrt (k : ℝ) := by
        nlinarith only [hlog2k_le, hW_pos]
      have h2 : 2 * (w : ℝ) * ((Nat.log 2 k : ℝ) + 1) * Real.log (k : ℝ) ≤
          128 * (w : ℝ) * Real.sqrt (k : ℝ) := by
        have hw_nn : 0 ≤ (w : ℝ) := Nat.cast_nonneg w
        nlinarith only [hlogk_sq, hw_nn]
      have h3 : 4 * ((W : ℝ) ^ 2 / (Nat.totient W : ℝ)) ≤
          4 * ((W : ℝ) ^ 2 / (Nat.totient W : ℝ)) * Real.sqrt (k : ℝ) := by
        have hpos3 : 0 ≤ 4 * ((W : ℝ) ^ 2 / (Nat.totient W : ℝ)) := by positivity
        nlinarith only [hsqrt_k, hpos3]
      have hCerr_eq : Cerr * Real.sqrt (k : ℝ) =
          20 * (W : ℝ) * Real.sqrt (k : ℝ) + 128 * (w : ℝ) * Real.sqrt (k : ℝ) +
          4 * ((W : ℝ) ^ 2 / (Nat.totient W : ℝ)) * Real.sqrt (k : ℝ) + Real.sqrt (k : ℝ) := by
        dsimp [Cerr]; ring
      linarith only [h1, h2, h3, hCerr_eq, hsqrt_k]
    have hCerr_k : Cerr * Real.sqrt (k : ℝ) ≤ δ * (k : ℝ) := by
      have hk_ge : (Cerr / δ) ^ 2 ≤ (k : ℝ) := by
        have h1 : Nat.ceil ((Cerr / δ) ^ 2) ≤ K_min :=
          le_trans (by omega : Nat.ceil ((Cerr / δ) ^ 2) ≤ Nat.ceil ((Cerr / δ) ^ 2) + 4)
            (le_trans (le_max_left _ _) (le_max_right _ _))
        exact (Nat.le_ceil _).trans (by exact_mod_cast (h1.trans hk_K))
      have hsr : Cerr / δ ≤ Real.sqrt (k : ℝ) := (Real.le_sqrt (by positivity) hk_pos.le).mpr hk_ge
      have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
      have hmul := mul_le_mul_of_nonneg_left hsr (by positivity : 0 ≤ δ * Real.sqrt (k : ℝ))
      have hsimp : δ * Real.sqrt (k : ℝ) * (Cerr / δ) = Cerr * Real.sqrt (k : ℝ) := by
        rw [mul_comm δ (Real.sqrt (k : ℝ)), mul_assoc, mul_div_cancel₀ _ hδ.ne', mul_comm]
      rw [hsimp, mul_assoc, hsq] at hmul
      exact hmul
    linarith only [hcum, herr_le, hCerr_k]
  have hnp : ∀ m ∈ Finset.Ico m₁ m₂,
      2 * (((Nat.sqrt (2 ^ (m + 1)) : ℝ) + 1) * ((m : ℝ) + 2)) / ((2 ^ m : ℕ) : ℝ) ≤ δ / (m : ℝ) := by
    intro m hmI
    have hm_ge : m₁ ≤ m := (Finset.mem_Ico.mp hmI).1
    have hm_big : 2 * Nat.ceil (72 / δ) + 24 ≤ m :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm_ge
    set r : ℕ := m / 2
    have hr10 : 10 ≤ r := by dsimp [r]; omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    have h2r_pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
    have hsqrt_le : Nat.sqrt (2 ^ (m + 1)) ≤ 2 * 2 ^ r := by
      by_contra hgt
      have h1 : 2 * 2 ^ r + 1 ≤ Nat.sqrt (2 ^ (m + 1)) := by omega
      have h2 := Nat.le_sqrt.mp h1
      have h3 : 2 ^ (m + 1) ≤ 2 ^ (2 * r + 2) := Nat.pow_le_pow_right (by norm_num) (by dsimp [r]; omega)
      have h4 : (2 * 2 ^ r) * (2 * 2 ^ r) = 2 ^ (2 * r + 2) := by
        rw [show 2 * r + 2 = (r + 1) + (r + 1) by omega, pow_add, pow_succ]; ring
      have h5 : (2 * 2 ^ r) * (2 * 2 ^ r) < (2 * 2 ^ r + 1) * (2 * 2 ^ r + 1) := by
        have : (2 * 2 ^ r + 1) * (2 * 2 ^ r + 1) = (2 * 2 ^ r) * (2 * 2 ^ r) + 4 * 2 ^ r + 1 := by ring
        omega
      omega
    have h2r_le_2m : 2 ^ r * 2 ^ r ≤ 2 ^ m := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by dsimp [r]; omega)
    have hcube : (r : ℝ) ^ 3 ≤ ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast cube_le_two_pow hr10
    have hr_big : 72 / δ ≤ (r : ℝ) := by
      have h1 : Nat.ceil (72 / δ) ≤ r := by dsimp [r]; omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hnum_le : 2 * (((Nat.sqrt (2 ^ (m + 1)) : ℝ) + 1) * ((m : ℝ) + 2)) * (m : ℝ) ≤
        72 * ((2 ^ r : ℕ) : ℝ) * (r : ℝ) ^ 2 := by
      have hsR : (Nat.sqrt (2 ^ (m + 1)) : ℝ) + 1 ≤ 3 * ((2 ^ r : ℕ) : ℝ) := by
        have h1 : (Nat.sqrt (2 ^ (m + 1)) : ℝ) ≤ 2 * ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast hsqrt_le
        have h2 : (1 : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow r 2 (by norm_num)
        linarith only [h1, h2]
      have hm_le : (m : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast (by dsimp [r]; omega : m ≤ 3 * r)
      have hm2_le : (m : ℝ) + 2 ≤ 4 * (r : ℝ) := by exact_mod_cast (by dsimp [r]; omega : m + 2 ≤ 4 * r)
      have hstep : 2 * (((Nat.sqrt (2 ^ (m + 1)) : ℝ) + 1) * ((m : ℝ) + 2)) * (m : ℝ) ≤
          2 * ((3 * ((2 ^ r : ℕ) : ℝ)) * (4 * (r : ℝ))) * (3 * (r : ℝ)) := by gcongr
      have hr : 2 * ((3 * ((2 ^ r : ℕ) : ℝ)) * (4 * (r : ℝ))) * (3 * (r : ℝ)) =
          72 * ((2 ^ r : ℕ) : ℝ) * (r : ℝ) ^ 2 := by ring
      linarith only [hstep, hr]
    have hden_ge : ((2 ^ r : ℕ) : ℝ) * (r : ℝ) ^ 3 ≤ ((2 ^ m : ℕ) : ℝ) := by
      have h2R : ((2 ^ r : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast h2r_le_2m
      nlinarith only [hcube, h2r_pos, h2R]
    rw [div_le_div_iff₀ h2m_pos hm_pos]
    have h72 : 72 ≤ δ * (r : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hr_big hδ.le
      rwa [mul_div_cancel₀ _ hδ.ne'] at h
    have hmid : 72 * ((2 ^ r : ℕ) : ℝ) * (r : ℝ) ^ 2 ≤ δ * (((2 ^ r : ℕ) : ℝ) * (r : ℝ) ^ 3) := by
      have h := mul_le_mul_of_nonneg_right h72 (by positivity : 0 ≤ ((2 ^ r : ℕ) : ℝ) * (r : ℝ) ^ 2)
      have hr1 : 72 * (((2 ^ r : ℕ) : ℝ) * (r : ℝ) ^ 2) = 72 * ((2 ^ r : ℕ) : ℝ) * (r : ℝ) ^ 2 := by ring
      have hr2 : δ * (r : ℝ) * (((2 ^ r : ℕ) : ℝ) * (r : ℝ) ^ 2) = δ * (((2 ^ r : ℕ) : ℝ) * (r : ℝ) ^ 3) := by ring
      linarith only [h, hr1, hr2]
    have hden_mul := mul_le_mul_of_nonneg_left hden_ge hδ.le
    linarith only [hnum_le, hmid, hden_mul]
  -- Apply `comp1_one_step`
  have hC1 := comp1_one_step hw hm₁_ge2 hm12 hδ hxE2 hT16 hpart hnp (hXa1 x hxXa1)
  -- Apply `comp2_two_step`
  have hM_dvd : W * (W + 1) * 2 ^ mHi ≤ Nat.totient W * 2 ^ m₁ := by
    have h1 : W * (W + 1) * 2 ^ mHi ≤ K_min :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hφ1 : 1 ≤ Nat.totient W := Nat.totient_pos.mpr (by omega)
    nlinarith only [h1, h2m1_ge_K, hφ1]
  have hM_tk :
      5 * (W : ℝ) * ((W : ℝ) + 1) * ((Q.card : ℝ) + SQ) ^ 2 ≤
        (Nat.totient W : ℝ) * ((2 ^ m₁ : ℕ) : ℝ) * SQ := by
    have h1 : Nat.ceil (5 * (W : ℝ) * ((W : ℝ) + 1) * ((Q.card : ℝ) + SQ) ^ 2) ≤ K_min :=
      le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have h2 : 5 * (W : ℝ) * ((W : ℝ) + 1) * ((Q.card : ℝ) + SQ) ^ 2 ≤ ((2 ^ m₁ : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (h1.trans h2m1_ge_K))
    have hφ1 : (1 : ℝ) ≤ (Nat.totient W : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have h2m1_nn : (0 : ℝ) ≤ ((2 ^ m₁ : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmul1 : (1 : ℝ) ≤ (Nat.totient W : ℝ) * SQ := by nlinarith only [hφ1, hSQ1]
    have hmul2 : ((2 ^ m₁ : ℕ) : ℝ) ≤ (Nat.totient W : ℝ) * ((2 ^ m₁ : ℕ) : ℝ) * SQ := by
      have : (Nat.totient W : ℝ) * ((2 ^ m₁ : ℕ) : ℝ) * SQ =
          ((Nat.totient W : ℝ) * SQ) * ((2 ^ m₁ : ℕ) : ℝ) := by ring
      nlinarith only [hmul1, h2m1_nn, this]
    linarith only [h2, hmul2]
  have hC2 := comp2_two_step hw hmLo_ge2 hmLH hmH1 hm12 hw_lt hδ hxE2 hU1 hSQ1 hM_dvd hM_tk
    (fun a' ha' => hXa a' ha' x hxXa)
  -- Bound each error term in `hC1` and `hC2` by multiples of `δ`
  have hTout_pos : 0 < harmIco m₁ m₂ := by linarith only [hT16]
  have hTout_err : 24 / Real.sqrt (harmIco m₁ m₂) ≤ δ := by
    have h1 : (24 / δ) ^ 2 ≤ harmIco m₁ m₂ := by
      have h0 : (24 / δ) ^ 2 + 1 ≤ harmIco m₁ m₂ := le_trans (le_max_right _ _) hTout_ge
      linarith only [h0]
    have h2 : 24 / δ ≤ Real.sqrt (harmIco m₁ m₂) :=
      (Real.le_sqrt (by positivity) hTout_pos.le).mpr h1
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hTout_pos)]
    have h3 := mul_le_mul_of_nonneg_left h2 hδ.le
    rwa [mul_div_cancel₀ _ hδ.ne'] at h3
  have hSQ_err1 : 32 / Real.sqrt SQ ≤ δ := by
    have h1 : (64 / δ) ^ 2 / (c / 2) ≤ harmIco mLo mHi :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hTQ_ge
    have h2 : (32 / δ) ^ 2 ≤ SQ := by
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c / 2)
      have hc1 : (c / 2) * ((64 / δ) ^ 2 / (c / 2)) = (64 / δ) ^ 2 :=
        mul_div_cancel₀ _ (by positivity : c / 2 ≠ 0)
      have h32 : (32 / δ) ^ 2 ≤ (64 / δ) ^ 2 := by
        have hpos : 0 ≤ 32 / δ := by positivity
        have h64 : 64 / δ = 2 * (32 / δ) := by ring
        rw [h64]; nlinarith only [hpos]
      linarith only [hSQ_ge_TQ, hm, hc1, h32]
    have h3 : 32 / δ ≤ Real.sqrt SQ := (Real.le_sqrt (by positivity) hSQ_pos.le).mpr h2
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hSQ_pos)]
    have h4 := mul_le_mul_of_nonneg_left h3 hδ.le
    rwa [mul_div_cancel₀ _ hδ.ne'] at h4
  have hshift_err : 14 * ((W : ℝ) / (Nat.totient W : ℝ)) * ((mHi : ℝ) / ((m₁ - mHi : ℕ) : ℝ)) ≤ δ := by
    have h1 : Nat.ceil (14 * ((W : ℝ) / (Nat.totient W : ℝ)) * (mHi : ℝ) / δ) ≤ m₁ - mHi := by
      have hm_le : mHi + Nat.ceil (14 * ((W : ℝ) / (Nat.totient W : ℝ)) * (mHi : ℝ) / δ) + 2 ≤ m₁ :=
        le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      omega
    have h2 : 14 * ((W : ℝ) / (Nat.totient W : ℝ)) * (mHi : ℝ) / δ ≤ ((m₁ - mHi : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hden_pos : (0 : ℝ) < ((m₁ - mHi : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m₁ - mHi)
    rw [mul_div_assoc', div_le_iff₀ hden_pos]
    have h3 := mul_le_mul_of_nonneg_left h2 hδ.le
    rwa [mul_div_cancel₀ _ hδ.ne'] at h3
  have hafe_err : 16 * (6 * Real.sqrt (harmIco mLo mHi) + δ) / SQ ≤ 2 * δ := by
    have h0 : (200 / (c * δ)) ^ 2 + 10 ≤ harmIco mLo mHi :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hTQ_ge
    have h1 : (200 / (c * δ)) ^ 2 ≤ harmIco mLo mHi := by linarith only [h0]
    have h2 : 200 / (c * δ) ≤ Real.sqrt (harmIco mLo mHi) :=
      (Real.le_sqrt (by positivity) hTQ_pos.le).mpr h1
    have hsqrt_ge1 : 1 ≤ Real.sqrt (harmIco mLo mHi) := by
      have hge1 : 1 ≤ harmIco mLo mHi := by linarith only [h0, sq_nonneg (200 / (c * δ))]
      exact Real.le_sqrt_of_sq_le (by linarith only [hge1])
    have hnum_le : 16 * (6 * Real.sqrt (harmIco mLo mHi) + δ) ≤ 100 * Real.sqrt (harmIco mLo mHi) := by
      have hδ1 : δ ≤ 1 / 100 := min_le_right _ _
      linarith only [hsqrt_ge1, hδ1]
    have h3 : 100 * Real.sqrt (harmIco mLo mHi) / ((c / 2) * harmIco mLo mHi) ≤ 2 * δ := by
      rw [div_le_iff₀ (by positivity)]
      have hsq : Real.sqrt (harmIco mLo mHi) * Real.sqrt (harmIco mLo mHi) = harmIco mLo mHi :=
        Real.mul_self_sqrt hTQ_pos.le
      have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ c * δ * Real.sqrt (harmIco mLo mHi))
      have hc2 : c * δ * Real.sqrt (harmIco mLo mHi) * (200 / (c * δ)) =
          200 * Real.sqrt (harmIco mLo mHi) := by
        rw [mul_comm (c * δ), mul_assoc, mul_div_cancel₀ _ (mul_ne_zero hc.ne' hδ.ne'), mul_comm]
      have hr : c * δ * Real.sqrt (harmIco mLo mHi) * Real.sqrt (harmIco mLo mHi) =
          c * δ * harmIco mLo mHi := by rw [mul_assoc, hsq]
      have hr2 : 2 * δ * (c / 2 * harmIco mLo mHi) = c * δ * harmIco mLo mHi := by ring
      have hsr_nn : 0 ≤ Real.sqrt (harmIco mLo mHi) := Real.sqrt_nonneg _
      linarith only [h4, hc2, hr, hr2, hsr_nn]
    exact (div_le_div₀ (by positivity) hnum_le (by positivity) hSQ_ge_TQ).trans h3
  have hdvd_err : 128 / (SQ * ((2 ^ mLo : ℕ) : ℝ)) ≤ δ := by
    have hden_ge : 128 / δ ≤ SQ * ((2 ^ mLo : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < 128 / δ := by positivity
      nlinarith only [h2mLo_ge, hSQ1, hpos]
    rw [div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left hden_ge hδ.le
    rwa [mul_div_cancel₀ _ hδ.ne'] at h
  -- Combine Computation 1 and Computation 2 to conclude `|fLog3 x 1| ≤ ε`
  dsimp only at hC1 hC2
  have havg_le : |avgW W m₁ m₂ x| ≤ 3 * δ := by
    change 2 * |avgW W m₁ m₂ x| ≤
      32 / Real.sqrt SQ +
      14 * ((W : ℝ) / (Nat.totient W : ℝ)) * ((mHi : ℝ) / ((m₁ - mHi : ℕ) : ℝ)) +
      16 * (6 * Real.sqrt (harmIco mLo mHi) + δ) / SQ +
      128 / (SQ * ((2 ^ mLo : ℕ) : ℝ)) at hC2
    linarith only [hC2, hSQ_err1, hshift_err, hafe_err, hdvd_err, hδ]
  set Sout : ℝ := ∑ m ∈ Finset.Ico m₁ m₂, ∑ p ∈ dyadicPrimes m, (1 : ℝ) / (p : ℝ)
  have hSout_ge : (c / 2) * harmIco m₁ m₂ ≤ Sout :=
    prime_recip_sum_ge_of_supply hc hm₀ hm₁_m0 hm12.le hps
  have htheta_ge : c / 4 ≤ Sout / UWeight (2 ^ m₁) (2 ^ m₂) := by
    have hUpos : 0 < UWeight (2 ^ m₁) (2 ^ m₂) := by linarith only [hU1]
    rw [le_div_iff₀ hUpos]
    nlinarith only [hSout_ge, hU_hi, hc]
  have hf1_mul : (Sout / UWeight (2 ^ m₁) (2 ^ m₂)) * |fLog3 x 1| ≤ 18 * δ := by
    have htri := abs_sub_abs_le_abs_sub ((Sout / UWeight (2 ^ m₁) (2 ^ m₂)) * fLog3 x 1)
      (-avgW W m₁ m₂ x)
    rw [sub_neg_eq_add, add_comm, abs_neg, abs_mul,
      abs_of_pos (lt_of_lt_of_le (by positivity : 0 < c / 4) htheta_ge)] at htri
    change |avgW W m₁ m₂ x + (Sout / UWeight (2 ^ m₁) (2 ^ m₂)) * fLog3 x 1| ≤
      14 * δ + 24 / Real.sqrt (harmIco m₁ m₂) at hC1
    linarith only [htri, hC1, hTout_err, havg_le]
  have hf1_le : |fLog3 x 1| ≤ ε := by
    have h1 : (c / 4) * |fLog3 x 1| ≤ (Sout / UWeight (2 ^ m₁) (2 ^ m₂)) * |fLog3 x 1| :=
      mul_le_mul_of_nonneg_right htheta_ge (abs_nonneg _)
    have h18 : 18 * δ ≤ (c / 4) * ε := by
      have hce : 0 < c * ε := mul_pos hc hε
      nlinarith only [hδ_le, hce]
    nlinarith only [h1, hf1_mul, h18, hc]
  have hsum_eq : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, liouville3 1 n / (n : ℝ) = Real.log x * fLog3 x 1 := by
    unfold fLog3
    rw [← mul_assoc, mul_one_div_cancel hlogx_pos.ne', one_mul]
  rw [hsum_eq, abs_mul, abs_of_pos hlogx_pos]
  nlinarith only [hf1_le, hlogx_pos]

end

end MrtTt2018
