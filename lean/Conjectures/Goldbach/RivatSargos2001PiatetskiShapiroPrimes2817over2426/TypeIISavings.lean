import Conjectures.Cuts.Task31e1f893f221331ee19710f3
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Heath-Brown's Type II range in Rivat–Sargos, section 5

Choose Q as the ceiling of x^(1-20ε)/(MH), keeping the original
frequency sum unweighted. All dyadic constants are uniform in H,M,N.
-/

namespace RivatSargos2001

open Finset Filter Real
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK)

noncomputable def typeIISum (g x α u : ℝ) (H M : ℕ) (ns : Finset ℕ) (a b : ℕ → ℂ) : ℝ :=
  ∑ h ∈ Ico H (2 * H), ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ ns,
    if x < (m : ℝ) * (n : ℝ) ∧ (m : ℝ) * (n : ℝ) ≤ 2 * x then
      a m * b n * eK (α * (m : ℝ) * (n : ℝ) + (h : ℝ) * ((m : ℝ) * (n : ℝ) + u) ^ g)
    else 0‖

/-- Eliminate the six positive monomials in the fixed-Q bound. -/
private theorem typeII_monomials {x g ε h m : ℝ}
    (hx : 1 ≤ x) (hg : g < 1) (hε : 0 < ε) (hh : h ≤ 1 - g + ε)
    (hm : 5 * (1 - g) + 200 * ε ≤ m) :
    let q := 1 - m - h - 20 * ε
    let z := h + g - q + 2 * ε
    let R := x ^ ε
    R * x ^ (q + ε) * x ^ m *
      (x ^ m * (R * x ^ (2 * ε) * x ^ h * x ^ (2 - g) / (x ^ m * x ^ m) +
        R * x ^ h * (x ^ (1 : ℝ) / x ^ m) * R) +
       R * (R * R * x ^ h * x ^ (2 - g) / (x ^ m * x ^ m) *
             (x ^ (z * (3 / 2)) + x ^ m * x ^ (z * (1 / 2))) +
           R * R * x ^ h * (x ^ (1 : ℝ) / x ^ m) * R *
             (x ^ (z * (1 / 2)) + x ^ m))) ≤ 6 * x ^ (2 - 4 * ε) := by
  dsimp only
  have hp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  let Y := x ^ (2 - 4 * ε)
  calc
    _ ≤ (Y + Y) + ((Y + Y) + (Y + Y)) := by
      dsimp [Y]
      simp only [mul_add, ← Real.rpow_add hp, ← Real.rpow_sub hp]
      apply add_le_add
      · apply add_le_add <;> apply Real.rpow_le_rpow_of_exponent_le hx <;> linarith
      · apply add_le_add <;> apply add_le_add <;> apply Real.rpow_le_rpow_of_exponent_le hx <;> linarith
    _ = _ := by dsimp [Y]; ring

private noncomputable def typeIIFixedRhs (g x H M Q L : ℝ) : ℝ :=
  let V := max 1 ((640 / (g * (1 - g))) * H * x ^ (g - 1))
  let W := 2 * max V (16 * H * x ^ g / Q)
  let C := 288 + 8 / Real.sqrt (g * (1 - g) / 18)
  2 * Q * M * (M * ((4096 / g) * V * H * x ^ (2 - g) / M ^ 2 + 32 * H * (x / M) * L) +
    C * (16 * (4096 / g) * H * x ^ (2 - g) / M ^ 2 * (W ^ ((3 : ℝ) / 2) + M * Real.sqrt W) +
         16 * 32 * H * (x / M) * L * (Real.sqrt W + M / Real.sqrt V)))

private theorem typeII_choose_Q {x g ε h m L : ℝ} (hx : 1 ≤ x)
    (hg0 : 0 < g) (hg : g < 1) (hε : 0 < ε) (hh0 : 0 ≤ h) (hh : h ≤ 1 - g + ε)
    (hm : 5 * (1 - g) + 200 * ε ≤ m) (hm' : m ≤ g - 200 * ε)
    (h32 : 32 ≤ x ^ ε) (hA : 4096 / g ≤ x ^ ε)
    (hK : 640 / (g * (1 - g)) ≤ x ^ ε) (hC : 288 + 8 / Real.sqrt (g * (1 - g) / 18) ≤ x ^ ε)
    (hL0 : 0 ≤ L) (hL : L ≤ x ^ ε) :
    ∃ Q : ℕ, 1 ≤ Q ∧ typeIIFixedRhs g x (x ^ h) (x ^ m) Q L ≤ 6 * x ^ (2 - 4 * ε) := by
  let q := 1 - m - h - 20 * ε
  let z := h + g - q + 2 * ε
  let R := x ^ ε
  have hp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hq1 := Real.one_le_rpow hx hq
  let Q : ℕ := ⌈x ^ q⌉₊
  have hQl : x ^ q ≤ (Q : ℝ) := Nat.le_ceil _
  have hQ1 : 1 ≤ Q := by exact_mod_cast hq1.trans hQl
  have hQ : 0 < (Q : ℝ) := (Real.rpow_pos_of_pos hp q).trans_le hQl
  have hQu : (Q : ℝ) ≤ x ^ (q + ε) := by
    rw [Real.rpow_add hp]
    have hhQ : (Q : ℝ) < x ^ q + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hp.le _)
    have hhR : 2 * x ^ q ≤ x ^ q * x ^ ε := by
      rw [mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith only [h32]) (Real.rpow_nonneg hp.le q)
    linarith only [hhQ, hhR, hq1]
  let V := max 1 ((640 / (g * (1 - g))) * x ^ h * x ^ (g - 1))
  let W := 2 * max V (16 * x ^ h * x ^ g / (Q : ℝ))
  have hV1 : 1 ≤ V := le_max_left _ _
  have hV0 : 0 < V := zero_lt_one.trans_le hV1
  have hV : V ≤ x ^ (2 * ε) := by
    refine max_le (Real.one_le_rpow hx (by linarith)) ?_
    calc
      _ ≤ x ^ ε * x ^ h * x ^ (g - 1) := by gcongr
      _ ≤ _ := by
        simp only [← Real.rpow_add hp]
        exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have h16 : (16 : ℝ) ≤ R := by dsimp [R]; linarith only [h32]
  have h2 : (2 : ℝ) ≤ R := by dsimp [R]; linarith only [h32]
  have hW : W ≤ x ^ z := by
    have hVm : 16 * x ^ h * x ^ g / (Q : ℝ) ≤ x ^ (h + g - q + ε) := by
      calc
        _ ≤ R * x ^ h * x ^ g / x ^ q := by gcongr
        _ = _ := by
          dsimp [R]
          simp only [← Real.rpow_add hp, ← Real.rpow_sub hp]
          congr 1
          ring
    have hVe : x ^ (2 * ε) ≤ x ^ (h + g - q + ε) := by
      apply Real.rpow_le_rpow_of_exponent_le hx
      dsimp [q]
      linarith only [hh0, hm, hg, hε]
    calc
      _ ≤ R * x ^ (h + g - q + ε) :=
        mul_le_mul h2 (max_le (hV.trans hVe) hVm) (hV0.le.trans (le_max_left _ _)) (by positivity)
      _ = _ := by dsimp [R, z]; rw [← Real.rpow_add hp]; congr 1; ring
  have hW0 : 0 < W := mul_pos (by norm_num) (hV0.trans_le (le_max_left _ _))
  have hW32 : W ^ ((3 : ℝ) / 2) ≤ x ^ (z * (3 / 2)) := by
    rw [Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow hW0.le hW (by norm_num)
  have hWs : Real.sqrt W ≤ x ^ (z * (1 / 2)) := by
    rw [Real.rpow_mul hp.le, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hW
  have hMs : x ^ m / Real.sqrt V ≤ x ^ m := by
    exact div_le_self (Real.rpow_nonneg hp.le _) (by simpa using Real.sqrt_le_sqrt hV1)
  refine ⟨Q, hQ1, ?_⟩
  apply le_trans _ (typeII_monomials hx hg hε hh hm)
  change 2 * (Q : ℝ) * x ^ m *
    (x ^ m * ((4096/g) * V * x ^ h * x ^ (2-g) / (x ^ m) ^ 2 +
      32 * x ^ h * (x / x ^ m) * L) +
      (288 + 8 / Real.sqrt (g * (1-g)/18)) *
      (16 * (4096/g) * x ^ h * x ^ (2-g) / (x ^ m) ^ 2 *
          (W ^ ((3 : ℝ)/2) + x ^ m * Real.sqrt W) +
       16 * 32 * x ^ h * (x / x ^ m) * L * (Real.sqrt W + x ^ m / Real.sqrt V))) ≤ _
  change _ ≤ R * x ^ (q + ε) * x ^ m *
    (x ^ m * (R * x ^ (2 * ε) * x ^ h * x ^ (2 - g) / (x ^ m * x ^ m) +
      R * x ^ h * (x ^ (1 : ℝ) / x ^ m) * R) +
     R * (R * R * x ^ h * x ^ (2-g) / (x ^ m * x ^ m) *
       (x ^ (z * (3 / 2)) + x ^ m * x ^ (z * (1 / 2))) +
       R * R * x ^ h * (x ^ (1 : ℝ) / x ^ m) * R * (x ^ (z * (1 / 2)) + x ^ m)))
  rw [sq, Real.rpow_one]
  gcongr

private theorem typeII_log_growth {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, 2 + 4 * Real.log x ≤ x ^ ε := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (half_pos hε)).eventually_ge_atTop (2 + 8 / ε)] with x hx hxε
  have hp := zero_lt_one.trans_le hx
  have hR := Real.one_le_rpow hx (half_pos hε).le
  have hl := Real.log_le_rpow_div hp.le (half_pos hε)
  have he : 4 * (x ^ (ε / 2) / (ε / 2)) = (8 / ε) * x ^ (ε / 2) := by ring
  calc
    _ ≤ (2 + 8 / ε) * x ^ (ε / 2) := by linarith only [hl, hR, he]
    _ ≤ x ^ (ε / 2) * x ^ (ε / 2) := mul_le_mul_of_nonneg_right hxε (by positivity)
    _ = _ := by rw [← Real.rpow_add hp]; congr 1; ring

/-- The unweighted Type II bound on one dyadic N block. The exponent 2ε
leaves an extra power of x^ε for dyadic decompositions. -/
theorem typeII_dyadic_savings {g ε : ℝ} (hg0 : 0 < g) (hg : g < 1)
    (hε : 0 < ε) (hεg : ε ≤ g) :
    ∀ᶠ x : ℝ in atTop, ∀ (α u : ℝ) (H M N : ℕ), 0 ≤ u → u ≤ 1 →
      1 ≤ H → (H : ℝ) ≤ x ^ (1 - g + ε) → 2 ≤ M →
      x ^ (5 * (1 - g) + 200 * ε) ≤ (M : ℝ) → (M : ℝ) ≤ x ^ (g - 200 * ε) →
      1 ≤ N → x / 4 ≤ (M : ℝ) * (N : ℝ) → (M : ℝ) * (N : ℝ) ≤ 2 * x →
      ∀ (a b : ℕ → ℂ), (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      typeIISum g x α u H M (Ioc N (2 * N)) a b ≤ 3 * x ^ (1 - 2 * ε) := by
  have ht := tendsto_rpow_atTop hε
  filter_upwards [eventually_ge_atTop (16 : ℝ), ht.eventually_ge_atTop 32,
    ht.eventually_ge_atTop (4096 / g), ht.eventually_ge_atTop (640 / (g * (1 - g))),
    ht.eventually_ge_atTop (288 + 8 / Real.sqrt (g * (1 - g) / 18)), typeII_log_growth hε]
    with x hx16 h32 hA hK hC hlog
  intro α u H M N hu0 hu1 hH hHhi hM hMlo hMhi hN hMNlo hMNhi a b ha hb
  have hx : 1 < x := by linarith only [hx16]
  have hp := zero_lt_one.trans hx
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hM' : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let h := Real.logb x H
  let m := Real.logb x M
  have hHr : x ^ h = H := Real.rpow_logb hp hx.ne' hH'
  have hMr : x ^ m = M := Real.rpow_logb hp hx.ne' hM'
  have hh0 : 0 ≤ h := (Real.le_logb_iff_rpow_le hx hH').mpr (by simpa using (Nat.cast_le.mpr hH : (1 : ℕ) ≤ (H : ℝ)))
  have hh : h ≤ 1 - g + ε := (Real.logb_le_iff_le_rpow hx hH').mpr hHhi
  have hm : 5 * (1 - g) + 200 * ε ≤ m := (Real.le_logb_iff_rpow_le hx hM').mpr hMlo
  have hm' : m ≤ g - 200 * ε := (Real.logb_le_iff_le_rpow hx hM').mpr hMhi
  have hHx : (H : ℝ) ≤ x := by
    calc
      _ ≤ x ^ (1 - g + ε) := hHhi
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le (by linarith only [hεg])
      _ = _ := Real.rpow_one _
  have hNx : (N : ℝ) ≤ x := by
    have htwo : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith only [hMNhi, mul_le_mul_of_nonneg_right htwo hN'.le]
  have haux (Y : ℝ) (hY : 0 < Y) (hle : Y ≤ x) : Real.log (2 * Y) ≤ 2 * Real.log x := by
    calc
      _ ≤ Real.log (x ^ (2 : ℕ)) := Real.log_le_log (by positivity) (by nlinarith only [hx16, hle])
      _ = _ := by rw [Real.log_pow]; norm_num
  let L := 2 + Real.log (2 * (H : ℝ)) + Real.log (2 * (N : ℝ))
  have hL : L ≤ x ^ ε := by
    dsimp [L]
    linarith only [haux _ hH' hHx, haux _ hN' hNx, hlog]
  have hL0 : 0 ≤ L := by
    dsimp [L]
    have h1 : 1 ≤ 2 * (H : ℝ) := by exact_mod_cast (show 1 ≤ 2 * H by omega)
    have h2 : 1 ≤ 2 * (N : ℝ) := by exact_mod_cast (show 1 ≤ 2 * N by omega)
    linarith only [Real.log_nonneg h1, Real.log_nonneg h2]
  obtain ⟨Q, hQ, hbound⟩ := typeII_choose_Q hx.le hg0 hg hε hh0 hh hm hm' h32 hA hK hC hL0 hL
  rw [hHr, hMr] at hbound
  have hfix := PSScratch.TypeIIFull.bf_typeII_fixed_Q (α := α) hg0 hg hu0 hu1 hx.le hH hM hN hQ
    hMNlo hMNhi a b ha hb
  change (typeIISum g x α u H M (Ioc N (2 * N)) a b) ^ 2 ≤ typeIIFixedRhs g x H M Q L at hfix
  have hsq := hfix.trans hbound
  have heq : x ^ (2 - 4 * ε) = (x ^ (1 - 2 * ε)) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    congr 1
    norm_num
    ring
  rw [heq] at hsq
  have hpos := Real.rpow_pos_of_pos hp (1 - 2 * ε)
  nlinarith only [hsq, hpos, sq_nonneg (x ^ (1 - 2 * ε))]

/-- Heath-Brown's unweighted sum on the full hyperbolic strip. For every
positive endpoint margin η one can take any 0 < ε ≤ min(g,η/200).
Both coefficient sequences may be arbitrary complex 1-bounded sequences. -/
theorem typeII_full_savings {g η ε : ℝ} (hg0 : 0 < g) (hg : g < 1) (hε : 0 < ε)
    (hεg : ε ≤ g) (hη : 200 * ε ≤ η) :
    ∀ᶠ x : ℝ in atTop, ∀ (α u : ℝ) (H M : ℕ), 0 ≤ u → u ≤ 1 →
      1 ≤ H → (H : ℝ) ≤ x ^ (1 - g + ε) →
      x ^ (5 * (1 - g) + η) ≤ (M : ℝ) → (M : ℝ) ≤ x ^ (g - η) →
      ∀ (a b : ℕ → ℂ), (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      typeIISum g x α u H M (Ioc ⌊x / (2 * (M : ℝ))⌋₊ ⌊2 * x / (M : ℝ)⌋₊) a b ≤
        12 * x ^ (1 - 2 * ε) := by
  filter_upwards [eventually_ge_atTop (16 : ℝ), (tendsto_rpow_atTop hε).eventually_ge_atTop 4,
    typeII_dyadic_savings hg0 hg hε hεg] with x hx16 h4 hdy
  intro α u H M hu0 hu1 hH hh hmlo hmhi a b ha hb
  have hx : 1 ≤ x := by linarith only [hx16]
  have hp := zero_lt_one.trans_le hx
  have hMlo := (Real.rpow_le_rpow_of_exponent_le hx (show 5 * (1-g) + 200 * ε ≤ 5 * (1-g) + η by linarith)).trans hmlo
  have hMhi := hmhi.trans (Real.rpow_le_rpow_of_exponent_le hx (show g - η ≤ g - 200 * ε by linarith))
  have hM2 : 2 ≤ M := by
    have hpow : x ^ ε ≤ x ^ (5 * (1-g) + 200 * ε) :=
      Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hg, hε])
    exact_mod_cast (show (2 : ℝ) ≤ (M : ℝ) by linarith only [h4, hpow, hMlo])
  have hMx : (M : ℝ) ≤ x / 4 := by
    calc
      _ ≤ x ^ (g - 200 * ε) := hMhi
      _ ≤ x ^ (1 - ε) := Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hg, hε])
      _ = x / x ^ ε := by rw [Real.rpow_sub hp, Real.rpow_one]
      _ ≤ x / 4 := div_le_div_of_nonneg_left hp.le (by norm_num) h4
  obtain ⟨Ns, hcard, hNs, hsplit⟩ := PSScratch.TypeIIProp2.dyadic_n_decomp
    (α := α) (u := u) (g := g) (H := H) hx16 hM2 hMx a b
  apply le_trans hsplit
  change (∑ N ∈ Ns, typeIISum g x α u H M (Ioc N (2 * N)) a b) ≤ _
  calc
    _ ≤ ∑ _N ∈ Ns, 3 * x ^ (1 - 2 * ε) := by
      apply sum_le_sum
      intro N hN
      obtain ⟨hN1, hMNlo, hMNhi⟩ := hNs N hN
      exact hdy α u H M N hu0 hu1 hH hh hM2 hMlo hMhi hN1 hMNlo hMNhi a b ha hb
    _ = (Ns.card : ℝ) * (3 * x ^ (1 - 2 * ε)) := by simp
    _ ≤ 4 * (3 * x ^ (1 - 2 * ε)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = 12 * x ^ (1 - 2 * ε) := by ring

/-- The specific frequency and range in section 5 of Rivat–Sargos.
The same saving exponent is used in the frequency cutoff and conclusion. -/
theorem heathBrown_typeII_savings {g η : ℝ} (hg0 : 6 / 7 < g) (hg : g < 1) (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ x : ℝ in atTop, ∀ (H M : ℕ),
      1 ≤ H → (H : ℝ) ≤ x ^ (1 - g + κ) →
      x ^ (5 * (1 - g) + η) ≤ (M : ℝ) → (M : ℝ) ≤ x ^ (g - η) →
      ∀ (a b : ℕ → ℂ), (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      typeIISum g x 0 0 H M (Ioc ⌊x / (2 * (M : ℝ))⌋₊ ⌊2 * x / (M : ℝ)⌋₊) a b ≤
        12 * x ^ (1 - 2 * κ) := by
  let κ := min g (η / 200)
  have hgp : 0 < g := by linarith
  have hκ : 0 < κ := lt_min hgp (by positivity)
  refine ⟨κ, hκ, ?_⟩
  have h200 : 200 * κ ≤ η := by
    have := min_le_right g (η / 200)
    dsimp [κ]
    linarith
  filter_upwards [typeII_full_savings hgp hg hκ (min_le_left _ _) h200] with x h
  intro H M
  exact h 0 0 H M (by norm_num) (by norm_num)

/-- The oscillatory sum with arbitrary coefficients ε_h from section 5.
The bound on the sum of norms already permits each individual phase. -/
theorem heathBrown_typeII_weighted {g η : ℝ} (hg0 : 6 / 7 < g) (hg : g < 1) (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ x : ℝ in atTop, ∀ (H M : ℕ),
      1 ≤ H → (H : ℝ) ≤ x ^ (1 - g + κ) →
      x ^ (5 * (1 - g) + η) ≤ (M : ℝ) → (M : ℝ) ≤ x ^ (g - η) →
      ∀ (a b w : ℕ → ℂ), (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) → (∀ h, ‖w h‖ ≤ 1) →
      ‖∑ h ∈ Ico H (2 * H), w h * (∑ m ∈ Ioc M (2 * M),
        ∑ n ∈ Ioc ⌊x / (2 * (M : ℝ))⌋₊ ⌊2 * x / (M : ℝ)⌋₊,
        if x < (m : ℝ) * (n : ℝ) ∧ (m : ℝ) * (n : ℝ) ≤ 2 * x then
          a m * b n * eK ((h : ℝ) * ((m : ℝ) * (n : ℝ)) ^ g) else 0)‖ ≤
        12 * x ^ (1 - 2 * κ) := by
  obtain ⟨κ, hκ, hall⟩ := heathBrown_typeII_savings hg0 hg hη
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [hall] with x hx
  intro H M hH hh hmlo hmhi a b w ha hb hw
  have hsum := hx H M hH hh hmlo hmhi a b ha hb
  simp only [typeIISum, zero_mul, zero_add, add_zero] at hsum
  apply le_trans (norm_sum_le _ _)
  apply le_trans _ hsum
  apply sum_le_sum
  intro h _
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw h)

end RivatSargos2001
