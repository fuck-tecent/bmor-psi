import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiRoughSieve

/-!
Path A (`BfiRoughTypeI`): Unconditional `P₀`-rough Type I bound for BFI `4/7 - ε`
(`sum_divisors_card_sq_div_le` and `typeI_rough_sum_bound`).
-/

namespace Bfi47

open Finset ArithmeticFunction Filter OAI.LargePrimeGaps
open scoped BigOperators Classical

noncomputable section

/-! ### 3. Unconditional `P₀`-rough Type I bound for BFI `4/7 - ε` -/

/-- Elementary reciprocal bound `∑_{m ≤ M} τ(m)^2 / m ≤ (1 + log X)^4` for `M ≤ X`. -/
theorem sum_divisors_card_sq_div_le {X M : ℕ} (hX : 1 ≤ X) (hMX : M ≤ X) :
    ∑ m ∈ Finset.Icc 1 M, (m.divisors.card : ℝ) ^ 2 / (m : ℝ) ≤
      2 * ((Nat.log 2 X + 1 : ℕ) : ℝ) * (1 + Real.log (X : ℝ)) ^ 4 := by
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have h1 : ∑ m ∈ Finset.Icc 1 M, (m.divisors.card : ℝ) ^ 2 / (m : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ 4 := by
    calc ∑ m ∈ Finset.Icc 1 M, (m.divisors.card : ℝ) ^ 2 / (m : ℝ)
        ≤ ∑ m ∈ Finset.Icc 1 M, ((divisorMultiplicity 4 m : ℕ) : ℝ) / (m : ℝ) :=
          Finset.sum_le_sum fun m _ => div_le_div_of_nonneg_right (by exact_mod_cast divisors_card_sq_le_tau4 m) (Nat.cast_nonneg m)
      _ ≤ ∑ m ∈ Finset.Icc 1 X, ((divisorMultiplicity 4 m : ℕ) : ℝ) / (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hMX) fun _ _ _ => by positivity
      _ ≤ (1 + Real.log (X : ℝ)) ^ 4 :=
          (sum_divisorMultiplicity_reciprocal_le 4 X).trans
            (pow_le_pow_left₀ (harmonic_real_nonneg X) (harmonic_le_one_add_log X) 4)
  have hge1 : (1 : ℝ) ≤ 2 * ((Nat.log 2 X + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    linarith
  exact h1.trans (le_mul_of_one_le_left (by positivity) hge1)

set_option maxHeartbeats 800000 in
/-- Unconditional `P₀`-rough Type I bound for BFI `4/7 - ε`: for `M ≤ 64 X^(3/7 + ε/4)`,
`Q ≤ X^(4/7 - ε)`, `‖α m‖ ≤ τ(m)^2 * (1 + log X)`, `2 ≤ P₀ ≤ (log X)^B_P`, `2^v ≤ 96 (log X)^B_v`,
the `P₀`-rough Type I error sum over odd coprime `d' ≤ Q` is `≤ X / (log X)^A_out`. -/
theorem typeI_rough_sum_bound (a : ℤ) {ε A_out B_v B_P : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) (hA : 1 ≤ A_out) (hBv : 0 < B_v) (hBP : 1 ≤ B_P) :
    ∃ X₀ : ℝ, Real.exp 20 ≤ X₀ ∧
      ∀ (v X Q M K₁ K₂ P₀ : ℕ)
        (χ : DirichletCharacter ℂ (2 ^ v)) (α : ℕ → ℂ) (w : ℕ → ℝ) (lam : ℕ → ℝ),
        X₀ ≤ (X : ℝ) → Q ≤ X → M ≤ X → 1 ≤ K₁ → K₂ ≤ X →
        2 ≤ P₀ → (P₀ : ℝ) ≤ (Real.log (X : ℝ)) ^ B_P →
        ((2 ^ v : ℕ) : ℝ) ≤ 96 * (Real.log (X : ℝ)) ^ B_v →
        (M : ℝ) ≤ 64 * (X : ℝ) ^ ((3 : ℝ) / 7 + ε / 4) →
        (Q : ℝ) ≤ (X : ℝ) ^ ((4 : ℝ) / 7 - ε) →
        (∀ m, m ∉ Finset.Icc 1 M → α m = 0) →
        (∀ m, ‖α m‖ ≤ (m.divisors.card : ℝ) ^ 2 * (1 + Real.log (X : ℝ))) →
        (∀ k, 0 ≤ w k) → Monotone w → w K₂ ≤ 1 + Real.log (X : ℝ) →
        (∀ d, |lam d| ≤ 1) →
        let g : ℕ → ℂ := fun k =>
          if k ∈ Finset.Icc K₁ K₂ ∧ IsRough P₀ k then χ (k : ZMod (2 ^ v)) * (w k : ℂ) else 0
        ‖∑ d' ∈ (Finset.Icc 1 Q).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs),
            (lam d' : ℂ) * centeredErrZ a X d' (dirConv α g)‖ ≤
          (X : ℝ) / (Real.log (X : ℝ)) ^ A_out := by
  obtain ⟨Cdiv, hCdiv_pos, hdiv⟩ := exists_divisors_card_le_rpow (η := ε / 40) (by positivity)
  let E_b : ℝ := A_out + 16
  obtain ⟨X_b, _, hBonf⟩ := exists_bonf_param B_P E_b (ε / 100) (by linarith) (by positivity) (by positivity)
  have hev : ∀ᶠ x : ℝ in atTop,
      X_b ≤ x ∧ Real.exp 20 ≤ x ∧
      (64 * Cdiv ^ 2 * (1 + Cdiv)) * (96 * (Real.log x) ^ B_v) * (1 + Real.log x) ^ 2 * (Real.log x) ^ A_out ≤
        (1 / 2 : ℝ) * x ^ (ε / 2) ∧
      64 * Cdiv ^ 2 * (1 + Real.log x) ^ 2 * (Real.log x) ^ A_out ≤ (1 / 4 : ℝ) * x ^ (ε / 2) ∧
      160 * (1 + Real.log x) ^ 9 ≤ (1 / 4 : ℝ) * (Real.log x) ^ (16 : ℝ) := by
    have h1 : ∀ᶠ x : ℝ in atTop, X_b ≤ x := eventually_ge_atTop _
    have h2 : ∀ᶠ x : ℝ in atTop, Real.exp 20 ≤ x := eventually_ge_atTop _
    have h3 : ∀ᶠ x : ℝ in atTop,
        (64 * Cdiv ^ 2 * (1 + Cdiv)) * (96 * (Real.log x) ^ B_v) * (1 + Real.log x) ^ 2 * (Real.log x) ^ A_out ≤
          (1 / 2 : ℝ) * x ^ (ε / 2) := by
      let C1 := 64 * Cdiv ^ 2 * (1 + Cdiv) * 96 * 4
      have ho := (isLittleO_log_rpow_rpow_atTop (B_v + A_out + 2) (show 0 < ε / 2 by positivity)).bound
        (show 0 < 1 / (2 * C1) by positivity)
      filter_upwards [ho, eventually_ge_atTop (Real.exp 20)] with x hx hx20
      have hlogx : 20 ≤ Real.log x := by rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos 20) hx20
      have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 20) hx20
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hx
      have h1l : (1 + Real.log x) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by nlinarith
      have hpow : (Real.log x) ^ B_v * (Real.log x) ^ 2 * (Real.log x) ^ A_out =
          (Real.log x) ^ (B_v + A_out + 2) := by
        rw [← Real.rpow_natCast (Real.log x) 2, ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
        congr 1; push_cast; ring
      have hle1 : (64 * Cdiv ^ 2 * (1 + Cdiv)) * (96 * (Real.log x) ^ B_v) * (1 + Real.log x) ^ 2 * (Real.log x) ^ A_out ≤
          C1 * (Real.log x) ^ (B_v + A_out + 2) := by
        rw [← hpow]; dsimp only [C1]
        have hm := mul_le_mul_of_nonneg_left h1l (show (0 : ℝ) ≤ (64 * Cdiv ^ 2 * (1 + Cdiv)) * (96 * (Real.log x) ^ B_v) by positivity)
        have hm2 := mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Real.log x) A_out)
        linarith only [hm2]
      have hm3 := mul_le_mul_of_nonneg_left hx (show (0 : ℝ) ≤ C1 by positivity)
      have hs : C1 * (1 / (2 * C1) * x ^ (ε / 2)) = (1 / 2 : ℝ) * x ^ (ε / 2) := by field_simp [show C1 ≠ 0 by positivity]
      linarith only [hle1, hm3, hs]
    have h4 : ∀ᶠ x : ℝ in atTop,
        64 * Cdiv ^ 2 * (1 + Real.log x) ^ 2 * (Real.log x) ^ A_out ≤ (1 / 4 : ℝ) * x ^ (ε / 2) := by
      let C2 := 256 * Cdiv ^ 2
      have ho := (isLittleO_log_rpow_rpow_atTop (A_out + 2) (show 0 < ε / 2 by positivity)).bound
        (show 0 < 1 / (4 * C2) by positivity)
      filter_upwards [ho, eventually_ge_atTop (Real.exp 20)] with x hx hx20
      have hlogx : 20 ≤ Real.log x := by rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos 20) hx20
      have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 20) hx20
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hx
      have h1l : (1 + Real.log x) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by nlinarith
      have hpow : (Real.log x) ^ 2 * (Real.log x) ^ A_out = (Real.log x) ^ (A_out + 2) := by
        rw [← Real.rpow_natCast (Real.log x) 2, ← Real.rpow_add (by linarith)]; congr 1; push_cast; ring
      have hle1 : 64 * Cdiv ^ 2 * (1 + Real.log x) ^ 2 * (Real.log x) ^ A_out ≤ C2 * (Real.log x) ^ (A_out + 2) := by
        rw [← hpow]; dsimp only [C2]
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1l (by positivity : (0 : ℝ) ≤ 64 * Cdiv ^ 2))
          (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Real.log x) A_out)
        linarith only [hm]
      have hm3 := mul_le_mul_of_nonneg_left hx (show (0 : ℝ) ≤ C2 by positivity)
      have hs : C2 * (1 / (4 * C2) * x ^ (ε / 2)) = (1 / 4 : ℝ) * x ^ (ε / 2) := by field_simp [show C2 ≠ 0 by positivity]
      linarith only [hle1, hm3, hs]
    have h5 : ∀ᶠ x : ℝ in atTop, 160 * (1 + Real.log x) ^ 9 ≤ (1 / 4 : ℝ) * (Real.log x) ^ (16 : ℝ) := by
      filter_upwards [eventually_ge_atTop (Real.exp 20)] with x hx20
      have hlogx : 20 ≤ Real.log x := by rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos 20) hx20
      have h16 : (Real.log x) ^ (16 : ℝ) = (Real.log x) ^ 16 := by exact_mod_cast Real.rpow_natCast (Real.log x) 16
      rw [h16]
      have h1l : (1 + Real.log x) ^ 9 ≤ (2 * Real.log x) ^ 9 := pow_le_pow_left₀ (by linarith) (by linarith) 9
      have hpow : (Real.log x) ^ 16 = (Real.log x) ^ 7 * (Real.log x) ^ 9 := by ring
      have h7 : (327680 : ℝ) ≤ (Real.log x) ^ 7 := by
        calc (327680 : ℝ) ≤ (20 : ℝ) ^ 7 := by norm_num
          _ ≤ (Real.log x) ^ 7 := pow_le_pow_left₀ (by norm_num) hlogx 7
      have h29 : 160 * (2 * Real.log x) ^ 9 = 81920 * (Real.log x) ^ 9 := by ring
      rw [hpow]
      nlinarith [h1l, h7, h29, pow_nonneg (by linarith : (0 : ℝ) ≤ Real.log x) 9]
    filter_upwards [h1, h2, h3, h4, h5] with x hx1 hx2 hx3 hx4 hx5 using ⟨hx1, hx2, hx3, hx4, hx5⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  refine ⟨max X₀ (Real.exp 20), le_max_right _ _, ?_⟩
  intro v X Q M K₁ K₂ P₀ χ α w lam hXX₀ hQX hMX hK₁ hK₂X hP2 hPle hv_le hMpow hQpow hα_supp hα_norm hw_nn hw_mono hwK₂ hlam g
  obtain ⟨hXXb, hXe20, hdom1, hdom2, hdom3⟩ := hX₀ (X : ℝ) ((le_max_left _ _).trans hXX₀)
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 20) hXe20
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by linarith [Real.add_one_lt_exp (show (20 : ℝ) ≠ 0 by norm_num)]
  have hX_ge2 : 2 ≤ X := by exact_mod_cast (show (2 : ℝ) ≤ (X : ℝ) by linarith [Real.add_one_lt_exp (show (20 : ℝ) ≠ 0 by norm_num)])
  have hlogX_ge20 : 20 ≤ Real.log (X : ℝ) := by
    rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos 20) hXe20
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  obtain ⟨R, _, hcard_b, _, htail_b⟩ := hBonf X P₀ hXXb hP2 hPle
  let Dset := (Finset.Icc 1 Q).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs)
  let Err : ℕ → ℝ := fun k => bonfUpper P₀ R k - (if IsRough P₀ k then 1 else 0)
  let g_s (s : Finset ℕ) : ℕ → ℂ := fun k =>
    if k ∈ Finset.Icc K₁ K₂ ∧ sqfProd s ∣ k then χ (k : ZMod (2 ^ v)) * (w k : ℂ) else 0
  let g_err : ℕ → ℂ := fun k =>
    if k ∈ Finset.Icc K₁ K₂ then (Err k : ℂ) * (χ (k : ZMod (2 ^ v)) * (w k : ℂ)) else 0
  have hg_decomp : ∀ k, g k = (∑ s ∈ smoothSqf P₀ (2 * R), (((-1 : ℝ) ^ s.card : ℝ) : ℂ) * g_s s k) - g_err k := by
    intro k; dsimp only [g, g_s, g_err, Err]
    by_cases hkI : k ∈ Finset.Icc K₁ K₂
    · rw [ite_eq_left hkI]
      have hbonf_k : ∑ s ∈ smoothSqf P₀ (2 * R), (((-1 : ℝ) ^ s.card : ℝ) : ℂ) *
            (if k ∈ Finset.Icc K₁ K₂ ∧ sqfProd s ∣ k then χ (k : ZMod (2 ^ v)) * (w k : ℂ) else 0) =
          (bonfUpper P₀ R k : ℂ) * (χ (k : ZMod (2 ^ v)) * (w k : ℂ)) := by
        unfold bonfUpper; rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hd : sqfProd s ∣ k
        · rw [ite_eq_left ⟨hkI, hd⟩, ite_eq_left hd]; push_cast; ring
        · rw [ite_eq_right (fun h => hd h.2), ite_eq_right hd]; push_cast; ring
      rw [hbonf_k]
      by_cases hkr : IsRough P₀ k
      · rw [ite_eq_left ⟨hkI, hkr⟩, ite_eq_left hkr]; push_cast; ring
      · rw [ite_eq_right (fun h => hkr h.2), ite_eq_right hkr]; push_cast; ring
    · rw [ite_eq_right (fun h => hkI h.1), ite_eq_right hkI, sub_zero]
      symm; refine Finset.sum_eq_zero fun s _ => ?_
      rw [ite_eq_right (fun h => hkI h.1), mul_zero]
  have hconv_decomp : ∀ n, dirConv α g n =
      (∑ s ∈ smoothSqf P₀ (2 * R), (((-1 : ℝ) ^ s.card : ℝ) : ℂ) * dirConv α (g_s s) n) - dirConv α g_err n := by
    intro n; unfold dirConv
    simp_rw [hg_decomp, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => by refine Finset.sum_congr rfl fun p _ => by ring
  have hsum_decomp :
      ∑ d' ∈ Dset, (lam d' : ℂ) * centeredErrZ a X d' (dirConv α g) =
      (∑ s ∈ smoothSqf P₀ (2 * R), (((-1 : ℝ) ^ s.card : ℝ) : ℂ) *
        ∑ d' ∈ Dset, (lam d' : ℂ) * centeredErrZ a X d' (dirConv α (g_s s))) -
      ∑ d' ∈ Dset, (lam d' : ℂ) * centeredErrZ a X d' (dirConv α g_err) := by
    have hpt : ∀ d' ∈ Dset,
        (lam d' : ℂ) * centeredErrZ a X d' (dirConv α g) =
        (∑ s ∈ smoothSqf P₀ (2 * R), (((-1 : ℝ) ^ s.card : ℝ) : ℂ) *
          ((lam d' : ℂ) * centeredErrZ a X d' (dirConv α (g_s s)))) -
        (lam d' : ℂ) * centeredErrZ a X d' (dirConv α g_err) := by
      intro d' _
      rw [centeredErrZ_congr (fun n _ => hconv_decomp n), centeredErrZ_sub, mul_sub]
      congr 1
      have hlin : centeredErrZ a X d' (fun n => ∑ s ∈ smoothSqf P₀ (2 * R), (((-1 : ℝ) ^ s.card : ℝ) : ℂ) * dirConv α (g_s s) n) =
          ∑ s ∈ smoothSqf P₀ (2 * R), (((-1 : ℝ) ^ s.card : ℝ) : ℂ) * centeredErrZ a X d' (dirConv α (g_s s)) := by
        unfold centeredErrZ
        simp_rw [Finset.sum_comm (s := (Finset.Icc 1 X).filter _), ← Finset.mul_sum]
        rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hlin, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]
  rw [hsum_decomp]
  refine (norm_sub_le _ _).trans ?_
  have hsum_α : ∑ m ∈ Finset.Icc 1 M, ‖α m‖ ≤
      64 * Cdiv ^ 2 * (X : ℝ) ^ ((3 : ℝ) / 7 + 3 * ε / 10) * (1 + Real.log (X : ℝ)) := by
    have hpt : ∀ m ∈ Finset.Icc 1 M, ‖α m‖ ≤ Cdiv ^ 2 * (X : ℝ) ^ (ε / 20) * (1 + Real.log (X : ℝ)) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmx : (m : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2.trans hMX
      have hd : (m.divisors.card : ℝ) ≤ Cdiv * (X : ℝ) ^ (ε / 40) :=
        (hdiv m hm1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hmx (by positivity)) hCdiv_pos.le)
      have hd2 : (m.divisors.card : ℝ) ^ 2 ≤ Cdiv ^ 2 * (X : ℝ) ^ (ε / 20) := by
        calc (m.divisors.card : ℝ) ^ 2 ≤ (Cdiv * (X : ℝ) ^ (ε / 40)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2
          _ = Cdiv ^ 2 * ((X : ℝ) ^ (ε / 40)) ^ 2 := by ring
          _ = Cdiv ^ 2 * (X : ℝ) ^ (ε / 20) := by
              rw [← Real.rpow_natCast ((X : ℝ) ^ (ε / 40)) 2, ← Real.rpow_mul hXpos.le]; congr 2; push_cast; ring
      exact (hα_norm m).trans (mul_le_mul_of_nonneg_right hd2 (by positivity))
    calc ∑ m ∈ Finset.Icc 1 M, ‖α m‖
        ≤ ∑ _m ∈ Finset.Icc 1 M, (Cdiv ^ 2 * (X : ℝ) ^ (ε / 20) * (1 + Real.log (X : ℝ))) := Finset.sum_le_sum hpt
      _ = (M : ℝ) * (Cdiv ^ 2 * (X : ℝ) ^ (ε / 20) * (1 + Real.log (X : ℝ))) := by simp [Nat.card_Icc]
      _ ≤ (64 * (X : ℝ) ^ ((3 : ℝ) / 7 + ε / 4)) * (Cdiv ^ 2 * (X : ℝ) ^ (ε / 20) * (1 + Real.log (X : ℝ))) :=
          mul_le_mul_of_nonneg_right hMpow (by positivity)
      _ = 64 * Cdiv ^ 2 * ((X : ℝ) ^ ((3 : ℝ) / 7 + ε / 4) * (X : ℝ) ^ (ε / 20)) * (1 + Real.log (X : ℝ)) := by ring
      _ = 64 * Cdiv ^ 2 * (X : ℝ) ^ ((3 : ℝ) / 7 + 3 * ε / 10) * (1 + Real.log (X : ℝ)) := by
          rw [← Real.rpow_add hXpos]; congr 3; ring
  have hcard_D : (Dset.card : ℝ) ≤ (X : ℝ) ^ ((4 : ℝ) / 7 - ε) := by
    have hc : Dset.card ≤ Q := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    exact (by exact_mod_cast hc : (Dset.card : ℝ) ≤ (Q : ℝ)).trans hQpow
  -- Part 1: Main Bonferroni sum (`s ∈ smoothSqf P₀ (2 R)`) via `norm_centeredErrZ_typeI_box_le`!
  have hPart1 :
      ‖∑ s ∈ smoothSqf P₀ (2 * R), (((-1 : ℝ) ^ s.card : ℝ) : ℂ) *
        ∑ d' ∈ Dset, (lam d' : ℂ) * centeredErrZ a X d' (dirConv α (g_s s))‖ ≤
      (1 / 2 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_out) := by
    have hper_s : ∀ s ∈ smoothSqf P₀ (2 * R),
        ‖(((-1 : ℝ) ^ s.card : ℝ) : ℂ) * ∑ d' ∈ Dset, (lam d' : ℂ) * centeredErrZ a X d' (dirConv α (g_s s))‖ ≤
        (64 * Cdiv ^ 2 * (1 + Cdiv)) * ((2 ^ v : ℕ) : ℝ) * (X : ℝ) ^ (1 - 3 * ε / 5) * (1 + Real.log (X : ℝ)) ^ 2 := by
      intro s hs
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      let d_s := sqfProd s
      have hds_pos : 1 ≤ d_s := sqfProd_pos (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)
      let K₁' := (K₁ + d_s - 1) / d_s
      let K₂' := K₂ / d_s
      have hK₁'_ge1 : 1 ≤ K₁' := Nat.div_pos (by omega) hds_pos
      let α_s : ℕ → ℂ := fun m' => if d_s ∣ m' then α (m' / d_s) * χ (d_s : ZMod (2 ^ v)) else 0
      let g_s' : ℕ → ℂ := fun k' => if k' ∈ Finset.Icc K₁' K₂' then χ (k' : ZMod (2 ^ v)) * (w (d_s * k') : ℂ) else 0
      have hconv_eq : ∀ n, dirConv α (g_s s) n = dirConv α_s g_s' n := by
        intro n; unfold dirConv
        have hL : ∑ p ∈ n.divisorsAntidiagonal, α p.1 * g_s s p.2 =
            ∑ p ∈ n.divisorsAntidiagonal.filter (fun p => d_s ∣ p.2), α p.1 * g_s s p.2 := by
          symm; refine Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ _) (fun p hp => ?_) (fun _ _ => rfl)
          have hnd : ¬ d_s ∣ p.2 := fun h => (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, h⟩)
          dsimp only [g_s]; rw [ite_eq_right (fun h => hnd h.2), mul_zero]
        have hR : ∑ p ∈ n.divisorsAntidiagonal, α_s p.1 * g_s' p.2 =
            ∑ p ∈ n.divisorsAntidiagonal.filter (fun p => d_s ∣ p.1), α_s p.1 * g_s' p.2 := by
          symm; refine Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ _) (fun p hp => ?_) (fun _ _ => rfl)
          have hnd : ¬ d_s ∣ p.1 := fun h => (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, h⟩)
          dsimp only [α_s]; rw [ite_eq_right hnd, zero_mul]
        rw [hL, hR]
        refine Finset.sum_bij (fun p _ => (p.1 * d_s, p.2 / d_s)) ?_ ?_ ?_ ?_
        · intro p hp
          obtain ⟨hpa, hdp⟩ := Finset.mem_filter.mp hp
          obtain ⟨hmul, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hpa
          refine Finset.mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨?_, hn0⟩, dvd_mul_left d_s p.1⟩
          rw [mul_assoc, Nat.mul_div_cancel' hdp, hmul]
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 : p₁.1 * d_s = p₂.1 * d_s := congrArg Prod.fst heq
          have h2 : p₁.2 / d_s = p₂.2 / d_s := congrArg Prod.snd heq
          have hd1 := (Finset.mem_filter.mp hp₁).2
          have hd2 := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext (Nat.eq_of_mul_eq_mul_right hds_pos h1)
            (by rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, h2])
        · intro q hq
          obtain ⟨hqa, hdq⟩ := Finset.mem_filter.mp hq
          obtain ⟨hmul, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hqa
          refine ⟨(q.1 / d_s, d_s * q.2), Finset.mem_filter.mpr
            ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨?_, hn0⟩, dvd_mul_right d_s q.2⟩, ?_⟩
          · rw [← mul_assoc, Nat.div_mul_cancel hdq, hmul]
          · exact Prod.ext (Nat.div_mul_cancel hdq) (Nat.mul_div_cancel_left q.2 hds_pos)
        · intro p hp
          have hdp := (Finset.mem_filter.mp hp).2
          dsimp only [g_s, α_s, g_s']
          rw [ite_eq_left (dvd_mul_left d_s p.1), Nat.mul_div_cancel p.1 hds_pos, Nat.mul_div_cancel' hdp]
          have hI_iff : p.2 ∈ Finset.Icc K₁ K₂ ↔ p.2 / d_s ∈ Finset.Icc K₁' K₂' := by
            obtain ⟨k', hk'⟩ := hdp
            rw [hk', Nat.mul_div_cancel_left k' hds_pos]
            simp only [Finset.mem_Icc, K₁', K₂']
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨?_, (Nat.le_div_iff_mul_le hds_pos).mpr (by linarith [mul_comm d_s k'])⟩
              rw [Nat.div_le_iff_le_mul_add_pred hds_pos, Nat.add_sub_assoc hds_pos]; linarith [mul_comm d_s k']
            · rintro ⟨h1, h2⟩
              have h1' := (Nat.div_le_iff_le_mul_add_pred hds_pos).mp h1
              rw [Nat.add_sub_assoc hds_pos] at h1'
              have h2' := (Nat.le_div_iff_mul_le hds_pos).mp h2
              exact ⟨by linarith [mul_comm d_s k'], by linarith [mul_comm d_s k']⟩
          by_cases hkI : p.2 ∈ Finset.Icc K₁ K₂
          · rw [ite_eq_left ⟨hkI, hdp⟩, ite_eq_left (hI_iff.mp hkI)]
            have hpeq : d_s * (p.2 / d_s) = p.2 := Nat.mul_div_cancel' hdp
            have hchi : χ (p.2 : ZMod (2 ^ v)) = χ (d_s : ZMod (2 ^ v)) * χ ((p.2 / d_s : ℕ) : ZMod (2 ^ v)) := by
              rw [← map_mul, ← Nat.cast_mul, hpeq]
            rw [hchi]; ring
          · rw [ite_eq_right (fun h => hkI h.1), ite_eq_right (fun h => hkI (hI_iff.mpr h))]; ring
      have hαs_supp : ∀ m', m' ∉ Finset.Icc 1 (M * d_s) → α_s m' = 0 := by
        intro m' hm'
        dsimp only [α_s]
        by_cases hd : d_s ∣ m'
        · rw [ite_eq_left hd]
          have hnot : m' / d_s ∉ Finset.Icc 1 M := by
            intro hI; apply hm'
            obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hI
            have hmul : d_s * (m' / d_s) = m' := Nat.mul_div_cancel' hd
            exact Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩
          rw [hα_supp _ hnot, zero_mul]
        · rw [ite_eq_right hd]
      have hsum_αs : ∑ m' ∈ Finset.Icc 1 (M * d_s), ‖α_s m'‖ ≤ ∑ m ∈ Finset.Icc 1 M, ‖α m‖ := by
        have hfilt : ∑ m' ∈ Finset.Icc 1 (M * d_s), ‖α_s m'‖ =
            ∑ m' ∈ (Finset.Icc 1 (M * d_s)).filter (fun m' => d_s ∣ m'), ‖α_s m'‖ := by
          symm; refine Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ _) (fun m' hm' => ?_) (fun _ _ => rfl)
          have hnd : ¬ d_s ∣ m' := fun h => (Finset.mem_sdiff.mp hm').2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hm').1, h⟩)
          dsimp only [α_s]; rw [ite_eq_right hnd, norm_zero]
        rw [hfilt]
        have hbij : ∑ m' ∈ (Finset.Icc 1 (M * d_s)).filter (fun m' => d_s ∣ m'), ‖α_s m'‖ =
            ∑ m ∈ Finset.Icc 1 M, ‖α m * χ (d_s : ZMod (2 ^ v))‖ := by
          refine Finset.sum_bij (fun m' _ => m' / d_s) ?_ ?_ ?_ ?_
          · intro m' hm'
            obtain ⟨hI, hd⟩ := Finset.mem_filter.mp hm'
            have hle_m : m' ≤ d_s * M := by linarith [mul_comm M d_s, (Finset.mem_Icc.mp hI).2]
            exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hI).1 hd) hds_pos,
              Nat.div_le_of_le_mul hle_m⟩
          · intro m₁ hm₁ m₂ hm₂ h
            rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hm₁).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp hm₂).2, h]
          · intro m hm
            obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
            exact ⟨d_s * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hds_pos h1, by nlinarith⟩,
              dvd_mul_right d_s m⟩, Nat.mul_div_cancel_left m hds_pos⟩
          · intro m' hm'
            dsimp only [α_s]; rw [ite_eq_left (Finset.mem_filter.mp hm').2]
        rw [hbij]
        refine Finset.sum_le_sum fun m _ => ?_
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
      have hwK2' : w (d_s * K₂') ≤ 1 + Real.log (X : ℝ) := (hw_mono (Nat.mul_div_le K₂ d_s)).trans hwK₂
      have hterm_d : ∀ d' ∈ Dset,
          ‖(lam d' : ℂ) * centeredErrZ a X d' (dirConv α (g_s s))‖ ≤
          ((2 ^ v : ℕ) : ℝ) * (1 + Cdiv) * (X : ℝ) ^ (ε / 40) * (1 + Real.log (X : ℝ)) *
            (64 * Cdiv ^ 2 * (X : ℝ) ^ ((3 : ℝ) / 7 + 3 * ε / 10) * (1 + Real.log (X : ℝ))) := by
        intro d' hd'
        obtain ⟨hdI, hodd, hcop⟩ := Finset.mem_filter.mp hd'
        have hd1 : 1 ≤ d' := (Finset.mem_Icc.mp hdI).1
        have hdX : (d' : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hdI).2.trans hQX
        have hphi1 : (1 : ℝ) ≤ (Nat.totient d' : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
        have h1plus : 1 + (d'.divisors.card : ℝ) / (Nat.totient d' : ℝ) ≤ (1 + Cdiv) * (X : ℝ) ^ (ε / 40) := by
          have htau := (div_le_self (Nat.cast_nonneg _) hphi1).trans
            ((hdiv d' hd1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hdX (by positivity)) hCdiv_pos.le))
          have hge1 : 1 ≤ (X : ℝ) ^ (ε / 40) := Real.one_le_rpow hX1 (by positivity)
          linarith
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, centeredErrZ_congr (fun n _ => hconv_eq n)]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hlam d')).trans ?_
        refine (norm_centeredErrZ_typeI_box_le hd1 hodd hcop hK₁'_ge1 χ α_s hαs_supp (fun k' => hw_nn _)
          (fun a b hab => hw_mono (Nat.mul_le_mul_left d_s hab))).trans ?_
        have hstep1 : ((2 ^ v : ℕ) : ℝ) * (1 + (d'.divisors.card : ℝ) / (Nat.totient d' : ℝ)) * w (d_s * K₂') ≤
            ((2 ^ v : ℕ) : ℝ) * (1 + Cdiv) * (X : ℝ) ^ (ε / 40) * (1 + Real.log (X : ℝ)) := by
          have ha' := mul_le_mul_of_nonneg_left h1plus (by positivity : (0 : ℝ) ≤ ((2 ^ v : ℕ) : ℝ))
          have hb' := mul_le_mul ha' hwK2' (hw_nn _) (by positivity)
          linarith
        exact mul_le_mul hstep1 (hsum_αs.trans hsum_α) (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      calc ‖∑ d' ∈ Dset, (lam d' : ℂ) * centeredErrZ a X d' (dirConv α (g_s s))‖
          ≤ ∑ d' ∈ Dset, ‖(lam d' : ℂ) * centeredErrZ a X d' (dirConv α (g_s s))‖ := norm_sum_le _ _
        _ ≤ (Dset.card : ℝ) * (((2 ^ v : ℕ) : ℝ) * (1 + Cdiv) * (X : ℝ) ^ (ε / 40) * (1 + Real.log (X : ℝ)) *
              (64 * Cdiv ^ 2 * (X : ℝ) ^ ((3 : ℝ) / 7 + 3 * ε / 10) * (1 + Real.log (X : ℝ)))) := by
            exact (Finset.sum_le_sum hterm_d).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
        _ ≤ (X : ℝ) ^ ((4 : ℝ) / 7 - ε) * (((2 ^ v : ℕ) : ℝ) * (1 + Cdiv) * (X : ℝ) ^ (ε / 40) * (1 + Real.log (X : ℝ)) *
              (64 * Cdiv ^ 2 * (X : ℝ) ^ ((3 : ℝ) / 7 + 3 * ε / 10) * (1 + Real.log (X : ℝ)))) :=
            mul_le_mul_of_nonneg_right hcard_D (by positivity)
        _ = (64 * Cdiv ^ 2 * (1 + Cdiv)) * ((2 ^ v : ℕ) : ℝ) *
              ((X : ℝ) ^ ((4 : ℝ) / 7 - ε) * (X : ℝ) ^ (ε / 40) * (X : ℝ) ^ ((3 : ℝ) / 7 + 3 * ε / 10)) *
              (1 + Real.log (X : ℝ)) ^ 2 := by ring
        _ ≤ (64 * Cdiv ^ 2 * (1 + Cdiv)) * ((2 ^ v : ℕ) : ℝ) * (X : ℝ) ^ (1 - 3 * ε / 5) *
              (1 + Real.log (X : ℝ)) ^ 2 := by
            have hpow : (X : ℝ) ^ ((4 : ℝ) / 7 - ε) * (X : ℝ) ^ (ε / 40) * (X : ℝ) ^ ((3 : ℝ) / 7 + 3 * ε / 10) ≤
                (X : ℝ) ^ (1 - 3 * ε / 5) := by
              rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
              exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
            gcongr
    have hX_split : (X : ℝ) ^ (ε / 100) * (X : ℝ) ^ (1 - 3 * ε / 5) ≤ (X : ℝ) / (X : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_add hXpos, le_div_iff₀ (by positivity), ← Real.rpow_add hXpos]
      exact (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)).trans_eq (Real.rpow_one _)
    calc ‖∑ s ∈ smoothSqf P₀ (2 * R), (((-1 : ℝ) ^ s.card : ℝ) : ℂ) *
            ∑ d' ∈ Dset, (lam d' : ℂ) * centeredErrZ a X d' (dirConv α (g_s s))‖
        ≤ ((smoothSqf P₀ (2 * R)).card : ℝ) *
            ((64 * Cdiv ^ 2 * (1 + Cdiv)) * ((2 ^ v : ℕ) : ℝ) * (X : ℝ) ^ (1 - 3 * ε / 5) * (1 + Real.log (X : ℝ)) ^ 2) :=
          (norm_sum_le _ _).trans ((Finset.sum_le_sum hper_s).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
      _ ≤ (X : ℝ) ^ (ε / 100) *
            ((64 * Cdiv ^ 2 * (1 + Cdiv)) * (96 * (Real.log (X : ℝ)) ^ B_v) * (X : ℝ) ^ (1 - 3 * ε / 5) * (1 + Real.log (X : ℝ)) ^ 2) := by gcongr
      _ = ((X : ℝ) ^ (ε / 100) * (X : ℝ) ^ (1 - 3 * ε / 5)) *
            ((64 * Cdiv ^ 2 * (1 + Cdiv)) * (96 * (Real.log (X : ℝ)) ^ B_v) * (1 + Real.log (X : ℝ)) ^ 2) := by ring
      _ ≤ ((X : ℝ) / (X : ℝ) ^ (ε / 2)) *
            (((1 / 2 : ℝ) * (X : ℝ) ^ (ε / 2)) / (Real.log (X : ℝ)) ^ A_out) := by
          refine mul_le_mul hX_split ((le_div_iff₀ (by positivity)).mpr hdom1) (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_out) := by
          field_simp [show (X : ℝ) ^ (ε / 2) ≠ 0 by positivity, show (Real.log (X : ℝ)) ^ A_out ≠ 0 by positivity]
  -- Part 2: Bonferroni error `g_err` (`0 ≤ Err k ≤ ∑_{s ∈ smoothSqfEq P₀ (2 R)} 1_{sqfProd s ∣ k}`)!
  have hPart2 :
      ‖∑ d' ∈ Dset, (lam d' : ℂ) * centeredErrZ a X d' (dirConv α g_err)‖ ≤
      (1 / 2 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_out) := by
    have hper_d : ∀ d' ∈ Dset,
        ‖(lam d' : ℂ) * centeredErrZ a X d' (dirConv α g_err)‖ ≤
        (1 + Real.log (X : ℝ)) *
          ((X : ℝ) * ((1 : ℝ) / (d' : ℝ) + (1 : ℝ) / (Nat.totient d' : ℝ)) *
            (∑ m ∈ Finset.Icc 1 M, ‖α m‖ / (m : ℝ)) * (∑ s ∈ smoothSqfEq P₀ (2 * R), (1 : ℝ) / (sqfProd s : ℝ)) +
           (∑ m ∈ Finset.Icc 1 M, ‖α m‖) * ((smoothSqfEq P₀ (2 * R)).card : ℝ)) := by
      intro d' hd'
      obtain ⟨hdI, _, hcop_da⟩ := Finset.mem_filter.mp hd'
      have hd1 : 1 ≤ d' := (Finset.mem_Icc.mp hdI).1
      have hphi_pos : (0 : ℝ) < (Nat.totient d' : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hlam d')).trans ?_
      unfold centeredErrZ
      rw [sum_conv_filter_eq _ α g_err hα_supp, sum_conv_filter_eq _ α g_err hα_supp,
        div_eq_inv_mul, ← one_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hper_m : ∀ m ∈ Finset.Icc 1 M,
          ‖α m * ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k : ℕ => ((d' : ℤ) ∣ (((m * k : ℕ) : ℤ) - a))), g_err k -
            (1 : ℂ) / (Nat.totient d' : ℂ) *
              (α m * ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k : ℕ => Nat.Coprime (m * k) d'), g_err k)‖ ≤
          (1 + Real.log (X : ℝ)) * ‖α m‖ *
            ∑ s ∈ smoothSqfEq P₀ (2 * R),
              ((X : ℝ) / (m : ℝ) * ((1 : ℝ) / (d' : ℝ) + (1 : ℝ) / (Nat.totient d' : ℝ)) * ((1 : ℝ) / (sqfProd s : ℝ)) + 1) := by
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hErr_pt : ∀ k ∈ Finset.Icc 1 (X / m),
            ‖g_err k‖ ≤ (1 + Real.log (X : ℝ)) * ∑ s ∈ smoothSqfEq P₀ (2 * R), (if sqfProd s ∣ k then (1 : ℝ) else 0) := by
          intro k hk
          dsimp only [g_err]
          by_cases hkI : k ∈ Finset.Icc K₁ K₂
          · rw [ite_eq_left hkI, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            obtain ⟨hE0, hEhi⟩ := bonfUpper_sub_rough_bounds P₀ R k (Finset.mem_Icc.mp hk).1
            rw [abs_of_nonneg hE0, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn k), mul_comm]
            have hcw : ‖χ (k : ZMod (2 ^ v))‖ * w k ≤ 1 + Real.log (X : ℝ) :=
              (mul_le_of_le_one_left (hw_nn k) (χ.norm_le_one _)).trans ((hw_mono (Finset.mem_Icc.mp hkI).2).trans hwK₂)
            exact mul_le_mul hcw hEhi (by positivity) (by positivity)
          · rw [ite_eq_right hkI, norm_zero]; positivity
        have hAP_s : ∀ s ∈ smoothSqfEq P₀ (2 * R),
            (((Finset.Icc 1 (X / m)).filter (fun k : ℕ => ((d' : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧ sqfProd s ∣ k)).card : ℝ) ≤
              (X : ℝ) / (m : ℝ) * ((1 : ℝ) / (d' : ℝ)) * ((1 : ℝ) / (sqfProd s : ℝ)) + 1 := by
          intro s hs
          let d_s := sqfProd s
          have hds1 : 1 ≤ d_s := sqfProd_pos (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)
          by_cases hcop : Nat.Coprime (m * d_s) d'
          · have hbij : ((Finset.Icc 1 (X / m)).filter (fun k : ℕ => ((d' : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧ d_s ∣ k)).card =
                ((Finset.Icc 1 (X / (m * d_s))).filter (fun k' : ℕ => ((d' : ℤ) ∣ ((((m * d_s) * k' : ℕ) : ℤ) - a)))).card := by
              refine Finset.card_bij (fun k _ => k / d_s) ?_ ?_ ?_
              · intro k hk
                obtain ⟨hI, hdvd_ap, hd_s⟩ := Finset.mem_filter.mp hk
                refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
                  ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hI).1 hd_s) hds1,
                   by rw [← Nat.div_div_eq_div_mul]; exact Nat.div_le_div_right (Finset.mem_Icc.mp hI).2⟩, ?_⟩
                rwa [mul_assoc, Nat.mul_div_cancel' hd_s]
              · intro k₁ hk₁ k₂ hk₂ h
                rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hk₁).2.2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp hk₂).2.2, h]
              · intro k' hk'
                obtain ⟨hI, hdvd_ap⟩ := Finset.mem_filter.mp hk'
                refine ⟨d_s * k', Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hds1 (Finset.mem_Icc.mp hI).1, ?_⟩,
                  by rwa [← mul_assoc], dvd_mul_right d_s k'⟩, Nat.mul_div_cancel_left k' hds1⟩
                have := (Nat.le_div_iff_mul_le (Nat.mul_pos hm1 hds1)).mp (Finset.mem_Icc.mp hI).2
                exact (Nat.le_div_iff_mul_le hm1).mpr (by linarith [show d_s * k' * m = k' * (m * d_s) by ring])
            -- Invert `m * d_s` mod `d'`!
            let b : ℕ := ((a : ZMod d') * ((m * d_s : ℕ) : ZMod d')⁻¹).val
            have hmod_eq : (Finset.Icc 1 (X / (m * d_s))).filter (fun k' : ℕ => ((d' : ℤ) ∣ ((((m * d_s) * k' : ℕ) : ℤ) - a))) =
                (Finset.Icc 1 (X / (m * d_s))).filter (fun k' : ℕ => ((d' : ℤ) ∣ ((k' : ℤ) - (b : ℤ)))) := by
              have : NeZero d' := ⟨by omega⟩
              have hu : IsUnit ((m * d_s : ℕ) : ZMod d') := (ZMod.isUnit_iff_coprime (m * d_s) d').mpr hcop
              ext k'; simp only [Finset.mem_filter]
              refine and_congr_right fun _ => ?_
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
              push_cast; rw [sub_eq_zero, sub_eq_zero, ZMod.natCast_zmod_val]
              constructor
              · intro h
                have h' : ((m * d_s : ℕ) : ZMod d') * (k' : ZMod d') = (a : ZMod d') := by
                  rw [Nat.cast_mul]; exact h
                calc (k' : ZMod d') = ((m * d_s : ℕ) : ZMod d') * (k' : ZMod d') * ((m * d_s : ℕ) : ZMod d')⁻¹ := by
                      rw [mul_right_comm, ZMod.mul_inv_of_unit _ hu, one_mul]
                  _ = (a : ZMod d') * ((m * d_s : ℕ) : ZMod d')⁻¹ := by rw [h']
              · intro h
                have h' : ((m * d_s : ℕ) : ZMod d') * (k' : ZMod d') = (a : ZMod d') := by
                  rw [h, mul_left_comm, ZMod.mul_inv_of_unit _ hu, mul_one]
                simpa only [Nat.cast_mul] using h'
            rw [hbij, hmod_eq]
            have hc := card_filter_int_dvd_sub_le (X / (m * d_s)) d' (b : ℤ) hd1
            calc (((Finset.Icc 1 (X / (m * d_s))).filter (fun k' : ℕ => ((d' : ℤ) ∣ ((k' : ℤ) - (b : ℤ))))).card : ℝ)
                ≤ (((X / (m * d_s)) / d' + 1 : ℕ) : ℝ) := by exact_mod_cast hc
              _ = ((X / (m * d_s * d') : ℕ) : ℝ) + 1 := by rw [Nat.div_div_eq_div_mul]; push_cast; rfl
              _ ≤ (X : ℝ) / ((m * d_s * d' : ℕ) : ℝ) + 1 := by
                  have hdivR : ((X / (m * d_s * d') : ℕ) : ℝ) ≤ (X : ℝ) / ((m * d_s * d' : ℕ) : ℝ) := Nat.cast_div_le
                  linarith only [hdivR]
              _ = (X : ℝ) / (m : ℝ) * ((1 : ℝ) / (d' : ℝ)) * ((1 : ℝ) / (d_s : ℝ)) + 1 := by push_cast; ring
          · have hempty : (Finset.Icc 1 (X / m)).filter (fun k : ℕ => ((d' : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧ d_s ∣ k) = ∅ := by
              ext k; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
              rintro ⟨_, hdvd_ap, hd_s⟩
              have hg_pos : 0 < Nat.gcd (m * d_s) d' := Nat.gcd_pos_of_pos_right _ (by omega)
              have hne1 : Nat.gcd (m * d_s) d' ≠ 1 := hcop
              obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne1
              have hpd' : p ∣ d' := dvd_trans hpg (Nat.gcd_dvd_right _ _)
              have hpmk : p ∣ m * k := by
                rcases hp.dvd_mul.mp (dvd_trans hpg (Nat.gcd_dvd_left _ _)) with hpm | hpds
                · exact dvd_mul_of_dvd_left hpm k
                · exact dvd_mul_of_dvd_right (dvd_trans hpds hd_s) m
              have hpa : (p : ℤ) ∣ a := by
                have h1 := dvd_trans (Int.ofNat_dvd.mpr hpd') hdvd_ap
                have h2 := Int.ofNat_dvd.mpr hpmk
                simpa using dvd_sub h2 h1
              have hpa_nat : p ∣ a.natAbs := Int.natCast_dvd.mp hpa
              exact hp.not_isUnit (isUnit_iff_eq_one.mpr (Nat.eq_one_of_dvd_one (hcop_da.gcd_eq_one ▸ Nat.dvd_gcd hpd' hpa_nat)))
            rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
        have hCop_s : ∀ s ∈ smoothSqfEq P₀ (2 * R),
            (((Finset.Icc 1 (X / m)).filter (fun k : ℕ => Nat.Coprime (m * k) d' ∧ sqfProd s ∣ k)).card : ℝ) ≤
              (X : ℝ) / (m : ℝ) * ((1 : ℝ) / (sqfProd s : ℝ)) := by
          intro s hs
          let d_s := sqfProd s
          have hds1 : 1 ≤ d_s := sqfProd_pos (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)
          have hsub : (Finset.Icc 1 (X / m)).filter (fun k : ℕ => Nat.Coprime (m * k) d' ∧ d_s ∣ k) ⊆
              (Finset.Icc 1 (X / m)).filter (fun k => d_s ∣ k) := fun k hk => by
            obtain ⟨hI, _, hd⟩ := Finset.mem_filter.mp hk; exact Finset.mem_filter.mpr ⟨hI, hd⟩
          have hbij : ((Finset.Icc 1 (X / m)).filter (fun k => d_s ∣ k)).card = (Finset.Icc 1 (X / (m * d_s))).card := by
            refine Finset.card_bij (fun k _ => k / d_s) ?_ ?_ ?_
            · intro k hk
              obtain ⟨hI, hd⟩ := Finset.mem_filter.mp hk
              exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hI).1 hd) hds1,
                by rw [← Nat.div_div_eq_div_mul]; exact Nat.div_le_div_right (Finset.mem_Icc.mp hI).2⟩
            · intro k₁ hk₁ k₂ hk₂ h
              rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hk₁).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp hk₂).2, h]
            · intro k' hk'
              obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk'
              have hle := (Nat.le_div_iff_mul_le (Nat.mul_pos hm1 hds1)).mp h2
              exact ⟨d_s * k', Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hds1 h1,
                (Nat.le_div_iff_mul_le hm1).mpr (by linarith [show d_s * k' * m = k' * (m * d_s) by ring])⟩,
                dvd_mul_right d_s k'⟩, Nat.mul_div_cancel_left k' hds1⟩
          calc (((Finset.Icc 1 (X / m)).filter (fun k : ℕ => Nat.Coprime (m * k) d' ∧ d_s ∣ k)).card : ℝ)
              ≤ ((X / (m * d_s) : ℕ) : ℝ) := by
                exact_mod_cast (Finset.card_le_card hsub).trans (by rw [hbij, Nat.card_Icc, Nat.add_sub_cancel])
            _ ≤ (X : ℝ) / ((m * d_s : ℕ) : ℝ) := Nat.cast_div_le
            _ = (X : ℝ) / (m : ℝ) * ((1 : ℝ) / (d_s : ℝ)) := by push_cast; ring
        have hAP_sum : ‖∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k : ℕ => ((d' : ℤ) ∣ (((m * k : ℕ) : ℤ) - a))), g_err k‖ ≤
            (1 + Real.log (X : ℝ)) * ∑ s ∈ smoothSqfEq P₀ (2 * R),
              ((X : ℝ) / (m : ℝ) * ((1 : ℝ) / (d' : ℝ)) * ((1 : ℝ) / (sqfProd s : ℝ)) + 1) := by
          calc _ ≤ ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k : ℕ => ((d' : ℤ) ∣ (((m * k : ℕ) : ℤ) - a))), ‖g_err k‖ := norm_sum_le _ _
            _ ≤ ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k : ℕ => ((d' : ℤ) ∣ (((m * k : ℕ) : ℤ) - a))),
                  (1 + Real.log (X : ℝ)) * ∑ s ∈ smoothSqfEq P₀ (2 * R), (if sqfProd s ∣ k then (1 : ℝ) else 0) :=
                Finset.sum_le_sum fun k hk => hErr_pt k (Finset.mem_filter.mp hk).1
            _ = (1 + Real.log (X : ℝ)) * ∑ s ∈ smoothSqfEq P₀ (2 * R),
                  (((Finset.Icc 1 (X / m)).filter (fun k : ℕ => ((d' : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧ sqfProd s ∣ k)).card : ℝ) := by
                rw [← Finset.mul_sum, Finset.sum_comm]
                congr 1; refine Finset.sum_congr rfl fun s _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                congr 2; ext k; simp only [Finset.mem_filter]; tauto
            _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hAP_s) (by positivity)
        have hCop_sum : ‖∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k : ℕ => Nat.Coprime (m * k) d'), g_err k‖ ≤
            (1 + Real.log (X : ℝ)) * ∑ s ∈ smoothSqfEq P₀ (2 * R),
              ((X : ℝ) / (m : ℝ) * ((1 : ℝ) / (sqfProd s : ℝ))) := by
          calc _ ≤ ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k : ℕ => Nat.Coprime (m * k) d'), ‖g_err k‖ := norm_sum_le _ _
            _ ≤ ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k : ℕ => Nat.Coprime (m * k) d'),
                  (1 + Real.log (X : ℝ)) * ∑ s ∈ smoothSqfEq P₀ (2 * R), (if sqfProd s ∣ k then (1 : ℝ) else 0) :=
                Finset.sum_le_sum fun k hk => hErr_pt k (Finset.mem_filter.mp hk).1
            _ = (1 + Real.log (X : ℝ)) * ∑ s ∈ smoothSqfEq P₀ (2 * R),
                  (((Finset.Icc 1 (X / m)).filter (fun k : ℕ => Nat.Coprime (m * k) d' ∧ sqfProd s ∣ k)).card : ℝ) := by
                rw [← Finset.mul_sum, Finset.sum_comm]
                congr 1; refine Finset.sum_congr rfl fun s _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                congr 2; ext k; simp only [Finset.mem_filter]; tauto
            _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hCop_s) (by positivity)
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast, norm_mul]
        have h1 := mul_le_mul_of_nonneg_left hAP_sum (norm_nonneg (α m))
        have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCop_sum (norm_nonneg (α m)))
          (show (0 : ℝ) ≤ 1 / (Nat.totient d' : ℝ) by positivity)
        have hcomb : ‖α m‖ * ((1 + Real.log (X : ℝ)) * ∑ s ∈ smoothSqfEq P₀ (2 * R),
              ((X : ℝ) / (m : ℝ) * ((1 : ℝ) / (d' : ℝ)) * ((1 : ℝ) / (sqfProd s : ℝ)) + 1)) +
            (1 : ℝ) / (Nat.totient d' : ℝ) * (‖α m‖ * ((1 + Real.log (X : ℝ)) * ∑ s ∈ smoothSqfEq P₀ (2 * R),
              ((X : ℝ) / (m : ℝ) * ((1 : ℝ) / (sqfProd s : ℝ))))) =
            (1 + Real.log (X : ℝ)) * ‖α m‖ * ∑ s ∈ smoothSqfEq P₀ (2 * R),
              ((X : ℝ) / (m : ℝ) * ((1 : ℝ) / (d' : ℝ) + (1 : ℝ) / (Nat.totient d' : ℝ)) * ((1 : ℝ) / (sqfProd s : ℝ)) + 1) := by
          have hmul_c : (1 : ℝ) / (Nat.totient d' : ℝ) * (‖α m‖ * ((1 + Real.log (X : ℝ)) *
                ∑ s ∈ smoothSqfEq P₀ (2 * R), ((X : ℝ) / (m : ℝ) * ((1 : ℝ) / (sqfProd s : ℝ))))) =
              (1 + Real.log (X : ℝ)) * ‖α m‖ *
                ∑ s ∈ smoothSqfEq P₀ (2 * R), ((X : ℝ) / (m : ℝ) * ((1 : ℝ) / (Nat.totient d' : ℝ)) * ((1 : ℝ) / (sqfProd s : ℝ))) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by ring
          have hmul_a : ‖α m‖ * ((1 + Real.log (X : ℝ)) * ∑ s ∈ smoothSqfEq P₀ (2 * R),
                ((X : ℝ) / (m : ℝ) * ((1 : ℝ) / (d' : ℝ)) * ((1 : ℝ) / (sqfProd s : ℝ)) + 1)) =
              (1 + Real.log (X : ℝ)) * ‖α m‖ * ∑ s ∈ smoothSqfEq P₀ (2 * R),
                ((X : ℝ) / (m : ℝ) * ((1 : ℝ) / (d' : ℝ)) * ((1 : ℝ) / (sqfProd s : ℝ)) + 1) := by ring
          rw [hmul_c, hmul_a, ← mul_add, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun s _ => by ring
        linarith only [h1, h2, hcomb]
      calc ‖∑ m ∈ Finset.Icc 1 M, _‖
          ≤ ∑ m ∈ Finset.Icc 1 M, ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.Icc 1 M, (1 + Real.log (X : ℝ)) * ‖α m‖ *
              ∑ s ∈ smoothSqfEq P₀ (2 * R),
                ((X : ℝ) / (m : ℝ) * ((1 : ℝ) / (d' : ℝ) + (1 : ℝ) / (Nat.totient d' : ℝ)) * ((1 : ℝ) / (sqfProd s : ℝ)) + 1) :=
            Finset.sum_le_sum hper_m
        _ = (1 + Real.log (X : ℝ)) *
              ((X : ℝ) * ((1 : ℝ) / (d' : ℝ) + (1 : ℝ) / (Nat.totient d' : ℝ)) *
                (∑ m ∈ Finset.Icc 1 M, ‖α m‖ / (m : ℝ)) * (∑ s ∈ smoothSqfEq P₀ (2 * R), (1 : ℝ) / (sqfProd s : ℝ)) +
               (∑ m ∈ Finset.Icc 1 M, ‖α m‖) * ((smoothSqfEq P₀ (2 * R)).card : ℝ)) := by
            have hsplit_m :
                ∑ m ∈ Finset.Icc 1 M, (1 + Real.log (X : ℝ)) * ‖α m‖ *
                  ∑ s ∈ smoothSqfEq P₀ (2 * R),
                    ((X : ℝ) / (m : ℝ) * ((1 : ℝ) / (d' : ℝ) + (1 : ℝ) / (Nat.totient d' : ℝ)) * ((1 : ℝ) / (sqfProd s : ℝ)) + 1) =
                (∑ m ∈ Finset.Icc 1 M, (1 + Real.log (X : ℝ)) * ‖α m‖ *
                  ((X : ℝ) / (m : ℝ) * ((1 : ℝ) / (d' : ℝ) + (1 : ℝ) / (Nat.totient d' : ℝ)) *
                    ∑ s ∈ smoothSqfEq P₀ (2 * R), (1 : ℝ) / (sqfProd s : ℝ))) +
                (∑ m ∈ Finset.Icc 1 M, (1 + Real.log (X : ℝ)) * ‖α m‖ * ((smoothSqfEq P₀ (2 * R)).card : ℝ)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum, mul_add]
            have hA : ∑ m ∈ Finset.Icc 1 M, (1 + Real.log (X : ℝ)) * ‖α m‖ *
                  ((X : ℝ) / (m : ℝ) * ((1 : ℝ) / (d' : ℝ) + (1 : ℝ) / (Nat.totient d' : ℝ)) *
                    ∑ s ∈ smoothSqfEq P₀ (2 * R), (1 : ℝ) / (sqfProd s : ℝ)) =
                (1 + Real.log (X : ℝ)) * ((X : ℝ) * ((1 : ℝ) / (d' : ℝ) + (1 : ℝ) / (Nat.totient d' : ℝ)) *
                  (∑ m ∈ Finset.Icc 1 M, ‖α m‖ / (m : ℝ)) * (∑ s ∈ smoothSqfEq P₀ (2 * R), (1 : ℝ) / (sqfProd s : ℝ))) := by
              symm
              rw [Finset.mul_sum (Finset.Icc 1 M), Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => by ring
            have hB : ∑ m ∈ Finset.Icc 1 M, (1 + Real.log (X : ℝ)) * ‖α m‖ * ((smoothSqfEq P₀ (2 * R)).card : ℝ) =
                (1 + Real.log (X : ℝ)) * ((∑ m ∈ Finset.Icc 1 M, ‖α m‖) * ((smoothSqfEq P₀ (2 * R)).card : ℝ)) := by
              symm
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => by ring
            rw [hsplit_m, hA, hB, ← mul_add]
    have hsum_α_div : ∑ m ∈ Finset.Icc 1 M, ‖α m‖ / (m : ℝ) ≤ 4 * (1 + Real.log (X : ℝ)) ^ 6 := by
      have hlog2 : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 2 * (1 + Real.log (X : ℝ)) := by
        have h1 : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have h2 : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
          have := Real.log_le_log (by positivity) h1; rwa [Real.log_pow] at this
        have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        push_cast; nlinarith only [h2, hl2, hlogX_pos]
      calc ∑ m ∈ Finset.Icc 1 M, ‖α m‖ / (m : ℝ)
          ≤ ∑ m ∈ Finset.Icc 1 M, ((m.divisors.card : ℝ) ^ 2 * (1 + Real.log (X : ℝ))) / (m : ℝ) :=
            Finset.sum_le_sum fun m _ => div_le_div_of_nonneg_right (hα_norm m) (Nat.cast_nonneg m)
        _ = (1 + Real.log (X : ℝ)) * ∑ m ∈ Finset.Icc 1 M, (m.divisors.card : ℝ) ^ 2 / (m : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
        _ ≤ (1 + Real.log (X : ℝ)) * (2 * ((Nat.log 2 X + 1 : ℕ) : ℝ) * (1 + Real.log (X : ℝ)) ^ 4) :=
            mul_le_mul_of_nonneg_left (sum_divisors_card_sq_div_le (by omega) hMX) (by positivity)
        _ ≤ (1 + Real.log (X : ℝ)) * (2 * (2 * (1 + Real.log (X : ℝ))) * (1 + Real.log (X : ℝ)) ^ 4) := by gcongr
        _ = 4 * (1 + Real.log (X : ℝ)) ^ 6 := by ring
    have hsum_d_inv : ∑ d' ∈ Dset, ((1 : ℝ) / (d' : ℝ) + (1 : ℝ) / (Nat.totient d' : ℝ)) ≤ 40 * (1 + Real.log (X : ℝ)) ^ 2 := by
      have hsub : Dset ⊆ Finset.Icc 1 Q := Finset.filter_subset _ _
      by_cases hQ0 : Q = 0
      · have : Dset = ∅ := by simp [Dset, hQ0]
        rw [this, Finset.sum_empty]; positivity
      · have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr hQ0
        have hlogQ : Real.log (Q : ℝ) ≤ Real.log (X : ℝ) :=
          Real.log_le_log (by exact_mod_cast hQ1) (by exact_mod_cast hQX)
        have h1 : ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ 2 := by
          have ha : ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (X : ℝ) :=
            (harmonic_sum_le_one_add_log hQ1).trans (by linarith only [hlogQ])
          have hb : 1 ≤ 1 + Real.log (X : ℝ) := by linarith
          nlinarith only [ha, hb]
        have h2 : ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (Nat.totient d : ℝ) ≤ 39 * (1 + Real.log (X : ℝ)) ^ 2 := by
          have ha := sum_inv_totient_le hQ1
          have hb : (1 + Real.log (Q : ℝ)) ^ 2 ≤ (1 + Real.log (X : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast hQ1 : (1 : ℝ) ≤ (Q : ℝ))]) (by linarith) 2
          nlinarith only [ha, hb, show (0 : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ 2 by positivity]
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
        rw [Finset.sum_add_distrib]; linarith only [h1, h2]
    have hEq_sub : smoothSqfEq P₀ (2 * R) ⊆ smoothSqf P₀ (2 * R) := fun s hs => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hs; exact Finset.mem_filter.mpr ⟨h1, h2.le⟩
    have hcard_eq : ((smoothSqfEq P₀ (2 * R)).card : ℝ) ≤ (X : ℝ) ^ (ε / 100) :=
      (by exact_mod_cast Finset.card_le_card hEq_sub : _ ≤ ((smoothSqf P₀ (2 * R)).card : ℝ)).trans hcard_b
    have hLead : (1 + Real.log (X : ℝ)) * ((X : ℝ) * (40 * (1 + Real.log (X : ℝ)) ^ 2) *
          (4 * (1 + Real.log (X : ℝ)) ^ 6) * (1 / (Real.log (X : ℝ)) ^ E_b)) ≤
        (1 / 4 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_out) := by
      have hE_split : (Real.log (X : ℝ)) ^ E_b = (Real.log (X : ℝ)) ^ A_out * (Real.log (X : ℝ)) ^ (16 : ℝ) := by
        dsimp only [E_b]; rw [← Real.rpow_add hlogX_pos]
      rw [hE_split]
      calc (1 + Real.log (X : ℝ)) * ((X : ℝ) * (40 * (1 + Real.log (X : ℝ)) ^ 2) *
              (4 * (1 + Real.log (X : ℝ)) ^ 6) * (1 / ((Real.log (X : ℝ)) ^ A_out * (Real.log (X : ℝ)) ^ (16 : ℝ))))
          = (160 * (1 + Real.log (X : ℝ)) ^ 9) / (Real.log (X : ℝ)) ^ (16 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_out) := by ring
        _ ≤ ((1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ (16 : ℝ)) / (Real.log (X : ℝ)) ^ (16 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_out) := by gcongr
        _ = (1 / 4 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_out) := by
            field_simp [show (Real.log (X : ℝ)) ^ (16 : ℝ) ≠ 0 by positivity]
    have hRem : (1 + Real.log (X : ℝ)) * ((X : ℝ) ^ ((4 : ℝ) / 7 - ε) *
          (64 * Cdiv ^ 2 * (X : ℝ) ^ ((3 : ℝ) / 7 + 3 * ε / 10) * (1 + Real.log (X : ℝ))) * (X : ℝ) ^ (ε / 100)) ≤
        (1 / 4 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_out) := by
      have hX_rem : (X : ℝ) ^ ((4 : ℝ) / 7 - ε) * (X : ℝ) ^ ((3 : ℝ) / 7 + 3 * ε / 10) * (X : ℝ) ^ (ε / 100) ≤
          (X : ℝ) / (X : ℝ) ^ (ε / 2) := by
        rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, le_div_iff₀ (by positivity), ← Real.rpow_add hXpos]
        exact (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)).trans_eq (Real.rpow_one _)
      calc (1 + Real.log (X : ℝ)) * ((X : ℝ) ^ ((4 : ℝ) / 7 - ε) *
              (64 * Cdiv ^ 2 * (X : ℝ) ^ ((3 : ℝ) / 7 + 3 * ε / 10) * (1 + Real.log (X : ℝ))) * (X : ℝ) ^ (ε / 100))
          = ((X : ℝ) ^ ((4 : ℝ) / 7 - ε) * (X : ℝ) ^ ((3 : ℝ) / 7 + 3 * ε / 10) * (X : ℝ) ^ (ε / 100)) *
              (64 * Cdiv ^ 2 * (1 + Real.log (X : ℝ)) ^ 2) := by ring
        _ ≤ ((X : ℝ) / (X : ℝ) ^ (ε / 2)) * (((1 / 4 : ℝ) * (X : ℝ) ^ (ε / 2)) / (Real.log (X : ℝ)) ^ A_out) :=
            mul_le_mul hX_rem ((le_div_iff₀ (by positivity)).mpr hdom2) (by positivity) (by positivity)
        _ = (1 / 4 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_out) := by
            field_simp [show (X : ℝ) ^ (ε / 2) ≠ 0 by positivity, show (Real.log (X : ℝ)) ^ A_out ≠ 0 by positivity]
    calc ‖∑ d' ∈ Dset, (lam d' : ℂ) * centeredErrZ a X d' (dirConv α g_err)‖
        ≤ ∑ d' ∈ Dset, ‖(lam d' : ℂ) * centeredErrZ a X d' (dirConv α g_err)‖ := norm_sum_le _ _
      _ ≤ ∑ d' ∈ Dset, (1 + Real.log (X : ℝ)) *
            ((X : ℝ) * ((1 : ℝ) / (d' : ℝ) + (1 : ℝ) / (Nat.totient d' : ℝ)) *
              (∑ m ∈ Finset.Icc 1 M, ‖α m‖ / (m : ℝ)) * (∑ s ∈ smoothSqfEq P₀ (2 * R), (1 : ℝ) / (sqfProd s : ℝ)) +
             (∑ m ∈ Finset.Icc 1 M, ‖α m‖) * ((smoothSqfEq P₀ (2 * R)).card : ℝ)) := Finset.sum_le_sum hper_d
      _ = (1 + Real.log (X : ℝ)) * ((X : ℝ) * (∑ d' ∈ Dset, ((1 : ℝ) / (d' : ℝ) + (1 : ℝ) / (Nat.totient d' : ℝ))) *
            (∑ m ∈ Finset.Icc 1 M, ‖α m‖ / (m : ℝ)) * (∑ s ∈ smoothSqfEq P₀ (2 * R), (1 : ℝ) / (sqfProd s : ℝ))) +
          (1 + Real.log (X : ℝ)) * ((Dset.card : ℝ) * (∑ m ∈ Finset.Icc 1 M, ‖α m‖) * ((smoothSqfEq P₀ (2 * R)).card : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
          congr 1
          · congr 1; rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
          · ring
      _ ≤ (1 + Real.log (X : ℝ)) * ((X : ℝ) * (40 * (1 + Real.log (X : ℝ)) ^ 2) *
            (4 * (1 + Real.log (X : ℝ)) ^ 6) * (1 / (Real.log (X : ℝ)) ^ E_b)) +
          (1 + Real.log (X : ℝ)) * ((X : ℝ) ^ ((4 : ℝ) / 7 - ε) *
            (64 * Cdiv ^ 2 * (X : ℝ) ^ ((3 : ℝ) / 7 + 3 * ε / 10) * (1 + Real.log (X : ℝ))) * (X : ℝ) ^ (ε / 100)) := by gcongr
      _ ≤ (1 / 4 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_out) + (1 / 4 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_out) := by
          linarith only [hLead, hRem]
      _ = (1 / 2 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_out) := by ring
  linarith only [hPart1, hPart2]

end
end Bfi47
