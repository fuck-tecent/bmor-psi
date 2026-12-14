import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1Type1Core
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part3Boxes

/-!
`Part1Type2S1Core`: Core analytic, CRT, Poisson, and character-sum building blocks
for Part 1 Type II Stage 1 (`Part1Type2S1`).

Provides:
1. `bilApDiscType2`: bilinear AP discrepancy for `(M_set, N_set, α, β)` mod `q` at `a`.
2. `type2PhaseDG`, `type2PhaseS1`, `type2PhaseS2`: 3-way CRT phase decomposition mod `d*g`, `s₁`, `s₂`.
3. `fourier_dispPhiS_zero_conj`: reality of `𝓕 dispPhiS 0`.
4. `tsum_tail_inv_one_add_pow_le`: general-order (`K_dec ≥ 2`) Fourier tail bound over `|h| > H`.
5. `type2_poisson_m_s1_eq`: 1D Poisson + 3-way CRT for the `S₁` inner `m`-sum.
6. `type2_poisson_m_s2_bound`: 1D Poisson + Ramanujan bound for the `S₂` inner `m`-sum.
7. `card_dg_pairs_dvd_le`: divisor-weighted count of `(d, g)` with `m ∣ d * g`.
8. `type2_s1_h0_nonprincipal_bound`: `S₁*^{≠ 1}(h = 0)` bound via small-conductor `hβ_grh`
   (`2 ≤ f ≤ F₀`) and `multiplicative_large_sieve_Icc` (`F₀ < f ≤ 4 D G`).
-/

namespace MaynardPascadi.Part1Type2S1Core

open Finset Filter MeasureTheory Set Real Complex
open scoped ContDiff SchwartzMap FourierTransform BigOperators Classical
open Goldbach.Dyadic2k.HighModulus
open MaynardPascadi
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Stage1A
open MaynardPascadi.Part2Stage1B
open MaynardPascadi.Part1Type1

noncomputable section

/-! ### 1. Definitions and elementary reality / tail bounds -/

/-- Bilinear AP discrepancy for `(M_set, N_set, α, β)` at modulus `q` and residue `a`. -/
def bilApDiscType2 (M_set N_set : Finset ℕ) (α β : ℕ → ℂ) (q : ℕ) (a : ℤ) : ℂ :=
  (∑ m ∈ M_set, ∑ n ∈ N_set,
    if (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) then α m * β n else 0) -
  (((1 / (Nat.totient q : ℝ) : ℝ) : ℂ)) *
    (∑ m ∈ M_set, ∑ n ∈ N_set,
      if Nat.Coprime (m * n) q then α m * β n else 0)

/-- `d * g` CRT factor of the Stage-1 Poisson phase `e_W(h * m₀)`. -/
def type2PhaseDG (d g s₁ s₂ n₁ : ℕ) (a₁ h : ℤ) : ℂ :=
  if hcop : 1 ≤ d * g ∧ Nat.Coprime (n₁ * s₁ * s₂) (d * g) then
    let : NeZero (d * g) := ⟨by omega⟩
    ZMod.stdAddChar ((h : ZMod (d * g)) * (a₁ : ZMod (d * g)) *
      (↑(ZMod.unitOfCoprime (n₁ * s₁ * s₂) hcop.2)⁻¹ : ZMod (d * g)))
  else 0

/-- `s₁` CRT factor of the Stage-1 Poisson phase `e_W(h * m₀)`. -/
def type2PhaseS1 (d g s₁ s₂ n₁ : ℕ) (a₁ h : ℤ) : ℂ :=
  if hcop : 1 ≤ s₁ ∧ Nat.Coprime (n₁ * (d * g) * s₂) s₁ then
    let : NeZero s₁ := ⟨by omega⟩
    ZMod.stdAddChar ((h : ZMod s₁) * (a₁ : ZMod s₁) *
      (↑(ZMod.unitOfCoprime (n₁ * (d * g) * s₂) hcop.2)⁻¹ : ZMod s₁))
  else 0

/-- `s₂` CRT factor of the Stage-1 Poisson phase `e_W(h * m₀)`. -/
def type2PhaseS2 (d g s₁ s₂ n₂ : ℕ) (a₂ h : ℤ) : ℂ :=
  if hcop : 1 ≤ s₂ ∧ Nat.Coprime (n₂ * (d * g) * s₁) s₂ then
    let : NeZero s₂ := ⟨by omega⟩
    ZMod.stdAddChar ((h : ZMod s₂) * (a₂ : ZMod s₂) *
      (↑(ZMod.unitOfCoprime (n₂ * (d * g) * s₁) hcop.2)⁻¹ : ZMod s₂))
  else 0

lemma norm_type2PhaseDG_le (d g s₁ s₂ n₁ : ℕ) (a₁ h : ℤ) :
    ‖type2PhaseDG d g s₁ s₂ n₁ a₁ h‖ ≤ 1 := by
  unfold type2PhaseDG
  split_ifs with hcop
  · let : NeZero (d * g) := ⟨by omega⟩
    set z : ZMod (d * g) := (h : ZMod (d * g)) * (a₁ : ZMod (d * g)) *
      (↑(ZMod.unitOfCoprime (n₁ * s₁ * s₂) hcop.2)⁻¹ : ZMod (d * g))
    have hz : z = ((z.val : ℤ) : ZMod (d * g)) := by simp [ZMod.natCast_zmod_val]
    rw [hz, stdAddChar_intCast_eq_e, crossCuspExp_norm]
  · simp

lemma norm_type2PhaseS1_le (d g s₁ s₂ n₁ : ℕ) (a₁ h : ℤ) :
    ‖type2PhaseS1 d g s₁ s₂ n₁ a₁ h‖ ≤ 1 := by
  unfold type2PhaseS1
  split_ifs with hcop
  · let : NeZero s₁ := ⟨by omega⟩
    set z : ZMod s₁ := (h : ZMod s₁) * (a₁ : ZMod s₁) *
      (↑(ZMod.unitOfCoprime (n₁ * (d * g) * s₂) hcop.2)⁻¹ : ZMod s₁)
    have hz : z = ((z.val : ℤ) : ZMod s₁) := by simp [ZMod.natCast_zmod_val]
    rw [hz, stdAddChar_intCast_eq_e, crossCuspExp_norm]
  · simp

lemma norm_type2PhaseS2_le (d g s₁ s₂ n₂ : ℕ) (a₂ h : ℤ) :
    ‖type2PhaseS2 d g s₁ s₂ n₂ a₂ h‖ ≤ 1 := by
  unfold type2PhaseS2
  split_ifs with hcop
  · let : NeZero s₂ := ⟨by omega⟩
    set z : ZMod s₂ := (h : ZMod s₂) * (a₂ : ZMod s₂) *
      (↑(ZMod.unitOfCoprime (n₂ * (d * g) * s₁) hcop.2)⁻¹ : ZMod s₂)
    have hz : z = ((z.val : ℤ) : ZMod s₂) := by simp [ZMod.natCast_zmod_val]
    rw [hz, stdAddChar_intCast_eq_e, crossCuspExp_norm]
  · simp

/-- `𝓕 dispPhiS 0` is real since `dispPhi` is real-valued. -/
theorem fourier_dispPhiS_zero_conj :
    starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) 0) = 𝓕 (dispPhiS : ℝ → ℂ) 0 := by
  have heq : 𝓕 (dispPhiS : ℝ → ℂ) 0 = ((∫ x : ℝ, dispPhi x : ℝ) : ℂ) := by
    rw [Real.fourier_eq']
    simp only [inner_zero_right, neg_zero, Real.fourierChar_apply, mul_zero, zero_mul,
      Complex.ofReal_zero, Complex.exp_zero, one_smul, dispPhiS_apply]
    exact integral_ofReal (f := dispPhi)
  rw [heq, Complex.conj_ofReal]

/-- General-order Fourier tail sum over `|h| > H` (`K_dec ≥ 2`):
`∑'_{h : ℤ, H < h.natAbs} 1 / (1 + α * |h|)^K_dec ≤ 2 / (α * (α * H)^(K_dec - 1))`. -/
theorem tsum_tail_inv_one_add_pow_le {K_dec H : ℕ} (hK : 2 ≤ K_dec) (hH : 1 ≤ H)
    {α : ℝ} (hα : 0 < α) :
    Summable (fun h : ℤ => if H < h.natAbs then 1 / (1 + α * |(h : ℝ)|) ^ K_dec else 0) ∧
    (∑' h : ℤ, if H < h.natAbs then 1 / (1 + α * |(h : ℝ)|) ^ K_dec else 0) ≤
      2 / (α * (α * (H : ℝ)) ^ (K_dec - 1)) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hnat : Summable (fun n : ℕ => if H < n then 1 / (1 + α * (n : ℝ)) ^ K_dec else 0) ∧
      (∑' n : ℕ, if H < n then 1 / (1 + α * (n : ℝ)) ^ K_dec else 0) ≤
        1 / (α * (α * (H : ℝ)) ^ (K_dec - 1)) := by
    have hsum_n2 : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) := by
      have h := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
      have hrew : (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) = (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) := by
        funext n; rw [← Real.rpow_natCast]; norm_num
      rw [hrew]; exact h
    have hdom : ∀ n : ℕ, (if H < n then 1 / (1 + α * (n : ℝ)) ^ K_dec else 0) ≤
        (1 / (α ^ K_dec * (H : ℝ) ^ (K_dec - 2))) * ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
      intro n
      by_cases hn : H < n
      · rw [ite_eq_left hn]
        have hnR : (H : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.le
        have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hHpos hnR
        have hpow_split : (α * (n : ℝ)) ^ K_dec = α ^ K_dec * (n : ℝ) ^ (K_dec - 2) * (n : ℝ) ^ (2 : ℕ) := by
          rw [mul_pow, mul_assoc, ← pow_add, Nat.sub_add_cancel hK]
        have hle_den : α ^ K_dec * (H : ℝ) ^ (K_dec - 2) * (n : ℝ) ^ (2 : ℕ) ≤ (1 + α * (n : ℝ)) ^ K_dec := by
          calc α ^ K_dec * (H : ℝ) ^ (K_dec - 2) * (n : ℝ) ^ (2 : ℕ)
              ≤ α ^ K_dec * (n : ℝ) ^ (K_dec - 2) * (n : ℝ) ^ (2 : ℕ) := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hHpos.le hnR _) (by positivity)) (by positivity)
            _ = (α * (n : ℝ)) ^ K_dec := hpow_split.symm
            _ ≤ (1 + α * (n : ℝ)) ^ K_dec := pow_le_pow_left₀ (by positivity) (by linarith) K_dec
        calc 1 / (1 + α * (n : ℝ)) ^ K_dec
            ≤ 1 / (α ^ K_dec * (H : ℝ) ^ (K_dec - 2) * (n : ℝ) ^ (2 : ℕ)) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) hle_den
          _ = (1 / (α ^ K_dec * (H : ℝ) ^ (K_dec - 2))) * ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
              rw [one_div, mul_inv, one_div]
      · rw [ite_eq_right hn]; positivity
    have hsumm : Summable (fun n : ℕ => if H < n then 1 / (1 + α * (n : ℝ)) ^ K_dec else 0) :=
      (hsum_n2.mul_left _).of_nonneg_of_le (fun _ => by split_ifs <;> positivity) hdom
    refine ⟨hsumm, Real.tsum_le_of_sum_range_le (fun _ => by split_ifs <;> positivity) fun N => ?_⟩
    have hfin : ∑ n ∈ Finset.range N, (if H < n then 1 / (1 + α * (n : ℝ)) ^ K_dec else 0) ≤
        (1 / (α ^ K_dec * (H : ℝ) ^ (K_dec - 2))) * ∑ n ∈ Finset.Icc (H + 1) N, (1 / ((n : ℝ) ^ 2)) := by
      rw [Finset.mul_sum]
      calc ∑ n ∈ Finset.range N, (if H < n then 1 / (1 + α * (n : ℝ)) ^ K_dec else 0)
          = ∑ n ∈ (Finset.range N).filter (H < ·), (1 / (1 + α * (n : ℝ)) ^ K_dec) := by
            rw [Finset.sum_filter]
        _ ≤ ∑ n ∈ Finset.Icc (H + 1) N, (1 / (1 + α * (n : ℝ)) ^ K_dec) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro n hn
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hn
            exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_range.mp h1).le⟩
        _ ≤ ∑ n ∈ Finset.Icc (H + 1) N, (1 / (α ^ K_dec * (H : ℝ) ^ (K_dec - 2))) * (1 / ((n : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hlt : H < n := by have := (Finset.mem_Icc.mp hn).1; omega
            have hd := hdom n
            rw [ite_eq_left hlt, one_div] at hd
            simpa only [one_div] using hd
    have htail_sq : ∑ n ∈ Finset.Icc (H + 1) N, (1 / ((n : ℝ) ^ 2)) ≤ 1 / (H : ℝ) := by
      by_cases hHN : H + 1 ≤ N
      · have htele : ∀ M : ℕ, ∑ n ∈ Finset.Icc (H + 1) (H + M), (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
            1 / (H : ℝ) - 1 / ((H + M : ℕ) : ℝ) := by
          intro M
          induction M with
          | zero => simp
          | succ m ih =>
            have hsub : Finset.Icc (H + 1) (H + (m + 1)) = insert (H + m + 1) (Finset.Icc (H + 1) (H + m)) := by
              ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsub, Finset.sum_insert (by simp), ih]
            have hsm : H + m + 1 - 1 = H + m := by omega
            rw [hsm]; push_cast; ring
        have hstep : ∑ n ∈ Finset.Icc (H + 1) N, (1 / ((n : ℝ) ^ 2)) ≤
            ∑ n ∈ Finset.Icc (H + 1) N, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
          rw [hcast]
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
            linarith
          have hdiff : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
            field_simp [hn1_pos.ne', hn_pos.ne']; ring
          rw [hdiff]
          refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
          nlinarith
        refine hstep.trans ?_
        have hNeq : N = H + (N - H) := by omega
        conv_lhs => rw [hNeq]
        rw [htele (N - H)]
        linarith [show (0 : ℝ) ≤ 1 / ((H + (N - H) : ℕ) : ℝ) by positivity]
      · rw [Finset.Icc_eq_empty hHN, Finset.sum_empty]; positivity
    have hcomb : (1 / (α ^ K_dec * (H : ℝ) ^ (K_dec - 2))) * (1 / (H : ℝ)) =
        1 / (α * (α * (H : ℝ)) ^ (K_dec - 1)) := by
      rw [mul_pow]
      have h1 : α ^ K_dec = α * α ^ (K_dec - 1) := by
        conv_lhs => rw [show K_dec = (K_dec - 1) + 1 by omega, pow_succ]
        ring
      have h2 : (H : ℝ) ^ (K_dec - 2) * (H : ℝ) = (H : ℝ) ^ (K_dec - 1) := by
        rw [← pow_succ, show K_dec - 2 + 1 = K_dec - 1 by omega]
      rw [h1, one_div_mul_one_div, mul_assoc, mul_assoc, h2]
    exact hfin.trans ((mul_le_mul_of_nonneg_left htail_sq (by positivity)).trans_eq hcomb)
  obtain ⟨hs_nat, hbd_nat⟩ := hnat
  let g : ℤ → ℝ := fun h => if H < h.natAbs then 1 / (1 + α * |(h : ℝ)|) ^ K_dec else 0
  have h1 : ∀ n : ℕ, g (n : ℤ) = if H < n then 1 / (1 + α * (n : ℝ)) ^ K_dec else 0 := fun n => by
    dsimp only [g]; simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  have hneg : ∀ n : ℕ, g (-(n : ℤ)) = if H < n then 1 / (1 + α * (n : ℝ)) ^ K_dec else 0 := fun n => by
    dsimp only [g]; simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  have hsumm : Summable g := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hs_nat.congr fun n => (h1 n).symm, hs_nat.congr fun n => (hneg n).symm⟩
  refine ⟨hsumm, ?_⟩
  change (∑' h : ℤ, g h) ≤ 2 / (α * (α * (H : ℝ)) ^ (K_dec - 1))
  rw [tsum_int_eq_zero_add_tsum_pnat hsumm]
  have h0 : g 0 = 0 := by dsimp only [g]; simp [show ¬ H < 0 by omega]
  rw [h0, zero_add]
  have hpeq : (∑' n : ℕ+, if H < (n : ℕ) then 1 / (1 + α * ((n : ℕ) : ℝ)) ^ K_dec else 0) =
      ∑' n : ℕ, if H < n then 1 / (1 + α * (n : ℝ)) ^ K_dec else 0 := by
    have hstep := hs_nat.tsum_eq_zero_add
    have hz : (if H < (0 : ℕ) then 1 / (1 + α * ((0 : ℕ) : ℝ)) ^ K_dec else 0) = 0 := by simp
    rw [hz, zero_add] at hstep
    rw [hstep]
    exact (Equiv.tsum_eq Equiv.pnatEquivNat.symm
      (fun n : ℕ+ => if H < (n : ℕ) then 1 / (1 + α * ((n : ℕ) : ℝ)) ^ K_dec else 0)).symm
  rw [tsum_congr (fun n : ℕ+ => h1 n), tsum_congr (fun n : ℕ+ => hneg n), hpeq]
  have h2eq : 1 / (α * (α * (H : ℝ)) ^ (K_dec - 1)) + 1 / (α * (α * (H : ℝ)) ^ (K_dec - 1)) =
      2 / (α * (α * (H : ℝ)) ^ (K_dec - 1)) := by ring
  linarith only [hbd_nat, h2eq]

/-! ### 2. 1D Poisson + 3-way CRT for `S₁` and Ramanujan bound for `S₂` -/

/-- Exact 1D Poisson + 3-way CRT decomposition for the `S₁` inner `m`-sum when
`a₁ * n₂ ≡ a₂ * n₁ (mod d * g)`. -/
theorem type2_poisson_m_s1_eq {d g s₁ s₂ M_cap n₁ n₂ : ℕ} {M : ℝ} {a₁ a₂ : ℤ}
    (hd : 1 ≤ d) (hg : 1 ≤ g) (hs1 : 1 ≤ s₁) (hs2 : 1 ≤ s₂)
    (hcop_dg_s1 : (d * g).Coprime s₁) (hcop_dg_s2 : (d * g).Coprime s₂) (hcop_s1_s2 : s₁.Coprime s₂)
    (hM : 0 < M) (hMcap : ⌈3 * M⌉₊ ≤ M_cap)
    (hn1 : n₁.Coprime (d * g * s₁)) (hn2 : n₂.Coprime (d * g * s₂))
    (ha1 : a₁.natAbs.Coprime (d * g * s₁)) (ha2 : a₂.natAbs.Coprime (d * g * s₂))
    (hcompat : ((d * g : ℕ) : ℤ) ∣ (a₁ * (n₂ : ℤ) - a₂ * (n₁ : ℤ))) :
    (∑ m ∈ Finset.Icc 1 M_cap,
      if Nat.Coprime m (d * g * s₁ * s₂) ∧
          ((d * g * s₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a₁) ∧
          ((d * g * s₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a₂) then
        ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ)
      else 0) =
    (((M / ((d * g * s₁ * s₂ : ℕ) : ℝ)) : ℝ) : ℂ) *
      ∑' h : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * s₁ * s₂ : ℕ) : ℝ)) *
        (type2PhaseDG d g s₁ s₂ n₁ a₁ h *
          type2PhaseS1 d g s₁ s₂ n₁ a₁ h *
          type2PhaseS2 d g s₁ s₂ n₂ a₂ h) := by
  set dg := d * g
  set W := dg * s₁ * s₂
  have hdg1 : 1 ≤ dg := Nat.mul_pos hd hg
  have hW1 : 1 ≤ W := Nat.mul_pos (Nat.mul_pos hdg1 hs1) hs2
  let : NeZero dg := ⟨by omega⟩
  let : NeZero s₁ := ⟨by omega⟩
  let : NeZero s₂ := ⟨by omega⟩
  let : NeZero (dg * s₁) := ⟨by exact (Nat.mul_pos hdg1 hs1).ne'⟩
  let : NeZero (dg * s₂) := ⟨by exact (Nat.mul_pos hdg1 hs2).ne'⟩
  let : NeZero W := ⟨by omega⟩
  have hcop_dgs1_s2 : (dg * s₁).Coprime s₂ := hcop_dg_s2.mul_left hcop_s1_s2
  -- Extract unique CRT residue `b₀ : ℕ` with `b₀ ≡ a₁ n₁⁻¹ (mod dg*s₁)` and `b₀ ≡ a₂ n₂⁻¹ (mod s₂)`
  have hn1_dg : n₁.Coprime dg := hn1.coprime_dvd_right (dvd_mul_right dg s₁)
  have hn1_s1 : n₁.Coprime s₁ := hn1.coprime_dvd_right (dvd_mul_left s₁ dg)
  have hn2_dg : n₂.Coprime dg := hn2.coprime_dvd_right (dvd_mul_right dg s₂)
  have hn2_s2 : n₂.Coprime s₂ := hn2.coprime_dvd_right (dvd_mul_left s₂ dg)
  have ha1_dg : a₁.natAbs.Coprime dg := ha1.coprime_dvd_right (dvd_mul_right dg s₁)
  have ha1_s1 : a₁.natAbs.Coprime s₁ := ha1.coprime_dvd_right (dvd_mul_left s₁ dg)
  have ha2_s2 : a₂.natAbs.Coprime s₂ := ha2.coprime_dvd_right (dvd_mul_left s₂ dg)
  set x1 : ZMod (dg * s₁) := (a₁ : ZMod (dg * s₁)) * (↑(ZMod.unitOfCoprime n₁ hn1)⁻¹ : ZMod (dg * s₁))
  set x2 : ZMod s₂ := (a₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime n₂ hn2_s2)⁻¹ : ZMod s₂)
  set cr := Nat.chineseRemainder hcop_dgs1_s2 x1.val x2.val
  set b₀ : ℤ := (cr.val : ℤ)
  have hb0_dgs1 : (b₀ : ZMod (dg * s₁)) = x1 := by
    dsimp only [b₀]
    rw [Int.cast_natCast]
    calc (cr.val : ZMod (dg * s₁)) = (x1.val : ZMod (dg * s₁)) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr cr.property.1
      _ = x1 := ZMod.natCast_zmod_val x1
  have hb0_s2 : (b₀ : ZMod s₂) = x2 := by
    dsimp only [b₀]
    rw [Int.cast_natCast]
    calc (cr.val : ZMod s₂) = (x2.val : ZMod s₂) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr cr.property.2
      _ = x2 := ZMod.natCast_zmod_val x2
  have hb0_dg : (b₀ : ZMod dg) = (a₁ : ZMod dg) * (↑(ZMod.unitOfCoprime n₁ hn1_dg)⁻¹ : ZMod dg) := by
    have hcast := congrArg (ZMod.castHom (dvd_mul_right dg s₁) (ZMod dg)) hb0_dgs1
    simp only [map_intCast, map_mul, x1] at hcast
    rw [hcast]
    congr 1
    have hu : (n₁ : ZMod dg) * (ZMod.castHom (dvd_mul_right dg s₁) (ZMod dg)
        (↑(ZMod.unitOfCoprime n₁ hn1)⁻¹ : ZMod (dg * s₁))) = 1 := by
      have h1 : (n₁ : ZMod (dg * s₁)) * (↑(ZMod.unitOfCoprime n₁ hn1)⁻¹ : ZMod (dg * s₁)) = 1 := by
        exact_mod_cast Units.mul_inv (ZMod.unitOfCoprime n₁ hn1)
      have h2 := congrArg (ZMod.castHom (dvd_mul_right dg s₁) (ZMod dg)) h1
      simpa [map_mul, map_natCast, map_one] using h2
    have hu2 : (n₁ : ZMod dg) * (↑(ZMod.unitOfCoprime n₁ hn1_dg)⁻¹ : ZMod dg) = 1 := by
      exact_mod_cast Units.mul_inv (ZMod.unitOfCoprime n₁ hn1_dg)
    have hmul := congrArg ((↑(ZMod.unitOfCoprime n₁ hn1_dg)⁻¹ : ZMod dg) * ·) (hu.trans hu2.symm)
    have hinv : (↑(ZMod.unitOfCoprime n₁ hn1_dg)⁻¹ : ZMod dg) * (n₁ : ZMod dg) = 1 := by
      exact_mod_cast Units.inv_mul (ZMod.unitOfCoprime n₁ hn1_dg)
    simpa only [← mul_assoc, hinv, one_mul] using hmul
  have hb0_s1 : (b₀ : ZMod s₁) = (a₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime n₁ hn1_s1)⁻¹ : ZMod s₁) := by
    have hcast := congrArg (ZMod.castHom (dvd_mul_left s₁ dg) (ZMod s₁)) hb0_dgs1
    simp only [map_intCast, map_mul, x1] at hcast
    rw [hcast]
    congr 1
    have hu : (n₁ : ZMod s₁) * (ZMod.castHom (dvd_mul_left s₁ dg) (ZMod s₁)
        (↑(ZMod.unitOfCoprime n₁ hn1)⁻¹ : ZMod (dg * s₁))) = 1 := by
      have h1 : (n₁ : ZMod (dg * s₁)) * (↑(ZMod.unitOfCoprime n₁ hn1)⁻¹ : ZMod (dg * s₁)) = 1 := by
        exact_mod_cast Units.mul_inv (ZMod.unitOfCoprime n₁ hn1)
      have h2 := congrArg (ZMod.castHom (dvd_mul_left s₁ dg) (ZMod s₁)) h1
      simpa [map_mul, map_natCast, map_one] using h2
    have hu2 : (n₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime n₁ hn1_s1)⁻¹ : ZMod s₁) = 1 := by
      exact_mod_cast Units.mul_inv (ZMod.unitOfCoprime n₁ hn1_s1)
    have hmul := congrArg ((↑(ZMod.unitOfCoprime n₁ hn1_s1)⁻¹ : ZMod s₁) * ·) (hu.trans hu2.symm)
    have hinv : (↑(ZMod.unitOfCoprime n₁ hn1_s1)⁻¹ : ZMod s₁) * (n₁ : ZMod s₁) = 1 := by
      exact_mod_cast Units.inv_mul (ZMod.unitOfCoprime n₁ hn1_s1)
    simpa only [← mul_assoc, hinv, one_mul] using hmul
  have hb0_dg2 : (b₀ : ZMod dg) * (n₂ : ZMod dg) = (a₂ : ZMod dg) := by
    have hcompZ : (a₁ : ZMod dg) * (n₂ : ZMod dg) = (a₂ : ZMod dg) * (n₁ : ZMod dg) := by
      have h0 : ((a₁ * (n₂ : ℤ) - a₂ * (n₁ : ℤ) : ℤ) : ZMod dg) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ dg).mpr hcompat
      push_cast at h0; exact sub_eq_zero.mp h0
    rw [hb0_dg]
    have hinv : (↑(ZMod.unitOfCoprime n₁ hn1_dg)⁻¹ : ZMod dg) * (n₁ : ZMod dg) = 1 := by
      exact_mod_cast Units.inv_mul (ZMod.unitOfCoprime n₁ hn1_dg)
    calc (a₁ : ZMod dg) * (↑(ZMod.unitOfCoprime n₁ hn1_dg)⁻¹ : ZMod dg) * (n₂ : ZMod dg)
        = (↑(ZMod.unitOfCoprime n₁ hn1_dg)⁻¹ : ZMod dg) * ((a₁ : ZMod dg) * (n₂ : ZMod dg)) := by ring
      _ = (↑(ZMod.unitOfCoprime n₁ hn1_dg)⁻¹ : ZMod dg) * ((a₂ : ZMod dg) * (n₁ : ZMod dg)) := by rw [hcompZ]
      _ = (a₂ : ZMod dg) * ((↑(ZMod.unitOfCoprime n₁ hn1_dg)⁻¹ : ZMod dg) * (n₁ : ZMod dg)) := by ring
      _ = (a₂ : ZMod dg) := by rw [hinv, mul_one]
  -- Equivalence of the filter condition with `(m : ℤ) ≡ b₀ [ZMOD W]`
  have hcond_iff : ∀ m : ℕ,
      (Nat.Coprime m W ∧
        ((dg * s₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a₁) ∧
        ((dg * s₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a₂)) ↔
      (m : ℤ) ≡ b₀ [ZMOD (W : ℤ)] := by
    intro m
    rw [← ZMod.intCast_eq_intCast_iff]
    constructor
    · rintro ⟨_, hd1, hd2⟩
      have hm1 : (m : ZMod (dg * s₁)) = x1 := by
        have hz : ((m : ZMod (dg * s₁)) * (n₁ : ZMod (dg * s₁)) - (a₁ : ZMod (dg * s₁))) = 0 := by
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (dg * s₁)).mpr hd1
          simpa [Int.cast_sub, Int.cast_natCast, Nat.cast_mul] using h0
        have heq := sub_eq_zero.mp hz
        have hmul := congrArg (· * (↑(ZMod.unitOfCoprime n₁ hn1)⁻¹ : ZMod (dg * s₁))) heq
        have hinv : (n₁ : ZMod (dg * s₁)) * (↑(ZMod.unitOfCoprime n₁ hn1)⁻¹ : ZMod (dg * s₁)) = 1 := by
          exact_mod_cast Units.mul_inv (ZMod.unitOfCoprime n₁ hn1)
        simpa only [mul_assoc, hinv, mul_one] using hmul
      have hm2 : (m : ZMod s₂) = x2 := by
        have hd2s : (s₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a₂) :=
          dvd_trans (by exact_mod_cast dvd_mul_left s₂ dg) hd2
        have hz : ((m : ZMod s₂) * (n₂ : ZMod s₂) - (a₂ : ZMod s₂)) = 0 := by
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ s₂).mpr hd2s
          simpa [Int.cast_sub, Int.cast_natCast, Nat.cast_mul] using h0
        have heq := sub_eq_zero.mp hz
        have hmul := congrArg (· * (↑(ZMod.unitOfCoprime n₂ hn2_s2)⁻¹ : ZMod s₂)) heq
        have hinv : (n₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime n₂ hn2_s2)⁻¹ : ZMod s₂) = 1 := by
          exact_mod_cast Units.mul_inv (ZMod.unitOfCoprime n₂ hn2_s2)
        simpa only [mul_assoc, hinv, mul_one] using hmul
      apply (ZMod.chineseRemainder hcop_dgs1_s2).injective
      ext
      · simpa [ZMod.chineseRemainder, hb0_dgs1] using hm1
      · simpa [ZMod.chineseRemainder, hb0_s2] using hm2
    · intro hmW
      have hm_dgs1 : (m : ZMod (dg * s₁)) = x1 := by
        have h := congrArg (ZMod.castHom (dvd_mul_right (dg * s₁) s₂) (ZMod (dg * s₁))) hmW
        simpa [map_intCast, hb0_dgs1] using h
      have hm_dg : (m : ZMod dg) = (b₀ : ZMod dg) := by
        have h := congrArg (ZMod.castHom (dvd_mul_right dg s₁) (ZMod dg)) hm_dgs1
        have h2 := congrArg (ZMod.castHom (dvd_mul_right dg s₁) (ZMod dg)) hb0_dgs1
        simpa [map_intCast] using h.trans h2.symm
      have hm_s2 : (m : ZMod s₂) = x2 := by
        have h := congrArg (ZMod.castHom (dvd_mul_left s₂ (dg * s₁)) (ZMod s₂)) hmW
        simpa [map_intCast, hb0_s2] using h
      have hd1 : ((dg * s₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a₁) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [hm_dgs1]; dsimp only [x1]
        have hinv : (↑(ZMod.unitOfCoprime n₁ hn1)⁻¹ : ZMod (dg * s₁)) * (n₁ : ZMod (dg * s₁)) = 1 := by
          exact_mod_cast Units.inv_mul (ZMod.unitOfCoprime n₁ hn1)
        calc (a₁ : ZMod (dg * s₁)) * (↑(ZMod.unitOfCoprime n₁ hn1)⁻¹ : ZMod (dg * s₁)) * (n₁ : ZMod (dg * s₁)) -
              (a₁ : ZMod (dg * s₁))
            = (a₁ : ZMod (dg * s₁)) * ((↑(ZMod.unitOfCoprime n₁ hn1)⁻¹ : ZMod (dg * s₁)) * (n₁ : ZMod (dg * s₁))) -
              (a₁ : ZMod (dg * s₁)) := by ring
          _ = 0 := by rw [hinv, mul_one, sub_self]
      have hd2_dg : (dg : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a₂) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [hm_dg, hb0_dg2, sub_self]
      have hd2_s2 : (s₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a₂) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [hm_s2]; dsimp only [x2]
        have hinv : (↑(ZMod.unitOfCoprime n₂ hn2_s2)⁻¹ : ZMod s₂) * (n₂ : ZMod s₂) = 1 := by
          exact_mod_cast Units.inv_mul (ZMod.unitOfCoprime n₂ hn2_s2)
        rw [mul_assoc, hinv, mul_one, sub_self]
      have hd2 : ((dg * s₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a₂) := by
        push_cast; exact hcop_dg_s2.isCoprime.mul_dvd hd2_dg hd2_s2
      have hm_cop_dgs1 : m.Coprime (dg * s₁) := by
        have hmn : (m * n₁).Coprime (dg * s₁) := by
          obtain ⟨k, hk⟩ := hd1
          have h1 : (((m * n₁ : ℕ) : ℤ)) = a₁ + ((dg * s₁ : ℕ) : ℤ) * k := by linarith
          have haZ : IsCoprime a₁ ((dg * s₁ : ℕ) : ℤ) :=
            Int.isCoprime_iff_nat_coprime.mpr (by rw [Int.natAbs_natCast]; exact ha1)
          have hmnZ : IsCoprime ((m * n₁ : ℕ) : ℤ) ((dg * s₁ : ℕ) : ℤ) := by
            rw [h1]; simpa [add_comm] using haZ.add_mul_left_left k
          have h2 := Int.isCoprime_iff_nat_coprime.mp hmnZ
          rwa [Int.natAbs_natCast, Int.natAbs_natCast] at h2
        exact (Nat.coprime_mul_iff_left.mp hmn).1
      have hm_cop_s2 : m.Coprime s₂ := by
        have hmn : (m * n₂).Coprime s₂ := by
          obtain ⟨k, hk⟩ := hd2_s2
          have h1 : (((m * n₂ : ℕ) : ℤ)) = a₂ + (s₂ : ℤ) * k := by linarith
          have haZ : IsCoprime a₂ (s₂ : ℤ) :=
            Int.isCoprime_iff_nat_coprime.mpr (by rw [Int.natAbs_natCast]; exact ha2_s2)
          have hmnZ : IsCoprime ((m * n₂ : ℕ) : ℤ) (s₂ : ℤ) := by
            rw [h1]; simpa [add_comm] using haZ.add_mul_left_left k
          have h2 := Int.isCoprime_iff_nat_coprime.mp hmnZ
          rwa [Int.natAbs_natCast, Int.natAbs_natCast] at h2
        exact (Nat.coprime_mul_iff_left.mp hmn).1
      exact ⟨hm_cop_dgs1.mul_right hm_cop_s2, hd1, hd2⟩
  -- Rewrite LHS as shifted lattice sum mod `W` and apply `poisson_Icc_modEq`
  have hLHS : (∑ m ∈ Finset.Icc 1 M_cap,
      if Nat.Coprime m W ∧
          ((dg * s₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a₁) ∧
          ((dg * s₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a₂) then
        ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ)
      else 0) =
      ∑ m ∈ (Finset.Icc 1 M_cap).filter (fun m : ℕ => (m : ℤ) ≡ b₀ [ZMOD (W : ℤ)]),
        dispPhiS ((m : ℝ) / M) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hc : (m : ℤ) ≡ b₀ [ZMOD (W : ℤ)]
    · rw [ite_eq_left ((hcond_iff m).mpr hc), ite_eq_left hc, dispPhiS_apply]
    · rw [ite_eq_right (fun h => hc ((hcond_iff m).mp h)), ite_eq_right hc]
  have hsuppS : ∀ x : ℝ, x ∉ Set.Icc (1 / 2 : ℝ) (5 / 2) → dispPhiS x = 0 := fun x hx => by
    rw [dispPhiS_apply, dispPhi_eq_zero_of_not_mem hx, Complex.ofReal_zero]
  rw [hLHS, poisson_Icc_modEq dispPhiS hsuppS hM hW1 hMcap b₀]
  refine congrArg (fun z : ℂ => (((M / (W : ℝ)) : ℝ) : ℂ) * z) (tsum_congr fun h => ?_)
  refine congrArg (fun z : ℂ => 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) * z) ?_
  -- 3-way CRT phase identity via `crossCuspExp_reciprocity` twice!
  have hcop1 : Nat.Coprime (n₁ * s₁ * s₂) dg :=
    (hn1_dg.mul_left hcop_dg_s1.symm).mul_left hcop_dg_s2.symm
  have hcop2 : Nat.Coprime (n₁ * dg * s₂) s₁ :=
    (hn1_s1.mul_left hcop_dg_s1).mul_left hcop_s1_s2.symm
  have hcop3 : Nat.Coprime (n₂ * dg * s₁) s₂ :=
    (hn2_s2.mul_left hcop_dg_s2).mul_left hcop_s1_s2
  have hrec1 := crossCuspExp_reciprocity hcop_dgs1_s2 (b₀ * h)
  have hW_cast : ((W : ℕ) : ℝ) = ((dg * s₁ : ℕ) : ℝ) * (s₂ : ℝ) := by
    dsimp only [W]; push_cast; ring
  rw [hW_cast, ← hrec1]
  -- Split the `dg * s₁` factor using `crossCuspExp_reciprocity hcop_dg_s1`!
  set u_s2 : ℕ := ((↑(ZMod.unitOfCoprime s₂ hcop_dgs1_s2.symm)⁻¹ : ZMod (dg * s₁))).val
  have hu_s2_mod : (s₂ : ZMod (dg * s₁)) * (u_s2 : ZMod (dg * s₁)) = 1 := by
    dsimp only [u_s2]; rw [ZMod.natCast_zmod_val]
    exact_mod_cast Units.mul_inv (ZMod.unitOfCoprime s₂ hcop_dgs1_s2.symm)
  have hmid : ZMod.stdAddChar (((b₀ * h : ℤ) : ZMod (dg * s₁)) *
      (↑(ZMod.unitOfCoprime s₂ hcop_dgs1_s2.symm)⁻¹ : ZMod (dg * s₁))) =
      crossCuspExp (((b₀ * h * (u_s2 : ℤ) : ℤ) : ℝ) / ((dg : ℝ) * (s₁ : ℝ))) := by
    have h1 : (((b₀ * h : ℤ) : ZMod (dg * s₁)) *
        (↑(ZMod.unitOfCoprime s₂ hcop_dgs1_s2.symm)⁻¹ : ZMod (dg * s₁))) =
        ((b₀ * h * (u_s2 : ℤ) : ℤ) : ZMod (dg * s₁)) := by
      push_cast; dsimp only [u_s2]; rw [ZMod.natCast_zmod_val]
    rw [h1, stdAddChar_intCast_eq_e, Nat.cast_mul]
  rw [hmid, ← crossCuspExp_reciprocity hcop_dg_s1 (b₀ * h * (u_s2 : ℤ))]
  -- Now match each of the 3 `ZMod.stdAddChar` factors to `type2PhaseDG`, `type2PhaseS1`, `type2PhaseS2`!
  have hF_dg : ZMod.stdAddChar (((b₀ * h * (u_s2 : ℤ) : ℤ) : ZMod dg) *
      (↑(ZMod.unitOfCoprime s₁ hcop_dg_s1.symm)⁻¹ : ZMod dg)) =
      type2PhaseDG d g s₁ s₂ n₁ a₁ h := by
    unfold type2PhaseDG
    rw [dite_eq_left ⟨hdg1, hcop1⟩]
    refine congrArg ZMod.stdAddChar ?_
    have hu_dg : (s₂ : ZMod dg) * (u_s2 : ZMod dg) = 1 := by
      have h0 := congrArg (ZMod.castHom (dvd_mul_right dg s₁) (ZMod dg)) hu_s2_mod
      simpa [map_mul, map_natCast, map_one] using h0
    have hinv_all : ((n₁ * s₁ * s₂ : ℕ) : ZMod dg) *
        ((↑(ZMod.unitOfCoprime n₁ hn1_dg)⁻¹ : ZMod dg) *
          (↑(ZMod.unitOfCoprime s₁ hcop_dg_s1.symm)⁻¹ : ZMod dg) * (u_s2 : ZMod dg)) = 1 := by
      have h1 : (n₁ : ZMod dg) * (↑(ZMod.unitOfCoprime n₁ hn1_dg)⁻¹ : ZMod dg) = 1 := by
        exact_mod_cast Units.mul_inv (ZMod.unitOfCoprime n₁ hn1_dg)
      have h2 : (s₁ : ZMod dg) * (↑(ZMod.unitOfCoprime s₁ hcop_dg_s1.symm)⁻¹ : ZMod dg) = 1 := by
        exact_mod_cast Units.mul_inv (ZMod.unitOfCoprime s₁ hcop_dg_s1.symm)
      push_cast
      calc (n₁ : ZMod dg) * (s₁ : ZMod dg) * (s₂ : ZMod dg) *
            ((↑(ZMod.unitOfCoprime n₁ hn1_dg)⁻¹ : ZMod dg) *
              (↑(ZMod.unitOfCoprime s₁ hcop_dg_s1.symm)⁻¹ : ZMod dg) * (u_s2 : ZMod dg))
          = ((n₁ : ZMod dg) * (↑(ZMod.unitOfCoprime n₁ hn1_dg)⁻¹ : ZMod dg)) *
            ((s₁ : ZMod dg) * (↑(ZMod.unitOfCoprime s₁ hcop_dg_s1.symm)⁻¹ : ZMod dg)) *
            ((s₂ : ZMod dg) * (u_s2 : ZMod dg)) := by ring
        _ = 1 := by rw [h1, h2, hu_dg]; ring
    have hinv_eq : (↑(ZMod.unitOfCoprime n₁ hn1_dg)⁻¹ : ZMod dg) *
        (↑(ZMod.unitOfCoprime s₁ hcop_dg_s1.symm)⁻¹ : ZMod dg) * (u_s2 : ZMod dg) =
        (↑(ZMod.unitOfCoprime (n₁ * s₁ * s₂) hcop1)⁻¹ : ZMod dg) := by
      have h0 : (↑(ZMod.unitOfCoprime (n₁ * s₁ * s₂) hcop1)⁻¹ : ZMod dg) *
          ((n₁ * s₁ * s₂ : ℕ) : ZMod dg) = 1 := by
        exact_mod_cast Units.inv_mul (ZMod.unitOfCoprime (n₁ * s₁ * s₂) hcop1)
      have hmul := congrArg ((↑(ZMod.unitOfCoprime (n₁ * s₁ * s₂) hcop1)⁻¹ : ZMod dg) * ·) hinv_all
      simpa only [← mul_assoc, h0, one_mul, mul_one] using hmul
    push_cast; rw [hb0_dg, ← hinv_eq]; ring
  have hF_s1 : ZMod.stdAddChar (((b₀ * h * (u_s2 : ℤ) : ℤ) : ZMod s₁) *
      (↑(ZMod.unitOfCoprime dg hcop_dg_s1)⁻¹ : ZMod s₁)) =
      type2PhaseS1 d g s₁ s₂ n₁ a₁ h := by
    unfold type2PhaseS1
    rw [dite_eq_left ⟨hs1, hcop2⟩]
    refine congrArg ZMod.stdAddChar ?_
    have hu_s1 : (s₂ : ZMod s₁) * (u_s2 : ZMod s₁) = 1 := by
      have h0 := congrArg (ZMod.castHom (dvd_mul_left s₁ dg) (ZMod s₁)) hu_s2_mod
      simpa [map_mul, map_natCast, map_one] using h0
    have hinv_all : ((n₁ * dg * s₂ : ℕ) : ZMod s₁) *
        ((↑(ZMod.unitOfCoprime n₁ hn1_s1)⁻¹ : ZMod s₁) *
          (↑(ZMod.unitOfCoprime dg hcop_dg_s1)⁻¹ : ZMod s₁) * (u_s2 : ZMod s₁)) = 1 := by
      have h1 : (n₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime n₁ hn1_s1)⁻¹ : ZMod s₁) = 1 := by
        exact_mod_cast Units.mul_inv (ZMod.unitOfCoprime n₁ hn1_s1)
      have h2 : (dg : ZMod s₁) * (↑(ZMod.unitOfCoprime dg hcop_dg_s1)⁻¹ : ZMod s₁) = 1 := by
        exact_mod_cast Units.mul_inv (ZMod.unitOfCoprime dg hcop_dg_s1)
      push_cast
      calc (n₁ : ZMod s₁) * (dg : ZMod s₁) * (s₂ : ZMod s₁) *
            ((↑(ZMod.unitOfCoprime n₁ hn1_s1)⁻¹ : ZMod s₁) *
              (↑(ZMod.unitOfCoprime dg hcop_dg_s1)⁻¹ : ZMod s₁) * (u_s2 : ZMod s₁))
          = ((n₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime n₁ hn1_s1)⁻¹ : ZMod s₁)) *
            ((dg : ZMod s₁) * (↑(ZMod.unitOfCoprime dg hcop_dg_s1)⁻¹ : ZMod s₁)) *
            ((s₂ : ZMod s₁) * (u_s2 : ZMod s₁)) := by ring
        _ = 1 := by rw [h1, h2, hu_s1]; ring
    have hinv_eq : (↑(ZMod.unitOfCoprime n₁ hn1_s1)⁻¹ : ZMod s₁) *
        (↑(ZMod.unitOfCoprime dg hcop_dg_s1)⁻¹ : ZMod s₁) * (u_s2 : ZMod s₁) =
        (↑(ZMod.unitOfCoprime (n₁ * dg * s₂) hcop2)⁻¹ : ZMod s₁) := by
      have h0 : (↑(ZMod.unitOfCoprime (n₁ * dg * s₂) hcop2)⁻¹ : ZMod s₁) *
          ((n₁ * dg * s₂ : ℕ) : ZMod s₁) = 1 := by
        exact_mod_cast Units.inv_mul (ZMod.unitOfCoprime (n₁ * dg * s₂) hcop2)
      have hmul := congrArg ((↑(ZMod.unitOfCoprime (n₁ * dg * s₂) hcop2)⁻¹ : ZMod s₁) * ·) hinv_all
      simpa only [← mul_assoc, h0, one_mul, mul_one] using hmul
    push_cast; rw [hb0_s1, ← hinv_eq]; ring
  have hF_s2 : ZMod.stdAddChar (((b₀ * h : ℤ) : ZMod s₂) *
      (↑(ZMod.unitOfCoprime (dg * s₁) hcop_dgs1_s2)⁻¹ : ZMod s₂)) =
      type2PhaseS2 d g s₁ s₂ n₂ a₂ h := by
    unfold type2PhaseS2
    rw [dite_eq_left ⟨hs2, hcop3⟩]
    refine congrArg ZMod.stdAddChar ?_
    have hinv_all : ((n₂ * dg * s₁ : ℕ) : ZMod s₂) *
        ((↑(ZMod.unitOfCoprime n₂ hn2_s2)⁻¹ : ZMod s₂) *
          (↑(ZMod.unitOfCoprime (dg * s₁) hcop_dgs1_s2)⁻¹ : ZMod s₂)) = 1 := by
      have h1 : (n₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime n₂ hn2_s2)⁻¹ : ZMod s₂) = 1 := by
        exact_mod_cast Units.mul_inv (ZMod.unitOfCoprime n₂ hn2_s2)
      have h2 : ((dg * s₁ : ℕ) : ZMod s₂) * (↑(ZMod.unitOfCoprime (dg * s₁) hcop_dgs1_s2)⁻¹ : ZMod s₂) = 1 := by
        exact_mod_cast Units.mul_inv (ZMod.unitOfCoprime (dg * s₁) hcop_dgs1_s2)
      have hcast : ((n₂ * dg * s₁ : ℕ) : ZMod s₂) = (n₂ : ZMod s₂) * ((dg * s₁ : ℕ) : ZMod s₂) := by
        push_cast; ring
      rw [hcast]
      calc (n₂ : ZMod s₂) * ((dg * s₁ : ℕ) : ZMod s₂) *
            ((↑(ZMod.unitOfCoprime n₂ hn2_s2)⁻¹ : ZMod s₂) *
              (↑(ZMod.unitOfCoprime (dg * s₁) hcop_dgs1_s2)⁻¹ : ZMod s₂))
          = ((n₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime n₂ hn2_s2)⁻¹ : ZMod s₂)) *
            (((dg * s₁ : ℕ) : ZMod s₂) * (↑(ZMod.unitOfCoprime (dg * s₁) hcop_dgs1_s2)⁻¹ : ZMod s₂)) := by ring
        _ = 1 := by rw [h1, h2, mul_one]
    have hinv_eq : (↑(ZMod.unitOfCoprime n₂ hn2_s2)⁻¹ : ZMod s₂) *
        (↑(ZMod.unitOfCoprime (dg * s₁) hcop_dgs1_s2)⁻¹ : ZMod s₂) =
        (↑(ZMod.unitOfCoprime (n₂ * dg * s₁) hcop3)⁻¹ : ZMod s₂) := by
      have h0 : (↑(ZMod.unitOfCoprime (n₂ * dg * s₁) hcop3)⁻¹ : ZMod s₂) *
          ((n₂ * dg * s₁ : ℕ) : ZMod s₂) = 1 := by
        exact_mod_cast Units.inv_mul (ZMod.unitOfCoprime (n₂ * dg * s₁) hcop3)
      have hmul := congrArg ((↑(ZMod.unitOfCoprime (n₂ * dg * s₁) hcop3)⁻¹ : ZMod s₂) * ·) hinv_all
      simpa only [← mul_assoc, h0, one_mul, mul_one] using hmul
    push_cast; rw [hb0_s2]; dsimp only [x2]; rw [← hinv_eq]; ring
  rw [hF_dg, hF_s1, hF_s2]; ring

/-- Inner `m`-sum bound for `S₂`: exact main term `(M * φ(s₂) / W) * 𝓕 dispPhiS 0` plus
Ramanujan error `≤ C * τ(s₂)` (uniform in `M, q₁, s₂, n₁, a₁`!). -/
theorem type2_poisson_m_s2_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {q₁ s₂ M_cap n₁ : ℕ} {M : ℝ} {a₁ : ℤ},
        1 ≤ q₁ → 1 ≤ s₂ → q₁.Coprime s₂ → 0 < M → ⌈3 * M⌉₊ ≤ M_cap →
        n₁.Coprime q₁ → a₁.natAbs.Coprime q₁ →
        ‖(∑ m ∈ Finset.Icc 1 M_cap,
            if Nat.Coprime m (q₁ * s₂) ∧ (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a₁) then
              ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ)
            else 0) -
          (((M * (Nat.totient s₂ : ℝ) / ((q₁ * s₂ : ℕ) : ℝ)) : ℝ) : ℂ) *
            𝓕 (dispPhiS : ℝ → ℂ) 0‖ ≤
        C * (s₂.divisors.card : ℝ) := by
  obtain ⟨C2, hC2, hdec2⟩ := schwartz_fourier_decay dispPhiS 2
  refine ⟨8 * C2, by positivity, ?_⟩
  intro q₁ s₂ M_cap n₁ M a₁ hq1 hs2 hcop hM hMcap hn1 ha1
  set W := q₁ * s₂
  have hW1 : 1 ≤ W := Nat.mul_pos hq1 hs2
  let : NeZero q₁ := ⟨by omega⟩
  let : NeZero s₂ := ⟨by omega⟩
  let : NeZero W := ⟨by omega⟩
  set x1 : ZMod q₁ := (a₁ : ZMod q₁) * (↑(ZMod.unitOfCoprime n₁ hn1)⁻¹ : ZMod q₁)
  -- Fiber the `m`-sum by `b = (m : ZMod s₂) ∈ (ZMod s₂)ˣ`
  set crb : (ZMod s₂)ˣ → ℕ := fun b => (Nat.chineseRemainder hcop x1.val (b : ZMod s₂).val).val
  have hcrb_q1 : ∀ b : (ZMod s₂)ˣ, (crb b : ZMod q₁) = x1 := fun b => by
    dsimp only [crb]
    calc ((Nat.chineseRemainder hcop x1.val (b : ZMod s₂).val).val : ZMod q₁) = (x1.val : ZMod q₁) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.chineseRemainder hcop x1.val (b : ZMod s₂).val).property.1
      _ = x1 := ZMod.natCast_zmod_val x1
  have hcrb_s2 : ∀ b : (ZMod s₂)ˣ, (crb b : ZMod s₂) = (b : ZMod s₂) := fun b => by
    dsimp only [crb]
    calc ((Nat.chineseRemainder hcop x1.val (b : ZMod s₂).val).val : ZMod s₂) = ((b : ZMod s₂).val : ZMod s₂) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.chineseRemainder hcop x1.val (b : ZMod s₂).val).property.2
      _ = (b : ZMod s₂) := ZMod.natCast_zmod_val (b : ZMod s₂)
  have hfib : (∑ m ∈ Finset.Icc 1 M_cap,
        if Nat.Coprime m W ∧ (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a₁) then
          ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ)
        else 0) =
      ∑ b : (ZMod s₂)ˣ,
        ∑ m ∈ (Finset.Icc 1 M_cap).filter (fun m : ℕ =>
          (m : ℤ) ≡ (crb b : ℤ) [ZMOD (W : ℤ)]),
          dispPhiS ((m : ℝ) / M) := by
    rw [← Finset.sum_filter]
    symm
    have hmap := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.Icc 1 M_cap).filter (fun m : ℕ => Nat.Coprime m W ∧ (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a₁)))
      (t := (Finset.univ : Finset (ZMod s₂)ˣ))
      (g := fun m : ℕ => if h : m.Coprime s₂ then ZMod.unitOfCoprime m h else 1)
      (f := fun m : ℕ => ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ))
      (fun _ _ => Finset.mem_univ _)
    rw [← hmap]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr ?_ (fun m _ => dispPhiS_apply _)
    ext m
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hmI, hmW⟩
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_natCast] at hmW
      have hm_q1 : (m : ZMod q₁) = x1 := by
        have h1 := congrArg (ZMod.castHom (dvd_mul_right q₁ s₂) (ZMod q₁)) hmW
        simp only [map_natCast, hcrb_q1 b] at h1; exact h1
      have hm_s2 : (m : ZMod s₂) = (b : ZMod s₂) := by
        have h1 := congrArg (ZMod.castHom (dvd_mul_left s₂ q₁) (ZMod s₂)) hmW
        simp only [map_natCast, hcrb_s2 b] at h1; exact h1
      have hd1 : (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a₁) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [hm_q1]; dsimp only [x1]
        have hinv : (↑(ZMod.unitOfCoprime n₁ hn1)⁻¹ : ZMod q₁) * (n₁ : ZMod q₁) = 1 := by
          exact_mod_cast Units.inv_mul (ZMod.unitOfCoprime n₁ hn1)
        rw [mul_assoc, hinv, mul_one, sub_self]
      have hm_cop_s2 : m.Coprime s₂ := (ZMod.isUnit_iff_coprime m s₂).mp (hm_s2.symm ▸ b.isUnit)
      have hm_cop_q1 : m.Coprime q₁ := by
        have hmn : (m * n₁).Coprime q₁ := by
          obtain ⟨k, hk⟩ := hd1
          have h1 : (((m * n₁ : ℕ) : ℤ)) = a₁ + (q₁ : ℤ) * k := by linarith
          have haZ : IsCoprime a₁ (q₁ : ℤ) :=
            Int.isCoprime_iff_nat_coprime.mpr (by rw [Int.natAbs_natCast]; exact ha1)
          have hmnZ : IsCoprime ((m * n₁ : ℕ) : ℤ) (q₁ : ℤ) := by
            rw [h1]; simpa [add_comm] using haZ.add_mul_left_left k
          have h2 := Int.isCoprime_iff_nat_coprime.mp hmnZ
          rwa [Int.natAbs_natCast, Int.natAbs_natCast] at h2
        exact (Nat.coprime_mul_iff_left.mp hmn).1
      refine ⟨⟨hmI, hm_cop_q1.mul_right hm_cop_s2, hd1⟩, ?_⟩
      rw [dite_eq_left hm_cop_s2]
      exact Units.ext (by simpa [ZMod.coe_unitOfCoprime] using hm_s2)
    · rintro ⟨⟨hmI, hmWcop, hd1⟩, hgb⟩
      have hm_cop_s2 : m.Coprime s₂ := hmWcop.coprime_mul_left_right
      rw [dite_eq_left hm_cop_s2] at hgb
      have hm_s2 : (m : ZMod s₂) = (b : ZMod s₂) := by
        have := congrArg (fun u : (ZMod s₂)ˣ => (u : ZMod s₂)) hgb
        simpa [ZMod.coe_unitOfCoprime] using this
      have hm_q1 : (m : ZMod q₁) = x1 := by
        have hz : ((m : ZMod q₁) * (n₁ : ZMod q₁) - (a₁ : ZMod q₁)) = 0 := by
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q₁).mpr hd1
          simpa [Int.cast_sub, Int.cast_natCast, Nat.cast_mul] using h0
        have hmul := congrArg (· * (↑(ZMod.unitOfCoprime n₁ hn1)⁻¹ : ZMod q₁)) (sub_eq_zero.mp hz)
        have hinv : (n₁ : ZMod q₁) * (↑(ZMod.unitOfCoprime n₁ hn1)⁻¹ : ZMod q₁) = 1 := by
          exact_mod_cast Units.mul_inv (ZMod.unitOfCoprime n₁ hn1)
        simpa only [mul_assoc, hinv, mul_one] using hmul
      refine ⟨hmI, ?_⟩
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_eq_natCast_iff]
      have h1 : m ≡ crb b [MOD q₁] :=
        (ZMod.natCast_eq_natCast_iff m (crb b) q₁).mp (hm_q1.trans (hcrb_q1 b).symm)
      have h2 : m ≡ crb b [MOD s₂] :=
        (ZMod.natCast_eq_natCast_iff m (crb b) s₂).mp (hm_s2.trans (hcrb_s2 b).symm)
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
  -- Apply `poisson_Icc_modEq` to each `b`, swap `∑ b` inside `∑' h`, extract `h = 0`!
  have hsuppS : ∀ x : ℝ, x ∉ Set.Icc (1 / 2 : ℝ) (5 / 2) → dispPhiS x = 0 := fun x hx => by
    rw [dispPhiS_apply, dispPhi_eq_zero_of_not_mem hx, Complex.ofReal_zero]
  have hpois_b : ∀ b : (ZMod s₂)ˣ,
      (∑ m ∈ (Finset.Icc 1 M_cap).filter (fun m : ℕ =>
          (m : ℤ) ≡ (crb b : ℤ) [ZMOD (W : ℤ)]),
        dispPhiS ((m : ℝ) / M)) =
      (((M / (W : ℝ)) : ℝ) : ℂ) *
        ∑' h : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
          (ZMod.stdAddChar ((x1 * (h : ZMod q₁)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod q₁)) *
           ZMod.stdAddChar (((b : ZMod s₂) * (h : ZMod s₂)) * (↑(ZMod.unitOfCoprime q₁ hcop)⁻¹ : ZMod s₂))) := by
    intro b
    rw [poisson_Icc_modEq dispPhiS hsuppS hM hW1 hMcap (crb b : ℤ)]
    refine congrArg (fun z : ℂ => (((M / (W : ℝ)) : ℝ) : ℂ) * z) (tsum_congr fun h => ?_)
    refine congrArg (fun z : ℂ => 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) * z) ?_
    have hWcast : (W : ℝ) = (q₁ : ℝ) * (s₂ : ℝ) := by dsimp only [W]; push_cast; ring
    rw [hWcast, ← crossCuspExp_reciprocity hcop ((crb b : ℤ) * h)]
    rw [mul_comm (ZMod.stdAddChar _) (ZMod.stdAddChar _)]
    congr 1
    · congr 1; push_cast; rw [hcrb_q1 b]
    · congr 1; push_cast; rw [hcrb_s2 b]
  have hsumm_b : ∀ b : (ZMod s₂)ˣ,
      Summable (fun h : ℤ => 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
        (ZMod.stdAddChar ((x1 * (h : ZMod q₁)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod q₁)) *
         ZMod.stdAddChar (((b : ZMod s₂) * (h : ZMod s₂)) * (↑(ZMod.unitOfCoprime q₁ hcop)⁻¹ : ZMod s₂)))) := by
    intro b
    obtain ⟨hs_int, _⟩ := tsum_int_nonzero_inv_sq_le (div_pos hM (Nat.cast_pos.mpr hW1))
    have hs0 : Summable (fun h : ℤ => if h = 0 then C2 else 0) :=
      summable_of_ne_finset_zero (s := {0}) (fun h hh => ite_eq_right (by simpa using hh))
    refine Summable.of_norm_bounded ((hs_int.mul_left C2).add hs0) fun h => ?_
    rw [norm_mul, norm_mul]
    have hn1_z : ‖ZMod.stdAddChar ((x1 * (h : ZMod q₁)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod q₁))‖ = 1 := by
      set z := (x1 * (h : ZMod q₁)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod q₁)
      have hz : z = ((z.val : ℤ) : ZMod q₁) := by simp
      rw [hz, stdAddChar_intCast_eq_e, crossCuspExp_norm]
    have hn2_z : ‖ZMod.stdAddChar (((b : ZMod s₂) * (h : ZMod s₂)) * (↑(ZMod.unitOfCoprime q₁ hcop)⁻¹ : ZMod s₂))‖ = 1 := by
      set z := ((b : ZMod s₂) * (h : ZMod s₂)) * (↑(ZMod.unitOfCoprime q₁ hcop)⁻¹ : ZMod s₂)
      have hz : z = ((z.val : ℤ) : ZMod s₂) := by simp
      rw [hz, stdAddChar_intCast_eq_e, crossCuspExp_norm]
    rw [hn1_z, hn2_z, mul_one, mul_one]
    have hF := hdec2 ((h : ℝ) * M / (W : ℝ))
    have habs : |(h : ℝ) * M / (W : ℝ)| = (M / (W : ℝ)) * |(h : ℝ)| := by
      rw [abs_div, abs_mul, abs_of_pos hM, abs_of_pos (Nat.cast_pos.mpr hW1 : (0 : ℝ) < (W : ℝ))]; ring
    rw [habs] at hF
    by_cases hh : h = 0
    · subst hh; simp only [ite_eq_right (not_not.mpr rfl), mul_zero, zero_add] at hF ⊢
      have : (if (0 : ℤ) = 0 then C2 else 0) = C2 := by simp
      simpa using hF
    · rw [ite_eq_left hh, ite_eq_right hh, add_zero]
      calc ‖𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ))‖
          ≤ C2 / (1 + M / (W : ℝ) * |(h : ℝ)|) ^ 2 := hF
        _ = C2 * (1 / (1 + M / (W : ℝ) * |(h : ℝ)|) ^ 2) := by ring
  -- Rewrite total sum as `(M/W) * ∑' h, 𝓕(...) * phase_q1(h) * kloostermanSum s₂ 0 (h * q₁⁻¹)`
  have htot : (∑ m ∈ Finset.Icc 1 M_cap,
        if Nat.Coprime m W ∧ (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a₁) then
          ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ)
        else 0) =
      (((M / (W : ℝ)) : ℝ) : ℂ) *
        ∑' h : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
          ZMod.stdAddChar ((x1 * (h : ZMod q₁)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod q₁)) *
          kloostermanSum s₂ 0 ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime q₁ hcop)⁻¹ : ZMod s₂)) := by
    rw [hfib, Finset.sum_congr rfl (fun b _ => hpois_b b), ← Finset.mul_sum]
    refine congrArg (fun z : ℂ => (((M / (W : ℝ)) : ℝ) : ℂ) * z) ?_
    rw [← Summable.tsum_finsetSum (fun b _ => hsumm_b b)]
    refine tsum_congr fun h => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]
    refine congrArg (fun z : ℂ => (𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
      ZMod.stdAddChar ((x1 * (h : ZMod q₁)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod q₁))) * z) ?_
    unfold kloostermanSum
    refine Finset.sum_bij (fun b _ => b⁻¹) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => inv_injective h) (fun b _ => ⟨b⁻¹, Finset.mem_univ _, inv_inv b⟩) fun b _ => ?_
    simp only [zero_mul, zero_add, inv_inv]; congr 1; ring
  -- Separate `h = 0` term and bound `h ≠ 0` using `norm_kloostermanSum_zero_le_divisors` + `tsum_nonzero_div_inv_sq_le`!
  have hsumm_tot : Summable (fun h : ℤ => 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
      ZMod.stdAddChar ((x1 * (h : ZMod q₁)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod q₁)) *
      kloostermanSum s₂ 0 ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime q₁ hcop)⁻¹ : ZMod s₂))) := by
    have h1 := summable_sum (s := (Finset.univ : Finset (ZMod s₂)ˣ)) (fun b _ => hsumm_b b)
    refine h1.congr fun h => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]
    refine congrArg (fun z : ℂ => (𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
      ZMod.stdAddChar ((x1 * (h : ZMod q₁)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod q₁))) * z) ?_
    unfold kloostermanSum
    refine Finset.sum_bij (fun b _ => b⁻¹) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => inv_injective h) (fun b _ => ⟨b⁻¹, Finset.mem_univ _, inv_inv b⟩) fun b _ => ?_
    simp only [zero_mul, zero_add, inv_inv]; congr 1; ring
  have hzero_term : 𝓕 (dispPhiS : ℝ → ℂ) (((0 : ℤ) : ℝ) * M / (W : ℝ)) *
      ZMod.stdAddChar ((x1 * ((0 : ℤ) : ZMod q₁)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod q₁)) *
      kloostermanSum s₂ 0 (((0 : ℤ) : ZMod s₂) * (↑(ZMod.unitOfCoprime q₁ hcop)⁻¹ : ZMod s₂)) =
      (Nat.totient s₂ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 := by
    have hz0 : ZMod.stdAddChar (0 : ZMod q₁) = 1 := AddChar.map_zero_eq_one _
    simp only [Int.cast_zero, zero_mul, zero_div, mul_zero, hz0, mul_one,
      kloostermanSum_zero_zero]; ring
  have hdiff : (∑ m ∈ Finset.Icc 1 M_cap,
        if Nat.Coprime m W ∧ (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a₁) then
          ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ)
        else 0) -
      (((M * (Nat.totient s₂ : ℝ) / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 =
      (((M / (W : ℝ)) : ℝ) : ℂ) *
        ∑' h : ℤ, if h ≠ 0 then
          𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
          ZMod.stdAddChar ((x1 * (h : ZMod q₁)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod q₁)) *
          kloostermanSum s₂ 0 ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime q₁ hcop)⁻¹ : ZMod s₂))
        else 0 := by
    rw [htot]
    have hsplit : (∑' h : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
          ZMod.stdAddChar ((x1 * (h : ZMod q₁)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod q₁)) *
          kloostermanSum s₂ 0 ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime q₁ hcop)⁻¹ : ZMod s₂))) =
        (Nat.totient s₂ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 +
        ∑' h : ℤ, if h ≠ 0 then
          𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
          ZMod.stdAddChar ((x1 * (h : ZMod q₁)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod q₁)) *
          kloostermanSum s₂ 0 ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime q₁ hcop)⁻¹ : ZMod s₂))
        else 0 := by
      have hrew := hsumm_tot.tsum_eq_add_tsum_ite (0 : ℤ)
      rw [hzero_term] at hrew
      refine hrew.trans (congrArg (_ + ·) (tsum_congr fun h => ?_))
      by_cases hh : h = 0 <;> simp [hh]
    rw [hsplit, mul_add]
    have hmain : (((M / (W : ℝ)) : ℝ) : ℂ) * ((Nat.totient s₂ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0) =
        (((M * (Nat.totient s₂ : ℝ) / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 := by
      push_cast; ring
    rw [hmain, add_sub_cancel_left]
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hM.le (Nat.cast_nonneg W))]
  obtain ⟨hs_div, hbd_div⟩ := tsum_nonzero_div_inv_sq_le hs2 (div_pos hM (Nat.cast_pos.mpr hW1))
  have hterm : ∀ h : ℤ, ‖if h ≠ 0 then
        𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
        ZMod.stdAddChar ((x1 * (h : ZMod q₁)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod q₁)) *
        kloostermanSum s₂ 0 ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime q₁ hcop)⁻¹ : ZMod s₂))
      else 0‖ ≤
      C2 * (if h ≠ 0 then (1 / (1 + (M / (W : ℝ)) * |(h : ℝ)|) ^ 2) *
        (∑ e ∈ h.natAbs.divisors, if e ∣ s₂ then (e : ℝ) else 0) else 0) := by
    intro h
    by_cases hh : h ≠ 0
    · rw [ite_eq_left hh, ite_eq_left hh, norm_mul, norm_mul]
      have hnz : ‖ZMod.stdAddChar ((x1 * (h : ZMod q₁)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod q₁))‖ = 1 := by
        set z := (x1 * (h : ZMod q₁)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod q₁)
        have hz : z = ((z.val : ℤ) : ZMod q₁) := by simp
        rw [hz, stdAddChar_intCast_eq_e, crossCuspExp_norm]
      rw [hnz, mul_one]
      have hF := hdec2 ((h : ℝ) * M / (W : ℝ))
      have habs : |(h : ℝ) * M / (W : ℝ)| = (M / (W : ℝ)) * |(h : ℝ)| := by
        rw [abs_div, abs_mul, abs_of_pos hM, abs_of_pos (Nat.cast_pos.mpr hW1 : (0 : ℝ) < (W : ℝ))]; ring
      rw [habs] at hF
      have hK_eq : kloostermanSum s₂ 0 ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime q₁ hcop)⁻¹ : ZMod s₂)) =
          kloostermanSum s₂ 0 (h : ZMod s₂) := by
        rw [mul_comm]
        exact kloostermanSum_zero_mul_unit (ZMod.unitOfCoprime q₁ hcop)⁻¹ (h : ZMod s₂)
      have hK_bd : ‖kloostermanSum s₂ 0 (h : ZMod s₂)‖ ≤
          ∑ e ∈ h.natAbs.divisors, if e ∣ s₂ then (e : ℝ) else 0 := by
        refine (norm_kloostermanSum_zero_le_divisors (W := s₂) h).trans_eq ?_
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext e; simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨Int.natCast_dvd.mp h2, Int.natAbs_ne_zero.mpr hh⟩, h1⟩
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h2, by omega⟩, Int.natCast_dvd.mpr h1⟩
      rw [hK_eq]
      calc ‖𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ))‖ * ‖kloostermanSum s₂ 0 (h : ZMod s₂)‖
          ≤ (C2 / (1 + M / (W : ℝ) * |(h : ℝ)|) ^ 2) *
              (∑ e ∈ h.natAbs.divisors, if e ∣ s₂ then (e : ℝ) else 0) :=
            mul_le_mul hF hK_bd (norm_nonneg _) (by positivity)
        _ = C2 * ((1 / (1 + M / (W : ℝ) * |(h : ℝ)|) ^ 2) *
              (∑ e ∈ h.natAbs.divisors, if e ∣ s₂ then (e : ℝ) else 0)) := by ring
    · rw [ite_eq_right hh, ite_eq_right hh, norm_zero, mul_zero]
  have htsum_bd : ‖∑' h : ℤ, if h ≠ 0 then
        𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
        ZMod.stdAddChar ((x1 * (h : ZMod q₁)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod q₁)) *
        kloostermanSum s₂ 0 ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime q₁ hcop)⁻¹ : ZMod s₂))
      else 0‖ ≤ C2 * (8 * (s₂.divisors.card : ℝ) / (M / (W : ℝ))) := by
    calc _ ≤ ∑' h : ℤ, ‖if h ≠ 0 then
            𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
            ZMod.stdAddChar ((x1 * (h : ZMod q₁)) * (↑(ZMod.unitOfCoprime s₂ hcop.symm)⁻¹ : ZMod q₁)) *
            kloostermanSum s₂ 0 ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime q₁ hcop)⁻¹ : ZMod s₂))
          else 0‖ := norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hs_div.mul_left C2))
      _ ≤ ∑' h : ℤ, C2 * (if h ≠ 0 then (1 / (1 + (M / (W : ℝ)) * |(h : ℝ)|) ^ 2) *
            (∑ e ∈ h.natAbs.divisors, if e ∣ s₂ then (e : ℝ) else 0) else 0) :=
          Summable.tsum_le_tsum hterm
            (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hs_div.mul_left C2)) (hs_div.mul_left C2)
      _ = C2 * ∑' h : ℤ, if h ≠ 0 then (1 / (1 + (M / (W : ℝ)) * |(h : ℝ)|) ^ 2) *
            (∑ e ∈ h.natAbs.divisors, if e ∣ s₂ then (e : ℝ) else 0) else 0 := tsum_mul_left
      _ ≤ C2 * (8 * (s₂.divisors.card : ℝ) / (M / (W : ℝ))) := mul_le_mul_of_nonneg_left hbd_div hC2.le
  have hMW_pos : (0 : ℝ) < M / (W : ℝ) := div_pos hM (Nat.cast_pos.mpr hW1)
  calc (M / (W : ℝ)) * _
      ≤ (M / (W : ℝ)) * (C2 * (8 * (s₂.divisors.card : ℝ) / (M / (W : ℝ)))) :=
        mul_le_mul_of_nonneg_left htsum_bd hMW_pos.le
    _ = 8 * C2 * (s₂.divisors.card : ℝ) := by field_simp [hMW_pos.ne']

/-! ### 3. Counting `(d, g)` pairs divisible by `m` and Stage-1 `S₁*^{≠ 1}(h = 0)` bound -/

/-- Count of `(d, g) ∈ Icc D (2 * D) ×ˢ Icc G (2 * G)` with `m ∣ d * g`:
at most `4 * D * G * τ(m) / m`. -/
theorem card_dg_pairs_dvd_le (D G m : ℕ) (hD : 1 ≤ D) (hG : 1 ≤ G) (hm : 1 ≤ m) :
    (((Finset.Icc D (2 * D) ×ˢ Finset.Icc G (2 * G)).filter (fun dg : ℕ × ℕ => m ∣ dg.1 * dg.2)).card : ℝ) ≤
      4 * (D : ℝ) * (G : ℝ) * (m.divisors.card : ℝ) / (m : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  -- Fiber by `u = Nat.gcd m dg.1 ∈ m.divisors`: then `u ∣ dg.1` and `(m / u) ∣ dg.2`!
  have hsub : (Finset.Icc D (2 * D) ×ˢ Finset.Icc G (2 * G)).filter (fun dg : ℕ × ℕ => m ∣ dg.1 * dg.2) ⊆
      m.divisors.biUnion (fun u =>
        ((Finset.Icc 1 (2 * D / u)).image (fun k => u * k)) ×ˢ
        ((Finset.Icc 1 (2 * G / (m / u))).image (fun l => (m / u) * l))) := by
    intro dg hdg
    obtain ⟨hdgP, hmdvd⟩ := Finset.mem_filter.mp hdg
    obtain ⟨hdI, hgI⟩ := Finset.mem_product.mp hdgP
    have hd1 : 1 ≤ dg.1 := by have := (Finset.mem_Icc.mp hdI).1; omega
    have hg1 : 1 ≤ dg.2 := by have := (Finset.mem_Icc.mp hgI).1; omega
    set u := Nat.gcd m dg.1
    have hu_pos : 1 ≤ u := Nat.gcd_pos_of_pos_left dg.1 hm
    have hu_dvd_m : u ∣ m := Nat.gcd_dvd_left m dg.1
    have hu_dvd_d : u ∣ dg.1 := Nat.gcd_dvd_right m dg.1
    have hmu_pos : 1 ≤ m / u := Nat.div_pos (Nat.le_of_dvd hm hu_dvd_m) hu_pos
    have hcop_mu : (m / u).Coprime (dg.1 / u) := Nat.coprime_div_gcd_div_gcd hu_pos
    have hmu_dvd_g : (m / u) ∣ dg.2 := by
      have h1 : u * (m / u) ∣ u * ((dg.1 / u) * dg.2) := by
        rw [Nat.mul_div_cancel' hu_dvd_m, ← mul_assoc, Nat.mul_div_cancel' hu_dvd_d]
        exact hmdvd
      have h2 : (m / u) ∣ (dg.1 / u) * dg.2 := (mul_dvd_mul_iff_left (by omega : u ≠ 0)).mp h1
      exact hcop_mu.dvd_of_dvd_mul_left h2
    refine Finset.mem_biUnion.mpr ⟨u, Nat.mem_divisors.mpr ⟨hu_dvd_m, by omega⟩, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · refine Finset.mem_image.mpr ⟨dg.1 / u, Finset.mem_Icc.mpr ⟨?_, ?_⟩, Nat.mul_div_cancel' hu_dvd_d⟩
      · exact Nat.div_pos (Nat.le_of_dvd hd1 hu_dvd_d) hu_pos
      · exact (Nat.le_div_iff_mul_le hu_pos).mpr (by rw [mul_comm, Nat.mul_div_cancel' hu_dvd_d]; exact (Finset.mem_Icc.mp hdI).2)
    · refine Finset.mem_image.mpr ⟨dg.2 / (m / u), Finset.mem_Icc.mpr ⟨?_, ?_⟩, Nat.mul_div_cancel' hmu_dvd_g⟩
      · exact Nat.div_pos (Nat.le_of_dvd hg1 hmu_dvd_g) hmu_pos
      · exact (Nat.le_div_iff_mul_le hmu_pos).mpr (by rw [mul_comm, Nat.mul_div_cancel' hmu_dvd_g]; exact (Finset.mem_Icc.mp hgI).2)
  have hcardN : ((Finset.Icc D (2 * D) ×ˢ Finset.Icc G (2 * G)).filter (fun dg : ℕ × ℕ => m ∣ dg.1 * dg.2)).card ≤
      ∑ u ∈ m.divisors, (2 * D / u) * (2 * G / (m / u)) := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans (Finset.sum_le_sum fun u _ => ?_))
    rw [Finset.card_product]
    refine Nat.mul_le_mul ?_ ?_
    · exact Finset.card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    · exact Finset.card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
  calc (((Finset.Icc D (2 * D) ×ˢ Finset.Icc G (2 * G)).filter (fun dg : ℕ × ℕ => m ∣ dg.1 * dg.2)).card : ℝ)
      ≤ ∑ u ∈ m.divisors, ((2 * D / u : ℕ) : ℝ) * ((2 * G / (m / u) : ℕ) : ℝ) := by exact_mod_cast hcardN
    _ ≤ ∑ _u ∈ m.divisors, (4 * (D : ℝ) * (G : ℝ) / (m : ℝ)) := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hu1 : 1 ≤ u := Nat.pos_of_mem_divisors hu
        have hudvd : u ∣ m := Nat.dvd_of_mem_divisors hu
        have hmu1 : 1 ≤ m / u := Nat.div_pos (Nat.le_of_dvd hm hudvd) hu1
        have h1 : ((2 * D / u : ℕ) : ℝ) ≤ (2 * (D : ℝ)) / (u : ℝ) := by
          simpa using (Nat.cast_div_le (m := 2 * D) (n := u) (α := ℝ))
        have h2 : ((2 * G / (m / u) : ℕ) : ℝ) ≤ (2 * (G : ℝ)) / ((m / u : ℕ) : ℝ) := by
          simpa using (Nat.cast_div_le (m := 2 * G) (n := m / u) (α := ℝ))
        have hum : (u : ℝ) * ((m / u : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hudvd
        calc ((2 * D / u : ℕ) : ℝ) * ((2 * G / (m / u) : ℕ) : ℝ)
            ≤ ((2 * (D : ℝ)) / (u : ℝ)) * ((2 * (G : ℝ)) / ((m / u : ℕ) : ℝ)) :=
              mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
          _ = 4 * (D : ℝ) * (G : ℝ) / ((u : ℝ) * ((m / u : ℕ) : ℝ)) := by ring
          _ = 4 * (D : ℝ) * (G : ℝ) / (m : ℝ) := by rw [hum]
    _ = 4 * (D : ℝ) * (G : ℝ) * (m.divisors.card : ℝ) / (m : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Count of `n ∈ N_set` not coprime to `q` when every `n ∈ N_set` is `P₀`-rough (`≤ τ(q) * 2 N / P₀`). -/
theorem card_Nset_not_coprime_le {N_set : Finset ℕ} {N : ℝ} {P₀ q : ℕ}
    (hN : 1 ≤ N) (hP0 : 2 ≤ P₀) (hq : 1 ≤ q)
    (hNset : ∀ n ∈ N_set, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N)
    (hNrough : ∀ n ∈ N_set, ∀ p ∈ n.primeFactors, P₀ ≤ p) :
    ((N_set.filter (fun n : ℕ => ¬ n.Coprime q)).card : ℝ) ≤
      (q.divisors.card : ℝ) * (2 * N / (P₀ : ℝ)) := by
  have hP0pos : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast (show 0 < P₀ by omega)
  have hsub : N_set.filter (fun n : ℕ => ¬ n.Coprime q) ⊆
      (q.primeFactors.filter (P₀ ≤ ·)).biUnion (fun p =>
        (Finset.Icc 1 (⌊2 * N⌋₊ / p)).image (fun k => p * k)) := by
    intro n hn
    obtain ⟨hnN, hncop⟩ := Finset.mem_filter.mp hn
    have hnb := hNset n hnN
    have hn1 : 1 ≤ n := by
      have : (1 : ℝ) ≤ (n : ℝ) := hN.trans hnb.1; exact_mod_cast this
    have hn_le : n ≤ ⌊2 * N⌋₊ := Nat.le_floor hnb.2
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (mt Nat.coprime_iff_gcd_eq_one.mpr hncop)
    have hp_n : p ∣ n := hpdvd.trans (Nat.gcd_dvd_left n q)
    have hp_q : p ∣ q := hpdvd.trans (Nat.gcd_dvd_right n q)
    have hp_ge : P₀ ≤ p := hNrough n hnN p (Nat.mem_primeFactors.mpr ⟨hp, hp_n, by omega⟩)
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hp_q, by omega⟩, hp_ge⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨n / p, Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hp_n) hp.pos, ?_⟩,
      Nat.mul_div_cancel' hp_n⟩
    exact (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm, Nat.mul_div_cancel' hp_n]; exact hn_le)
  have hcard : (N_set.filter (fun n : ℕ => ¬ n.Coprime q)).card ≤
      ∑ p ∈ q.primeFactors.filter (P₀ ≤ ·), (⌊2 * N⌋₊ / p) := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans (Finset.sum_le_sum fun p _ => ?_))
    exact Finset.card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
  have hpf_le : ((q.primeFactors.filter (P₀ ≤ ·)).card : ℝ) ≤ (q.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card ((Finset.filter_subset _ _).trans (fun p hp =>
      Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp, by omega⟩))
  calc ((N_set.filter (fun n : ℕ => ¬ n.Coprime q)).card : ℝ)
      ≤ ∑ p ∈ q.primeFactors.filter (P₀ ≤ ·), ((⌊2 * N⌋₊ / p : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _p ∈ q.primeFactors.filter (P₀ ≤ ·), (2 * N / (P₀ : ℝ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_ge : (P₀ : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
        calc ((⌊2 * N⌋₊ / p : ℕ) : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) / (p : ℝ) := Nat.cast_div_le
          _ ≤ (2 * N) / (P₀ : ℝ) := div_le_div₀ (by positivity) (Nat.floor_le (by positivity)) hP0pos hp_ge
    _ = ((q.primeFactors.filter (P₀ ≤ ·)).card : ℝ) * (2 * N / (P₀ : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q.divisors.card : ℝ) * (2 * N / (P₀ : ℝ)) := mul_le_mul_of_nonneg_right hpf_le (by positivity)

/-- Dyadic multiplicative large sieve sum over `f ∈ Icc (F₀ + 1) U_e`. -/
private lemma large_sieve_dyadic_Icc_bound {F₀ U_e L_e : ℕ} {c_e : ℕ → ℂ} {A_len L2_bd : ℝ}
    (hF0 : 1 ≤ F₀) (hA : 0 ≤ A_len) (hL2 : 0 ≤ L2_bd)
    (hLe : (L_e : ℝ) ≤ A_len)
    (hnorm : ∑ m ∈ Finset.Ico 0 L_e, ‖c_e m‖ ^ 2 ≤ L2_bd) :
    (∑ f ∈ Finset.Icc (F₀ + 1) U_e, (1 / (f : ℝ)) *
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
        ‖∑ m ∈ Finset.Ico 0 L_e, c_e m * ψ (m : ZMod f)‖ ^ 2) ≤
      (8 * A_len / (F₀ : ℝ) + 16 * (U_e : ℝ)) * L2_bd := by
  have hF0pos : (0 : ℝ) < (F₀ : ℝ) := Nat.cast_pos.mpr hF0
  by_cases hU : F₀ + 1 ≤ U_e
  · set J_e : ℕ := Nat.log 2 (U_e / F₀) + 1
    have hcov : Finset.Icc (F₀ + 1) U_e ⊆
        (Finset.range J_e).biUnion (fun j => Finset.Icc (F₀ * 2 ^ j + 1) (F₀ * 2 ^ (j + 1))) := by
      intro f hf
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hf
      set j := Nat.log 2 ((f - 1) / F₀)
      have hq_pos : 1 ≤ (f - 1) / F₀ := (Nat.le_div_iff_mul_le hF0).mpr (by omega)
      have hj_lt : j < J_e :=
        Nat.lt_succ_of_le (Nat.log_mono_right (Nat.div_le_div_right (by omega)))
      have hlo : 2 ^ j ≤ (f - 1) / F₀ := Nat.pow_log_le_self 2 (by omega)
      have hhi : (f - 1) / F₀ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have hfl : F₀ * 2 ^ j + 1 ≤ f := by
        have hmul : 2 ^ j * F₀ ≤ f - 1 := (Nat.le_div_iff_mul_le hF0).mp hlo
        have hcomm : F₀ * 2 ^ j = 2 ^ j * F₀ := mul_comm _ _
        omega
      have hfu : f ≤ F₀ * 2 ^ (j + 1) := by
        have hmul : f - 1 < 2 ^ (j + 1) * F₀ := (Nat.div_lt_iff_lt_mul hF0).mp hhi
        have hcomm : F₀ * 2 ^ (j + 1) = 2 ^ (j + 1) * F₀ := mul_comm _ _
        omega
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_Icc.mpr ⟨hfl, hfu⟩⟩
    have hdyad_j : ∀ j ∈ Finset.range J_e,
        (∑ f ∈ Finset.Icc (F₀ * 2 ^ j + 1) (F₀ * 2 ^ (j + 1)), (1 / (f : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
            ‖∑ m ∈ Finset.Ico 0 L_e, c_e m * ψ (m : ZMod f)‖ ^ 2) ≤
        ((4 * A_len / (F₀ : ℝ)) * ((1 / 2 : ℝ) ^ j) + 4 * (F₀ : ℝ) * (2 : ℝ) ^ j) * L2_bd := by
      intro j _
      set F_j : ℕ := F₀ * 2 ^ j
      have hFj_pos : (0 : ℝ) < (F_j : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hF0 (pow_pos (by norm_num) j))
      have hls : (∑ r ∈ Finset.Icc 1 (2 * F_j), ((r : ℝ) / (Nat.totient r : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
            ‖∑ k ∈ Finset.Ico 0 L_e, c_e k * ψ (k : ZMod r)‖ ^ 2) ≤
          (Real.pi * (L_e : ℝ) + ((2 * F_j : ℕ) : ℝ) ^ 2) * ∑ k ∈ Finset.Ico 0 L_e, ‖c_e k‖ ^ 2 := by
        simpa only [zero_add] using multiplicative_large_sieve_Icc 0 L_e (2 * F_j) c_e
      have hstep_f : (∑ f ∈ Finset.Icc (F_j + 1) (2 * F_j), (1 / (f : ℝ)) *
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
              ‖∑ m ∈ Finset.Ico 0 L_e, c_e m * ψ (m : ZMod f)‖ ^ 2) ≤
          (1 / (F_j : ℝ)) * ∑ f ∈ Finset.Icc 1 (2 * F_j), ((f : ℝ) / (Nat.totient f : ℝ)) *
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
              ‖∑ m ∈ Finset.Ico 0 L_e, c_e m * ψ (m : ZMod f)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun f hf => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) le_rfl)
            (fun f _ _ => mul_nonneg (by positivity)
              (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))))
        have hf_lo : (F_j : ℝ) ≤ (f : ℝ) := by
          exact_mod_cast (show F_j ≤ f by have := (Finset.mem_Icc.mp hf).1; omega)
        have hf1 : 1 ≤ f := by have := (Finset.mem_Icc.mp hf).1; omega
        have hphi_le : (1 : ℝ) ≤ (f : ℝ) / (Nat.totient f : ℝ) :=
          (one_le_div (Nat.cast_pos.mpr (Nat.totient_pos.mpr hf1))).mpr (by exact_mod_cast Nat.totient_le f)
        have hcoef : 1 / (f : ℝ) ≤ (1 / (F_j : ℝ)) * ((f : ℝ) / (Nat.totient f : ℝ)) :=
          (one_div_le_one_div_of_le hFj_pos hf_lo).trans (le_mul_of_one_le_right (by positivity) hphi_le)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h2Fj : F₀ * 2 ^ (j + 1) = 2 * F_j := by dsimp only [F_j]; ring
      rw [h2Fj]
      refine hstep_f.trans ((mul_le_mul_of_nonneg_left hls (by positivity : (0 : ℝ) ≤ 1 / (F_j : ℝ))).trans ?_)
      have hpi : Real.pi * (L_e : ℝ) + ((2 * F_j : ℕ) : ℝ) ^ 2 ≤ 4 * A_len + 4 * (F_j : ℝ) ^ 2 := by
        have h1 : Real.pi * (L_e : ℝ) ≤ 4 * A_len :=
          mul_le_mul Real.pi_lt_four.le hLe (Nat.cast_nonneg _) (by norm_num)
        have h2 : ((2 * F_j : ℕ) : ℝ) ^ 2 = 4 * (F_j : ℝ) ^ 2 := by push_cast; ring
        linarith only [h1, h2]
      have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      calc (1 / (F_j : ℝ)) * ((Real.pi * (L_e : ℝ) + ((2 * F_j : ℕ) : ℝ) ^ 2) *
              ∑ m ∈ Finset.Ico 0 L_e, ‖c_e m‖ ^ 2)
          ≤ (1 / (F_j : ℝ)) * ((4 * A_len + 4 * (F_j : ℝ) ^ 2) * L2_bd) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hpi hnorm (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) (by positivity)
        _ = ((4 * A_len / (F₀ : ℝ)) * ((1 / 2 : ℝ) ^ j) + 4 * (F₀ : ℝ) * (2 : ℝ) ^ j) * L2_bd := by
            have hFj_cast : (F_j : ℝ) = (F₀ : ℝ) * (2 : ℝ) ^ j := by dsimp only [F_j]; push_cast; ring
            rw [hFj_cast, one_div_pow]; field_simp [hF0pos.ne', h2j.ne']
    have hdisj : Set.PairwiseDisjoint (Finset.range J_e : Set ℕ)
        (fun j => Finset.Icc (F₀ * 2 ^ j + 1) (F₀ * 2 ^ (j + 1))) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro f hfi hfj
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hfi
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hfj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlt
        have hmul : F₀ * 2 ^ (i + 1) ≤ F₀ * 2 ^ j := Nat.mul_le_mul_left F₀ hle
        omega
      · have hle : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hgt
        have hmul : F₀ * 2 ^ (j + 1) ≤ F₀ * 2 ^ i := Nat.mul_le_mul_left F₀ hle
        omega
    calc ∑ f ∈ Finset.Icc (F₀ + 1) U_e, _
        ≤ ∑ j ∈ Finset.range J_e, ∑ f ∈ Finset.Icc (F₀ * 2 ^ j + 1) (F₀ * 2 ^ (j + 1)), _ := by
          rw [← Finset.sum_biUnion hdisj]
          exact Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ ≤ ∑ j ∈ Finset.range J_e,
            (((4 * A_len / (F₀ : ℝ)) * ((1 / 2 : ℝ) ^ j) + 4 * (F₀ : ℝ) * (2 : ℝ) ^ j) * L2_bd) :=
          Finset.sum_le_sum hdyad_j
      _ = ((4 * A_len / (F₀ : ℝ)) * (∑ j ∈ Finset.range J_e, (1 / 2 : ℝ) ^ j) +
            4 * (F₀ : ℝ) * (∑ j ∈ Finset.range J_e, (2 : ℝ) ^ j)) * L2_bd := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ ((4 * A_len / (F₀ : ℝ)) * 2 + 4 * (F₀ : ℝ) * (4 * (U_e : ℝ) / (F₀ : ℝ))) * L2_bd := by
          refine mul_le_mul_of_nonneg_right ?_ hL2
          have hg1 : ∑ j ∈ Finset.range J_e, (1 / 2 : ℝ) ^ j ≤ 2 := by
            rw [geom_sum_eq (by norm_num)]
            have hrew : ((1 / 2 : ℝ) ^ J_e - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ J_e := by ring
            rw [hrew]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) J_e]
          have hg2 : ∑ j ∈ Finset.range J_e, (2 : ℝ) ^ j ≤ 4 * (U_e : ℝ) / (F₀ : ℝ) := by
            have hsum2 : ∑ j ∈ Finset.range J_e, (2 : ℝ) ^ j = (2 : ℝ) ^ J_e - 1 := by
              rw [geom_sum_eq (by norm_num)]; ring
            rw [hsum2]
            have h2Je : (2 : ℝ) ^ J_e ≤ 2 * (U_e : ℝ) / (F₀ : ℝ) := by
              have hdiv_pos : 1 ≤ U_e / F₀ := (Nat.le_div_iff_mul_le hF0).mpr (by omega)
              have hpowN : 2 ^ Nat.log 2 (U_e / F₀) ≤ U_e / F₀ := Nat.pow_log_le_self 2 (by omega)
              have hpowR : (2 : ℝ) ^ Nat.log 2 (U_e / F₀) ≤ (U_e : ℝ) / (F₀ : ℝ) :=
                (by exact_mod_cast hpowN : (2 : ℝ) ^ Nat.log 2 (U_e / F₀) ≤ ((U_e / F₀ : ℕ) : ℝ)).trans Nat.cast_div_le
              dsimp only [J_e]
              calc (2 : ℝ) ^ (Nat.log 2 (U_e / F₀) + 1) = (2 : ℝ) ^ Nat.log 2 (U_e / F₀) * 2 := pow_succ _ _
                _ ≤ ((U_e : ℝ) / (F₀ : ℝ)) * 2 := mul_le_mul_of_nonneg_right hpowR (by norm_num)
                _ = 2 * (U_e : ℝ) / (F₀ : ℝ) := by ring
            have h2le4 : 2 * (U_e : ℝ) / (F₀ : ℝ) ≤ 4 * (U_e : ℝ) / (F₀ : ℝ) := by
              have : 0 ≤ 2 * (U_e : ℝ) / (F₀ : ℝ) := by positivity
              have heq : 2 * (U_e : ℝ) / (F₀ : ℝ) + 2 * (U_e : ℝ) / (F₀ : ℝ) = 4 * (U_e : ℝ) / (F₀ : ℝ) := by ring
              linarith only [this, heq]
            linarith only [h2Je, h2le4]
          exact add_le_add (mul_le_mul_of_nonneg_left hg1 (by positivity))
            (mul_le_mul_of_nonneg_left hg2 (by positivity))
      _ = (8 * A_len / (F₀ : ℝ) + 16 * (U_e : ℝ)) * L2_bd := by field_simp [hF0pos.ne']; ring
  · rw [Finset.Icc_eq_empty hU, Finset.sum_empty]; positivity

/-- Stage-1 `S₁*^{≠ 1}(h = 0)` dyadic block bound over `(d, g) ∈ Q_set` (`d ∈ [D, 2D]`, `g ∈ [G, 2G]`,
`τ(d * g) ≤ D_q²`), combining small-conductor `hβ_grh` (`2 ≤ f ≤ F₀`) with
`multiplicative_large_sieve_Icc` (`F₀ < f ≤ 4 D G`). -/
theorem type2_s1_h0_nonprincipal_block_bound
    {D G P₀ F₀ : ℕ} {N D_q E_grh : ℝ}
    {Q_set : Finset (ℕ × ℕ)} {N_set : Finset ℕ} {β : ℕ → ℂ}
    (hD : 1 ≤ D) (hG : 1 ≤ G) (hP0 : 2 ≤ P₀) (hF0 : 1 ≤ F₀)
    (hN : 1 ≤ N) (hDq : 1 ≤ D_q) (hEgrh : 0 ≤ E_grh)
    (hQsub : Q_set ⊆ Finset.Icc D (2 * D) ×ˢ Finset.Icc G (2 * G))
    (hQτ : ∀ dg ∈ Q_set, ((dg.1 * dg.2).divisors.card : ℝ) ≤ D_q ^ 2)
    (hNset : ∀ n ∈ N_set, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N)
    (hNrough : ∀ n ∈ N_set, ∀ p ∈ n.primeFactors, P₀ ≤ p)
    (hβ : ∀ n ∈ N_set, ‖β n‖ ≤ 1)
    (hβ_grh : ∀ f ∈ Finset.Icc 2 F₀, ∀ ψ : DirichletCharacter ℂ f, ψ.IsPrimitive →
      ‖∑ n ∈ N_set, β n * ψ (n : ZMod f)‖ ≤ E_grh) :
    (∑ dg ∈ Q_set,
      if hpos : 1 ≤ dg.1 * dg.2 then
        let : NeZero (dg.1 * dg.2) := ⟨by omega⟩
        (1 / (((dg.1 * dg.2 : ℕ) : ℝ) * (Nat.totient (dg.1 * dg.2) : ℝ))) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (dg.1 * dg.2))).filter (· ≠ 1),
            ‖∑ n ∈ N_set, β n * χ (n : ZMod (dg.1 * dg.2))‖ ^ 2
      else 0) ≤
    (8 * D_q ^ 4 * (F₀ : ℝ) / ((D : ℝ) * (G : ℝ))) *
      (E_grh ^ 2 + 4 * D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) +
    (1024 * D_q ^ 6 * N ^ 2 / ((D : ℝ) * (G : ℝ) * (F₀ : ℝ)) +
      1024 * D_q ^ 6 * N) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hGpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG
  have hF0pos : (0 : ℝ) < (F₀ : ℝ) := Nat.cast_pos.mpr hF0
  have hP0pos : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast (show 0 < P₀ by omega)
  -- Step 1: Pass from non-principal `χ (mod d*g)` to primitive `ψ (mod f)` with `f ∣ d*g`, `2 ≤ f`,
  -- and bound `1 / (q * φ(q)) ≤ D_q² / (D * G)²`!
  have hstep1 :
      (∑ dg ∈ Q_set,
        if hpos : 1 ≤ dg.1 * dg.2 then
          let : NeZero (dg.1 * dg.2) := ⟨by omega⟩
          (1 / (((dg.1 * dg.2 : ℕ) : ℝ) * (Nat.totient (dg.1 * dg.2) : ℝ))) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (dg.1 * dg.2))).filter (· ≠ 1),
              ‖∑ n ∈ N_set, β n * χ (n : ZMod (dg.1 * dg.2))‖ ^ 2
        else 0) ≤
      (D_q ^ 2 / ((D : ℝ) * (G : ℝ)) ^ 2) *
        ∑ dg ∈ Q_set, ∑ f ∈ (dg.1 * dg.2).divisors.filter (2 ≤ ·),
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
            ‖∑ n ∈ N_set, if n.Coprime (dg.1 * dg.2 / f) then β n * ψ (n : ZMod f) else 0‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun dg hdg => ?_
    obtain ⟨hdI, hgI⟩ := Finset.mem_product.mp (hQsub hdg)
    have hq1 : 1 ≤ dg.1 * dg.2 := Nat.mul_pos (by have := (Finset.mem_Icc.mp hdI).1; omega)
      (by have := (Finset.mem_Icc.mp hgI).1; omega)
    rw [dite_eq_left hq1]
    let : NeZero (dg.1 * dg.2) := ⟨by omega⟩
    have hq_lo : (D : ℝ) * (G : ℝ) ≤ ((dg.1 * dg.2 : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul (by exact_mod_cast (Finset.mem_Icc.mp hdI).1)
        (by exact_mod_cast (Finset.mem_Icc.mp hgI).1) (by positivity) (by positivity)
    have hq_tot : 1 / (((dg.1 * dg.2 : ℕ) : ℝ) * (Nat.totient (dg.1 * dg.2) : ℝ)) ≤
        D_q ^ 2 / ((D : ℝ) * (G : ℝ)) ^ 2 := by
      have h1 := div_totient_le_divisor_card hq1
      have hτq := hQτ dg hdg
      have hphi_pos : (0 : ℝ) < (Nat.totient (dg.1 * dg.2) : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
      have hqR_pos : (0 : ℝ) < ((dg.1 * dg.2 : ℕ) : ℝ) := Nat.cast_pos.mpr hq1
      have hinv : 1 / (Nat.totient (dg.1 * dg.2) : ℝ) ≤ D_q ^ 2 / ((dg.1 * dg.2 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hphi_pos hqR_pos]
        have h2 := (div_le_iff₀ hphi_pos).mp (h1.trans hτq)
        linarith only [h2]
      calc 1 / (((dg.1 * dg.2 : ℕ) : ℝ) * (Nat.totient (dg.1 * dg.2) : ℝ))
          = (1 / ((dg.1 * dg.2 : ℕ) : ℝ)) * (1 / (Nat.totient (dg.1 * dg.2) : ℝ)) := by ring
        _ ≤ (1 / ((dg.1 * dg.2 : ℕ) : ℝ)) * (D_q ^ 2 / ((dg.1 * dg.2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = D_q ^ 2 / ((dg.1 * dg.2 : ℕ) : ℝ) ^ 2 := by ring
        _ ≤ D_q ^ 2 / ((D : ℝ) * (G : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hq_lo 2)
    have hprim := sum_nonprincipal_le_sum_primitive (q := dg.1 * dg.2)
      (fun χ => ‖∑ n ∈ N_set, β n * χ (n : ZMod (dg.1 * dg.2))‖ ^ 2) (fun _ => sq_nonneg _)
    have hprim_eq : (∑ f ∈ (dg.1 * dg.2).divisors.filter (2 ≤ ·),
          if hfdvd : f ∣ dg.1 * dg.2 then
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
              ‖∑ n ∈ N_set, β n * DirichletCharacter.changeLevel hfdvd ψ (n : ZMod (dg.1 * dg.2))‖ ^ 2
          else 0) =
        ∑ f ∈ (dg.1 * dg.2).divisors.filter (2 ≤ ·),
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
            ‖∑ n ∈ N_set, if n.Coprime (dg.1 * dg.2 / f) then β n * ψ (n : ZMod f) else 0‖ ^ 2 := by
      refine Finset.sum_congr rfl fun f hf => ?_
      have hfdvd : f ∣ dg.1 * dg.2 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hf).1
      rw [dite_eq_left hfdvd]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      congr 2; refine Finset.sum_congr rfl fun n _ => ?_
      rw [changeLevel_apply_nat hq1 hfdvd ψ n]
      split_ifs <;> ring
    rw [hprim_eq] at hprim
    exact mul_le_mul hq_tot hprim (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  -- Step 2: Split inner `f`-sum into `2 ≤ f ≤ F₀` (Small) and `F₀ < f ≤ 4 D G` (Large)!
  have hsplit_f : ∀ dg ∈ Q_set,
      (∑ f ∈ (dg.1 * dg.2).divisors.filter (2 ≤ ·),
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
          ‖∑ n ∈ N_set, if n.Coprime (dg.1 * dg.2 / f) then β n * ψ (n : ZMod f) else 0‖ ^ 2) =
      (∑ f ∈ (dg.1 * dg.2).divisors.filter (fun f : ℕ => 2 ≤ f ∧ f ≤ F₀),
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
          ‖∑ n ∈ N_set, if n.Coprime (dg.1 * dg.2 / f) then β n * ψ (n : ZMod f) else 0‖ ^ 2) +
      (∑ f ∈ (dg.1 * dg.2).divisors.filter (fun f : ℕ => 2 ≤ f ∧ F₀ < f),
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
          ‖∑ n ∈ N_set, if n.Coprime (dg.1 * dg.2 / f) then β n * ψ (n : ZMod f) else 0‖ ^ 2) := by
    intro dg _
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext f; simp only [Finset.mem_filter, Finset.mem_union]
      by_cases hf : f ∈ (dg.1 * dg.2).divisors <;> simp [hf]; omega
    · exact Finset.disjoint_left.mpr fun f h1 h2 => by
        have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
  -- Step 3A: Small conductor part (`2 ≤ f ≤ F₀`) via `hβ_grh` + `card_Nset_not_coprime_le`!
  have hsmall : (D_q ^ 2 / ((D : ℝ) * (G : ℝ)) ^ 2) *
      (∑ dg ∈ Q_set, ∑ f ∈ (dg.1 * dg.2).divisors.filter (fun f : ℕ => 2 ≤ f ∧ f ≤ F₀),
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
          ‖∑ n ∈ N_set, if n.Coprime (dg.1 * dg.2 / f) then β n * ψ (n : ZMod f) else 0‖ ^ 2) ≤
      (8 * D_q ^ 4 * (F₀ : ℝ) / ((D : ℝ) * (G : ℝ))) *
        (E_grh ^ 2 + 4 * D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) := by
    have hinner : ∀ dg ∈ Q_set, ∀ f ∈ (dg.1 * dg.2).divisors.filter (fun f : ℕ => 2 ≤ f ∧ f ≤ F₀),
        ∀ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
          ‖∑ n ∈ N_set, if n.Coprime (dg.1 * dg.2 / f) then β n * ψ (n : ZMod f) else 0‖ ^ 2 ≤
          2 * E_grh ^ 2 + 8 * D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2 := by
      intro dg hdg f hf ψ hψ
      obtain ⟨hfd, hf2, hfF0⟩ := Finset.mem_filter.mp hf
      have hfI : f ∈ Finset.Icc 2 F₀ := Finset.mem_Icc.mpr ⟨hf2, hfF0⟩
      have hfdvd : f ∣ dg.1 * dg.2 := Nat.dvd_of_mem_divisors hfd
      have hq1 : 1 ≤ dg.1 * dg.2 := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hfd).2
      have hk1 : 1 ≤ dg.1 * dg.2 / f := Nat.div_pos (Nat.le_of_dvd hq1 hfdvd) (by omega)
      have hgrh := hβ_grh f hfI ψ (Finset.mem_filter.mp hψ).2
      have hdiff_n : ‖(∑ n ∈ N_set, if n.Coprime (dg.1 * dg.2 / f) then β n * ψ (n : ZMod f) else 0) -
            (∑ n ∈ N_set, β n * ψ (n : ZMod f))‖ ≤ D_q ^ 2 * (2 * N / (P₀ : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        have hrew : (∑ n ∈ N_set, ((if n.Coprime (dg.1 * dg.2 / f) then β n * ψ (n : ZMod f) else 0) -
              β n * ψ (n : ZMod f))) =
            ∑ n ∈ N_set.filter (fun n : ℕ => ¬ n.Coprime (dg.1 * dg.2 / f)), -(β n * ψ (n : ZMod f)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
        rw [hrew]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ n ∈ N_set.filter (fun n : ℕ => ¬ n.Coprime (dg.1 * dg.2 / f)), ‖-(β n * ψ (n : ZMod f))‖
            ≤ ∑ _n ∈ N_set.filter (fun n : ℕ => ¬ n.Coprime (dg.1 * dg.2 / f)), (1 : ℝ) := by
              refine Finset.sum_le_sum fun n hn => ?_
              rw [norm_neg, norm_mul]
              exact (mul_le_mul (hβ n (Finset.mem_filter.mp hn).1) (ψ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
          _ = ((N_set.filter (fun n : ℕ => ¬ n.Coprime (dg.1 * dg.2 / f))).card : ℝ) := by simp
          _ ≤ ((dg.1 * dg.2 / f).divisors.card : ℝ) * (2 * N / (P₀ : ℝ)) :=
              card_Nset_not_coprime_le hN hP0 hk1 hNset hNrough
          _ ≤ D_q ^ 2 * (2 * N / (P₀ : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hdvd_k : dg.1 * dg.2 / f ∣ dg.1 * dg.2 := Nat.div_dvd_of_dvd hfdvd
              have hle : ((dg.1 * dg.2 / f).divisors.card : ℝ) ≤ ((dg.1 * dg.2).divisors.card : ℝ) := by
                exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.ne_of_gt hq1) hdvd_k)
              exact hle.trans (hQτ dg hdg)
      have htri : ‖∑ n ∈ N_set, if n.Coprime (dg.1 * dg.2 / f) then β n * ψ (n : ZMod f) else 0‖ ≤
          E_grh + D_q ^ 2 * (2 * N / (P₀ : ℝ)) := by
        have h1 : ‖∑ n ∈ N_set, if n.Coprime (dg.1 * dg.2 / f) then β n * ψ (n : ZMod f) else 0‖ ≤
            ‖(∑ n ∈ N_set, if n.Coprime (dg.1 * dg.2 / f) then β n * ψ (n : ZMod f) else 0) -
              (∑ n ∈ N_set, β n * ψ (n : ZMod f))‖ + ‖∑ n ∈ N_set, β n * ψ (n : ZMod f)‖ := by
          simpa [sub_add_cancel] using norm_add_le
            ((∑ n ∈ N_set, if n.Coprime (dg.1 * dg.2 / f) then β n * ψ (n : ZMod f) else 0) -
              (∑ n ∈ N_set, β n * ψ (n : ZMod f))) (∑ n ∈ N_set, β n * ψ (n : ZMod f))
        linarith only [h1, hdiff_n, hgrh]
      have hsq : (E_grh + D_q ^ 2 * (2 * N / (P₀ : ℝ))) ^ 2 ≤
          2 * E_grh ^ 2 + 8 * D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2 := by
        have h0 : 0 ≤ (E_grh - D_q ^ 2 * (2 * N / (P₀ : ℝ))) ^ 2 := sq_nonneg _
        have heq : 2 * E_grh ^ 2 + 8 * D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2 =
            (E_grh + D_q ^ 2 * (2 * N / (P₀ : ℝ))) ^ 2 + (E_grh - D_q ^ 2 * (2 * N / (P₀ : ℝ))) ^ 2 := by ring
        linarith only [h0, heq]
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
    have hsum_bd :
        (∑ dg ∈ Q_set, ∑ f ∈ (dg.1 * dg.2).divisors.filter (fun f : ℕ => 2 ≤ f ∧ f ≤ F₀),
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
            ‖∑ n ∈ N_set, if n.Coprime (dg.1 * dg.2 / f) then β n * ψ (n : ZMod f) else 0‖ ^ 2) ≤
        (2 * E_grh ^ 2 + 8 * D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) *
          (4 * (D : ℝ) * (G : ℝ) * D_q ^ 2 * (F₀ : ℝ)) := by
      have h1 : ∀ dg ∈ Q_set,
          (∑ f ∈ (dg.1 * dg.2).divisors.filter (fun f : ℕ => 2 ≤ f ∧ f ≤ F₀),
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
              ‖∑ n ∈ N_set, if n.Coprime (dg.1 * dg.2 / f) then β n * ψ (n : ZMod f) else 0‖ ^ 2) ≤
          (2 * E_grh ^ 2 + 8 * D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) *
            ∑ f ∈ Finset.Icc 2 F₀, if f ∣ dg.1 * dg.2 then (f : ℝ) else 0 := by
        intro dg hdg
        rw [Finset.mul_sum]
        have hsub_f : (dg.1 * dg.2).divisors.filter (fun f : ℕ => 2 ≤ f ∧ f ≤ F₀) ⊆
            (Finset.Icc 2 F₀).filter (fun f : ℕ => f ∣ dg.1 * dg.2) := fun f hf => by
          obtain ⟨hfd, h2, hF⟩ := Finset.mem_filter.mp hf
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2, hF⟩, Nat.dvd_of_mem_divisors hfd⟩
        calc ∑ f ∈ (dg.1 * dg.2).divisors.filter (fun f : ℕ => 2 ≤ f ∧ f ≤ F₀), _
            ≤ ∑ f ∈ (dg.1 * dg.2).divisors.filter (fun f : ℕ => 2 ≤ f ∧ f ≤ F₀),
                (2 * E_grh ^ 2 + 8 * D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) * (f : ℝ) := by
              refine Finset.sum_le_sum fun f hf => ?_
              have hf2 : 2 ≤ f := (Finset.mem_filter.mp hf).2.1
              let : NeZero f := ⟨by omega⟩
              have hcard_ψ : (((Finset.univ : Finset (DirichletCharacter ℂ f)).filter
                  DirichletCharacter.IsPrimitive).card : ℝ) ≤ (f : ℝ) := by
                have hle : ((Finset.univ : Finset (DirichletCharacter ℂ f)).filter
                    DirichletCharacter.IsPrimitive).card ≤ f := by
                  have hcard_tot : Fintype.card (DirichletCharacter ℂ f) = Nat.totient f := by
                    simpa only [Nat.card_eq_fintype_card] using
                      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ f
                  calc _ ≤ Fintype.card (DirichletCharacter ℂ f) := Finset.card_filter_le _ _
                    _ = Nat.totient f := hcard_tot
                    _ ≤ f := Nat.totient_le f
                exact_mod_cast hle
              calc _ ≤ ∑ _ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
                      (2 * E_grh ^ 2 + 8 * D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) :=
                    Finset.sum_le_sum fun ψ hψ => hinner dg hdg f hf ψ hψ
                _ = (((Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive).card : ℝ) *
                      (2 * E_grh ^ 2 + 8 * D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (f : ℝ) * (2 * E_grh ^ 2 + 8 * D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) :=
                    mul_le_mul_of_nonneg_right hcard_ψ (by positivity)
                _ = _ := by ring
          _ ≤ ∑ f ∈ (Finset.Icc 2 F₀).filter (fun f : ℕ => f ∣ dg.1 * dg.2),
                (2 * E_grh ^ 2 + 8 * D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) * (f : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_f (fun _ _ _ => by positivity)
          _ = ∑ f ∈ Finset.Icc 2 F₀, (2 * E_grh ^ 2 + 8 * D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) *
                (if f ∣ dg.1 * dg.2 then (f : ℝ) else 0) := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.sum_comm]
      calc ∑ f ∈ Finset.Icc 2 F₀, ∑ dg ∈ Q_set, (if f ∣ dg.1 * dg.2 then (f : ℝ) else 0)
          ≤ ∑ _f ∈ Finset.Icc 2 F₀, (4 * (D : ℝ) * (G : ℝ) * D_q ^ 2) := by
            refine Finset.sum_le_sum fun f hf => ?_
            have hf1 : 1 ≤ f := by have := (Finset.mem_Icc.mp hf).1; omega
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            by_cases hne : (Q_set.filter (fun dg : ℕ × ℕ => f ∣ dg.1 * dg.2)).Nonempty
            · obtain ⟨dg0, hdg0⟩ := hne
              obtain ⟨hdg0Q, hfd0⟩ := Finset.mem_filter.mp hdg0
              have hq0_pos : 1 ≤ dg0.1 * dg0.2 := by
                obtain ⟨h1, h2⟩ := Finset.mem_product.mp (hQsub hdg0Q)
                exact Nat.mul_pos (by have := (Finset.mem_Icc.mp h1).1; omega) (by have := (Finset.mem_Icc.mp h2).1; omega)
              have hτf : (f.divisors.card : ℝ) ≤ D_q ^ 2 :=
                (by exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hfd0) :
                  (f.divisors.card : ℝ) ≤ ((dg0.1 * dg0.2).divisors.card : ℝ)).trans (hQτ dg0 hdg0Q)
              have hcnt : ((Q_set.filter (fun dg : ℕ × ℕ => f ∣ dg.1 * dg.2)).card : ℝ) ≤
                  4 * (D : ℝ) * (G : ℝ) * (f.divisors.card : ℝ) / (f : ℝ) :=
                (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hQsub) :
                  ((Q_set.filter (fun dg : ℕ × ℕ => f ∣ dg.1 * dg.2)).card : ℝ) ≤ _).trans
                  (card_dg_pairs_dvd_le D G f hD hG hf1)
              have hfpos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf1
              calc ((Q_set.filter (fun dg : ℕ × ℕ => f ∣ dg.1 * dg.2)).card : ℝ) * (f : ℝ)
                  ≤ (4 * (D : ℝ) * (G : ℝ) * (f.divisors.card : ℝ) / (f : ℝ)) * (f : ℝ) :=
                    mul_le_mul_of_nonneg_right hcnt hfpos.le
                _ = 4 * (D : ℝ) * (G : ℝ) * (f.divisors.card : ℝ) := div_mul_cancel₀ _ hfpos.ne'
                _ ≤ 4 * (D : ℝ) * (G : ℝ) * D_q ^ 2 := mul_le_mul_of_nonneg_left hτf (by positivity)
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, zero_mul]
              positivity
        _ = ((Finset.Icc 2 F₀).card : ℝ) * (4 * (D : ℝ) * (G : ℝ) * D_q ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (F₀ : ℝ) * (4 * (D : ℝ) * (G : ℝ) * D_q ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : (Finset.Icc 2 F₀).card ≤ F₀ := by rw [Nat.card_Icc]; omega
            exact_mod_cast this
        _ = 4 * (D : ℝ) * (G : ℝ) * D_q ^ 2 * (F₀ : ℝ) := by ring
    calc (D_q ^ 2 / ((D : ℝ) * (G : ℝ)) ^ 2) * _
        ≤ (D_q ^ 2 / ((D : ℝ) * (G : ℝ)) ^ 2) *
            ((2 * E_grh ^ 2 + 8 * D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) *
              (4 * (D : ℝ) * (G : ℝ) * D_q ^ 2 * (F₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = (8 * D_q ^ 4 * (F₀ : ℝ) / ((D : ℝ) * (G : ℝ))) *
            (E_grh ^ 2 + 4 * D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) := by
          field_simp [hDpos.ne', hGpos.ne']; ring
  -- Step 3B: Large conductor part (`F₀ < f ≤ 4 D G`) via Möbius inversion + `multiplicative_large_sieve_Icc`!
  have hlarge : (D_q ^ 2 / ((D : ℝ) * (G : ℝ)) ^ 2) *
      (∑ dg ∈ Q_set, ∑ f ∈ (dg.1 * dg.2).divisors.filter (fun f : ℕ => 2 ≤ f ∧ F₀ < f),
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
          ‖∑ n ∈ N_set, if n.Coprime (dg.1 * dg.2 / f) then β n * ψ (n : ZMod f) else 0‖ ^ 2) ≤
      1024 * D_q ^ 6 * N ^ 2 / ((D : ℝ) * (G : ℝ) * (F₀ : ℝ)) + 1024 * D_q ^ 6 * N := by
    -- Möbius + CS per `(dg, f, ψ)`:
    -- `‖∑_{n ∈ N_set, (n, k)=1} β(n) ψ(n)‖² ≤ D_q² * ∑_{e ∣ k} ‖∑_{n ∈ N_set, e ∣ n} β(n) ψ(n/e)‖²`!
    have hmcs : ∀ dg ∈ Q_set, ∀ f ∈ (dg.1 * dg.2).divisors.filter (fun f : ℕ => 2 ≤ f ∧ F₀ < f),
        ∀ ψ : DirichletCharacter ℂ f,
          ‖∑ n ∈ N_set, if n.Coprime (dg.1 * dg.2 / f) then β n * ψ (n : ZMod f) else 0‖ ^ 2 ≤
          D_q ^ 2 * ∑ e ∈ (dg.1 * dg.2 / f).divisors,
            ‖∑ m ∈ Finset.Ico 0 (⌊2 * N⌋₊ / e + 1),
              (if e * m ∈ N_set then β (e * m) else 0) * ψ (m : ZMod f)‖ ^ 2 := by
      intro dg hdg f hf ψ
      set k := dg.1 * dg.2 / f
      have hfd := (Finset.mem_filter.mp hf).1
      have hfdvd : f ∣ dg.1 * dg.2 := Nat.dvd_of_mem_divisors hfd
      have hq1 : 1 ≤ dg.1 * dg.2 := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hfd).2
      have hk1 : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd hq1 hfdvd) (by have := (Finset.mem_filter.mp hf).2.1; omega)
      have hmob_eq : (∑ n ∈ N_set, if n.Coprime k then β n * ψ (n : ZMod f) else 0) =
          ∑ e ∈ k.divisors, ((ArithmeticFunction.moebius e : ℂ) * ψ (e : ZMod f)) *
            ∑ m ∈ Finset.Ico 0 (⌊2 * N⌋₊ / e + 1),
              (if e * m ∈ N_set then β (e * m) else 0) * ψ (m : ZMod f) := by
        have hstep_n : ∀ n ∈ N_set,
            (if n.Coprime k then β n * ψ (n : ZMod f) else 0) =
            ∑ e ∈ k.divisors, if e ∣ n then
              ((ArithmeticFunction.moebius e : ℂ) * ψ (e : ZMod f)) * (β n * ψ ((n / e : ℕ) : ZMod f))
            else 0 := by
          intro n hn
          have hnb := hNset n hn
          have hn1 : 1 ≤ n := by have : (1 : ℝ) ≤ (n : ℝ) := hN.trans hnb.1; exact_mod_cast this
          have hgcd_pos : 1 ≤ Nat.gcd n k := Nat.gcd_pos_of_pos_left k hn1
          have hmob_sum : (∑ e ∈ k.divisors, if e ∣ n then (ArithmeticFunction.moebius e : ℂ) else 0) =
              if n.Coprime k then 1 else 0 := by
            rw [← Finset.sum_filter]
            have hfilt_eq : k.divisors.filter (fun e : ℕ => e ∣ n) = (Nat.gcd n k).divisors := by
              ext e; simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
              constructor
              · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h2, h1⟩, by omega⟩
              · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h2, by omega⟩, h1⟩
            rw [hfilt_eq]
            by_cases hcop : n.Coprime k
            · rw [ite_eq_left hcop, Nat.coprime_iff_gcd_eq_one.mp hcop]; simp
            · rw [ite_eq_right hcop]
              have hne1 : Nat.gcd n k ≠ 1 := fun h => hcop (Nat.coprime_iff_gcd_eq_one.mpr h)
              have h0 : (∑ e ∈ (Nat.gcd n k).divisors, (ArithmeticFunction.moebius e : ℤ)) = 0 := by
                have hconv := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) (Nat.gcd n k)
                simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply, ite_eq_right hne1] at hconv
                rw [← hconv]
                symm
                calc ∑ x ∈ (Nat.gcd n k).divisorsAntidiagonal,
                      (ArithmeticFunction.moebius x.1 : ℤ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2)
                    = ∑ x ∈ (Nat.gcd n k).divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) := by
                      refine Finset.sum_congr rfl fun x hx => ?_
                      have hx2 : x.2 ≠ 0 := fun h0 => by
                        have h1 := (Nat.mem_divisorsAntidiagonal.mp hx).1
                        rw [h0, mul_zero] at h1; omega
                      simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hx2]
                  _ = ∑ e ∈ (Nat.gcd n k).divisors, (ArithmeticFunction.moebius e : ℤ) :=
                      Nat.sum_divisorsAntidiagonal (fun e _ => (ArithmeticFunction.moebius e : ℤ))
              exact_mod_cast h0
          calc (if n.Coprime k then β n * ψ (n : ZMod f) else 0)
              = (if n.Coprime k then (1 : ℂ) else 0) * (β n * ψ (n : ZMod f)) := by split_ifs <;> ring
            _ = (∑ e ∈ k.divisors, if e ∣ n then (ArithmeticFunction.moebius e : ℂ) else 0) *
                  (β n * ψ (n : ZMod f)) := by rw [hmob_sum]
            _ = ∑ e ∈ k.divisors, if e ∣ n then
                  ((ArithmeticFunction.moebius e : ℂ) * ψ (e : ZMod f)) * (β n * ψ ((n / e : ℕ) : ZMod f))
                else 0 := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun e _ => ?_
                by_cases hed : e ∣ n
                · rw [ite_eq_left hed, ite_eq_left hed]
                  have hmul_ψ : ψ (e : ZMod f) * ψ ((n / e : ℕ) : ZMod f) = ψ (n : ZMod f) := by
                    rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hed]
                  calc (ArithmeticFunction.moebius e : ℂ) * (β n * ψ (n : ZMod f))
                      = (ArithmeticFunction.moebius e : ℂ) * (β n * (ψ (e : ZMod f) * ψ ((n / e : ℕ) : ZMod f))) := by
                        rw [hmul_ψ]
                    _ = _ := by ring
                · rw [ite_eq_right hed, ite_eq_right hed, zero_mul]
        rw [Finset.sum_congr rfl hstep_n, Finset.sum_comm]
        refine Finset.sum_congr rfl fun e he => ?_
        have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
        rw [Finset.mul_sum]
        -- Match `n ∈ N_set` with `e ∣ n` against `m ∈ Ico 0 (⌊2 N⌋₊ / e + 1)` with `e * m ∈ N_set`!
        rw [← Finset.sum_filter]
        have hbij : (∑ n ∈ N_set.filter (fun n : ℕ => e ∣ n),
              ((ArithmeticFunction.moebius e : ℂ) * ψ (e : ZMod f)) * (β n * ψ ((n / e : ℕ) : ZMod f))) =
            ∑ m ∈ (Finset.Ico 0 (⌊2 * N⌋₊ / e + 1)).filter (fun m : ℕ => e * m ∈ N_set),
              ((ArithmeticFunction.moebius e : ℂ) * ψ (e : ZMod f)) * (β (e * m) * ψ (m : ZMod f)) := by
          refine Finset.sum_bij (fun n _ => n / e) ?_ ?_ ?_ ?_
          · intro n hn
            obtain ⟨hnN, hed⟩ := Finset.mem_filter.mp hn
            have hnle : n ≤ ⌊2 * N⌋₊ := Nat.le_floor (hNset n hnN).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, Nat.lt_succ_of_le ?_⟩, ?_⟩
            · exact (Nat.le_div_iff_mul_le he1).mpr (by rw [mul_comm, Nat.mul_div_cancel' hed]; exact hnle)
            · rwa [Nat.mul_div_cancel' hed]
          · intro n1 hn1 n2 hn2 hdiv
            have h1 := (Finset.mem_filter.mp hn1).2
            have h2 := (Finset.mem_filter.mp hn2).2
            rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, hdiv]
          · intro m hm
            obtain ⟨_, hmN⟩ := Finset.mem_filter.mp hm
            exact ⟨e * m, Finset.mem_filter.mpr ⟨hmN, dvd_mul_right e m⟩, Nat.mul_div_cancel_left m he1⟩
          · intro n hn
            have hed := (Finset.mem_filter.mp hn).2
            rw [Nat.mul_div_cancel' hed]
        rw [hbij, Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
      rw [hmob_eq]
      have hcs : ‖∑ e ∈ k.divisors, ((ArithmeticFunction.moebius e : ℂ) * ψ (e : ZMod f)) *
            ∑ m ∈ Finset.Ico 0 (⌊2 * N⌋₊ / e + 1),
              (if e * m ∈ N_set then β (e * m) else 0) * ψ (m : ZMod f)‖ ^ 2 ≤
          (k.divisors.card : ℝ) * ∑ e ∈ k.divisors,
            ‖∑ m ∈ Finset.Ico 0 (⌊2 * N⌋₊ / e + 1),
              (if e * m ∈ N_set then β (e * m) else 0) * ψ (m : ZMod f)‖ ^ 2 := by
        have h1 : ‖∑ e ∈ k.divisors, ((ArithmeticFunction.moebius e : ℂ) * ψ (e : ZMod f)) *
              ∑ m ∈ Finset.Ico 0 (⌊2 * N⌋₊ / e + 1),
                (if e * m ∈ N_set then β (e * m) else 0) * ψ (m : ZMod f)‖ ≤
            ∑ e ∈ k.divisors, (1 : ℝ) * ‖∑ m ∈ Finset.Ico 0 (⌊2 * N⌋₊ / e + 1),
              (if e * m ∈ N_set then β (e * m) else 0) * ψ (m : ZMod f)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
          rw [norm_mul, norm_mul, one_mul]
          have hμ : ‖(ArithmeticFunction.moebius e : ℂ)‖ ≤ 1 := norm_moebius_le_one e
          have h12 : ‖(ArithmeticFunction.moebius e : ℂ)‖ * ‖ψ (e : ZMod f)‖ ≤ 1 :=
            (mul_le_mul hμ (ψ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
          exact (mul_le_mul_of_nonneg_right h12 (norm_nonneg _)).trans_eq (one_mul _)
        calc _ ≤ (∑ e ∈ k.divisors, (1 : ℝ) * ‖∑ m ∈ Finset.Ico 0 (⌊2 * N⌋₊ / e + 1),
                  (if e * m ∈ N_set then β (e * m) else 0) * ψ (m : ZMod f)‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ ≤ (∑ _e ∈ k.divisors, (1 : ℝ) ^ 2) * ∑ e ∈ k.divisors,
                ‖∑ m ∈ Finset.Ico 0 (⌊2 * N⌋₊ / e + 1),
                  (if e * m ∈ N_set then β (e * m) else 0) * ψ (m : ZMod f)‖ ^ 2 :=
                Finset.sum_mul_sq_le_sq_mul_sq _ _ _
          _ = _ := by simp
      have hk_τ : (k.divisors.card : ℝ) ≤ D_q ^ 2 :=
        (by exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) (Nat.div_dvd_of_dvd hfdvd)) :
          (k.divisors.card : ℝ) ≤ ((dg.1 * dg.2).divisors.card : ℝ)).trans (hQτ dg hdg)
      exact hcs.trans (mul_le_mul_of_nonneg_right hk_τ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    -- Swap `(e, f)` outside `dg ∈ Q_set` and bound `#{(d, g) ∈ Q_set : e * f ∣ d * g} ≤ 4 D G D_q² / (e * f)`!
    set E_max : ℕ := min ⌊2 * N⌋₊ (4 * D * G)
    have hswap_ef :
        (∑ dg ∈ Q_set, ∑ f ∈ (dg.1 * dg.2).divisors.filter (fun f : ℕ => 2 ≤ f ∧ F₀ < f),
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
            ‖∑ n ∈ N_set, if n.Coprime (dg.1 * dg.2 / f) then β n * ψ (n : ZMod f) else 0‖ ^ 2) ≤
        D_q ^ 2 * (4 * (D : ℝ) * (G : ℝ) * D_q ^ 2) *
          ∑ e ∈ Finset.Icc 1 E_max, (1 / (e : ℝ)) *
            ∑ f ∈ Finset.Icc (F₀ + 1) (4 * D * G / e), (1 / (f : ℝ)) *
              ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
                ‖∑ m ∈ Finset.Ico 0 (⌊2 * N⌋₊ / e + 1),
                  (if e * m ∈ N_set then β (e * m) else 0) * ψ (m : ZMod f)‖ ^ 2 := by
      have h1 : (∑ dg ∈ Q_set, ∑ f ∈ (dg.1 * dg.2).divisors.filter (fun f : ℕ => 2 ≤ f ∧ F₀ < f),
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
              ‖∑ n ∈ N_set, if n.Coprime (dg.1 * dg.2 / f) then β n * ψ (n : ZMod f) else 0‖ ^ 2) ≤
          D_q ^ 2 * ∑ dg ∈ Q_set, ∑ e ∈ Finset.Icc 1 E_max, ∑ f ∈ Finset.Icc (F₀ + 1) (4 * D * G / e),
            if e * f ∣ dg.1 * dg.2 then
              ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
                ‖∑ m ∈ Finset.Ico 0 (⌊2 * N⌋₊ / e + 1),
                  (if e * m ∈ N_set then β (e * m) else 0) * ψ (m : ZMod f)‖ ^ 2
            else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun dg hdg => ?_
        obtain ⟨hdI, hgI⟩ := Finset.mem_product.mp (hQsub hdg)
        have hq_le : dg.1 * dg.2 ≤ 4 * D * G := by
          calc dg.1 * dg.2 ≤ (2 * D) * (2 * G) := Nat.mul_le_mul (Finset.mem_Icc.mp hdI).2 (Finset.mem_Icc.mp hgI).2
            _ = 4 * D * G := by ring
        have hq1 : 1 ≤ dg.1 * dg.2 := Nat.mul_pos (by have := (Finset.mem_Icc.mp hdI).1; omega)
          (by have := (Finset.mem_Icc.mp hgI).1; omega)
        calc ∑ f ∈ (dg.1 * dg.2).divisors.filter (fun f : ℕ => 2 ≤ f ∧ F₀ < f),
              ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
                ‖∑ n ∈ N_set, if n.Coprime (dg.1 * dg.2 / f) then β n * ψ (n : ZMod f) else 0‖ ^ 2
            ≤ ∑ f ∈ (dg.1 * dg.2).divisors.filter (fun f : ℕ => 2 ≤ f ∧ F₀ < f),
                ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
                  D_q ^ 2 * ∑ e ∈ (dg.1 * dg.2 / f).divisors,
                    ‖∑ m ∈ Finset.Ico 0 (⌊2 * N⌋₊ / e + 1),
                      (if e * m ∈ N_set then β (e * m) else 0) * ψ (m : ZMod f)‖ ^ 2 :=
              Finset.sum_le_sum fun f hf => Finset.sum_le_sum fun ψ _ => hmcs dg hdg f hf ψ
          _ = D_q ^ 2 * ∑ f ∈ (dg.1 * dg.2).divisors.filter (fun f : ℕ => 2 ≤ f ∧ F₀ < f),
                ∑ e ∈ (dg.1 * dg.2 / f).divisors,
                  ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
                    ‖∑ m ∈ Finset.Ico 0 (⌊2 * N⌋₊ / e + 1),
                      (if e * m ∈ N_set then β (e * m) else 0) * ψ (m : ZMod f)‖ ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => ?_
              rw [← Finset.mul_sum, Finset.sum_comm]
          _ ≤ D_q ^ 2 * ∑ e ∈ Finset.Icc 1 E_max, ∑ f ∈ Finset.Icc (F₀ + 1) (4 * D * G / e),
                if e * f ∣ dg.1 * dg.2 then
                  ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
                    ‖∑ m ∈ Finset.Ico 0 (⌊2 * N⌋₊ / e + 1),
                      (if e * m ∈ N_set then β (e * m) else 0) * ψ (m : ZMod f)‖ ^ 2
                else 0 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              -- If `e > ⌊2 N⌋₊`, then `⌊2 N⌋₊ / e = 0`, and `0 ∉ N_set`, so inner sum is `0`!
              have hzero_gt : ∀ (f e : ℕ), ⌊2 * N⌋₊ < e →
                  ∀ ψ : DirichletCharacter ℂ f,
                    ‖∑ m ∈ Finset.Ico 0 (⌊2 * N⌋₊ / e + 1),
                      (if e * m ∈ N_set then β (e * m) else 0) * ψ (m : ZMod f)‖ ^ 2 = 0 := by
                intro f e hegt ψ
                have hdiv0 : ⌊2 * N⌋₊ / e = 0 := Nat.div_eq_of_lt hegt
                have hIco1 : Finset.Ico 0 (⌊2 * N⌋₊ / e + 1) = {0} := by
                  rw [hdiv0]; ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
                rw [hIco1, Finset.sum_singleton, mul_zero]
                have h0not : 0 ∉ N_set := fun h0 => by
                  have := (hNset 0 h0).1; simp at this; linarith
                rw [ite_eq_right h0not, zero_mul, norm_zero, zero_pow (by norm_num)]
              -- Swap `∑ f` and `∑ e` via `(e, f)` pairs with `e * f ∣ dg.1 * dg.2`
              calc ∑ f ∈ (dg.1 * dg.2).divisors.filter (fun f : ℕ => 2 ≤ f ∧ F₀ < f),
                    ∑ e ∈ (dg.1 * dg.2 / f).divisors,
                      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
                        ‖∑ m ∈ Finset.Ico 0 (⌊2 * N⌋₊ / e + 1),
                          (if e * m ∈ N_set then β (e * m) else 0) * ψ (m : ZMod f)‖ ^ 2
                  = ∑ f ∈ (dg.1 * dg.2).divisors.filter (fun f : ℕ => 2 ≤ f ∧ F₀ < f),
                      ∑ e ∈ ((dg.1 * dg.2 / f).divisors).filter (· ≤ E_max),
                        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
                          ‖∑ m ∈ Finset.Ico 0 (⌊2 * N⌋₊ / e + 1),
                            (if e * m ∈ N_set then β (e * m) else 0) * ψ (m : ZMod f)‖ ^ 2 := by
                    refine Finset.sum_congr rfl fun f hf => ?_
                    symm
                    refine Finset.sum_subset (Finset.filter_subset _ _) fun e he hnot => ?_
                    have he_le_q : e ≤ 4 * D * G :=
                      (Nat.le_of_dvd hq1 ((Nat.dvd_of_mem_divisors he).trans
                        (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hf).1)))).trans hq_le
                    have hegt : ⌊2 * N⌋₊ < e := by
                      have : ¬ e ≤ min ⌊2 * N⌋₊ (4 * D * G) := fun h => hnot (Finset.mem_filter.mpr ⟨he, h⟩)
                      omega
                    exact Finset.sum_eq_zero fun ψ _ => hzero_gt f e hegt ψ
                _ ≤ ∑ f ∈ Finset.Icc (F₀ + 1) (4 * D * G),
                      ∑ e ∈ Finset.Icc 1 E_max,
                        if e * f ∣ dg.1 * dg.2 then
                          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
                            ‖∑ m ∈ Finset.Ico 0 (⌊2 * N⌋₊ / e + 1),
                              (if e * m ∈ N_set then β (e * m) else 0) * ψ (m : ZMod f)‖ ^ 2
                        else 0 := by
                    have hsub_f : (dg.1 * dg.2).divisors.filter (fun f : ℕ => 2 ≤ f ∧ F₀ < f) ⊆
                        Finset.Icc (F₀ + 1) (4 * D * G) := fun f hf => by
                      obtain ⟨hfd, _, hF⟩ := Finset.mem_filter.mp hf
                      exact Finset.mem_Icc.mpr ⟨by omega, (Nat.le_of_dvd hq1 (Nat.dvd_of_mem_divisors hfd)).trans hq_le⟩
                    refine (Finset.sum_le_sum fun f hf => ?_).trans
                      (Finset.sum_le_sum_of_subset_of_nonneg hsub_f (fun _ _ _ => Finset.sum_nonneg fun _ _ => by
                        split_ifs
                        · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
                        · exact le_rfl))
                    rw [← Finset.sum_filter]
                    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
                    intro e he
                    obtain ⟨hed, heE⟩ := Finset.mem_filter.mp he
                    have he1 : 1 ≤ e := Nat.pos_of_mem_divisors hed
                    have hfdvd : f ∣ dg.1 * dg.2 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hf).1
                    have hedvd : e ∣ dg.1 * dg.2 / f := Nat.dvd_of_mem_divisors hed
                    have hef : e * f ∣ dg.1 * dg.2 := by
                      obtain ⟨t, ht⟩ := hedvd
                      refine ⟨t, ?_⟩
                      calc dg.1 * dg.2 = (dg.1 * dg.2 / f) * f := (Nat.div_mul_cancel hfdvd).symm
                        _ = (e * t) * f := by rw [ht]
                        _ = e * f * t := by ring
                    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he1, heE⟩, hef⟩
                _ = ∑ e ∈ Finset.Icc 1 E_max, ∑ f ∈ Finset.Icc (F₀ + 1) (4 * D * G / e),
                      if e * f ∣ dg.1 * dg.2 then
                        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
                          ‖∑ m ∈ Finset.Ico 0 (⌊2 * N⌋₊ / e + 1),
                            (if e * m ∈ N_set then β (e * m) else 0) * ψ (m : ZMod f)‖ ^ 2
                      else 0 := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun e he => ?_
                    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
                    symm
                    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.div_le_self _ _)) fun f hf hnot => ?_
                    rw [ite_eq_right]
                    intro hefd
                    have hle : e * f ≤ 4 * D * G := (Nat.le_of_dvd hq1 hefd).trans hq_le
                    have hf_le : f ≤ 4 * D * G / e := (Nat.le_div_iff_mul_le he1).mpr (by rw [mul_comm]; exact hle)
                    exact hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hf).1, hf_le⟩)
      refine h1.trans ?_
      rw [mul_assoc (D_q ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ D_q ^ 2)
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_le_sum fun e he => ?_
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun f hf => ?_
      have hf1 : 1 ≤ f := by have := (Finset.mem_Icc.mp hf).1; omega
      have hef1 : 1 ≤ e * f := Nat.mul_pos he1 hf1
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      by_cases hne : (Q_set.filter (fun dg : ℕ × ℕ => e * f ∣ dg.1 * dg.2)).Nonempty
      · obtain ⟨dg0, hdg0⟩ := hne
        obtain ⟨hdg0Q, hefd0⟩ := Finset.mem_filter.mp hdg0
        have hq0_pos : 1 ≤ dg0.1 * dg0.2 := by
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp (hQsub hdg0Q)
          exact Nat.mul_pos (by have := (Finset.mem_Icc.mp h1).1; omega) (by have := (Finset.mem_Icc.mp h2).1; omega)
        have hτef : ((e * f).divisors.card : ℝ) ≤ D_q ^ 2 :=
          (by exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hefd0) :
            ((e * f).divisors.card : ℝ) ≤ ((dg0.1 * dg0.2).divisors.card : ℝ)).trans (hQτ dg0 hdg0Q)
        have hcnt : ((Q_set.filter (fun dg : ℕ × ℕ => e * f ∣ dg.1 * dg.2)).card : ℝ) ≤
            4 * (D : ℝ) * (G : ℝ) * ((e * f).divisors.card : ℝ) / ((e * f : ℕ) : ℝ) :=
          (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hQsub) :
            ((Q_set.filter (fun dg : ℕ × ℕ => e * f ∣ dg.1 * dg.2)).card : ℝ) ≤ _).trans
            (card_dg_pairs_dvd_le D G (e * f) hD hG hef1)
        have hcnt2 : ((Q_set.filter (fun dg : ℕ × ℕ => e * f ∣ dg.1 * dg.2)).card : ℝ) ≤
            4 * (D : ℝ) * (G : ℝ) * D_q ^ 2 * ((1 / (e : ℝ)) * (1 / (f : ℝ))) := by
          calc _ ≤ 4 * (D : ℝ) * (G : ℝ) * ((e * f).divisors.card : ℝ) / ((e * f : ℕ) : ℝ) := hcnt
            _ ≤ 4 * (D : ℝ) * (G : ℝ) * D_q ^ 2 / ((e : ℝ) * (f : ℝ)) := by
                rw [Nat.cast_mul]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hτef (by positivity)) (by positivity)
            _ = 4 * (D : ℝ) * (G : ℝ) * D_q ^ 2 * ((1 / (e : ℝ)) * (1 / (f : ℝ))) := by ring
        calc ((Q_set.filter (fun dg : ℕ × ℕ => e * f ∣ dg.1 * dg.2)).card : ℝ) * _
            ≤ (4 * (D : ℝ) * (G : ℝ) * D_q ^ 2 * ((1 / (e : ℝ)) * (1 / (f : ℝ)))) * _ :=
              mul_le_mul_of_nonneg_right hcnt2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ = _ := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, zero_mul]
        exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    -- Bound each inner `f ∈ Icc (F₀ + 1) (4 D G / e)` sum dyadically via `multiplicative_large_sieve_Icc`!
    have hper_e : ∀ e ∈ Finset.Icc 1 E_max,
        (∑ f ∈ Finset.Icc (F₀ + 1) (4 * D * G / e), (1 / (f : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
            ‖∑ m ∈ Finset.Ico 0 (⌊2 * N⌋₊ / e + 1),
              (if e * m ∈ N_set then β (e * m) else 0) * ψ (m : ZMod f)‖ ^ 2) ≤
        128 * N ^ 2 / ((F₀ : ℝ) * (e : ℝ) ^ 2) + 128 * (D : ℝ) * (G : ℝ) * N / (e : ℝ) ^ 2 := by
      intro e he
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
      have he_leN : e ≤ ⌊2 * N⌋₊ := (Finset.mem_Icc.mp he).2.trans (min_le_left _ _)
      have hepos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
      set c_e : ℕ → ℂ := fun m => if e * m ∈ N_set then β (e * m) else 0
      set L_e : ℕ := ⌊2 * N⌋₊ / e + 1
      have hL2_norm : ∑ m ∈ Finset.Ico 0 L_e, ‖c_e m‖ ^ 2 ≤ 2 * N / (e : ℝ) := by
        have h0 : c_e 0 = 0 := by
          dsimp only [c_e]; rw [mul_zero, ite_eq_right]
          intro h0; have := (hNset 0 h0).1; simp at this; linarith
        set K_e : ℕ := ⌊2 * N⌋₊ / e
        have hLe_eq : L_e = K_e + 1 := rfl
        have hIco_ins : ∀ k : ℕ, Finset.Ico 0 (k + 1) = insert 0 (Finset.Icc 1 k) := fun k => by
          ext m; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
        have hsplit0 : Finset.Ico 0 L_e = insert 0 (Finset.Icc 1 K_e) := hLe_eq ▸ hIco_ins K_e
        rw [hsplit0, Finset.sum_insert (by simp), h0, norm_zero, zero_pow (by norm_num), zero_add]
        calc ∑ m ∈ Finset.Icc 1 K_e, ‖c_e m‖ ^ 2
            ≤ ∑ _m ∈ Finset.Icc 1 K_e, (1 : ℝ) := by
              refine Finset.sum_le_sum fun m _ => ?_
              dsimp only [c_e]
              split_ifs with hm
              · have := hβ (e * m) hm; nlinarith [norm_nonneg (β (e * m))]
              · simp
          _ = (K_e : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
          _ ≤ (⌊2 * N⌋₊ : ℝ) / (e : ℝ) := Nat.cast_div_le
          _ ≤ 2 * N / (e : ℝ) := div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hepos.le
      have hLe_bd : (L_e : ℝ) ≤ 4 * N / (e : ℝ) := by
        have hge1 : (1 : ℝ) ≤ 2 * N / (e : ℝ) :=
          (one_le_div hepos).mpr ((by exact_mod_cast he_leN : (e : ℝ) ≤ (⌊2 * N⌋₊ : ℝ)).trans (Nat.floor_le (by positivity)))
        have h1 : ((⌊2 * N⌋₊ / e : ℕ) : ℝ) ≤ 2 * N / (e : ℝ) :=
          (Nat.cast_div_le : ((⌊2 * N⌋₊ / e : ℕ) : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) / (e : ℝ)).trans
            (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hepos.le)
        have h2 : 2 * N / (e : ℝ) + 2 * N / (e : ℝ) = 4 * N / (e : ℝ) := by ring
        dsimp only [L_e]; push_cast; linarith only [h1, hge1, h2]
      set U_e : ℕ := 4 * D * G / e
      have hdyad := large_sieve_dyadic_Icc_bound (U_e := U_e) hF0
        (by positivity : (0 : ℝ) ≤ 4 * N / (e : ℝ)) (by positivity : (0 : ℝ) ≤ 2 * N / (e : ℝ))
        hLe_bd hL2_norm
      have hUe : (U_e : ℝ) ≤ 4 * (D : ℝ) * (G : ℝ) / (e : ℝ) := by
        dsimp only [U_e]; simpa [Nat.cast_mul] using (Nat.cast_div_le (m := 4 * D * G) (n := e) (α := ℝ))
      have hmid : 8 * (4 * N / (e : ℝ)) / (F₀ : ℝ) + 16 * (U_e : ℝ) ≤
          8 * (4 * N / (e : ℝ)) / (F₀ : ℝ) + 16 * (4 * (D : ℝ) * (G : ℝ) / (e : ℝ)) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hUe (by norm_num))
      calc _ ≤ (8 * (4 * N / (e : ℝ)) / (F₀ : ℝ) + 16 * (U_e : ℝ)) * (2 * N / (e : ℝ)) := hdyad
        _ ≤ (8 * (4 * N / (e : ℝ)) / (F₀ : ℝ) + 16 * (4 * (D : ℝ) * (G : ℝ) / (e : ℝ))) * (2 * N / (e : ℝ)) :=
            mul_le_mul_of_nonneg_right hmid (by positivity)
        _ = 64 * N ^ 2 / ((F₀ : ℝ) * (e : ℝ) ^ 2) + 128 * (D : ℝ) * (G : ℝ) * N / (e : ℝ) ^ 2 := by ring
        _ ≤ 128 * N ^ 2 / ((F₀ : ℝ) * (e : ℝ) ^ 2) + 128 * (D : ℝ) * (G : ℝ) * N / (e : ℝ) ^ 2 := by
            have h0 : 0 ≤ 64 * N ^ 2 / ((F₀ : ℝ) * (e : ℝ) ^ 2) := by positivity
            have h64 : 64 * N ^ 2 / ((F₀ : ℝ) * (e : ℝ) ^ 2) + 64 * N ^ 2 / ((F₀ : ℝ) * (e : ℝ) ^ 2) =
                128 * N ^ 2 / ((F₀ : ℝ) * (e : ℝ) ^ 2) := by ring
            linarith only [h0, h64]
    -- Sum `hper_e` over `e ∈ Icc 1 E_max` using `∑ 1 / e^3 ≤ ∑ 1 / e^2 ≤ 2`!
    have hsum_e : (∑ e ∈ Finset.Icc 1 E_max, (1 / (e : ℝ)) *
          ∑ f ∈ Finset.Icc (F₀ + 1) (4 * D * G / e), (1 / (f : ℝ)) *
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
              ‖∑ m ∈ Finset.Ico 0 (⌊2 * N⌋₊ / e + 1),
                (if e * m ∈ N_set then β (e * m) else 0) * ψ (m : ZMod f)‖ ^ 2) ≤
        256 * N ^ 2 / (F₀ : ℝ) + 256 * (D : ℝ) * (G : ℝ) * N := by
      calc _ ≤ ∑ e ∈ Finset.Icc 1 E_max, (1 / (e : ℝ)) *
              (128 * N ^ 2 / ((F₀ : ℝ) * (e : ℝ) ^ 2) + 128 * (D : ℝ) * (G : ℝ) * N / (e : ℝ) ^ 2) :=
            Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hper_e e he) (by positivity)
        _ ≤ ∑ e ∈ Finset.Icc 1 E_max, (128 * N ^ 2 / (F₀ : ℝ) + 128 * (D : ℝ) * (G : ℝ) * N) *
              (1 / (e : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun e he => ?_
            have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp he).1
            have he3 : (e : ℝ) ^ 2 ≤ (e : ℝ) ^ 3 := by nlinarith
            have hinv3 : 1 / (e : ℝ) ^ 3 ≤ 1 / (e : ℝ) ^ 2 :=
              one_div_le_one_div_of_le (by positivity) he3
            calc (1 / (e : ℝ)) * (128 * N ^ 2 / ((F₀ : ℝ) * (e : ℝ) ^ 2) + 128 * (D : ℝ) * (G : ℝ) * N / (e : ℝ) ^ 2)
                = (128 * N ^ 2 / (F₀ : ℝ) + 128 * (D : ℝ) * (G : ℝ) * N) * (1 / (e : ℝ) ^ 3) := by ring
              _ ≤ (128 * N ^ 2 / (F₀ : ℝ) + 128 * (D : ℝ) * (G : ℝ) * N) * (1 / (e : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_left hinv3 (by positivity)
        _ = (128 * N ^ 2 / (F₀ : ℝ) + 128 * (D : ℝ) * (G : ℝ) * N) *
              ∑ e ∈ Finset.Icc 1 E_max, (1 / (e : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
        _ ≤ (128 * N ^ 2 / (F₀ : ℝ) + 128 * (D : ℝ) * (G : ℝ) * N) * 2 :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le E_max) (by positivity)
        _ = 256 * N ^ 2 / (F₀ : ℝ) + 256 * (D : ℝ) * (G : ℝ) * N := by ring
    calc (D_q ^ 2 / ((D : ℝ) * (G : ℝ)) ^ 2) * _
        ≤ (D_q ^ 2 / ((D : ℝ) * (G : ℝ)) ^ 2) *
            (D_q ^ 2 * (4 * (D : ℝ) * (G : ℝ) * D_q ^ 2) *
              (256 * N ^ 2 / (F₀ : ℝ) + 256 * (D : ℝ) * (G : ℝ) * N)) :=
          mul_le_mul_of_nonneg_left (hswap_ef.trans (mul_le_mul_of_nonneg_left hsum_e (by positivity))) (by positivity)
      _ = 1024 * D_q ^ 6 * N ^ 2 / ((D : ℝ) * (G : ℝ) * (F₀ : ℝ)) + 1024 * D_q ^ 6 * N := by
          field_simp [hDpos.ne', hGpos.ne', hF0pos.ne']; ring
  -- Combine Steps 1, 2, 3A, 3B!
  refine hstep1.trans ?_
  have hsum_split : (∑ dg ∈ Q_set, ∑ f ∈ (dg.1 * dg.2).divisors.filter (2 ≤ ·),
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
          ‖∑ n ∈ N_set, if n.Coprime (dg.1 * dg.2 / f) then β n * ψ (n : ZMod f) else 0‖ ^ 2) =
      (∑ dg ∈ Q_set, ∑ f ∈ (dg.1 * dg.2).divisors.filter (fun f : ℕ => 2 ≤ f ∧ f ≤ F₀),
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
          ‖∑ n ∈ N_set, if n.Coprime (dg.1 * dg.2 / f) then β n * ψ (n : ZMod f) else 0‖ ^ 2) +
      (∑ dg ∈ Q_set, ∑ f ∈ (dg.1 * dg.2).divisors.filter (fun f : ℕ => 2 ≤ f ∧ F₀ < f),
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive,
          ‖∑ n ∈ N_set, if n.Coprime (dg.1 * dg.2 / f) then β n * ψ (n : ZMod f) else 0‖ ^ 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hsplit_f
  rw [hsum_split, mul_add]
  exact add_le_add hsmall hlarge

end
end MaynardPascadi.Part1Type2S1Core
