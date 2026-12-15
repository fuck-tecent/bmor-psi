import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1Prep

/-!
Layer 2D (`BfiS1Trunc`):
Exact `g`-fiber reindexing, `H_g`-truncation, and flat Archimedean phase drop
reducing `stage1S1GoodParBfi - stage1M1GoodParBfi` to `∑ g, stage1S1TruncPerG`
with error `≤ (1 / 64) * (M₁ K₁² / D₁) * X^(-ε/40)`.
-/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory Set Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap Classical

noncomputable section

/-! ### 5. Exact `g`-reindexing, `H_g`-truncation, and flat Archimedean drop for `stage1S1GoodParBfi - stage1M1GoodParBfi` -/

/-- Exact truncated, flat-phase-stripped oscillatory `S_1` sum for a fixed `g`, `P_k1`, and `H_g`. -/
def stage1S1TruncPerG (a : ℤ) (M₁ C₀ g H_g : ℕ) (Dset Rset : Finset ℕ) (γr : ℕ → ℝ)
    (K₁ K₂ : ℕ) (β : ℕ → ℂ) (P_k1 : ℕ → Prop) : ℂ :=
  let R'set := (Finset.Icc 1 (Rset.sup id)).filter fun r' => g * r' ∈ Rset
  ∑ d ∈ Dset, ∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set,
    if r₁'.Coprime r₂' then
      let L : ℕ := d * g * r₁' * r₂'
      ((γr (g * r₁') * γr (g * r₂') * ((M₁ : ℝ) / (L : ℝ)) : ℝ) : ℂ) *
        ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
          ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
            let c_k := Nat.gcd k₁ k₂
            let k₁' := k₁ / c_k
            let k₂' := k₂ / c_k
            if k₁ ≠ k₂ ∧ c_k < C₀ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ P_k1 k₁' ∧ Odd k₂' then
              let c₂ := Nat.gcd c_k (k₂' ^ c_k)
              let c₁ := c_k / c₂
              let k₁_eff := c₁ * k₁'
              let k₂_eff := c₂ * k₂'
              let M := k₁_eff * r₂'
              let f' : ℤ := ((k₁' : ℤ) - (k₂' : ℤ)) / ((d * g : ℕ) : ℤ)
              β k₁ * starRingEnd ℂ (β k₂) *
                ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (fun h => h ≠ 0),
                  𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (L : ℝ)) *
                  s1InvPhaseBfi M (r₁' * k₂_eff) (a * f' * h) *
                  s1InvPhaseBfi c₁ (L * k₂_eff) ((-a) * h) *
                  s1InvPhaseBfi c₂ (L * k₁_eff) ((-a) * h)
            else 0
    else 0

set_option maxHeartbeats 800000 in
/-- Complete reduction of `stage1S1GoodParBfi - stage1M1GoodParBfi` to `∑ g, stage1S1TruncPerG`
with `H_g := ⌊(8 * L_g / M₁) * X ^ (ε / 200)⌋₊` and total error `≤ (1 / 64) * (M₁ K₁² / D₁) * X^(-ε/40)`! -/
theorem stage1S1GoodPar_sub_M1GoodPar_approx {a : ℤ} {ε : ℝ}
    (ha : a ≠ 0) (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) :
    ∃ X₀ : ℝ, Real.exp 2000 ≤ X₀ ∧
      ∀ (X : ℕ), X₀ ≤ (X : ℝ) →
        ∀ (M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ : ℕ),
          1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ →
          1 ≤ K₁ → K₁ ≤ K₂ → K₂ ≤ 2 * K₁ →
          (K₂ : ℝ) ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 2) →
          (X : ℝ) ^ (1 - ε / 40) ≤ ((M₁ * K₁ : ℕ) : ℝ) →
          M₂ * K₂ ≤ X →
          1 ≤ D₁ → D₁ ≤ D₂ → D₂ ≤ 2 * D₁ →
          1 ≤ R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ →
          (D₂ : ℝ) ≤ (K₁ : ℝ) / (X : ℝ) ^ (ε / 10) →
          ((D₂ * R₂ : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) →
          ∀ (β : ℕ → ℂ) (γr : ℕ → ℝ) (P_k1 : ℕ → Prop) (C₀ : ℕ),
            (∀ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ≤ 1) →
            (∀ r, |γr r| ≤ 1) →
            let Dset := (Finset.Icc D₁ D₂).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs)
            let Rset := (Finset.Icc R₁ R₂).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs)
            let Gset := (Finset.Icc 1 R₂).filter (fun g => Odd g ∧ Nat.Coprime g a.natAbs)
            ‖(stage1S1GoodParBfi a M₁ C₀ Dset Rset γr K₁ K₂ β P_k1 -
              stage1M1GoodParBfi M₁ C₀ Dset Rset γr K₁ K₂ β P_k1) -
              ∑ g ∈ Gset,
                let L_g : ℝ := (D₁ : ℝ) * (R₁ : ℝ) ^ 2 / (g : ℝ)
                let H_g : ℕ := ⌊(8 * L_g / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200)⌋₊
                stage1S1TruncPerG a M₁ C₀ g H_g Dset Rset γr K₁ K₂ β P_k1‖ ≤
              (1 / 64 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 40)) := by
  let N_dec : ℕ := ⌈400 / ε⌉₊ + 2
  have hN2 : 2 ≤ N_dec := by dsimp only [N_dec]; omega
  obtain ⟨C_dec, hCdec_pos, hDec⟩ := schwartz_fourier_decay dispPhiS N_dec
  obtain ⟨C_tr, hCtr_pos, hTrunc⟩ := fourier_tsum_trunc_bound dispPhiS hN2
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := schwartz_fourier_decay dispPhiS 3
  let K_err : ℝ := 128 * (12 * C_dec + C_tr * 2 ^ (N_dec - 1)) +
    2048 * Real.pi * C₃ * (a.natAbs : ℝ) + 1
  have hKerr_pos : 0 < K_err := by positivity
  let X₀ : ℝ := max (Real.exp 2000) ((2048 * K_err) ^ (10 : ℕ))
  refine ⟨X₀, le_max_left _ _, ?_⟩
  intro X hX M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂
    hM₁ hM hM₂ hK₁ hK hK₂ hK_hi hMK_lo hMK_hi
    hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hDR_hi
    β γr P_k1 C₀ hβ1 hγr Dset Rset Gset
  have hX_exp : Real.exp 2000 ≤ (X : ℝ) := (le_max_left _ _).trans hX
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2000) hX_exp
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by linarith only [Real.add_one_le_exp (2000 : ℝ), hX_exp]
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by positivity
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := by positivity
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by positivity
  have hR₁_pos : (0 : ℝ) < (R₁ : ℝ) := by positivity
  have hX_Kerr : (2048 * K_err) ≤ (X : ℝ) ^ ((1 : ℝ) / 10) := by
    have h1 : (2048 * K_err) ^ (10 : ℕ) ≤ (X : ℝ) := (le_max_right _ _).trans hX
    have hpow : ((2048 * K_err) ^ ((10 : ℕ) : ℝ)) ≤ (X : ℝ) := by
      rw [Real.rpow_natCast]; exact h1
    have h10 : ((2048 * K_err) ^ ((10 : ℕ) : ℝ)) ^ ((1 : ℝ) / 10) ≤ (X : ℝ) ^ ((1 : ℝ) / 10) :=
      Real.rpow_le_rpow (by positivity) hpow (by norm_num)
    rw [← Real.rpow_mul (by positivity)] at h10
    simpa [show ((10 : ℕ) : ℝ) * ((1 : ℝ) / 10) = 1 by norm_num] using h10
  -- Step 1: Exact `g`-fiber reindexing of `stage1S1GoodParBfi - stage1M1GoodParBfi`!
  have hreidx :
      stage1S1GoodParBfi a M₁ C₀ Dset Rset γr K₁ K₂ β P_k1 -
        stage1M1GoodParBfi M₁ C₀ Dset Rset γr K₁ K₂ β P_k1 =
      ∑ g ∈ Gset,
        let R'set := (Finset.Icc 1 (Rset.sup id)).filter fun r' => g * r' ∈ Rset
        ∑ d ∈ Dset, ∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set,
          if r₁'.Coprime r₂' then
            let L : ℕ := d * g * r₁' * r₂'
            ((γr (g * r₁') * γr (g * r₂') * ((M₁ : ℝ) / (L : ℝ)) : ℝ) : ℂ) *
              ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                  let c_k := Nat.gcd k₁ k₂
                  let k₁' := k₁ / c_k
                  let k₂' := k₂ / c_k
                  if k₁ ≠ k₂ ∧ c_k < C₀ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ P_k1 k₁' ∧ Odd k₂' then
                    let c₂ := Nat.gcd c_k (k₂' ^ c_k)
                    let c₁ := c_k / c₂
                    let k₁_eff := c₁ * k₁'
                    let k₂_eff := c₂ * k₂'
                    let M := k₁_eff * r₂'
                    let f' : ℤ := ((k₁' : ℤ) - (k₂' : ℤ)) / ((d * g : ℕ) : ℤ)
                    β k₁ * starRingEnd ℂ (β k₂) *
                      ∑' h : ℤ, if h ≠ 0 then
                        𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (L : ℝ)) *
                        crossCuspExp (((a : ℝ) * (h : ℝ)) / ((k₁ : ℝ) * (L : ℝ))) *
                        s1InvPhaseBfi M (r₁' * k₂_eff) (a * f' * h) *
                        s1InvPhaseBfi c₁ (L * k₂_eff) ((-a) * h) *
                        s1InvPhaseBfi c₂ (L * k₁_eff) ((-a) * h)
                      else 0
                  else 0
          else 0 := by
    unfold stage1S1GoodParBfi stage1M1GoodParBfi
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hinner_d (d : ℕ) (hd : d ∈ Dset) :
        ((∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
            ((γr r₁ * γr r₂ : ℝ) : ℂ) *
              ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
                ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
                  if k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < C₀ ∧ k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂) ∧
                      P_k1 (k₁ / Nat.gcd k₁ k₂) ∧ Odd (k₂ / Nat.gcd k₁ k₂) then
                    β k₁ * starRingEnd ℂ (β k₂) *
                      ∑ m ∈ Finset.Icc 1 (3 * M₁),
                        if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                           (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then
                          dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0
                  else 0) -
          (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
            ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
              let g := Nat.gcd r₁ r₂
              ((γr r₁ * γr r₂ * ((g : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) *
                ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
                  ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
                    if k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < C₀ ∧ k₁ % (d * g) = k₂ % (d * g) ∧
                        P_k1 (k₁ / Nat.gcd k₁ k₂) ∧ Odd (k₂ / Nat.gcd k₁ k₂) then
                      β k₁ * starRingEnd ℂ (β k₂) else 0) =
        ∑ g ∈ Gset,
          let R'set := (Finset.Icc 1 (Rset.sup id)).filter fun r' => g * r' ∈ Rset
          ∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set,
            if r₁'.Coprime r₂' then
              let L : ℕ := d * g * r₁' * r₂'
              ((γr (g * r₁') * γr (g * r₂') * ((M₁ : ℝ) / (L : ℝ)) : ℝ) : ℂ) *
                ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
                  ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                    let c_k := Nat.gcd k₁ k₂
                    let k₁' := k₁ / c_k
                    let k₂' := k₂ / c_k
                    if k₁ ≠ k₂ ∧ c_k < C₀ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ P_k1 k₁' ∧ Odd k₂' then
                      let c₂ := Nat.gcd c_k (k₂' ^ c_k)
                      let c₁ := c_k / c₂
                      let k₁_eff := c₁ * k₁'
                      let k₂_eff := c₂ * k₂'
                      let M := k₁_eff * r₂'
                      let f' : ℤ := ((k₁' : ℤ) - (k₂' : ℤ)) / ((d * g : ℕ) : ℤ)
                      β k₁ * starRingEnd ℂ (β k₂) *
                        ∑' h : ℤ, if h ≠ 0 then
                          𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (L : ℝ)) *
                          crossCuspExp (((a : ℝ) * (h : ℝ)) / ((k₁ : ℝ) * (L : ℝ))) *
                          s1InvPhaseBfi M (r₁' * k₂_eff) (a * f' * h) *
                          s1InvPhaseBfi c₁ (L * k₂_eff) ((-a) * h) *
                          s1InvPhaseBfi c₂ (L * k₁_eff) ((-a) * h)
                        else 0
                    else 0
            else 0 := by
      have hd1 : 1 ≤ d := hD₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hcomb_r :
          (∑ r₁ ∈ Rset,
            ((∑ r₂ ∈ Rset, ((γr r₁ * γr r₂ : ℝ) : ℂ) *
                ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
                  ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
                    if k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < C₀ ∧ k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂) ∧
                        P_k1 (k₁ / Nat.gcd k₁ k₂) ∧ Odd (k₂ / Nat.gcd k₁ k₂) then
                      β k₁ * starRingEnd ℂ (β k₂) *
                        ∑ m ∈ Finset.Icc 1 (3 * M₁),
                          if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                             (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then
                            dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0
                    else 0) -
              (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                ∑ r₂ ∈ Rset,
                  let g := Nat.gcd r₁ r₂
                  ((γr r₁ * γr r₂ * ((g : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) *
                    ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
                      ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
                        if k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < C₀ ∧ k₁ % (d * g) = k₂ % (d * g) ∧
                            P_k1 (k₁ / Nat.gcd k₁ k₂) ∧ Odd (k₂ / Nat.gcd k₁ k₂) then
                          β k₁ * starRingEnd ℂ (β k₂) else 0)) =
          ∑ p ∈ Rset ×ˢ Rset,
            let g := Nat.gcd p.1 p.2
            let r₁' := p.1 / g
            let r₂' := p.2 / g
            let L := d * g * r₁' * r₂'
            ((γr p.1 * γr p.2 * ((M₁ : ℝ) / (L : ℝ)) : ℝ) : ℂ) *
              ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * p.1)),
                ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * p.2)),
                  let c_k := Nat.gcd k₁ k₂
                  let k₁' := k₁ / c_k
                  let k₂' := k₂ / c_k
                  if k₁ ≠ k₂ ∧ c_k < C₀ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ P_k1 k₁' ∧ Odd k₂' then
                    let c₂ := Nat.gcd c_k (k₂' ^ c_k)
                    let c₁ := c_k / c₂
                    let k₁_eff := c₁ * k₁'
                    let k₂_eff := c₂ * k₂'
                    let M := k₁_eff * r₂'
                    let f' : ℤ := ((k₁' : ℤ) - (k₂' : ℤ)) / ((d * g : ℕ) : ℤ)
                    β k₁ * starRingEnd ℂ (β k₂) *
                      ∑' h : ℤ, if h ≠ 0 then
                        𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (L : ℝ)) *
                        crossCuspExp (((a : ℝ) * (h : ℝ)) / ((k₁ : ℝ) * (L : ℝ))) *
                        s1InvPhaseBfi M (r₁' * k₂_eff) (a * f' * h) *
                        s1InvPhaseBfi c₁ (L * k₂_eff) ((-a) * h) *
                        s1InvPhaseBfi c₂ (L * k₁_eff) ((-a) * h)
                      else 0
                  else 0 := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
        have hr₁_1 : 1 ≤ r₁ := hR₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₁).1).1
        have hr₂_1 : 1 ≤ r₂ := hR₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₂).1).1
        set g := Nat.gcd r₁ r₂
        set r₁' := r₁ / g
        set r₂' := r₂ / g
        have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left r₂ hr₁_1
        have hr₁_eq : g * r₁' = r₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ r₂)
        have hr₂_eq : g * r₂' = r₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right r₁ r₂)
        have hr₁'_1 : 1 ≤ r₁' := Nat.div_pos (Nat.le_of_dvd hr₁_1 (Nat.gcd_dvd_left r₁ r₂)) hg_pos
        have hr₂'_1 : 1 ≤ r₂' := Nat.div_pos (Nat.le_of_dvd hr₂_1 (Nat.gcd_dvd_right r₁ r₂)) hg_pos
        have hr'_cop : r₁'.Coprime r₂' := Nat.coprime_div_gcd_div_gcd hg_pos
        have hL_ratio : (g : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ)) = 1 / ((d * g * r₁' * r₂' : ℕ) : ℝ) := by
          have hr1R : (r₁ : ℝ) = (g : ℝ) * (r₁' : ℝ) := by exact_mod_cast hr₁_eq.symm
          have hr2R : (r₂ : ℝ) = (g : ℝ) * (r₂' : ℝ) := by exact_mod_cast hr₂_eq.symm
          push_cast; rw [hr1R, hr2R]; field_simp [show (d : ℝ) ≠ 0 by positivity,
            show (g : ℝ) ≠ 0 by positivity, show (r₁' : ℝ) ≠ 0 by positivity, show (r₂' : ℝ) ≠ 0 by positivity]
        dsimp only
        rw [hL_ratio]
        have hpull1 : (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
            (((γr r₁ * γr r₂ * (1 / ((d * g * r₁' * r₂' : ℕ) : ℝ)) : ℝ) : ℂ) *
              ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
                ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
                  if k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < C₀ ∧ k₁ % (d * g) = k₂ % (d * g) ∧
                      P_k1 (k₁ / Nat.gcd k₁ k₂) ∧ Odd (k₂ / Nat.gcd k₁ k₂) then
                    β k₁ * starRingEnd ℂ (β k₂) else 0) =
            ((γr r₁ * γr r₂ : ℝ) : ℂ) *
              ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
                ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
                  if k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < C₀ ∧ k₁ % (d * g) = k₂ % (d * g) ∧
                      P_k1 (k₁ / Nat.gcd k₁ k₂) ∧ Odd (k₂ / Nat.gcd k₁ k₂) then
                    β k₁ * starRingEnd ℂ (β k₂) *
                      (((((M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0)
                  else 0 := by
          have hfac : (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
              ((γr r₁ * γr r₂ * (1 / ((d * g * r₁' * r₂' : ℕ) : ℝ)) : ℝ) : ℂ) =
              ((γr r₁ * γr r₂ : ℝ) : ℂ) *
                (((((M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0) := by
            push_cast; ring
          rw [← mul_assoc, hfac, mul_assoc]
          refine congrArg (((γr r₁ * γr r₂ : ℝ) : ℂ) * ·) ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => ?_
          split_ifs <;> ring
        rw [hpull1, ← mul_sub, ← Finset.sum_sub_distrib]
        rw [show ((γr r₁ * γr r₂ * ((M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ)) : ℝ) : ℂ) =
            ((γr r₁ * γr r₂ : ℝ) : ℂ) * ((((M₁ : ℝ) / ((d * g * r₁' * r₂' : ℕ) : ℝ)) : ℝ) : ℂ) by push_cast; ring]
        conv_rhs => rw [mul_assoc]
        refine congrArg (((γr r₁ * γr r₂ : ℝ) : ℂ) * ·) ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
        by_cases hc : k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < C₀ ∧ k₁ % (d * g) = k₂ % (d * g) ∧
            P_k1 (k₁ / Nat.gcd k₁ k₂) ∧ Odd (k₂ / Nat.gcd k₁ k₂)
        · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc, ← mul_sub]
          have hk₁_1 : 1 ≤ k₁ := hK₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1).1
          have hk₂_1 : 1 ≤ k₂ := hK₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₂).1).1
          have hk₁_cop : k₁.Coprime (d * g * r₁') := by
            rw [mul_assoc, hr₁_eq]; exact (Finset.mem_filter.mp hk₁).2
          have hk₂_cop : k₂.Coprime (d * g * r₂') := by
            rw [mul_assoc, hr₂_eq]; exact (Finset.mem_filter.mp hk₂).2
          have hpois := (stage1_m_poisson_reciprocity_diff (a := a) hM₁ hd1 hg_pos hr₁'_1 hr₂'_1
            hk₁_1 hk₂_1 hr'_cop hk₁_cop hk₂_cop hc.2.2.1 hc.1).2.2.2.2.2.2.2.2.2
          have hdr1 : d * r₁ = d * g * r₁' := by rw [← hr₁_eq, mul_assoc]
          have hdr2 : d * r₂ = d * g * r₂' := by rw [← hr₂_eq, mul_assoc]
          rw [hdr1, hdr2, hpois]; ring
        · simp [hc]
      rw [hcomb_r]
      -- Fiber `Rset ×ˢ Rset` over `g = Nat.gcd p.1 p.2 ∈ Gset`!
      rw [← Finset.sum_fiberwise_of_maps_to (t := Gset) (g := fun p : ℕ × ℕ => Nat.gcd p.1 p.2)
        (fun p hp => by
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
          obtain ⟨h1I, h1odd, h1cop⟩ := Finset.mem_filter.mp h1
          have h1pos : 1 ≤ p.1 := hR₁.trans (Finset.mem_Icc.mp h1I).1
          have hgdvd : Nat.gcd p.1 p.2 ∣ p.1 := Nat.gcd_dvd_left p.1 p.2
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left p.2 h1pos,
            (Nat.le_of_dvd h1pos hgdvd).trans (Finset.mem_Icc.mp h1I).2⟩,
            h1odd.of_dvd_nat hgdvd, h1cop.coprime_dvd_left hgdvd⟩)]
      refine Finset.sum_congr rfl fun g hg => ?_
      have hg1 : 1 ≤ g := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).1
      set R'set := (Finset.Icc 1 (Rset.sup id)).filter fun r' => g * r' ∈ Rset
      rw [← Finset.sum_product', ← Finset.sum_filter]
      refine Finset.sum_bij (fun p _ => (p.1 / g, p.2 / g)) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpP, hgcd⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpP
        have h1pos : 1 ≤ p.1 := hR₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).1
        have h2pos : 1 ≤ p.2 := hR₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
        have h1mul : g * (p.1 / g) = p.1 := Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_left p.1 p.2)
        have h2mul : g * (p.2 / g) = p.2 := Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_right p.1 p.2)
        have hsup1 : p.1 / g ≤ Rset.sup id := (Nat.div_le_self p.1 g).trans (Finset.le_sup (f := id) h1)
        have hsup2 : p.2 / g ≤ Rset.sup id := (Nat.div_le_self p.2 g).trans (Finset.le_sup (f := id) h2)
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1pos (hgcd ▸ Nat.gcd_dvd_left _ _)) hg1, hsup1⟩, h1mul.symm ▸ h1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h2pos (hgcd ▸ Nat.gcd_dvd_right _ _)) hg1, hsup2⟩, h2mul.symm ▸ h2⟩
        · exact hgcd ▸ Nat.coprime_div_gcd_div_gcd (hgcd.symm ▸ hg1)
      · intro p₁ hp₁ p₂ hp₂ heq
        have hg1' := (Finset.mem_filter.mp hp₁).2
        have hg2' := (Finset.mem_filter.mp hp₂).2
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq
        dsimp only at h1 h2
        have ha1 : g * (p₁.1 / g) = p₁.1 := Nat.mul_div_cancel' (hg1' ▸ Nat.gcd_dvd_left _ _)
        have ha2 : g * (p₂.1 / g) = p₂.1 := Nat.mul_div_cancel' (hg2' ▸ Nat.gcd_dvd_left _ _)
        have hb1 : g * (p₁.2 / g) = p₁.2 := Nat.mul_div_cancel' (hg1' ▸ Nat.gcd_dvd_right _ _)
        have hb2 : g * (p₂.2 / g) = p₂.2 := Nat.mul_div_cancel' (hg2' ▸ Nat.gcd_dvd_right _ _)
        exact Prod.ext (by rw [← ha1, ← ha2, h1]) (by rw [← hb1, ← hb2, h2])
      · intro q hq
        obtain ⟨hqP, hqcop⟩ := Finset.mem_filter.mp hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqP
        refine ⟨(g * q.1, g * q.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨(Finset.mem_filter.mp hq1).2, (Finset.mem_filter.mp hq2).2⟩, ?_⟩, ?_⟩
        · dsimp only; rw [Nat.gcd_mul_left, hqcop.gcd_eq_one, mul_one]
        · exact Prod.ext (Nat.mul_div_cancel_left q.1 hg1) (Nat.mul_div_cancel_left q.2 hg1)
      · intro p hp
        have hgcd : Nat.gcd p.1 p.2 = g := (Finset.mem_filter.mp hp).2
        have h1 : g * (p.1 / g) = p.1 := Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_left _ _)
        have h2 : g * (p.2 / g) = p.2 := Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_right _ _)
        simp only [hgcd, h1, h2]
    rw [Finset.sum_congr rfl hinner_d, Finset.sum_comm]
  rw [hreidx, ← Finset.sum_sub_distrib]
  -- Bound the per-tuple difference: `|h| > H_g` truncation tail + `1 ≤ |h| ≤ H_g` flat Archimedean drop!
  have hper_tuple (g d r₁' r₂' k₁ k₂ : ℕ) (hg : g ∈ Gset) (hd : d ∈ Dset)
      (hr₁ : g * r₁' ∈ Rset) (hr₂ : g * r₂' ∈ Rset) (hk₁ : k₁ ∈ Finset.Icc K₁ K₂)
      (hcop_r : r₁'.Coprime r₂') :
      let L_g : ℝ := (D₁ : ℝ) * (R₁ : ℝ) ^ 2 / (g : ℝ)
      let H_g : ℕ := ⌊(8 * L_g / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200)⌋₊
      let L : ℕ := d * g * r₁' * r₂'
      let c_k := Nat.gcd k₁ k₂
      let k₁' := k₁ / c_k
      let k₂' := k₂ / c_k
      let c₂ := Nat.gcd c_k (k₂' ^ c_k)
      let c₁ := c_k / c₂
      let k₁_eff := c₁ * k₁'
      let k₂_eff := c₂ * k₂'
      let M := k₁_eff * r₂'
      let f' : ℤ := ((k₁' : ℤ) - (k₂' : ℤ)) / ((d * g : ℕ) : ℤ)
      ‖((((M₁ : ℝ) / (L : ℝ)) : ℝ) : ℂ) *
        ((∑' h : ℤ, if h ≠ 0 then
            𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (L : ℝ)) *
            crossCuspExp (((a : ℝ) * (h : ℝ)) / ((k₁ : ℝ) * (L : ℝ))) *
            s1InvPhaseBfi M (r₁' * k₂_eff) (a * f' * h) *
            s1InvPhaseBfi c₁ (L * k₂_eff) ((-a) * h) *
            s1InvPhaseBfi c₂ (L * k₁_eff) ((-a) * h) else 0) -
          (∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (fun h => h ≠ 0),
            𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (L : ℝ)) *
            s1InvPhaseBfi M (r₁' * k₂_eff) (a * f' * h) *
            s1InvPhaseBfi c₁ (L * k₂_eff) ((-a) * h) *
            s1InvPhaseBfi c₂ (L * k₁_eff) ((-a) * h)))‖ ≤
      (12 * C_dec + C_tr * 2 ^ (N_dec - 1)) * (X : ℝ) ^ (-(3 : ℝ) / 2) +
        4 * Real.pi * C₃ * (a.natAbs : ℝ) / ((K₁ : ℝ) * (M₁ : ℝ)) := by
    intro L_g H_g L c_k k₁' k₂' c₂ c₁ k₁_eff k₂_eff M f'
    have hg1 : 1 ≤ g := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).1
    have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have hr1I := Finset.mem_Icc.mp (Finset.mem_filter.mp hr₁).1
    have hr2I := Finset.mem_Icc.mp (Finset.mem_filter.mp hr₂).1
    have hk1I := Finset.mem_Icc.mp hk₁
    have hr1'_pos : 1 ≤ r₁' := by
      have : 1 ≤ g * r₁' := hR₁.trans hr1I.1
      rcases Nat.eq_zero_or_pos r₁' with rfl | h; · simp at this
      · exact h
    have hr2'_pos : 1 ≤ r₂' := by
      have : 1 ≤ g * r₂' := hR₁.trans hr2I.1
      rcases Nat.eq_zero_or_pos r₂' with rfl | h; · simp at this
      · exact h
    have hL_pos : (0 : ℝ) < (L : ℝ) := by dsimp only [L]; have : 1 ≤ d := hD₁.trans hdI.1; positivity
    have hLg_pos : 0 < L_g := by dsimp only [L_g]; positivity
    have hL_le_8Lg : (L : ℝ) ≤ 8 * L_g := by
      have h1 : (L : ℝ) = (d : ℝ) * ((g * r₁' : ℕ) : ℝ) * ((g * r₂' : ℕ) : ℝ) / (g : ℝ) := by
        dsimp only [L]; push_cast; field_simp [show (g : ℝ) ≠ 0 by positivity]
      have hd_le : (d : ℝ) ≤ 2 * (D₁ : ℝ) := by exact_mod_cast hdI.2.trans hD₂
      have hr1_le : ((g * r₁' : ℕ) : ℝ) ≤ 2 * (R₁ : ℝ) := by exact_mod_cast hr1I.2.trans hR₂
      have hr2_le : ((g * r₂' : ℕ) : ℝ) ≤ 2 * (R₁ : ℝ) := by exact_mod_cast hr2I.2.trans hR₂
      rw [h1]
      calc (d : ℝ) * ((g * r₁' : ℕ) : ℝ) * ((g * r₂' : ℕ) : ℝ) / (g : ℝ)
          ≤ (2 * (D₁ : ℝ)) * (2 * (R₁ : ℝ)) * (2 * (R₁ : ℝ)) / (g : ℝ) := by gcongr
        _ = 8 * L_g := by dsimp only [L_g]; ring
    have hα_pos : 0 < (M₁ : ℝ) / (L : ℝ) := div_pos hM₁_pos hL_pos
    let P (h : ℤ) : ℂ := s1InvPhaseBfi M (r₁' * k₂_eff) (a * f' * h) *
      s1InvPhaseBfi c₁ (L * k₂_eff) ((-a) * h) * s1InvPhaseBfi c₂ (L * k₁_eff) ((-a) * h)
    have hP_le (h : ℤ) : ‖P h‖ ≤ 1 := by
      dsimp only [P]; rw [norm_mul, norm_mul]
      calc ‖s1InvPhaseBfi M (r₁' * k₂_eff) (a * f' * h)‖ * ‖s1InvPhaseBfi c₁ (L * k₂_eff) ((-a) * h)‖ *
              ‖s1InvPhaseBfi c₂ (L * k₁_eff) ((-a) * h)‖
          ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul (norm_s1InvPhaseBfi_le_one _ _ _) (norm_s1InvPhaseBfi_le_one _ _ _)
            (norm_nonneg _) zero_le_one) (norm_s1InvPhaseBfi_le_one _ _ _) (norm_nonneg _) (by positivity)
        _ = 1 := by ring
    let c_full (h : ℤ) : ℂ := if h ≠ 0 then crossCuspExp (((a : ℝ) * (h : ℝ)) / ((k₁ : ℝ) * (L : ℝ))) * P h else 0
    have hc_full_le (h : ℤ) : ‖c_full h‖ ≤ 1 := by
      dsimp only [c_full]; split_ifs
      · rw [norm_mul, crossCuspExp_norm, one_mul]; exact hP_le h
      · simp
    -- Split into (1) `|h| > H_g` tail and (2) `1 ≤ |h| ≤ H_g` flat Archimedean drop!
    have hsplit_eq :
        ((∑' h : ℤ, if h ≠ 0 then
            𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (L : ℝ)) *
            crossCuspExp (((a : ℝ) * (h : ℝ)) / ((k₁ : ℝ) * (L : ℝ))) *
            s1InvPhaseBfi M (r₁' * k₂_eff) (a * f' * h) *
            s1InvPhaseBfi c₁ (L * k₂_eff) ((-a) * h) *
            s1InvPhaseBfi c₂ (L * k₁_eff) ((-a) * h) else 0) -
          (∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (fun h => h ≠ 0),
            𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (L : ℝ)) *
            s1InvPhaseBfi M (r₁' * k₂_eff) (a * f' * h) *
            s1InvPhaseBfi c₁ (L * k₂_eff) ((-a) * h) *
            s1InvPhaseBfi c₂ (L * k₁_eff) ((-a) * h))) =
        ((∑' h : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * ((M₁ : ℝ) / (L : ℝ))) * c_full h) -
          ∑ h ∈ Finset.Icc (-(H_g : ℤ)) (H_g : ℤ), 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * ((M₁ : ℝ) / (L : ℝ))) * c_full h) +
        (∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (fun h => h ≠ 0),
          𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (L : ℝ)) *
            (crossCuspExp (((a : ℝ) * (h : ℝ)) / ((k₁ : ℝ) * (L : ℝ))) - 1) * P h) := by
      have hts : (∑' h : ℤ, if h ≠ 0 then
            𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (L : ℝ)) *
            crossCuspExp (((a : ℝ) * (h : ℝ)) / ((k₁ : ℝ) * (L : ℝ))) *
            s1InvPhaseBfi M (r₁' * k₂_eff) (a * f' * h) *
            s1InvPhaseBfi c₁ (L * k₂_eff) ((-a) * h) *
            s1InvPhaseBfi c₂ (L * k₁_eff) ((-a) * h) else 0) =
          ∑' h : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * ((M₁ : ℝ) / (L : ℝ))) * c_full h := by
        refine tsum_congr fun h => ?_
        dsimp only [c_full, P]; split_ifs
        · rw [mul_div_assoc]; ring
        · simp
      have hfin : (∑ h ∈ Finset.Icc (-(H_g : ℤ)) (H_g : ℤ),
            𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * ((M₁ : ℝ) / (L : ℝ))) * c_full h) -
          (∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (fun h => h ≠ 0),
            𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (L : ℝ)) *
            s1InvPhaseBfi M (r₁' * k₂_eff) (a * f' * h) *
            s1InvPhaseBfi c₁ (L * k₂_eff) ((-a) * h) *
            s1InvPhaseBfi c₂ (L * k₁_eff) ((-a) * h)) =
          ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (fun h => h ≠ 0),
            𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (L : ℝ)) *
              (crossCuspExp (((a : ℝ) * (h : ℝ)) / ((k₁ : ℝ) * (L : ℝ))) - 1) * P h := by
        have h1 : (∑ h ∈ Finset.Icc (-(H_g : ℤ)) (H_g : ℤ),
            𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * ((M₁ : ℝ) / (L : ℝ))) * c_full h) =
            ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (fun h => h ≠ 0),
              𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (L : ℝ)) *
                crossCuspExp (((a : ℝ) * (h : ℝ)) / ((k₁ : ℝ) * (L : ℝ))) * P h := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun h _ => ?_
          dsimp only [c_full]; split_ifs
          · rw [← mul_div_assoc (h : ℝ), mul_assoc]
          · simp
        rw [h1, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun h _ => by dsimp only [P]; ring
      rw [hts, ← hfin]; ring
    rw [hsplit_eq, mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · -- Part A: `|h| > H_g` truncation tail!
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα_pos]
      have hNpow_le : ((X : ℝ) ^ (ε / 200))⁻¹ ^ (N_dec - 1) ≤ (X : ℝ) ^ (-(3 : ℝ) / 2) := by
        rw [← Real.rpow_neg hXpos.le, ← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
        refine Real.rpow_le_rpow_of_exponent_le hX1 ?_
        have h1 : (400 / ε : ℝ) ≤ (N_dec - 1 : ℕ) := by
          have hge : ⌈400 / ε⌉₊ ≤ N_dec - 1 := by dsimp only [N_dec]; omega
          exact (Nat.le_ceil (400 / ε)).trans (by exact_mod_cast hge)
        have h2 : (2 : ℝ) ≤ ((N_dec - 1 : ℕ) : ℝ) * (ε / 200) := by
          have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ ε / 200 by positivity)
          have heq : 400 / ε * (ε / 200) = 2 := by field_simp [hε.ne']; ring
          linarith only [this, heq]
        linarith only [h2]
      by_cases hH0 : H_g = 0
      · -- `H_g = 0`: `(8 L_g / M₁) X^(ε/200) < 1`, so `M₁ / L > X^(ε/200)` and EVERY `h ≠ 0` term has decay!
        have hlt1 : (8 * L_g / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200) < 1 := by
          by_contra! hge1
          have : 1 ≤ H_g := Nat.le_floor hge1
          omega
        have hα_ge : (X : ℝ) ^ (ε / 200) ≤ (M₁ : ℝ) / (L : ℝ) := by
          have h1 : (X : ℝ) ^ (ε / 200) < (M₁ : ℝ) / (8 * L_g) := by
            rw [lt_div_iff₀ (by positivity)]
            have := mul_lt_mul_of_pos_right hlt1 hM₁_pos
            have heq : 8 * L_g / (M₁ : ℝ) * (X : ℝ) ^ (ε / 200) * (M₁ : ℝ) =
                (X : ℝ) ^ (ε / 200) * (8 * L_g) := by field_simp [hM₁_pos.ne']
            linarith only [this, heq]
          exact h1.le.trans (div_le_div_of_nonneg_left hM₁_pos.le hL_pos hL_le_8Lg)
        have hfin0 : ∑ h ∈ Finset.Icc (-(H_g : ℤ)) (H_g : ℤ),
            𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * ((M₁ : ℝ) / (L : ℝ))) * c_full h = 0 := by
          rw [hH0]; simp [c_full]
        rw [hfin0, sub_zero]
        have htail1 := hTrunc hα_pos (B_c := 1) zero_le_one (H := 1) le_rfl c_full hc_full_le
        -- Wait: also include `|h| = 1` terms (`h = 1` and `h = -1`) directly via `hDec`!
        have hsplit1 : (∑' h : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * ((M₁ : ℝ) / (L : ℝ))) * c_full h) =
            ((∑' h : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * ((M₁ : ℝ) / (L : ℝ))) * c_full h) -
              ∑ h ∈ Finset.Icc (-1 : ℤ) 1, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * ((M₁ : ℝ) / (L : ℝ))) * c_full h) +
            (∑ h ∈ Finset.Icc (-1 : ℤ) 1, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * ((M₁ : ℝ) / (L : ℝ))) * c_full h) := by ring
        rw [hsplit1]
        have hpm1 : ‖∑ h ∈ Finset.Icc (-1 : ℤ) 1, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * ((M₁ : ℝ) / (L : ℝ))) * c_full h‖ ≤
            2 * C_dec / ((M₁ : ℝ) / (L : ℝ)) ^ N_dec := by
          have hI : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
          rw [hI, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
          have h0c : c_full 0 = 0 := by simp [c_full]
          rw [h0c, mul_zero, zero_add]
          refine (norm_add_le _ _).trans ?_
          have hb (h : ℤ) (hab : |(h : ℝ)| = 1) :
              ‖𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * ((M₁ : ℝ) / (L : ℝ))) * c_full h‖ ≤
                C_dec / ((M₁ : ℝ) / (L : ℝ)) ^ N_dec := by
            rw [norm_mul]
            refine (mul_le_of_le_one_right (norm_nonneg _) (hc_full_le h)).trans ((hDec _).trans ?_)
            rw [abs_mul, hab, one_mul, abs_of_pos hα_pos]
            exact div_le_div_of_nonneg_left hCdec_pos.le (by positivity)
              (pow_le_pow_left₀ hα_pos.le (by linarith only []) N_dec)
          have h1 := hb (-1) (by norm_num)
          have h2 := hb 1 (by norm_num)
          exact (add_le_add h1 h2).trans_eq (by ring)
        have hpart_a : ((M₁ : ℝ) / (L : ℝ)) * (2 * C_dec / ((M₁ : ℝ) / (L : ℝ)) ^ N_dec) ≤
            2 * C_dec * (X : ℝ) ^ (-(3 : ℝ) / 2) := by
          have hpow : ((M₁ : ℝ) / (L : ℝ)) ^ N_dec = ((M₁ : ℝ) / (L : ℝ)) * ((M₁ : ℝ) / (L : ℝ)) ^ (N_dec - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ N_dec), pow_succ']
          rw [hpow, show ((M₁ : ℝ) / (L : ℝ)) * (2 * C_dec / (((M₁ : ℝ) / (L : ℝ)) * ((M₁ : ℝ) / (L : ℝ)) ^ (N_dec - 1))) =
              2 * C_dec * (((M₁ : ℝ) / (L : ℝ))⁻¹ ^ (N_dec - 1)) by
            rw [inv_pow]; field_simp [hα_pos.ne']]
          have hinv : ((M₁ : ℝ) / (L : ℝ))⁻¹ ^ (N_dec - 1) ≤ ((X : ℝ) ^ (ε / 200))⁻¹ ^ (N_dec - 1) :=
            pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hα_ge) _
          exact mul_le_mul_of_nonneg_left (hinv.trans hNpow_le) (by positivity)
        have hpart_b : ((M₁ : ℝ) / (L : ℝ)) *
            (C_tr * 1 * (((M₁ : ℝ) / (L : ℝ)) * ((1 : ℕ) : ℝ))⁻¹ ^ (N_dec - 1) * (1 / ((M₁ : ℝ) / (L : ℝ)))) ≤
            C_tr * (X : ℝ) ^ (-(3 : ℝ) / 2) := by
          simp only [mul_one, Nat.cast_one]
          rw [show ((M₁ : ℝ) / (L : ℝ)) * (C_tr * ((M₁ : ℝ) / (L : ℝ))⁻¹ ^ (N_dec - 1) * (1 / ((M₁ : ℝ) / (L : ℝ)))) =
              C_tr * ((M₁ : ℝ) / (L : ℝ))⁻¹ ^ (N_dec - 1) by field_simp [hα_pos.ne']]
          have hinv : ((M₁ : ℝ) / (L : ℝ))⁻¹ ^ (N_dec - 1) ≤ ((X : ℝ) ^ (ε / 200))⁻¹ ^ (N_dec - 1) :=
            pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hα_ge) _
          exact mul_le_mul_of_nonneg_left (hinv.trans hNpow_le) hCtr_pos.le
        have h2p : (1 : ℝ) ≤ 2 ^ (N_dec - 1) := one_le_pow₀ (by norm_num)
        calc ((M₁ : ℝ) / (L : ℝ)) * ‖_ + _‖
            ≤ ((M₁ : ℝ) / (L : ℝ)) * (C_tr * 1 * (((M₁ : ℝ) / (L : ℝ)) * ((1 : ℕ) : ℝ))⁻¹ ^ (N_dec - 1) *
                (1 / ((M₁ : ℝ) / (L : ℝ))) + 2 * C_dec / ((M₁ : ℝ) / (L : ℝ)) ^ N_dec) :=
              mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add htail1 hpm1)) hα_pos.le
          _ ≤ (C_tr + 2 * C_dec) * (X : ℝ) ^ (-(3 : ℝ) / 2) := by rw [mul_add]; linarith only [hpart_a, hpart_b]
          _ ≤ (12 * C_dec + C_tr * 2 ^ (N_dec - 1)) * (X : ℝ) ^ (-(3 : ℝ) / 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              nlinarith only [hCdec_pos, hCtr_pos, h2p]
      · -- `H_g ≥ 1`: `(M₁ / L) * H_g ≥ (1 / 2) * X^(ε/200)`!
        have hH1 : 1 ≤ H_g := Nat.one_le_iff_ne_zero.mpr hH0
        have hH_ge : (1 / 2 : ℝ) * ((8 * L_g / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200)) ≤ (H_g : ℝ) := by
          have h1 : (8 * L_g / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200) < (H_g : ℝ) + 1 := Nat.lt_floor_add_one _
          have hH1R : (1 : ℝ) ≤ (H_g : ℝ) := by exact_mod_cast hH1
          linarith only [h1, hH1R]
        have hαH : (1 / 2 : ℝ) * (X : ℝ) ^ (ε / 200) ≤ ((M₁ : ℝ) / (L : ℝ)) * (H_g : ℝ) := by
          have h1 : (1 / 2 : ℝ) * (X : ℝ) ^ (ε / 200) ≤ ((M₁ : ℝ) / (8 * L_g)) * (H_g : ℝ) := by
            have := mul_le_mul_of_nonneg_left hH_ge (show (0 : ℝ) ≤ (M₁ : ℝ) / (8 * L_g) by positivity)
            have heq : (M₁ : ℝ) / (8 * L_g) * (1 / 2 * (8 * L_g / (M₁ : ℝ) * (X : ℝ) ^ (ε / 200))) =
                1 / 2 * (X : ℝ) ^ (ε / 200) := by field_simp [hM₁_pos.ne', hLg_pos.ne']
            linarith only [this, heq]
          exact h1.trans (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left hM₁_pos.le hL_pos hL_le_8Lg) (Nat.cast_nonneg _))
        have htail := hTrunc hα_pos (B_c := 1) zero_le_one hH1 c_full hc_full_le
        have hinv_le : (((M₁ : ℝ) / (L : ℝ)) * (H_g : ℝ))⁻¹ ^ (N_dec - 1) ≤
            2 ^ (N_dec - 1) * ((X : ℝ) ^ (ε / 200))⁻¹ ^ (N_dec - 1) := by
          have h1 : (((M₁ : ℝ) / (L : ℝ)) * (H_g : ℝ))⁻¹ ≤ 2 * ((X : ℝ) ^ (ε / 200))⁻¹ :=
            (inv_anti₀ (by positivity) hαH).trans_eq (by rw [mul_inv, one_div, inv_inv])
          exact (pow_le_pow_left₀ (by positivity) h1 (N_dec - 1)).trans_eq (mul_pow _ _ _)
        calc ((M₁ : ℝ) / (L : ℝ)) * ‖_ - _‖
            ≤ ((M₁ : ℝ) / (L : ℝ)) * (C_tr * 1 * (((M₁ : ℝ) / (L : ℝ)) * (H_g : ℝ))⁻¹ ^ (N_dec - 1) *
                (1 / ((M₁ : ℝ) / (L : ℝ)))) := mul_le_mul_of_nonneg_left htail hα_pos.le
          _ = C_tr * (((M₁ : ℝ) / (L : ℝ)) * (H_g : ℝ))⁻¹ ^ (N_dec - 1) := by field_simp [hα_pos.ne']
          _ ≤ C_tr * (2 ^ (N_dec - 1) * ((X : ℝ) ^ (ε / 200))⁻¹ ^ (N_dec - 1)) :=
              mul_le_mul_of_nonneg_left hinv_le hCtr_pos.le
          _ ≤ (C_tr * 2 ^ (N_dec - 1)) * (X : ℝ) ^ (-(3 : ℝ) / 2) := by
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hNpow_le (by positivity)
          _ ≤ (12 * C_dec + C_tr * 2 ^ (N_dec - 1)) * (X : ℝ) ^ (-(3 : ℝ) / 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              linarith only [hCdec_pos]
    · -- Part B: `1 ≤ |h| ≤ H_g` flat Archimedean drop `‖e(a h / (k₁ L)) - 1‖ ≤ 2 π |a| |h| / (k₁ L)`!
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα_pos]
      have hk1_ge : (K₁ : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk1I.1
      have hterm (h : ℤ) (hh : h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (fun h => h ≠ 0)) :
          ‖𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (L : ℝ)) *
            (crossCuspExp (((a : ℝ) * (h : ℝ)) / ((k₁ : ℝ) * (L : ℝ))) - 1) * P h‖ ≤
          (2 * Real.pi * C₃ * (a.natAbs : ℝ) / ((K₁ : ℝ) * (M₁ : ℝ))) *
            ((1 + |(h : ℝ)| * ((M₁ : ℝ) / (L : ℝ))) ^ 2)⁻¹ := by
        rw [norm_mul, norm_mul]
        have hP1 := hP_le h
        have hflat : ‖crossCuspExp (((a : ℝ) * (h : ℝ)) / ((k₁ : ℝ) * (L : ℝ))) - 1‖ ≤
            2 * Real.pi * (a.natAbs : ℝ) * |(h : ℝ)| / ((K₁ : ℝ) * (L : ℝ)) := by
          refine (norm_crossCuspExp_sub_one_le _).trans ?_
          rw [abs_div, abs_mul, abs_of_pos (mul_pos (lt_of_lt_of_le hK₁_pos hk1_ge) hL_pos),
            show |(a : ℝ)| = (a.natAbs : ℝ) by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
          rw [← mul_div_assoc, ← mul_assoc]
          exact div_le_div_of_nonneg_left (by positivity) (mul_pos hK₁_pos hL_pos)
            (mul_le_mul_of_nonneg_right hk1_ge hL_pos.le)
        have hdec3 : ‖𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (L : ℝ))‖ ≤
            C₃ / (1 + |(h : ℝ)| * ((M₁ : ℝ) / (L : ℝ))) ^ 3 := by
          have habs : |(h : ℝ) * (M₁ : ℝ) / (L : ℝ)| = |(h : ℝ)| * ((M₁ : ℝ) / (L : ℝ)) := by
            rw [mul_div_assoc, abs_mul, abs_of_pos hα_pos]
          exact (hC₃ _).trans_eq (by rw [habs])
        have hrat : |(h : ℝ)| * ((M₁ : ℝ) / (L : ℝ)) / (1 + |(h : ℝ)| * ((M₁ : ℝ) / (L : ℝ))) ^ 3 ≤
            ((1 + |(h : ℝ)| * ((M₁ : ℝ) / (L : ℝ))) ^ 2)⁻¹ := by
          have hden_pos : 0 < 1 + |(h : ℝ)| * ((M₁ : ℝ) / (L : ℝ)) := by positivity
          rw [show (1 + |(h : ℝ)| * ((M₁ : ℝ) / (L : ℝ))) ^ 3 =
              (1 + |(h : ℝ)| * ((M₁ : ℝ) / (L : ℝ))) * (1 + |(h : ℝ)| * ((M₁ : ℝ) / (L : ℝ))) ^ 2 by ring,
            ← div_div, div_le_iff₀ (pow_pos hden_pos 2)]
          rw [inv_mul_cancel₀ (pow_ne_zero 2 hden_pos.ne'), div_le_one hden_pos]
          linarith only []
        calc ‖𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (L : ℝ))‖ *
                ‖crossCuspExp (((a : ℝ) * (h : ℝ)) / ((k₁ : ℝ) * (L : ℝ))) - 1‖ * ‖P h‖
            ≤ (C₃ / (1 + |(h : ℝ)| * ((M₁ : ℝ) / (L : ℝ))) ^ 3) *
                (2 * Real.pi * (a.natAbs : ℝ) * |(h : ℝ)| / ((K₁ : ℝ) * (L : ℝ))) * 1 :=
              mul_le_mul (mul_le_mul hdec3 hflat (norm_nonneg _) (by positivity)) hP1 (norm_nonneg _) (by positivity)
          _ = (2 * Real.pi * C₃ * (a.natAbs : ℝ) / ((K₁ : ℝ) * (M₁ : ℝ))) *
                (|(h : ℝ)| * ((M₁ : ℝ) / (L : ℝ)) / (1 + |(h : ℝ)| * ((M₁ : ℝ) / (L : ℝ))) ^ 3) := by
              field_simp [hK₁_pos.ne', hM₁_pos.ne', hL_pos.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left hrat (by positivity)
      obtain ⟨hsumm, hsum_le⟩ := sum_int_one_div_one_add_mul_sq_le hα_pos
      have hfin_le : (∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (fun h => h ≠ 0),
            ((1 + |(h : ℝ)| * ((M₁ : ℝ) / (L : ℝ))) ^ 2)⁻¹) ≤ 2 / ((M₁ : ℝ) / (L : ℝ)) := by
        calc _ = ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (fun h => h ≠ 0),
              (if h ≠ 0 then ((1 + |(h : ℝ)| * ((M₁ : ℝ) / (L : ℝ))) ^ 2)⁻¹ else 0) :=
              Finset.sum_congr rfl fun h hh => (ite_eq_left (Finset.mem_filter.mp hh).2).symm
          _ ≤ ∑' h : ℤ, (if h ≠ 0 then ((1 + |(h : ℝ)| * ((M₁ : ℝ) / (L : ℝ))) ^ 2)⁻¹ else 0) :=
              hsumm.sum_le_tsum _ fun _ _ => by split_ifs <;> positivity
          _ ≤ 2 / ((M₁ : ℝ) / (L : ℝ)) := hsum_le
      calc ((M₁ : ℝ) / (L : ℝ)) * ‖∑ h ∈ _, _‖
          ≤ ((M₁ : ℝ) / (L : ℝ)) * ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (fun h => h ≠ 0),
              (2 * Real.pi * C₃ * (a.natAbs : ℝ) / ((K₁ : ℝ) * (M₁ : ℝ))) *
                ((1 + |(h : ℝ)| * ((M₁ : ℝ) / (L : ℝ))) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)) hα_pos.le
        _ = ((M₁ : ℝ) / (L : ℝ)) * ((2 * Real.pi * C₃ * (a.natAbs : ℝ) / ((K₁ : ℝ) * (M₁ : ℝ))) *
              ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (fun h => h ≠ 0),
                ((1 + |(h : ℝ)| * ((M₁ : ℝ) / (L : ℝ))) ^ 2)⁻¹) := by rw [← Finset.mul_sum]
        _ ≤ ((M₁ : ℝ) / (L : ℝ)) * ((2 * Real.pi * C₃ * (a.natAbs : ℝ) / ((K₁ : ℝ) * (M₁ : ℝ))) *
              (2 / ((M₁ : ℝ) / (L : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfin_le (by positivity)) hα_pos.le
        _ = 4 * Real.pi * C₃ * (a.natAbs : ℝ) / ((K₁ : ℝ) * (M₁ : ℝ)) := by
            field_simp [hα_pos.ne', hK₁_pos.ne', hM₁_pos.ne']; ring
  -- Sum `hper_tuple` over all valid `(g, d, r₁', r₂', k₁, k₂)`!
  -- Count of `(g, r₁', r₂')` with `r₁'.Coprime r₂'` and `g*r₁', g*r₂' ∈ Rset` is `= Rset.card^2 ≤ (2 R₁)^2 = 4 R₁^2`!
  -- Count of `(k₁, k₂) ∈ Icc K₁ K₂` with `k₁ ≠ k₂` and `k₁ % (d * g) = k₂ % (d * g)` is `≤ K₂ * (2 K₁ / d) ≤ 4 K₁^2 / D₁`!
  set Err_pt : ℝ := (12 * C_dec + C_tr * 2 ^ (N_dec - 1)) * (X : ℝ) ^ (-(3 : ℝ) / 2) +
    4 * Real.pi * C₃ * (a.natAbs : ℝ) / ((K₁ : ℝ) * (M₁ : ℝ))
  have hErr_nn : 0 ≤ Err_pt := by unfold Err_pt; positivity
  refine le_trans (b := ∑ g ∈ Gset,
        let R'set := (Finset.Icc 1 (Rset.sup id)).filter fun r' => g * r' ∈ Rset
        ∑ d ∈ Dset, ∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set,
          if r₁'.Coprime r₂' then
            (((Finset.Icc K₁ K₂ ×ˢ Finset.Icc K₁ K₂).filter
              (fun p => p.1 ≠ p.2 ∧ p.1 % d = p.2 % d)).card : ℝ) * Err_pt
          else 0) ?_ ?_
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g hg => ?_)
    dsimp only [stage1S1TruncPerG]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁' hr₁' => ?_)
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₂' hr₂' => ?_)
    by_cases hcop : r₁'.Coprime r₂'
    · rw [ite_eq_left hcop, ite_eq_left hcop, ite_eq_left hcop, ← mul_sub, ← Finset.sum_sub_distrib]
      have hr₁ := (Finset.mem_filter.mp hr₁').2
      have hr₂ := (Finset.mem_filter.mp hr₂').2
      set L := d * g * r₁' * r₂'
      refine le_trans (b :=
          ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
              if k₁ ≠ k₂ ∧ k₁ % d = k₂ % d then Err_pt else 0) ?_ ?_
      · rw [show ((γr (g * r₁') * γr (g * r₂') * ((M₁ : ℝ) / (L : ℝ)) : ℝ) : ℂ) =
            ((γr (g * r₁') * γr (g * r₂') : ℝ) : ℂ) * (((M₁ : ℝ) / (L : ℝ) : ℝ) : ℂ) by push_cast; ring,
          mul_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have hγ1 : |γr (g * r₁')| * |γr (g * r₂')| ≤ 1 := by
          calc |γr (g * r₁')| * |γr (g * r₂')| ≤ 1 * 1 := mul_le_mul (hγr _) (hγr _) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        refine (mul_le_of_le_one_left (norm_nonneg _) hγ1).trans ?_
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ hk₁ => ?_)
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₂ hk₂ => ?_)
        by_cases hc : k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < C₀ ∧ k₁ % (d * g) = k₂ % (d * g) ∧
            P_k1 (k₁ / Nat.gcd k₁ k₂) ∧ Odd (k₂ / Nat.gcd k₁ k₂)
        · have hmod_d : k₁ % d = k₂ % d := by
            have := Int.natCast_modEq_iff.mpr hc.2.2.1
            exact Int.natCast_modEq_iff.mp (this.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right d g)))
          rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left ⟨hc.1, hmod_d⟩, ← mul_sub,
            mul_left_comm ((((M₁ : ℝ) / (L : ℝ)) : ℝ) : ℂ) (β k₁ * starRingEnd ℂ (β k₂)),
            norm_mul, norm_mul, RCLike.norm_conj]
          have hβ12 : ‖β k₁‖ * ‖β k₂‖ ≤ 1 := by
            have h1 := hβ1 k₁ (Finset.mem_filter.mp hk₁).1
            have h2 := hβ1 k₂ (Finset.mem_filter.mp hk₂).1
            calc ‖β k₁‖ * ‖β k₂‖ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          refine (mul_le_of_le_one_left (norm_nonneg _) hβ12).trans ?_
          exact hper_tuple g d r₁' r₂' k₁ k₂ hg hd hr₁ hr₂ (Finset.mem_filter.mp hk₁).1 hcop
        · simp [hc]; split_ifs <;> linarith only [hErr_nn]
      · have hsub :
            (∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
              ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
                if k₁ ≠ k₂ ∧ k₁ % d = k₂ % d then Err_pt else 0) ≤
            ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂, if k₁ ≠ k₂ ∧ k₁ % d = k₂ % d then Err_pt else 0 := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith only [hErr_nn])).trans ?_
          exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by split_ifs <;> linarith only [hErr_nn])
        refine hsub.trans_eq ?_
        rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    · simp [hcop]
  -- Bound the filtered `(k₁, k₂)` count by `4 * K₁^2 / D₁`, `Dset.card ≤ 2 D₁`, and `(g, r₁', r₂')` count by `4 R₁^2`!
  have hk_card (d : ℕ) (hd : d ∈ Dset) :
      (((Finset.Icc K₁ K₂ ×ˢ Finset.Icc K₁ K₂).filter (fun p => p.1 ≠ p.2 ∧ p.1 % d = p.2 % d)).card : ℝ) ≤
        4 * (K₁ : ℝ) ^ 2 / (D₁ : ℝ) := by
    have hd1 : 1 ≤ d := hD₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hd_ge : D₁ ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hd_le_K : d ≤ K₁ := by
      have h1 : (d : ℝ) ≤ (D₂ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
      have h2 := hD_hi.trans (div_le_self hK₁_pos.le (Real.one_le_rpow hX1 (by positivity)))
      exact_mod_cast h1.trans h2
    have hfib : ((Finset.Icc K₁ K₂ ×ˢ Finset.Icc K₁ K₂).filter (fun p => p.1 ≠ p.2 ∧ p.1 % d = p.2 % d)).card =
        ∑ k₁ ∈ Finset.Icc K₁ K₂, ((Finset.Icc K₁ K₂).filter (fun k₂ => k₁ ≠ k₂ ∧ k₁ % d = k₂ % d)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (t := Finset.Icc K₁ K₂) (f := Prod.fst)
        (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
      refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpF, rfl⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpP, hne, hmod⟩ := Finset.mem_filter.mp hpF
        exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hpP).2, hne, hmod⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
      · intro k₂ hk₂
        obtain ⟨hk2I, hne, hmod⟩ := Finset.mem_filter.mp hk₂
        exact ⟨(k₁, k₂), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hk₁, hk2I⟩, hne, hmod⟩, rfl⟩, rfl⟩
    have hper_k₁ (k₁ : ℕ) : ((Finset.Icc K₁ K₂).filter (fun k₂ => k₁ ≠ k₂ ∧ k₁ % d = k₂ % d)).card ≤ 2 * K₁ / d := by
      set S := (Finset.Icc K₁ K₂).filter (fun k₂ => k₁ ≠ k₂ ∧ k₁ % d = k₂ % d)
      by_cases hne : S.Nonempty
      · obtain ⟨m₀, hm₀, hmin⟩ := S.exists_min_image id hne
        have hsub : S ⊆ (Finset.range (K₁ / d + 1)).image (fun j => m₀ + j * d) := by
          intro m hm
          have hle0 : m₀ ≤ m := hmin m hm
          have hmod : m % d = m₀ % d := (Finset.mem_filter.mp hm).2.2.symm.trans (Finset.mem_filter.mp hm₀).2.2
          obtain ⟨j, hj⟩ : d ∣ m - m₀ := (Nat.modEq_iff_dvd' hle0).mp hmod.symm
          have hm_eq : m = m₀ + j * d := by rw [mul_comm] at hj; omega
          have hm_hi : m ≤ 2 * K₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2.trans hK₂
          have hm0_lo : K₁ ≤ m₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₀).1).1
          have hj_le : j ≤ K₁ / d := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by omega)
          exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le), hm_eq.symm⟩
        have h1 : S.card ≤ K₁ / d + 1 := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
        have h2 : 1 ≤ K₁ / d := Nat.div_pos hd_le_K (by omega)
        have h3 : K₁ / d + K₁ / d ≤ 2 * K₁ / d := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < d), add_mul]
          have := Nat.div_mul_le_self K₁ d; omega
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    have hcard_le : ((Finset.Icc K₁ K₂ ×ˢ Finset.Icc K₁ K₂).filter (fun p => p.1 ≠ p.2 ∧ p.1 % d = p.2 % d)).card ≤
        (2 * K₁) * (2 * K₁ / d) := by
      rw [hfib]
      calc ∑ k₁ ∈ Finset.Icc K₁ K₂, _ ≤ ∑ _k₁ ∈ Finset.Icc K₁ K₂, (2 * K₁ / d) := Finset.sum_le_sum fun k₁ _ => hper_k₁ k₁
        _ = (Finset.Icc K₁ K₂).card * (2 * K₁ / d) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (2 * K₁) * (2 * K₁ / d) := Nat.mul_le_mul_right _ (by rw [Nat.card_Icc]; omega)
    calc (((Finset.Icc K₁ K₂ ×ˢ Finset.Icc K₁ K₂).filter (fun p => p.1 ≠ p.2 ∧ p.1 % d = p.2 % d)).card : ℝ)
        ≤ ((2 * K₁ : ℕ) : ℝ) * ((2 * K₁ / d : ℕ) : ℝ) := by exact_mod_cast hcard_le
      _ ≤ (2 * (K₁ : ℝ)) * (2 * (K₁ : ℝ) / (D₁ : ℝ)) := by
          push_cast
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hcast_div : ((2 * K₁ / d : ℕ) : ℝ) ≤ (2 * (K₁ : ℝ)) / (d : ℝ) := by
            simpa [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_div_le (α := ℝ) (m := 2 * K₁) (n := d))
          exact hcast_div.trans
            (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * (K₁ : ℝ)) hD₁_pos
              (by exact_mod_cast hd_ge : (D₁ : ℝ) ≤ (d : ℝ)))
      _ = 4 * (K₁ : ℝ) ^ 2 / (D₁ : ℝ) := by ring
  have hgr_count :
      (∑ g ∈ Gset,
        let R'set := (Finset.Icc 1 (Rset.sup id)).filter fun r' => g * r' ∈ Rset
        ∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set, if r₁'.Coprime r₂' then (1 : ℝ) else 0) = (Rset.card : ℝ) ^ 2 := by
    have h1 : (Rset.card : ℝ) ^ 2 = ∑ _p ∈ Rset ×ˢ Rset, (1 : ℝ) := by
      rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, mul_one, Nat.cast_mul, sq]
    rw [h1, ← Finset.sum_fiberwise_of_maps_to (t := Gset) (g := fun p : ℕ × ℕ => Nat.gcd p.1 p.2)
      (fun p hp => by
        obtain ⟨h1, _⟩ := Finset.mem_product.mp hp
        obtain ⟨h1I, h1odd, h1cop⟩ := Finset.mem_filter.mp h1
        have h1pos : 1 ≤ p.1 := hR₁.trans (Finset.mem_Icc.mp h1I).1
        have hgdvd : Nat.gcd p.1 p.2 ∣ p.1 := Nat.gcd_dvd_left p.1 p.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left p.2 h1pos,
          (Nat.le_of_dvd h1pos hgdvd).trans (Finset.mem_Icc.mp h1I).2⟩,
          h1odd.of_dvd_nat hgdvd, h1cop.coprime_dvd_left hgdvd⟩)]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg1 : 1 ≤ g := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).1
    set R'set := (Finset.Icc 1 (Rset.sup id)).filter fun r' => g * r' ∈ Rset
    rw [← Finset.sum_product', ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun p _ => (p.1 / g, p.2 / g)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      obtain ⟨hpP, hgcd⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpP
      have h1pos : 1 ≤ p.1 := hR₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).1
      have h2pos : 1 ≤ p.2 := hR₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
      have h1mul : g * (p.1 / g) = p.1 := Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_left _ _)
      have h2mul : g * (p.2 / g) = p.2 := Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_right _ _)
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hgcd ▸ Nat.coprime_div_gcd_div_gcd (hgcd.symm ▸ hg1)⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1pos (hgcd ▸ Nat.gcd_dvd_left _ _)) hg1,
          (Nat.div_le_self p.1 g).trans (Finset.le_sup (f := id) h1)⟩, h1mul.symm ▸ h1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h2pos (hgcd ▸ Nat.gcd_dvd_right _ _)) hg1,
          (Nat.div_le_self p.2 g).trans (Finset.le_sup (f := id) h2)⟩, h2mul.symm ▸ h2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hg1' := (Finset.mem_filter.mp hp₁).2; have hg2' := (Finset.mem_filter.mp hp₂).2
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq
      dsimp only at h1 h2
      have ha1 : g * (p₁.1 / g) = p₁.1 := Nat.mul_div_cancel' (hg1' ▸ Nat.gcd_dvd_left _ _)
      have ha2 : g * (p₂.1 / g) = p₂.1 := Nat.mul_div_cancel' (hg2' ▸ Nat.gcd_dvd_left _ _)
      have hb1 : g * (p₁.2 / g) = p₁.2 := Nat.mul_div_cancel' (hg1' ▸ Nat.gcd_dvd_right _ _)
      have hb2 : g * (p₂.2 / g) = p₂.2 := Nat.mul_div_cancel' (hg2' ▸ Nat.gcd_dvd_right _ _)
      exact Prod.ext (by rw [← ha1, ← ha2, h1]) (by rw [← hb1, ← hb2, h2])
    · intro q hq
      obtain ⟨hqP, hqcop⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqP
      refine ⟨(g * q.1, g * q.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(Finset.mem_filter.mp hq1).2, (Finset.mem_filter.mp hq2).2⟩, ?_⟩,
        Prod.ext (Nat.mul_div_cancel_left q.1 hg1) (Nat.mul_div_cancel_left q.2 hg1)⟩
      dsimp only; rw [Nat.gcd_mul_left, hqcop.gcd_eq_one, mul_one]
  have hD_card : (Dset.card : ℝ) ≤ 2 * (D₁ : ℝ) := by
    have h1 : Dset.card ≤ (Finset.Icc D₁ D₂).card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Nat.card_Icc] at h1; exact_mod_cast h1.trans (by omega : D₂ + 1 - D₁ ≤ 2 * D₁)
  have hR_card : (Rset.card : ℝ) ≤ 2 * (R₁ : ℝ) := by
    have h1 : Rset.card ≤ (Finset.Icc R₁ R₂).card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Nat.card_Icc] at h1; exact_mod_cast h1.trans (by omega : R₂ + 1 - R₁ ≤ 2 * R₁)
  -- Final numeric comparison: `(32 R₁² K₁²) * Err_pt ≤ (1 / 64) * (M₁ K₁² / D₁) * X^(-ε/40)`!
  refine le_trans (b := 32 * (R₁ : ℝ) ^ 2 * (K₁ : ℝ) ^ 2 * Err_pt) ?_ ?_
  · have h1 : (∑ g ∈ Gset,
        let R'set := (Finset.Icc 1 (Rset.sup id)).filter fun r' => g * r' ∈ Rset
        ∑ d ∈ Dset, ∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set,
          if r₁'.Coprime r₂' then
            (((Finset.Icc K₁ K₂ ×ˢ Finset.Icc K₁ K₂).filter (fun p => p.1 ≠ p.2 ∧ p.1 % d = p.2 % d)).card : ℝ) * Err_pt
          else 0) ≤
        ∑ g ∈ Gset,
          let R'set := (Finset.Icc 1 (Rset.sup id)).filter fun r' => g * r' ∈ Rset
          ∑ _d ∈ Dset, ∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set,
            if r₁'.Coprime r₂' then (4 * (K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * Err_pt else 0 := by
      refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun d hd =>
        Finset.sum_le_sum fun r₁' _ => Finset.sum_le_sum fun r₂' _ => ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_right (hk_card d hd) hErr_nn
      · exact le_rfl
    refine h1.trans ?_
    have hrew : (∑ g ∈ Gset,
        let R'set := (Finset.Icc 1 (Rset.sup id)).filter fun r' => g * r' ∈ Rset
        ∑ _d ∈ Dset, ∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set,
          if r₁'.Coprime r₂' then (4 * (K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * Err_pt else 0) =
        (Dset.card : ℝ) * ((4 * (K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * Err_pt) * (Rset.card : ℝ) ^ 2 := by
      rw [← hgr_count, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₁' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₂' _ => ?_
      split_ifs <;> ring
    rw [hrew]
    calc (Dset.card : ℝ) * ((4 * (K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * Err_pt) * (Rset.card : ℝ) ^ 2
        ≤ (2 * (D₁ : ℝ)) * ((4 * (K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * Err_pt) * (2 * (R₁ : ℝ)) ^ 2 := by gcongr
      _ = 32 * (R₁ : ℝ) ^ 2 * (K₁ : ℝ) ^ 2 * Err_pt := by field_simp [hD₁_pos.ne']; ring
  -- Compare `32 * R₁² * K₁² * Err_pt` to `(1 / 64) * (M₁ K₁² / D₁) * X^(-ε/40)`!
  have hD1R1 : (D₁ : ℝ) * (R₁ : ℝ) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) := by
    have h1 : ((D₁ * R₁ : ℕ) : ℝ) ≤ ((D₂ * R₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hD hR
    have h2 := h1.trans hDR_hi; push_cast at h2; exact h2
  have hDR2 : (D₁ : ℝ) * (R₁ : ℝ) ^ 2 ≤ 4 * (X : ℝ) ^ ((8 : ℝ) / 7) := by
    have hR1_le : (R₁ : ℝ) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7) := by
      have hD1_1 : (1 : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hD₁
      have h2 := hD1R1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])) (by norm_num))
      nlinarith only [h2, hD1_1, hR₁_pos]
    have h1 := hD1R1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])) (by norm_num))
    calc (D₁ : ℝ) * (R₁ : ℝ) ^ 2 = ((D₁ : ℝ) * (R₁ : ℝ)) * (R₁ : ℝ) := by ring
      _ ≤ (2 * (X : ℝ) ^ ((4 : ℝ) / 7)) * (2 * (X : ℝ) ^ ((4 : ℝ) / 7)) :=
          mul_le_mul h1 hR1_le hR₁_pos.le (by positivity)
      _ = 4 * ((X : ℝ) ^ ((4 : ℝ) / 7) * (X : ℝ) ^ ((4 : ℝ) / 7)) := by ring
      _ = 4 * (X : ℝ) ^ ((8 : ℝ) / 7) := by rw [← Real.rpow_add hXpos]; norm_num
  have hK1_hi : (K₁ : ℝ) ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 2) := (by exact_mod_cast hK : (K₁ : ℝ) ≤ (K₂ : ℝ)).trans hK_hi
  have hM1_lo : (1 / 16 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2 - ε / 40) ≤ (M₁ : ℝ) := by
    have h1 : (X : ℝ) ^ (1 - ε / 40) / (K₁ : ℝ) ≤ (M₁ : ℝ) := by
      rw [div_le_iff₀ hK₁_pos]; exact_mod_cast hMK_lo
    calc (1 / 16 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2 - ε / 40)
        = (X : ℝ) ^ (1 - ε / 40) / (16 * (X : ℝ) ^ ((1 : ℝ) / 2)) := by
          rw [show (1 : ℝ) - ε / 40 = ((1 : ℝ) / 2 - ε / 40) + (1 : ℝ) / 2 by ring,
            Real.rpow_add hXpos]
          field_simp [show (X : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 by positivity]
      _ ≤ (X : ℝ) ^ (1 - ε / 40) / (K₁ : ℝ) := div_le_div_of_nonneg_left (by positivity) hK₁_pos hK1_hi
      _ ≤ (M₁ : ℝ) := h1
  have hM2K1_lo : (1 / 16 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 2 - ε / 20) ≤ (M₁ : ℝ) ^ 2 * (K₁ : ℝ) := by
    have hMK : (X : ℝ) ^ (1 - ε / 40) ≤ (M₁ : ℝ) * (K₁ : ℝ) := by exact_mod_cast hMK_lo
    calc (1 / 16 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 2 - ε / 20)
        = ((1 / 16 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2 - ε / 40)) * (X : ℝ) ^ (1 - ε / 40) := by
          rw [mul_assoc, ← Real.rpow_add hXpos]; congr 2; ring
      _ ≤ (M₁ : ℝ) * ((M₁ : ℝ) * (K₁ : ℝ)) := mul_le_mul hM1_lo hMK (by positivity) hM₁_pos.le
      _ = (M₁ : ℝ) ^ 2 * (K₁ : ℝ) := by ring
  have hrat1 : (D₁ : ℝ) * (R₁ : ℝ) ^ 2 / (M₁ : ℝ) * (X : ℝ) ^ (-(3 : ℝ) / 2) ≤ 64 * (X : ℝ) ^ (-(1 : ℝ) / 5) := by
    calc (D₁ : ℝ) * (R₁ : ℝ) ^ 2 / (M₁ : ℝ) * (X : ℝ) ^ (-(3 : ℝ) / 2)
        ≤ (4 * (X : ℝ) ^ ((8 : ℝ) / 7)) / ((1 / 16 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2 - ε / 40)) *
            (X : ℝ) ^ (-(3 : ℝ) / 2) := by
          gcongr
      _ = 64 * (X : ℝ) ^ ((8 : ℝ) / 7 - ((1 : ℝ) / 2 - ε / 40) + (-(3 : ℝ) / 2)) := by
          rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hXpos.le]
          have h1 : (X : ℝ) ^ ((8 : ℝ) / 7) * (X : ℝ) ^ (-((1 : ℝ) / 2 - ε / 40)) * (X : ℝ) ^ (-(3 : ℝ) / 2) =
              (X : ℝ) ^ ((8 : ℝ) / 7 - ((1 : ℝ) / 2 - ε / 40) + (-(3 : ℝ) / 2)) := by
            rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
            exact congrArg ((X : ℝ) ^ ·) (by ring)
          rw [show (4 * (X : ℝ) ^ ((8 : ℝ) / 7)) * ((1 / 16 : ℝ)⁻¹ * (X : ℝ) ^ (-((1 : ℝ) / 2 - ε / 40))) *
              (X : ℝ) ^ (-(3 : ℝ) / 2) =
              64 * ((X : ℝ) ^ ((8 : ℝ) / 7) * (X : ℝ) ^ (-((1 : ℝ) / 2 - ε / 40)) * (X : ℝ) ^ (-(3 : ℝ) / 2)) by ring, h1]
      _ ≤ 64 * (X : ℝ) ^ (-(1 : ℝ) / 5) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 ?_) (by norm_num)
          linarith only [hε_le]
  have hrat2 : (D₁ : ℝ) * (R₁ : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (K₁ : ℝ)) ≤ 64 * (X : ℝ) ^ (-(1 : ℝ) / 5) := by
    calc (D₁ : ℝ) * (R₁ : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (K₁ : ℝ))
        ≤ (4 * (X : ℝ) ^ ((8 : ℝ) / 7)) / ((1 / 16 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 2 - ε / 20)) :=
          div_le_div₀ (by positivity) hDR2 (by positivity) hM2K1_lo
      _ = 64 * (X : ℝ) ^ ((8 : ℝ) / 7 - ((3 : ℝ) / 2 - ε / 20)) := by
          rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hXpos.le]
          have h1 : (X : ℝ) ^ ((8 : ℝ) / 7) * (X : ℝ) ^ (-((3 : ℝ) / 2 - ε / 20)) =
              (X : ℝ) ^ ((8 : ℝ) / 7 - ((3 : ℝ) / 2 - ε / 20)) := by
            rw [← Real.rpow_add hXpos]
            exact congrArg ((X : ℝ) ^ ·) (by ring)
          rw [show (4 * (X : ℝ) ^ ((8 : ℝ) / 7)) * ((1 / 16 : ℝ)⁻¹ * (X : ℝ) ^ (-((3 : ℝ) / 2 - ε / 20))) =
              64 * ((X : ℝ) ^ ((8 : ℝ) / 7) * (X : ℝ) ^ (-((3 : ℝ) / 2 - ε / 20))) by ring, h1]
      _ ≤ 64 * (X : ℝ) ^ (-(1 : ℝ) / 5) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 ?_) (by norm_num)
          linarith only [hε_le]
  have hratio_tot : 32 * (R₁ : ℝ) ^ 2 * (K₁ : ℝ) ^ 2 * Err_pt =
      (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
        (32 * (12 * C_dec + C_tr * 2 ^ (N_dec - 1)) * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 / (M₁ : ℝ) * (X : ℝ) ^ (-(3 : ℝ) / 2)) +
         128 * Real.pi * C₃ * (a.natAbs : ℝ) * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (K₁ : ℝ)))) := by
    unfold Err_pt; field_simp [hD₁_pos.ne', hM₁_pos.ne', hK₁_pos.ne']; ring
  rw [hratio_tot, mul_comm (1 / 64 : ℝ) (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)),
    mul_assoc (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) (1 / 64 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ ((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ))
  have hK_bd : 32 * (12 * C_dec + C_tr * 2 ^ (N_dec - 1)) * 64 + 128 * Real.pi * C₃ * (a.natAbs : ℝ) * 64 ≤
      32 * K_err := by
    dsimp only [K_err]
    have hA : 0 ≤ 12 * C_dec + C_tr * 2 ^ (N_dec - 1) := by positivity
    have hB : 0 ≤ Real.pi * C₃ * (a.natAbs : ℝ) := by positivity
    linarith only [hA, hB]
  have hX_save : (2048 * K_err) * (X : ℝ) ^ (-(1 : ℝ) / 5) ≤ (X : ℝ) ^ (-(ε / 40)) := by
    calc (2048 * K_err) * (X : ℝ) ^ (-(1 : ℝ) / 5)
        ≤ (X : ℝ) ^ ((1 : ℝ) / 10) * (X : ℝ) ^ (-(1 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_right hX_Kerr (by positivity)
      _ = (X : ℝ) ^ (-(1 : ℝ) / 10) := by rw [← Real.rpow_add hXpos]; norm_num
      _ ≤ (X : ℝ) ^ (-(ε / 40)) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε_le])
  calc 32 * (12 * C_dec + C_tr * 2 ^ (N_dec - 1)) * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 / (M₁ : ℝ) * (X : ℝ) ^ (-(3 : ℝ) / 2)) +
        128 * Real.pi * C₃ * (a.natAbs : ℝ) * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (K₁ : ℝ)))
      ≤ 32 * (12 * C_dec + C_tr * 2 ^ (N_dec - 1)) * (64 * (X : ℝ) ^ (-(1 : ℝ) / 5)) +
          128 * Real.pi * C₃ * (a.natAbs : ℝ) * (64 * (X : ℝ) ^ (-(1 : ℝ) / 5)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hrat1 (by positivity))
          (mul_le_mul_of_nonneg_left hrat2 (by positivity))
    _ = (32 * (12 * C_dec + C_tr * 2 ^ (N_dec - 1)) * 64 + 128 * Real.pi * C₃ * (a.natAbs : ℝ) * 64) *
          (X : ℝ) ^ (-(1 : ℝ) / 5) := by ring
    _ ≤ (32 * K_err) * (X : ℝ) ^ (-(1 : ℝ) / 5) := mul_le_mul_of_nonneg_right hK_bd (by positivity)
    _ ≤ (1 / 64 : ℝ) * (X : ℝ) ^ (-(ε / 40)) := by linarith only [hX_save]

end
end Bfi47
