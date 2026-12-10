import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.PowerDecay
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.PowerPrime
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.WeightedPowerBound

noncomputable section
open Finset KcNpc Erdos12Proof
open scoped Classical
namespace KcNpcShift.Gram

private theorem round_band {y : ℝ} (hy : 2 ≤ y) :
    (y ≤ (Nat.ceil y : ℝ)) ∧ ((Nat.ceil y : ℝ) ≤ 2*y) ∧
    Nat.floor (2*y) - Nat.floor y ≤ Nat.ceil y ∧
    Nat.floor y + (Nat.floor (2*y) - Nat.floor y) ≤ 2 * Nat.ceil y := by
  have hy0 : 0 ≤ y := by linarith
  have hc := Nat.le_ceil y
  have hf := Nat.floor_le hy0
  have hg := Nat.floor_le (show 0 ≤ 2*y by positivity)
  have h1 : Nat.floor (2*y) < Nat.floor y + Nat.ceil y + 1 := by
    have ht : (Nat.floor (2*y) : ℝ) < (Nat.floor y : ℝ) + (Nat.ceil y : ℝ) + 1 := by
      linarith only [hg, hc, Nat.lt_floor_add_one y]
    exact_mod_cast ht
  have h2 : Nat.floor y ≤ Nat.ceil y := by exact_mod_cast (hf.trans hc)
  exact ⟨hc, by linarith only [hy,Nat.ceil_lt_add_one hy0], by omega, by omega⟩

private theorem level_le_argument (D N : ℕ) (hD : 1 ≤ D) (hN : 2 ≤ N)
    {y : ℝ} (hy : 2 ≤ y) (hNy : (N : ℝ) ≤ 2*y) : bandLevel D N ≤ y := by
  have hr : 1 < bandLevel D N := Real.one_lt_rpow
    (by exact_mod_cast (show 1 < N by omega)) (bandLevelExponent_pos D hD)
  have hp : bandLevel D N ^ 2 ≤ (N : ℝ) :=
    (pow_le_pow_right₀ hr.le (by decide : (2 : ℕ) ≤ 6)).trans
      (bandLevel_six_le D hD N (by omega))
  by_contra h
  have hbig : y < bandLevel D N := lt_of_not_ge h
  have hgt := mul_pos (sub_pos.mpr hbig) (show 0 < bandLevel D N + y by linarith)
  nlinarith only [hp,hNy,hy,hr,hgt,mul_nonneg (sub_nonneg.mpr hy) (by linarith : 0 ≤ y)]

/-- A single choice of constants works for all long enough real windows and all
bounded real coefficients, including the signs of the two correlations. -/
theorem power_restriction (d D : ℕ) (hd : 2 ≤ d) (hDinv : inverseExponent d ≤ D)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ K y₀ : ℝ, 0 < K ∧ 2 ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y →
      ∀ J : ℕ, 1 ≤ J → (J : ℝ) ≤ L * y ^ d →
      ∀ c : ℕ → ℝ, (∀ r ∈ Endpoints.primes y, ‖(c r : ℂ)‖ ≤ 1) →
      GridWeak (range J) (fun j : ℕ =>
        ‖∑ r ∈ Endpoints.primes y, (c r : ℂ) *
          eK (((2 * r ^ d : ℕ) : ℝ) * (j : ℝ) / (J : ℝ))‖)
        (K * (y / Real.log y)) (weight d D) := by
  have hD : 1 ≤ D := (inverseExponent_pos d).trans_le hDinv
  obtain ⟨c₀, hc₀, N₀, hN₀, hpack⟩ := primeBand_beta_package D hD
  obtain ⟨hw, _, he, ha⟩ := weight_spec d D hD
  let C' := max (1 + Real.exp 4) (weightedPowerRateConstant d)
  let A := rowCost L ((2 : ℝ) ^ D) * (2*C')
  have hglob : 1 + Real.exp 4 ≤ C' := le_max_left _ _
  have hC' : 0 < C' := lt_of_lt_of_le (by positivity) hglob
  have hcost : 0 < rowCost L ((2 : ℝ) ^ D) :=
    rowCost_pos hL (one_le_pow₀ (by norm_num))
  have hA : 0 < A := by unfold A; positivity
  refine ⟨2*A/c₀, max (max 2 L) (N₀ : ℝ), by positivity,
    (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro y hy0 J hJ hsize c hc
  obtain ⟨hyL, hbase⟩ := max_le_iff.mp hy0
  obtain ⟨hy, hLy⟩ := max_le_iff.mp hyL
  let N := Nat.ceil y
  let ℓ := Nat.floor (2*y) - Nat.floor y
  let u := Nat.floor y
  obtain ⟨hyN, hNy, hℓ, hu⟩ := round_band hy
  have hN₀' : N₀ ≤ N := by
    exact_mod_cast hbase.trans hyN
  have hN : 2 ≤ N := hN₀.trans hN₀'
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNpos : (0 : ℝ) < N := by linarith
  have hy0' : 0 ≤ y := by linarith
  have hjN : (J : ℝ) ≤ L * (N : ℝ) ^ d :=
    hsize.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0' hyN d) hL)
  let R := bandLevel D N
  let m := bandModulus (bandLower D) R
  have hR := level_le_argument D N hD hN hy hNy
  have hpackage := hpack N hN₀'
  dsimp only at hpackage
  obtain ⟨hlog, hnn, hon, _⟩ := hpackage
  have hH : 0 < sieveMass m R := (mul_pos hc₀ (Real.log_pos hNr)).trans_le hlog
  let f := fun j : ℤ => ‖betaPowerSum m R d (tone J j) u ℓ‖
  have hbd : ∀ j ∈ Icc (-(J : ℤ)) (J : ℤ), f j ≤ C' * (N : ℝ) := by
    intro j _
    exact (band_betaPowerSum_norm_le_total D hD d N ℓ u (by omega) hN hℓ hu
      (tone J j)).trans (mul_le_mul_of_nonneg_right hglob hNpos.le)
  have hrows : ∀ S : Finset ℤ, S ⊆ Icc (-(J : ℤ)) (J : ℤ) → S.Nonempty →
      S.card ≤ J → ∑ j ∈ S, f j ≤ A * (N : ℝ) * (S.card : ℝ) ^ (1 - 2*weight d D) := by
    refine rows_of_minor d D J (N : ℝ) L C' (weight d D) f hJ hNr.le hL
      (hLy.trans hyN) hjN hC'.le hw.le he ha hbd ?_
    intro j _ U hU hnone
    have hU0 : 0 < U := by linarith
    have hminor := band_betaPowerSum_good_phase d D N ℓ u (tone J j) U hd
      hDinv hN hℓ hu hU (fun q a hq huq =>
        lt_of_not_ge (fun heq => hnone ⟨q, a, hq, huq, heq⟩))
    have hrate : weightedPowerRateConstant d ≤ C' := le_max_right _ _
    exact hminor.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hrate hNpos.le) (by positivity))
  refine grid_rescale (N := (N : ℝ)) (A := A) (C := c₀) (H := sieveMass m R)
    (by linarith : 1 < y) hyN hNy hA.le hc₀ hlog ?_
  exact prime_grid m (R := R) (d := d) (J := J) (M := A * (N : ℝ)) (w := weight d D)
    hJ hy0' hR hH (by positivity) hnn hon hrows c hc

end KcNpcShift.Gram
end
