import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.SparseBilinearAnalytic

/-!
Layer 4 (Part 1b): Bilinear-difference packet bound and tuple-averaged diagonal `L²` bound
for Pascadi (2024) sparse-Fourier exceptional Maass large sieve (`Contract 2`).

Exports:
- `bilDiffCoeff`, `phaseFactor`, `bilPacketConst`
- `bilDiff_packet_bound`: pointwise bound on `‖packet ε (profile U d) (Icc 1 ⌊2*N₀⌋₊) (bilDiffCoeff ...) (point z y)‖`
- `bilDiff_diag_sum_le`: tuple-averaged diagonal `L²` bound
  `≤ 864 * Kχ² * Kw⁴ * τ² * (1 + log (2 B)) * Q_lev * B² * min 1 (N₀ / (scale * B * T₀²))`.
-/

noncomputable section

namespace PascadiTwf.Bilinear

open Finset Filter MeasureTheory Set FourierTransform Real
open scoped UpperHalfPlane ComplexConjugate BigOperators ContDiff Topology

open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open PascadiTwf.Exc
open PascadiTwf.Sparse
open PascadiTwf.Weighted
open PascadiTwf.Watt

/-! ### 1. Bilinear-difference coefficient and upper-half-plane packet bound -/

/-- Smooth bilinear-difference coefficient `b_{u, v}(n)` supported on `n ∈ [N₀ / 2, 2 N₀]`. -/
def bilDiffCoeff (χ W₁ W₂ : ℝ → ℂ) (B N₀ α β : ℝ) (scale u v n : ℕ) : ℂ :=
  χ ((n : ℝ) / N₀) *
    ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
      if scale * u * h₁ = n + scale * v * h₂ then
        W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) *
          Complex.exp (2 * ↑Real.pi * Complex.I *
            ((α * (u : ℝ) * (h₁ : ℝ) - β * (v : ℝ) * (h₂ : ℝ) : ℝ) : ℂ))
      else 0

/-- Phase inflation factor for linear phase twists `(α, β)`.
Equals `1` when `α = β = 0`, and `(1 + 7 * |η| / scale)²` when `α = β = η / N₀`. -/
def phaseFactor (B N₀ α β : ℝ) (scale T₀ : ℕ) : ℝ :=
  (1 + 7 * |α| * N₀ / (scale : ℝ)) ^ 2 * (1 + 28 * B * (T₀ : ℝ) ^ 2 * |α - β|) ^ 4

theorem one_le_phaseFactor {B N₀ α β : ℝ} {scale T₀ : ℕ}
    (hB : 0 ≤ B) (hN : 0 ≤ N₀) : 1 ≤ phaseFactor B N₀ α β scale T₀ := by
  unfold phaseFactor
  have h1 : 1 ≤ 1 + 7 * |α| * N₀ / (scale : ℝ) := by
    have : 0 ≤ 7 * |α| * N₀ / (scale : ℝ) := by positivity
    linarith
  have h2 : 1 ≤ 1 + 28 * B * (T₀ : ℝ) ^ 2 * |α - β| := by
    have : 0 ≤ 28 * B * (T₀ : ℝ) ^ 2 * |α - β| := by positivity
    linarith
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ h2)

/-- Universal analytic constant for `bilDiff_packet_bound`. -/
def bilPacketConst : ℝ := 4 * 141 * hatC2 * 49 * 26299

theorem bilPacketConst_pos : 0 < bilPacketConst := by
  have := hatC2_ge_one
  unfold bilPacketConst; positivity

/-- Collapse the `n`-sum in the packet of `bilDiffCoeff` into the unconstrained `(h₁, h₂)` sum. -/
private theorem bilDiff_packet_collapse {χ W₁ W₂ : ℝ → ℂ} {B N₀ α β U d y z : ℝ}
    {scale u v : ℕ} {ε : ℤ} (hscale : 1 ≤ scale) (hN1 : 1 ≤ N₀)
    (hχ_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ t = 0) :
    let χ_α (t : ℝ) : ℂ := χ t * Complex.exp (2 * ↑Real.pi * Complex.I * ((α * N₀ / (scale : ℝ) : ℝ) : ℂ) * (t : ℂ))
    let Φ (t : ℝ) : ℂ := χ_α t * R15Spec.profile U d (2 * Real.pi * N₀ * y * t)
    let W₂' (x : ℝ) : ℂ := W₂ x * Complex.exp (2 * ↑Real.pi * Complex.I * (((α - β) * (v : ℝ) : ℝ) : ℂ) * (x : ℂ))
    (∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
        bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v n *
          R15Spec.profile U d (2 * Real.pi * (n : ℝ) * y) *
          cuspPhase (ε * (n : ℤ)) z) =
      ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
        W₁ (h₁ : ℝ) * W₂' (h₂ : ℝ) *
          Φ (((((scale * u * h₁ : ℕ) : ℤ) - ((scale * v * h₂ : ℕ) : ℤ) : ℤ) : ℝ) / N₀) *
          cuspPhase (ε * (((scale * u * h₁ : ℕ) : ℤ) - ((scale * v * h₂ : ℕ) : ℤ))) z := by
  intro χ_α Φ W₂'
  have hNpos : 0 < N₀ := by linarith
  have hscpos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
  have hΦ_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, Φ t = 0 := fun t ht => by
    unfold Φ χ_α; rw [hχ_supp t ht, zero_mul, zero_mul]
  simp_rw [bilDiffCoeff, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₂ _ => ?_
  set m : ℤ := ((scale * u * h₁ : ℕ) : ℤ) - ((scale * v * h₂ : ℕ) : ℤ)
  by_cases hm : ∃ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊, scale * u * h₁ = n + scale * v * h₂
  · obtain ⟨n₀, hn₀_mem, hn₀_eq⟩ := hm
    have hsum_single :
        (∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
          χ ((n : ℝ) / N₀) *
            (if scale * u * h₁ = n + scale * v * h₂ then
              W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) *
                Complex.exp (2 * ↑Real.pi * Complex.I *
                  ((α * (u : ℝ) * (h₁ : ℝ) - β * (v : ℝ) * (h₂ : ℝ) : ℝ) : ℂ))
            else 0) *
            R15Spec.profile U d (2 * Real.pi * (n : ℝ) * y) *
            cuspPhase (ε * (n : ℤ)) z) =
        χ ((n₀ : ℝ) / N₀) *
          (W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) *
            Complex.exp (2 * ↑Real.pi * Complex.I *
              ((α * (u : ℝ) * (h₁ : ℝ) - β * (v : ℝ) * (h₂ : ℝ) : ℝ) : ℂ))) *
          R15Spec.profile U d (2 * Real.pi * (n₀ : ℝ) * y) *
          cuspPhase (ε * (n₀ : ℤ)) z := by
      rw [Finset.sum_eq_single n₀]
      · rw [ite_eq_left hn₀_eq]
      · intro n _ hne
        rw [ite_eq_right (by omega), mul_zero, zero_mul, zero_mul]
      · intro hnot; exact absurd hn₀_mem hnot
    rw [hsum_single]
    have hm_eq : (n₀ : ℤ) = m := by unfold m; omega
    have hm_real : (n₀ : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq
    have harg : 2 * Real.pi * N₀ * y * ((m : ℝ) / N₀) = 2 * Real.pi * (n₀ : ℝ) * y := by
      rw [← hm_real]; field_simp [hNpos.ne']
    have hexp :
        Complex.exp (2 * ↑Real.pi * Complex.I *
            ((α * (u : ℝ) * (h₁ : ℝ) - β * (v : ℝ) * (h₂ : ℝ) : ℝ) : ℂ)) =
          Complex.exp (2 * ↑Real.pi * Complex.I * (((α - β) * (v : ℝ) : ℝ) : ℂ) * (h₂ : ℂ)) *
            Complex.exp (2 * ↑Real.pi * Complex.I * ((α * N₀ / (scale : ℝ) : ℝ) : ℂ) * (((m : ℝ) / N₀ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      have hrel : (m : ℝ) = (scale : ℝ) * ((u : ℝ) * (h₁ : ℝ) - (v : ℝ) * (h₂ : ℝ)) := by
        unfold m; push_cast; ring
      have hr :
          α * (u : ℝ) * (h₁ : ℝ) - β * (v : ℝ) * (h₂ : ℝ) =
            (α - β) * (v : ℝ) * (h₂ : ℝ) + α * N₀ / (scale : ℝ) * ((m : ℝ) / N₀) := by
        rw [hrel]
        field_simp [hNpos.ne', hscpos.ne']
        ring
      have hcast := congrArg (fun r : ℝ => (2 * ↑Real.pi * Complex.I : ℂ) * (r : ℂ)) hr
      simpa [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, mul_add, mul_assoc] using hcast
    unfold Φ χ_α W₂'
    rw [harg, hexp, ← hm_real, ← hm_eq]
    simp only [Complex.ofReal_natCast]
    ring
  · have hzero_lhs :
        (∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
          χ ((n : ℝ) / N₀) *
            (if scale * u * h₁ = n + scale * v * h₂ then
              W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) *
                Complex.exp (2 * ↑Real.pi * Complex.I *
                  ((α * (u : ℝ) * (h₁ : ℝ) - β * (v : ℝ) * (h₂ : ℝ) : ℝ) : ℂ))
            else 0) *
            R15Spec.profile U d (2 * Real.pi * (n : ℝ) * y) *
            cuspPhase (ε * (n : ℤ)) z) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hne : scale * u * h₁ ≠ n + scale * v * h₂ := fun heq => hm ⟨n, hn, heq⟩
      rw [ite_eq_right hne, mul_zero, zero_mul, zero_mul]
    rw [hzero_lhs]
    have hnot_mem : (m : ℝ) / N₀ ∉ Set.Icc (1 / 2 : ℝ) 2 := by
      intro hmem
      have hm_pos : 0 < m := by
        have : (0 : ℝ) < (m : ℝ) := by
          have := (le_div_iff₀ hNpos).mp hmem.1
          linarith
        exact_mod_cast this
      have hm_le : m.toNat ≤ ⌊2 * N₀⌋₊ := by
        refine Nat.le_floor ?_
        have h1 := (div_le_iff₀ hNpos).mp hmem.2
        have hcast : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm_pos.le
        linarith
      apply hm
      refine ⟨m.toNat, Finset.mem_Icc.mpr ⟨by omega, hm_le⟩, ?_⟩
      unfold m at hm_pos ⊢
      omega
    rw [hΦ_supp _ hnot_mem, mul_zero, zero_mul]

/-- Factor the collapsed `(h₁, h₂)` sum via Fourier inversion into a single `η`-integral of
`𝓕 Φ η * S₁(ε z + η / N₀) * S₂(ε z + η / N₀)`. -/
private theorem bilDiff_fourier_factor {W₁ W₂' Φ : ℝ → ℂ} {B N₀ z : ℝ} {U' V' : ℕ} {ε : ℤ}
    (hF_int : Integrable (𝓕 Φ))
    (hF_inv : ∀ t : ℝ, Φ t = ∫ η : ℝ, Complex.exp (↑(2 * Real.pi * (η * t)) * Complex.I) * (𝓕 Φ η)) :
    (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
        W₁ (h₁ : ℝ) * W₂' (h₂ : ℝ) *
          Φ (((((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ) : ℤ) : ℝ) / N₀) *
          cuspPhase (ε * (((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ))) z) =
      ∫ η : ℝ, (𝓕 Φ η) *
        (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, W₁ (h₁ : ℝ) * cuspPhase (h₁ : ℤ) ((U' : ℝ) * ((ε : ℝ) * z + η / N₀))) *
        (∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊, W₂' (h₂ : ℝ) * cuspPhase (h₂ : ℤ) (-((V' : ℝ) * ((ε : ℝ) * z + η / N₀)))) := by
  have hterm_int (h₁ h₂ : ℕ) :
      Integrable (fun η : ℝ =>
        W₁ (h₁ : ℝ) * W₂' (h₂ : ℝ) *
          (Complex.exp (↑(2 * Real.pi * (η * (((((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ) : ℤ) : ℝ) / N₀))) *
            Complex.I) * 𝓕 Φ η) *
          cuspPhase (ε * (((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ))) z) := by
    have hc : Continuous (fun η : ℝ =>
        Complex.exp (↑(2 * Real.pi * (η * (((((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ) : ℤ) : ℝ) / N₀))) *
          Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.mul continuous_const))).mul continuous_const)
    have hmeas : AEStronglyMeasurable (fun η : ℝ =>
        W₁ (h₁ : ℝ) * W₂' (h₂ : ℝ) *
          (Complex.exp (↑(2 * Real.pi * (η * (((((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ) : ℤ) : ℝ) / N₀))) *
            Complex.I) * 𝓕 Φ η) *
          cuspPhase (ε * (((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ))) z) volume :=
      (aestronglyMeasurable_const.mul
        (hc.aestronglyMeasurable.mul hF_int.aestronglyMeasurable)).mul aestronglyMeasurable_const
    refine (hF_int.norm.const_mul (‖W₁ (h₁ : ℝ)‖ * ‖W₂' (h₂ : ℝ)‖)).mono' hmeas
      (Eventually.of_forall fun η => ?_)
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, R15.seed_phase_norm, one_mul, mul_one, le_rfl]
  have h1 :
      (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
        W₁ (h₁ : ℝ) * W₂' (h₂ : ℝ) *
          Φ (((((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ) : ℤ) : ℝ) / N₀) *
          cuspPhase (ε * (((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ))) z) =
      ∫ η : ℝ, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
        W₁ (h₁ : ℝ) * W₂' (h₂ : ℝ) *
          (Complex.exp (↑(2 * Real.pi * (η * (((((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ) : ℤ) : ℝ) / N₀))) *
            Complex.I) * 𝓕 Φ η) *
          cuspPhase (ε * (((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ))) z := by
    rw [integral_finsetSum _ fun h₁ _ => integrable_finsetSum _ fun h₂ _ => hterm_int h₁ h₂]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [integral_finsetSum _ fun h₂ _ => hterm_int h₁ h₂]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [hF_inv _, ← integral_const_mul, ← integral_mul_const]
  rw [h1]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  dsimp only
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h₂ _ => ?_
  have hph :
      Complex.exp (↑(2 * Real.pi * (η * (((((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ) : ℤ) : ℝ) / N₀))) *
          Complex.I) *
        cuspPhase (ε * (((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ))) z =
      cuspPhase (h₁ : ℤ) ((U' : ℝ) * ((ε : ℝ) * z + η / N₀)) *
        cuspPhase (h₂ : ℤ) (-((V' : ℝ) * ((ε : ℝ) * z + η / N₀))) := by
    unfold cuspPhase
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    W₁ (h₁ : ℝ) * W₂' (h₂ : ℝ) *
        (Complex.exp (↑(2 * Real.pi * (η * (((((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ) : ℤ) : ℝ) / N₀))) *
          Complex.I) * 𝓕 Φ η) *
        cuspPhase (ε * (((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ))) z
        = 𝓕 Φ η * (W₁ (h₁ : ℝ) * W₂' (h₂ : ℝ)) *
            (Complex.exp (↑(2 * Real.pi * (η * (((((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ) : ℤ) : ℝ) / N₀))) *
              Complex.I) *
              cuspPhase (ε * (((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ))) z) := by ring
    _ = 𝓕 Φ η * (W₁ (h₁ : ℝ) * W₂' (h₂ : ℝ)) *
          (cuspPhase (h₁ : ℤ) ((U' : ℝ) * ((ε : ℝ) * z + η / N₀)) *
            cuspPhase (h₂ : ℤ) (-((V' : ℝ) * ((ε : ℝ) * z + η / N₀)))) := by rw [hph]
    _ = _ := by ring

set_option maxHeartbeats 600000 in
/-- **Pointwise packet bound for `bilDiffCoeff`**:
bounds `‖R15Gram.packet ε (R15Spec.profile U d) (Icc 1 ⌊2*N₀⌋₊) (bilDiffCoeff ...) (point z y)‖`
by `√y * bilPacketConst * Kχ * Kw² * phaseFactor * (B * N₀ / (scale * T₀²))` times the finite
`(m₁, m₂)` grid sum of `gapWeight² * (max 1 (N₀ * |m₁ / (scale u) - ε z|))⁻²`. -/
theorem bilDiff_packet_bound {χ W₁ W₂ : ℝ → ℂ} {B N₀ Kχ Kw α β U d y z : ℝ}
    {T₀ scale u v : ℕ} {ε : ℤ}
    (hT₀ : 1 ≤ T₀) (hscale : 1 ≤ scale)
    (hu1 : T₀ ^ 2 ≤ u) (hu2 : u ≤ 4 * T₀ ^ 2) (hv1 : T₀ ^ 2 ≤ v) (hv2 : v ≤ 4 * T₀ ^ 2)
    (hB : 1 ≤ B) (hN1 : 1 ≤ N₀) (hN2 : N₀ ≤ 16 * (scale : ℝ) * B * (T₀ : ℝ) ^ 2)
    (hKχ : 0 ≤ Kχ) (hKw : 0 ≤ Kw) (hU : |U| ≤ 4) (hd : 0 < d) (hy : 0 < y)
    (hχ : ContDiff ℝ 2 χ)
    (hχ_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ t = 0)
    (hχ_deriv : ∀ k : ℕ, k ≤ 2 → ∀ t, ‖iteratedDeriv k χ t‖ ≤ Kχ)
    (hW₁ : ContDiff ℝ 4 W₁)
    (hW₁_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0)
    (hW₁_deriv : ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ)))
    (hW₂ : ContDiff ℝ 4 W₂)
    (hW₂_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0)
    (hW₂_deriv : ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ))) :
    ‖R15Gram.packet ε (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
        (bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v) (R15Gram.point z y)‖ ≤
      Real.sqrt y * (bilPacketConst * Kχ * Kw ^ 2 * phaseFactor B N₀ α β scale T₀ *
        (B * N₀ / ((scale : ℝ) * (T₀ : ℝ) ^ 2))) *
        ∑ m₁ ∈ mBox (scale * u) ((ε : ℝ) * z), ∑ m₂ ∈ mBox (scale * v) ((ε : ℝ) * z),
          if |(v : ℤ) * m₁ - (u : ℤ) * m₂| ≤ 4 * (T₀ : ℤ) ^ 2 then
            gapWeight B T₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 *
              (max 1 (N₀ * |((m₁ : ℝ) / ((scale * u : ℕ) : ℝ) - (ε : ℝ) * z)|))⁻¹ ^ 2
          else 0 := by
  have hBpos : 0 < B := by linarith
  have hNpos : 0 < N₀ := by linarith
  have hscpos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
  have hT0pos : (0 : ℝ) < (T₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hT₀
  set U' : ℕ := scale * u
  set V' : ℕ := scale * v
  rw [R15Gram.packet_point _ _ _ _ _ hy]
  have hfactor :
      (∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
          bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v n *
            ((Real.sqrt y : ℂ) * R15Spec.profile U d (2 * Real.pi * (n : ℝ) * y)) *
            cuspPhase (ε * (n : ℤ)) z) =
        (Real.sqrt y : ℂ) *
          ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
            bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v n *
              R15Spec.profile U d (2 * Real.pi * (n : ℝ) * y) *
              cuspPhase (ε * (n : ℤ)) z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hfactor, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg y),
    mul_assoc (Real.sqrt y)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg y)
  let χ_α (t : ℝ) : ℂ := χ t * Complex.exp (2 * ↑Real.pi * Complex.I * ((α * N₀ / (scale : ℝ) : ℝ) : ℂ) * (t : ℂ))
  let Φ (t : ℝ) : ℂ := χ_α t * R15Spec.profile U d (2 * Real.pi * N₀ * y * t)
  let W₂' (x : ℝ) : ℂ := W₂ x * Complex.exp (2 * ↑Real.pi * Complex.I * (((α - β) * (v : ℝ) : ℝ) : ℂ) * (x : ℂ))
  have hχ_deriv' : ∀ k : ℕ, k ≤ 2 → ∀ t, ‖iteratedDeriv k χ t‖ ≤ Kχ * (1 : ℝ) ^ (-(k : ℤ)) := by
    intro k hk t; simpa using hχ_deriv k hk t
  obtain ⟨hχα_sm, hχα_deriv⟩ := smooth_mul_exp_deriv_bound (M := 1) (K := Kχ)
    (γ := α * N₀ / (scale : ℝ)) (n := 2) le_rfl hKχ hχ hχ_deriv'
  have hχα_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ_α t = 0 := fun t ht => by
    unfold χ_α; rw [hχ_supp t ht, zero_mul]
  have hχα_deriv1 : ∀ k : ℕ, k ≤ 2 → ∀ t,
      ‖iteratedDeriv k χ_α t‖ ≤ (Kχ * (1 + 7 * |α| * N₀ / (scale : ℝ)) ^ 2) * (1 : ℝ) ^ (-(k : ℤ)) := by
    intro k hk t
    have h := hχα_deriv k hk t
    have habs : |α * N₀ / (scale : ℝ)| = |α| * N₀ / (scale : ℝ) := by
      rw [abs_div, abs_mul, abs_of_pos hNpos, abs_of_pos hscpos]
    refine h.trans_eq ?_
    rw [habs]; ring
  set MΦ : ℝ := 141 * hatC2 * (Kχ * (1 + 7 * |α| * N₀ / (scale : ℝ)) ^ 2)
  have hΦ_ctrl : R15.SeedCtrl 2 Φ MΦ := by
    have hctrl := smooth_scaled_product_ctrl (W := χ_α) (M := 1)
      (K := Kχ * (1 + 7 * |α| * N₀ / (scale : ℝ)) ^ 2) (U := U) (d := d) (y := N₀ * y)
      le_rfl (by positivity) hU hd (mul_pos hNpos hy) hχα_sm
      (by simpa using hχα_supp) hχα_deriv1
    have hfn : (fun u : ℝ => χ_α (1 * u) * R15Spec.profile U d (2 * Real.pi * 1 * (N₀ * y) * u)) = Φ := by
      funext u; unfold Φ; congr 1
      · simp
      · congr 1; ring
    rwa [hfn] at hctrl
  have hΦ_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, Φ t = 0 := fun t ht => by
    unfold Φ; rw [hχα_supp t ht, zero_mul]
  have hMΦ_nn : 0 ≤ MΦ := hΦ_ctrl.nonneg
  obtain ⟨hF_int, hF_inv⟩ := fourier_inv_c2 hΦ_ctrl.nonneg hΦ_ctrl.smooth hΦ_supp hΦ_ctrl.bound
  obtain ⟨hW₂'_sm, hW₂'_deriv0⟩ := smooth_mul_exp_deriv_bound (M := B) (K := Kw)
    (γ := (α - β) * (v : ℝ)) (n := 4) hB hKw hW₂ hW₂_deriv
  have hW₂'_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₂' x = 0 := fun x hx => by
    unfold W₂'; rw [hW₂_supp x hx, zero_mul]
  set Kw₂ : ℝ := Kw * (1 + 28 * B * (T₀ : ℝ) ^ 2 * |α - β|) ^ 4
  have hKw₂_nn : 0 ≤ Kw₂ := by unfold Kw₂; positivity
  have hW₂'_deriv : ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₂' x‖ ≤ Kw₂ * B ^ (-(k : ℤ)) := by
    intro k hk x
    refine (hW₂'_deriv0 k hk x).trans ?_
    have hvR : (v : ℝ) ≤ 4 * (T₀ : ℝ) ^ 2 := by exact_mod_cast hv2
    have h1 : 1 + 7 * B * |(α - β) * (v : ℝ)| ≤ 1 + 28 * B * (T₀ : ℝ) ^ 2 * |α - β| := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (v : ℝ) from Nat.cast_nonneg v)]
      have : 7 * B * (|α - β| * (v : ℝ)) ≤ 7 * B * (|α - β| * (4 * (T₀ : ℝ) ^ 2)) := by gcongr
      linarith
    have hpow : (1 + 7 * B * |(α - β) * (v : ℝ)|) ^ 4 ≤
        (1 + 28 * B * (T₀ : ℝ) ^ 2 * |α - β|) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h1 4
    unfold Kw₂; gcongr
  rw [bilDiff_packet_collapse (W₁ := W₁) (W₂ := W₂) (B := B) (α := α) (β := β) (U := U) (d := d)
    (y := y) (z := z) (u := u) (v := v) (ε := ε) hscale hN1 hχ_supp]
  change ‖∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
      W₁ (h₁ : ℝ) * W₂' (h₂ : ℝ) *
        Φ (((((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ) : ℤ) : ℝ) / N₀) *
        cuspPhase (ε * (((U' * h₁ : ℕ) : ℤ) - ((V' * h₂ : ℕ) : ℤ))) z‖ ≤ _
  rw [bilDiff_fourier_factor (U' := U') (V' := V') (z := z) (ε := ε) hF_int hF_inv]
  let S₁ (ξ : ℝ) : ℂ := ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, W₁ (h₁ : ℝ) * cuspPhase (h₁ : ℤ) ((U' : ℝ) * ξ)
  let S₂ (ξ : ℝ) : ℂ := ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊, W₂' (h₂ : ℝ) * cuspPhase (h₂ : ℤ) (-((V' : ℝ) * ξ))
  have hpeak_neg (D θ : ℝ) : R15.peak D (-θ) = R15.peak D θ := by
    have hdist : |-θ - (round (-θ) : ℝ)| = |θ - (round θ : ℝ)| := by
      apply le_antisymm
      · calc
          |-θ - (round (-θ) : ℝ)| ≤ |-θ - (-(round θ) : ℤ)| := round_le (-θ) (-(round θ))
          _ = |-(θ - (round θ : ℝ))| := by push_cast; ring_nf
          _ = |θ - (round θ : ℝ)| := abs_neg _
      · calc
          |θ - (round θ : ℝ)| ≤ |θ - (-(round (-θ)) : ℤ)| := round_le θ (-(round (-θ)))
          _ = |-(-θ - (round (-θ) : ℝ))| := by push_cast; ring_nf
          _ = |-θ - (round (-θ) : ℝ)| := abs_neg _
    simp only [R15.peak, hdist]
  have hS1_cont : Continuous S₁ := by
    unfold S₁
    have hfn : (fun ξ : ℝ => ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, W₁ (h₁ : ℝ) * cuspPhase (h₁ : ℤ) ((U' : ℝ) * ξ)) =
        ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, (fun ξ : ℝ => W₁ (h₁ : ℝ) * cuspPhase (h₁ : ℤ) ((U' : ℝ) * ξ)) := by
      funext ξ; simp
    rw [hfn]
    refine Finset.sum_induction _ Continuous (fun _ _ ha hb => ha.add hb) continuous_const fun h₁ _ => ?_
    exact continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))
  have hS2_cont : Continuous S₂ := by
    unfold S₂
    have hfn : (fun ξ : ℝ => ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊, W₂' (h₂ : ℝ) * cuspPhase (h₂ : ℤ) (-((V' : ℝ) * ξ))) =
        ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊, (fun ξ : ℝ => W₂' (h₂ : ℝ) * cuspPhase (h₂ : ℤ) (-((V' : ℝ) * ξ))) := by
      funext ξ; simp
    rw [hfn]
    refine Finset.sum_induction _ Continuous (fun _ _ ha hb => ha.add hb) continuous_const fun h₂ _ => ?_
    exact continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id).neg)))
  have hint_norm :
      Integrable (fun η : ℝ => ‖𝓕 Φ η * S₁ ((ε : ℝ) * z + η / N₀) * S₂ ((ε : ℝ) * z + η / N₀)‖) := by
    have hbd (η : ℝ) :
        ‖𝓕 Φ η * S₁ ((ε : ℝ) * z + η / N₀) * S₂ ((ε : ℝ) * z + η / N₀)‖ ≤
          (49 * Kw * Kw₂ * B ^ 2) * ‖𝓕 Φ η‖ := by
      rw [norm_mul, norm_mul]
      have h1 := (smooth_exp_sum_peak4 hB hKw hW₁ hW₁_supp hW₁_deriv ((U' : ℝ) * ((ε : ℝ) * z + η / N₀))).trans
        (mul_le_of_le_one_right (by positivity)
          ((pow_le_pow_left₀ (R15.peak_pos _ _).le (R15.peak_le_one _ _) 4).trans_eq (one_pow 4)))
      have h2 := (smooth_exp_sum_peak4 hB hKw₂_nn hW₂'_sm hW₂'_supp hW₂'_deriv
        (-((V' : ℝ) * ((ε : ℝ) * z + η / N₀)))).trans
        (mul_le_of_le_one_right (by positivity)
          ((pow_le_pow_left₀ (R15.peak_pos _ _).le (R15.peak_le_one _ _) 4).trans_eq (one_pow 4)))
      have hprod := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      calc
        ‖𝓕 Φ η‖ * ‖S₁ ((ε : ℝ) * z + η / N₀)‖ * ‖S₂ ((ε : ℝ) * z + η / N₀)‖
            = ‖𝓕 Φ η‖ * (‖S₁ ((ε : ℝ) * z + η / N₀)‖ * ‖S₂ ((ε : ℝ) * z + η / N₀)‖) := by ring
        _ ≤ ‖𝓕 Φ η‖ * (7 * Kw * B * (7 * Kw₂ * B)) :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
        _ = (49 * Kw * Kw₂ * B ^ 2) * ‖𝓕 Φ η‖ := by ring
    refine (hF_int.norm.const_mul (49 * Kw * Kw₂ * B ^ 2)).mono'
      (((hF_int.aestronglyMeasurable.mul
          ((hS1_cont.comp (continuous_const.add (continuous_id.div_const N₀))).aestronglyMeasurable)).mul
          ((hS2_cont.comp (continuous_const.add (continuous_id.div_const N₀))).aestronglyMeasurable)).norm)
      (Eventually.of_forall fun η => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbd η)
  have hmaj_int :
      Integrable (fun η : ℝ =>
        (4 * MΦ * 49 * Kw * Kw₂ * B ^ 2) *
          ((1 + η ^ 2)⁻¹ * R15.peak B ((U' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4 *
            R15.peak B ((V' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4)) := by
    have hcont : Continuous (fun η : ℝ =>
        (4 * MΦ * 49 * Kw * Kw₂ * B ^ 2) *
          ((1 + η ^ 2)⁻¹ * R15.peak B ((U' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4 *
            R15.peak B ((V' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4)) := by
      refine continuous_const.mul ((((continuous_const.add (continuous_id.pow 2)).inv₀
        (fun _ => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)))).mul ?_).mul ?_)
      · exact ((continuous_peak B).comp (continuous_const.mul
          (continuous_const.add (continuous_id.div_const N₀)))).pow 4
      · exact ((continuous_peak B).comp (continuous_const.mul
          (continuous_const.add (continuous_id.div_const N₀)))).pow 4
    refine (integrable_inv_one_add_sq.const_mul (4 * MΦ * 49 * Kw * Kw₂ * B ^ 2)).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun η => ?_)
    rw [Real.norm_of_nonneg (by have := hΦ_ctrl.nonneg; positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by have := hΦ_ctrl.nonneg; positivity)
    have hp1 : R15.peak B ((U' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4 ≤ 1 :=
      (pow_le_pow_left₀ (R15.peak_pos _ _).le (R15.peak_le_one _ _) 4).trans_eq (one_pow 4)
    have hp2 : R15.peak B ((V' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4 ≤ 1 :=
      (pow_le_pow_left₀ (R15.peak_pos _ _).le (R15.peak_le_one _ _) 4).trans_eq (one_pow 4)
    calc
      (1 + η ^ 2)⁻¹ * R15.peak B ((U' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4 *
          R15.peak B ((V' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4
          ≤ (1 + η ^ 2)⁻¹ * 1 * 1 := by gcongr
      _ = (1 + η ^ 2)⁻¹ := by ring
  have hstep1 :
      ‖∫ η : ℝ, 𝓕 Φ η * S₁ ((ε : ℝ) * z + η / N₀) * S₂ ((ε : ℝ) * z + η / N₀)‖ ≤
        (4 * MΦ * 49 * Kw * Kw₂ * B ^ 2) *
          ∫ η : ℝ, (1 + η ^ 2)⁻¹ *
            R15.peak B ((U' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4 *
            R15.peak B ((V' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4 := by
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono hint_norm hmaj_int fun η => ?_)
    rw [norm_mul, norm_mul]
    have hF_bd := fourier_c2_decay hΦ_ctrl.nonneg hΦ_ctrl.smooth hΦ_supp hΦ_ctrl.bound η
    have hS1_bd := smooth_exp_sum_peak4 hB hKw hW₁ hW₁_supp hW₁_deriv ((U' : ℝ) * ((ε : ℝ) * z + η / N₀))
    have hS2_bd := smooth_exp_sum_peak4 hB hKw₂_nn hW₂'_sm hW₂'_supp hW₂'_deriv
      (-((V' : ℝ) * ((ε : ℝ) * z + η / N₀)))
    rw [hpeak_neg] at hS2_bd
    have hprod :
        ‖𝓕 Φ η‖ * ‖S₁ ((ε : ℝ) * z + η / N₀)‖ * ‖S₂ ((ε : ℝ) * z + η / N₀)‖ ≤
          (4 * MΦ / (1 + η ^ 2)) *
            (7 * Kw * B * R15.peak B ((U' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4) *
            (7 * Kw₂ * B * R15.peak B ((V' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4) := by
      gcongr
    exact hprod.trans_eq (by ring)
  have hchg :
      (∫ η : ℝ, (1 + η ^ 2)⁻¹ *
          R15.peak B ((U' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4 *
          R15.peak B ((V' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4) =
        N₀ * ∫ ξ : ℝ, (1 + (N₀ * (ξ - (ε : ℝ) * z)) ^ 2)⁻¹ *
          R15.peak B ((U' : ℝ) * ξ) ^ 4 * R15.peak B ((V' : ℝ) * ξ) ^ 4 := by
    have h1 := Measure.integral_comp_mul_left
      (fun u : ℝ => (1 + (N₀ * u) ^ 2)⁻¹ *
        R15.peak B ((U' : ℝ) * ((ε : ℝ) * z + u)) ^ 4 *
        R15.peak B ((V' : ℝ) * ((ε : ℝ) * z + u)) ^ 4) N₀⁻¹
    rw [inv_inv, abs_of_pos hNpos, smul_eq_mul] at h1
    have hsimp :
        (fun η : ℝ => (1 + (N₀ * (N₀⁻¹ * η)) ^ 2)⁻¹ *
            R15.peak B ((U' : ℝ) * ((ε : ℝ) * z + N₀⁻¹ * η)) ^ 4 *
            R15.peak B ((V' : ℝ) * ((ε : ℝ) * z + N₀⁻¹ * η)) ^ 4) =
        (fun η : ℝ => (1 + η ^ 2)⁻¹ *
            R15.peak B ((U' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4 *
            R15.peak B ((V' : ℝ) * ((ε : ℝ) * z + η / N₀)) ^ 4) := by
      funext η
      rw [mul_inv_cancel_left₀ hNpos.ne', show N₀⁻¹ * η = η / N₀ by ring]
    rw [hsimp] at h1
    rw [h1]
    congr 1
    have h2 := integral_add_left_eq_self (μ := volume)
      (fun ξ : ℝ => (1 + (N₀ * (ξ - (ε : ℝ) * z)) ^ 2)⁻¹ *
        R15.peak B ((U' : ℝ) * ξ) ^ 4 * R15.peak B ((V' : ℝ) * ξ) ^ 4) ((ε : ℝ) * z)
    simpa [add_sub_cancel_left] using h2
  refine hstep1.trans ?_
  rw [hchg]
  have hgrid := lorentz_peak4_integral_le (t₀ := (ε : ℝ) * z) hT₀ hscale hu1 hu2 hv1 hv2 hB hN1 hN2
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrid hNpos.le) (by positivity)).trans_eq ?_
  unfold bilPacketConst MΦ Kw₂ phaseFactor U' V'
  field_simp [hBpos.ne', hscpos.ne', hT0pos.ne']

/-! ### 2. Tuple-averaged diagonal `L²` bound -/

private theorem card_cong_Icc_le_nine {B : ℝ} {T₀ v : ℕ}
    (hT₀ : 1 ≤ T₀) (hv : T₀ ^ 2 ≤ v) (hB : B ≤ 4 * (T₀ : ℝ) ^ 2) (h₀ : ℕ) :
    (((Finset.Icc 1 ⌊2 * B⌋₊).filter (fun h => h ≡ h₀ [MOD v])).card : ℕ) ≤ 9 := by
  have hvpos : 0 < v := lt_of_lt_of_le (Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hT₀)) hv
  have h2B : ⌊2 * B⌋₊ ≤ 8 * v := by
    have h1 : 2 * B ≤ ((8 * v : ℕ) : ℝ) := by
      have hvR : (T₀ : ℝ) ^ 2 ≤ (v : ℝ) := by exact_mod_cast hv
      push_cast; linarith
    exact Nat.floor_le_of_le h1
  let F := (Finset.Icc 1 ⌊2 * B⌋₊).filter (fun h => h ≡ h₀ [MOD v])
  have hinj : Set.InjOn (fun h : ℕ => h / v) (F : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have hma : a % v = h₀ % v := (Finset.mem_filter.mp ha).2
    have hmb : b % v = h₀ % v := (Finset.mem_filter.mp hb).2
    have ha_eq : a / v * v + a % v = a := Nat.div_add_mod' a v
    have hb_eq : b / v * v + b % v = b := Nat.div_add_mod' b v
    rw [← ha_eq, ← hb_eq, hab, hma, hmb]
  have hsub : F.image (fun h : ℕ => h / v) ⊆ Finset.range 9 := by
    intro q hq
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hq
    have hle : h ≤ 8 * v := (Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).2.trans h2B
    have hqle : h / v ≤ 8 := (Nat.div_le_iff_le_mul_add_pred hvpos).mpr (by omega)
    exact Finset.mem_range.mpr (by omega)
  calc
    F.card = (F.image (fun h : ℕ => h / v)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range 9).card := Finset.card_le_card hsub
    _ = 9 := Finset.card_range 9

private theorem card_v_dvd_le {T₀ m h₁ h₂ : ℕ} {B : ℝ}
    (hT₀ : 1 ≤ T₀) (hB1 : 1 ≤ B) (hB2 : B ≤ 4 * (T₀ : ℝ) ^ 2)
    (hh₁_lo : B / 2 ≤ (h₁ : ℝ)) :
    (((Finset.Icc (T₀ ^ 2) (4 * T₀ ^ 2)).filter (fun v => h₁ ∣ m + v * h₂)).card : ℝ) ≤
      12 * ((T₀ : ℝ) ^ 2 / B) * (Nat.gcd h₁ h₂ : ℝ) := by
  have hBpos : 0 < B := by linarith
  have hh₁_pos : 0 < h₁ := by
    have : (0 : ℝ) < (h₁ : ℝ) := by linarith
    exact_mod_cast this
  set g : ℕ := Nat.gcd h₁ h₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left h₂ hh₁_pos
  set h₁' : ℕ := h₁ / g
  set h₂' : ℕ := h₂ / g
  have hh₁'_pos : 0 < h₁' := Nat.div_pos (Nat.le_of_dvd hh₁_pos (Nat.gcd_dvd_left h₁ h₂)) hg_pos
  have hcop : h₁'.Coprime h₂' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hh₁_eq : h₁' * g = h₁ := Nat.div_mul_cancel (Nat.gcd_dvd_left h₁ h₂)
  have hh₂_eq : h₂' * g = h₂ := Nat.div_mul_cancel (Nat.gcd_dvd_right h₁ h₂)
  let V := (Finset.Icc (T₀ ^ 2) (4 * T₀ ^ 2)).filter (fun v => h₁ ∣ m + v * h₂)
  change (V.card : ℝ) ≤ _
  rcases V.eq_empty_or_nonempty with hempty | ⟨v₀, hv₀⟩
  · rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
  have hmod (v : ℕ) (hv : v ∈ V) : v ≡ v₀ [MOD h₁'] := by
    have hd1 : h₁ ∣ m + v * h₂ := (Finset.mem_filter.mp hv).2
    have hd0 : h₁ ∣ m + v₀ * h₂ := (Finset.mem_filter.mp hv₀).2
    have hdZ : (h₁ : ℤ) ∣ ((v₀ : ℤ) - (v : ℤ)) * (h₂ : ℤ) := by
      have h1 : (h₁ : ℤ) ∣ (m : ℤ) + (v : ℤ) * (h₂ : ℤ) := by exact_mod_cast hd1
      have h0 : (h₁ : ℤ) ∣ (m : ℤ) + (v₀ : ℤ) * (h₂ : ℤ) := by exact_mod_cast hd0
      have hsub := dvd_sub h0 h1
      convert hsub using 1; ring
    have hdZ' : (h₁' : ℤ) ∣ ((v₀ : ℤ) - (v : ℤ)) * (h₂' : ℤ) := by
      rw [← hh₁_eq, ← hh₂_eq] at hdZ
      push_cast at hdZ
      have hgZ : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
      obtain ⟨k, hk⟩ := hdZ
      refine ⟨k, ?_⟩
      have : (g : ℤ) * (((v₀ : ℤ) - (v : ℤ)) * (h₂' : ℤ)) = (g : ℤ) * ((h₁' : ℤ) * k) := by
        linarith
      exact mul_left_cancel₀ hgZ this
    have hd_diff : (h₁' : ℤ) ∣ (v₀ : ℤ) - (v : ℤ) :=
      hcop.isCoprime.dvd_of_dvd_mul_right hdZ'
    exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hd_diff)
  have hinj : Set.InjOn (fun v : ℕ => v / h₁') (V : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have hma : a % h₁' = v₀ % h₁' := hmod a ha
    have hmb : b % h₁' = v₀ % h₁' := hmod b hb
    have ha_eq : a / h₁' * h₁' + a % h₁' = a := Nat.div_add_mod' a h₁'
    have hb_eq : b / h₁' * h₁' + b % h₁' = b := Nat.div_add_mod' b h₁'
    rw [← ha_eq, ← hb_eq, hab, hma, hmb]
  have hsub : V.image (fun v : ℕ => v / h₁') ⊆ Finset.range (4 * T₀ ^ 2 / h₁' + 1) := by
    intro q hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    have hle : v ≤ 4 * T₀ ^ 2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle))
  have hcard : V.card ≤ 4 * T₀ ^ 2 / h₁' + 1 := by
    calc
      V.card = (V.image (fun v : ℕ => v / h₁')).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (4 * T₀ ^ 2 / h₁' + 1)).card := Finset.card_le_card hsub
      _ = 4 * T₀ ^ 2 / h₁' + 1 := Finset.card_range _
  have hcardR : (V.card : ℝ) ≤ 4 * (T₀ : ℝ) ^ 2 / (h₁' : ℝ) + 1 := by
    have hc : (V.card : ℝ) ≤ ((4 * T₀ ^ 2 / h₁' : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    have hdiv : ((4 * T₀ ^ 2 / h₁' : ℕ) : ℝ) ≤ 4 * (T₀ : ℝ) ^ 2 / (h₁' : ℝ) := by
      have := Nat.cast_div_le (m := 4 * T₀ ^ 2) (n := h₁') (α := ℝ)
      simpa using this
    linarith
  have hh₁'_ge : B / (2 * (g : ℝ)) ≤ (h₁' : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have heq : (h₁' : ℝ) * (g : ℝ) = (h₁ : ℝ) := by exact_mod_cast hh₁_eq
    linarith
  have hterm1 : 4 * (T₀ : ℝ) ^ 2 / (h₁' : ℝ) ≤ 8 * ((T₀ : ℝ) ^ 2 / B) * (g : ℝ) := by
    have h1 : 4 * (T₀ : ℝ) ^ 2 / (h₁' : ℝ) ≤ 4 * (T₀ : ℝ) ^ 2 / (B / (2 * (g : ℝ))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hh₁'_ge
    refine h1.trans_eq ?_
    field_simp [hBpos.ne', (show (g : ℝ) ≠ 0 by exact_mod_cast hg_pos.ne')]
    ring
  have hterm2 : (1 : ℝ) ≤ 4 * ((T₀ : ℝ) ^ 2 / B) * (g : ℝ) := by
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    have hTB : (1 : ℝ) ≤ 4 * (T₀ : ℝ) ^ 2 / B := (one_le_div hBpos).mpr hB2
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (4 * (T₀ : ℝ) ^ 2 / B) * (g : ℝ) := mul_le_mul hTB hg1 (by norm_num) (by positivity)
      _ = 4 * ((T₀ : ℝ) ^ 2 / B) * (g : ℝ) := by ring
  linarith

private theorem sum_gcd_Icc_le (M : ℕ) (hM : 1 ≤ M) :
    (∑ h₁ ∈ Finset.Icc 1 M, ∑ h₂ ∈ Finset.Icc 1 M, (Nat.gcd h₁ h₂ : ℝ)) ≤
      (M : ℝ) ^ 2 * (1 + Real.log (M : ℝ)) := by
  have hle :
      (∑ h₁ ∈ Finset.Icc 1 M, ∑ h₂ ∈ Finset.Icc 1 M, (Nat.gcd h₁ h₂ : ℝ)) ≤
        ∑ g ∈ Finset.Icc 1 M, (g : ℝ) *
          (((Finset.Icc 1 M).filter (fun h => g ∣ h)).card : ℝ) ^ 2 := by
    have hpt (h₁ h₂ : ℕ) (hh₁ : h₁ ∈ Finset.Icc 1 M) (hh₂ : h₂ ∈ Finset.Icc 1 M) :
        (Nat.gcd h₁ h₂ : ℝ) ≤
          ∑ g ∈ Finset.Icc 1 M, if g ∣ h₁ ∧ g ∣ h₂ then (g : ℝ) else 0 := by
      have hg_pos : 0 < Nat.gcd h₁ h₂ := Nat.gcd_pos_of_pos_left h₂ (Finset.mem_Icc.mp hh₁).1
      have hg_le : Nat.gcd h₁ h₂ ≤ M :=
        (Nat.le_of_dvd (Finset.mem_Icc.mp hh₁).1 (Nat.gcd_dvd_left h₁ h₂)).trans
          (Finset.mem_Icc.mp hh₁).2
      have hmem : Nat.gcd h₁ h₂ ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hg_pos, hg_le⟩
      have h1 := Finset.single_le_sum (f := fun g : ℕ => if g ∣ h₁ ∧ g ∣ h₂ then (g : ℝ) else 0)
        (fun g _ => by split_ifs <;> positivity) hmem
      rwa [ite_eq_left ⟨Nat.gcd_dvd_left h₁ h₂, Nat.gcd_dvd_right h₁ h₂⟩] at h1
    refine (Finset.sum_le_sum fun h₁ hh₁ => Finset.sum_le_sum fun h₂ hh₂ => hpt h₁ h₂ hh₁ hh₂).trans_eq ?_
    have hswap (g : ℕ) :
        (∑ h₁ ∈ Finset.Icc 1 M, ∑ h₂ ∈ Finset.Icc 1 M, if g ∣ h₁ ∧ g ∣ h₂ then (g : ℝ) else 0) =
          (g : ℝ) * (((Finset.Icc 1 M).filter (fun h => g ∣ h)).card : ℝ) ^ 2 := by
      have h1 :
          (∑ h₁ ∈ Finset.Icc 1 M, ∑ h₂ ∈ Finset.Icc 1 M, if g ∣ h₁ ∧ g ∣ h₂ then (g : ℝ) else 0) =
            ∑ h₁ ∈ Finset.Icc 1 M,
              (if g ∣ h₁ then (g : ℝ) * (((Finset.Icc 1 M).filter (fun h => g ∣ h)).card : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        by_cases h : g ∣ h₁
        · simp [h, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_comm]
        · simp [h]
      rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      ring
    calc
      (∑ h₁ ∈ Finset.Icc 1 M, ∑ h₂ ∈ Finset.Icc 1 M,
          ∑ g ∈ Finset.Icc 1 M, if g ∣ h₁ ∧ g ∣ h₂ then (g : ℝ) else 0)
          = ∑ h₁ ∈ Finset.Icc 1 M, ∑ g ∈ Finset.Icc 1 M, ∑ h₂ ∈ Finset.Icc 1 M,
              if g ∣ h₁ ∧ g ∣ h₂ then (g : ℝ) else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ g ∈ Finset.Icc 1 M, ∑ h₁ ∈ Finset.Icc 1 M, ∑ h₂ ∈ Finset.Icc 1 M,
              if g ∣ h₁ ∧ g ∣ h₂ then (g : ℝ) else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun g _ => hswap g
  refine hle.trans ?_
  have hmult (g : ℕ) (hg : g ∈ Finset.Icc 1 M) :
      (((Finset.Icc 1 M).filter (fun h => g ∣ h)).card : ℝ) ≤ (M : ℝ) / (g : ℝ) := by
    have hg_pos : 0 < g := (Finset.mem_Icc.mp hg).1
    have hsub : ((Finset.Icc 1 M).filter (fun h => g ∣ h)).image (fun h => h / g) ⊆
        Finset.Icc 1 (M / g) := by
      intro q hq
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hq
      have hf := Finset.mem_filter.mp hh
      have hi := Finset.mem_Icc.mp hf.1
      have hq1 : 1 ≤ h / g := Nat.div_pos (Nat.le_of_dvd hi.1 hf.2) hg_pos
      exact Finset.mem_Icc.mpr ⟨hq1, Nat.div_le_div_right hi.2⟩
    have hinj : Set.InjOn (fun h => h / g) (((Finset.Icc 1 M).filter (fun h => g ∣ h)) : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      have hda := (Finset.mem_filter.mp ha).2
      have hdb := (Finset.mem_filter.mp hb).2
      rw [← Nat.div_mul_cancel hda, ← Nat.div_mul_cancel hdb, hab]
    have hc : ((Finset.Icc 1 M).filter (fun h => g ∣ h)).card ≤ M / g := by
      calc
        _ = (((Finset.Icc 1 M).filter (fun h => g ∣ h)).image (fun h => h / g)).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 (M / g)).card := Finset.card_le_card hsub
        _ = M / g := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel (M / g) 1
    exact (Nat.cast_le.mpr hc).trans (Nat.cast_div_le (m := M) (n := g))
  have hsum2 :
      (∑ g ∈ Finset.Icc 1 M, (g : ℝ) * (((Finset.Icc 1 M).filter (fun h => g ∣ h)).card : ℝ) ^ 2) ≤
        (M : ℝ) ^ 2 * ∑ g ∈ Finset.Icc 1 M, ((g : ℝ))⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun g hg => ?_
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hg).1
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) (hmult g hg) 2
    calc
      (g : ℝ) * (((Finset.Icc 1 M).filter (fun h => g ∣ h)).card : ℝ) ^ 2
          ≤ (g : ℝ) * ((M : ℝ) / (g : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hsq hg_pos.le
      _ = (M : ℝ) ^ 2 * ((g : ℝ))⁻¹ := by field_simp [hg_pos.ne']
  refine hsum2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have hharm := harmonic_sum_le M
  rwa [max_eq_right (show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM)] at hharm

set_option maxHeartbeats 600000 in
/-- **Tuple-averaged diagonal `L²` bound for `bilDiffCoeff`**:
for `Tuples ⊆ [T₀, 2 T₀]⁴` with `u = t₁' t₂'`, `v = t₁ t₂` coprime,
```
  ∑ τ ∈ Tuples, coeffSq (Icc 1 ⌊2*N₀⌋₊) (bilDiffCoeff ... (u τ) (v τ))
    ≤ 864 * Kχ² * Kw⁴ * τ_div² * (1 + log (2 B)) * Q_lev * B² * min 1 (N₀ / (scale * B * T₀²)).
```
-/
theorem bilDiff_diag_sum_le {χ W₁ W₂ : ℝ → ℂ} {B N₀ Kχ Kw α β : ℝ}
    {T₀ scale τ_div : ℕ}
    (hT₀ : 1 ≤ T₀) (hscale : 1 ≤ scale) (hB1 : 1 ≤ B) (hB2 : B ≤ 4 * (T₀ : ℝ) ^ 2)
    (hN1 : 1 ≤ N₀) (hKχ : 0 ≤ Kχ) (hKw : 0 ≤ Kw)
    (hχ_bd : ∀ t, ‖χ t‖ ≤ Kχ)
    (hW₁_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0)
    (hW₁_bd : ∀ x, ‖W₁ x‖ ≤ Kw)
    (hW₂_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0)
    (hW₂_bd : ∀ x, ‖W₂ x‖ ≤ Kw)
    (Tuples : Finset (ℕ × ℕ × ℕ × ℕ))
    (hTuples : ∀ τ ∈ Tuples,
      T₀ ≤ τ.1 ∧ τ.1 ≤ 2 * T₀ ∧ T₀ ≤ τ.2.1 ∧ τ.2.1 ≤ 2 * T₀ ∧
      T₀ ≤ τ.2.2.1 ∧ τ.2.2.1 ≤ 2 * T₀ ∧ T₀ ≤ τ.2.2.2 ∧ τ.2.2.2 ≤ 2 * T₀ ∧
      (τ.2.1 * τ.2.2.2).Coprime (τ.1 * τ.2.2.1))
    (hτ_pos : 1 ≤ τ_div)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ 4 * T₀ ^ 2 → m.divisors.card ≤ τ_div) :
    let Q_lev : ℝ := (T₀ : ℝ) ^ 4
    (∑ τ ∈ Tuples, coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊)
        (bilDiffCoeff χ W₁ W₂ B N₀ α β scale (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1))) ≤
      864 * Kχ ^ 2 * Kw ^ 4 * (τ_div : ℝ) ^ 2 * (1 + Real.log (2 * B)) *
        Q_lev * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (T₀ : ℝ) ^ 2)) := by
  intro Q_lev
  have hBpos : 0 < B := by linarith
  have hT0pos : (0 : ℝ) < (T₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hT₀
  have hscpos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
  set S : Finset ℕ := Finset.Icc 1 ⌊2 * N₀⌋₊
  set H : Finset ℕ := (Finset.Icc 1 ⌊2 * B⌋₊).filter (fun h => B / 2 ≤ (h : ℝ))
  let Act (u v : ℕ) : Finset (ℕ × ℕ) :=
    (H ×ˢ H).filter (fun p => ∃ n ∈ S, scale * u * p.1 = n + scale * v * p.2)
  have hper_tuple (τ : ℕ × ℕ × ℕ × ℕ) (hτm : τ ∈ Tuples) :
      coeffSq S (bilDiffCoeff χ W₁ W₂ B N₀ α β scale (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1)) ≤
        9 * Kχ ^ 2 * Kw ^ 4 * ((Act (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1)).card : ℝ) := by
    set u := τ.2.1 * τ.2.2.2
    set v := τ.1 * τ.2.2.1
    have hprop := hTuples τ hτm
    have hv_ge : T₀ ^ 2 ≤ v := by
      unfold v; rw [sq]; exact Nat.mul_le_mul hprop.1 hprop.2.2.2.2.1
    have hcop : u.Coprime v := hprop.2.2.2.2.2.2.2.2
    have hper_n (n : ℕ) :
        ‖bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v n‖ ^ 2 ≤
          9 * Kχ ^ 2 * Kw ^ 4 *
            (((H ×ˢ H).filter (fun p => scale * u * p.1 = n + scale * v * p.2)).card : ℝ) := by
      let Pn := (H ×ˢ H).filter (fun p => scale * u * p.1 = n + scale * v * p.2)
      have hcard_le9 : Pn.card ≤ 9 := by
        rcases Pn.eq_empty_or_nonempty with hemp | ⟨p₀, hp₀⟩
        · rw [hemp, Finset.card_empty]; omega
        have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1) (Pn : Set (ℕ × ℕ)) := by
          intro a ha b hb hab
          dsimp only at hab
          have ha_eq := (Finset.mem_filter.mp ha).2
          have hb_eq := (Finset.mem_filter.mp hb).2
          have hvpos : 0 < v := lt_of_lt_of_le (Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hT₀)) hv_ge
          have hscv : 0 < scale * v := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hscale) hvpos
          have heq2 : a.2 = b.2 := by
            have : scale * v * a.2 = scale * v * b.2 := by rw [hab] at ha_eq; omega
            exact Nat.eq_of_mul_eq_mul_left hscv this
          exact Prod.ext hab heq2
        have hsub : Pn.image (fun p : ℕ × ℕ => p.1) ⊆
            (Finset.Icc 1 ⌊2 * B⌋₊).filter (fun h => h ≡ p₀.1 [MOD v]) := by
          intro h hh
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hh
          have hp_mem := (Finset.mem_filter.mp hp).1
          have hp_eq := (Finset.mem_filter.mp hp).2
          have hp₀_eq := (Finset.mem_filter.mp hp₀).2
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_product.mp hp_mem).1).1, ?_⟩
          have hdZ : (v : ℤ) ∣ (u : ℤ) * ((p₀.1 : ℤ) - (p.1 : ℤ)) := by
            refine ⟨(p₀.2 : ℤ) - (p.2 : ℤ), ?_⟩
            have hscZ : (scale : ℤ) ≠ 0 := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hscale).ne'
            have h1 : (scale : ℤ) * ((u : ℤ) * ((p₀.1 : ℤ) - (p.1 : ℤ))) =
                (scale : ℤ) * ((v : ℤ) * ((p₀.2 : ℤ) - (p.2 : ℤ))) := by
              have haZ : (scale : ℤ) * (u : ℤ) * (p.1 : ℤ) = (n : ℤ) + (scale : ℤ) * (v : ℤ) * (p.2 : ℤ) := by
                exact_mod_cast hp_eq
              have hbZ : (scale : ℤ) * (u : ℤ) * (p₀.1 : ℤ) = (n : ℤ) + (scale : ℤ) * (v : ℤ) * (p₀.2 : ℤ) := by
                exact_mod_cast hp₀_eq
              linarith
            exact mul_left_cancel₀ hscZ h1
          have hd : (v : ℤ) ∣ (p₀.1 : ℤ) - (p.1 : ℤ) := hcop.symm.isCoprime.dvd_of_dvd_mul_left hdZ
          exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hd)
        calc
          Pn.card = (Pn.image (fun p : ℕ × ℕ => p.1)).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ ((Finset.Icc 1 ⌊2 * B⌋₊).filter (fun h => h ≡ p₀.1 [MOD v])).card := Finset.card_le_card hsub
          _ ≤ 9 := card_cong_Icc_le_nine hT₀ hv_ge hB2 p₀.1
      have hnorm_bd : ‖bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v n‖ ≤ Kχ * Kw ^ 2 * (Pn.card : ℝ) := by
        unfold bilDiffCoeff
        rw [norm_mul]
        have hsum_eq :
            (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                if scale * u * h₁ = n + scale * v * h₂ then
                  W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) *
                    Complex.exp (2 * ↑Real.pi * Complex.I *
                      ((α * (u : ℝ) * (h₁ : ℝ) - β * (v : ℝ) * (h₂ : ℝ) : ℝ) : ℂ))
                else 0) =
            ∑ p ∈ Pn,
              W₁ (p.1 : ℝ) * W₂ (p.2 : ℝ) *
                Complex.exp (2 * ↑Real.pi * Complex.I *
                  ((α * (u : ℝ) * (p.1 : ℝ) - β * (v : ℝ) * (p.2 : ℝ) : ℝ) : ℂ)) := by
          rw [← Finset.sum_product']
          have hpn_eq :
              (∑ p ∈ Pn,
                W₁ (p.1 : ℝ) * W₂ (p.2 : ℝ) *
                  Complex.exp (2 * ↑Real.pi * Complex.I *
                    ((α * (u : ℝ) * (p.1 : ℝ) - β * (v : ℝ) * (p.2 : ℝ) : ℝ) : ℂ))) =
              ∑ p ∈ Pn,
                if scale * u * p.1 = n + scale * v * p.2 then
                  W₁ (p.1 : ℝ) * W₂ (p.2 : ℝ) *
                    Complex.exp (2 * ↑Real.pi * Complex.I *
                      ((α * (u : ℝ) * (p.1 : ℝ) - β * (v : ℝ) * (p.2 : ℝ) : ℝ) : ℂ))
                else 0 :=
            Finset.sum_congr rfl fun p hp => (ite_eq_left (Finset.mem_filter.mp hp).2).symm
          rw [hpn_eq]
          symm
          refine Finset.sum_subset ?_ ?_
          · intro p hp
            have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
            exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp h1.1).1, (Finset.mem_filter.mp h1.2).1⟩
          · intro p hp hnot
            by_cases heq : scale * u * p.1 = n + scale * v * p.2
            · rw [ite_eq_left heq]
              have hp12 := Finset.mem_product.mp hp
              by_cases h1 : B / 2 ≤ (p.1 : ℝ)
              · by_cases h2 : B / 2 ≤ (p.2 : ℝ)
                · exfalso
                  exact hnot (Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp12.1, h1⟩,
                      Finset.mem_filter.mpr ⟨hp12.2, h2⟩⟩, heq⟩)
                · rw [hW₂_supp (p.2 : ℝ) (fun hm => h2 hm.1), mul_zero, zero_mul]
              · rw [hW₁_supp (p.1 : ℝ) (fun hm => h1 hm.1), zero_mul, zero_mul]
            · rw [ite_eq_right heq]
        rw [hsum_eq]
        have hinner :
            ‖∑ p ∈ Pn, W₁ (p.1 : ℝ) * W₂ (p.2 : ℝ) *
                Complex.exp (2 * ↑Real.pi * Complex.I *
                  ((α * (u : ℝ) * (p.1 : ℝ) - β * (v : ℝ) * (p.2 : ℝ) : ℝ) : ℂ))‖ ≤
              (Pn.card : ℝ) * Kw ^ 2 := by
          refine (norm_sum_le _ _).trans ?_
          calc
            ∑ p ∈ Pn, ‖W₁ (p.1 : ℝ) * W₂ (p.2 : ℝ) * _‖
                ≤ ∑ _p ∈ Pn, Kw ^ 2 := by
              refine Finset.sum_le_sum fun p _ => ?_
              rw [norm_mul, norm_mul]
              have hexp1 : ‖Complex.exp (2 * ↑Real.pi * Complex.I *
                  ((α * (u : ℝ) * (p.1 : ℝ) - β * (v : ℝ) * (p.2 : ℝ) : ℝ) : ℂ))‖ = 1 := by
                have hre : (2 * ↑Real.pi * Complex.I *
                    ((α * (u : ℝ) * (p.1 : ℝ) - β * (v : ℝ) * (p.2 : ℝ) : ℝ) : ℂ)).re = 0 := by
                  simp [Complex.mul_re]
                rw [Complex.norm_exp, hre, Real.exp_zero]
              rw [hexp1, mul_one, sq]
              exact mul_le_mul (hW₁_bd _) (hW₂_bd _) (norm_nonneg _) hKw
            _ = (Pn.card : ℝ) * Kw ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        calc
          ‖χ ((n : ℝ) / N₀)‖ * ‖∑ p ∈ Pn, _‖
              ≤ Kχ * ((Pn.card : ℝ) * Kw ^ 2) := mul_le_mul (hχ_bd _) hinner (norm_nonneg _) hKχ
          _ = Kχ * Kw ^ 2 * (Pn.card : ℝ) := by ring
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_bd 2
      have hcardR : (Pn.card : ℝ) ≤ 9 := by exact_mod_cast hcard_le9
      calc
        ‖bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v n‖ ^ 2
            ≤ (Kχ * Kw ^ 2 * (Pn.card : ℝ)) ^ 2 := hsq
        _ = Kχ ^ 2 * Kw ^ 4 * (Pn.card : ℝ) * (Pn.card : ℝ) := by ring
        _ ≤ Kχ ^ 2 * Kw ^ 4 * 9 * (Pn.card : ℝ) := by gcongr
        _ = 9 * Kχ ^ 2 * Kw ^ 4 * (Pn.card : ℝ) := by ring
    unfold coeffSq
    refine (Finset.sum_le_sum fun n _ => hper_n n).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsum_card :
        (∑ n ∈ S, ((H ×ˢ H).filter (fun p => scale * u * p.1 = n + scale * v * p.2)).card) =
          (Act u v).card := by
      have h1 :
          (∑ n ∈ S, ((H ×ˢ H).filter (fun p => scale * u * p.1 = n + scale * v * p.2)).card) =
            ∑ p ∈ H ×ˢ H, ∑ n ∈ S, if scale * u * p.1 = n + scale * v * p.2 then 1 else 0 := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      rw [h1]
      unfold Act
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hex : ∃ n ∈ S, scale * u * p.1 = n + scale * v * p.2
      · obtain ⟨n₀, hn₀, heq⟩ := hex
        rw [ite_eq_left ⟨n₀, hn₀, heq⟩, Finset.sum_eq_single n₀]
        · rw [ite_eq_left heq]
        · intro n _ hne; rw [ite_eq_right (by omega)]
        · intro hnot; exact absurd hn₀ hnot
      · rw [ite_eq_right hex]
        exact Finset.sum_eq_zero fun n hn => ite_eq_right (fun heq => hex ⟨n, hn, heq⟩)
    exact_mod_cast hsum_card.le
  refine (Finset.sum_le_sum hper_tuple).trans ?_
  rw [← Finset.mul_sum]
  have hlog_nn : 0 ≤ Real.log (2 * B) := Real.log_nonneg (by linarith)
  have hτ1 : (1 : ℝ) ≤ (τ_div : ℝ) := by exact_mod_cast hτ_pos
  have hmin_bound :
      (∑ τ ∈ Tuples, ((Act (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1)).card : ℝ)) ≤
        96 * (τ_div : ℝ) ^ 2 * (1 + Real.log (2 * B)) * Q_lev * B ^ 2 *
          min 1 (N₀ / ((scale : ℝ) * B * (T₀ : ℝ) ^ 2)) := by
    rw [mul_min_of_nonneg _ _ (by positivity), le_min_iff]
    constructor
    · have hTcard : (Tuples.card : ℝ) ≤ 16 * Q_lev := by
        set I := Finset.Icc T₀ (2 * T₀)
        have hsub : Tuples ⊆ I ×ˢ (I ×ˢ (I ×ˢ I)) := by
          intro τ hτm
          have h := hTuples τ hτm
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩,
            Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h.2.2.1, h.2.2.2.1⟩,
              Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩,
                Finset.mem_Icc.mpr ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩⟩⟩⟩
        have hc : Tuples.card ≤ (T₀ + 1) ^ 4 := by
          refine (Finset.card_le_card hsub).trans ?_
          simp only [Finset.card_product, I, Nat.card_Icc, show 2 * T₀ + 1 - T₀ = T₀ + 1 by omega]
          ring_nf; rfl
        have hT1 : (T₀ : ℝ) + 1 ≤ 2 * (T₀ : ℝ) := by
          have : (1 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hT₀
          linarith
        have hcast : (Tuples.card : ℝ) ≤ ((T₀ : ℝ) + 1) ^ 4 := by exact_mod_cast hc
        exact hcast.trans ((pow_le_pow_left₀ (by positivity) hT1 4).trans_eq (by unfold Q_lev; ring))
      have hAcard (u v : ℕ) : ((Act u v).card : ℝ) ≤ 4 * B ^ 2 := by
        have h1 : (Act u v).card ≤ (Finset.Icc 1 ⌊2 * B⌋₊ ×ˢ Finset.Icc 1 ⌊2 * B⌋₊).card :=
          Finset.card_le_card (fun p hp => by
            have h := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
            exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp h.1).1, (Finset.mem_filter.mp h.2).1⟩)
        rw [Finset.card_product, Nat.card_Icc, show ⌊2 * B⌋₊ + 1 - 1 = ⌊2 * B⌋₊ by omega] at h1
        have hcast : ((Act u v).card : ℝ) ≤ (⌊2 * B⌋₊ : ℝ) ^ 2 := by rw [sq]; exact_mod_cast h1
        exact hcast.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) 2).trans_eq (by ring))
      calc
        ∑ τ ∈ Tuples, ((Act (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1)).card : ℝ)
            ≤ ∑ _τ ∈ Tuples, (4 * B ^ 2) := Finset.sum_le_sum fun τ _ => hAcard _ _
        _ = (Tuples.card : ℝ) * (4 * B ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (16 * Q_lev) * (4 * B ^ 2) := mul_le_mul_of_nonneg_right hTcard (by positivity)
        _ = 64 * 1 * 1 * Q_lev * B ^ 2 * 1 := by ring
        _ ≤ 96 * (τ_div : ℝ) ^ 2 * (1 + Real.log (2 * B)) * Q_lev * B ^ 2 * 1 := by
          have h1 : (1 : ℝ) ≤ (τ_div : ℝ) ^ 2 := one_le_pow₀ hτ1
          have h2 : (1 : ℝ) ≤ 1 + Real.log (2 * B) := by linarith
          gcongr; norm_num
    · set UV : Finset (ℕ × ℕ) := Finset.Icc (T₀ ^ 2) (4 * T₀ ^ 2) ×ˢ Finset.Icc (T₀ ^ 2) (4 * T₀ ^ 2)
      have hfib (u v : ℕ) (hu : u ∈ Finset.Icc (T₀ ^ 2) (4 * T₀ ^ 2))
          (hv : v ∈ Finset.Icc (T₀ ^ 2) (4 * T₀ ^ 2)) :
          (Tuples.filter (fun τ => τ.2.1 * τ.2.2.2 = u ∧ τ.1 * τ.2.2.1 = v)).card ≤ τ_div ^ 2 := by
        let F := Tuples.filter (fun τ => τ.2.1 * τ.2.2.2 = u ∧ τ.1 * τ.2.2.1 = v)
        have hu_pos : 0 < u := lt_of_lt_of_le (Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hT₀))
          (Finset.mem_Icc.mp hu).1
        have hv_pos : 0 < v := lt_of_lt_of_le (Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hT₀))
          (Finset.mem_Icc.mp hv).1
        have hinj : Set.InjOn (fun τ : ℕ × ℕ × ℕ × ℕ => (τ.2.1, τ.1)) (F : Set _) := by
          intro a ha b hb hab
          dsimp only at hab
          have ha_eq := (Finset.mem_filter.mp ha).2
          have hb_eq := (Finset.mem_filter.mp hb).2
          obtain ⟨h21, h1⟩ := Prod.ext_iff.mp hab
          dsimp only at h21 h1
          have ha21_pos : 0 < a.2.1 := Nat.pos_of_mul_pos_right (ha_eq.1.symm ▸ hu_pos)
          have ha1_pos : 0 < a.1 := Nat.pos_of_mul_pos_right (ha_eq.2.symm ▸ hv_pos)
          have h222 : a.2.2.2 = b.2.2.2 := by
            apply Nat.eq_of_mul_eq_mul_left ha21_pos
            rw [ha_eq.1, h21, hb_eq.1]
          have h221 : a.2.2.1 = b.2.2.1 := by
            apply Nat.eq_of_mul_eq_mul_left ha1_pos
            rw [ha_eq.2, h1, hb_eq.2]
          exact Prod.ext h1 (Prod.ext h21 (Prod.ext h221 h222))
        have hsub : F.image (fun τ => (τ.2.1, τ.1)) ⊆ u.divisors ×ˢ v.divisors := by
          intro p hp
          obtain ⟨τ, hτf, rfl⟩ := Finset.mem_image.mp hp
          have heq := (Finset.mem_filter.mp hτf).2
          exact Finset.mem_product.mpr
            ⟨Nat.mem_divisors.mpr ⟨⟨τ.2.2.2, heq.1.symm⟩, hu_pos.ne'⟩,
              Nat.mem_divisors.mpr ⟨⟨τ.2.2.1, heq.2.symm⟩, hv_pos.ne'⟩⟩
        calc
          F.card = (F.image (fun τ => (τ.2.1, τ.1))).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (u.divisors ×ˢ v.divisors).card := Finset.card_le_card hsub
          _ = u.divisors.card * v.divisors.card := Finset.card_product _ _
          _ ≤ τ_div * τ_div := Nat.mul_le_mul (hτ u hu_pos (Finset.mem_Icc.mp hu).2)
              (hτ v hv_pos (Finset.mem_Icc.mp hv).2)
          _ = τ_div ^ 2 := by ring
      have hgroup :
          (∑ τ ∈ Tuples, ((Act (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1)).card : ℝ)) ≤
            (τ_div : ℝ) ^ 2 * ∑ p ∈ UV, ((Act p.1 p.2).card : ℝ) := by
        have hmaps : ∀ τ ∈ Tuples, (τ.2.1 * τ.2.2.2, τ.1 * τ.2.2.1) ∈ UV := by
          intro τ hτm
          have h := hTuples τ hτm
          refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
          · rw [sq]; exact Nat.mul_le_mul h.2.2.1 h.2.2.2.2.2.2.1
          · calc
              τ.2.1 * τ.2.2.2 ≤ (2 * T₀) * (2 * T₀) := Nat.mul_le_mul h.2.2.2.1 h.2.2.2.2.2.2.2.1
              _ = 4 * T₀ ^ 2 := by ring
          · rw [sq]; exact Nat.mul_le_mul h.1 h.2.2.2.2.1
          · calc
              τ.1 * τ.2.2.1 ≤ (2 * T₀) * (2 * T₀) := Nat.mul_le_mul h.2.1 h.2.2.2.2.2.1
              _ = 4 * T₀ ^ 2 := by ring
        rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        have hconst :
            (∑ τ ∈ Tuples.filter (fun τ => (τ.2.1 * τ.2.2.2, τ.1 * τ.2.2.1) = p),
              ((Act (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1)).card : ℝ)) =
            ((Tuples.filter (fun τ => τ.2.1 * τ.2.2.2 = p.1 ∧ τ.1 * τ.2.2.1 = p.2)).card : ℝ) *
              ((Act p.1 p.2).card : ℝ) := by
          have hf_eq :
              Tuples.filter (fun τ => (τ.2.1 * τ.2.2.2, τ.1 * τ.2.2.1) = p) =
                Tuples.filter (fun τ => τ.2.1 * τ.2.2.2 = p.1 ∧ τ.1 * τ.2.2.1 = p.2) := by
            ext τ; simp [Prod.ext_iff]
          rw [hf_eq]
          calc
            ∑ τ ∈ Tuples.filter (fun τ => τ.2.1 * τ.2.2.2 = p.1 ∧ τ.1 * τ.2.2.1 = p.2),
                ((Act (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1)).card : ℝ)
                = ∑ _τ ∈ Tuples.filter (fun τ => τ.2.1 * τ.2.2.2 = p.1 ∧ τ.1 * τ.2.2.1 = p.2),
                    ((Act p.1 p.2).card : ℝ) :=
              Finset.sum_congr rfl fun τ hτf => by
                have heq := (Finset.mem_filter.mp hτf).2
                rw [heq.1, heq.2]
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        rw [hconst]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast hfib p.1 p.2 (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2)
          (Nat.cast_nonneg _)
      set M_sc : ℕ := ⌊2 * N₀ / (scale : ℝ)⌋₊
      have huv_bound :
          (∑ p ∈ UV, ((Act p.1 p.2).card : ℝ)) ≤
            96 * (1 + Real.log (2 * B)) * Q_lev * B ^ 2 * (N₀ / ((scale : ℝ) * B * (T₀ : ℝ) ^ 2)) := by
        have hcount_nat :
            (∑ p ∈ UV, (Act p.1 p.2).card) ≤
              ∑ m ∈ Finset.Icc 1 M_sc, ∑ h₁ ∈ H, ∑ h₂ ∈ H,
                ((Finset.Icc (T₀ ^ 2) (4 * T₀ ^ 2)).filter (fun v => h₁ ∣ m + v * h₂)).card := by
          have hleft :
              (∑ p ∈ UV, (Act p.1 p.2).card) =
                ∑ h₁ ∈ H, ∑ h₂ ∈ H, ∑ p ∈ UV,
                  if ∃ n ∈ S, scale * p.1 * h₁ = n + scale * p.2 * h₂ then 1 else 0 := by
            simp_rw [Act, Finset.card_filter]
            rw [Finset.sum_comm, Finset.sum_product]
          rw [hleft]
          have hswap :
              (∑ m ∈ Finset.Icc 1 M_sc, ∑ h₁ ∈ H, ∑ h₂ ∈ H,
                ((Finset.Icc (T₀ ^ 2) (4 * T₀ ^ 2)).filter (fun v => h₁ ∣ m + v * h₂)).card) =
              ∑ h₁ ∈ H, ∑ h₂ ∈ H, ∑ m ∈ Finset.Icc 1 M_sc,
                ((Finset.Icc (T₀ ^ 2) (4 * T₀ ^ 2)).filter (fun v => h₁ ∣ m + v * h₂)).card := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_comm
          rw [hswap]
          refine Finset.sum_le_sum fun h₁ hh₁ => Finset.sum_le_sum fun h₂ _ => ?_
          have hh₁_pos : 0 < h₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hh₁).1).1
          let LHS := UV.filter (fun p => ∃ n ∈ S, scale * p.1 * h₁ = n + scale * p.2 * h₂)
          let RHS := (Finset.Icc 1 M_sc ×ˢ Finset.Icc (T₀ ^ 2) (4 * T₀ ^ 2)).filter
            (fun mv => h₁ ∣ mv.1 + mv.2 * h₂)
          have hlhs_eq :
              (∑ p ∈ UV, if ∃ n ∈ S, scale * p.1 * h₁ = n + scale * p.2 * h₂ then 1 else 0) =
                LHS.card := (Finset.card_filter _ _).symm
          have hrhs_eq :
              (∑ m ∈ Finset.Icc 1 M_sc,
                ((Finset.Icc (T₀ ^ 2) (4 * T₀ ^ 2)).filter (fun v => h₁ ∣ m + v * h₂)).card) =
                RHS.card := by
            unfold RHS
            rw [Finset.card_filter, Finset.sum_product]
            refine Finset.sum_congr rfl fun m _ => Finset.card_filter _ _
          rw [hlhs_eq, hrhs_eq]
          refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1 * h₁ - p.2 * h₂, p.2)) ?_ ?_
          · intro p hp
            obtain ⟨hpUV, n, hnS, heq⟩ := Finset.mem_filter.mp hp
            have hn_pos : 1 ≤ n := (Finset.mem_Icc.mp hnS).1
            have hn_le : n ≤ ⌊2 * N₀⌋₊ := (Finset.mem_Icc.mp hnS).2
            have hsc_pos : 0 < scale := Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
            have hlt_prod : p.2 * h₂ < p.1 * h₁ := by nlinarith
            have hm_mul : scale * (p.1 * h₁ - p.2 * h₂) = n := by
              have : scale * (p.1 * h₁) = n + scale * (p.2 * h₂) := by linarith
              rw [Nat.mul_sub_left_distrib]; omega
            have hm1 : 1 ≤ p.1 * h₁ - p.2 * h₂ := by omega
            have hm2 : p.1 * h₁ - p.2 * h₂ ≤ M_sc := by
              refine Nat.le_floor ?_
              rw [le_div_iff₀ hscpos]
              have hnR : (n : ℝ) ≤ 2 * N₀ := (Nat.cast_le.mpr hn_le).trans (Nat.floor_le (by linarith))
              have heqR : ((p.1 * h₁ - p.2 * h₂ : ℕ) : ℝ) * (scale : ℝ) = (n : ℝ) := by
                have : (p.1 * h₁ - p.2 * h₂) * scale = n := by linarith
                exact_mod_cast this
              linarith
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_Icc.mpr ⟨hm1, hm2⟩, (Finset.mem_product.mp hpUV).2⟩, ?_⟩
            dsimp only
            refine ⟨p.1, ?_⟩
            rw [mul_comm h₁ p.1]
            omega
          · intro a ha b hb hab
            dsimp only at hab
            obtain ⟨hm_eq, hv_eq⟩ := Prod.ext_iff.mp hab
            dsimp only at hm_eq hv_eq
            obtain ⟨na, hna, haeq⟩ := (Finset.mem_filter.mp ha).2
            obtain ⟨nb, hnb, hbeq⟩ := (Finset.mem_filter.mp hb).2
            have h1 : a.2 * h₂ < a.1 * h₁ := by
              have := (Finset.mem_Icc.mp hna).1; nlinarith
            have h2 : b.2 * h₂ < b.1 * h₁ := by
              have := (Finset.mem_Icc.mp hnb).1; nlinarith
            have hmul : a.1 * h₁ = b.1 * h₁ := by
              have hsub1 : a.1 * h₁ - a.2 * h₂ + a.2 * h₂ = a.1 * h₁ := Nat.sub_add_cancel h1.le
              have hsub2 : b.1 * h₁ - b.2 * h₂ + b.2 * h₂ = b.1 * h₁ := Nat.sub_add_cancel h2.le
              rw [← hsub1, ← hsub2, hm_eq, hv_eq]
            exact Prod.ext (Nat.eq_of_mul_eq_mul_right hh₁_pos hmul) hv_eq
        have hcountR :
            (∑ p ∈ UV, ((Act p.1 p.2).card : ℝ)) ≤
              ∑ _m ∈ Finset.Icc 1 M_sc, ∑ h₁ ∈ H, ∑ h₂ ∈ H,
                12 * ((T₀ : ℝ) ^ 2 / B) * (Nat.gcd h₁ h₂ : ℝ) := by
          have hcR :
              (∑ p ∈ UV, ((Act p.1 p.2).card : ℝ)) ≤
                ∑ m ∈ Finset.Icc 1 M_sc, ∑ h₁ ∈ H, ∑ h₂ ∈ H,
                  (((Finset.Icc (T₀ ^ 2) (4 * T₀ ^ 2)).filter (fun v => h₁ ∣ m + v * h₂)).card : ℝ) := by
            exact_mod_cast hcount_nat
          refine hcR.trans (Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun h₁ hh₁ =>
            Finset.sum_le_sum fun h₂ _ => card_v_dvd_le hT₀ hB1 hB2 (Finset.mem_filter.mp hh₁).2)
        refine hcountR.trans ?_
        have hM_le : ((Finset.Icc 1 M_sc).card : ℝ) ≤ 2 * N₀ / (scale : ℝ) := by
          rw [Nat.card_Icc, show M_sc + 1 - 1 = M_sc by omega]
          exact Nat.floor_le (by positivity)
        have h2B_ge1 : 1 ≤ ⌊2 * B⌋₊ := Nat.le_floor (by push_cast; linarith)
        have hgcd_sum :
            (∑ h₁ ∈ H, ∑ h₂ ∈ H, (Nat.gcd h₁ h₂ : ℝ)) ≤ 4 * B ^ 2 * (1 + Real.log (2 * B)) := by
          have hsubH : H ⊆ Finset.Icc 1 ⌊2 * B⌋₊ := Finset.filter_subset _ _
          have h1 :
              (∑ h₁ ∈ H, ∑ h₂ ∈ H, (Nat.gcd h₁ h₂ : ℝ)) ≤
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊, (Nat.gcd h₁ h₂ : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubH (fun _ _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
              |>.trans (Finset.sum_le_sum fun _ _ =>
                Finset.sum_le_sum_of_subset_of_nonneg hsubH fun _ _ _ => Nat.cast_nonneg _)
          refine h1.trans ((sum_gcd_Icc_le ⌊2 * B⌋₊ h2B_ge1).trans ?_)
          have hf_le : (⌊2 * B⌋₊ : ℝ) ≤ 2 * B := Nat.floor_le (by linarith)
          have hf_pos : (0 : ℝ) < (⌊2 * B⌋₊ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one h2B_ge1
          have hlog_le : Real.log (⌊2 * B⌋₊ : ℝ) ≤ Real.log (2 * B) := Real.log_le_log hf_pos hf_le
          have hsq_le : (⌊2 * B⌋₊ : ℝ) ^ 2 ≤ 4 * B ^ 2 :=
            (pow_le_pow_left₀ hf_pos.le hf_le 2).trans_eq (by ring)
          have h1log_nn : 0 ≤ 1 + Real.log (⌊2 * B⌋₊ : ℝ) := by
            have := Real.log_nonneg (show (1 : ℝ) ≤ (⌊2 * B⌋₊ : ℝ) by exact_mod_cast h2B_ge1)
            linarith
          nlinarith
        calc
          ∑ _m ∈ Finset.Icc 1 M_sc, ∑ h₁ ∈ H, ∑ h₂ ∈ H,
              12 * ((T₀ : ℝ) ^ 2 / B) * (Nat.gcd h₁ h₂ : ℝ)
              = ((Finset.Icc 1 M_sc).card : ℝ) *
                  (12 * ((T₀ : ℝ) ^ 2 / B) * ∑ h₁ ∈ H, ∑ h₂ ∈ H, (Nat.gcd h₁ h₂ : ℝ)) := by
            simp_rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (2 * N₀ / (scale : ℝ)) *
                (12 * ((T₀ : ℝ) ^ 2 / B) * (4 * B ^ 2 * (1 + Real.log (2 * B)))) := by
            gcongr
          _ = 96 * (1 + Real.log (2 * B)) * Q_lev * B ^ 2 * (N₀ / ((scale : ℝ) * B * (T₀ : ℝ) ^ 2)) := by
            unfold Q_lev
            field_simp [hBpos.ne', hscpos.ne', hT0pos.ne']
            ring
      refine hgroup.trans ?_
      refine (mul_le_mul_of_nonneg_left huv_bound (sq_nonneg _)).trans_eq ?_
      ring
  refine (mul_le_mul_of_nonneg_left hmin_bound (by positivity)).trans_eq ?_
  ring

end PascadiTwf.Bilinear
end
