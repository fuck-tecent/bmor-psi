import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2DispStage1B
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part3Aux
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part3Boxes

/-!
`Part2DispStage1C`: Stage-1 `S₁ - M₀` decomposition & bounds for Part 2:
1. Diagonal (`k₁ = k₂`) split BEFORE Poisson:
   - `stage1_S1_diag_bound`: `|stage1S1Diag| ≤ C * K * M * (K * M)^δ` via divisor counting on `q ∣ |k₁ m - a|`.
   - `stage1_S1_h0_diag_bound`: `|stage1S1H0Diag| ≤ 10 * (∫ dispPhi) * K * M`.
2. Zero-frequency off-diagonal cancellation with `M₀`:
   - `stage1_S1_h0_sub_M0_eq_chars`: exact character orthogonality identity.
   - `stage1_S1_h0_sub_M0_bound`: `r ≤ F₀` via `hCharLow` + `r > F₀` via `multiplicative_large_sieve_Icc`,
     saving `F₀ * (B_low / K)^2 + 1 / F₀ + Q / K`.
3. Nonzero-frequency truncation `|h| > H₁`:
   - `stage1_S1_off_trunc_tail_bound`: arbitrary order `N ≥ 2` saving `(Q / (M * H₁))^(N - 1)`.
4. Exact reciprocity + CRT + `odd_core_split` phase identity `invPhase_recip_odd_core`, ready for Stage 2!
-/

namespace MaynardPascadi.Part2Stage1C

open Finset Filter MeasureTheory Set Real
open scoped FourierTransform BigOperators Classical
open Goldbach.Dyadic2k.HighModulus
open MaynardPascadi
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Stage1A
open MaynardPascadi.Part2Stage1B

noncomputable section

/-! ### 1. Exact decomposition of `stage1S1` into diagonal, `h = 0`, and `h ≠ 0` -/

/-- Diagonal (`k₁ = k₂`) part of `stage1S1`, split BEFORE Poisson summation. -/
def stage1S1Diag (R_Q R_M : ℕ) (Q M : ℝ) (Kset : Finset ℕ) (α : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
    dispPhi ((q : ℝ) / Q) *
      ∑ k₁ ∈ Kset, (α k₁) ^ 2 *
        ∑ m ∈ (Finset.Icc 1 R_M).filter (fun m => ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q)),
          dispPhi ((m : ℝ) / M)

/-- Off-diagonal (`k₁ ≠ k₂`) part of `stage1S1`. -/
def stage1S1Off (R_Q R_M : ℕ) (Q M : ℝ) (Kset : Finset ℕ) (α : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
    dispPhi ((q : ℝ) / Q) *
      ∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁), α k₁ * α k₂ *
        ∑ m ∈ (Finset.Icc 1 R_M).filter (fun m =>
            ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q) ∧ ((k₂ * m : ℕ) : ZMod q) = (a : ZMod q)),
          dispPhi ((m : ℝ) / M)

/-- Full `h = 0` Poisson mode of `stage1S1` (including `k₁ = k₂`). -/
def stage1S1H0 (R_Q : ℕ) (Q M : ℝ) (Kset : Finset ℕ) (α : ℕ → ℝ) (a : ℤ) : ℝ :=
  M * (∫ t : ℝ, dispPhi t) *
    ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
      (dispPhi ((q : ℝ) / Q) / (q : ℝ)) *
        ∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset,
          if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then α k₁ * α k₂ else 0

/-- Diagonal (`k₁ = k₂`) `h = 0` mode. -/
def stage1S1H0Diag (R_Q : ℕ) (Q M : ℝ) (Kset : Finset ℕ) (α : ℕ → ℝ) (a : ℤ) : ℝ :=
  M * (∫ t : ℝ, dispPhi t) *
    ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
      (dispPhi ((q : ℝ) / Q) / (q : ℝ)) *
        ∑ k₁ ∈ Kset.filter (fun k => k.Coprime q), (α k₁) ^ 2

/-- Off-diagonal (`k₁ ≠ k₂`) nonzero-frequency (`h ≠ 0`) Poisson sum in `ℂ`. -/
def stage1S1OffHnz (R_Q : ℕ) (Q M : ℝ) (Kset : Finset ℕ) (α : ℕ → ℝ) (a : ℤ) : ℂ :=
  (M : ℂ) * ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
    (((dispPhi ((q : ℝ) / Q) / (q : ℝ)) : ℝ) : ℂ) *
      ∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
        if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
          (α k₁ : ℂ) * (α k₂ : ℂ) *
            ∑' h : ℤ, if h ≠ 0 then
              𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
            else 0
        else 0

/-- Truncated off-diagonal nonzero-frequency (`1 ≤ |h| ≤ H₁`) sum in `ℂ`. -/
def stage1S1OffTrunc (R_Q H₁ : ℕ) (Q M : ℝ) (Kset : Finset ℕ) (α : ℕ → ℝ) (a : ℤ) : ℂ :=
  (M : ℂ) * ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
    (((dispPhi ((q : ℝ) / Q) / (q : ℝ)) : ℝ) : ℂ) *
      ∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
        if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
          (α k₁ : ℂ) * (α k₂ : ℂ) *
            ∑ h ∈ (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).filter (fun h => h ≠ 0),
              𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
        else 0

theorem stage1S1_eq_diag_add_off (R_Q R_M : ℕ) (Q M : ℝ) (Kset : Finset ℕ) (α : ℕ → ℝ) (a : ℤ) :
    stage1S1 R_Q R_M Q M Kset α a =
      stage1S1Diag R_Q R_M Q M Kset α a + stage1S1Off R_Q R_M Q M Kset α a := by
  unfold stage1S1 stage1S1Diag stage1S1Off
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
  rw [← Finset.add_sum_erase Kset _ hk₁]
  have hdiag : α k₁ * α k₁ *
        ∑ m ∈ (Finset.Icc 1 R_M).filter (fun m =>
            ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q) ∧ ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q)),
          dispPhi ((m : ℝ) / M) =
      (α k₁) ^ 2 *
        ∑ m ∈ (Finset.Icc 1 R_M).filter (fun m => ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q)),
          dispPhi ((m : ℝ) / M) := by
    rw [sq]; congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext m; simp only [Finset.mem_filter, and_self]
  have hoff : Kset.erase k₁ = Kset.filter (fun k₂ => k₂ ≠ k₁) := by
    ext k₂; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
  rw [hdiag, hoff]

/-- Congruence equivalence: when `q.Coprime |a|`,
`(k₁ * m ≡ a ∧ k₂ * m ≡ a (mod q)) ↔ (k₁.Coprime q ∧ k₁ ≡ k₂ (mod q) ∧ k₁ * m ≡ a (mod q))`. -/
theorem mul_eq_pair_zmod_iff {q k₁ k₂ m : ℕ} {a : ℤ} (hqa : q.Coprime a.natAbs) :
    (((k₁ * m : ℕ) : ZMod q) = (a : ZMod q) ∧ ((k₂ * m : ℕ) : ZMod q) = (a : ZMod q)) ↔
      (k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) ∧ ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q)) := by
  constructor
  · rintro ⟨h1, h2⟩
    have ⟨hk1, hm⟩ := coprime_of_mul_eq_zmod hqa h1
    have hu_m : IsUnit (m : ZMod q) := (ZMod.isUnit_iff_coprime m q).mpr hm
    obtain ⟨um, hum⟩ := hu_m
    have h1' : (k₁ : ZMod q) * (um : ZMod q) = (a : ZMod q) := by simpa [hum] using h1
    have h2' : (k₂ : ZMod q) * (um : ZMod q) = (a : ZMod q) := by simpa [hum] using h2
    have heq : (k₁ : ZMod q) * (um : ZMod q) = (k₂ : ZMod q) * (um : ZMod q) := h1'.trans h2'.symm
    have hk12 : (k₁ : ZMod q) = (k₂ : ZMod q) := by
      have := congr_arg (fun z => z * (↑um⁻¹ : ZMod q)) heq
      simpa [mul_assoc] using this
    exact ⟨hk1, hk12, h1⟩
  · rintro ⟨_, hk12, h1⟩
    refine ⟨h1, ?_⟩
    push_cast at h1 ⊢
    rwa [← hk12]

/-- Exact Poisson identity for `stage1S1Off` splitting `h = 0` from `h ≠ 0`. -/
theorem stage1S1Off_poisson_eq {R_Q R_M : ℕ} {Q M : ℝ} {Kset : Finset ℕ} {α : ℕ → ℝ} {a : ℤ}
    (hM : 0 < M) (hRM : ⌈3 * M⌉₊ ≤ R_M) :
    ((stage1S1Off R_Q R_M Q M Kset α a : ℝ) : ℂ) =
      (((stage1S1H0 R_Q Q M Kset α a - stage1S1H0Diag R_Q Q M Kset α a : ℝ)) : ℂ) +
        stage1S1OffHnz R_Q Q M Kset α a := by
  obtain ⟨hF0_eq, _⟩ := fourier_dispPhiS_zero_eq_real
  -- First rewrite `stage1S1H0 - stage1S1H0Diag` as the `k₁ ≠ k₂` part of `stage1S1H0`!
  have hH0_diff :
      stage1S1H0 R_Q Q M Kset α a - stage1S1H0Diag R_Q Q M Kset α a =
      M * (∫ t : ℝ, dispPhi t) *
        ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
          (dispPhi ((q : ℝ) / Q) / (q : ℝ)) *
            ∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
              if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then α k₁ * α k₂ else 0 := by
    unfold stage1S1H0 stage1S1H0Diag
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun q _ => ?_
    rw [← mul_sub]; congr 1
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
    rw [← Finset.add_sum_erase Kset _ hk₁]
    have hdiag : (if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₁ : ZMod q) then α k₁ * α k₁ else 0) =
        if k₁.Coprime q then (α k₁) ^ 2 else 0 := by
      by_cases hc : k₁.Coprime q <;> simp [hc, sq]
    have hoff : Kset.erase k₁ = Kset.filter (fun k₂ => k₂ ≠ k₁) := by
      ext k₂; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
    rw [hdiag, hoff]; ring
  rw [hH0_diff]
  unfold stage1S1Off stage1S1OffHnz
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_natCast]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  have hqa : q.Coprime a.natAbs := (Finset.mem_filter.mp hq).2
  let : NeZero q := ⟨by omega⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- Move outer factors inside the `(k₁, k₂)` sums!
  have hinner : ∀ k₁ ∈ Kset, ∀ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
      ((α k₁ : ℂ) * (α k₂ : ℂ) *
        ∑ m ∈ (Finset.Icc 1 R_M).filter (fun m =>
            ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q) ∧ ((k₂ * m : ℕ) : ZMod q) = (a : ZMod q)),
          ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ)) =
      (((M / (q : ℝ)) : ℝ) : ℂ) *
        ((if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
            (α k₁ : ℂ) * (α k₂ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 else 0) +
         (if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
            (α k₁ : ℂ) * (α k₂ : ℂ) *
              ∑' h : ℤ, if h ≠ 0 then
                𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
              else 0
          else 0)) := fun k₁ _ k₂ _ => by
    by_cases hcond : k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q)
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      obtain ⟨hk1c, hk12⟩ := hcond
      let u1 : (ZMod q)ˣ := ZMod.unitOfCoprime k₁ hk1c
      let bZ : ℤ := (((↑u1⁻¹ : ZMod q) * (a : ZMod q)).val : ℤ)
      have hfilt : (Finset.Icc 1 R_M).filter (fun m : ℕ =>
            ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q) ∧ ((k₂ * m : ℕ) : ZMod q) = (a : ZMod q)) =
          (Finset.Icc 1 R_M).filter (fun m : ℕ => (m : ℤ) ≡ bZ [ZMOD q]) := by
        ext m; simp only [Finset.mem_filter]
        refine and_congr_right fun _ => ?_
        rw [mul_eq_pair_zmod_iff hqa, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]
        dsimp only [bZ]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        have hu1_eq : (k₁ : ZMod q) = (u1 : ZMod q) := rfl
        constructor
        · rintro ⟨_, _, hkm⟩
          have h1 : (u1 : ZMod q) * (m : ZMod q) = (a : ZMod q) := by simpa [hu1_eq] using hkm
          have h2 := congr_arg (fun z => (↑u1⁻¹ : ZMod q) * z) h1
          simpa [← mul_assoc] using h2
        · intro hm
          refine ⟨hk1c, hk12, ?_⟩
          have h2 := congr_arg (fun z => (u1 : ZMod q) * z) hm
          simpa [hu1_eq, ← mul_assoc] using h2
      have hpois := poisson_Icc_modEq dispPhiS
        (fun x hx => by rw [dispPhiS_apply, dispPhi_eq_zero_of_not_mem hx, Complex.ofReal_zero])
        hM hq1 hRM bZ
      have hsum_m : (∑ m ∈ (Finset.Icc 1 R_M).filter (fun m : ℕ =>
              ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q) ∧ ((k₂ * m : ℕ) : ZMod q) = (a : ZMod q)),
            ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ)) =
          (((M / (q : ℝ)) : ℝ) : ℂ) *
            ∑' h : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h) := by
        rw [hfilt]
        have hcast : ∀ m : ℕ, ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) = dispPhiS ((m : ℝ) / M) := fun _ => rfl
        simp_rw [hcast]; rw [hpois]
        congr 1; refine tsum_congr fun h => ?_
        congr 1
        rw [invPhase_eq_stdAddChar hk1c (a * h), ← stdAddChar_intCast_eq_e q (bZ * h)]
        congr 1; dsimp only [bZ, u1]; push_cast; rw [ZMod.natCast_zmod_val]; ring
      have hsumm : Summable (fun h : ℤ => 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)) := by
        set L : ℝ := (q : ℝ) / M
        have hLpos : 0 < L := div_pos hqpos hM
        have hs := (summable_schwartz_fourier_scaled dispPhiS hLpos).norm.mul_left L
        refine Summable.of_norm_bounded hs fun h => ?_
        rw [norm_mul]
        refine (mul_le_mul_of_nonneg_left (invPhase_norm_le_one q k₁ (a * h)) (norm_nonneg _)).trans ?_
        rw [mul_one]
        have harg : (h : ℝ) * M / (q : ℝ) = (h : ℝ) / L := by dsimp only [L]; rw [div_div_eq_mul_div]
        rw [harg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hLpos),
          ← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul]
      have hsp := hsumm.tsum_eq_add_tsum_ite (0 : ℤ)
      have h0 : 𝓕 (dispPhiS : ℝ → ℂ) (((0 : ℤ) : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * 0) =
          𝓕 (dispPhiS : ℝ → ℂ) 0 := by
        rw [mul_zero, invPhase_zero_right (by omega) hk1c]; simp
      rw [h0] at hsp
      have htail : (∑' h : ℤ, if h = 0 then 0 else
            𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)) =
          ∑' h : ℤ, if h ≠ 0 then
            𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
          else 0 := by
        refine tsum_congr fun h => by by_cases hh : h = 0 <;> simp [hh]
      rw [hsum_m, hsp, htail]; ring
    · rw [ite_eq_right hcond, ite_eq_right hcond, add_zero, mul_zero]
      have hempty : (Finset.Icc 1 R_M).filter (fun m : ℕ =>
          ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q) ∧ ((k₂ * m : ℕ) : ZMod q) = (a : ZMod q)) = ∅ := by
        ext m; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨_, h1, h2⟩
        have ⟨hk1, hk12, _⟩ := (mul_eq_pair_zmod_iff hqa).mp ⟨h1, h2⟩
        exact hcond ⟨hk1, hk12⟩
      rw [hempty, Finset.sum_empty, mul_zero]
  have hLHS_eq :
      (∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
        (α k₁ : ℂ) * (α k₂ : ℂ) *
          ∑ m ∈ (Finset.Icc 1 R_M).filter (fun m =>
              ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q) ∧ ((k₂ * m : ℕ) : ZMod q) = (a : ZMod q)),
            ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ)) =
      (((M / (q : ℝ)) : ℝ) : ℂ) *
        ((∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
            if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
              (α k₁ : ℂ) * (α k₂ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 else 0) +
         (∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
            if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
              (α k₁ : ℂ) * (α k₂ : ℂ) *
                ∑' h : ℤ, if h ≠ 0 then
                  𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h) else 0
            else 0)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ hk₂ => hinner k₁ hk₁ k₂ hk₂
  have hLHS_q :
      ((dispPhi ((q : ℝ) / Q) : ℂ)) *
        (∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
          (α k₁ : ℂ) * (α k₂ : ℂ) *
            ∑ m ∈ (Finset.Icc 1 R_M).filter (fun m =>
                ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q) ∧ ((k₂ * m : ℕ) : ZMod q) = (a : ZMod q)),
              ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ)) =
      (M : ℂ) * (((dispPhi ((q : ℝ) / Q) / (q : ℝ)) : ℝ) : ℂ) *
        ((∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
            if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
              (α k₁ : ℂ) * (α k₂ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 else 0) +
         (∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
            if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
              (α k₁ : ℂ) * (α k₂ : ℂ) *
                ∑' h : ℤ, if h ≠ 0 then
                  𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h) else 0
            else 0)) := by
    rw [hLHS_eq, ← mul_assoc]
    congr 1
    simp only [Complex.ofReal_div, Complex.ofReal_natCast]
    field_simp [hqC]
  have hS0_eq :
      (∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
          if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
            (α k₁ : ℂ) * (α k₂ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 else 0) =
      ((∫ t : ℝ, dispPhi t : ℝ) : ℂ) *
        ∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
          ((if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then α k₁ * α k₂ else 0 : ℝ) : ℂ) := by
    rw [hF0_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => by
      by_cases hc : k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q)
      · rw [ite_eq_left hc, ite_eq_left hc]; push_cast; ring
      · rw [ite_eq_right hc, ite_eq_right hc, Complex.ofReal_zero, mul_zero]
  change ((dispPhi ((q : ℝ) / Q) : ℂ)) * _ = _
  rw [hLHS_q, hS0_eq]
  simp only [Complex.ofReal_div, Complex.ofReal_natCast]
  ring

/-! ### 2. Diagonal bounds `stage1_S1_diag_bound` and `stage1_S1_h0_diag_bound` -/

/-- Diagonal (`k₁ = k₂`) bound BEFORE Poisson:
`|stage1S1Diag| ≤ C_δ * K * M * (K * M)^δ` whenever `2 * |a| < K * M`. -/
theorem stage1_S1_diag_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R_Q R_M : ℕ} {Q M K : ℝ} {Kset : Finset ℕ} {α : ℕ → ℝ} {a : ℤ},
        0 < Q → 1 ≤ K → 1 ≤ M → 2 * (a.natAbs : ℝ) < K * M →
        (∀ k ∈ Kset, K ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * K ∧ |α k| ≤ 1) →
        |stage1S1Diag R_Q R_M Q M Kset α a| ≤ C * K * M * (K * M) ^ δ := by
  obtain ⟨Cτ, hCτ, hτ⟩ := divisor_card_le_rpow hδ
  refine ⟨6 * Cτ * (6 : ℝ) ^ δ, by positivity, ?_⟩
  intro R_Q R_M Q M K Kset α a hQ hK1 hM1 haKM hKsub
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hnonneg : 0 ≤ stage1S1Diag R_Q R_M Q M Kset α a :=
    Finset.sum_nonneg fun q _ => mul_nonneg (dispPhi_nonneg _)
      (Finset.sum_nonneg fun k₁ _ => mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun m _ => dispPhi_nonneg _))
  rw [abs_of_nonneg hnonneg]
  set M_hi : ℕ := ⌊5 * M / 2⌋₊
  -- Swap `q` innermost; restrict `m` to `M / 2 ≤ m ≤ 5 * M / 2` where `dispPhi (m / M) ≠ 0`!
  have hrew : stage1S1Diag R_Q R_M Q M Kset α a =
      ∑ k₁ ∈ Kset, (α k₁) ^ 2 *
        ∑ m ∈ (Finset.Icc 1 R_M).filter (fun m : ℕ => M / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 5 * M / 2),
          dispPhi ((m : ℝ) / M) *
            ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q : ℕ => q.Coprime a.natAbs ∧ ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q)),
              dispPhi ((q : ℝ) / Q) := by
    unfold stage1S1Diag
    have h1 : ∀ q ∈ (Finset.Icc 1 R_Q).filter (fun q : ℕ => q.Coprime a.natAbs),
        dispPhi ((q : ℝ) / Q) * ∑ k₁ ∈ Kset, (α k₁) ^ 2 *
          ∑ m ∈ (Finset.Icc 1 R_M).filter (fun m : ℕ => ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q)),
            dispPhi ((m : ℝ) / M) =
        ∑ k₁ ∈ Kset, ∑ m ∈ (Finset.Icc 1 R_M).filter (fun m : ℕ => M / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 5 * M / 2),
          if ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q) then
            (α k₁) ^ 2 * dispPhi ((m : ℝ) / M) * dispPhi ((q : ℝ) / Q)
          else 0 := fun q _ => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [← mul_assoc, mul_comm (dispPhi _) _, mul_assoc, Finset.mul_sum]
      have hcut : (∑ m ∈ (Finset.Icc 1 R_M).filter (fun m : ℕ => ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q)),
            dispPhi ((q : ℝ) / Q) * dispPhi ((m : ℝ) / M)) =
          ∑ m ∈ (Finset.Icc 1 R_M).filter (fun m : ℕ => M / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 5 * M / 2),
            if ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q) then dispPhi ((q : ℝ) / Q) * dispPhi ((m : ℝ) / M) else 0 := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hmem : (m : ℝ) / M ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
        · have hbd : M / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 5 * M / 2 :=
            ⟨by linarith [(le_div_iff₀ hMpos).mp hmem.1], by linarith [(div_le_iff₀ hMpos).mp hmem.2]⟩
          rw [ite_eq_left hbd]
        · have hnbd : ¬ (M / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 5 * M / 2) := fun ⟨h1, h2⟩ =>
            hmem ⟨(le_div_iff₀ hMpos).mpr (by linarith), (div_le_iff₀ hMpos).mpr (by linarith)⟩
          rw [ite_eq_right hnbd, dispPhi_eq_zero_of_not_mem hmem, mul_zero, ite_self]
      rw [hcut, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => by
      by_cases hqa : q.Coprime a.natAbs <;> by_cases hkm : ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q)
      · rw [ite_eq_left hqa, ite_eq_left hkm, ite_eq_left ⟨hqa, hkm⟩]; ring
      · rw [ite_eq_left hqa, ite_eq_right hkm, ite_eq_right (fun h => hkm h.2)]
      · rw [ite_eq_right hqa, ite_eq_right (fun h => hqa h.1)]
      · rw [ite_eq_right hqa, ite_eq_right (fun h => hqa h.1)]
  rw [hrew]
  -- For each `(k₁, m)` in support, `q ∣ |k₁ * m - a|` with `1 ≤ |k₁ * m - a| ≤ 6 * K * M`!
  have hinner_q : ∀ k₁ ∈ Kset,
      ∀ m ∈ (Finset.Icc 1 R_M).filter (fun m : ℕ => M / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 5 * M / 2),
        (∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q : ℕ => q.Coprime a.natAbs ∧ ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q)),
            dispPhi ((q : ℝ) / Q)) ≤ Cτ * (6 : ℝ) ^ δ * (K * M) ^ δ := fun k₁ hk₁ m hm => by
    obtain ⟨_, hm_lo, hm_hi⟩ := Finset.mem_filter.mp hm
    set N : ℕ := (((k₁ * m : ℕ) : ℤ) - a).natAbs
    have hkm_gt : (a.natAbs : ℝ) < (k₁ : ℝ) * (m : ℝ) := by
      have h1 : K * (M / 2) ≤ (k₁ : ℝ) * (m : ℝ) :=
        mul_le_mul (hKsub k₁ hk₁).1 hm_lo (by positivity) (Nat.cast_nonneg k₁)
      linarith
    have hN_pos : 1 ≤ N := by
      have hne : ((k₁ * m : ℕ) : ℤ) - a ≠ 0 := by
        intro h0
        have heq : ((k₁ * m : ℕ) : ℤ) = a := sub_eq_zero.mp h0
        have habs : (k₁ * m : ℕ) = a.natAbs := by
          have := congrArg Int.natAbs heq
          rwa [Int.natAbs_natCast] at this
        have hR : (k₁ : ℝ) * (m : ℝ) = (a.natAbs : ℝ) := by exact_mod_cast habs
        linarith
      exact Int.natAbs_pos.mpr hne
    have hN_le : (N : ℝ) ≤ 6 * (K * M) := by
      have htri : (N : ℝ) ≤ (k₁ : ℝ) * (m : ℝ) + (a.natAbs : ℝ) := by
        have h1 : (((k₁ * m : ℕ) : ℤ) - a).natAbs ≤ (k₁ * m) + a.natAbs := by
          calc (((k₁ * m : ℕ) : ℤ) - a).natAbs
              = (((k₁ * m : ℕ) : ℤ) + (-a)).natAbs := by ring_nf
            _ ≤ ((k₁ * m : ℕ) : ℤ).natAbs + (-a).natAbs := Int.natAbs_add_le _ _
            _ = k₁ * m + a.natAbs := by rw [Int.natAbs_natCast, Int.natAbs_neg]
        exact_mod_cast h1
      have hprod : (k₁ : ℝ) * (m : ℝ) ≤ (2 * K) * (5 * M / 2) :=
        mul_le_mul (hKsub k₁ hk₁).2.1 hm_hi (Nat.cast_nonneg m) (by positivity)
      linarith
    have hsub_div : (Finset.Icc 1 R_Q).filter
          (fun q : ℕ => q.Coprime a.natAbs ∧ ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q)) ⊆ N.divisors := by
      intro q hq
      obtain ⟨_, _, hkm⟩ := Finset.mem_filter.mp hq
      have hdvdZ : (q : ℤ) ∣ ((k₁ * m : ℕ) : ℤ) - a := (int_dvd_sub_iff_zmod_eq q (k₁ * m) a).mpr hkm
      exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp hdvdZ, by omega⟩
    calc (∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q : ℕ => q.Coprime a.natAbs ∧ ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q)),
            dispPhi ((q : ℝ) / Q))
        ≤ ∑ _q ∈ (Finset.Icc 1 R_Q).filter (fun q : ℕ => q.Coprime a.natAbs ∧ ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q)),
            (1 : ℝ) := Finset.sum_le_sum fun q _ => dispPhi_le_one _
      _ = (((Finset.Icc 1 R_Q).filter (fun q : ℕ => q.Coprime a.natAbs ∧ ((k₁ * m : ℕ) : ZMod q) = (a : ZMod q))).card : ℝ) := by simp
      _ ≤ (N.divisors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub_div
      _ ≤ Cτ * (N : ℝ) ^ δ := hτ N hN_pos
      _ ≤ Cτ * (6 * (K * M)) ^ δ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le hδ.le) hCτ.le
      _ = Cτ * (6 : ℝ) ^ δ * (K * M) ^ δ := by rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
  have hKcard : (Kset.card : ℝ) ≤ 2 * K := by
    have hsub : Kset ⊆ Finset.Icc 1 ⌊2 * K⌋₊ := fun k hk =>
      Finset.mem_Icc.mpr ⟨by exact_mod_cast hK1.trans (hKsub k hk).1, Nat.le_floor (hKsub k hk).2.1⟩
    calc (Kset.card : ℝ) ≤ ((Finset.Icc 1 ⌊2 * K⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (⌊2 * K⌋₊ : ℝ) := by rw [Nat.card_Icc]; simp
      _ ≤ 2 * K := Nat.floor_le (by positivity)
  have hMcard : (((Finset.Icc 1 R_M).filter (fun m : ℕ => M / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 5 * M / 2)).card : ℝ) ≤ 3 * M := by
    have hsub : (Finset.Icc 1 R_M).filter (fun m : ℕ => M / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 5 * M / 2) ⊆ Finset.Icc 1 M_hi := fun m hm => by
      obtain ⟨hmI, _, hmhi⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmI).1, Nat.le_floor hmhi⟩
    calc _ ≤ ((Finset.Icc 1 M_hi).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (M_hi : ℝ) := by rw [Nat.card_Icc]; simp
      _ ≤ 5 * M / 2 := Nat.floor_le (by positivity)
      _ ≤ 3 * M := by linarith
  calc _ ≤ ∑ k₁ ∈ Kset, (1 : ℝ) *
          ∑ m ∈ (Finset.Icc 1 R_M).filter (fun m : ℕ => M / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 5 * M / 2),
            (1 : ℝ) * (Cτ * (6 : ℝ) ^ δ * (K * M) ^ δ) := by
        refine Finset.sum_le_sum fun k₁ hk₁ => ?_
        have hα2 : (α k₁) ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith [(hKsub k₁ hk₁).2.2, abs_nonneg (α k₁)]
        refine mul_le_mul hα2 ?_ (Finset.sum_nonneg fun m _ => mul_nonneg (dispPhi_nonneg _)
          (Finset.sum_nonneg fun q _ => dispPhi_nonneg _)) zero_le_one
        refine Finset.sum_le_sum fun m hm =>
          mul_le_mul (dispPhi_le_one _) (hinner_q k₁ hk₁ m hm) (Finset.sum_nonneg fun _ _ => dispPhi_nonneg _) zero_le_one
    _ = (Kset.card : ℝ) * (((Finset.Icc 1 R_M).filter (fun m : ℕ => M / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 5 * M / 2)).card : ℝ) *
          (Cτ * (6 : ℝ) ^ δ * (K * M) ^ δ) := by
        simp only [one_mul, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 * K) * (3 * M) * (Cτ * (6 : ℝ) ^ δ * (K * M) ^ δ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hKcard hMcard (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = 6 * Cτ * (6 : ℝ) ^ δ * K * M * (K * M) ^ δ := by ring

/-- Diagonal `h = 0` bound: `|stage1S1H0Diag| ≤ 10 * (∫ dispPhi) * K * M`. -/
theorem stage1_S1_h0_diag_bound {R_Q : ℕ} {Q M K : ℝ} {Kset : Finset ℕ} {α : ℕ → ℝ} {a : ℤ}
    (hQ1 : 1 ≤ Q) (hK1 : 1 ≤ K) (hM : 0 < M)
    (hKsub : ∀ k ∈ Kset, K ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * K ∧ |α k| ≤ 1) :
    |stage1S1H0Diag R_Q Q M Kset α a| ≤ 10 * (∫ t : ℝ, dispPhi t) * K * M := by
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hI_nn : 0 ≤ ∫ t : ℝ, dispPhi t := fourier_dispPhiS_zero_eq_real.2
  have hnn : 0 ≤ stage1S1H0Diag R_Q Q M Kset α a := by
    unfold stage1S1H0Diag
    exact mul_nonneg (mul_nonneg hM.le hI_nn) (Finset.sum_nonneg fun q _ =>
      mul_nonneg (div_nonneg (dispPhi_nonneg _) (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [abs_of_nonneg hnn]
  unfold stage1S1H0Diag
  have hKcard : (Kset.card : ℝ) ≤ 2 * K := by
    have hsub : Kset ⊆ Finset.Icc 1 ⌊2 * K⌋₊ := fun k hk =>
      Finset.mem_Icc.mpr ⟨by exact_mod_cast hK1.trans (hKsub k hk).1, Nat.le_floor (hKsub k hk).2.1⟩
    calc (Kset.card : ℝ) ≤ ((Finset.Icc 1 ⌊2 * K⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (⌊2 * K⌋₊ : ℝ) := by rw [Nat.card_Icc]; simp
      _ ≤ 2 * K := Nat.floor_le (by positivity)
  set Q_supp : Finset ℕ := (Finset.Icc 1 R_Q).filter (fun q => Q / 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 5 * Q / 2)
  have hQcard : (Q_supp.card : ℝ) ≤ 5 * Q / 2 := by
    have hsub : Q_supp ⊆ Finset.Icc 1 ⌊5 * Q / 2⌋₊ := fun q hq => by
      obtain ⟨hqI, _, hqhi⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hqI).1, Nat.le_floor hqhi⟩
    calc (Q_supp.card : ℝ) ≤ ((Finset.Icc 1 ⌊5 * Q / 2⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (⌊5 * Q / 2⌋₊ : ℝ) := by rw [Nat.card_Icc]; simp
      _ ≤ 5 * Q / 2 := Nat.floor_le (by positivity)
  have hterm : ∀ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
      (dispPhi ((q : ℝ) / Q) / (q : ℝ)) * ∑ k₁ ∈ Kset.filter (fun k => k.Coprime q), (α k₁) ^ 2 ≤
        if q ∈ Q_supp then (2 / Q) * (2 * K) else 0 := fun q hq => by
    have hqI : q ∈ Finset.Icc 1 R_Q := (Finset.mem_filter.mp hq).1
    by_cases hmem : (q : ℝ) / Q ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
    · have hq_lo : Q / 2 ≤ (q : ℝ) := by linarith [(le_div_iff₀ hQpos).mp hmem.1]
      have hq_hi : (q : ℝ) ≤ 5 * Q / 2 := by linarith [(div_le_iff₀ hQpos).mp hmem.2]
      rw [ite_eq_left (Finset.mem_filter.mpr ⟨hqI, hq_lo, hq_hi⟩)]
      have h1 : dispPhi ((q : ℝ) / Q) / (q : ℝ) ≤ 2 / Q := by
        calc dispPhi ((q : ℝ) / Q) / (q : ℝ) ≤ 1 / (Q / 2) :=
              div_le_div₀ zero_le_one (dispPhi_le_one _) (by positivity) hq_lo
          _ = 2 / Q := by ring
      have h2 : ∑ k₁ ∈ Kset.filter (fun k => k.Coprime q), (α k₁) ^ 2 ≤ 2 * K := by
        calc ∑ k₁ ∈ Kset.filter (fun k => k.Coprime q), (α k₁) ^ 2
            ≤ ∑ _k₁ ∈ Kset.filter (fun k => k.Coprime q), (1 : ℝ) :=
              Finset.sum_le_sum fun k₁ hk₁ => by
                rw [← sq_abs]; nlinarith [(hKsub k₁ (Finset.mem_filter.mp hk₁).1).2.2, abs_nonneg (α k₁)]
          _ = ((Kset.filter (fun k => k.Coprime q)).card : ℝ) := by simp
          _ ≤ (Kset.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
          _ ≤ 2 * K := hKcard
      exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    · rw [dispPhi_eq_zero_of_not_mem hmem, zero_div, zero_mul]
      split_ifs <;> positivity
  have hsum_q : (∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
      (dispPhi ((q : ℝ) / Q) / (q : ℝ)) * ∑ k₁ ∈ Kset.filter (fun k => k.Coprime q), (α k₁) ^ 2) ≤ 10 * K := by
    calc _ ≤ ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
            if q ∈ Q_supp then (2 / Q) * (2 * K) else 0 := Finset.sum_le_sum hterm
      _ ≤ ∑ _q ∈ Q_supp, ((2 / Q) * (2 * K)) := by
          rw [← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => (Finset.mem_filter.mp hq).2) (fun _ _ _ => by positivity)
      _ = (Q_supp.card : ℝ) * ((2 / Q) * (2 * K)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (5 * Q / 2) * ((2 / Q) * (2 * K)) := mul_le_mul_of_nonneg_right hQcard (by positivity)
      _ = 10 * K := by field_simp [hQpos.ne']; ring
  calc M * (∫ t : ℝ, dispPhi t) * _
      ≤ M * (∫ t : ℝ, dispPhi t) * (10 * K) := mul_le_mul_of_nonneg_left hsum_q (mul_nonneg hM.le hI_nn)
    _ = 10 * (∫ t : ℝ, dispPhi t) * K * M := by ring

/-! ### 3. Character orthogonality and `S₁(h = 0) - M₀` bound -/

/-- Exact character orthogonality for `‖∑_k α_k χ(k)‖^2` over `χ : DirichletCharacter ℂ q`. -/
theorem char_orthog_sq_sum_eq {q : ℕ} [NeZero q] (Kset : Finset ℕ) (α : ℕ → ℝ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ k ∈ Kset, (α k : ℂ) * χ (k : ZMod q)‖ ^ 2) =
      (Nat.totient q : ℝ) *
        ∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset,
          if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then α k₁ * α k₂ else 0 := by
  -- Prove the equality in `ℂ`, then take `Complex.ofReal_injective`!
  apply Complex.ofReal_injective
  push_cast
  have hnorm_sq : ∀ χ : DirichletCharacter ℂ q,
      ((‖∑ k ∈ Kset, (α k : ℂ) * χ (k : ZMod q)‖ ^ 2 : ℝ) : ℂ) =
      (∑ k₁ ∈ Kset, (α k₁ : ℂ) * χ (k₁ : ZMod q)) *
        ∑ k₂ ∈ Kset, (α k₂ : ℂ) * starRingEnd ℂ (χ (k₂ : ZMod q)) := fun χ => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum]
    congr 1; refine Finset.sum_congr rfl fun k₂ _ => by rw [map_mul, Complex.conj_ofReal]
  have hL_rew : (∑ χ : DirichletCharacter ℂ q, ((‖∑ k ∈ Kset, (α k : ℂ) * χ (k : ZMod q)‖ : ℂ) ^ 2)) =
      ∑ χ : DirichletCharacter ℂ q,
        (∑ k₁ ∈ Kset, (α k₁ : ℂ) * χ (k₁ : ZMod q)) *
          ∑ k₂ ∈ Kset, (α k₂ : ℂ) * starRingEnd ℂ (χ (k₂ : ZMod q)) :=
    Finset.sum_congr rfl fun χ _ => by simpa only [Complex.ofReal_pow] using hnorm_sq χ
  rw [hL_rew]
  have hexp : ∀ χ : DirichletCharacter ℂ q,
      (∑ k₁ ∈ Kset, (α k₁ : ℂ) * χ (k₁ : ZMod q)) *
        (∑ k₂ ∈ Kset, (α k₂ : ℂ) * starRingEnd ℂ (χ (k₂ : ZMod q))) =
      ∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset,
        (α k₁ : ℂ) * (α k₂ : ℂ) * (χ (k₁ : ZMod q) * starRingEnd ℂ (χ (k₂ : ZMod q))) := fun χ => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => by ring
  simp_rw [hexp]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  rw [← Finset.mul_sum]
  -- Evaluate `∑ χ, χ k₁ * conj (χ k₂)` using `DirichletCharacter.sum_char_inv_mul_char_eq`!
  have horth : (∑ χ : DirichletCharacter ℂ q, χ (k₁ : ZMod q) * starRingEnd ℂ (χ (k₂ : ZMod q))) =
      if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then (Nat.totient q : ℂ) else 0 := by
    by_cases hk2 : k₂.Coprime q
    · have hu2 : IsUnit (k₂ : ZMod q) := (ZMod.isUnit_iff_coprime k₂ q).mpr hk2
      have hconj : ∀ χ : DirichletCharacter ℂ q, starRingEnd ℂ (χ (k₂ : ZMod q)) = χ ((k₂ : ZMod q)⁻¹) := fun χ => by
        have hu2' := hu2
        obtain ⟨u2, hu2_eq⟩ := hu2'
        have hmul1 : χ (k₂ : ZMod q) * χ ((k₂ : ZMod q)⁻¹) = 1 := by
          rw [← map_mul, ZMod.mul_inv_of_unit _ hu2, map_one]
        have hnorm1 : ‖χ (k₂ : ZMod q)‖ = 1 := by
          have hpow : (χ (k₂ : ZMod q)) ^ (Fintype.card (ZMod q)ˣ) = 1 := by
            rw [← map_pow, ← hu2_eq, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
          have hn := congrArg norm hpow
          rw [norm_pow, norm_one] at hn
          have hcard : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
          exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hcard.ne').mp hn
        have hmc : χ (k₂ : ZMod q) * starRingEnd ℂ (χ (k₂ : ZMod q)) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]; norm_num
        have hne0 : χ (k₂ : ZMod q) ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hmul1; exact zero_ne_one hmul1
        exact mul_left_cancel₀ hne0 (hmc.trans hmul1.symm)
      have hsum_eq : (∑ χ : DirichletCharacter ℂ q, χ (k₁ : ZMod q) * starRingEnd ℂ (χ (k₂ : ZMod q))) =
          ∑ χ : DirichletCharacter ℂ q, χ ((k₂ : ZMod q)⁻¹) * χ (k₁ : ZMod q) :=
        Finset.sum_congr rfl fun χ _ => by rw [hconj χ, mul_comm]
      rw [hsum_eq, DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) hu2 (k₁ : ZMod q)]
      by_cases heq : (k₁ : ZMod q) = (k₂ : ZMod q)
      · have hk1 : k₁.Coprime q := (ZMod.isUnit_iff_coprime k₁ q).mp (heq ▸ hu2)
        rw [ite_eq_left heq.symm, ite_eq_left ⟨hk1, heq⟩]
      · rw [ite_eq_right (Ne.symm heq), ite_eq_right (fun h => heq h.2)]
    · have hnot : ¬ (k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q)) := fun ⟨hk1, heq⟩ =>
        hk2 ((ZMod.isUnit_iff_coprime k₂ q).mp (heq ▸ (ZMod.isUnit_iff_coprime k₁ q).mpr hk1))
      rw [ite_eq_right hnot]
      refine Finset.sum_eq_zero fun χ _ => ?_
      have h0 : χ (k₂ : ZMod q) = 0 := MulChar.map_nonunit _ fun hu => hk2 ((ZMod.isUnit_iff_coprime k₂ q).mp hu)
      rw [h0, map_zero, mul_zero]
  rw [horth]
  by_cases hc : k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q)
  · rw [ite_eq_left hc, ite_eq_left hc, Complex.ofReal_mul]; ring
  · rw [ite_eq_right hc, ite_eq_right hc, Complex.ofReal_zero]; ring

/-- Exact identity expressing `stage1S1H0 - stage1M0` as the non-principal character second moment! -/
theorem stage1_S1_h0_sub_M0_eq_chars (R_Q : ℕ) (Q M : ℝ) (Kset : Finset ℕ) (α : ℕ → ℝ) (a : ℤ) :
    stage1S1H0 R_Q Q M Kset α a - stage1M0 R_Q Q M Kset α a =
      M * (∫ t : ℝ, dispPhi t) *
        ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
          (dispPhi ((q : ℝ) / Q) / ((q : ℝ) * (Nat.totient q : ℝ))) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
              ‖∑ k ∈ Kset, (α k : ℂ) * χ (k : ZMod q)‖ ^ 2 := by
  unfold stage1S1H0 stage1M0
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun q hq => ?_
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  let : NeZero q := ⟨by omega⟩
  have hφpos : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
  have horth := char_orthog_sq_sum_eq (q := q) Kset α
  have hsplit : (∑ χ : DirichletCharacter ℂ q, ‖∑ k ∈ Kset, (α k : ℂ) * χ (k : ZMod q)‖ ^ 2) =
      ‖∑ k ∈ Kset, (α k : ℂ) * (1 : DirichletCharacter ℂ q) (k : ZMod q)‖ ^ 2 +
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ‖∑ k ∈ Kset, (α k : ℂ) * χ (k : ZMod q)‖ ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q))]
    congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext χ; simp [Finset.mem_erase]
  have hprinc : ‖∑ k ∈ Kset, (α k : ℂ) * (1 : DirichletCharacter ℂ q) (k : ZMod q)‖ ^ 2 =
      (∑ k ∈ Kset.filter (fun k => k.Coprime q), α k) ^ 2 := by
    have h1 : (∑ k ∈ Kset, (α k : ℂ) * (1 : DirichletCharacter ℂ q) (k : ZMod q)) =
        ((∑ k ∈ Kset.filter (fun k => k.Coprime q), α k : ℝ) : ℂ) := by
      rw [Finset.sum_filter]; push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hc : k.Coprime q
      · rw [ite_eq_left hc, MulChar.one_apply ((ZMod.isUnit_iff_coprime k q).mpr hc), mul_one]
      · rw [ite_eq_right hc, MulChar.map_nonunit _ (fun hu => hc ((ZMod.isUnit_iff_coprime k q).mp hu)),
          mul_zero, Complex.ofReal_zero]
    rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsub : (∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset,
        if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then α k₁ * α k₂ else 0) =
      (1 / (Nat.totient q : ℝ)) *
        ((∑ k ∈ Kset.filter (fun k => k.Coprime q), α k) ^ 2 +
         ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ‖∑ k ∈ Kset, (α k : ℂ) * χ (k : ZMod q)‖ ^ 2) := by
    rw [← hprinc, ← hsplit, horth]; field_simp [hφpos.ne']
  rw [hsub]
  field_simp [hφpos.ne']; ring

/-- Supermultiplicativity of Euler's totient: `φ(a) * φ(b) ≤ φ(a * b)`. -/
theorem totient_mul_ge (a b : ℕ) : a.totient * b.totient ≤ (a * b).totient := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have hpf : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors := Nat.primeFactors_mul ha hb
  have hpa := Nat.totient_mul_prod_primeFactors a
  have hpb := Nat.totient_mul_prod_primeFactors b
  have hpab := Nat.totient_mul_prod_primeFactors (a * b)
  rw [hpf] at hpab
  have h1 : (∏ p ∈ a.primeFactors ∪ b.primeFactors, p) * (∏ p ∈ a.primeFactors ∩ b.primeFactors, p) =
      (∏ p ∈ a.primeFactors, p) * (∏ p ∈ b.primeFactors, p) := Finset.prod_union_inter
  have h2 : (∏ p ∈ a.primeFactors ∪ b.primeFactors, (p - 1)) * (∏ p ∈ a.primeFactors ∩ b.primeFactors, (p - 1)) =
      (∏ p ∈ a.primeFactors, (p - 1)) * (∏ p ∈ b.primeFactors, (p - 1)) := Finset.prod_union_inter
  have hpos1 : 0 < ∏ p ∈ a.primeFactors ∪ b.primeFactors, p :=
    Finset.prod_pos fun p hp => by
      rcases Finset.mem_union.mp hp with h | h <;> exact (Nat.prime_of_mem_primeFactors h).pos
  have hpos2 : 0 < ∏ p ∈ a.primeFactors ∩ b.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos
  have hle_inter : ∏ p ∈ a.primeFactors ∩ b.primeFactors, (p - 1) ≤
      ∏ p ∈ a.primeFactors ∩ b.primeFactors, p :=
    Finset.prod_le_prod fun p _ => Nat.sub_le p 1
  have hmul_le : (a.totient * b.totient) *
        ((∏ p ∈ a.primeFactors ∪ b.primeFactors, p) * (∏ p ∈ a.primeFactors ∩ b.primeFactors, p)) ≤
      (a * b).totient *
        ((∏ p ∈ a.primeFactors ∪ b.primeFactors, p) * (∏ p ∈ a.primeFactors ∩ b.primeFactors, p)) := by
    calc (a.totient * b.totient) *
            ((∏ p ∈ a.primeFactors ∪ b.primeFactors, p) * (∏ p ∈ a.primeFactors ∩ b.primeFactors, p))
        = (a.totient * ∏ p ∈ a.primeFactors, p) * (b.totient * ∏ p ∈ b.primeFactors, p) := by rw [h1]; ring
      _ = (a * ∏ p ∈ a.primeFactors, (p - 1)) * (b * ∏ p ∈ b.primeFactors, (p - 1)) := by rw [hpa, hpb]
      _ = (a * b * ∏ p ∈ a.primeFactors ∪ b.primeFactors, (p - 1)) *
            (∏ p ∈ a.primeFactors ∩ b.primeFactors, (p - 1)) := by
            have := congrArg (fun t => a * b * t) h2; linarith
      _ = ((a * b).totient * ∏ p ∈ a.primeFactors ∪ b.primeFactors, p) *
            (∏ p ∈ a.primeFactors ∩ b.primeFactors, (p - 1)) := by rw [← hpab]
      _ ≤ ((a * b).totient * ∏ p ∈ a.primeFactors ∪ b.primeFactors, p) *
            (∏ p ∈ a.primeFactors ∩ b.primeFactors, p) := Nat.mul_le_mul_left _ hle_inter
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hmul_le (Nat.mul_pos hpos1 hpos2)

/-- Number of Dirichlet characters modulo `r` equals `φ(r)`. -/
theorem card_dirichletCharacter_eq_totient {r : ℕ} [NeZero r] :
    ((Finset.univ : Finset (DirichletCharacter ℂ r)).card : ℝ) = (Nat.totient r : ℝ) := by
  have h := char_orthog_sq_sum_eq (q := r) ({1} : Finset ℕ) (fun _ => 1)
  simp only [Finset.sum_singleton, Complex.ofReal_one, one_mul, Nat.cast_one, map_one,
    norm_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.coprime_one_left_eq_true,
    true_and, ite_true] at h
  exact h

/-- Reindexing step for large conductors (`r > F₀`): swaps `q_cof = q / r` outside `r`. -/
private theorem stage1_S1_h0_partB_reidx {F₀ Q_hi : ℕ} {Q : ℝ} (hQpos : 0 < Q) (hF0 : 1 ≤ F₀)
    (F_pair : ℕ → ℕ → ℝ) (hF_nn : ∀ r q_cof, 0 ≤ F_pair r q_cof) :
    (∑ q ∈ (Finset.Icc 1 Q_hi).filter (fun q : ℕ => Q / 2 ≤ (q : ℝ)),
        (1 / ((q : ℝ) * (Nat.totient q : ℝ))) *
          ∑ r ∈ (q.divisors.filter (2 ≤ ·)).filter (fun r => ¬ r ≤ F₀), F_pair r (q / r)) ≤
      (4 / Q ^ 2) * ∑ q_cof ∈ Finset.Icc 1 (Q_hi / F₀), ((q_cof : ℝ) / (Nat.totient q_cof : ℝ)) *
        ∑ r ∈ Finset.Icc 1 (Q_hi / q_cof), ((r : ℝ) / (Nat.totient r : ℝ)) * F_pair r q_cof := by
  set Q_supp : Finset ℕ := (Finset.Icc 1 Q_hi).filter (fun q : ℕ => Q / 2 ≤ (q : ℝ))
  have hpt_q : ∀ q ∈ Q_supp,
      (1 / ((q : ℝ) * (Nat.totient q : ℝ))) *
        (∑ r ∈ (q.divisors.filter (2 ≤ ·)).filter (fun r => ¬ r ≤ F₀), F_pair r (q / r)) ≤
      ∑ q_cof ∈ Finset.Icc 1 (Q_hi / F₀),
        if q_cof ∣ q ∧ q / q_cof ≤ Q_hi / q_cof then
          (4 / Q ^ 2) * ((q_cof : ℝ) / (Nat.totient q_cof : ℝ)) *
            (((q / q_cof : ℕ) : ℝ) / (Nat.totient (q / q_cof) : ℝ)) * F_pair (q / q_cof) q_cof
        else 0 := fun q hq => by
    obtain ⟨hqI, hq_lo⟩ := Finset.mem_filter.mp hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
    have hq_hi : q ≤ Q_hi := (Finset.mem_Icc.mp hqI).2
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    rw [Finset.mul_sum]
    set S_r := (q.divisors.filter (2 ≤ ·)).filter (fun r => ¬ r ≤ F₀)
    set S_c := (Finset.Icc 1 (Q_hi / F₀)).filter (fun q_cof => q_cof ∣ q ∧ q / q_cof ≤ Q_hi / q_cof)
    rw [← Finset.sum_filter]
    have hmaps : ∀ r ∈ S_r, q / r ∈ S_c := fun r hr => by
      obtain ⟨hr2, hrF⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrd, hr2'⟩ := Finset.mem_filter.mp hr2
      have hrdvd : r ∣ q := Nat.dvd_of_mem_divisors hrd
      have hmul : r * (q / r) = q := Nat.mul_div_cancel' hrdvd
      have hc1 : 1 ≤ q / r := Nat.div_pos (Nat.le_of_dvd (by omega) hrdvd) (by omega)
      have hc_hi : q / r ≤ Q_hi / F₀ := (Nat.le_div_iff_mul_le hF0).mpr (by
        have h1 : (q / r) * F₀ ≤ (q / r) * r := Nat.mul_le_mul_left _ (by omega)
        have h2 : (q / r) * r = q := by rw [mul_comm]; exact hmul
        omega)
      have hcdvd : q / r ∣ q := ⟨r, by linarith⟩
      have hqdiv : q / (q / r) = r := by
        calc q / (q / r) = ((q / r) * r) / (q / r) := by rw [mul_comm, hmul]
          _ = r := Nat.mul_div_cancel_left r (lt_of_lt_of_le zero_lt_one hc1)
      have hr_le : r ≤ Q_hi / (q / r) := (Nat.le_div_iff_mul_le hc1).mpr (by linarith)
      have hmem_le : q / (q / r) ≤ Q_hi / (q / r) := by rw [hqdiv]; exact hr_le
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc1, hc_hi⟩, hcdvd, hmem_le⟩
    have hinj : Set.InjOn (fun r => q / r) (S_r : Set ℕ) := fun r₁ hr₁ r₂ hr₂ hEq => by
      dsimp only at hEq
      have h1 : r₁ ∣ q := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).1).1
      have h2 : r₂ ∣ q := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_filter.mp hr₂).1).1
      have hr1_2 : 2 ≤ r₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).1).2
      have hm1 : r₁ * (q / r₁) = q := Nat.mul_div_cancel' h1
      have hm2 : r₂ * (q / r₂) = q := Nat.mul_div_cancel' h2
      have hpos : 0 < q / r₁ := Nat.div_pos (Nat.le_of_dvd (by omega) h1) (by omega)
      rw [hEq] at hm1 hpos
      exact Nat.eq_of_mul_eq_mul_right hpos (hm1.trans hm2.symm)
    have hterm_le : ∀ r ∈ S_r,
        (1 / ((q : ℝ) * (Nat.totient q : ℝ))) * F_pair r (q / r) ≤
        (4 / Q ^ 2) * (((q / r : ℕ) : ℝ) / (Nat.totient (q / r) : ℝ)) *
          (((q / (q / r) : ℕ) : ℝ) / (Nat.totient (q / (q / r)) : ℝ)) * F_pair (q / (q / r)) (q / r) := fun r hr => by
      have hrdvd : r ∣ q := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
      have hr2 : 2 ≤ r := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
      have hmul : r * (q / r) = q := Nat.mul_div_cancel' hrdvd
      have hc1 : 1 ≤ q / r := Nat.div_pos (Nat.le_of_dvd (by omega) hrdvd) (by omega)
      have hqdiv : q / (q / r) = r := by
        calc q / (q / r) = ((q / r) * r) / (q / r) := by rw [mul_comm, hmul]
          _ = r := Nat.mul_div_cancel_left r (lt_of_lt_of_le zero_lt_one hc1)
      rw [hqdiv]
      refine mul_le_mul_of_nonneg_right ?_ (hF_nn r (q / r))
      have hφ_ge : (Nat.totient r : ℝ) * (Nat.totient (q / r) : ℝ) ≤ (Nat.totient q : ℝ) := by
        have h := totient_mul_ge r (q / r); rw [hmul] at h; exact_mod_cast h
      have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcpos : (0 : ℝ) < ((q / r : ℕ) : ℝ) := Nat.cast_pos.mpr hc1
      have hφr : (0 : ℝ) < (Nat.totient r : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
      have hφc : (0 : ℝ) < (Nat.totient (q / r) : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hc1)
      have hqR : (r : ℝ) * ((q / r : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast hmul
      have hq2 : Q ^ 2 / 4 ≤ (q : ℝ) ^ 2 := by nlinarith
      calc 1 / ((q : ℝ) * (Nat.totient q : ℝ))
          ≤ 1 / ((q : ℝ) * ((Nat.totient r : ℝ) * (Nat.totient (q / r) : ℝ))) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hφ_ge hqpos.le)
        _ = (1 / (q : ℝ) ^ 2) * (((q / r : ℕ) : ℝ) / (Nat.totient (q / r) : ℝ)) *
              ((r : ℝ) / (Nat.totient r : ℝ)) := by
            rw [← hqR]; field_simp [hrpos.ne', hcpos.ne', hφr.ne', hφc.ne']
        _ ≤ (4 / Q ^ 2) * (((q / r : ℕ) : ℝ) / (Nat.totient (q / r) : ℝ)) *
              ((r : ℝ) / (Nat.totient r : ℝ)) := by
            have h1 : 1 / (q : ℝ) ^ 2 ≤ 4 / Q ^ 2 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
    let G_c : ℕ → ℝ := fun q_cof =>
      (4 / Q ^ 2) * ((q_cof : ℝ) / (Nat.totient q_cof : ℝ)) *
        (((q / q_cof : ℕ) : ℝ) / (Nat.totient (q / q_cof) : ℝ)) * F_pair (q / q_cof) q_cof
    calc ∑ r ∈ S_r, (1 / ((q : ℝ) * (Nat.totient q : ℝ))) * F_pair r (q / r)
        ≤ ∑ r ∈ S_r, G_c (q / r) := Finset.sum_le_sum hterm_le
      _ = ∑ q_cof ∈ S_r.image (fun r => q / r), G_c q_cof :=
          (Finset.sum_image (f := G_c) (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ q_cof ∈ S_c, G_c q_cof :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr hmaps)
            (fun c _ _ => mul_nonneg (by positivity) (hF_nn _ _))
  calc _ ≤ ∑ q ∈ Q_supp, ∑ q_cof ∈ Finset.Icc 1 (Q_hi / F₀),
            if q_cof ∣ q ∧ q / q_cof ≤ Q_hi / q_cof then
              (4 / Q ^ 2) * ((q_cof : ℝ) / (Nat.totient q_cof : ℝ)) *
                (((q / q_cof : ℕ) : ℝ) / (Nat.totient (q / q_cof) : ℝ)) * F_pair (q / q_cof) q_cof
            else 0 := Finset.sum_le_sum hpt_q
    _ = ∑ q_cof ∈ Finset.Icc 1 (Q_hi / F₀), ∑ q ∈ Q_supp,
            if q_cof ∣ q ∧ q / q_cof ≤ Q_hi / q_cof then
              (4 / Q ^ 2) * ((q_cof : ℝ) / (Nat.totient q_cof : ℝ)) *
                (((q / q_cof : ℕ) : ℝ) / (Nat.totient (q / q_cof) : ℝ)) * F_pair (q / q_cof) q_cof
            else 0 := Finset.sum_comm
    _ ≤ ∑ q_cof ∈ Finset.Icc 1 (Q_hi / F₀),
            (4 / Q ^ 2) * ((q_cof : ℝ) / (Nat.totient q_cof : ℝ)) *
              ∑ r ∈ Finset.Icc 1 (Q_hi / q_cof), ((r : ℝ) / (Nat.totient r : ℝ)) * F_pair r q_cof := by
          refine Finset.sum_le_sum fun q_cof hqc => ?_
          have hqc1 : 1 ≤ q_cof := (Finset.mem_Icc.mp hqc).1
          rw [← Finset.sum_filter, Finset.mul_sum]
          set T_q := Q_supp.filter (fun q => q_cof ∣ q ∧ q / q_cof ≤ Q_hi / q_cof)
          have hmaps : ∀ q ∈ T_q, q / q_cof ∈ Finset.Icc 1 (Q_hi / q_cof) := fun q hq => by
            obtain ⟨hqS, hdvd, hle⟩ := Finset.mem_filter.mp hq
            have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hqS).1).1
            have hr1 : 1 ≤ q / q_cof := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hqc1
            exact Finset.mem_Icc.mpr ⟨hr1, hle⟩
          have hinj : Set.InjOn (fun q => q / q_cof) (T_q : Set ℕ) := fun q₁ hq₁ q₂ hq₂ hEq => by
            dsimp only at hEq
            have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hq₁).2.1
            have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hq₂).2.1
            rw [← h1, ← h2, hEq]
          let H_r : ℕ → ℝ := fun r =>
            (4 / Q ^ 2) * ((q_cof : ℝ) / (Nat.totient q_cof : ℝ)) * (((r : ℝ) / (Nat.totient r : ℝ)) * F_pair r q_cof)
          have heq_img : (∑ q ∈ T_q, (4 / Q ^ 2) * ((q_cof : ℝ) / (Nat.totient q_cof : ℝ)) *
                  (((q / q_cof : ℕ) : ℝ) / (Nat.totient (q / q_cof) : ℝ)) * F_pair (q / q_cof) q_cof) =
              ∑ r ∈ T_q.image (fun q => q / q_cof), H_r r := by
            rw [Finset.sum_image (f := H_r) (fun a ha b hb h => hinj ha hb h)]
            refine Finset.sum_congr rfl fun q _ => by dsimp only [H_r]; ring
          rw [heq_img]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
            (fun r _ _ => mul_nonneg (by positivity) (mul_nonneg (by positivity) (hF_nn r q_cof)))
    _ = (4 / Q ^ 2) * ∑ q_cof ∈ Finset.Icc 1 (Q_hi / F₀), ((q_cof : ℝ) / (Nat.totient q_cof : ℝ)) *
          ∑ r ∈ Finset.Icc 1 (Q_hi / q_cof), ((r : ℝ) / (Nat.totient r : ℝ)) * F_pair r q_cof := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring

/-- Large-conductor (`r > F₀`) part of `stage1_S1_h0_sub_M0_bound`, using
`multiplicative_large_sieve_Icc` after swapping `q_cof = q / r` outside. -/
private theorem stage1_S1_h0_partB_bound {δ Cφ Cτ : ℝ} (hδ : 0 < δ) (hCφ : 0 < Cφ) (hCτ : 0 < Cτ)
    (hsum_φ : ∀ N : ℕ, 1 ≤ N → ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (Nat.totient n : ℝ) ≤ Cφ * (N : ℝ) ^ δ)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ Cτ * (n : ℝ) ^ δ)
    {F₀ : ℕ} {Q K : ℝ} {Kset : Finset ℕ} {α : ℕ → ℝ}
    (hQ1 : 1 ≤ Q) (hK1 : 1 ≤ K) (hF0 : 1 ≤ F₀)
    (hKsub : ∀ k ∈ Kset, K ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * K ∧ |α k| ≤ 1) :
    (∑ q ∈ (Finset.Icc 1 ⌊5 * Q / 2⌋₊).filter (fun q : ℕ => Q / 2 ≤ (q : ℝ)),
        (1 / ((q : ℝ) * (Nat.totient q : ℝ))) *
          ∑ r ∈ (q.divisors.filter (2 ≤ ·)).filter (fun r => ¬ r ≤ F₀),
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
              ‖∑ k ∈ Kset.filter (fun k => k.Coprime (q / r)), (α k : ℂ) * ψ (k : ZMod r)‖ ^ 2) ≤
      (600 * (Cφ + Cτ) * (3 : ℝ) ^ δ) * (K ^ 2 / Q) * Q ^ δ * (1 / (F₀ : ℝ) + Q / K) := by
  set Q_hi : ℕ := ⌊5 * Q / 2⌋₊
  let F_pair : ℕ → ℕ → ℝ := fun r q_cof =>
    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
      ‖∑ k ∈ Kset.filter (fun k => k.Coprime q_cof), (α k : ℂ) * ψ (k : ZMod r)‖ ^ 2
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hF0pos : (0 : ℝ) < (F₀ : ℝ) := Nat.cast_pos.mpr hF0
  have hQhi_ge1 : 1 ≤ Q_hi := (Nat.one_le_floor_iff _).mpr (by linarith)
  have hQhi_le : (Q_hi : ℝ) ≤ 3 * Q := (Nat.floor_le (by positivity)).trans (by linarith)
  have hF_nn : ∀ r q_cof, 0 ≤ F_pair r q_cof := fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hreidx := stage1_S1_h0_partB_reidx (Q_hi := Q_hi) hQpos hF0 F_pair hF_nn
  -- Step 2: Apply `multiplicative_large_sieve_Icc` for each `q_cof`!
  have hKcard : (Kset.card : ℝ) ≤ 2 * K := by
    have hsub : Kset ⊆ Finset.Icc 1 ⌊2 * K⌋₊ := fun k hk =>
      Finset.mem_Icc.mpr ⟨by exact_mod_cast hK1.trans (hKsub k hk).1, Nat.le_floor (hKsub k hk).2.1⟩
    calc (Kset.card : ℝ) ≤ ((Finset.Icc 1 ⌊2 * K⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (⌊2 * K⌋₊ : ℝ) := by rw [Nat.card_Icc]; simp
      _ ≤ 2 * K := Nat.floor_le (by positivity)
  have hinner_ls : ∀ q_cof ∈ Finset.Icc 1 (Q_hi / F₀),
      (∑ r ∈ Finset.Icc 1 (Q_hi / q_cof), ((r : ℝ) / (Nat.totient r : ℝ)) * F_pair r q_cof) ≤
        (8 * K + ((Q_hi : ℝ) / (q_cof : ℝ)) ^ 2) * (2 * K) := fun q_cof hqc => by
    let c : ℕ → ℂ := fun k => if k ∈ Kset ∧ k.Coprime q_cof then (α k : ℂ) else 0
    have hls := multiplicative_large_sieve_Icc 1 ⌊2 * K⌋₊ (Q_hi / q_cof) c
    have hKsub_Ico : Kset ⊆ Finset.Ico 1 (1 + ⌊2 * K⌋₊) := fun k hk =>
      Finset.mem_Ico.mpr ⟨by exact_mod_cast hK1.trans (hKsub k hk).1,
        Nat.lt_succ_of_le (Nat.le_floor (hKsub k hk).2.1) |>.trans_eq (add_comm _ 1)⟩
    have hLHS_eq : (∑ r ∈ Finset.Icc 1 (Q_hi / q_cof), ((r : ℝ) / (Nat.totient r : ℝ)) * F_pair r q_cof) =
        ∑ r ∈ Finset.Icc 1 (Q_hi / q_cof), ((r : ℝ) / (Nat.totient r : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
            ‖∑ k ∈ Finset.Ico 1 (1 + ⌊2 * K⌋₊), c k * ψ (k : ZMod r)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1; dsimp only [F_pair]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      congr 2
      have hsum_eq : (∑ k ∈ Finset.Ico 1 (1 + ⌊2 * K⌋₊), c k * ψ (k : ZMod r)) =
          ∑ k ∈ Kset.filter (fun k => k.Coprime q_cof), (α k : ℂ) * ψ (k : ZMod r) := by
        have h1 : (∑ k ∈ Finset.Ico 1 (1 + ⌊2 * K⌋₊), c k * ψ (k : ZMod r)) =
            ∑ k ∈ (Finset.Ico 1 (1 + ⌊2 * K⌋₊)).filter (fun k => k ∈ Kset ∧ k.Coprime q_cof),
              (α k : ℂ) * ψ (k : ZMod r) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => by dsimp only [c]; split_ifs <;> simp
        rw [h1]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext k; simp only [Finset.mem_filter]; exact ⟨fun ⟨_, hk, hc⟩ => ⟨hk, hc⟩, fun ⟨hk, hc⟩ => ⟨hKsub_Ico hk, hk, hc⟩⟩
      exact hsum_eq.symm
    have hnorm_c : ∑ k ∈ Finset.Ico 1 (1 + ⌊2 * K⌋₊), ‖c k‖ ^ 2 ≤ 2 * K := by
      calc ∑ k ∈ Finset.Ico 1 (1 + ⌊2 * K⌋₊), ‖c k‖ ^ 2
          = ∑ k ∈ (Finset.Ico 1 (1 + ⌊2 * K⌋₊)).filter (fun k => k ∈ Kset ∧ k.Coprime q_cof), |α k| ^ 2 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun k _ => by
              dsimp only [c]; split_ifs
              · rw [Complex.norm_real, Real.norm_eq_abs]
              · simp
        _ ≤ ∑ _k ∈ Kset, (1 : ℝ) := by
            have hsub : (Finset.Ico 1 (1 + ⌊2 * K⌋₊)).filter (fun k => k ∈ Kset ∧ k.Coprime q_cof) ⊆ Kset :=
              fun k hk => (Finset.mem_filter.mp hk).2.1
            refine (Finset.sum_le_sum fun k hk => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => zero_le_one)
            nlinarith [(hKsub k (Finset.mem_filter.mp hk).2.1).2.2, abs_nonneg (α k)]
        _ = (Kset.card : ℝ) := by simp
        _ ≤ 2 * K := hKcard
    have hfac : Real.pi * (⌊2 * K⌋₊ : ℝ) + ((Q_hi / q_cof : ℕ) : ℝ) ^ 2 ≤
        8 * K + ((Q_hi : ℝ) / (q_cof : ℝ)) ^ 2 := by
      have h1 : Real.pi * (⌊2 * K⌋₊ : ℝ) ≤ 4 * (2 * K) :=
        mul_le_mul Real.pi_lt_four.le (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) (by norm_num)
      have h2 : ((Q_hi / q_cof : ℕ) : ℝ) ^ 2 ≤ ((Q_hi : ℝ) / (q_cof : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) Nat.cast_div_le 2
      linarith
    rw [hLHS_eq]
    exact hls.trans (mul_le_mul hfac hnorm_c (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  -- Step 3: Sum the two pieces over `q_cof ∈ Icc 1 (Q_hi / F₀)`!
  have hsum_term1 :
      (∑ q_cof ∈ Finset.Icc 1 (Q_hi / F₀), ((q_cof : ℝ) / (Nat.totient q_cof : ℝ))) ≤
        Cτ * (3 : ℝ) ^ δ * (3 * Q / (F₀ : ℝ)) * Q ^ δ := by
    have hpt : ∀ q_cof ∈ Finset.Icc 1 (Q_hi / F₀),
        (q_cof : ℝ) / (Nat.totient q_cof : ℝ) ≤ Cτ * (3 : ℝ) ^ δ * Q ^ δ := fun q_cof hqc => by
      have hqc1 : 1 ≤ q_cof := (Finset.mem_Icc.mp hqc).1
      have hqc_le : q_cof ≤ Q_hi := (Finset.mem_Icc.mp hqc).2.trans (Nat.div_le_self Q_hi F₀)
      calc (q_cof : ℝ) / (Nat.totient q_cof : ℝ)
          ≤ (q_cof.divisors.card : ℝ) := div_totient_le_divisor_card hqc1
        _ ≤ Cτ * (q_cof : ℝ) ^ δ := hτ q_cof hqc1
        _ ≤ Cτ * (3 * Q) ^ δ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) ((Nat.cast_le.mpr hqc_le).trans hQhi_le) hδ.le) hCτ.le
        _ = Cτ * (3 : ℝ) ^ δ * Q ^ δ := by rw [Real.mul_rpow (by norm_num) hQpos.le]; ring
    calc _ ≤ ∑ _q_cof ∈ Finset.Icc 1 (Q_hi / F₀), (Cτ * (3 : ℝ) ^ δ * Q ^ δ) := Finset.sum_le_sum hpt
      _ = ((Q_hi / F₀ : ℕ) : ℝ) * (Cτ * (3 : ℝ) ^ δ * Q ^ δ) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; simp
      _ ≤ ((Q_hi : ℝ) / (F₀ : ℝ)) * (Cτ * (3 : ℝ) ^ δ * Q ^ δ) :=
          mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)
      _ ≤ (3 * Q / (F₀ : ℝ)) * (Cτ * (3 : ℝ) ^ δ * Q ^ δ) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hQhi_le hF0pos.le) (by positivity)
      _ = Cτ * (3 : ℝ) ^ δ * (3 * Q / (F₀ : ℝ)) * Q ^ δ := by ring
  have hsum_term2 :
      (∑ q_cof ∈ Finset.Icc 1 (Q_hi / F₀),
        ((q_cof : ℝ) / (Nat.totient q_cof : ℝ)) * ((Q_hi : ℝ) / (q_cof : ℝ)) ^ 2) ≤
        9 * Cφ * (3 : ℝ) ^ δ * Q ^ 2 * Q ^ δ := by
    have hpt : ∀ q_cof ∈ Finset.Icc 1 (Q_hi / F₀),
        ((q_cof : ℝ) / (Nat.totient q_cof : ℝ)) * ((Q_hi : ℝ) / (q_cof : ℝ)) ^ 2 ≤
          (9 * Q ^ 2) * (1 / (Nat.totient q_cof : ℝ)) := fun q_cof hqc => by
      have hqc1 : 1 ≤ q_cof := (Finset.mem_Icc.mp hqc).1
      have hqc_pos : (0 : ℝ) < (q_cof : ℝ) := Nat.cast_pos.mpr hqc1
      have hqc_ge1 : (1 : ℝ) ≤ (q_cof : ℝ) := by exact_mod_cast hqc1
      have hφ_pos : (0 : ℝ) < (Nat.totient q_cof : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hqc1)
      have hQhi2 : (Q_hi : ℝ) ^ 2 ≤ 9 * Q ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) Q_hi]
      calc ((q_cof : ℝ) / (Nat.totient q_cof : ℝ)) * ((Q_hi : ℝ) / (q_cof : ℝ)) ^ 2
          = ((Q_hi : ℝ) ^ 2 / (q_cof : ℝ)) * (1 / (Nat.totient q_cof : ℝ)) := by
            field_simp [hqc_pos.ne', hφ_pos.ne']
        _ ≤ (Q_hi : ℝ) ^ 2 * (1 / (Nat.totient q_cof : ℝ)) :=
            mul_le_mul_of_nonneg_right (div_le_self (by positivity) hqc_ge1) (by positivity)
        _ ≤ (9 * Q ^ 2) * (1 / (Nat.totient q_cof : ℝ)) :=
            mul_le_mul_of_nonneg_right hQhi2 (by positivity)
    calc _ ≤ ∑ q_cof ∈ Finset.Icc 1 (Q_hi / F₀), (9 * Q ^ 2) * (1 / (Nat.totient q_cof : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = (9 * Q ^ 2) * ∑ q_cof ∈ Finset.Icc 1 (Q_hi / F₀), (1 : ℝ) / (Nat.totient q_cof : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ (9 * Q ^ 2) * ∑ q_cof ∈ Finset.Icc 1 Q_hi, (1 : ℝ) / (Nat.totient q_cof : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self Q_hi F₀))
              fun _ _ _ => by positivity) (by positivity)
      _ ≤ (9 * Q ^ 2) * (Cφ * (Q_hi : ℝ) ^ δ) := mul_le_mul_of_nonneg_left (hsum_φ Q_hi hQhi_ge1) (by positivity)
      _ ≤ (9 * Q ^ 2) * (Cφ * (3 * Q) ^ δ) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hQhi_le hδ.le) hCφ.le) (by positivity)
      _ = 9 * Cφ * (3 : ℝ) ^ δ * Q ^ 2 * Q ^ δ := by rw [Real.mul_rpow (by norm_num) hQpos.le]; ring
  -- Combine Step 1 + Step 2 + Step 3!
  have hsum_all :
      (∑ q_cof ∈ Finset.Icc 1 (Q_hi / F₀), ((q_cof : ℝ) / (Nat.totient q_cof : ℝ)) *
        ∑ r ∈ Finset.Icc 1 (Q_hi / q_cof), ((r : ℝ) / (Nat.totient r : ℝ)) * F_pair r q_cof) ≤
      16 * K ^ 2 * (Cτ * (3 : ℝ) ^ δ * (3 * Q / (F₀ : ℝ)) * Q ^ δ) +
        2 * K * (9 * Cφ * (3 : ℝ) ^ δ * Q ^ 2 * Q ^ δ) := by
    calc _ ≤ ∑ q_cof ∈ Finset.Icc 1 (Q_hi / F₀),
              ((q_cof : ℝ) / (Nat.totient q_cof : ℝ)) * ((8 * K + ((Q_hi : ℝ) / (q_cof : ℝ)) ^ 2) * (2 * K)) :=
            Finset.sum_le_sum fun q_cof hqc => mul_le_mul_of_nonneg_left (hinner_ls q_cof hqc) (by positivity)
      _ = (16 * K ^ 2) * (∑ q_cof ∈ Finset.Icc 1 (Q_hi / F₀), (q_cof : ℝ) / (Nat.totient q_cof : ℝ)) +
          (2 * K) * (∑ q_cof ∈ Finset.Icc 1 (Q_hi / F₀),
            ((q_cof : ℝ) / (Nat.totient q_cof : ℝ)) * ((Q_hi : ℝ) / (q_cof : ℝ)) ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hsum_term1 (by positivity))
          (mul_le_mul_of_nonneg_left hsum_term2 (by positivity))
  refine hreidx.trans ((mul_le_mul_of_nonneg_left hsum_all (by positivity)).trans ?_)
  have hrew : (4 / Q ^ 2) * (16 * K ^ 2 * (Cτ * (3 : ℝ) ^ δ * (3 * Q / (F₀ : ℝ)) * Q ^ δ) +
        2 * K * (9 * Cφ * (3 : ℝ) ^ δ * Q ^ 2 * Q ^ δ)) =
      (192 * Cτ * (3 : ℝ) ^ δ) * (K ^ 2 / Q) * Q ^ δ * (1 / (F₀ : ℝ)) +
      (72 * Cφ * (3 : ℝ) ^ δ) * (K ^ 2 / Q) * Q ^ δ * (Q / K) := by
    field_simp [hQpos.ne', hKpos.ne', hF0pos.ne']; ring
  rw [hrew]
  have h1 : 192 * Cτ * (3 : ℝ) ^ δ ≤ 600 * (Cφ + Cτ) * (3 : ℝ) ^ δ :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : 72 * Cφ * (3 : ℝ) ^ δ ≤ 600 * (Cφ + Cτ) * (3 : ℝ) ^ δ :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hA := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (K ^ 2 / Q) * Q ^ δ * (1 / (F₀ : ℝ)) by positivity)
  have hB := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ (K ^ 2 / Q) * Q ^ δ * (Q / K) by positivity)
  calc (192 * Cτ * (3 : ℝ) ^ δ) * (K ^ 2 / Q) * Q ^ δ * (1 / (F₀ : ℝ)) +
        (72 * Cφ * (3 : ℝ) ^ δ) * (K ^ 2 / Q) * Q ^ δ * (Q / K)
      = (192 * Cτ * (3 : ℝ) ^ δ) * ((K ^ 2 / Q) * Q ^ δ * (1 / (F₀ : ℝ))) +
        (72 * Cφ * (3 : ℝ) ^ δ) * ((K ^ 2 / Q) * Q ^ δ * (Q / K)) := by ring
    _ ≤ (600 * (Cφ + Cτ) * (3 : ℝ) ^ δ) * ((K ^ 2 / Q) * Q ^ δ * (1 / (F₀ : ℝ))) +
        (600 * (Cφ + Cτ) * (3 : ℝ) ^ δ) * ((K ^ 2 / Q) * Q ^ δ * (Q / K)) := add_le_add hA hB
    _ = (600 * (Cφ + Cτ) * (3 : ℝ) ^ δ) * (K ^ 2 / Q) * Q ^ δ * (1 / (F₀ : ℝ) + Q / K) := by ring

/-- Main bound for `S₁(h = 0) - M₀`:
splits non-principal conductors `r ∣ q` into `2 ≤ r ≤ F₀` (bounded by `hCharLow`)
and `F₀ < r ≤ ⌊5Q/2⌋₊` (bounded by `Part3Boxes.multiplicative_large_sieve_Icc` after swapping `q_cof = q / r` outside!). -/
theorem stage1_S1_h0_sub_M0_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R_Q F₀ : ℕ} {Q K M B_low : ℝ} {Kset : Finset ℕ} {α : ℕ → ℝ} {a : ℤ},
        1 ≤ Q → 1 ≤ K → 0 < M → 1 ≤ F₀ → 0 ≤ B_low →
        (∀ k ∈ Kset, K ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * K ∧ |α k| ≤ 1) →
        (∀ r ∈ Finset.Icc 2 F₀, ∀ ψ : DirichletCharacter ℂ r, ψ.IsPrimitive →
          ∀ q_cof ∈ Finset.Icc 1 (⌊5 * Q / 2⌋₊ / r),
            ‖∑ k ∈ Kset.filter (fun k => k.Coprime q_cof), (α k : ℂ) * ψ (k : ZMod r)‖ ≤ B_low) →
        0 ≤ stage1S1H0 R_Q Q M Kset α a - stage1M0 R_Q Q M Kset α a ∧
        stage1S1H0 R_Q Q M Kset α a - stage1M0 R_Q Q M Kset α a ≤
          C * M * (K ^ 2 / Q) * Q ^ δ * ((F₀ : ℝ) * (B_low / K) ^ 2 + 1 / (F₀ : ℝ) + Q / K) := by
  obtain ⟨Cφ, hCφ, hsum_φ⟩ := sum_inv_totient_le_rpow hδ
  obtain ⟨Cτ, hCτ, hτ⟩ := divisor_card_le_rpow hδ
  set I0 : ℝ := ∫ t : ℝ, dispPhi t
  have hI0_nn : 0 ≤ I0 := fourier_dispPhiS_zero_eq_real.2
  set C0 : ℝ := (I0 + 1) * (1000 * (Cφ + Cτ) * (3 : ℝ) ^ δ)
  refine ⟨C0, by dsimp only [C0]; positivity, ?_⟩
  intro R_Q F₀ Q K M B_low Kset α a hQ1 hK1 hM hF0 hB_nn hKsub hCharLow
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hF0pos : (0 : ℝ) < (F₀ : ℝ) := Nat.cast_pos.mpr hF0
  rw [stage1_S1_h0_sub_M0_eq_chars]
  have hnn : 0 ≤ M * I0 * ∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
      (dispPhi ((q : ℝ) / Q) / ((q : ℝ) * (Nat.totient q : ℝ))) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ‖∑ k ∈ Kset, (α k : ℂ) * χ (k : ZMod q)‖ ^ 2 :=
    mul_nonneg (mul_nonneg hM.le hI0_nn) (Finset.sum_nonneg fun q _ =>
      mul_nonneg (div_nonneg (dispPhi_nonneg _) (by positivity)) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  refine ⟨hnn, ?_⟩
  set Q_hi : ℕ := ⌊5 * Q / 2⌋₊
  have hQhi_ge1 : 1 ≤ Q_hi := (Nat.one_le_floor_iff _).mpr (by linarith)
  have hQhi_le : (Q_hi : ℝ) ≤ 3 * Q := (Nat.floor_le (by positivity)).trans (by linarith)
  let Q_supp : Finset ℕ := (Finset.Icc 1 Q_hi).filter (fun q => Q / 2 ≤ (q : ℝ))
  let F_pair : ℕ → ℕ → ℝ := fun r q_cof =>
    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
      ‖∑ k ∈ Kset.filter (fun k => k.Coprime q_cof), (α k : ℂ) * ψ (k : ZMod r)‖ ^ 2
  have hF_nn : ∀ r q_cof, 0 ≤ F_pair r q_cof := fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpass_prim :
      (∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
        (dispPhi ((q : ℝ) / Q) / ((q : ℝ) * (Nat.totient q : ℝ))) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
            ‖∑ k ∈ Kset, (α k : ℂ) * χ (k : ZMod q)‖ ^ 2) ≤
      ∑ q ∈ Q_supp, (1 / ((q : ℝ) * (Nat.totient q : ℝ))) *
        ∑ r ∈ q.divisors.filter (2 ≤ ·), F_pair r (q / r) := by
    have hstep1 : ∀ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
        (dispPhi ((q : ℝ) / Q) / ((q : ℝ) * (Nat.totient q : ℝ))) *
          (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
            ‖∑ k ∈ Kset, (α k : ℂ) * χ (k : ZMod q)‖ ^ 2) ≤
        if q ∈ Q_supp then
          (1 / ((q : ℝ) * (Nat.totient q : ℝ))) * ∑ r ∈ q.divisors.filter (2 ≤ ·), F_pair r (q / r)
        else 0 := fun q hq => by
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      let : NeZero q := ⟨by omega⟩
      by_cases hmem : (q : ℝ) / Q ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
      · have hq_lo : Q / 2 ≤ (q : ℝ) := by linarith [(le_div_iff₀ hQpos).mp hmem.1]
        have hq_hi : q ≤ Q_hi := Nat.le_floor (by linarith [(div_le_iff₀ hQpos).mp hmem.2])
        rw [ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hq_hi⟩, hq_lo⟩)]
        have h1 : dispPhi ((q : ℝ) / Q) / ((q : ℝ) * (Nat.totient q : ℝ)) ≤ 1 / ((q : ℝ) * (Nat.totient q : ℝ)) :=
          div_le_div_of_nonneg_right (dispPhi_le_one _) (by positivity)
        have hprim := MaynardPascadi.sum_nonprincipal_le_sum_primitive (q := q)
          (fun χ => ‖∑ k ∈ Kset, (α k : ℂ) * χ (k : ZMod q)‖ ^ 2) (fun _ => sq_nonneg _)
        have hprim_eq : (∑ r ∈ q.divisors.filter (2 ≤ ·),
            if hrdvd : r ∣ q then
              ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
                ‖∑ k ∈ Kset, (α k : ℂ) * DirichletCharacter.changeLevel hrdvd ψ (k : ZMod q)‖ ^ 2
            else 0) = ∑ r ∈ q.divisors.filter (2 ≤ ·), F_pair r (q / r) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrdvd : r ∣ q := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1
          rw [dite_eq_left hrdvd]
          dsimp only [F_pair]
          refine Finset.sum_congr rfl fun ψ _ => ?_
          congr 2; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [MaynardPascadi.changeLevel_apply_nat hq1 hrdvd ψ k]
          split_ifs <;> simp
        rw [hprim_eq] at hprim
        exact mul_le_mul h1 hprim (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      · rw [dispPhi_eq_zero_of_not_mem hmem, zero_div, zero_mul]
        split_ifs
        · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hF_nn _ _)
        · exact le_rfl
    refine (Finset.sum_le_sum hstep1).trans ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun _ _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hF_nn _ _))
  have hsplit_AB :
      (∑ q ∈ Q_supp, (1 / ((q : ℝ) * (Nat.totient q : ℝ))) * ∑ r ∈ q.divisors.filter (2 ≤ ·), F_pair r (q / r)) =
      (∑ q ∈ Q_supp, (1 / ((q : ℝ) * (Nat.totient q : ℝ))) *
          ∑ r ∈ (q.divisors.filter (2 ≤ ·)).filter (· ≤ F₀), F_pair r (q / r)) +
      (∑ q ∈ Q_supp, (1 / ((q : ℝ) * (Nat.totient q : ℝ))) *
          ∑ r ∈ (q.divisors.filter (2 ≤ ·)).filter (fun r => ¬ r ≤ F₀), F_pair r (q / r)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← mul_add, Finset.sum_filter_add_sum_filter_not]
  -- **Part A (`2 ≤ r ≤ F₀`)**: bound `F_pair r (q/r) ≤ φ(r) * B_low^2`, then reindex `q = r * q_cof`!
  have hPartA :
      (∑ q ∈ Q_supp, (1 / ((q : ℝ) * (Nat.totient q : ℝ))) *
          ∑ r ∈ (q.divisors.filter (2 ≤ ·)).filter (· ≤ F₀), F_pair r (q / r)) ≤
      (2 * Cφ * (3 : ℝ) ^ δ) * (Q ^ δ / Q) * ((F₀ : ℝ) * B_low ^ 2) := by
    have hreidx :
        (∑ q ∈ Q_supp, (1 / ((q : ℝ) * (Nat.totient q : ℝ))) *
            ∑ r ∈ (q.divisors.filter (2 ≤ ·)).filter (· ≤ F₀), F_pair r (q / r)) ≤
        ∑ r ∈ Finset.Icc 2 F₀, ∑ q_cof ∈ Finset.Icc 1 (Q_hi / r),
          (2 / Q) * (1 / (Nat.totient q_cof : ℝ)) * B_low ^ 2 := by
      have h1 : (∑ q ∈ Q_supp, (1 / ((q : ℝ) * (Nat.totient q : ℝ))) *
            ∑ r ∈ (q.divisors.filter (2 ≤ ·)).filter (· ≤ F₀), F_pair r (q / r)) =
          ∑ q ∈ Q_supp, ∑ r ∈ Finset.Icc 2 F₀,
            if r ∣ q then (1 / ((q : ℝ) * (Nat.totient q : ℝ))) * F_pair r (q / r) else 0 := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext r; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨hrq, _⟩, h2r⟩, hrF⟩; exact ⟨⟨h2r, hrF⟩, hrq⟩
        · rintro ⟨⟨h2r, hrF⟩, hrq⟩; exact ⟨⟨⟨hrq, by omega⟩, h2r⟩, hrF⟩
      rw [h1, Finset.sum_comm]
      refine Finset.sum_le_sum fun r hr => ?_
      have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
      let : NeZero r := ⟨by omega⟩
      rw [← Finset.sum_filter]
      set T_r := Q_supp.filter (r ∣ ·)
      have hmaps : ∀ q ∈ T_r, q / r ∈ Finset.Icc 1 (Q_hi / r) := fun q hq => by
        obtain ⟨hqS, hrdvd⟩ := Finset.mem_filter.mp hq
        have hqI := (Finset.mem_filter.mp hqS).1
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
        have hq_hi : q ≤ Q_hi := (Finset.mem_Icc.mp hqI).2
        have hc1 : 1 ≤ q / r := Nat.div_pos (Nat.le_of_dvd (by omega) hrdvd) (by omega)
        exact Finset.mem_Icc.mpr ⟨hc1, Nat.div_le_div_right hq_hi⟩
      have hinj : Set.InjOn (fun q => q / r) (T_r : Set ℕ) := fun q₁ hq₁ q₂ hq₂ hEq => by
        dsimp only at hEq
        have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hq₁).2
        have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hq₂).2
        rw [← h1, ← h2, hEq]
      have hpt : ∀ q ∈ T_r,
          (1 / ((q : ℝ) * (Nat.totient q : ℝ))) * F_pair r (q / r) ≤
            (2 / Q) * (1 / (Nat.totient (q / r) : ℝ)) * B_low ^ 2 := fun q hq => by
        obtain ⟨hqS, hrdvd⟩ := Finset.mem_filter.mp hq
        have hq_lo : Q / 2 ≤ (q : ℝ) := (Finset.mem_filter.mp hqS).2
        have hqc_mem : q / r ∈ Finset.Icc 1 (Q_hi / r) := hmaps q hq
        have hc1 : 1 ≤ q / r := (Finset.mem_Icc.mp hqc_mem).1
        have hmul : r * (q / r) = q := Nat.mul_div_cancel' hrdvd
        have hF_le : F_pair r (q / r) ≤ (Nat.totient r : ℝ) * B_low ^ 2 := by
          dsimp only [F_pair]
          calc ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
                  ‖∑ k ∈ Kset.filter (fun k => k.Coprime (q / r)), (α k : ℂ) * ψ (k : ZMod r)‖ ^ 2
              ≤ ∑ _ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
                  B_low ^ 2 := Finset.sum_le_sum fun ψ hψ =>
                    pow_le_pow_left₀ (norm_nonneg _) (hCharLow r hr ψ (Finset.mem_filter.mp hψ).2 (q / r) hqc_mem) 2
            _ = (((Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive).card : ℝ) * B_low ^ 2 := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((Finset.univ : Finset (DirichletCharacter ℂ r)).card : ℝ) * B_low ^ 2 :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (sq_nonneg _)
            _ = (Nat.totient r : ℝ) * B_low ^ 2 := by rw [card_dirichletCharacter_eq_totient]
        have hφ_ge : (Nat.totient r : ℝ) * (Nat.totient (q / r) : ℝ) ≤ (Nat.totient q : ℝ) := by
          have h := totient_mul_ge r (q / r); rw [hmul] at h; exact_mod_cast h
        have hφr : (0 : ℝ) < (Nat.totient r : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
        have hφc : (0 : ℝ) < (Nat.totient (q / r) : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hc1)
        have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
        have hcoef : 1 / ((q : ℝ) * (Nat.totient q : ℝ)) ≤
            (2 / Q) * (1 / ((Nat.totient r : ℝ) * (Nat.totient (q / r) : ℝ))) := by
          calc 1 / ((q : ℝ) * (Nat.totient q : ℝ))
              ≤ 1 / ((Q / 2) * ((Nat.totient r : ℝ) * (Nat.totient (q / r) : ℝ))) :=
                div_le_div_of_nonneg_left zero_le_one (by positivity)
                  (mul_le_mul hq_lo hφ_ge (by positivity) hqpos.le)
            _ = (2 / Q) * (1 / ((Nat.totient r : ℝ) * (Nat.totient (q / r) : ℝ))) := by ring
        calc (1 / ((q : ℝ) * (Nat.totient q : ℝ))) * F_pair r (q / r)
            ≤ ((2 / Q) * (1 / ((Nat.totient r : ℝ) * (Nat.totient (q / r) : ℝ)))) * ((Nat.totient r : ℝ) * B_low ^ 2) :=
              mul_le_mul hcoef hF_le (hF_nn _ _) (by positivity)
          _ = (2 / Q) * (1 / (Nat.totient (q / r) : ℝ)) * B_low ^ 2 := by
              field_simp [hQpos.ne', hφr.ne', hφc.ne']
      let G_a : ℕ → ℝ := fun q_cof => (2 / Q) * (1 / (Nat.totient q_cof : ℝ)) * B_low ^ 2
      calc ∑ q ∈ T_r, (1 / ((q : ℝ) * (Nat.totient q : ℝ))) * F_pair r (q / r)
          ≤ ∑ q ∈ T_r, G_a (q / r) := Finset.sum_le_sum hpt
        _ = ∑ q_cof ∈ T_r.image (fun q => q / r), G_a q_cof :=
            (Finset.sum_image (f := G_a) (fun a ha b hb h => hinj ha hb h)).symm
        _ ≤ ∑ q_cof ∈ Finset.Icc 1 (Q_hi / r), G_a q_cof :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) (fun _ _ _ => by positivity)
    refine hreidx.trans ?_
    have hinner : ∀ r ∈ Finset.Icc 2 F₀,
        (∑ q_cof ∈ Finset.Icc 1 (Q_hi / r), (2 / Q) * (1 / (Nat.totient q_cof : ℝ)) * B_low ^ 2) ≤
          (2 / Q) * B_low ^ 2 * (Cφ * (3 : ℝ) ^ δ * Q ^ δ) := fun r _ => by
      have hrew : (∑ q_cof ∈ Finset.Icc 1 (Q_hi / r), (2 / Q) * (1 / (Nat.totient q_cof : ℝ)) * B_low ^ 2) =
          (2 / Q) * B_low ^ 2 * ∑ q_cof ∈ Finset.Icc 1 (Q_hi / r), (1 : ℝ) / (Nat.totient q_cof : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ q_cof ∈ Finset.Icc 1 (Q_hi / r), (1 : ℝ) / (Nat.totient q_cof : ℝ)
          ≤ ∑ q_cof ∈ Finset.Icc 1 Q_hi, (1 : ℝ) / (Nat.totient q_cof : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self Q_hi r))
              fun _ _ _ => by positivity
        _ ≤ Cφ * (Q_hi : ℝ) ^ δ := hsum_φ Q_hi hQhi_ge1
        _ ≤ Cφ * (3 * Q) ^ δ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hQhi_le hδ.le) hCφ.le
        _ = Cφ * (3 : ℝ) ^ δ * Q ^ δ := by rw [Real.mul_rpow (by norm_num) hQpos.le]; ring
    have hrcard : ((Finset.Icc 2 F₀).card : ℝ) ≤ (F₀ : ℝ) := by
      have hsub : Finset.Icc 2 F₀ ⊆ Finset.Icc 1 F₀ := Finset.Icc_subset_Icc_left (by omega)
      calc ((Finset.Icc 2 F₀).card : ℝ) ≤ ((Finset.Icc 1 F₀).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ = (F₀ : ℝ) := by rw [Nat.card_Icc]; simp
    calc ∑ r ∈ Finset.Icc 2 F₀, ∑ q_cof ∈ Finset.Icc 1 (Q_hi / r), (2 / Q) * (1 / (Nat.totient q_cof : ℝ)) * B_low ^ 2
        ≤ ∑ _r ∈ Finset.Icc 2 F₀, ((2 / Q) * B_low ^ 2 * (Cφ * (3 : ℝ) ^ δ * Q ^ δ)) := Finset.sum_le_sum hinner
      _ = ((Finset.Icc 2 F₀).card : ℝ) * ((2 / Q) * B_low ^ 2 * (Cφ * (3 : ℝ) ^ δ * Q ^ δ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (F₀ : ℝ) * ((2 / Q) * B_low ^ 2 * (Cφ * (3 : ℝ) ^ δ * Q ^ δ)) :=
          mul_le_mul_of_nonneg_right hrcard (by positivity)
      _ = (2 * Cφ * (3 : ℝ) ^ δ) * (Q ^ δ / Q) * ((F₀ : ℝ) * B_low ^ 2) := by ring
  -- **Part B (`F₀ < r ≤ Q_hi`)**:
  have hPartB :
      (∑ q ∈ Q_supp, (1 / ((q : ℝ) * (Nat.totient q : ℝ))) *
          ∑ r ∈ (q.divisors.filter (2 ≤ ·)).filter (fun r => ¬ r ≤ F₀), F_pair r (q / r)) ≤
      (600 * (Cφ + Cτ) * (3 : ℝ) ^ δ) * (K ^ 2 / Q) * Q ^ δ * (1 / (F₀ : ℝ) + Q / K) :=
    stage1_S1_h0_partB_bound hδ hCφ hCτ hsum_φ hτ hQ1 hK1 hF0 hKsub
  -- Combine Part A + Part B!
  have hAB := add_le_add hPartA hPartB
  rw [← hsplit_AB] at hAB
  have htot := hpass_prim.trans hAB
  calc M * I0 * _
      ≤ M * I0 * ((2 * Cφ * (3 : ℝ) ^ δ) * (Q ^ δ / Q) * ((F₀ : ℝ) * B_low ^ 2) +
          (600 * (Cφ + Cτ) * (3 : ℝ) ^ δ) * (K ^ 2 / Q) * Q ^ δ * (1 / (F₀ : ℝ) + Q / K)) :=
        mul_le_mul_of_nonneg_left htot (mul_nonneg hM.le hI0_nn)
    _ ≤ C0 * M * (K ^ 2 / Q) * Q ^ δ * ((F₀ : ℝ) * (B_low / K) ^ 2 + 1 / (F₀ : ℝ) + Q / K) := by
        have hI0_le : I0 ≤ I0 + 1 := by linarith
        have hrewA : (2 * Cφ * (3 : ℝ) ^ δ) * (Q ^ δ / Q) * ((F₀ : ℝ) * B_low ^ 2) =
            (2 * Cφ * (3 : ℝ) ^ δ) * ((K ^ 2 / Q) * Q ^ δ * ((F₀ : ℝ) * (B_low / K) ^ 2)) := by
          field_simp [hKpos.ne', hQpos.ne']
        rw [hrewA]
        dsimp only [C0]
        have h1 : 2 * Cφ * (3 : ℝ) ^ δ ≤ 1000 * (Cφ + Cτ) * (3 : ℝ) ^ δ := by
          have : 2 * Cφ ≤ 1000 * (Cφ + Cτ) := by linarith
          exact mul_le_mul_of_nonneg_right this (by positivity)
        have h2 : 600 * (Cφ + Cτ) * (3 : ℝ) ^ δ ≤ 1000 * (Cφ + Cτ) * (3 : ℝ) ^ δ := by
          have : 600 * (Cφ + Cτ) ≤ 1000 * (Cφ + Cτ) := by linarith
          exact mul_le_mul_of_nonneg_right this (by positivity)
        have hnn1 : 0 ≤ (K ^ 2 / Q) * Q ^ δ * ((F₀ : ℝ) * (B_low / K) ^ 2) := by positivity
        have hnn2 : 0 ≤ (K ^ 2 / Q) * Q ^ δ * (1 / (F₀ : ℝ) + Q / K) := by positivity
        have hsum_le :
            (2 * Cφ * (3 : ℝ) ^ δ) * ((K ^ 2 / Q) * Q ^ δ * ((F₀ : ℝ) * (B_low / K) ^ 2)) +
            (600 * (Cφ + Cτ) * (3 : ℝ) ^ δ) * (K ^ 2 / Q) * Q ^ δ * (1 / (F₀ : ℝ) + Q / K) ≤
            (1000 * (Cφ + Cτ) * (3 : ℝ) ^ δ) * (K ^ 2 / Q) * Q ^ δ *
              ((F₀ : ℝ) * (B_low / K) ^ 2 + 1 / (F₀ : ℝ) + Q / K) := by
          calc _ ≤ (1000 * (Cφ + Cτ) * (3 : ℝ) ^ δ) * ((K ^ 2 / Q) * Q ^ δ * ((F₀ : ℝ) * (B_low / K) ^ 2)) +
                  (1000 * (Cφ + Cτ) * (3 : ℝ) ^ δ) * ((K ^ 2 / Q) * Q ^ δ * (1 / (F₀ : ℝ) + Q / K)) := by
                exact add_le_add (mul_le_mul_of_nonneg_right h1 hnn1)
                  (by
                    rw [show 600 * (Cφ + Cτ) * (3 : ℝ) ^ δ * (K ^ 2 / Q) * Q ^ δ * (1 / (F₀ : ℝ) + Q / K) =
                      (600 * (Cφ + Cτ) * (3 : ℝ) ^ δ) * ((K ^ 2 / Q) * Q ^ δ * (1 / (F₀ : ℝ) + Q / K)) by ring]
                    exact mul_le_mul_of_nonneg_right h2 hnn2)
            _ = _ := by ring
        calc M * I0 * _
            ≤ M * (I0 + 1) * ((1000 * (Cφ + Cτ) * (3 : ℝ) ^ δ) * (K ^ 2 / Q) * Q ^ δ *
                ((F₀ : ℝ) * (B_low / K) ^ 2 + 1 / (F₀ : ℝ) + Q / K)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hI0_le hM.le) hsum_le (by positivity) (by positivity)
          _ = _ := by ring

/-! ### 4. Truncation tail bound for `stage1S1OffHnz - stage1S1OffTrunc` -/

/-- Arbitrary-order (`N ≥ 2`) frequency truncation tail bound:
`‖stage1S1OffHnz - stage1S1OffTrunc‖ ≤ C_N * K^2 * (Q / (M * H₁))^(N - 1)`. -/
theorem stage1_S1_off_trunc_tail_bound {N : ℕ} (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R_Q H₁ : ℕ} {Q M K : ℝ} {Kset : Finset ℕ} {α : ℕ → ℝ} {a : ℤ},
        1 ≤ Q → 1 ≤ K → 0 < M → 1 ≤ H₁ →
        (∀ k ∈ Kset, K ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * K ∧ |α k| ≤ 1) →
        ‖stage1S1OffHnz R_Q Q M Kset α a - stage1S1OffTrunc R_Q H₁ Q M Kset α a‖ ≤
          C * K ^ 2 * (Q / (M * (H₁ : ℝ))) ^ (N - 1) := by
  obtain ⟨Ct, hCt, htrunc⟩ := fourier_tsum_trunc_bound dispPhiS hN
  refine ⟨40 * (5 / 2 : ℝ) ^ (N - 1) * Ct, by positivity, ?_⟩
  intro R_Q H₁ Q M K Kset α a hQ1 hK1 hM hH1 hKsub
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hHpos : (0 : ℝ) < (H₁ : ℝ) := Nat.cast_pos.mpr hH1
  unfold stage1S1OffHnz stage1S1OffTrunc
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
  set Q_supp : Finset ℕ := (Finset.Icc 1 R_Q).filter (fun q => Q / 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 5 * Q / 2)
  set Hset : Finset ℤ := (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).filter (fun h => h ≠ 0)
  have hKcard : (Kset.card : ℝ) ≤ 2 * K := by
    have hsub : Kset ⊆ Finset.Icc 1 ⌊2 * K⌋₊ := fun k hk =>
      Finset.mem_Icc.mpr ⟨by exact_mod_cast hK1.trans (hKsub k hk).1, Nat.le_floor (hKsub k hk).2.1⟩
    calc (Kset.card : ℝ) ≤ ((Finset.Icc 1 ⌊2 * K⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (⌊2 * K⌋₊ : ℝ) := by rw [Nat.card_Icc]; simp
      _ ≤ 2 * K := Nat.floor_le (by positivity)
  have hQcard : (Q_supp.card : ℝ) ≤ 5 * Q / 2 := by
    have hsub : Q_supp ⊆ Finset.Icc 1 ⌊5 * Q / 2⌋₊ := fun q hq => by
      obtain ⟨hqI, _, hqhi⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hqI).1, Nat.le_floor hqhi⟩
    calc (Q_supp.card : ℝ) ≤ ((Finset.Icc 1 ⌊5 * Q / 2⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (⌊5 * Q / 2⌋₊ : ℝ) := by rw [Nat.card_Icc]; simp
      _ ≤ 5 * Q / 2 := Nat.floor_le (by positivity)
  have hterm : ∀ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
      ‖(((dispPhi ((q : ℝ) / Q) / (q : ℝ)) : ℝ) : ℂ) *
          (∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
            if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
              (α k₁ : ℂ) * (α k₂ : ℂ) * ∑' h : ℤ, if h ≠ 0 then
                𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h) else 0
            else 0) -
        (((dispPhi ((q : ℝ) / Q) / (q : ℝ)) : ℝ) : ℂ) *
          (∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
            if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
              (α k₁ : ℂ) * (α k₂ : ℂ) * ∑ h ∈ Hset,
                𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
            else 0)‖ ≤
      if q ∈ Q_supp then
        (8 * Ct * (5 / 2 : ℝ) ^ (N - 1)) * (K ^ 2 / (M * Q)) * (Q / (M * (H₁ : ℝ))) ^ (N - 1)
      else 0 := fun q hq => by
    have hqI : q ∈ Finset.Icc 1 R_Q := (Finset.mem_filter.mp hq).1
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    by_cases hmem : (q : ℝ) / Q ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
    · have hq_lo : Q / 2 ≤ (q : ℝ) := by linarith [(le_div_iff₀ hQpos).mp hmem.1]
      have hq_hi : (q : ℝ) ≤ 5 * Q / 2 := by linarith [(div_le_iff₀ hQpos).mp hmem.2]
      rw [ite_eq_left (Finset.mem_filter.mpr ⟨hqI, hq_lo, hq_hi⟩), ← mul_sub, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (dispPhi_nonneg _) hqpos.le)]
      have hαq : 0 < M / (q : ℝ) := div_pos hM hqpos
      -- Bound the `(k₁, k₂)` difference sum!
      have hinner_k :
          ‖(∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
              if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
                (α k₁ : ℂ) * (α k₂ : ℂ) * ∑' h : ℤ, if h ≠ 0 then
                  𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h) else 0
              else 0) -
            (∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
              if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
                (α k₁ : ℂ) * (α k₂ : ℂ) * ∑ h ∈ Hset,
                  𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
              else 0)‖ ≤
          (8 * K ^ 2 / Q) * (Ct * ((M / (q : ℝ)) * (H₁ : ℝ))⁻¹ ^ (N - 1) * (1 / (M / (q : ℝ)))) := by
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        have hpt1 : ∀ k₁ ∈ Kset,
            ‖(∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
                if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
                  (α k₁ : ℂ) * (α k₂ : ℂ) * ∑' h : ℤ, if h ≠ 0 then
                    𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h) else 0
                else 0) -
              (∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
                if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
                  (α k₁ : ℂ) * (α k₂ : ℂ) * ∑ h ∈ Hset,
                    𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
                else 0)‖ ≤
            (4 * K / Q) * (Ct * ((M / (q : ℝ)) * (H₁ : ℝ))⁻¹ ^ (N - 1) * (1 / (M / (q : ℝ)))) := fun k₁ hk₁ => by
          rw [← Finset.sum_sub_distrib]
          set S_k2 : Finset ℕ :=
            (Kset.filter (fun k₂ : ℕ => k₂ ≠ k₁)).filter (fun k₂ : ℕ => k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q))
          have hrew2 : (∑ k₂ ∈ Kset.filter (fun k₂ : ℕ => k₂ ≠ k₁),
              ((if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
                  (α k₁ : ℂ) * (α k₂ : ℂ) * ∑' h : ℤ, if h ≠ 0 then
                    𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h) else 0
                else 0) -
               (if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
                  (α k₁ : ℂ) * (α k₂ : ℂ) * ∑ h ∈ Hset,
                    𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
                else 0))) =
              ∑ k₂ ∈ S_k2, (α k₁ : ℂ) * (α k₂ : ℂ) *
                ((∑' h : ℤ, if h ≠ 0 then
                    𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h) else 0) -
                 (∑ h ∈ Hset,
                    𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h))) := by
            dsimp only [S_k2]
            symm; rw [Finset.sum_filter]; symm
            refine Finset.sum_congr rfl fun k₂ _ => by
              by_cases hc : k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q)
              · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc, mul_sub]
              · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc, sub_self]
          rw [hrew2]
          -- Tail bound for fixed `k₁`!
          have htail_k1 :
              ‖(∑' h : ℤ, if h ≠ 0 then
                  𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h) else 0) -
               (∑ h ∈ Hset,
                  𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h))‖ ≤
              Ct * ((M / (q : ℝ)) * (H₁ : ℝ))⁻¹ ^ (N - 1) * (1 / (M / (q : ℝ))) := by
            let c : ℤ → ℂ := fun h => if h ≠ 0 then invPhase q k₁ (a * h) else 0
            have hc1 : ∀ h : ℤ, ‖c h‖ ≤ 1 := fun h => by
              dsimp only [c]; by_cases hh : h ≠ 0
              · rw [ite_eq_left hh]; exact invPhase_norm_le_one q k₁ (a * h)
              · rw [ite_eq_right hh, norm_zero]; exact zero_le_one
            have htr := htrunc hαq zero_le_one hH1 c hc1
            rw [mul_one] at htr
            have harg : ∀ h : ℤ, (h : ℝ) * M / (q : ℝ) = (h : ℝ) * (M / (q : ℝ)) := fun h => by ring
            have hts : (∑' h : ℤ, if h ≠ 0 then
                  𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h) else 0) =
                ∑' h : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M / (q : ℝ))) * c h :=
              tsum_congr fun h => by dsimp only [c]; rw [harg h]; split_ifs <;> simp
            have hfs : (∑ h ∈ Hset, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)) =
                ∑ h ∈ Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ), 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M / (q : ℝ))) * c h := by
              dsimp only [Hset, c]; rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun h _ => by rw [harg h]; split_ifs <;> simp
            rw [hts, hfs]; exact htr
          -- Count `S_k2.card ≤ 4 * K / Q` by mapping `k₂ ↦ (((k₂ : ℤ) - k₁) / q).natAbs × decide (k₂ < k₁)`!
          have hcard_k2 : (S_k2.card : ℝ) ≤ 4 * K / Q := by
            let R_max : ℕ := ⌊2 * K / Q⌋₊
            let f : ℕ → ℕ × Bool := fun k₂ => ((((k₂ : ℤ) - (k₁ : ℤ)) / (q : ℤ)).natAbs, decide (k₂ < k₁))
            have hmaps : ∀ k₂ ∈ S_k2, f k₂ ∈ Finset.Icc 1 R_max ×ˢ (Finset.univ : Finset Bool) := fun k₂ hk₂ => by
              obtain ⟨hk2f, _, hmod⟩ := Finset.mem_filter.mp hk₂
              obtain ⟨hk2K, hne⟩ := Finset.mem_filter.mp hk2f
              have hdvd : (q : ℤ) ∣ (k₂ : ℤ) - (k₁ : ℤ) := by
                have h := (ZMod.intCast_eq_intCast_iff_dvd_sub (k₁ : ℤ) (k₂ : ℤ) q).mp (by simpa using hmod)
                exact h
              have hmul : (q : ℤ) * (((k₂ : ℤ) - (k₁ : ℤ)) / (q : ℤ)) = (k₂ : ℤ) - (k₁ : ℤ) :=
                Int.mul_ediv_cancel' hdvd
              have hq_nz : (((k₂ : ℤ) - (k₁ : ℤ)) / (q : ℤ)) ≠ 0 := by
                intro h0; rw [h0, mul_zero] at hmul; omega
              have hd1 : 1 ≤ (((k₂ : ℤ) - (k₁ : ℤ)) / (q : ℤ)).natAbs := Int.natAbs_pos.mpr hq_nz
              have habs_diff : ((((k₂ : ℤ) - (k₁ : ℤ)).natAbs : ℕ) : ℝ) ≤ K := by
                have hk1b := hKsub k₁ hk₁
                have hk2b := hKsub k₂ hk2K
                have h1 : |(k₂ : ℝ) - (k₁ : ℝ)| ≤ K := by
                  rw [abs_le]; constructor <;> linarith
                have h2 : ((((k₂ : ℤ) - (k₁ : ℤ)).natAbs : ℕ) : ℝ) = |(k₂ : ℝ) - (k₁ : ℝ)| := by
                  rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, Int.cast_sub,
                    Int.cast_natCast, Int.cast_natCast]
                linarith
              have hmul_abs : (q : ℝ) * ((((k₂ : ℤ) - (k₁ : ℤ)) / (q : ℤ)).natAbs : ℝ) =
                  (((k₂ : ℤ) - (k₁ : ℤ)).natAbs : ℝ) := by
                have h1 : q * (((k₂ : ℤ) - (k₁ : ℤ)) / (q : ℤ)).natAbs = ((k₂ : ℤ) - (k₁ : ℤ)).natAbs := by
                  have := congrArg Int.natAbs hmul
                  simpa [Int.natAbs_mul] using this
                exact_mod_cast h1
              have hd_le : ((((k₂ : ℤ) - (k₁ : ℤ)) / (q : ℤ)).natAbs : ℝ) ≤ 2 * K / Q := by
                have h1 : (Q / 2) * ((((k₂ : ℤ) - (k₁ : ℤ)) / (q : ℤ)).natAbs : ℝ) ≤ K := by
                  calc (Q / 2) * _ ≤ (q : ℝ) * _ := mul_le_mul_of_nonneg_right hq_lo (Nat.cast_nonneg _)
                    _ = (((k₂ : ℤ) - (k₁ : ℤ)).natAbs : ℝ) := hmul_abs
                    _ ≤ K := habs_diff
                exact (le_div_iff₀ hQpos).mpr (by linarith)
              exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, Nat.le_floor hd_le⟩, Finset.mem_univ _⟩
            have hinj : Set.InjOn f (S_k2 : Set ℕ) := fun x hx y hy hEq => by
              have hx' := Finset.mem_filter.mp hx
              have hy' := Finset.mem_filter.mp hy
              have hxne : x ≠ k₁ := (Finset.mem_filter.mp hx'.1).2
              have hyne : y ≠ k₁ := (Finset.mem_filter.mp hy'.1).2
              have hxdvd : (q : ℤ) ∣ (x : ℤ) - (k₁ : ℤ) :=
                (ZMod.intCast_eq_intCast_iff_dvd_sub (k₁ : ℤ) (x : ℤ) q).mp (by simpa using hx'.2.2)
              have hydvd : (q : ℤ) ∣ (y : ℤ) - (k₁ : ℤ) :=
                (ZMod.intCast_eq_intCast_iff_dvd_sub (k₁ : ℤ) (y : ℤ) q).mp (by simpa using hy'.2.2)
              have hxm : (q : ℤ) * (((x : ℤ) - (k₁ : ℤ)) / (q : ℤ)) = (x : ℤ) - (k₁ : ℤ) := Int.mul_ediv_cancel' hxdvd
              have hym : (q : ℤ) * (((y : ℤ) - (k₁ : ℤ)) / (q : ℤ)) = (y : ℤ) - (k₁ : ℤ) := Int.mul_ediv_cancel' hydvd
              have h1 : (((x : ℤ) - (k₁ : ℤ)) / (q : ℤ)).natAbs = (((y : ℤ) - (k₁ : ℤ)) / (q : ℤ)).natAbs :=
                congrArg Prod.fst hEq
              have h2 : decide (x < k₁) = decide (y < k₁) := congrArg Prod.snd hEq
              have hxm_abs : q * (((x : ℤ) - (k₁ : ℤ)) / (q : ℤ)).natAbs = ((x : ℤ) - (k₁ : ℤ)).natAbs := by
                have := congrArg Int.natAbs hxm; simpa [Int.natAbs_mul] using this
              have hym_abs : q * (((y : ℤ) - (k₁ : ℤ)) / (q : ℤ)).natAbs = ((y : ℤ) - (k₁ : ℤ)).natAbs := by
                have := congrArg Int.natAbs hym; simpa [Int.natAbs_mul] using this
              have habs_eq : ((x : ℤ) - (k₁ : ℤ)).natAbs = ((y : ℤ) - (k₁ : ℤ)).natAbs := by rw [← hxm_abs, ← hym_abs, h1]
              by_cases hlt : x < k₁
              · have hylt : y < k₁ := by
                  have : decide (x < k₁) = true := decide_eq_true hlt
                  exact of_decide_eq_true (h2.symm.trans this)
                omega
              · have hynlt : ¬ y < k₁ := by
                  have : decide (x < k₁) = false := decide_eq_false hlt
                  exact of_decide_eq_false (h2.symm.trans this)
                omega
            calc (S_k2.card : ℝ)
                = ((S_k2.image f).card : ℝ) := by rw [Finset.card_image_of_injOn hinj]
              _ ≤ ((Finset.Icc 1 R_max ×ˢ (Finset.univ : Finset Bool)).card : ℝ) := by
                  exact_mod_cast Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
              _ = 2 * (R_max : ℝ) := by rw [Finset.card_product, Nat.card_Icc]; simp; ring
              _ ≤ 2 * (2 * K / Q) := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
              _ = 4 * K / Q := by ring
          refine (norm_sum_le _ _).trans ?_
          calc ∑ k₂ ∈ S_k2, ‖(α k₁ : ℂ) * (α k₂ : ℂ) *
                  ((∑' h : ℤ, if h ≠ 0 then
                      𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h) else 0) -
                   (∑ h ∈ Hset,
                      𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)))‖
              ≤ ∑ _k₂ ∈ S_k2, (Ct * ((M / (q : ℝ)) * (H₁ : ℝ))⁻¹ ^ (N - 1) * (1 / (M / (q : ℝ)))) := by
                refine Finset.sum_le_sum fun k₂ hk₂ => ?_
                have hk2K : k₂ ∈ Kset := (Finset.mem_filter.mp (Finset.mem_filter.mp hk₂).1).1
                rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
                have hα12 : |α k₁| * |α k₂| ≤ 1 := by
                  calc |α k₁| * |α k₂| ≤ 1 * 1 := mul_le_mul (hKsub k₁ hk₁).2.2 (hKsub k₂ hk2K).2.2 (abs_nonneg _) zero_le_one
                    _ = 1 := one_mul 1
                calc |α k₁| * |α k₂| * _ ≤ 1 * (Ct * ((M / (q : ℝ)) * (H₁ : ℝ))⁻¹ ^ (N - 1) * (1 / (M / (q : ℝ)))) :=
                      mul_le_mul hα12 htail_k1 (norm_nonneg _) zero_le_one
                  _ = _ := one_mul _
            _ = (S_k2.card : ℝ) * (Ct * ((M / (q : ℝ)) * (H₁ : ℝ))⁻¹ ^ (N - 1) * (1 / (M / (q : ℝ)))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (4 * K / Q) * (Ct * ((M / (q : ℝ)) * (H₁ : ℝ))⁻¹ ^ (N - 1) * (1 / (M / (q : ℝ)))) :=
                mul_le_mul_of_nonneg_right hcard_k2 (by positivity)
        calc _ ≤ ∑ _k₁ ∈ Kset, ((4 * K / Q) * (Ct * ((M / (q : ℝ)) * (H₁ : ℝ))⁻¹ ^ (N - 1) * (1 / (M / (q : ℝ))))) :=
              Finset.sum_le_sum hpt1
          _ = (Kset.card : ℝ) * ((4 * K / Q) * (Ct * ((M / (q : ℝ)) * (H₁ : ℝ))⁻¹ ^ (N - 1) * (1 / (M / (q : ℝ))))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * K) * ((4 * K / Q) * (Ct * ((M / (q : ℝ)) * (H₁ : ℝ))⁻¹ ^ (N - 1) * (1 / (M / (q : ℝ))))) :=
              mul_le_mul_of_nonneg_right hKcard (by positivity)
          _ = (8 * K ^ 2 / Q) * (Ct * ((M / (q : ℝ)) * (H₁ : ℝ))⁻¹ ^ (N - 1) * (1 / (M / (q : ℝ)))) := by ring
      -- Simplify `(dispPhi / q) * (1 / (M / q)) = dispPhi / M ≤ 1 / M`!
      have hpow_q : ((M / (q : ℝ)) * (H₁ : ℝ))⁻¹ ^ (N - 1) ≤
          (5 / 2 : ℝ) ^ (N - 1) * (Q / (M * (H₁ : ℝ))) ^ (N - 1) := by
        have h1 : ((M / (q : ℝ)) * (H₁ : ℝ))⁻¹ = (q : ℝ) / (M * (H₁ : ℝ)) := by
          field_simp [hM.ne', hqpos.ne', hHpos.ne']
        rw [h1]
        have h2 : (q : ℝ) / (M * (H₁ : ℝ)) ≤ (5 / 2 : ℝ) * (Q / (M * (H₁ : ℝ))) := by
          rw [show (5 / 2 : ℝ) * (Q / (M * (H₁ : ℝ))) = (5 * Q / 2) / (M * (H₁ : ℝ)) by ring]
          exact div_le_div_of_nonneg_right hq_hi (by positivity)
        calc ((q : ℝ) / (M * (H₁ : ℝ))) ^ (N - 1)
            ≤ ((5 / 2 : ℝ) * (Q / (M * (H₁ : ℝ)))) ^ (N - 1) := pow_le_pow_left₀ (by positivity) h2 (N - 1)
          _ = (5 / 2 : ℝ) ^ (N - 1) * (Q / (M * (H₁ : ℝ))) ^ (N - 1) := mul_pow _ _ _
      calc (dispPhi ((q : ℝ) / Q) / (q : ℝ)) * _
          ≤ (dispPhi ((q : ℝ) / Q) / (q : ℝ)) *
              ((8 * K ^ 2 / Q) * (Ct * ((M / (q : ℝ)) * (H₁ : ℝ))⁻¹ ^ (N - 1) * (1 / (M / (q : ℝ))))) :=
            mul_le_mul_of_nonneg_left hinner_k (div_nonneg (dispPhi_nonneg _) hqpos.le)
        _ = dispPhi ((q : ℝ) / Q) * (8 * Ct * K ^ 2 / (M * Q)) * ((M / (q : ℝ)) * (H₁ : ℝ))⁻¹ ^ (N - 1) := by
            field_simp [hM.ne', hqpos.ne', hQpos.ne']
        _ ≤ 1 * (8 * Ct * K ^ 2 / (M * Q)) * ((5 / 2 : ℝ) ^ (N - 1) * (Q / (M * (H₁ : ℝ))) ^ (N - 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (dispPhi_le_one _) (by positivity)) hpow_q (by positivity) (by positivity)
        _ = (8 * Ct * (5 / 2 : ℝ) ^ (N - 1)) * (K ^ 2 / (M * Q)) * (Q / (M * (H₁ : ℝ))) ^ (N - 1) := by ring
    · rw [dispPhi_eq_zero_of_not_mem hmem, zero_div, Complex.ofReal_zero, zero_mul, zero_mul, sub_self, norm_zero]
      split_ifs <;> positivity
  have hsum_q :
      ‖∑ q ∈ (Finset.Icc 1 R_Q).filter (fun q => q.Coprime a.natAbs),
          ((((dispPhi ((q : ℝ) / Q) / (q : ℝ)) : ℝ) : ℂ) *
              (∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
                if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
                  (α k₁ : ℂ) * (α k₂ : ℂ) * ∑' h : ℤ, if h ≠ 0 then
                    𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h) else 0
                else 0) -
            (((dispPhi ((q : ℝ) / Q) / (q : ℝ)) : ℝ) : ℂ) *
              (∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.filter (fun k₂ => k₂ ≠ k₁),
                if k₁.Coprime q ∧ (k₁ : ZMod q) = (k₂ : ZMod q) then
                  (α k₁ : ℂ) * (α k₂ : ℂ) * ∑ h ∈ Hset,
                    𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) * invPhase q k₁ (a * h)
                else 0))‖ ≤
      (20 * Ct * (5 / 2 : ℝ) ^ (N - 1)) * (K ^ 2 / M) * (Q / (M * (H₁ : ℝ))) ^ (N - 1) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.sum_filter]
    calc _ ≤ ∑ _q ∈ Q_supp, ((8 * Ct * (5 / 2 : ℝ) ^ (N - 1)) * (K ^ 2 / (M * Q)) * (Q / (M * (H₁ : ℝ))) ^ (N - 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => (Finset.mem_filter.mp hq).2) (fun _ _ _ => by positivity)
      _ = (Q_supp.card : ℝ) * ((8 * Ct * (5 / 2 : ℝ) ^ (N - 1)) * (K ^ 2 / (M * Q)) * (Q / (M * (H₁ : ℝ))) ^ (N - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (5 * Q / 2) * ((8 * Ct * (5 / 2 : ℝ) ^ (N - 1)) * (K ^ 2 / (M * Q)) * (Q / (M * (H₁ : ℝ))) ^ (N - 1)) :=
          mul_le_mul_of_nonneg_right hQcard (by positivity)
      _ = (20 * Ct * (5 / 2 : ℝ) ^ (N - 1)) * (K ^ 2 / M) * (Q / (M * (H₁ : ℝ))) ^ (N - 1) := by
          field_simp [hQpos.ne', hM.ne']; ring
  calc M * _ ≤ M * ((20 * Ct * (5 / 2 : ℝ) ^ (N - 1)) * (K ^ 2 / M) * (Q / (M * (H₁ : ℝ))) ^ (N - 1)) :=
        mul_le_mul_of_nonneg_left hsum_q hM.le
    _ = (20 * (5 / 2 : ℝ) ^ (N - 1) * Ct) * K ^ 2 * (Q / (M * (H₁ : ℝ))) ^ (N - 1) := by
        field_simp [hM.ne']
    _ ≤ (40 * (5 / 2 : ℝ) ^ (N - 1) * Ct) * K ^ 2 * (Q / (M * (H₁ : ℝ))) ^ (N - 1) := by
        have hnn : 0 ≤ (5 / 2 : ℝ) ^ (N - 1) * Ct * K ^ 2 * (Q / (M * (H₁ : ℝ))) ^ (N - 1) := by positivity
        linarith

/-! ### 5. Exact reciprocity, CRT splitting, and odd-core phase identity for Stage 2 -/

/-- Additive reciprocity on `invPhase`:
`invPhase v u t = e(t / (u * v)) * invPhase u v (-t)` for coprime `u, v ≥ 1`. -/
theorem invPhase_recip {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (huv : u.Coprime v) (t : ℤ) :
    invPhase v u t = crossCuspExp ((t : ℝ) / ((u : ℝ) * (v : ℝ))) * invPhase u v (-t) := by
  let : NeZero u := ⟨by omega⟩
  let : NeZero v := ⟨by omega⟩
  rw [invPhase_eq_stdAddChar huv t, invPhase_eq_stdAddChar huv.symm (-t)]
  have hrec := crossCuspExp_reciprocity huv t
  have hinv : ZMod.stdAddChar (((t : ZMod u) * (↑(ZMod.unitOfCoprime v huv.symm)⁻¹ : ZMod u))) *
      ZMod.stdAddChar ((((-t : ℤ) : ZMod u) * (↑(ZMod.unitOfCoprime v huv.symm)⁻¹ : ZMod u))) = 1 := by
    rw [← AddChar.map_add_eq_mul]
    have h0 : (t : ZMod u) * (↑(ZMod.unitOfCoprime v huv.symm)⁻¹ : ZMod u) +
        ((-t : ℤ) : ZMod u) * (↑(ZMod.unitOfCoprime v huv.symm)⁻¹ : ZMod u) = 0 := by
      push_cast; ring
    rw [h0, AddChar.map_zero_eq_one]
  calc ZMod.stdAddChar ((t : ZMod v) * (↑(ZMod.unitOfCoprime u huv)⁻¹ : ZMod v))
      = ZMod.stdAddChar ((t : ZMod v) * (↑(ZMod.unitOfCoprime u huv)⁻¹ : ZMod v)) *
        (ZMod.stdAddChar ((t : ZMod u) * (↑(ZMod.unitOfCoprime v huv.symm)⁻¹ : ZMod u)) *
         ZMod.stdAddChar (((-t : ℤ) : ZMod u) * (↑(ZMod.unitOfCoprime v huv.symm)⁻¹ : ZMod u))) := by
          rw [hinv, mul_one]
    _ = (ZMod.stdAddChar ((t : ZMod v) * (↑(ZMod.unitOfCoprime u huv)⁻¹ : ZMod v)) *
         ZMod.stdAddChar ((t : ZMod u) * (↑(ZMod.unitOfCoprime v huv.symm)⁻¹ : ZMod u))) *
        ZMod.stdAddChar (((-t : ℤ) : ZMod u) * (↑(ZMod.unitOfCoprime v huv.symm)⁻¹ : ZMod u)) := by ring
    _ = crossCuspExp ((t : ℝ) / ((u : ℝ) * (v : ℝ))) *
        ZMod.stdAddChar (((-t : ℤ) : ZMod u) * (↑(ZMod.unitOfCoprime v huv.symm)⁻¹ : ZMod u)) := by rw [hrec]

/-- CRT splitting of `invPhase` across coprime moduli `u, v ≥ 1`:
`invPhase (u * v) k t = invPhase u (k * v) t * invPhase v (k * u) t`. -/
theorem invPhase_crt_mul {u v k : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (huv : u.Coprime v) (hku : k.Coprime u) (hkv : k.Coprime v) (t : ℤ) :
    invPhase (u * v) k t = invPhase u (k * v) t * invPhase v (k * u) t := by
  let : NeZero u := ⟨by omega⟩
  let : NeZero v := ⟨by omega⟩
  let : NeZero (u * v) := ⟨by positivity⟩
  have hkuv : k.Coprime (u * v) := hku.mul_right hkv
  have hkv_u : (k * v).Coprime u := hku.mul_left huv.symm
  have hku_v : (k * u).Coprime v := hkv.mul_left huv
  rw [invPhase_eq_stdAddChar hkuv t, invPhase_eq_stdAddChar hkv_u t, invPhase_eq_stdAddChar hku_v t]
  set a_u : ℕ := ((↑(ZMod.unitOfCoprime (k * v) hkv_u)⁻¹ : ZMod u)).val
  set a_v : ℕ := ((↑(ZMod.unitOfCoprime (k * u) hku_v)⁻¹ : ZMod v)).val
  have hau : ((k * v : ℕ) : ZMod u) * (a_u : ZMod u) = 1 := by
    dsimp only [a_u]; rw [ZMod.natCast_zmod_val]
    exact_mod_cast Units.mul_inv (ZMod.unitOfCoprime (k * v) hkv_u)
  have hav : ((k * u : ℕ) : ZMod v) * (a_v : ZMod v) = 1 := by
    dsimp only [a_v]; rw [ZMod.natCast_zmod_val]
    exact_mod_cast Units.mul_inv (ZMod.unitOfCoprime (k * u) hku_v)
  have hdvd_u : (u : ℤ) ∣ ((k : ℤ) * ((v : ℤ) * (a_u : ℤ) + (u : ℤ) * (a_v : ℤ)) - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    have h1 : (k : ZMod u) * ((v : ZMod u) * (a_u : ZMod u) + (u : ZMod u) * (a_v : ZMod u)) =
        ((k * v : ℕ) : ZMod u) * (a_u : ZMod u) := by
      rw [ZMod.natCast_self, zero_mul, add_zero, Nat.cast_mul, mul_assoc]
    rw [h1, hau, sub_self]
  have hdvd_v : (v : ℤ) ∣ ((k : ℤ) * ((v : ℤ) * (a_u : ℤ) + (u : ℤ) * (a_v : ℤ)) - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    have h1 : (k : ZMod v) * ((v : ZMod v) * (a_u : ZMod v) + (u : ZMod v) * (a_v : ZMod v)) =
        ((k * u : ℕ) : ZMod v) * (a_v : ZMod v) := by
      rw [ZMod.natCast_self, zero_mul, zero_add, Nat.cast_mul, mul_assoc]
    rw [h1, hav, sub_self]
  have hdvd_uv : ((u * v : ℕ) : ℤ) ∣ ((k : ℤ) * ((v : ℤ) * (a_u : ℤ) + (u : ℤ) * (a_v : ℤ)) - 1) := by
    push_cast; exact huv.isCoprime.mul_dvd hdvd_u hdvd_v
  have hinv_uv : (↑(ZMod.unitOfCoprime k hkuv)⁻¹ : ZMod (u * v)) =
      (((v * a_u + u * a_v : ℕ) : ℤ) : ZMod (u * v)) := by
    have hmul1 : (k : ZMod (u * v)) * (((v * a_u + u * a_v : ℕ) : ℤ) : ZMod (u * v)) = 1 := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (u * v)).mpr hdvd_uv
      push_cast at hz ⊢
      exact sub_eq_zero.mp hz
    have hmul2 : (↑(ZMod.unitOfCoprime k hkuv)⁻¹ : ZMod (u * v)) * (k : ZMod (u * v)) = 1 := by
      exact_mod_cast Units.inv_mul (ZMod.unitOfCoprime k hkuv)
    calc (↑(ZMod.unitOfCoprime k hkuv)⁻¹ : ZMod (u * v))
        = (↑(ZMod.unitOfCoprime k hkuv)⁻¹ : ZMod (u * v)) *
            ((k : ZMod (u * v)) * (((v * a_u + u * a_v : ℕ) : ℤ) : ZMod (u * v))) := by
          rw [hmul1, mul_one]
      _ = ((↑(ZMod.unitOfCoprime k hkuv)⁻¹ : ZMod (u * v)) * (k : ZMod (u * v))) *
            (((v * a_u + u * a_v : ℕ) : ℤ) : ZMod (u * v)) := by rw [mul_assoc]
      _ = (((v * a_u + u * a_v : ℕ) : ℤ) : ZMod (u * v)) := by rw [hmul2, one_mul]
  have h1 : (t : ZMod (u * v)) * (↑(ZMod.unitOfCoprime k hkuv)⁻¹ : ZMod (u * v)) =
      ((t * ((v * a_u + u * a_v : ℕ) : ℤ) : ℤ) : ZMod (u * v)) := by
    rw [hinv_uv]; push_cast; rfl
  have h2 : (t : ZMod u) * (↑(ZMod.unitOfCoprime (k * v) hkv_u)⁻¹ : ZMod u) =
      ((t * (a_u : ℤ) : ℤ) : ZMod u) := by
    push_cast; dsimp only [a_u]; rw [ZMod.natCast_zmod_val]
  have h3 : (t : ZMod v) * (↑(ZMod.unitOfCoprime (k * u) hku_v)⁻¹ : ZMod v) =
      ((t * (a_v : ℤ) : ℤ) : ZMod v) := by
    push_cast; dsimp only [a_v]; rw [ZMod.natCast_zmod_val]
  rw [h1, h2, h3, stdAddChar_intCast_eq_e, stdAddChar_intCast_eq_e, stdAddChar_intCast_eq_e,
    ← crossCuspExp_add_eq]
  congr 1
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  push_cast; field_simp [hu_pos.ne', hv_pos.ne']

/-- Congruence invariance of `invPhase q k t` in `k` and `t` modulo `q`. -/
theorem invPhase_congr_mod {q k₁ k₂ : ℕ} {t₁ t₂ : ℤ}
    (hk : (k₁ : ZMod q) = (k₂ : ZMod q)) (ht : (t₁ : ZMod q) = (t₂ : ZMod q)) :
    invPhase q k₁ t₁ = invPhase q k₂ t₂ := by
  by_cases hq : q ≠ 0
  · let : NeZero q := ⟨hq⟩
    have hiff : k₁.Coprime q ↔ k₂.Coprime q := by
      rw [← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime, hk]
    by_cases hc1 : k₁.Coprime q
    · have hc2 : k₂.Coprime q := hiff.mp hc1
      rw [invPhase_eq_stdAddChar hc1 t₁, invPhase_eq_stdAddChar hc2 t₂, ht]
      have hu : ZMod.unitOfCoprime k₁ hc1 = ZMod.unitOfCoprime k₂ hc2 := Units.ext hk
      rw [hu]
    · have hc2 : ¬ k₂.Coprime q := mt hiff.mpr hc1
      simp only [invPhase, hc1, hc2, ↓reduceDIte]
  · simp only [invPhase, hq, ↓reduceDIte]

/-- Master Stage-2 phase identity combining reciprocity, CRT splitting on `k₁ = M_g * c`,
and the congruence `(q : ZMod c) * (r' : ZMod c) = -(k₂' : ZMod c)`:
`invPhase q (M_g * c) t = e(t / (M_g * c * q)) * invPhase M_g (q * c) (-t) * invPhase c (M_g * k₂') (t * r')`! -/
theorem invPhase_recip_odd_core {q M_g c k₂' : ℕ} {r' t : ℤ}
    (hq : 1 ≤ q) (hMg : 1 ≤ M_g) (hc : 1 ≤ c)
    (hMc : M_g.Coprime c) (hcop_q : (M_g * c).Coprime q) (hcop_k2 : k₂'.Coprime c)
    (hrel : (q : ZMod c) * (r' : ZMod c) = -(k₂' : ZMod c)) :
    invPhase q (M_g * c) t =
      crossCuspExp ((t : ℝ) / (((M_g * c : ℕ) : ℝ) * (q : ℝ))) *
        invPhase M_g (q * c) (-t) * invPhase c (M_g * k₂') (t * r') := by
  have h1 : 1 ≤ M_g * c := Nat.mul_pos hMg hc
  have hMq : q.Coprime M_g := hcop_q.symm.coprime_mul_right_right
  have hcq : q.Coprime c := hcop_q.symm.coprime_mul_left_right
  rw [invPhase_recip h1 hq hcop_q t, invPhase_crt_mul hMg hc hMc hMq hcq (-t), mul_assoc]
  congr 2
  -- Show `invPhase c (q * M_g) (-t) = invPhase c (M_g * k₂') (t * r')`!
  let : NeZero c := ⟨by omega⟩
  have hqM_c : (q * M_g).Coprime c := hcq.mul_left hMc
  have hMk_c : (M_g * k₂').Coprime c := hMc.mul_left hcop_k2
  rw [invPhase_eq_stdAddChar hqM_c (-t), invPhase_eq_stdAddChar hMk_c (t * r')]
  congr 1
  -- Multiply both sides by `(q * M_g) * (M_g * k₂')` in `ZMod c`!
  have hunit_qM : IsUnit ((q * M_g : ℕ) : ZMod c) := (ZMod.isUnit_iff_coprime _ c).mpr hqM_c
  have hunit_Mk : IsUnit ((M_g * k₂' : ℕ) : ZMod c) := (ZMod.isUnit_iff_coprime _ c).mpr hMk_c
  have hinv_qM : ((q * M_g : ℕ) : ZMod c) * (↑(ZMod.unitOfCoprime (q * M_g) hqM_c)⁻¹ : ZMod c) = 1 := by
    exact_mod_cast Units.mul_inv (ZMod.unitOfCoprime (q * M_g) hqM_c)
  have hinv_Mk : ((M_g * k₂' : ℕ) : ZMod c) * (↑(ZMod.unitOfCoprime (M_g * k₂') hMk_c)⁻¹ : ZMod c) = 1 := by
    exact_mod_cast Units.mul_inv (ZMod.unitOfCoprime (M_g * k₂') hMk_c)
  have hprod_eq :
      ((q * M_g : ℕ) : ZMod c) * ((M_g * k₂' : ℕ) : ZMod c) *
        (((-t : ℤ) : ZMod c) * (↑(ZMod.unitOfCoprime (q * M_g) hqM_c)⁻¹ : ZMod c)) =
      ((q * M_g : ℕ) : ZMod c) * ((M_g * k₂' : ℕ) : ZMod c) *
        (((t * r' : ℤ) : ZMod c) * (↑(ZMod.unitOfCoprime (M_g * k₂') hMk_c)⁻¹ : ZMod c)) := by
    have hL : ((q * M_g : ℕ) : ZMod c) * ((M_g * k₂' : ℕ) : ZMod c) *
        (((-t : ℤ) : ZMod c) * (↑(ZMod.unitOfCoprime (q * M_g) hqM_c)⁻¹ : ZMod c)) =
        (((q * M_g : ℕ) : ZMod c) * (↑(ZMod.unitOfCoprime (q * M_g) hqM_c)⁻¹ : ZMod c)) *
          ((M_g * k₂' : ℕ) : ZMod c) * ((-t : ℤ) : ZMod c) := by ring
    have hR : ((q * M_g : ℕ) : ZMod c) * ((M_g * k₂' : ℕ) : ZMod c) *
        (((t * r' : ℤ) : ZMod c) * (↑(ZMod.unitOfCoprime (M_g * k₂') hMk_c)⁻¹ : ZMod c)) =
        (((M_g * k₂' : ℕ) : ZMod c) * (↑(ZMod.unitOfCoprime (M_g * k₂') hMk_c)⁻¹ : ZMod c)) *
          ((q * M_g : ℕ) : ZMod c) * ((t * r' : ℤ) : ZMod c) := by ring
    rw [hL, hR, hinv_qM, hinv_Mk, one_mul, one_mul]
    push_cast
    linear_combination (M_g : ZMod c) * (t : ZMod c) * (-hrel)
  exact (hunit_qM.mul hunit_Mk).mul_left_cancel hprod_eq

end
end MaynardPascadi.Part2Stage1C
