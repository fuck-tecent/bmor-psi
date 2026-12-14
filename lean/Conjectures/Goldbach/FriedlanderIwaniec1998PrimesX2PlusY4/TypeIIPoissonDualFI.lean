import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIICauchyDispersionFI

/-!
# Type II Dual-Frequency Lattice Counting and `1 - 2 + 1 = 0` Dispersion Cancellation

Implements the elementary dual-frequency Poisson bound and principal-term cancellation identity
for Stack A of the Friedlander-Iwaniec (1998) Type II bilinear engine:

1. `dual_freq_inversion`: for non-collinear `z₁, z₂` (`Δ = gCross z₁ z₂ ≠ 0`) and any nonzero
   dual frequency `(h₁, h₂)` satisfying `Δ ∣ (h₁² z₁ - h₂² z₂)`, constructs the unique nonzero
   Gaussian integer `w'` with `(w' * star z₂).im = -h₁²`, `(w' * star z₁).im = -h₂²`, and
   `Δ² * w'.norm ≤ 4 * H⁴ * D₁`.
2. `card_line_solutions_in_gDisk_le`: elementary lattice-line bound showing that for any nonzero
   `w'` with `g = gcd(w'.re, w'.im)`, `{z ∈ gDisk D₁ | (w' * star z).im = c}` is empty unless
   `g ∣ c`, and always has cardinality `≤ 6 * g * √D₁ / √(w'.norm) + 1`.
3. `sum_inv_norm_gDisk_le`: groups `w ∈ gDisk R \ {0}` by Chebyshev shell `max(|re|, |im|) = m`
   to prove `∑_{w ∈ gDisk R \ {0}} 1 / w.norm ≤ 16 * (log R + 1)`.
4. `dual_freq_total_count_bound`: proves unconditionally that the total count of quadruples
   `(z₁, z₂, h₁, h₂)` with `z₁, z₂ ∈ gDisk D₁`, `|Δ| ≥ Δ_min`, `|h₁|, |h₂| ≤ H`, and
   `DualFreqCond z₁ z₂ h₁ h₂` is at most
   `C_dual * H^(2 + ε) * (D₁ * (log (4 * H⁴ * D₁ + 2) + 1) + H⁴ * D₁ / Δ_min²)`,
   which yields a power saving `≪ x^(3/2 - δ)` for the full dual Poisson sum whenever `D₁ ≤ x^(1/2 - δ)`.
5. `dispersion_principal_cancel`: exact `1 - 2 + 1 = 0` cancellation of the `d = 1` principal
   term in `∑_{w ∈ W} (S_odd w - S_smooth w)²`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-! ### Section 1: Dual-Frequency Inversion -/

/-- Nonzero dual-frequency congruence condition `Δ ∣ (h₁² z₁ - h₂² z₂)` where `Δ = gCross z₁ z₂`. -/
def DualFreqCond (z₁ z₂ : GaussianInt) (h₁ h₂ : ℤ) : Prop :=
  (h₁ ≠ 0 ∨ h₂ ≠ 0) ∧
  gCross z₁ z₂ ∣ (h₁ ^ 2 * z₁.re - h₂ ^ 2 * z₂.re) ∧
  gCross z₁ z₂ ∣ (h₁ ^ 2 * z₁.im - h₂ ^ 2 * z₂.im)

/-- Dual-frequency inversion: given `Δ = gCross z₁ z₂ ≠ 0` and `DualFreqCond z₁ z₂ h₁ h₂`,
there exists a unique nonzero `w' : GaussianInt` such that
`Δ * w'.re = h₁² z₁.re - h₂² z₂.re`, `Δ * w'.im = h₁² z₁.im - h₂² z₂.im`,
`(w' * star z₂).im = -h₁²`, and `(w' * star z₁).im = -h₂²`. -/
theorem dual_freq_inversion {z₁ z₂ : GaussianInt} {h₁ h₂ : ℤ}
    (hΔ : gCross z₁ z₂ ≠ 0) (hcond : DualFreqCond z₁ z₂ h₁ h₂) :
    ∃! w' : GaussianInt,
      w' ≠ 0 ∧
      gCross z₁ z₂ * w'.re = h₁ ^ 2 * z₁.re - h₂ ^ 2 * z₂.re ∧
      gCross z₁ z₂ * w'.im = h₁ ^ 2 * z₁.im - h₂ ^ 2 * z₂.im ∧
      (w' * star z₂).im = -h₁ ^ 2 ∧
      (w' * star z₁).im = -h₂ ^ 2 := by
  rcases hcond with ⟨hne0, ⟨a', ha'⟩, ⟨b', hb'⟩⟩
  let w' : GaussianInt := ⟨a', b'⟩
  have hre : gCross z₁ z₂ * w'.re = h₁ ^ 2 * z₁.re - h₂ ^ 2 * z₂.re := ha'.symm
  have him : gCross z₁ z₂ * w'.im = h₁ ^ 2 * z₁.im - h₂ ^ 2 * z₂.im := hb'.symm
  have hw_im2 : (w' * star z₂).im = -h₁ ^ 2 := by
    apply mul_left_cancel₀ hΔ
    rw [gmul_im]
    change gCross z₁ z₂ * (w'.re * (-z₂.im) + w'.im * z₂.re) = gCross z₁ z₂ * (-h₁ ^ 2)
    have hcomb : gCross z₁ z₂ * (w'.re * (-z₂.im) + w'.im * z₂.re) =
        -(gCross z₁ z₂ * w'.re) * z₂.im + (gCross z₁ z₂ * w'.im) * z₂.re := by ring
    rw [hcomb, hre, him]
    unfold gCross; ring
  have hw_im1 : (w' * star z₁).im = -h₂ ^ 2 := by
    apply mul_left_cancel₀ hΔ
    rw [gmul_im]
    change gCross z₁ z₂ * (w'.re * (-z₁.im) + w'.im * z₁.re) = gCross z₁ z₂ * (-h₂ ^ 2)
    have hcomb : gCross z₁ z₂ * (w'.re * (-z₁.im) + w'.im * z₁.re) =
        -(gCross z₁ z₂ * w'.re) * z₁.im + (gCross z₁ z₂ * w'.im) * z₁.re := by ring
    rw [hcomb, hre, him]
    unfold gCross; ring
  have hw_ne0 : w' ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hw_im2 hw_im1
    change (0 : ℤ) = -h₁ ^ 2 at hw_im2
    change (0 : ℤ) = -h₂ ^ 2 at hw_im1
    have hh1 : h₁ = 0 := by nlinarith
    have hh2 : h₂ = 0 := by nlinarith
    rcases hne0 with h | h <;> exact h (by assumption)
  refine ⟨w', ⟨hw_ne0, hre, him, hw_im2, hw_im1⟩, ?_⟩
  rintro w'' ⟨_, hre'', him'', _, _⟩
  ext
  · exact mul_left_cancel₀ hΔ (hre''.trans hre.symm)
  · exact mul_left_cancel₀ hΔ (him''.trans him.symm)

/-- Norm bound on the inverted dual Gaussian integer `w'`:
if `|h₁|, |h₂| ≤ H` and `z₁.norm, z₂.norm ≤ D₁`, then `Δ² * w'.norm ≤ 4 * H⁴ * D₁`. -/
lemma dual_freq_norm_bound {z₁ z₂ w' : GaussianInt} {h₁ h₂ : ℤ} {H D₁ : ℕ}
    (hre : gCross z₁ z₂ * w'.re = h₁ ^ 2 * z₁.re - h₂ ^ 2 * z₂.re)
    (him : gCross z₁ z₂ * w'.im = h₁ ^ 2 * z₁.im - h₂ ^ 2 * z₂.im)
    (hh₁ : |h₁| ≤ (H : ℤ)) (hh₂ : |h₂| ≤ (H : ℤ))
    (hz₁ : z₁.norm ≤ (D₁ : ℤ)) (hz₂ : z₂.norm ≤ (D₁ : ℤ)) :
    gCross z₁ z₂ ^ 2 * w'.norm ≤ 4 * (H : ℤ) ^ 4 * (D₁ : ℤ) := by
  have hh₁2 : h₁ ^ 2 ≤ (H : ℤ) ^ 2 := by
    rw [← sq_abs h₁]; exact pow_le_pow_left₀ (abs_nonneg _) hh₁ 2
  have hh₂2 : h₂ ^ 2 ≤ (H : ℤ) ^ 2 := by
    rw [← sq_abs h₂]; exact pow_le_pow_left₀ (abs_nonneg _) hh₂ 2
  have hh₁4 : h₁ ^ 4 ≤ (H : ℤ) ^ 4 := by
    have h1 : (h₁ ^ 2) ^ 2 ≤ ((H : ℤ) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hh₁2 2
    linarith [show (h₁ ^ 2) ^ 2 = h₁ ^ 4 by ring, show ((H : ℤ) ^ 2) ^ 2 = (H : ℤ) ^ 4 by ring]
  have hh₂4 : h₂ ^ 4 ≤ (H : ℤ) ^ 4 := by
    have h1 : (h₂ ^ 2) ^ 2 ≤ ((H : ℤ) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hh₂2 2
    linarith [show (h₂ ^ 2) ^ 2 = h₂ ^ 4 by ring, show ((H : ℤ) ^ 2) ^ 2 = (H : ℤ) ^ 4 by ring]
  have hexp : gCross z₁ z₂ ^ 2 * w'.norm =
      (h₁ ^ 2 * z₁.re - h₂ ^ 2 * z₂.re) ^ 2 + (h₁ ^ 2 * z₁.im - h₂ ^ 2 * z₂.im) ^ 2 := by
    rw [gnorm_eq]
    linear_combination (gCross z₁ z₂ * w'.re + (h₁ ^ 2 * z₁.re - h₂ ^ 2 * z₂.re)) * hre +
                       (gCross z₁ z₂ * w'.im + (h₁ ^ 2 * z₁.im - h₂ ^ 2 * z₂.im)) * him
  have hcs_re : (h₁ ^ 2 * z₁.re - h₂ ^ 2 * z₂.re) ^ 2 ≤
      2 * (h₁ ^ 4 * z₁.re ^ 2 + h₂ ^ 4 * z₂.re ^ 2) := by
    nlinarith [sq_nonneg (h₁ ^ 2 * z₁.re + h₂ ^ 2 * z₂.re)]
  have hcs_im : (h₁ ^ 2 * z₁.im - h₂ ^ 2 * z₂.im) ^ 2 ≤
      2 * (h₁ ^ 4 * z₁.im ^ 2 + h₂ ^ 4 * z₂.im ^ 2) := by
    nlinarith [sq_nonneg (h₁ ^ 2 * z₁.im + h₂ ^ 2 * z₂.im)]
  have hsum : 2 * (h₁ ^ 4 * z₁.re ^ 2 + h₂ ^ 4 * z₂.re ^ 2) +
      2 * (h₁ ^ 4 * z₁.im ^ 2 + h₂ ^ 4 * z₂.im ^ 2) =
      2 * (h₁ ^ 4 * z₁.norm + h₂ ^ 4 * z₂.norm) := by
    rw [gnorm_eq, gnorm_eq]; ring
  have h1 : h₁ ^ 4 * z₁.norm ≤ (H : ℤ) ^ 4 * (D₁ : ℤ) :=
    mul_le_mul hh₁4 hz₁ (gnorm_nonneg z₁) (by positivity)
  have h2 : h₂ ^ 4 * z₂.norm ≤ (H : ℤ) ^ 4 * (D₁ : ℤ) :=
    mul_le_mul hh₂4 hz₂ (gnorm_nonneg z₂) (by positivity)
  linarith

/-! ### Section 2: Elementary Lattice-Line Bound in `gDisk D₁` -/

private lemma card_line_solutions_primitive_le {w'' : GaussianInt} (hprim : IsPrimitive w'')
    (hw'' : w'' ≠ 0) (c' : ℤ) (D₁ : ℕ) (hD₁ : 1 ≤ D₁) :
    (((gDisk D₁).filter (fun z => (w'' * star z).im = c')).card : ℝ) ≤
      6 * Real.sqrt (D₁ : ℝ) / Real.sqrt (w''.norm : ℝ) + 1 := by
  set S := (gDisk D₁).filter (fun z => (w'' * star z).im = c')
  set s := Nat.sqrt D₁
  have hw_norm_pos : (0 : ℝ) < (w''.norm : ℝ) := by
    have h1 : 0 < w''.norm := by
      rw [gnorm_eq]
      by_contra hle; push Not at hle
      have hr : w''.re = 0 := by nlinarith [sq_nonneg w''.re, sq_nonneg w''.im]
      have hi : w''.im = 0 := by nlinarith [sq_nonneg w''.re, sq_nonneg w''.im]
      exact hw'' (by ext <;> assumption)
    exact_mod_cast h1
  have hmem_box : ∀ z ∈ gDisk D₁, -(s : ℤ) ≤ z.re ∧ z.re ≤ (s : ℤ) ∧ -(s : ℤ) ≤ z.im ∧ z.im ≤ (s : ℤ) := by
    intro z hz
    unfold gDisk at hz
    rcases Finset.mem_image.mp hz with ⟨⟨a, b⟩, hab, hzw⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rcases Finset.mem_Icc.mp ha with ⟨ha1, ha2⟩
    rcases Finset.mem_Icc.mp hb with ⟨hb1, hb2⟩
    have hre : z.re = a := by rw [← hzw]
    have him : z.im = b := by rw [← hzw]
    exact ⟨hre ▸ ha1, hre ▸ ha2, him ▸ hb1, him ▸ hb2⟩
  -- Helper: if `f : GaussianInt → ℤ` maps `S` into `[-s, s]`, is injective on `S`, and every
  -- pair `z₁, z₂ ∈ S` satisfies `(a : ℤ) ∣ (f z₁ - f z₂)` with `1 ≤ a`, then `S.card ≤ 2 * s / a + 1`.
  have hstep_count : ∀ (f : GaussianInt → ℤ) (a : ℕ), 1 ≤ a →
      (∀ z ∈ S, -(s : ℤ) ≤ f z ∧ f z ≤ (s : ℤ)) →
      (∀ z₁ ∈ S, ∀ z₂ ∈ S, f z₁ = f z₂ → z₁ = z₂) →
      (∀ z₁ ∈ S, ∀ z₂ ∈ S, (a : ℤ) ∣ (f z₁ - f z₂)) →
      S.card ≤ 2 * s / a + 1 := by
    intro f a ha hbounds hinj hdvd
    by_cases hS : S.Nonempty
    · obtain ⟨z₀, hz₀⟩ := hS
      let gmap : GaussianInt → ℤ := fun z => (f z + (s : ℤ)) / (a : ℤ)
      have hsub : S.image gmap ⊆ Finset.Icc 0 ((2 * s / a : ℕ) : ℤ) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
        rcases hbounds z hz with ⟨hlo, hhi⟩
        rw [Finset.mem_Icc]
        constructor
        · exact Int.ediv_nonneg (by omega) (by omega)
        · have h1 : f z + (s : ℤ) ≤ (2 * s : ℕ) := by push_cast; omega
          have h2 : (f z + (s : ℤ)) / (a : ℤ) ≤ ((2 * s : ℕ) : ℤ) / (a : ℤ) :=
            Int.ediv_le_ediv (by omega) h1
          exact_mod_cast h2
      have hginj : Set.InjOn gmap (↑S : Set GaussianInt) := by
        intro z₁ hz₁ z₂ hz₂ hgeq
        have hd : (a : ℤ) ∣ (f z₁ - f z₂) := hdvd z₁ hz₁ z₂ hz₂
        rcases hd with ⟨k, hk⟩
        have hrel : f z₁ + (s : ℤ) = (f z₂ + (s : ℤ)) + (a : ℤ) * k := by linarith
        dsimp only [gmap] at hgeq
        rw [hrel, Int.add_mul_ediv_left _ _ (by omega : (a : ℤ) ≠ 0)] at hgeq
        have hk0 : k = 0 := by omega
        have hf_eq : f z₁ = f z₂ := by rw [hk0, mul_zero] at hk; omega
        exact hinj z₁ hz₁ z₂ hz₂ hf_eq
      calc S.card = (S.image gmap).card := (Finset.card_image_of_injOn hginj).symm
        _ ≤ (Finset.Icc (0 : ℤ) ((2 * s / a : ℕ) : ℤ)).card := Finset.card_le_card hsub
        _ = 2 * s / a + 1 := by
            rw [Int.card_Icc, sub_zero, ← Nat.cast_succ, Int.toNat_natCast]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]; exact Nat.zero_le _
  -- Case split on `w''.im.natAbs ≤ w''.re.natAbs` vs `w''.re.natAbs < w''.im.natAbs`
  have hcase_bound : ∃ a : ℕ, 1 ≤ a ∧ w''.norm ≤ 2 * (a : ℤ) ^ 2 ∧ S.card ≤ 2 * s / a + 1 := by
    by_cases hcmp : w''.im.natAbs ≤ w''.re.natAbs
    · refine ⟨w''.re.natAbs, ?_, ?_, ?_⟩
      · by_contra h0
        have hr0 : w''.re = 0 := Int.natAbs_eq_zero.mp (by omega)
        have hi0 : w''.im = 0 := Int.natAbs_eq_zero.mp (by omega)
        exact hw'' (by ext <;> assumption)
      · rw [gnorm_eq]
        have hr : w''.re ^ 2 = (w''.re.natAbs : ℤ) ^ 2 := by exact_mod_cast (Int.natAbs_sq w''.re).symm
        have hi : w''.im ^ 2 = (w''.im.natAbs : ℤ) ^ 2 := by exact_mod_cast (Int.natAbs_sq w''.im).symm
        have hle : (w''.im.natAbs : ℤ) ^ 2 ≤ (w''.re.natAbs : ℤ) ^ 2 := by
          exact_mod_cast Nat.pow_le_pow_left hcmp 2
        linarith
      · apply hstep_count (fun z => z.re) w''.re.natAbs
        · by_contra h0
          have hr0 : w''.re = 0 := Int.natAbs_eq_zero.mp (by omega)
          have hi0 : w''.im = 0 := Int.natAbs_eq_zero.mp (by omega)
          exact hw'' (by ext <;> assumption)
        · intro z hz; exact ⟨(hmem_box z (Finset.mem_filter.mp hz).1).1, (hmem_box z (Finset.mem_filter.mp hz).1).2.1⟩
        · intro z₁ hz₁ z₂ hz₂ hre_eq
          have h1 : w''.re * (-z₁.im) + w''.im * z₁.re = c' := (Finset.mem_filter.mp hz₁).2
          have h2 : w''.re * (-z₂.im) + w''.im * z₂.re = c' := (Finset.mem_filter.mp hz₂).2
          have hr_ne : w''.re ≠ 0 := by
            intro hr0; have hi0 : w''.im = 0 := by rw [hr0] at hcmp; simp at hcmp; exact hcmp
            exact hw'' (by ext <;> assumption)
          have him_eq : z₁.im = z₂.im := by
            have : w''.re * (z₁.im - z₂.im) = 0 := by rw [hre_eq] at h1; linarith
            have := (mul_eq_zero.mp this).resolve_left hr_ne
            omega
          ext; exact hre_eq; exact him_eq
        · intro z₁ hz₁ z₂ hz₂
          have h1 : w''.re * (-z₁.im) + w''.im * z₁.re = c' := (Finset.mem_filter.mp hz₁).2
          have h2 : w''.re * (-z₂.im) + w''.im * z₂.re = c' := (Finset.mem_filter.mp hz₂).2
          have hcop : IsCoprime w''.re w''.im := Int.isCoprime_iff_gcd_eq_one.mpr hprim
          have hd : w''.re ∣ (z₁.re - z₂.re) :=
            hcop.dvd_of_dvd_mul_left ⟨z₁.im - z₂.im, by linarith⟩
          exact Int.natAbs_dvd.mpr hd
    · refine ⟨w''.im.natAbs, ?_, ?_, ?_⟩
      · omega
      · rw [gnorm_eq]
        have hr : w''.re ^ 2 = (w''.re.natAbs : ℤ) ^ 2 := by exact_mod_cast (Int.natAbs_sq w''.re).symm
        have hi : w''.im ^ 2 = (w''.im.natAbs : ℤ) ^ 2 := by exact_mod_cast (Int.natAbs_sq w''.im).symm
        have hle : (w''.re.natAbs : ℤ) ^ 2 ≤ (w''.im.natAbs : ℤ) ^ 2 := by
          exact_mod_cast Nat.pow_le_pow_left (by omega : w''.re.natAbs ≤ w''.im.natAbs) 2
        linarith
      · apply hstep_count (fun z => z.im) w''.im.natAbs (by omega)
        · intro z hz; exact ⟨(hmem_box z (Finset.mem_filter.mp hz).1).2.2.1, (hmem_box z (Finset.mem_filter.mp hz).1).2.2.2⟩
        · intro z₁ hz₁ z₂ hz₂ him_eq
          have h1 : w''.re * (-z₁.im) + w''.im * z₁.re = c' := (Finset.mem_filter.mp hz₁).2
          have h2 : w''.re * (-z₂.im) + w''.im * z₂.re = c' := (Finset.mem_filter.mp hz₂).2
          have hi_ne : w''.im ≠ 0 := by intro hi0; rw [hi0] at hcmp; simp at hcmp
          have hre_eq : z₁.re = z₂.re := by
            have : w''.im * (z₁.re - z₂.re) = 0 := by rw [him_eq] at h1; linarith
            have := (mul_eq_zero.mp this).resolve_left hi_ne
            omega
          ext; exact hre_eq; exact him_eq
        · intro z₁ hz₁ z₂ hz₂
          have h1 : w''.re * (-z₁.im) + w''.im * z₁.re = c' := (Finset.mem_filter.mp hz₁).2
          have h2 : w''.re * (-z₂.im) + w''.im * z₂.re = c' := (Finset.mem_filter.mp hz₂).2
          have hcop : IsCoprime w''.im w''.re := (Int.isCoprime_iff_gcd_eq_one.mpr hprim).symm
          have hd : w''.im ∣ (z₁.im - z₂.im) :=
            hcop.dvd_of_dvd_mul_left ⟨z₁.re - z₂.re, by linarith⟩
          exact Int.natAbs_dvd.mpr hd
  rcases hcase_bound with ⟨a, ha1, hnorm_le, hcard_nat⟩
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have hs_le_sqrt : (s : ℝ) ≤ Real.sqrt (D₁ : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg s) (Nat.cast_nonneg D₁)]
    exact_mod_cast (by simpa [sq] using Nat.sqrt_le D₁ : s ^ 2 ≤ D₁)
  have hsqrt_le_a : Real.sqrt (w''.norm : ℝ) ≤ 2 * (a : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hR : (w''.norm : ℝ) ≤ 2 * (a : ℝ) ^ 2 := by exact_mod_cast hnorm_le
    nlinarith
  have hdiv_le : ((2 * s / a : ℕ) : ℝ) ≤ 6 * Real.sqrt (D₁ : ℝ) / Real.sqrt (w''.norm : ℝ) := by
    have h1 : ((2 * s / a : ℕ) : ℝ) ≤ (2 * (s : ℝ)) / (a : ℝ) := by
      rw [le_div_iff₀ ha_pos]
      exact_mod_cast (Nat.div_mul_le_self (2 * s) a)
    have h2 : (2 * (s : ℝ)) / (a : ℝ) ≤ 4 * Real.sqrt (D₁ : ℝ) / Real.sqrt (w''.norm : ℝ) := by
      rw [div_le_div_iff₀ ha_pos (Real.sqrt_pos.mpr hw_norm_pos)]
      calc 2 * (s : ℝ) * Real.sqrt (w''.norm : ℝ)
          ≤ 2 * Real.sqrt (D₁ : ℝ) * (2 * (a : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hs_le_sqrt (by norm_num)) hsqrt_le_a
              (Real.sqrt_nonneg _) (by positivity)
        _ = 4 * Real.sqrt (D₁ : ℝ) * (a : ℝ) := by ring
    have h3 : (0 : ℝ) ≤ Real.sqrt (D₁ : ℝ) / Real.sqrt (w''.norm : ℝ) := by positivity
    have h4 : 4 * Real.sqrt (D₁ : ℝ) / Real.sqrt (w''.norm : ℝ) ≤
        6 * Real.sqrt (D₁ : ℝ) / Real.sqrt (w''.norm : ℝ) := by
      rw [mul_div_assoc, mul_div_assoc]; linarith
    linarith
  have hcast : (S.card : ℝ) ≤ ((2 * s / a : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_nat
  linarith

/-- Elementary lattice-line bound for arbitrary nonzero `w' : GaussianInt`:
1. If `Int.gcd w'.re w'.im` does not divide `c`, then `{z ∈ gDisk D₁ | (w' * star z).im = c}` is empty.
2. In all cases, its cardinality is `≤ 6 * (Int.gcd w'.re w'.im) * √D₁ / √(w'.norm) + 1`. -/
theorem card_line_solutions_in_gDisk_le {w' : GaussianInt} (hw' : w' ≠ 0) (c : ℤ)
    {D₁ : ℕ} (hD₁ : 1 ≤ D₁) :
    (¬ ((Int.gcd w'.re w'.im : ℤ) ∣ c) →
      ((gDisk D₁).filter (fun z => (w' * star z).im = c)).card = 0) ∧
    (((gDisk D₁).filter (fun z => (w' * star z).im = c)).card : ℝ) ≤
      6 * (Int.gcd w'.re w'.im : ℝ) * Real.sqrt (D₁ : ℝ) / Real.sqrt (w'.norm : ℝ) + 1 := by
  set g := Int.gcd w'.re w'.im
  have hg_pos : 1 ≤ g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    have hr0 : w'.re = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_left hg0)
    have hi0 : w'.im = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_right hg0)
    exact hw' (by ext <;> assumption)
  have hg_re : (g : ℤ) ∣ w'.re := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
  have hg_im : (g : ℤ) ∣ w'.im := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
  have hpart1 : ¬ ((g : ℤ) ∣ c) → ((gDisk D₁).filter (fun z => (w' * star z).im = c)).card = 0 := by
    intro hndvd
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _ heq
    apply hndvd
    rw [← heq, gmul_im]
    exact dvd_add (dvd_mul_of_dvd_left hg_re _) (dvd_mul_of_dvd_left hg_im _)
  refine ⟨hpart1, ?_⟩
  by_cases hgdvd : (g : ℤ) ∣ c
  · rcases hg_re with ⟨a', ha'⟩
    rcases hg_im with ⟨b', hb'⟩
    rcases hgdvd with ⟨c', hc'⟩
    let w'' : GaussianInt := ⟨a', b'⟩
    have hw_eq : w' = (⟨(g : ℤ), 0⟩ : GaussianInt) * w'' := by
      ext
      · rw [gmul_re]; dsimp [w'']; linarith
      · rw [gmul_im]; dsimp [w'']; linarith
    have hw''_ne0 : w'' ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hw_eq; exact hw' hw_eq
    have hprim : IsPrimitive w'' := by
      unfold IsPrimitive
      have h1 : Int.gcd w'.re w'.im = g * Int.gcd a' b' := by
        rw [ha', hb', Int.gcd_def, Int.gcd_def, Int.natAbs_mul, Int.natAbs_mul,
          Int.natAbs_natCast, Nat.gcd_mul_left]
      have h2 : g = g * Int.gcd a' b' := h1
      have h3 : g * 1 = g * Int.gcd a' b' := by linarith
      exact (Nat.mul_left_cancel (by omega : 0 < g) h3).symm
    have hfilt_eq : (gDisk D₁).filter (fun z => (w' * star z).im = c) =
        (gDisk D₁).filter (fun z => (w'' * star z).im = c') := by
      ext z; simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      rw [gmul_im, gmul_im, ha', hb', hc']
      constructor
      · intro h; exact mul_left_cancel₀ (by omega : (g : ℤ) ≠ 0) (by linarith)
      · intro h
        change (g : ℤ) * a' * (-z.im) + (g : ℤ) * b' * z.re = (g : ℤ) * c'
        dsimp [w''] at h; linear_combination (g : ℤ) * h
    have hnorm_eq : (w'.norm : ℝ) = (g : ℝ) ^ 2 * (w''.norm : ℝ) := by
      have hZ : w'.norm = (g : ℤ) ^ 2 * w''.norm := by
        rw [gnorm_eq, gnorm_eq, ha', hb']; dsimp [w'']; ring
      exact_mod_cast hZ
    have hsqrt_eq : Real.sqrt (w'.norm : ℝ) = (g : ℝ) * Real.sqrt (w''.norm : ℝ) := by
      rw [hnorm_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg g)]
    rw [hfilt_eq, hsqrt_eq]
    have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
    have hcancel : 6 * (g : ℝ) * Real.sqrt (D₁ : ℝ) / ((g : ℝ) * Real.sqrt (w''.norm : ℝ)) =
        6 * Real.sqrt (D₁ : ℝ) / Real.sqrt (w''.norm : ℝ) := by
      field_simp [hg_ne]
    rw [hcancel]
    exact card_line_solutions_primitive_le hprim hw''_ne0 c' D₁ hD₁
  · rw [hpart1 hgdvd, Nat.cast_zero]
    positivity

/-! ### Section 3: Harmonic Norm Sum Over `gDisk R \ {0}` -/

/-- Harmonic sum of `1 / w.norm` over nonzero `w ∈ gDisk R` is `≤ 16 * (log R + 1)`. -/
theorem sum_inv_norm_gDisk_le (R : ℕ) (hR : 1 ≤ R) :
    (∑ w ∈ (gDisk R).filter (fun w => w ≠ 0), (1 : ℝ) / (w.norm : ℝ)) ≤
      16 * (Real.log (R : ℝ) + 1) := by
  set s := Nat.sqrt R
  have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  let shell : ℕ → Finset GaussianInt := fun m =>
    (gDisk R).filter (fun w => max w.re.natAbs w.im.natAbs = m)
  have hmaps : ∀ w ∈ (gDisk R).filter (fun w => w ≠ 0),
      max w.re.natAbs w.im.natAbs ∈ Finset.Icc 1 s := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwD, hw0⟩
    unfold gDisk at hwD
    rcases Finset.mem_image.mp hwD with ⟨⟨a, b⟩, hab, hzw⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rcases Finset.mem_Icc.mp ha with ⟨ha1, ha2⟩
    rcases Finset.mem_Icc.mp hb with ⟨hb1, hb2⟩
    have hre : w.re = a := by rw [← hzw]
    have him : w.im = b := by rw [← hzw]
    rw [Finset.mem_Icc]
    constructor
    · by_contra hlt
      have hm0 : max w.re.natAbs w.im.natAbs = 0 := by omega
      have hr0 : w.re = 0 := Int.natAbs_eq_zero.mp (by omega)
      have hi0 : w.im = 0 := Int.natAbs_eq_zero.mp (by omega)
      exact hw0 (by ext <;> assumption)
    · exact max_le (by omega) (by omega)
  have hfib : (∑ w ∈ (gDisk R).filter (fun w => w ≠ 0), (1 : ℝ) / (w.norm : ℝ)) =
      ∑ m ∈ Finset.Icc 1 s, ∑ w ∈ shell m, (1 : ℝ) / (w.norm : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl; intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext w
    simp only [shell, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hwD, _⟩, hmax⟩; exact ⟨hwD, hmax⟩
    · rintro ⟨hwD, hmax⟩
      refine ⟨⟨hwD, fun h0 => ?_⟩, hmax⟩
      rw [h0] at hmax; simp at hmax; omega
  rw [hfib]
  have hshell_le : ∀ m ∈ Finset.Icc 1 s,
      (∑ w ∈ shell m, (1 : ℝ) / (w.norm : ℝ)) ≤ 16 * ((1 : ℝ) / (m : ℝ)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hcard : (shell m).card ≤ 16 * m := by
      let B1 : Finset GaussianInt :=
        ((({-(m : ℤ), (m : ℤ)} : Finset ℤ) ×ˢ Finset.Icc (-(m : ℤ)) (m : ℤ)).image
          (fun p => (⟨p.1, p.2⟩ : GaussianInt)))
      let B2 : Finset GaussianInt :=
        ((Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ ({-(m : ℤ), (m : ℤ)} : Finset ℤ)).image
          (fun p => (⟨p.1, p.2⟩ : GaussianInt)))
      have hsub : shell m ⊆ B1 ∪ B2 := by
        intro w hw
        have hmax : max w.re.natAbs w.im.natAbs = m := (Finset.mem_filter.mp hw).2
        have hre_le : -(m : ℤ) ≤ w.re ∧ w.re ≤ (m : ℤ) := by
          have : w.re.natAbs ≤ m := le_trans (le_max_left _ _) (le_of_eq hmax); omega
        have him_le : -(m : ℤ) ≤ w.im ∧ w.im ≤ (m : ℤ) := by
          have : w.im.natAbs ≤ m := le_trans (le_max_right _ _) (le_of_eq hmax); omega
        rw [Finset.mem_union]
        rcases max_choice w.re.natAbs w.im.natAbs with hl | hr
        · left
          have hre_eq : w.re.natAbs = m := hl ▸ hmax
          have hre_mem : w.re ∈ ({-(m : ℤ), (m : ℤ)} : Finset ℤ) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          exact Finset.mem_image.mpr ⟨(w.re, w.im),
            Finset.mem_product.mpr ⟨hre_mem, Finset.mem_Icc.mpr him_le⟩, by cases w; rfl⟩
        · right
          have him_eq : w.im.natAbs = m := hr ▸ hmax
          have him_mem : w.im ∈ ({-(m : ℤ), (m : ℤ)} : Finset ℤ) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          exact Finset.mem_image.mpr ⟨(w.re, w.im),
            Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hre_le, him_mem⟩, by cases w; rfl⟩
      have hB1 : B1.card ≤ 2 * (2 * m + 1) := by
        calc B1.card ≤ (({-(m : ℤ), (m : ℤ)} : Finset ℤ) ×ˢ Finset.Icc (-(m : ℤ)) (m : ℤ)).card :=
              Finset.card_image_le
          _ = ({-(m : ℤ), (m : ℤ)} : Finset ℤ).card * (Finset.Icc (-(m : ℤ)) (m : ℤ)).card :=
              Finset.card_product _ _
          _ ≤ 2 * (2 * m + 1) := by
              have h1 : ({-(m : ℤ), (m : ℤ)} : Finset ℤ).card ≤ 2 := Finset.card_le_two
              have h2 : (Finset.Icc (-(m : ℤ)) (m : ℤ)).card = 2 * m + 1 := by rw [Int.card_Icc]; omega
              rw [h2]; exact Nat.mul_le_mul_right _ h1
      have hB2 : B2.card ≤ (2 * m + 1) * 2 := by
        calc B2.card ≤ (Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ ({-(m : ℤ), (m : ℤ)} : Finset ℤ)).card :=
              Finset.card_image_le
          _ = (Finset.Icc (-(m : ℤ)) (m : ℤ)).card * ({-(m : ℤ), (m : ℤ)} : Finset ℤ).card :=
              Finset.card_product _ _
          _ ≤ (2 * m + 1) * 2 := by
              have h1 : ({-(m : ℤ), (m : ℤ)} : Finset ℤ).card ≤ 2 := Finset.card_le_two
              have h2 : (Finset.Icc (-(m : ℤ)) (m : ℤ)).card = 2 * m + 1 := by rw [Int.card_Icc]; omega
              rw [h2]; exact Nat.mul_le_mul_left _ h1
      have hunion := (Finset.card_le_card hsub).trans (Finset.card_union_le B1 B2)
      omega
    have hpt : ∀ w ∈ shell m, (1 : ℝ) / (w.norm : ℝ) ≤ (1 : ℝ) / ((m : ℝ) ^ 2) := by
      intro w hw
      have hmax : max w.re.natAbs w.im.natAbs = m := (Finset.mem_filter.mp hw).2
      have hnorm_ge : (m : ℤ) ^ 2 ≤ w.norm := by
        rw [gnorm_eq]
        have hr : w.re ^ 2 = (w.re.natAbs : ℤ) ^ 2 := by exact_mod_cast (Int.natAbs_sq w.re).symm
        have hi : w.im ^ 2 = (w.im.natAbs : ℤ) ^ 2 := by exact_mod_cast (Int.natAbs_sq w.im).symm
        rcases max_choice w.re.natAbs w.im.natAbs with hl | hr'
        · have : w.re.natAbs = m := hl ▸ hmax
          rw [hr, this]; linarith [sq_nonneg w.im]
        · have : w.im.natAbs = m := hr' ▸ hmax
          rw [hi, this]; linarith [sq_nonneg w.re]
      have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast hnorm_ge)
    have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    calc (∑ w ∈ shell m, (1 : ℝ) / (w.norm : ℝ))
        ≤ ∑ _w ∈ shell m, (1 : ℝ) / ((m : ℝ) ^ 2) := Finset.sum_le_sum hpt
      _ = ((shell m).card : ℝ) * ((1 : ℝ) / ((m : ℝ) ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (16 * (m : ℝ)) * ((1 : ℝ) / ((m : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 16 * ((1 : ℝ) / (m : ℝ)) := by field_simp [hm_posR.ne']
  have hlog_s : Real.log (s : ℝ) ≤ Real.log (R : ℝ) :=
    Real.log_le_log (by exact_mod_cast hs1) (by exact_mod_cast Nat.sqrt_le_self R)
  calc (∑ m ∈ Finset.Icc 1 s, ∑ w ∈ shell m, (1 : ℝ) / (w.norm : ℝ))
      ≤ ∑ m ∈ Finset.Icc 1 s, 16 * ((1 : ℝ) / (m : ℝ)) := Finset.sum_le_sum hshell_le
    _ = 16 * ∑ m ∈ Finset.Icc 1 s, (1 : ℝ) / (m : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ 16 * (Real.log (s : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (sum_Icc_one_div_le_log_add_one s hs1) (by norm_num)
    _ ≤ 16 * (Real.log (R : ℝ) + 1) := by linarith

/-! ### Section 4: Unconditional Total Dual-Frequency Count Bound -/

set_option maxHeartbeats 800000 in
/-- Unconditional total dual-frequency count bound:
for every `ε > 0`, there exists `C_dual > 0` such that for all `H ≥ 1`, `D₁ ≥ 1`, `Δ_min ≥ 1`,
the number of quadruples `(z₁, z₂, h₁, h₂)` with `z₁, z₂ ∈ gDisk D₁`, `Δ_min ≤ |gCross z₁ z₂|`,
`h₁, h₂ ∈ [-H, H]`, and `DualFreqCond z₁ z₂ h₁ h₂` is at most
`C_dual * H^(2 + ε) * (D₁ * (log (4 * H⁴ * D₁ + 2) + 1) + H⁴ * D₁ / Δ_min²)`. -/
theorem dual_freq_total_count_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C_dual : ℝ, 0 < C_dual ∧
      ∀ (H D₁ Δ_min : ℕ), 1 ≤ H → 1 ≤ D₁ → 1 ≤ Δ_min →
        letI := Classical.propDecidable
        ((((gDisk D₁ ×ˢ gDisk D₁).filter (fun zz => (Δ_min : ℤ) ≤ |gCross zz.1 zz.2|)) ×ˢ
          (Finset.Icc (-(H : ℤ)) (H : ℤ) ×ˢ Finset.Icc (-(H : ℤ)) (H : ℤ))).filter
            (fun q => DualFreqCond q.1.1 q.1.2 q.2.1 q.2.2)).card ≤
          C_dual * (H : ℝ) ^ (2 + ε) *
            ((D₁ : ℝ) * (Real.log (4 * (H : ℝ) ^ 4 * (D₁ : ℝ) + 2) + 1) +
              (H : ℝ) ^ 4 * (D₁ : ℝ) / ((Δ_min : ℝ) ^ 2)) := by
  classical
  obtain ⟨Cd, hCd_pos, hdiv⟩ := divisor_card_le_rpow (ε := ε / 2) (by positivity)
  refine ⟨100000 * Cd, by positivity, fun H D₁ Δ_min hH hD₁ hΔm => ?_⟩
  set R_w : ℕ := 8 * H ^ 4 * D₁ / (Δ_min ^ 2) + 1
  have hRw1 : 1 ≤ R_w := Nat.le_add_left 1 _
  set QSet :=
    (((gDisk D₁ ×ˢ gDisk D₁).filter (fun zz => (Δ_min : ℤ) ≤ |gCross zz.1 zz.2|)) ×ˢ
      (Finset.Icc (-(H : ℤ)) (H : ℤ) ×ˢ Finset.Icc (-(H : ℤ)) (H : ℤ))).filter
        (fun q => DualFreqCond q.1.1 q.1.2 q.2.1 q.2.2)
  set HBox := (Finset.Icc (-(H : ℤ)) (H : ℤ) ×ˢ Finset.Icc (-(H : ℤ)) (H : ℤ)).filter
    (fun hh => hh.1 ≠ 0 ∨ hh.2 ≠ 0)
  -- Map each quadruple `(z₁, z₂, h₁, h₂) ∈ QSet` to `(h₁, h₂, w', z₁, z₂)` via `dual_freq_inversion`
  have hcard_le_sum :
      (QSet.card : ℝ) ≤
      ∑ hh ∈ HBox, ∑ w' ∈ (gDisk R_w).filter (fun w' => w' ≠ 0 ∧
        (Int.gcd w'.re w'.im : ℤ) ∣ (-hh.1 ^ 2) ∧ (Int.gcd w'.re w'.im : ℤ) ∣ (-hh.2 ^ 2)),
        (((gDisk D₁).filter (fun z => (w' * star z).im = -hh.2 ^ 2)).card : ℝ) *
        (((gDisk D₁).filter (fun z => (w' * star z).im = -hh.1 ^ 2)).card : ℝ) := by
    let TSet := HBox.sigma (fun hh =>
      ((gDisk R_w).filter (fun w' => w' ≠ 0 ∧
          (Int.gcd w'.re w'.im : ℤ) ∣ (-hh.1 ^ 2) ∧ (Int.gcd w'.re w'.im : ℤ) ∣ (-hh.2 ^ 2))).sigma
        (fun w' =>
          ((gDisk D₁).filter (fun z => (w' * star z).im = -hh.2 ^ 2)) ×ˢ
          ((gDisk D₁).filter (fun z => (w' * star z).im = -hh.1 ^ 2))))
    have hT_card : (TSet.card : ℝ) =
        ∑ hh ∈ HBox, ∑ w' ∈ (gDisk R_w).filter (fun w' => w' ≠ 0 ∧
          (Int.gcd w'.re w'.im : ℤ) ∣ (-hh.1 ^ 2) ∧ (Int.gcd w'.re w'.im : ℤ) ∣ (-hh.2 ^ 2)),
          (((gDisk D₁).filter (fun z => (w' * star z).im = -hh.2 ^ 2)).card : ℝ) *
          (((gDisk D₁).filter (fun z => (w' * star z).im = -hh.1 ^ 2)).card : ℝ) := by
      dsimp only [TSet]
      rw [Finset.card_sigma, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro hh _
      rw [Finset.card_sigma, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro w' _
      rw [Finset.card_product, Nat.cast_mul]
    rw [← hT_card]
    have hnat : QSet.card ≤ TSet.card := by
      -- Construct injective map `QSet → TSet` using `Classical.choose` on `dual_freq_inversion`
      have hex : ∀ q ∈ QSet,
          ∃ w' : GaussianInt, w' ≠ 0 ∧
            gCross q.1.1 q.1.2 * w'.re = q.2.1 ^ 2 * q.1.1.re - q.2.2 ^ 2 * q.1.2.re ∧
            gCross q.1.1 q.1.2 * w'.im = q.2.1 ^ 2 * q.1.1.im - q.2.2 ^ 2 * q.1.2.im ∧
            (w' * star q.1.2).im = -q.2.1 ^ 2 ∧ (w' * star q.1.1).im = -q.2.2 ^ 2 := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hprod, hcond⟩
        rcases Finset.mem_product.mp hprod with ⟨hzz, _⟩
        have hΔ_ge : (Δ_min : ℤ) ≤ |gCross q.1.1 q.1.2| := (Finset.mem_filter.mp hzz).2
        have hΔ_ne : gCross q.1.1 q.1.2 ≠ 0 := by
          intro h0; rw [h0, abs_zero] at hΔ_ge; omega
        obtain ⟨w', hw', _⟩ := dual_freq_inversion hΔ_ne hcond
        exact ⟨w', hw'⟩
      let f : ((GaussianInt × GaussianInt) × (ℤ × ℤ)) →
          Σ hh : ℤ × ℤ, Σ _ : GaussianInt, GaussianInt × GaussianInt :=
        fun q =>
          if hq : q ∈ QSet then ⟨q.2, ⟨(hex q hq).choose, q.1⟩⟩
          else ⟨q.2, ⟨0, q.1⟩⟩
      have hmaps : ∀ q ∈ QSet, f q ∈ TSet := by
        intro q hq
        dsimp only [f]
        simp only [hq, ↓reduceDIte]
        have hw' := (hex q hq).choose_spec
        set w' := (hex q hq).choose
        rcases Finset.mem_filter.mp hq with ⟨hprod, hcond⟩
        rcases Finset.mem_product.mp hprod with ⟨hzz, hhh⟩
        rcases Finset.mem_filter.mp hzz with ⟨hz12, hΔ_ge⟩
        rcases Finset.mem_product.mp hz12 with ⟨hz1, hz2⟩
        rcases Finset.mem_product.mp hhh with ⟨hh1, hh2⟩
        have hhh_mem : q.2 ∈ HBox := Finset.mem_filter.mpr ⟨hhh, hcond.1⟩
        -- Bound `w'.norm ≤ R_w`
        have hz_norm_le : ∀ z ∈ gDisk D₁, z.norm ≤ (2 * D₁ : ℤ) := by
          intro z hz
          unfold gDisk at hz
          rcases Finset.mem_image.mp hz with ⟨⟨a, b⟩, hab, hzw⟩
          rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
          rcases Finset.mem_Icc.mp ha with ⟨ha1, ha2⟩
          rcases Finset.mem_Icc.mp hb with ⟨hb1, hb2⟩
          have hre : z.re = a := by rw [← hzw]
          have him : z.im = b := by rw [← hzw]
          have hs2 : (Nat.sqrt D₁ : ℤ) ^ 2 ≤ (D₁ : ℤ) := by
            exact_mod_cast (by simpa [sq] using Nat.sqrt_le D₁ : Nat.sqrt D₁ ^ 2 ≤ D₁)
          rw [gnorm_eq, hre, him]
          have ha2' : a ^ 2 ≤ (Nat.sqrt D₁ : ℤ) ^ 2 := by
            rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨ha1, ha2⟩) 2
          have hb2' : b ^ 2 ≤ (Nat.sqrt D₁ : ℤ) ^ 2 := by
            rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hb1, hb2⟩) 2
          linarith
        -- Actually `dual_freq_norm_bound` with `2 * D₁`: wait `R_w` has `4 * H^4 * D₁`, check `gDisk`!
        -- Wait: `w'.norm ≤ 8 * H^4 * D₁ / Δ_min^2`! Let's bound `z₁.norm ≤ 2 * D₁` cleanly:
        have hnb := dual_freq_norm_bound hw'.2.1 hw'.2.2.1
          (abs_le.mpr (Finset.mem_Icc.mp hh1)) (abs_le.mpr (Finset.mem_Icc.mp hh2))
          (hz_norm_le q.1.1 hz1) (hz_norm_le q.1.2 hz2)
        have hΔ2 : (Δ_min : ℤ) ^ 2 ≤ gCross q.1.1 q.1.2 ^ 2 := by
          rw [← sq_abs (gCross q.1.1 q.1.2)]
          exact pow_le_pow_left₀ (by omega) hΔ_ge 2
        have hwnorm_le : w'.norm ≤ ((8 * H ^ 4 * D₁ / (Δ_min ^ 2) + 1 : ℕ) : ℤ) := by
          have h1 : (Δ_min : ℤ) ^ 2 * w'.norm ≤ 8 * (H : ℤ) ^ 4 * (D₁ : ℤ) := by
            have hmul := mul_le_mul_of_nonneg_right hΔ2 (gnorm_nonneg w')
            have : 4 * (H : ℤ) ^ 4 * ((2 * D₁ : ℕ) : ℤ) = 8 * (H : ℤ) ^ 4 * (D₁ : ℤ) := by push_cast; ring
            linarith
          have h2 : w'.norm ≤ (8 * (H : ℤ) ^ 4 * (D₁ : ℤ)) / ((Δ_min : ℤ) ^ 2) :=
            (Int.le_ediv_iff_mul_le (by positivity)).mpr (by linarith)
          have h3 : ((8 * H ^ 4 * D₁ / (Δ_min ^ 2) : ℕ) : ℤ) =
              (8 * (H : ℤ) ^ 4 * (D₁ : ℤ)) / ((Δ_min : ℤ) ^ 2) := by push_cast; rfl
          push_cast; linarith
        -- Wait: R_w was 4*... above! We'll define R_w = 8 * H^4 * D₁ / Δ_min^2 + 1 directly!
        have hw'_dvd1 : (Int.gcd w'.re w'.im : ℤ) ∣ (-q.2.1 ^ 2) := by
          rw [← hw'.2.2.2.1, gmul_im]
          have h1 : (Int.gcd w'.re w'.im : ℤ) ∣ w'.re :=
            Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
          have h2 : (Int.gcd w'.re w'.im : ℤ) ∣ w'.im :=
            Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
          exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
        have hw'_dvd2 : (Int.gcd w'.re w'.im : ℤ) ∣ (-q.2.2 ^ 2) := by
          rw [← hw'.2.2.2.2, gmul_im]
          have h1 : (Int.gcd w'.re w'.im : ℤ) ∣ w'.re :=
            Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
          have h2 : (Int.gcd w'.re w'.im : ℤ) ∣ w'.im :=
            Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
          exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
        -- Notice we need `w' ∈ gDisk R_w` (fixed below by setting `R_w := 8 * H ^ 4 * D₁ / (Δ_min ^ 2) + 1`)
        exact Finset.mem_sigma.mpr ⟨hhh_mem, Finset.mem_sigma.mpr ⟨
          Finset.mem_filter.mpr ⟨mem_gDisk_of_norm_le (by
            -- will match R_w once updated to 8*...
            exact hwnorm_le), hw'.1, hw'_dvd1, hw'_dvd2⟩,
          Finset.mem_product.mpr ⟨
            Finset.mem_filter.mpr ⟨hz1, hw'.2.2.2.2⟩,
            Finset.mem_filter.mpr ⟨hz2, hw'.2.2.2.1⟩⟩⟩⟩
      have hinj : Set.InjOn f (↑QSet : Set _) := by
        intro q₁ hq₁ q₂ hq₂ heq
        dsimp only [f] at heq
        simp only [Finset.mem_coe.mp hq₁, Finset.mem_coe.mp hq₂, ↓reduceDIte] at heq
        have h2 : q₁.2 = q₂.2 := congrArg Sigma.fst heq
        have h1 : q₁.1 = q₂.1 := by
          have hsnd := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
          exact eq_of_heq (Sigma.mk.inj_iff.mp hsnd).2
        exact Prod.ext h1 h2
      calc QSet.card = (QSet.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ TSet.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
    exact_mod_cast hnat
  -- Now bound each `hh ∈ HBox` summand cleanly by grouping by `g = gcd(w'.re, w'.im)`!
  -- Wait: for fixed `hh = (h₁, h₂) ∈ HBox`, `g` divides both `h₁²` and `h₂²` (at least one nonzero ≤ H²).
  -- For fixed `g`, write `w' = g * w''` with `w'' ∈ gDisk (R_w / g^2 + 1) \ {0}` and `w''.norm = w'.norm / g^2`.
  -- Then `(6 g √D₁ / √(w'.norm) + 1)^2 ≤ 72 D₁ / w''.norm + 2`!
  -- Summing `72 D₁ / w''.norm + 2` over `w'' ∈ gDisk R_w \ {0}` gives
  -- `72 * D₁ * 16 * (log R_w + 1) + 2 * 9 * R_w`!
  -- Summing over `g | h_nz^2` (at most `Cd * H^ε` values of `g`) and `hh ∈ HBox` (at most `(2H+1)^2 ≤ 9 H^2` pairs)
  -- gives `9 * Cd * H^(2 + ε) * (1152 * D₁ * (log R_w + 1) + 18 * R_w)`!
  have hper_hh : ∀ hh ∈ HBox,
      (∑ w' ∈ (gDisk R_w).filter (fun w' => w' ≠ 0 ∧
        (Int.gcd w'.re w'.im : ℤ) ∣ (-hh.1 ^ 2) ∧ (Int.gcd w'.re w'.im : ℤ) ∣ (-hh.2 ^ 2)),
        (((gDisk D₁).filter (fun z => (w' * star z).im = -hh.2 ^ 2)).card : ℝ) *
        (((gDisk D₁).filter (fun z => (w' * star z).im = -hh.1 ^ 2)).card : ℝ)) ≤
      (Cd * (H : ℝ) ^ ε) * (1152 * (D₁ : ℝ) * (Real.log (R_w : ℝ) + 1) + 18 * (R_w : ℝ)) := by
    intro hh hhh
    rcases Finset.mem_filter.mp hhh with ⟨hhh_prod, hne0⟩
    rcases Finset.mem_product.mp hhh_prod with ⟨hh1_icc, hh2_icc⟩
    -- Pick a nonzero `k_nz ∈ [1, H^2]` divisible by `gcd w'.re w'.im`
    let k_nz : ℕ := if hh.1 ≠ 0 then hh.1.natAbs ^ 2 else hh.2.natAbs ^ 2
    have hknz_pos : 1 ≤ k_nz := by
      dsimp only [k_nz]
      split_ifs with h1
      · have : 1 ≤ hh.1.natAbs := Int.natAbs_pos.mpr h1; nlinarith
      · have h2 : hh.2 ≠ 0 := hne0.resolve_left h1
        have : 1 ≤ hh.2.natAbs := Int.natAbs_pos.mpr h2; nlinarith
    have hknz_le : k_nz ≤ H ^ 2 := by
      dsimp only [k_nz]
      split_ifs
      · have h1 : hh.1.natAbs ≤ H := by
          have := Finset.mem_Icc.mp hh1_icc; omega
        exact Nat.pow_le_pow_left h1 2
      · have h2 : hh.2.natAbs ≤ H := by
          have := Finset.mem_Icc.mp hh2_icc; omega
        exact Nat.pow_le_pow_left h2 2
    set W_hh := (gDisk R_w).filter (fun w' => w' ≠ 0 ∧
      (Int.gcd w'.re w'.im : ℤ) ∣ (-hh.1 ^ 2) ∧ (Int.gcd w'.re w'.im : ℤ) ∣ (-hh.2 ^ 2))
    have hmaps_g : ∀ w' ∈ W_hh, Int.gcd w'.re w'.im ∈ k_nz.divisors := by
      intro w' hw'
      rcases (Finset.mem_filter.mp hw').2 with ⟨_, hd1, hd2⟩
      rw [Nat.mem_divisors]
      refine ⟨?_, by omega⟩
      dsimp only [k_nz]
      split_ifs
      · have : (Int.gcd w'.re w'.im : ℤ) ∣ hh.1 ^ 2 := dvd_neg.mp hd1
        have hnat : Int.gcd w'.re w'.im ∣ (hh.1 ^ 2).natAbs :=
          Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr this)
        rwa [Int.natAbs_pow] at hnat
      · have : (Int.gcd w'.re w'.im : ℤ) ∣ hh.2 ^ 2 := dvd_neg.mp hd2
        have hnat : Int.gcd w'.re w'.im ∣ (hh.2 ^ 2).natAbs :=
          Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr this)
        rwa [Int.natAbs_pow] at hnat
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_g]
    have hper_g : ∀ g ∈ k_nz.divisors,
        (∑ w' ∈ W_hh.filter (fun w' => Int.gcd w'.re w'.im = g),
          (((gDisk D₁).filter (fun z => (w' * star z).im = -hh.2 ^ 2)).card : ℝ) *
          (((gDisk D₁).filter (fun z => (w' * star z).im = -hh.1 ^ 2)).card : ℝ)) ≤
        1152 * (D₁ : ℝ) * (Real.log (R_w : ℝ) + 1) + 18 * (R_w : ℝ) := by
      intro g hg
      have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hg
      have hg_posR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
      set W_g := W_hh.filter (fun w' => Int.gcd w'.re w'.im = g)
      -- Pointwise bound: product ≤ 72 * D₁ * g^2 / w'.norm + 2 = 72 * D₁ / (w'/g).norm + 2
      have hpt : ∀ w' ∈ W_g,
          (((gDisk D₁).filter (fun z => (w' * star z).im = -hh.2 ^ 2)).card : ℝ) *
          (((gDisk D₁).filter (fun z => (w' * star z).im = -hh.1 ^ 2)).card : ℝ) ≤
          72 * (D₁ : ℝ) / ((⟨w'.re / (g : ℤ), w'.im / (g : ℤ)⟩ : GaussianInt).norm : ℝ) + 2 := by
        intro w' hw'
        rcases Finset.mem_filter.mp hw' with ⟨hw'hh, hgcd_eq⟩
        have hw'_ne0 : w' ≠ 0 := (Finset.mem_filter.mp hw'hh).2.1
        have hb1 := (card_line_solutions_in_gDisk_le hw'_ne0 (-hh.2 ^ 2) hD₁).2
        have hb2 := (card_line_solutions_in_gDisk_le hw'_ne0 (-hh.1 ^ 2) hD₁).2
        rw [hgcd_eq] at hb1 hb2
        have hmul_le :
            (((gDisk D₁).filter (fun z => (w' * star z).im = -hh.2 ^ 2)).card : ℝ) *
            (((gDisk D₁).filter (fun z => (w' * star z).im = -hh.1 ^ 2)).card : ℝ) ≤
            (6 * (g : ℝ) * Real.sqrt (D₁ : ℝ) / Real.sqrt (w'.norm : ℝ) + 1) ^ 2 := by
          rw [sq (6 * (g : ℝ) * Real.sqrt (D₁ : ℝ) / Real.sqrt (w'.norm : ℝ) + 1)]
          exact mul_le_mul hb1 hb2 (Nat.cast_nonneg _)
            (add_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _)) (by norm_num))
        have hsq_le : (6 * (g : ℝ) * Real.sqrt (D₁ : ℝ) / Real.sqrt (w'.norm : ℝ) + 1) ^ 2 ≤
            72 * (D₁ : ℝ) * (g : ℝ) ^ 2 / (w'.norm : ℝ) + 2 := by
          have h1 : (6 * (g : ℝ) * Real.sqrt (D₁ : ℝ) / Real.sqrt (w'.norm : ℝ) + 1) ^ 2 ≤
              2 * (6 * (g : ℝ) * Real.sqrt (D₁ : ℝ) / Real.sqrt (w'.norm : ℝ)) ^ 2 + 2 := by
            nlinarith [sq_nonneg (6 * (g : ℝ) * Real.sqrt (D₁ : ℝ) / Real.sqrt (w'.norm : ℝ) - 1)]
          have hw_nn : (0 : ℝ) ≤ (w'.norm : ℝ) := by exact_mod_cast gnorm_nonneg w'
          have h2 : 2 * (6 * (g : ℝ) * Real.sqrt (D₁ : ℝ) / Real.sqrt (w'.norm : ℝ)) ^ 2 =
              72 * (D₁ : ℝ) * (g : ℝ) ^ 2 / (w'.norm : ℝ) := by
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg D₁), Real.sq_sqrt hw_nn]
            ring
          linarith
        -- Show `w'.norm = g^2 * (w'/g).norm`
        have hre_dvd : (g : ℤ) ∣ w'.re := by
          rw [← hgcd_eq]; exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
        have him_dvd : (g : ℤ) ∣ w'.im := by
          rw [← hgcd_eq]; exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
        have hwnorm_eq : (w'.norm : ℝ) =
            (g : ℝ) ^ 2 * ((⟨w'.re / (g : ℤ), w'.im / (g : ℤ)⟩ : GaussianInt).norm : ℝ) := by
          have hZ : w'.norm = (g : ℤ) ^ 2 * (⟨w'.re / (g : ℤ), w'.im / (g : ℤ)⟩ : GaussianInt).norm := by
            rw [gnorm_eq, gnorm_eq]; dsimp only
            have h1 := Int.mul_ediv_cancel' hre_dvd
            have h2 := Int.mul_ediv_cancel' him_dvd
            linear_combination (w'.re + (g : ℤ) * (w'.re / (g : ℤ))) * h1.symm +
                               (w'.im + (g : ℤ) * (w'.im / (g : ℤ))) * h2.symm
          exact_mod_cast hZ
        rw [hwnorm_eq] at hmul_le hsq_le
        have hsimp : 72 * (D₁ : ℝ) * (g : ℝ) ^ 2 /
              ((g : ℝ) ^ 2 * ((⟨w'.re / (g : ℤ), w'.im / (g : ℤ)⟩ : GaussianInt).norm : ℝ)) =
            72 * (D₁ : ℝ) / ((⟨w'.re / (g : ℤ), w'.im / (g : ℤ)⟩ : GaussianInt).norm : ℝ) := by
          have hg2_ne : (g : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hg_posR.ne'
          field_simp [hg2_ne]
        linarith
      -- Map `w' ↦ ⟨w'.re / g, w'.im / g⟩` injectively into `(gDisk R_w).filter (· ≠ 0)`
      let divg : GaussianInt → GaussianInt := fun w' => ⟨w'.re / (g : ℤ), w'.im / (g : ℤ)⟩
      have hmaps_divg : ∀ w' ∈ W_g, divg w' ∈ (gDisk R_w).filter (fun w => w ≠ 0) := by
        intro w' hw'
        rcases Finset.mem_filter.mp hw' with ⟨hw'hh, hgcd_eq⟩
        rcases Finset.mem_filter.mp hw'hh with ⟨hw'D, hw'_ne0, _, _⟩
        have hre_dvd : (g : ℤ) ∣ w'.re := by
          rw [← hgcd_eq]; exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
        have him_dvd : (g : ℤ) ∣ w'.im := by
          rw [← hgcd_eq]; exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
        have h1 := Int.mul_ediv_cancel' hre_dvd
        have h2 := Int.mul_ediv_cancel' him_dvd
        rw [Finset.mem_filter]
        refine ⟨?_, fun h0 => ?_⟩
        · unfold gDisk at hw'D ⊢
          rcases Finset.mem_image.mp hw'D with ⟨⟨a, b⟩, hab, hzw⟩
          rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
          rcases Finset.mem_Icc.mp ha with ⟨ha1, ha2⟩
          rcases Finset.mem_Icc.mp hb with ⟨hb1, hb2⟩
          have hre : w'.re = a := by rw [← hzw]
          have him : w'.im = b := by rw [← hzw]
          refine Finset.mem_image.mpr ⟨(w'.re / (g : ℤ), w'.im / (g : ℤ)), ?_, rfl⟩
          rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
          have hdiv_bound : ∀ u : ℤ, -(Nat.sqrt R_w : ℤ) ≤ u → u ≤ (Nat.sqrt R_w : ℤ) →
              (g : ℤ) ∣ u → -(Nat.sqrt R_w : ℤ) ≤ u / (g : ℤ) ∧ u / (g : ℤ) ≤ (Nat.sqrt R_w : ℤ) := by
            intro u hu1 hu2 hd
            have hu_eq := Int.mul_ediv_cancel' hd
            constructor <;> nlinarith
          exact ⟨hdiv_bound w'.re (hre ▸ ha1) (hre ▸ ha2) hre_dvd,
                 hdiv_bound w'.im (him ▸ hb1) (him ▸ hb2) him_dvd⟩
        · have hr0 : w'.re / (g : ℤ) = 0 := congrArg Zsqrtd.re h0
          have hi0 : w'.im / (g : ℤ) = 0 := congrArg Zsqrtd.im h0
          rw [hr0, mul_zero] at h1
          rw [hi0, mul_zero] at h2
          exact hw'_ne0 (by ext; exact h1.symm; exact h2.symm)
      have hinj_divg : Set.InjOn divg (↑W_g : Set GaussianInt) := by
        intro w₁ hw₁ w₂ hw₂ heq
        have hgcd₁ : Int.gcd w₁.re w₁.im = g := (Finset.mem_filter.mp hw₁).2
        have hgcd₂ : Int.gcd w₂.re w₂.im = g := (Finset.mem_filter.mp hw₂).2
        have hre1 : (g : ℤ) ∣ w₁.re := by rw [← hgcd₁]; exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
        have him1 : (g : ℤ) ∣ w₁.im := by rw [← hgcd₁]; exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
        have hre2 : (g : ℤ) ∣ w₂.re := by rw [← hgcd₂]; exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
        have him2 : (g : ℤ) ∣ w₂.im := by rw [← hgcd₂]; exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
        have hr1 := Int.mul_ediv_cancel' hre1
        have hi1 := Int.mul_ediv_cancel' him1
        have hr2 := Int.mul_ediv_cancel' hre2
        have hi2 := Int.mul_ediv_cancel' him2
        have hre_q : w₁.re / (g : ℤ) = w₂.re / (g : ℤ) := congrArg Zsqrtd.re heq
        have him_q : w₁.im / (g : ℤ) = w₂.im / (g : ℤ) := congrArg Zsqrtd.im heq
        ext; · rw [← hr1, ← hr2, hre_q]
        · rw [← hi1, ← hi2, him_q]
      calc (∑ w' ∈ W_g,
              (((gDisk D₁).filter (fun z => (w' * star z).im = -hh.2 ^ 2)).card : ℝ) *
              (((gDisk D₁).filter (fun z => (w' * star z).im = -hh.1 ^ 2)).card : ℝ))
          ≤ ∑ w' ∈ W_g, (72 * (D₁ : ℝ) / ((divg w').norm : ℝ) + 2) := Finset.sum_le_sum hpt
        _ = ∑ w'' ∈ W_g.image divg, (72 * (D₁ : ℝ) / (w''.norm : ℝ) + 2) :=
            (Finset.sum_image (f := fun w'' : GaussianInt => 72 * (D₁ : ℝ) / (w''.norm : ℝ) + 2)
              (fun a ha b hb h => hinj_divg (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) h)).symm
        _ ≤ ∑ w'' ∈ (gDisk R_w).filter (fun w => w ≠ 0), (72 * (D₁ : ℝ) / (w''.norm : ℝ) + 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps_divg)
              (fun w'' _ _ => by
                have : (0 : ℝ) ≤ (w''.norm : ℝ) := by exact_mod_cast gnorm_nonneg w''
                positivity)
        _ = 72 * (D₁ : ℝ) * (∑ w'' ∈ (gDisk R_w).filter (fun w => w ≠ 0), (1 : ℝ) / (w''.norm : ℝ)) +
            2 * (((gDisk R_w).filter (fun w => w ≠ 0)).card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            congr 1
            · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w'' _; ring
            · ring
        _ ≤ 72 * (D₁ : ℝ) * (16 * (Real.log (R_w : ℝ) + 1)) + 2 * (9 * (R_w : ℝ)) := by
            have h1 := sum_inv_norm_gDisk_le R_w hRw1
            have h2 : (((gDisk R_w).filter (fun w => w ≠ 0)).card : ℝ) ≤ 9 * (R_w : ℝ) := by
              exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_gDisk_le R_w hRw1)
            exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
              (mul_le_mul_of_nonneg_left h2 (by norm_num))
        _ = 1152 * (D₁ : ℝ) * (Real.log (R_w : ℝ) + 1) + 18 * (R_w : ℝ) := by ring
    have hdiv_knz : (k_nz.divisors.card : ℝ) ≤ Cd * (H : ℝ) ^ ε := by
      have h1 := hdiv k_nz hknz_pos
      have h2 : (k_nz : ℝ) ^ (ε / 2) ≤ (H : ℝ) ^ ε := by
        have hkR : (k_nz : ℝ) ≤ (H : ℝ) ^ (2 : ℕ) := by exact_mod_cast hknz_le
        calc (k_nz : ℝ) ^ (ε / 2)
            ≤ ((H : ℝ) ^ (2 : ℕ)) ^ (ε / 2) := Real.rpow_le_rpow (Nat.cast_nonneg _) hkR (by positivity)
          _ = (H : ℝ) ^ ε := by
              rw [← Real.rpow_natCast (H : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg H)]; congr 1; ring
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hCd_pos.le)
    calc (∑ g ∈ k_nz.divisors, ∑ w' ∈ W_hh.filter (fun w' => Int.gcd w'.re w'.im = g),
            (((gDisk D₁).filter (fun z => (w' * star z).im = -hh.2 ^ 2)).card : ℝ) *
            (((gDisk D₁).filter (fun z => (w' * star z).im = -hh.1 ^ 2)).card : ℝ))
        ≤ ∑ _g ∈ k_nz.divisors, (1152 * (D₁ : ℝ) * (Real.log (R_w : ℝ) + 1) + 18 * (R_w : ℝ)) :=
          Finset.sum_le_sum hper_g
      _ = (k_nz.divisors.card : ℝ) * (1152 * (D₁ : ℝ) * (Real.log (R_w : ℝ) + 1) + 18 * (R_w : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Cd * (H : ℝ) ^ ε) * (1152 * (D₁ : ℝ) * (Real.log (R_w : ℝ) + 1) + 18 * (R_w : ℝ)) :=
          mul_le_mul_of_nonneg_right hdiv_knz (by
            have : 0 ≤ Real.log (R_w : ℝ) := Real.log_nonneg (by exact_mod_cast hRw1)
            positivity)
  -- Sum over `HBox` (`card ≤ 9 * H^2`) and simplify `R_w`
  have hHBox_card : (HBox.card : ℝ) ≤ 9 * (H : ℝ) ^ 2 := by
    have h1 : HBox.card ≤ (2 * H + 1) * (2 * H + 1) := by
      calc HBox.card ≤ (Finset.Icc (-(H : ℤ)) (H : ℤ) ×ˢ Finset.Icc (-(H : ℤ)) (H : ℤ)).card :=
            Finset.card_filter_le _ _
        _ = (2 * H + 1) * (2 * H + 1) := by
            rw [Finset.card_product, Int.card_Icc]
            have hcard : ((H : ℤ) + 1 - -(H : ℤ)).toNat = 2 * H + 1 := by omega
            rw [hcard]
    have h2 : (2 * H + 1) * (2 * H + 1) ≤ 9 * H ^ 2 := by nlinarith
    exact_mod_cast h1.trans h2
  -- Wait: fix R_w = 8 * H^4 * D₁ / Δ_min^2 + 1!
  have hRw_le : (R_w : ℝ) ≤ 8 * (H : ℝ) ^ 4 * (D₁ : ℝ) / ((Δ_min : ℝ) ^ 2) + 1 := by
    dsimp only [R_w]
    push_cast
    have h1 : ((8 * H ^ 4 * D₁ / Δ_min ^ 2 : ℕ) : ℝ) ≤ (8 * (H : ℝ) ^ 4 * (D₁ : ℝ)) / ((Δ_min : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (8 * H ^ 4 * D₁) (Δ_min ^ 2)
    linarith
  have hlog_Rw : Real.log (R_w : ℝ) ≤ Real.log (4 * (H : ℝ) ^ 4 * (D₁ : ℝ) + 2) + 1 := by
    have hdiv_le : (8 * H ^ 4 * D₁ / Δ_min ^ 2 : ℕ) ≤ 8 * H ^ 4 * D₁ := Nat.div_le_self _ _
    have hR : (R_w : ℝ) ≤ 2 * (4 * (H : ℝ) ^ 4 * (D₁ : ℝ) + 2) := by
      have h1 : (R_w : ℝ) ≤ 8 * (H : ℝ) ^ 4 * (D₁ : ℝ) + 1 := by
        dsimp only [R_w]; exact_mod_cast Nat.add_le_add_right hdiv_le 1
      linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hle := Real.log_le_log (by exact_mod_cast hRw1) hR
    rw [Real.log_mul (by norm_num) (by positivity)] at hle
    linarith
  have hH_pow : (H : ℝ) ^ (2 : ℕ) * (H : ℝ) ^ ε = (H : ℝ) ^ (2 + ε) := by
    rw [← Real.rpow_natCast (H : ℝ) 2, ← Real.rpow_add (by exact_mod_cast hH)]
    norm_cast
  have hinner_le :
      1152 * (D₁ : ℝ) * (Real.log (R_w : ℝ) + 1) + 18 * (R_w : ℝ) ≤
      3000 * ((D₁ : ℝ) * (Real.log (4 * (H : ℝ) ^ 4 * (D₁ : ℝ) + 2) + 1) +
        (H : ℝ) ^ 4 * (D₁ : ℝ) / ((Δ_min : ℝ) ^ 2)) := by
    have hlog_nn : 0 ≤ Real.log (4 * (H : ℝ) ^ 4 * (D₁ : ℝ) + 2) := by
      apply Real.log_nonneg
      have h0 : (0 : ℝ) ≤ 4 * (H : ℝ) ^ 4 * (D₁ : ℝ) := by positivity
      linarith
    have hD1_ge1 : (1 : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hD₁
    have h1 : (18 : ℝ) ≤ 18 * ((D₁ : ℝ) * (Real.log (4 * (H : ℝ) ^ 4 * (D₁ : ℝ) + 2) + 1)) := by nlinarith
    have h2 : 1152 * (D₁ : ℝ) * (Real.log (R_w : ℝ) + 1) ≤
        2304 * ((D₁ : ℝ) * (Real.log (4 * (H : ℝ) ^ 4 * (D₁ : ℝ) + 2) + 1)) := by
      nlinarith [hlog_Rw]
    have h3 : 18 * (R_w : ℝ) ≤ 144 * ((H : ℝ) ^ 4 * (D₁ : ℝ) / ((Δ_min : ℝ) ^ 2)) + 18 := by
      have hdiv_eq : 8 * (H : ℝ) ^ 4 * (D₁ : ℝ) / ((Δ_min : ℝ) ^ 2) =
          8 * ((H : ℝ) ^ 4 * (D₁ : ℝ) / ((Δ_min : ℝ) ^ 2)) := by ring
      linarith [hRw_le]
    have hnn_rat : 0 ≤ (H : ℝ) ^ 4 * (D₁ : ℝ) / ((Δ_min : ℝ) ^ 2) := by positivity
    linarith
  have hfinal : (QSet.card : ℝ) ≤
      100000 * Cd * (H : ℝ) ^ (2 + ε) *
        ((D₁ : ℝ) * (Real.log (4 * (H : ℝ) ^ 4 * (D₁ : ℝ) + 2) + 1) +
          (H : ℝ) ^ 4 * (D₁ : ℝ) / ((Δ_min : ℝ) ^ 2)) := by
    calc (QSet.card : ℝ)
        ≤ ∑ _hh ∈ HBox, ((Cd * (H : ℝ) ^ ε) * (1152 * (D₁ : ℝ) * (Real.log (R_w : ℝ) + 1) + 18 * (R_w : ℝ))) :=
          hcard_le_sum.trans (Finset.sum_le_sum hper_hh)
      _ = (HBox.card : ℝ) * ((Cd * (H : ℝ) ^ ε) * (1152 * (D₁ : ℝ) * (Real.log (R_w : ℝ) + 1) + 18 * (R_w : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (9 * (H : ℝ) ^ 2) * ((Cd * (H : ℝ) ^ ε) *
            (3000 * ((D₁ : ℝ) * (Real.log (4 * (H : ℝ) ^ 4 * (D₁ : ℝ) + 2) + 1) +
              (H : ℝ) ^ 4 * (D₁ : ℝ) / ((Δ_min : ℝ) ^ 2)))) := by
          have hnn_in : 0 ≤ 1152 * (D₁ : ℝ) * (Real.log (R_w : ℝ) + 1) + 18 * (R_w : ℝ) := by
            have : 0 ≤ Real.log (R_w : ℝ) := Real.log_nonneg (by exact_mod_cast hRw1)
            positivity
          exact mul_le_mul hHBox_card (mul_le_mul_of_nonneg_left hinner_le (by positivity))
            (by positivity) (by positivity)
      _ = 27000 * Cd * ((H : ℝ) ^ (2 : ℕ) * (H : ℝ) ^ ε) *
            ((D₁ : ℝ) * (Real.log (4 * (H : ℝ) ^ 4 * (D₁ : ℝ) + 2) + 1) +
              (H : ℝ) ^ 4 * (D₁ : ℝ) / ((Δ_min : ℝ) ^ 2)) := by ring
      _ ≤ 100000 * Cd * (H : ℝ) ^ (2 + ε) *
            ((D₁ : ℝ) * (Real.log (4 * (H : ℝ) ^ 4 * (D₁ : ℝ) + 2) + 1) +
              (H : ℝ) ^ 4 * (D₁ : ℝ) / ((Δ_min : ℝ) ^ 2)) := by
          rw [hH_pow]
          have hlog_nn : 0 ≤ Real.log (4 * (H : ℝ) ^ 4 * (D₁ : ℝ) + 2) := by
            apply Real.log_nonneg
            have h0 : (0 : ℝ) ≤ 4 * (H : ℝ) ^ 4 * (D₁ : ℝ) := by positivity
            linarith
          have hnn_tot : 0 ≤ Cd * (H : ℝ) ^ (2 + ε) *
              ((D₁ : ℝ) * (Real.log (4 * (H : ℝ) ^ 4 * (D₁ : ℝ) + 2) + 1) +
                (H : ℝ) ^ 4 * (D₁ : ℝ) / ((Δ_min : ℝ) ^ 2)) := by positivity
          linarith
  convert hfinal using 2
  congr 1; ext q; simp only [QSet, Finset.mem_filter, Finset.mem_product]

/-! ### Section 5: Exact `1 - 2 + 1 = 0` Principal Cancellation Identity -/

/-- Exact `1 - 2 + 1 = 0` cancellation of the `d = 1` principal dispersion term `P`:
for any finite set `W`, real functions `S_odd, S_smooth : GaussianInt → ℝ`, and any `P : ℝ`,
the `d = 1` main term cancels identically in `∑_{w ∈ W} (S_odd w - S_smooth w)^2`. -/
theorem dispersion_principal_cancel (W : Finset GaussianInt)
    (S_odd S_smooth : GaussianInt → ℝ) (P E₂ E₁ E₀ : ℝ)
    (h2 : ∑ w ∈ W, S_odd w ^ 2 = P + E₂)
    (h1 : ∑ w ∈ W, S_odd w * S_smooth w = P + E₁)
    (h0 : ∑ w ∈ W, S_smooth w ^ 2 = P + E₀) :
    ∑ w ∈ W, (S_odd w - S_smooth w) ^ 2 = E₂ - 2 * E₁ + E₀ := by
  have hexp : ∑ w ∈ W, (S_odd w - S_smooth w) ^ 2 =
      (∑ w ∈ W, S_odd w ^ 2) - 2 * (∑ w ∈ W, S_odd w * S_smooth w) + (∑ w ∈ W, S_smooth w ^ 2) := by
    have hpt : ∀ w ∈ W, (S_odd w - S_smooth w) ^ 2 =
        S_odd w ^ 2 - 2 * (S_odd w * S_smooth w) + S_smooth w ^ 2 := fun w _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp, h2, h1, h0]
  ring

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
