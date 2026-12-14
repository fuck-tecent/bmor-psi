import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionPreCSFI

/-!
# Type II Dispersion: Clean Bonferroni Off-Diagonal Reduction and Pinned Main Terms (FI 1998)

Defines the Bonferroni-weighted dispersion pair sums `bonfPairS2`, `bonfPairS1`, `bonfPairS0`,
their per-subset expansions `subPairS2`, `subPairS1`, `subPairS0`, and their exact continuous
archimedean + local-density main terms `bonfMainS0` and `bonfMainS2` (shared by
`TypeIIDispersionS01FI`, `TypeIIDispersionS2PoissonFI`, and `TypeIIDispersionSpinFI`).

Proves `clean_dispersion_k_reduce_to_bonf_offdiag`:
reduces the clean layer-`k` dispersion sum from `TypeIIDispersionPreCSFI` to
`(1/8) * (D₁ * √x / (576 * (log x)^42))` plus the off-diagonal sum over pairs `(z₁, z₂)`
satisfying `⌊x^(1/4 - δ/2)⌋₊ < |gCross z₁ z₂|` and `0 < z₁.re * z₂.re + z₁.im * z₂.im`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 1: Bonferroni-Weighted Pair Sums and Subset Expansions -/

/-- Product of primes in a Bonferroni subset `S`. -/
def bonfProd (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

/-- Divisibility of a Gaussian integer by every prime `p ∈ S`. -/
def bonfDvd (S : Finset ℕ) (w : GaussianInt) : Prop :=
  ∀ p ∈ S, (p : ℤ) ∣ w.re ∧ (p : ℤ) ∣ w.im

/-- Bonferroni-weighted `S₂` pair sum over `gDiskPrimary (M₀ / 2) (2 * M₁)`. -/
noncomputable def bonfPairS2 (P₀ r k : ℕ) (δ_ang : ℝ) (M₀ M₁ : ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  ∑ w ∈ gDiskPrimary (M₀ / 2) (2 * M₁),
    radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) * bonfWeight P₀ r w *
      if IsFIPairKClean P₀ k δ_ang w z₁ ∧ IsFIPairKClean P₀ k δ_ang w z₂ then (1 : ℝ) else 0

/-- Bonferroni-weighted `S₁` pair sum over `gDiskPrimary (M₀ / 2) (2 * M₁)`. -/
noncomputable def bonfPairS1 (P₀ r k : ℕ) (δ_ang : ℝ) (M₀ M₁ : ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  ∑ w ∈ gDiskPrimary (M₀ / 2) (2 * M₁),
    radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) * bonfWeight P₀ r w *
      if IsFIPairKClean P₀ k δ_ang w z₁ ∧ IsCompPairKClean P₀ k δ_ang w z₂ then
        (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z₂).im : ℝ)
      else 0

/-- Bonferroni-weighted `S₀` pair sum over `gDiskPrimary (M₀ / 2) (2 * M₁)`. -/
noncomputable def bonfPairS0 (P₀ r k : ℕ) (δ_ang : ℝ) (M₀ M₁ : ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  ∑ w ∈ gDiskPrimary (M₀ / 2) (2 * M₁),
    radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) * bonfWeight P₀ r w *
      if IsCompPairKClean P₀ k δ_ang w z₁ ∧ IsCompPairKClean P₀ k δ_ang w z₂ then
        (4 * (4 ^ k : ℝ)) / Real.sqrt (((w * z₁).im : ℝ) * ((w * z₂).im : ℝ))
      else 0

/-- Single-subset `S₂` pair sum restricted to `bonfDvd S w`. -/
noncomputable def subPairS2 (P₀ k : ℕ) (δ_ang : ℝ) (M₀ M₁ : ℕ) (S : Finset ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  ∑ w ∈ (gDiskPrimary (M₀ / 2) (2 * M₁)).filter (fun w => bonfDvd S w),
    radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) *
      if IsFIPairKClean P₀ k δ_ang w z₁ ∧ IsFIPairKClean P₀ k δ_ang w z₂ then (1 : ℝ) else 0

/-- Single-subset `S₁` pair sum restricted to `bonfDvd S w`. -/
noncomputable def subPairS1 (P₀ k : ℕ) (δ_ang : ℝ) (M₀ M₁ : ℕ) (S : Finset ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  ∑ w ∈ (gDiskPrimary (M₀ / 2) (2 * M₁)).filter (fun w => bonfDvd S w),
    radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) *
      if IsFIPairKClean P₀ k δ_ang w z₁ ∧ IsCompPairKClean P₀ k δ_ang w z₂ then
        (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z₂).im : ℝ)
      else 0

/-- Single-subset `S₀` pair sum restricted to `bonfDvd S w`. -/
noncomputable def subPairS0 (P₀ k : ℕ) (δ_ang : ℝ) (M₀ M₁ : ℕ) (S : Finset ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  ∑ w ∈ (gDiskPrimary (M₀ / 2) (2 * M₁)).filter (fun w => bonfDvd S w),
    radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) *
      if IsCompPairKClean P₀ k δ_ang w z₁ ∧ IsCompPairKClean P₀ k δ_ang w z₂ then
        (4 * (4 ^ k : ℝ)) / Real.sqrt (((w * z₁).im : ℝ) * ((w * z₂).im : ℝ))
      else 0

lemma bonfPairS2_nonneg {P₀ r k : ℕ} (hr : Even r) (δ_ang : ℝ) (M₀ M₁ : ℕ) (z₁ z₂ : GaussianInt) :
    0 ≤ bonfPairS2 P₀ r k δ_ang M₀ M₁ z₁ z₂ := by
  unfold bonfPairS2
  refine Finset.sum_nonneg fun w _ => mul_nonneg (mul_nonneg (radBump_nonneg _ _ _) (bonfWeight_nonneg hr w)) ?_
  split_ifs <;> norm_num

lemma bonfPairS1_nonneg {P₀ r k : ℕ} (hr : Even r) (δ_ang : ℝ) (M₀ M₁ : ℕ) (z₁ z₂ : GaussianInt) :
    0 ≤ bonfPairS1 P₀ r k δ_ang M₀ M₁ z₁ z₂ := by
  unfold bonfPairS1
  refine Finset.sum_nonneg fun w _ => mul_nonneg (mul_nonneg (radBump_nonneg _ _ _) (bonfWeight_nonneg hr w)) ?_
  split_ifs <;> positivity

lemma bonfPairS0_nonneg {P₀ r k : ℕ} (hr : Even r) (δ_ang : ℝ) (M₀ M₁ : ℕ) (z₁ z₂ : GaussianInt) :
    0 ≤ bonfPairS0 P₀ r k δ_ang M₀ M₁ z₁ z₂ := by
  unfold bonfPairS0
  refine Finset.sum_nonneg fun w _ => mul_nonneg (mul_nonneg (radBump_nonneg _ _ _) (bonfWeight_nonneg hr w)) ?_
  split_ifs <;> positivity

lemma bonfPairS2_eq_sum_subPairS2 (P₀ r k : ℕ) (δ_ang : ℝ) (M₀ M₁ : ℕ) (z₁ z₂ : GaussianInt) :
    bonfPairS2 P₀ r k δ_ang M₀ M₁ z₁ z₂ =
      ∑ S ∈ bonfSubsets P₀ r, (-1 : ℝ) ^ S.card * subPairS2 P₀ k δ_ang M₀ M₁ S z₁ z₂ := by
  unfold bonfPairS2 subPairS2 bonfWeight bonfDvd
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> ring

lemma bonfPairS1_eq_sum_subPairS1 (P₀ r k : ℕ) (δ_ang : ℝ) (M₀ M₁ : ℕ) (z₁ z₂ : GaussianInt) :
    bonfPairS1 P₀ r k δ_ang M₀ M₁ z₁ z₂ =
      ∑ S ∈ bonfSubsets P₀ r, (-1 : ℝ) ^ S.card * subPairS1 P₀ k δ_ang M₀ M₁ S z₁ z₂ := by
  unfold bonfPairS1 subPairS1 bonfWeight bonfDvd
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> ring

lemma bonfPairS0_eq_sum_subPairS0 (P₀ r k : ℕ) (δ_ang : ℝ) (M₀ M₁ : ℕ) (z₁ z₂ : GaussianInt) :
    bonfPairS0 P₀ r k δ_ang M₀ M₁ z₁ z₂ =
      ∑ S ∈ bonfSubsets P₀ r, (-1 : ℝ) ^ S.card * subPairS0 P₀ k δ_ang M₀ M₁ S z₁ z₂ := by
  unfold bonfPairS0 subPairS0 bonfWeight bonfDvd
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> ring

/-! ### Section 2: Pinned Continuous Main Terms (`bonfMainS0` and `bonfMainS2`) -/

/-- Smooth radial integral `∫_0^{√(2 M₁)} radBump M₀ M₁ (r^2) dr`. -/
noncomputable def radIntegral (M₀ M₁ : ℕ) : ℝ :=
  ∫ r in (0 : ℝ)..(Real.sqrt (2 * (M₁ : ℝ))), radBump (M₀ : ℝ) (M₁ : ℝ) (r ^ 2)

/-- Common archimedean + 2-adic continuous main factor for a pair `(z₁, z₂)`. -/
noncomputable def archMain (k : ℕ) (δ_ang : ℝ) (M₀ M₁ : ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  (4 * (4 ^ k : ℝ)) * (((validWMod2 k 3 z₁ z₂).card : ℝ) / ((8 * (4 ^ k : ℝ)) ^ 2)) *
    radIntegral M₀ M₁ * polarDispKernel δ_ang z₁ z₂

/-- Odd-prime local factor of `S₀` (and `S₁`) at an odd prime `p` for Bonferroni subset `S`. -/
noncomputable def localS0Factor (P₀ : ℕ) (S : Finset ℕ) (z₁ z₂ : GaussianInt) (p : ℕ) : ℝ :=
  if p ∈ S then
    if (p : ℤ) ∣ z₁.norm ∨ (p : ℤ) ∣ z₂.norm then 0 else (1 : ℝ) / ((p : ℝ) ^ 2)
  else if p ≤ P₀ then
    if hpos : 0 < p then
      letI : NeZero (p ^ 1) := ⟨by positivity⟩
      (((Finset.univ.filter (fun w : ZMod (p ^ 1) × ZMod (p ^ 1) =>
          (¬ (p : ℤ) ∣ z₁.norm ∨ ¬ p ∣ (gMulModP p 1 w z₁).2.val) ∧
          (¬ (p : ℤ) ∣ z₂.norm ∨ ¬ p ∣ (gMulModP p 1 w z₂).2.val))).card : ℝ) /
        ((p : ℝ) ^ 2))
    else 1
  else 1

/-- Exact odd-prime local density of `S₀` (and `S₁`) for Bonferroni subset `S`. -/
noncomputable def oddLocalDensityS0 (P₀ : ℕ) (S : Finset ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  ∏ p ∈ S ∪ ((z₁.norm.natAbs * z₂.norm.natAbs).primeFactors.filter (fun p => Odd p ∧ p ≤ P₀)),
    localS0Factor P₀ S z₁ z₂ p

/-- Single-subset continuous main term for `S₀` and `S₁`. -/
noncomputable def subMainS0 (P₀ k : ℕ) (δ_ang : ℝ) (M₀ M₁ : ℕ) (S : Finset ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  archMain k δ_ang M₀ M₁ z₁ z₂ * oddLocalDensityS0 P₀ S z₁ z₂

/-- Full Bonferroni continuous main term for `S₀` and `S₁`. -/
noncomputable def bonfMainS0 (P₀ r k : ℕ) (δ_ang : ℝ) (M₀ M₁ : ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  ∑ S ∈ bonfSubsets P₀ r, (-1 : ℝ) ^ S.card * subMainS0 P₀ k δ_ang M₀ M₁ S z₁ z₂

/-- Universal odd-prime local factor of `S₂` at an odd prime `p` for Bonferroni subset `S`
and pair `(z₁, z₂)` (valid for all `e = padicValNat p |gCross z₁ z₂| ≥ 0`, both `p ∈ S` and
`p ∉ S`, both `p ≤ P₀` and `p > P₀`). -/
noncomputable def localS2Factor (P₀ : ℕ) (S : Finset ℕ) (z₁ z₂ : GaussianInt) (p : ℕ) : ℝ :=
  if hpos : 0 < p then
    let e : ℕ := padicValNat p (gCross z₁ z₂).natAbs
    let M : ℕ := p ^ (e + 1)
    let req : ℤ := ((p ^ (e + if p ∈ S then 1 else 0) : ℕ) : ℤ)
    (((Finset.range M ×ˢ Finset.range M).filter (fun bb =>
        (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm) ∨ ¬ p ∣ bb.1) ∧
        (¬ (p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm) ∨ ¬ p ∣ bb.2) ∧
        req ∣ ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) ∧
        req ∣ ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im))).card : ℝ) /
      ((p : ℝ) ^ (e + 2))
  else 1

/-- Finite set of odd primes that can affect `localS2Factor P₀ S z₁ z₂ p`. -/
noncomputable def relPrimesS2 (P₀ : ℕ) (S : Finset ℕ) (z₁ z₂ : GaussianInt) : Finset ℕ :=
  S ∪ ((z₁.norm.natAbs * z₂.norm.natAbs).primeFactors.filter (fun p => Odd p ∧ p ≤ P₀)) ∪
    ((gCross z₁ z₂).natAbs.primeFactors.filter Odd)

/-- Exact odd-prime local density of `S₂` for Bonferroni subset `S`. -/
noncomputable def oddLocalDensityS2 (P₀ : ℕ) (S : Finset ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  ∏ p ∈ relPrimesS2 P₀ S z₁ z₂, localS2Factor P₀ S z₁ z₂ p

/-- Single-subset continuous main term for `S₂`. -/
noncomputable def subMainS2 (P₀ k : ℕ) (δ_ang : ℝ) (M₀ M₁ : ℕ) (S : Finset ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  archMain k δ_ang M₀ M₁ z₁ z₂ * oddLocalDensityS2 P₀ S z₁ z₂

/-- Full Bonferroni continuous main term for `S₂`. -/
noncomputable def bonfMainS2 (P₀ r k : ℕ) (δ_ang : ℝ) (M₀ M₁ : ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  ∑ S ∈ bonfSubsets P₀ r, (-1 : ℝ) ^ S.card * subMainS2 P₀ k δ_ang M₀ M₁ S z₁ z₂

/-! ### Section 3: Exact Expansion and Vanishing for `z₁ · z₂ ≤ 0` -/

lemma dot_pos_of_first_quad_mul {w z₁ z₂ : GaussianInt}
    (hw : 0 < w.norm)
    (h1 : 1 ≤ (w * z₁).re ∧ 1 ≤ (w * z₁).im)
    (h2 : 1 ≤ (w * z₂).re ∧ 1 ≤ (w * z₂).im) :
    0 < z₁.re * z₂.re + z₁.im * z₂.im := by
  have hmul : w.norm * (z₁.re * z₂.re + z₁.im * z₂.im) =
      (w * z₁).re * (w * z₂).re + (w * z₁).im * (w * z₂).im := by
    rw [gnorm_eq, gmul_re, gmul_im, gmul_re, gmul_im]; ring
  have hrhs : 0 < (w * z₁).re * (w * z₂).re + (w * z₁).im * (w * z₂).im := by nlinarith
  nlinarith

lemma isFIPairKClean_im_ge_one {P₀ k : ℕ} {δ_ang : ℝ} {w z : GaussianInt}
    (h : IsFIPairKClean P₀ k δ_ang w z) : 1 ≤ (w * z).im := by
  rcases h.2.2.1 with ⟨b₀, hb₀, him⟩
  have hb1 : 1 ≤ b₀ := hb₀.pos
  have h4 : (1 : ℤ) ≤ (4 ^ k : ℤ) := one_le_pow₀ (by norm_num)
  have hb2 : (1 : ℤ) ≤ (b₀ : ℤ) ^ 2 := by nlinarith
  nlinarith

lemma bonfPair_eq_zero_of_dot_nonpos {P₀ r k M₀ M₁ : ℕ} {δ_ang : ℝ} (hM₀ : 2 ≤ M₀)
    {z₁ z₂ : GaussianInt} (hdot : z₁.re * z₂.re + z₁.im * z₂.im ≤ 0) :
    bonfPairS2 P₀ r k δ_ang M₀ M₁ z₁ z₂ = 0 ∧
    bonfPairS1 P₀ r k δ_ang M₀ M₁ z₁ z₂ = 0 ∧
    bonfPairS0 P₀ r k δ_ang M₀ M₁ z₁ z₂ = 0 := by
  have hwn_pos : ∀ w ∈ gDiskPrimary (M₀ / 2) (2 * M₁), 0 < w.norm := fun w hw => by
    have hlo := (mem_gDiskPrimary_iff.mp hw).2.1
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold bonfPairS2
    refine Finset.sum_eq_zero fun w hw => ?_
    have hnot : ¬ (IsFIPairKClean P₀ k δ_ang w z₁ ∧ IsFIPairKClean P₀ k δ_ang w z₂) := by
      rintro ⟨h1, h2⟩
      have hpos := dot_pos_of_first_quad_mul (hwn_pos w hw)
        ⟨h1.1, isFIPairKClean_im_ge_one h1⟩ ⟨h2.1, isFIPairKClean_im_ge_one h2⟩
      omega
    rw [if_neg hnot, mul_zero]
  · unfold bonfPairS1
    refine Finset.sum_eq_zero fun w hw => ?_
    have hnot : ¬ (IsFIPairKClean P₀ k δ_ang w z₁ ∧ IsCompPairKClean P₀ k δ_ang w z₂) := by
      rintro ⟨h1, h2⟩
      have hpos := dot_pos_of_first_quad_mul (hwn_pos w hw)
        ⟨h1.1, isFIPairKClean_im_ge_one h1⟩ ⟨h2.1, h2.2.1⟩
      omega
    rw [if_neg hnot, mul_zero]
  · unfold bonfPairS0
    refine Finset.sum_eq_zero fun w hw => ?_
    have hnot : ¬ (IsCompPairKClean P₀ k δ_ang w z₁ ∧ IsCompPairKClean P₀ k δ_ang w z₂) := by
      rintro ⟨h1, h2⟩
      have hpos := dot_pos_of_first_quad_mul (hwn_pos w hw)
        ⟨h1.1, h1.2.1⟩ ⟨h2.1, h2.2.1⟩
      omega
    rw [if_neg hnot, mul_zero]

/-- Exact expansion of the Bonferroni-weighted clean dispersion sum on `gDiskPrimary (M₀ / 2) (2 * M₁)`
(after dropping `Int.gcd w.re w.im ≤ gCut M₀ D₁` by nonnegativity). -/
lemma clean_dispersion_le_bonfPair_expand {P₀ r k D₀ D₁ M₀ M₁ : ℕ} {δ_ang : ℝ}
    (hr : Even r) (α : ℕ → ℝ) :
    (∑ w ∈ (gDiskPrimary (M₀ / 2) (2 * M₁)).filter (fun w => Int.gcd w.re w.im ≤ gCut M₀ D₁),
      radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) * bonfWeight P₀ r w *
        (fiOddInnerSumKClean P₀ k δ_ang D₀ D₁ α w -
         fiSmoothInnerSumKClean P₀ k δ_ang D₀ D₁ α w) ^ 2) ≤
    ∑ zz ∈ gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁,
      α zz.1.norm.toNat * α zz.2.norm.toNat *
        (bonfPairS2 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 -
         2 * bonfPairS1 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 +
         bonfPairS0 P₀ r k δ_ang M₀ M₁ zz.1 zz.2) := by
  have hdrop :
      (∑ w ∈ (gDiskPrimary (M₀ / 2) (2 * M₁)).filter (fun w => Int.gcd w.re w.im ≤ gCut M₀ D₁),
        radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) * bonfWeight P₀ r w *
          (fiOddInnerSumKClean P₀ k δ_ang D₀ D₁ α w -
           fiSmoothInnerSumKClean P₀ k δ_ang D₀ D₁ α w) ^ 2) ≤
      ∑ w ∈ gDiskPrimary (M₀ / 2) (2 * M₁),
        radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) * bonfWeight P₀ r w *
          (fiOddInnerSumKClean P₀ k δ_ang D₀ D₁ α w -
           fiSmoothInnerSumKClean P₀ k δ_ang D₀ D₁ α w) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun w _ _ =>
      mul_nonneg (mul_nonneg (radBump_nonneg _ _ _) (bonfWeight_nonneg hr w)) (sq_nonneg _))
  refine hdrop.trans_eq ?_
  set W := gDiskPrimary (M₀ / 2) (2 * M₁)
  set Z := gBoxAll D₀ D₁
  let wt : GaussianInt → ℝ := fun w => radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) * bonfWeight P₀ r w
  let fA : GaussianInt → GaussianInt → ℝ := fun w z =>
    if IsFIPairKClean P₀ k δ_ang w z then α z.norm.toNat else 0
  let fB : GaussianInt → GaussianInt → ℝ := fun w z =>
    if IsCompPairKClean P₀ k δ_ang w z then
      α z.norm.toNat * (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z).im : ℝ)
    else 0
  have hA_eq : ∀ w, fiOddInnerSumKClean P₀ k δ_ang D₀ D₁ α w = ∑ z ∈ Z, fA w z := fun w => by
    unfold fiOddInnerSumKClean; dsimp only [Z, fA]; rw [Finset.sum_filter]
  have hB_eq : ∀ w, fiSmoothInnerSumKClean P₀ k δ_ang D₀ D₁ α w = ∑ z ∈ Z, fB w z := fun w => by
    unfold fiSmoothInnerSumKClean; dsimp only [Z, fB]; rw [Finset.sum_filter]
  have hexp_w : ∀ w ∈ W,
      wt w * (fiOddInnerSumKClean P₀ k δ_ang D₀ D₁ α w -
              fiSmoothInnerSumKClean P₀ k δ_ang D₀ D₁ α w) ^ 2 =
      ∑ zz ∈ Z ×ˢ Z, wt w * (fA w zz.1 * fA w zz.2 - 2 * (fA w zz.1 * fB w zz.2) + fB w zz.1 * fB w zz.2) := by
    intro w _
    rw [hA_eq w, hB_eq w, sub_sq]
    have hsqA : (∑ z ∈ Z, fA w z) ^ 2 = ∑ zz ∈ Z ×ˢ Z, fA w zz.1 * fA w zz.2 := by
      rw [sq, Finset.sum_mul_sum, Finset.sum_product]
    have hsqB : (∑ z ∈ Z, fB w z) ^ 2 = ∑ zz ∈ Z ×ˢ Z, fB w zz.1 * fB w zz.2 := by
      rw [sq, Finset.sum_mul_sum, Finset.sum_product]
    have hAB : (∑ z ∈ Z, fA w z) * (∑ z ∈ Z, fB w z) = ∑ zz ∈ Z ×ˢ Z, fA w zz.1 * fB w zz.2 := by
      rw [Finset.sum_mul_sum, Finset.sum_product]
    rw [hsqA, hsqB,
      show 2 * (∑ z ∈ Z, fA w z) * (∑ z ∈ Z, fB w z) =
        2 * ((∑ z ∈ Z, fA w z) * (∑ z ∈ Z, fB w z)) by ring,
      hAB, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  calc ∑ w ∈ W, wt w * (fiOddInnerSumKClean P₀ k δ_ang D₀ D₁ α w -
          fiSmoothInnerSumKClean P₀ k δ_ang D₀ D₁ α w) ^ 2
      = ∑ w ∈ W, ∑ zz ∈ Z ×ˢ Z,
          wt w * (fA w zz.1 * fA w zz.2 - 2 * (fA w zz.1 * fB w zz.2) + fB w zz.1 * fB w zz.2) :=
        Finset.sum_congr rfl hexp_w
    _ = ∑ zz ∈ Z ×ˢ Z, ∑ w ∈ W,
          wt w * (fA w zz.1 * fA w zz.2 - 2 * (fA w zz.1 * fB w zz.2) + fB w zz.1 * fB w zz.2) :=
        Finset.sum_comm
    _ = ∑ zz ∈ Z ×ˢ Z, α zz.1.norm.toNat * α zz.2.norm.toNat *
          (bonfPairS2 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 -
           2 * bonfPairS1 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 +
           bonfPairS0 P₀ r k δ_ang M₀ M₁ zz.1 zz.2) := by
        refine Finset.sum_congr rfl fun zz _ => ?_
        unfold bonfPairS2 bonfPairS1 bonfPairS0
        rw [mul_add, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        dsimp only [wt, fA, fB]
        by_cases h1F : IsFIPairKClean P₀ k δ_ang w zz.1 <;>
        by_cases h2F : IsFIPairKClean P₀ k δ_ang w zz.2 <;>
        by_cases h1C : IsCompPairKClean P₀ k δ_ang w zz.1 <;>
        by_cases h2C : IsCompPairKClean P₀ k δ_ang w zz.2 <;>
        simp only [h1F, h2F, h1C, h2C, and_self, and_true, and_false, true_and, false_and,
          ite_true, ite_false, mul_zero, zero_mul, sub_zero, add_zero, zero_sub, zero_add]
        all_goals
          try (ring)
        all_goals
          have hsqrt : Real.sqrt (((w * zz.1).im : ℝ) * ((w * zz.2).im : ℝ)) =
              Real.sqrt ((w * zz.1).im : ℝ) * Real.sqrt ((w * zz.2).im : ℝ) :=
            Real.sqrt_mul (by exact_mod_cast (le_trans (by norm_num : (0 : ℤ) ≤ 1) h1C.2.1)) _
          have h4k : (4 ^ k : ℝ) = (2 ^ k : ℝ) ^ 2 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [hsqrt, h4k]; ring

/-! ### Section 4: Pointwise Small-Cross & Diagonal Bounds on `bonfPairS0/S1/S2` -/

private lemma card_w_isFIPairKClean_le {P₀ k D₀ D₁ M₀ M₁ : ℕ} {δ_ang : ℝ}
    (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hM₁ : 1 ≤ M₁)
    {z₁ : GaussianInt} (hz₁ : z₁ ∈ gBoxAll D₀ D₁) :
    (((gDiskPrimary (M₀ / 2) (2 * M₁)).filter (fun w => IsFIPairKClean P₀ k δ_ang w z₁)).card : ℝ) ≤
      24 * ((2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) *
        (Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1) := by
  have hD₁ : 1 ≤ D₁ := hD₀.trans hD₀₁
  have hprim1 : IsPrimitive z₁ := (mem_gBoxAll_iff.mp hz₁).1
  have hz1_lo : (D₀ : ℤ) ≤ z₁.norm := (mem_gBoxAll_iff.mp hz₁).2.2.1
  have hz1_hi : z₁.norm ≤ (D₁ : ℤ) := (mem_gBoxAll_iff.mp hz₁).2.2.2
  have hz1_ne : z₁ ≠ 0 := by intro h0; subst h0; simp [Zsqrtd.norm] at hz1_lo; omega
  set S := (gDiskPrimary (M₀ / 2) (2 * M₁)).filter (fun w => IsFIPairKClean P₀ k δ_ang w z₁)
  set B : ℕ := ⌊(2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)⌋₊
  let bOf : GaussianInt → ℕ := fun w => Nat.sqrt ((w * z₁).im.toNat / 4 ^ k)
  have hmaps : ∀ w ∈ S, bOf w ∈ Finset.Icc 1 B := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwD, hfi⟩
    have hw_hi : w.norm ≤ (2 * M₁ : ℤ) := (mem_gDiskPrimary_iff.mp hwD).2.2
    rcases hfi.2.2.1 with ⟨b₀, hb₀, him⟩
    have hb₀_pos : 1 ≤ b₀ := hb₀.pos
    have hdiv : (w * z₁).im.toNat / 4 ^ k = b₀ ^ 2 := by
      have him_nat : (w * z₁).im.toNat = 4 ^ k * b₀ ^ 2 := by
        have hnn : 0 ≤ (w * z₁).im := by rw [him]; positivity
        have h1 : ((w * z₁).im.toNat : ℤ) = (4 ^ k : ℤ) * (b₀ : ℤ) ^ 2 := by
          rw [Int.toNat_of_nonneg hnn]; exact him
        exact_mod_cast h1
      rw [him_nat, Nat.mul_div_cancel_left _ (by positivity)]
    have hb_eq : bOf w = b₀ := by dsimp only [bOf]; rw [hdiv, sq, Nat.sqrt_eq]
    rw [Finset.mem_Icc, hb_eq]
    refine ⟨hb₀_pos, Nat.le_floor ?_⟩
    have hnorm_wz : (w * z₁).norm ≤ (2 * M₁ : ℤ) * (D₁ : ℤ) := by
      rw [Zsqrtd.norm_mul]
      exact mul_le_mul hw_hi hz1_hi (by omega) (by positivity)
    have him_sq : (w * z₁).im ^ 2 ≤ (w * z₁).norm := by
      rw [gnorm_eq]; nlinarith [sq_nonneg (w * z₁).re]
    have hb4 : ((b₀ : ℝ)) ^ 4 ≤ 2 * (M₁ : ℝ) * (D₁ : ℝ) := by
      have h4k1 : (1 : ℤ) ≤ (4 ^ k : ℤ) := one_le_pow₀ (by norm_num)
      have hb2_le : (b₀ : ℤ) ^ 2 ≤ (w * z₁).im := by rw [him]; nlinarith [sq_nonneg (b₀ : ℤ)]
      have hb4Z : (b₀ : ℤ) ^ 4 ≤ (2 * M₁ : ℤ) * (D₁ : ℤ) := by
        have hsq : ((b₀ : ℤ) ^ 2) ^ 2 ≤ (w * z₁).im ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hb2_le 2
        linarith [show ((b₀ : ℤ) ^ 2) ^ 2 = (b₀ : ℤ) ^ 4 by ring]
      exact_mod_cast hb4Z
    have h1 := Real.rpow_le_rpow (by positivity) hb4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (b₀ : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg b₀)] at h1
    norm_num at h1; exact h1
  have hfiber : ∀ b₀ ∈ Finset.Icc 1 B,
      ((S.filter (fun w => bOf w = b₀)).card : ℝ) ≤ 12 * (Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1) := by
    intro b₀ _
    have hsub : S.filter (fun w => bOf w = b₀) ⊆
        (gDisk (2 * M₁)).filter (fun w => (star z₁ * star w).im = -((4 ^ k : ℤ) * (b₀ : ℤ) ^ 2)) := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwS, hb_eq⟩
      rcases Finset.mem_filter.mp hwS with ⟨hwD, hfi⟩
      rw [Finset.mem_filter]
      refine ⟨mem_gDisk_of_norm_le (mem_gDiskPrimary_iff.mp hwD).2.2, ?_⟩
      rcases hfi.2.2.1 with ⟨b₁, _, him⟩
      have hb1_eq : b₁ = b₀ := by
        have hdiv : (w * z₁).im.toNat / 4 ^ k = b₁ ^ 2 := by
          have him_nat : (w * z₁).im.toNat = 4 ^ k * b₁ ^ 2 := by
            have hnn : 0 ≤ (w * z₁).im := by rw [him]; positivity
            have h1 : ((w * z₁).im.toNat : ℤ) = (4 ^ k : ℤ) * (b₁ : ℤ) ^ 2 := by
              rw [Int.toNat_of_nonneg hnn]; exact him
            exact_mod_cast h1
          rw [him_nat, Nat.mul_div_cancel_left _ (by positivity)]
        dsimp only [bOf] at hb_eq
        rw [hdiv, sq, Nat.sqrt_eq] at hb_eq; exact hb_eq
      subst hb1_eq
      rw [← him, gmul_im, gmul_im]
      change z₁.re * (-w.im) + (-z₁.im) * w.re = -(w.re * z₁.im + w.im * z₁.re); ring
    have hstar_ne : star z₁ ≠ 0 := by
      intro h0; apply hz1_ne
      have hre : z₁.re = 0 := congrArg Zsqrtd.re h0
      have him : -z₁.im = 0 := congrArg Zsqrtd.im h0
      exact Zsqrtd.ext (by simp [hre]) (by simp [show z₁.im = 0 by linarith])
    have hline := (card_line_solutions_in_gDisk_le hstar_ne (-((4 ^ k : ℤ) * (b₀ : ℤ) ^ 2)) (by omega : 1 ≤ 2 * M₁)).2
    have hgcd1 : Int.gcd (star z₁).re (star z₁).im = 1 := by
      change Int.gcd z₁.re (-z₁.im) = 1
      rw [Int.gcd_def, Int.natAbs_neg]; exact hprim1
    have hnorm_star : (star z₁).norm = z₁.norm := by rw [gnorm_eq, gnorm_eq]; simp
    rw [hgcd1, hnorm_star, Nat.cast_one, mul_one] at hline
    have hratio : Real.sqrt ((2 * M₁ : ℕ) : ℝ) / Real.sqrt (z₁.norm : ℝ) ≤ 2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
      have hD0p : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
      have hzn : (D₀ : ℝ) ≤ (z₁.norm : ℝ) := by exact_mod_cast hz1_lo
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num), Real.sqrt_div (Nat.cast_nonneg _)]
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hden : Real.sqrt (D₀ : ℝ) ≤ Real.sqrt (z₁.norm : ℝ) := Real.sqrt_le_sqrt hzn
      have hdiv_le : Real.sqrt (M₁ : ℝ) / Real.sqrt (z₁.norm : ℝ) ≤ Real.sqrt (M₁ : ℝ) / Real.sqrt (D₀ : ℝ) :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hD0p) hden
      calc Real.sqrt 2 * Real.sqrt (M₁ : ℝ) / Real.sqrt (z₁.norm : ℝ)
          = Real.sqrt 2 * (Real.sqrt (M₁ : ℝ) / Real.sqrt (z₁.norm : ℝ)) := by ring
        _ ≤ 2 * (Real.sqrt (M₁ : ℝ) / Real.sqrt (D₀ : ℝ)) :=
            mul_le_mul hsq2 hdiv_le (by positivity) (by norm_num)
    calc ((S.filter (fun w => bOf w = b₀)).card : ℝ)
        ≤ (((gDisk (2 * M₁)).filter _).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ 6 * Real.sqrt ((2 * M₁ : ℕ) : ℝ) / Real.sqrt (z₁.norm : ℝ) + 1 := hline
      _ = 6 * (Real.sqrt ((2 * M₁ : ℕ) : ℝ) / Real.sqrt (z₁.norm : ℝ)) + 1 := by ring
      _ ≤ 6 * (2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) + 1 := by linarith
      _ ≤ 12 * (Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1) := by linarith
  have hpart := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hpart, Nat.cast_sum]
  have hB_le : (B : ℝ) ≤ (2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
  calc ∑ b₀ ∈ Finset.Icc 1 B, _
      ≤ ∑ _b₀ ∈ Finset.Icc 1 B, (12 * (Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1)) := Finset.sum_le_sum hfiber
    _ = (B : ℝ) * (12 * (Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1)) := by simp [Finset.sum_const]
    _ ≤ ((2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) * (12 * (Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1)) := by gcongr
    _ ≤ 24 * ((2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) * (Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1) := by
        nlinarith [show (0 : ℝ) ≤ (2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) by positivity,
          Real.sqrt_nonneg ((M₁ : ℝ) / (D₀ : ℝ))]

private lemma bonfWeight_le_on_gDiskPrimary {P₀ r M₀ M₁ : ℕ} (hr : Even r) (hM₀ : 2 ≤ M₀)
    {Cd ε : ℝ} (hCd : 0 < Cd) (hε : 0 < ε)
    (hdiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ Cd * (n : ℝ) ^ ε)
    {w : GaussianInt} (hw : w ∈ gDiskPrimary (M₀ / 2) (2 * M₁)) :
    bonfWeight P₀ r w ≤ Cd * ((2 * (M₁ : ℝ)) ^ ε) := by
  have hlo := (mem_gDiskPrimary_iff.mp hw).2.1
  have hhi := (mem_gDiskPrimary_iff.mp hw).2.2
  have hw_ne : w ≠ 0 := by intro h0; subst h0; simp [Zsqrtd.norm] at hlo; omega
  have hbw := bonfWeight_le_divisors (P₀ := P₀) hr hw_ne
  set g := Int.gcd w.re w.im
  have hg_pos : 1 ≤ g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    have hre0 : w.re = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_left hg0)
    have him0 : w.im = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_right hg0)
    exact hw_ne (by ext <;> assumption)
  have hg_le : g ≤ 2 * M₁ := by
    have hre : (g : ℤ) ∣ w.re := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
    have him : (g : ℤ) ∣ w.im := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
    have hsq : (g : ℤ) ^ 2 ∣ w.norm := by
      rw [gnorm_eq]; rcases hre with ⟨a, ha⟩; rcases him with ⟨b, hb⟩
      exact ⟨a ^ 2 + b ^ 2, by rw [ha, hb]; ring⟩
    have hle1 : (g : ℤ) ^ 2 ≤ w.norm := Int.le_of_dvd (by omega) hsq
    have hle2 : (g : ℤ) ≤ (g : ℤ) ^ 2 := by nlinarith
    have : (g : ℤ) ≤ (2 * M₁ : ℤ) := le_trans hle2 (le_trans hle1 hhi)
    exact_mod_cast this
  calc bonfWeight P₀ r w ≤ (g.divisors.card : ℝ) := hbw
    _ ≤ Cd * (g : ℝ) ^ ε := hdiv g hg_pos
    _ ≤ Cd * ((2 * (M₁ : ℝ)) ^ ε) := by
        refine mul_le_mul_of_nonneg_left ?_ hCd.le
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hg_le) hε.le

private lemma bonfPairS0_le_pointwise {P₀ r k D₀ D₁ M₀ M₁ : ℕ} {δ_ang Bw : ℝ}
    (hδ : 0 < δ_ang) (hD₀ : 1 ≤ D₀) (hM₀ : 4 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (hM₁2 : M₁ ≤ 2 * M₀)
    (hBw : ∀ w ∈ gDiskPrimary (M₀ / 2) (2 * M₁), bonfWeight P₀ r w ≤ Bw) (hBw_nn : 0 ≤ Bw)
    (hr : Even r) {z₁ z₂ : GaussianInt} (hz₁ : z₁ ∈ gBoxAll D₀ D₁) (hz₂ : z₂ ∈ gBoxAll D₀ D₁) :
    bonfPairS0 P₀ r k δ_ang M₀ M₁ z₁ z₂ ≤
      Bw * (288 * (4 ^ k : ℝ) / δ_ang * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) := by
  unfold bonfPairS0
  have hM0h : (M₀ : ℝ) / 4 ≤ ((M₀ / 2 : ℕ) : ℝ) := by
    have : M₀ ≤ 4 * (M₀ / 2) := by omega
    have hR : (M₀ : ℝ) ≤ 4 * ((M₀ / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hterm : ∀ w ∈ gDiskPrimary (M₀ / 2) (2 * M₁),
      radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) * bonfWeight P₀ r w *
        (if IsCompPairKClean P₀ k δ_ang w z₁ ∧ IsCompPairKClean P₀ k δ_ang w z₂ then
          (4 * (4 ^ k : ℝ)) / Real.sqrt (((w * z₁).im : ℝ) * ((w * z₂).im : ℝ)) else 0) ≤
      Bw * ((16 * (4 ^ k : ℝ)) / (δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)))) := by
    intro w hw
    have hwn : ((M₀ / 2 : ℕ) : ℤ) ≤ w.norm := (mem_gDiskPrimary_iff.mp hw).2.1
    have hz1n : (D₀ : ℤ) ≤ z₁.norm := (mem_gBoxAll_iff.mp hz₁).2.2.1
    have hz2n : (D₀ : ℤ) ≤ z₂.norm := (mem_gBoxAll_iff.mp hz₂).2.2.1
    have hwnR : (M₁ : ℝ) / 8 ≤ (w.norm : ℝ) := by
      have h1 : (((M₀ / 2 : ℕ) : ℤ) : ℝ) ≤ (w.norm : ℝ) := Int.cast_le.mpr hwn
      rw [Int.cast_natCast] at h1
      have h2 : (M₁ : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hM₁2
      linarith
    split_ifs with h
    · have him1 : δ_ang * Real.sqrt ((w * z₁).norm : ℝ) ≤ ((w * z₁).im : ℝ) := h.1.2.2.1
      have him2 : δ_ang * Real.sqrt ((w * z₂).norm : ℝ) ≤ ((w * z₂).im : ℝ) := h.2.2.2.1
      have hnorm1 : (M₁ : ℝ) * (D₀ : ℝ) / 8 ≤ ((w * z₁).norm : ℝ) := by
        rw [Zsqrtd.norm_mul, Int.cast_mul]
        have hD0R : (D₀ : ℝ) ≤ (z₁.norm : ℝ) := by exact_mod_cast hz1n
        nlinarith [show (0 : ℝ) ≤ (D₀ : ℝ) by positivity, show (0 : ℝ) ≤ (M₁ : ℝ) by positivity]
      have hnorm2 : (M₁ : ℝ) * (D₀ : ℝ) / 8 ≤ ((w * z₂).norm : ℝ) := by
        rw [Zsqrtd.norm_mul, Int.cast_mul]
        have hD0R : (D₀ : ℝ) ≤ (z₂.norm : ℝ) := by exact_mod_cast hz2n
        nlinarith [show (0 : ℝ) ≤ (D₀ : ℝ) by positivity, show (0 : ℝ) ≤ (M₁ : ℝ) by positivity]
      have hden : δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) / 4 ≤
          Real.sqrt (((w * z₁).im : ℝ) * ((w * z₂).im : ℝ)) := by
        have hs1 : δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) / 4 ≤ ((w * z₁).im : ℝ) := by
          have hsq : Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) / 4 ≤ Real.sqrt ((w * z₁).norm : ℝ) := by
            have h16 : (M₁ : ℝ) * (D₀ : ℝ) / 16 ≤ ((w * z₁).norm : ℝ) := by
              have hnn : 0 ≤ (M₁ : ℝ) * (D₀ : ℝ) := by positivity
              linarith only [hnorm1, hnn]
            calc Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) / 4 = Real.sqrt (((M₁ : ℝ) * (D₀ : ℝ)) / 16) := by
                  rw [Real.sqrt_div (by positivity)]; norm_num
              _ ≤ Real.sqrt ((w * z₁).norm : ℝ) := Real.sqrt_le_sqrt h16
          have := mul_le_mul_of_nonneg_left hsq hδ.le; linarith
        have hs2 : δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) / 4 ≤ ((w * z₂).im : ℝ) := by
          have hsq : Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) / 4 ≤ Real.sqrt ((w * z₂).norm : ℝ) := by
            have h16 : (M₁ : ℝ) * (D₀ : ℝ) / 16 ≤ ((w * z₂).norm : ℝ) := by
              have hnn : 0 ≤ (M₁ : ℝ) * (D₀ : ℝ) := by positivity
              linarith only [hnorm2, hnn]
            calc Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) / 4 = Real.sqrt (((M₁ : ℝ) * (D₀ : ℝ)) / 16) := by
                  rw [Real.sqrt_div (by positivity)]; norm_num
              _ ≤ Real.sqrt ((w * z₂).norm : ℝ) := Real.sqrt_le_sqrt h16
          have := mul_le_mul_of_nonneg_left hsq hδ.le; linarith
        have hprod := mul_le_mul hs1 hs2 (by positivity) (by exact_mod_cast (le_trans (by norm_num : (0 : ℤ) ≤ 1) h.1.2.1))
        have hsq := Real.sqrt_le_sqrt hprod
        rwa [Real.sqrt_mul_self (by positivity)] at hsq
      have hdiv : (4 * (4 ^ k : ℝ)) / Real.sqrt (((w * z₁).im : ℝ) * ((w * z₂).im : ℝ)) ≤
          (16 * (4 ^ k : ℝ)) / (δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) := by
        have hpos_d : 0 < δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) / 4 := by
          have hM1p : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
          have hD0p : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
          positivity
        calc (4 * (4 ^ k : ℝ)) / Real.sqrt (((w * z₁).im : ℝ) * ((w * z₂).im : ℝ))
            ≤ (4 * (4 ^ k : ℝ)) / (δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) / 4) :=
              div_le_div_of_nonneg_left (by positivity) hpos_d hden
          _ = (16 * (4 ^ k : ℝ)) / (δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) := by ring
      have hwt : radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) * bonfWeight P₀ r w ≤ Bw := by
        calc _ ≤ 1 * Bw := mul_le_mul (radBump_le_one _ _ _) (hBw w hw) (bonfWeight_nonneg hr w) (by norm_num)
          _ = Bw := one_mul _
      exact mul_le_mul hwt hdiv (by positivity) hBw_nn
    · rw [mul_zero]; positivity
  have hcard : ((gDiskPrimary (M₀ / 2) (2 * M₁)).card : ℝ) ≤ 18 * (M₁ : ℝ) := by
    have hsub : gDiskPrimary (M₀ / 2) (2 * M₁) ⊆ gDisk (2 * M₁) := Finset.filter_subset _ _
    have h1 : (gDisk (2 * M₁)).card ≤ 9 * (2 * M₁) := card_gDisk_le (2 * M₁) (by omega)
    exact_mod_cast (Finset.card_le_card hsub).trans (by omega : (gDisk (2 * M₁)).card ≤ 18 * M₁)
  calc ∑ w ∈ gDiskPrimary (M₀ / 2) (2 * M₁), _
      ≤ ∑ _w ∈ gDiskPrimary (M₀ / 2) (2 * M₁),
          (Bw * ((16 * (4 ^ k : ℝ)) / (δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))))) :=
        Finset.sum_le_sum hterm
    _ = ((gDiskPrimary (M₀ / 2) (2 * M₁)).card : ℝ) *
          (Bw * ((16 * (4 ^ k : ℝ)) / (δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (18 * (M₁ : ℝ)) *
          (Bw * ((16 * (4 ^ k : ℝ)) / (δ_ang * Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))))) := by
        gcongr
    _ = Bw * (288 * (4 ^ k : ℝ) / δ_ang * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) := by
        have hM1p : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
        have hD0p : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
        rw [Real.sqrt_mul hM1p.le, Real.sqrt_div hM1p.le]
        have hsq : Real.sqrt (M₁ : ℝ) * Real.sqrt (M₁ : ℝ) = (M₁ : ℝ) := Real.mul_self_sqrt hM1p.le
        field_simp [hδ.ne', (Real.sqrt_pos.mpr hM1p).ne', (Real.sqrt_pos.mpr hD0p).ne']
        nlinarith [hsq]

private lemma bonfPairS1_le_pointwise {P₀ r k D₀ D₁ M₀ M₁ : ℕ} {δ_ang Bw : ℝ}
    (hδ : 0 < δ_ang) (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hM₀ : 4 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (hM₁2 : M₁ ≤ 2 * M₀)
    (hBw : ∀ w ∈ gDiskPrimary (M₀ / 2) (2 * M₁), bonfWeight P₀ r w ≤ Bw) (hBw_nn : 0 ≤ Bw)
    (hr : Even r) {z₁ z₂ : GaussianInt} (hz₁ : z₁ ∈ gBoxAll D₀ D₁) (hz₂ : z₂ ∈ gBoxAll D₀ D₁) :
    bonfPairS1 P₀ r k δ_ang M₀ M₁ z₁ z₂ ≤
      Bw * (96 * (2 ^ k : ℝ) / Real.sqrt δ_ang *
        ((2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) / ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) *
        (Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1)) := by
  unfold bonfPairS1
  have hM1p : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hD0p : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  have hM0h : (M₀ : ℝ) / 4 ≤ ((M₀ / 2 : ℕ) : ℝ) := by
    have : M₀ ≤ 4 * (M₀ / 2) := by omega
    have hR : (M₀ : ℝ) ≤ 4 * ((M₀ / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hterm : ∀ w ∈ gDiskPrimary (M₀ / 2) (2 * M₁),
      radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) * bonfWeight P₀ r w *
        (if IsFIPairKClean P₀ k δ_ang w z₁ ∧ IsCompPairKClean P₀ k δ_ang w z₂ then
          (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z₂).im : ℝ) else 0) ≤
      if IsFIPairKClean P₀ k δ_ang w z₁ then
        Bw * ((4 * (2 ^ k : ℝ)) / (Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)))
      else 0 := by
    intro w hw
    by_cases h12 : IsFIPairKClean P₀ k δ_ang w z₁ ∧ IsCompPairKClean P₀ k δ_ang w z₂
    · rw [if_pos h12, if_pos h12.1]
      have hwn : ((M₀ / 2 : ℕ) : ℤ) ≤ w.norm := (mem_gDiskPrimary_iff.mp hw).2.1
      have hz2n : (D₀ : ℤ) ≤ z₂.norm := (mem_gBoxAll_iff.mp hz₂).2.2.1
      have hwnR : (M₁ : ℝ) / 8 ≤ (w.norm : ℝ) := by
        have h1 : (((M₀ / 2 : ℕ) : ℤ) : ℝ) ≤ (w.norm : ℝ) := Int.cast_le.mpr hwn
        rw [Int.cast_natCast] at h1
        have h2 : (M₁ : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hM₁2
        linarith
      have hnorm2 : (M₁ : ℝ) * (D₀ : ℝ) / 8 ≤ ((w * z₂).norm : ℝ) := by
        rw [Zsqrtd.norm_mul, Int.cast_mul]
        have hD0R : (D₀ : ℝ) ≤ (z₂.norm : ℝ) := by exact_mod_cast hz2n
        nlinarith
      have him2 : δ_ang * Real.sqrt ((w * z₂).norm : ℝ) ≤ ((w * z₂).im : ℝ) := h12.2.2.2.1
      have hden : Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) / 2 ≤
          Real.sqrt ((w * z₂).im : ℝ) := by
        have h16 : (M₁ : ℝ) * (D₀ : ℝ) / 16 ≤ ((w * z₂).norm : ℝ) := by
          have hnn : 0 ≤ (M₁ : ℝ) * (D₀ : ℝ) := by positivity
          linarith only [hnorm2, hnn]
        have hsq1 : Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) / 4 ≤ Real.sqrt ((w * z₂).norm : ℝ) := by
          calc Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) / 4 = Real.sqrt (((M₁ : ℝ) * (D₀ : ℝ)) / 16) := by
                rw [Real.sqrt_div (by positivity)]; norm_num
            _ ≤ Real.sqrt ((w * z₂).norm : ℝ) := Real.sqrt_le_sqrt h16
        have him_lo : δ_ang * (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) / 4) ≤ ((w * z₂).im : ℝ) :=
          (mul_le_mul_of_nonneg_left hsq1 hδ.le).trans him2
        have hsq2 := Real.sqrt_le_sqrt him_lo
        rw [Real.sqrt_mul hδ.le, Real.sqrt_div (Real.sqrt_nonneg _)] at hsq2
        have hr4 : Real.sqrt (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) = ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
        rw [hr4, show Real.sqrt 4 = 2 by norm_num] at hsq2
        linarith
      have hdiv : (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z₂).im : ℝ) ≤
          (4 * (2 ^ k : ℝ)) / (Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) := by
        calc (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z₂).im : ℝ)
            ≤ (2 * (2 ^ k : ℝ)) / (Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = (4 * (2 ^ k : ℝ)) / (Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) := by ring
      have hwt : radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) * bonfWeight P₀ r w ≤ Bw := by
        calc _ ≤ 1 * Bw := mul_le_mul (radBump_le_one _ _ _) (hBw w hw) (bonfWeight_nonneg hr w) (by norm_num)
          _ = Bw := one_mul _
      exact mul_le_mul hwt hdiv (by positivity) hBw_nn
    · rw [if_neg h12, mul_zero]; split_ifs <;> positivity
  calc ∑ w ∈ gDiskPrimary (M₀ / 2) (2 * M₁), _
      ≤ ∑ w ∈ gDiskPrimary (M₀ / 2) (2 * M₁),
          if IsFIPairKClean P₀ k δ_ang w z₁ then
            Bw * ((4 * (2 ^ k : ℝ)) / (Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)))
          else 0 := Finset.sum_le_sum hterm
    _ = (((gDiskPrimary (M₀ / 2) (2 * M₁)).filter (fun w => IsFIPairKClean P₀ k δ_ang w z₁)).card : ℝ) *
          (Bw * ((4 * (2 ^ k : ℝ)) / (Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)))) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (24 * ((2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) * (Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1)) *
          (Bw * ((4 * (2 ^ k : ℝ)) / (Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)))) :=
        mul_le_mul_of_nonneg_right (card_w_isFIPairKClean_le hD₀ hD₀₁ (by omega) hz₁) (by positivity)
    _ = Bw * (96 * (2 ^ k : ℝ) / Real.sqrt δ_ang *
          ((2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) / ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) *
          (Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1)) := by ring

private lemma bonfPairS2_le_trivial {P₀ r k D₀ D₁ M₀ M₁ : ℕ} {δ_ang Bw : ℝ}
    (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hM₁ : 1 ≤ M₁)
    (hBw : ∀ w ∈ gDiskPrimary (M₀ / 2) (2 * M₁), bonfWeight P₀ r w ≤ Bw) (hBw_nn : 0 ≤ Bw)
    (hr : Even r) {z₁ z₂ : GaussianInt} (hz₁ : z₁ ∈ gBoxAll D₀ D₁) :
    bonfPairS2 P₀ r k δ_ang M₀ M₁ z₁ z₂ ≤
      Bw * (24 * ((2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) *
        (Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1)) := by
  unfold bonfPairS2
  have hle : (∑ w ∈ gDiskPrimary (M₀ / 2) (2 * M₁),
      radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) * bonfWeight P₀ r w *
        (if IsFIPairKClean P₀ k δ_ang w z₁ ∧ IsFIPairKClean P₀ k δ_ang w z₂ then (1 : ℝ) else 0)) ≤
      Bw * (((gDiskPrimary (M₀ / 2) (2 * M₁)).filter (fun w => IsFIPairKClean P₀ k δ_ang w z₁)).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun w hw => ?_
    split_ifs with h1 h2
    · rw [mul_one, mul_one]
      calc radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) * bonfWeight P₀ r w
          ≤ 1 * Bw := mul_le_mul (radBump_le_one _ _ _) (hBw w hw) (bonfWeight_nonneg hr w) (by norm_num)
        _ = Bw := one_mul _
    · exact absurd h1.1 h2
    · rw [mul_zero, mul_one]; exact hBw_nn
    · rw [mul_zero]
  exact hle.trans (mul_le_mul_of_nonneg_left (card_w_isFIPairKClean_le hD₀ hD₀₁ hM₁ hz₁) hBw_nn)

set_option maxHeartbeats 800000 in
/-- Refined `bonfPairS2` bound for non-collinear `(z₁, z₂)` with `c = |gCross z₁ z₂| ≥ 1`,
via the geometric `b₂`-band and `card_sq_pair_congr_in_band_le` from `TypeIIDispersionRadFI`. -/
private lemma bonfPairS2_le_of_cross_ne_zero {P₀ r k D₀ D₁ M₀ M₁ : ℕ} {δ_ang Bw : ℝ}
    (hδ : 0 < δ_ang) (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hM₀ : 4 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (hM₁2 : M₁ ≤ 2 * M₀)
    (hBw : ∀ w ∈ gDiskPrimary (M₀ / 2) (2 * M₁), bonfWeight P₀ r w ≤ Bw) (hBw_nn : 0 ≤ Bw)
    (hr : Even r) {z₁ z₂ : GaussianInt} (hz₁ : z₁ ∈ gBoxAll D₀ D₁) (hz₂ : z₂ ∈ gBoxAll D₀ D₁)
    (hcross_ne : gCross z₁ z₂ ≠ 0) :
    let c := (gCross z₁ z₂).natAbs
    bonfPairS2 P₀ r k δ_ang M₀ M₁ z₁ z₂ ≤
      Bw * (6 * ((c.divisors.card : ℝ) ^ 2) *
        (((2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) *
          (8 * (4 ^ k : ℝ) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) /
            ((D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) + 4) +
         (2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4))) := by
  intro c
  have hc_pos : 1 ≤ c := Int.natAbs_pos.mpr hcross_ne
  set c' : ℕ := c / Nat.gcd c (4 ^ k)
  have hc'_pos : 1 ≤ c' := by
    have hgd : Nat.gcd c (4 ^ k) ∣ c := Nat.gcd_dvd_left c (4 ^ k)
    have hmul := Nat.mul_div_cancel' hgd
    by_contra h0
    have hc'0 : c' = 0 := Nat.lt_one_iff.mp (lt_of_not_ge h0)
    have hmul' : Nat.gcd c (4 ^ k) * c' = c := hmul
    rw [hc'0, mul_zero] at hmul'; omega
  have hc'_dvd_c : c' ∣ c := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left c (4 ^ k))
  have hc'_ge : (c : ℝ) / (4 ^ k : ℝ) ≤ (c' : ℝ) := by
    have h1 : Nat.gcd c (4 ^ k) ≤ 4 ^ k := Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_right c (4 ^ k))
    have h2 : c = Nat.gcd c (4 ^ k) * c' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left c (4 ^ k))).symm
    have h3 : c ≤ 4 ^ k * c' := by rw [h2]; exact Nat.mul_le_mul_right c' h1
    rw [div_le_iff₀ (by positivity)]
    have h3R : (c : ℝ) ≤ (4 ^ k : ℝ) * (c' : ℝ) := by exact_mod_cast h3
    linarith
  have hprim1 : IsPrimitive z₁ := (mem_gBoxAll_iff.mp hz₁).1
  have hprim2 : IsPrimitive z₂ := (mem_gBoxAll_iff.mp hz₂).1
  rcases Int.isCoprime_iff_gcd_eq_one.mpr hprim1 with ⟨r₁, s₁, hrs₁⟩
  rcases Int.isCoprime_iff_gcd_eq_one.mpr hprim2 with ⟨r₂, s₂, hrs₂⟩
  set u : ℤ := r₁ * z₂.re + s₁ * z₂.im
  set u' : ℤ := r₂ * z₁.re + s₂ * z₁.im
  have hcop_u : IsCoprime u (c' : ℤ) := by
    have hid : u * u' - 1 = (s₁ * r₂ - r₁ * s₂) * gCross z₁ z₂ := by
      dsimp only [u, u', gCross]
      have h1 : (r₁ * z₁.re + s₁ * z₁.im) * (r₂ * z₂.re + s₂ * z₂.im) = 1 := by rw [hrs₁, hrs₂, mul_one]
      linarith [show (r₁ * z₂.re + s₁ * z₂.im) * (r₂ * z₁.re + s₂ * z₁.im) -
          (r₁ * z₁.re + s₁ * z₁.im) * (r₂ * z₂.re + s₂ * z₂.im) =
          (s₁ * r₂ - r₁ * s₂) * (z₁.re * z₂.im - z₁.im * z₂.re) by ring]
    have hc_dvd_cross : (c' : ℤ) ∣ gCross z₁ z₂ :=
      dvd_trans (by exact_mod_cast hc'_dvd_c) (Int.natAbs_dvd.mpr dvd_rfl)
    rcases hc_dvd_cross with ⟨q, hq⟩
    refine ⟨u', -(s₁ * r₂ - r₁ * s₂) * q, ?_⟩
    have : u * u' - 1 = (s₁ * r₂ - r₁ * s₂) * ((c' : ℤ) * q) := by rw [hid, hq]
    linarith
  set B : ℕ := ⌊(2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)⌋₊
  have hM1p : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hD0p : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  have hD1p : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (by omega : 0 < D₁)
  set delta_b2 : ℝ := 8 * (c : ℝ) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) /
      ((D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4))
  set L : ℕ := ⌈delta_b2⌉₊ + 2
  let center : ℕ → ℝ := fun b₁ =>
    Real.sqrt (max 0 ((((z₁.re * z₂.re + z₁.im * z₂.im : ℤ) : ℝ) / (z₁.norm : ℝ)) * (b₁ : ℝ) ^ 2))
  let aBand : ℕ → ℤ := fun b₁ => ⌊center b₁ - delta_b2 / 2⌋ - 1
  set Wset := (gDiskPrimary (M₀ / 2) (2 * M₁)).filter
      (fun w => IsFIPairKClean P₀ k δ_ang w z₁ ∧ IsFIPairKClean P₀ k δ_ang w z₂)
  set Pset := (Finset.Icc 1 B).sigma (fun b₁ =>
      (Finset.Icc (aBand b₁) (aBand b₁ + (L : ℤ))).filter
        (fun b₂ : ℤ => (c' : ℤ) ∣ (b₂ ^ 2 - u * (b₁ : ℤ) ^ 2)))
  let b1Of : GaussianInt → ℕ := fun w => Nat.sqrt ((w * z₁).im.toNat / 4 ^ k)
  let b2Of : GaussianInt → ℕ := fun w => Nat.sqrt ((w * z₂).im.toNat / 4 ^ k)
  have hcard_W : (Wset.card : ℝ) ≤ (Pset.card : ℝ) := by
    have hinj_nat : Wset.card ≤ Pset.card := by
      refine Finset.card_le_card_of_injOn (fun w => ⟨b1Of w, (b2Of w : ℤ)⟩) ?_ ?_
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwD, h1, h2⟩
        have hw_lo : ((M₀ / 2 : ℕ) : ℤ) ≤ w.norm := (mem_gDiskPrimary_iff.mp hwD).2.1
        have hw_hi : w.norm ≤ (2 * M₁ : ℤ) := (mem_gDiskPrimary_iff.mp hwD).2.2
        have hz1_lo : (D₀ : ℤ) ≤ z₁.norm := (mem_gBoxAll_iff.mp hz₁).2.2.1
        have hz1_hi : z₁.norm ≤ (D₁ : ℤ) := (mem_gBoxAll_iff.mp hz₁).2.2.2
        have hz2_lo : (D₀ : ℤ) ≤ z₂.norm := (mem_gBoxAll_iff.mp hz₂).2.2.1
        have hz2_hi : z₂.norm ≤ (D₁ : ℤ) := (mem_gBoxAll_iff.mp hz₂).2.2.2
        rcases h1.2.2.1 with ⟨b₁, hb₁, him1⟩
        rcases h2.2.2.1 with ⟨b₂, hb₂, him2⟩
        have hb1_eq : b1Of w = b₁ := by
          have him_nat : (w * z₁).im.toNat = 4 ^ k * b₁ ^ 2 := by
            have hnn : 0 ≤ (w * z₁).im := by rw [him1]; positivity
            have h1' : ((w * z₁).im.toNat : ℤ) = (4 ^ k : ℤ) * (b₁ : ℤ) ^ 2 := by
              rw [Int.toNat_of_nonneg hnn]; exact him1
            exact_mod_cast h1'
          dsimp only [b1Of]; rw [him_nat, Nat.mul_div_cancel_left _ (by positivity), sq, Nat.sqrt_eq]
        have hb2_eq : b2Of w = b₂ := by
          have him_nat : (w * z₂).im.toNat = 4 ^ k * b₂ ^ 2 := by
            have hnn : 0 ≤ (w * z₂).im := by rw [him2]; positivity
            have h2' : ((w * z₂).im.toNat : ℤ) = (4 ^ k : ℤ) * (b₂ : ℤ) ^ 2 := by
              rw [Int.toNat_of_nonneg hnn]; exact him2
            exact_mod_cast h2'
          dsimp only [b2Of]; rw [him_nat, Nat.mul_div_cancel_left _ (by positivity), sq, Nat.sqrt_eq]
        dsimp only [Pset]
        rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc, hb1_eq, hb2_eq]
        have hb1_B : b₁ ≤ B := by
          apply Nat.le_floor
          have hnorm_wz : (w * z₁).norm ≤ (2 * M₁ : ℤ) * (D₁ : ℤ) := by
            rw [Zsqrtd.norm_mul]; exact mul_le_mul hw_hi hz1_hi (by omega) (by positivity)
          have him_sq : (w * z₁).im ^ 2 ≤ (w * z₁).norm := by rw [gnorm_eq]; nlinarith [sq_nonneg (w * z₁).re]
          have hb4 : ((b₁ : ℝ)) ^ 4 ≤ 2 * (M₁ : ℝ) * (D₁ : ℝ) := by
            have h4k1 : (1 : ℤ) ≤ (4 ^ k : ℤ) := one_le_pow₀ (by norm_num)
            have hb2_le : (b₁ : ℤ) ^ 2 ≤ (w * z₁).im := by rw [him1]; nlinarith [sq_nonneg (b₁ : ℤ)]
            have hb4Z : (b₁ : ℤ) ^ 4 ≤ (2 * M₁ : ℤ) * (D₁ : ℤ) := by
              have hsq := pow_le_pow_left₀ (sq_nonneg _) hb2_le 2
              linarith [show ((b₁ : ℤ) ^ 2) ^ 2 = (b₁ : ℤ) ^ 4 by ring]
            exact_mod_cast hb4Z
          have h1' := Real.rpow_le_rpow (by positivity) hb4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rw [← Real.rpow_natCast (b₁ : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg b₁)] at h1'
          norm_num at h1'; exact h1'
        -- Congruence `c' ∣ (b₂^2 - u * b₁^2)`
        have hcong : (c' : ℤ) ∣ ((b₂ : ℤ) ^ 2 - u * (b₁ : ℤ) ^ 2) := by
          have hid : (4 ^ k : ℤ) * ((b₂ : ℤ) ^ 2 - u * (b₁ : ℤ) ^ 2) =
              gCross z₁ z₂ * (r₁ * w.re - s₁ * w.im) := by
            have h1' : (4 ^ k : ℤ) * (b₁ : ℤ) ^ 2 = w.re * z₁.im + w.im * z₁.re := by rw [← him1, gmul_im]
            have h2' : (4 ^ k : ℤ) * (b₂ : ℤ) ^ 2 = w.re * z₂.im + w.im * z₂.re := by rw [← him2, gmul_im]
            have hlin : (4 ^ k : ℤ) * ((b₂ : ℤ) ^ 2 - u * (b₁ : ℤ) ^ 2) =
                (w.re * z₂.im + w.im * z₂.re) - u * (w.re * z₁.im + w.im * z₁.re) := by
              rw [mul_sub, ← mul_assoc, mul_comm (4 ^ k : ℤ) u, mul_assoc, h1', h2']
            rw [hlin]; dsimp only [u, gCross]
            linear_combination -(w.re * z₂.im + w.im * z₂.re) * hrs₁
          have hcdvd : (c : ℤ) ∣ (4 ^ k : ℤ) * ((b₂ : ℤ) ^ 2 - u * (b₁ : ℤ) ^ 2) :=
            dvd_trans (Int.natAbs_dvd.mpr dvd_rfl) ⟨_, hid⟩
          set g := Nat.gcd c (4 ^ k)
          have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hc_pos
          have hc_eq : c = g * c' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left c (4 ^ k))).symm
          have h4_eq : 4 ^ k = g * (4 ^ k / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right c (4 ^ k))).symm
          have hcop_g : Nat.Coprime c' (4 ^ k / g) := Nat.coprime_div_gcd_div_gcd hg_pos
          have hdvd1 : (c' : ℤ) ∣ ((4 ^ k / g : ℕ) : ℤ) * ((b₂ : ℤ) ^ 2 - u * (b₁ : ℤ) ^ 2) := by
            rcases hcdvd with ⟨q, hq⟩
            refine ⟨q, ?_⟩
            have hZ : (g : ℤ) * (((4 ^ k / g : ℕ) : ℤ) * ((b₂ : ℤ) ^ 2 - u * (b₁ : ℤ) ^ 2)) =
                (g : ℤ) * ((c' : ℤ) * q) := by
              have hcZ : (c : ℤ) = (g : ℤ) * (c' : ℤ) := by exact_mod_cast hc_eq
              have h4Z : (4 ^ k : ℤ) = (g : ℤ) * ((4 ^ k / g : ℕ) : ℤ) := by exact_mod_cast h4_eq
              calc (g : ℤ) * (((4 ^ k / g : ℕ) : ℤ) * ((b₂ : ℤ) ^ 2 - u * (b₁ : ℤ) ^ 2))
                  = (4 ^ k : ℤ) * ((b₂ : ℤ) ^ 2 - u * (b₁ : ℤ) ^ 2) := by rw [h4Z]; ring
                _ = (c : ℤ) * q := hq
                _ = (g : ℤ) * ((c' : ℤ) * q) := by rw [hcZ]; ring
            exact mul_left_cancel₀ (a := (g : ℤ)) (by exact_mod_cast hg_pos.ne') hZ
          exact (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast]; exact hcop_g)).dvd_of_dvd_mul_left hdvd1
        -- Band bound `|(b₂ : ℝ) - center b₁| ≤ delta_b2 / 2`
        have hband : |(b₂ : ℝ) - center b₁| ≤ delta_b2 / 2 := by
          have hid_im : (z₁.norm : ℤ) * (w * z₂).im - (z₁.re * z₂.re + z₁.im * z₂.im) * (w * z₁).im =
              gCross z₁ z₂ * (w * z₁).re := by
            rw [gnorm_eq, gmul_im, gmul_im, gmul_re]; unfold gCross; ring
          have him1_r : ((w * z₁).im : ℝ) = (4 ^ k : ℝ) * (b₁ : ℝ) ^ 2 := by exact_mod_cast him1
          have him2_r : ((w * z₂).im : ℝ) = (4 ^ k : ℝ) * (b₂ : ℝ) ^ 2 := by exact_mod_cast him2
          have hz1n_pos : (0 : ℝ) < (z₁.norm : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < z₁.norm)
          have hdiff_sq : |(b₂ : ℝ) ^ 2 - (((z₁.re * z₂.re + z₁.im * z₂.im : ℤ) : ℝ) / (z₁.norm : ℝ)) * (b₁ : ℝ) ^ 2| ≤
              (c : ℝ) * Real.sqrt (2 * (M₁ : ℝ) * (D₁ : ℝ)) / ((4 ^ k : ℝ) * (D₀ : ℝ)) := by
            have heq : (b₂ : ℝ) ^ 2 - (((z₁.re * z₂.re + z₁.im * z₂.im : ℤ) : ℝ) / (z₁.norm : ℝ)) * (b₁ : ℝ) ^ 2 =
                ((gCross z₁ z₂ : ℝ) * ((w * z₁).re : ℝ)) / ((4 ^ k : ℝ) * (z₁.norm : ℝ)) := by
              have h4k_ne : (4 ^ k : ℝ) ≠ 0 := by positivity
              have hid_R : (z₁.norm : ℝ) * ((4 ^ k : ℝ) * (b₂ : ℝ) ^ 2) -
                  ((z₁.re * z₂.re + z₁.im * z₂.im : ℤ) : ℝ) * ((4 ^ k : ℝ) * (b₁ : ℝ) ^ 2) =
                  (gCross z₁ z₂ : ℝ) * ((w * z₁).re : ℝ) := by
                rw [← him1_r, ← him2_r]; exact_mod_cast hid_im
              field_simp [hz1n_pos.ne', h4k_ne]; linarith
            rw [heq, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (4 ^ k : ℝ) * (z₁.norm : ℝ))]
            have hcross_abs : |(gCross z₁ z₂ : ℝ)| = (c : ℝ) := by
              dsimp only [c]; rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
            have hre_le : |((w * z₁).re : ℝ)| ≤ Real.sqrt (2 * (M₁ : ℝ) * (D₁ : ℝ)) := by
              have hsq : ((w * z₁).re : ℝ) ^ 2 ≤ 2 * (M₁ : ℝ) * (D₁ : ℝ) := by
                have hnorm : (w * z₁).norm ≤ (2 * M₁ : ℤ) * (D₁ : ℤ) := by
                  rw [Zsqrtd.norm_mul]; exact mul_le_mul hw_hi hz1_hi (by omega) (by positivity)
                have h1' : (w * z₁).re ^ 2 ≤ (2 * M₁ : ℤ) * (D₁ : ℤ) := by
                  rw [gnorm_eq] at hnorm; nlinarith [sq_nonneg (w * z₁).im]
                exact_mod_cast h1'
              rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
            rw [hcross_abs]
            calc (c : ℝ) * |((w * z₁).re : ℝ)| / ((4 ^ k : ℝ) * (z₁.norm : ℝ))
                ≤ (c : ℝ) * Real.sqrt (2 * (M₁ : ℝ) * (D₁ : ℝ)) / ((4 ^ k : ℝ) * (z₁.norm : ℝ)) :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hre_le (Nat.cast_nonneg _)) (by positivity)
              _ ≤ (c : ℝ) * Real.sqrt (2 * (M₁ : ℝ) * (D₁ : ℝ)) / ((4 ^ k : ℝ) * (D₀ : ℝ)) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity)
                    (mul_le_mul_of_nonneg_left (by exact_mod_cast hz1_lo) (by positivity))
          have hdot_pos : 0 < z₁.re * z₂.re + z₁.im * z₂.im :=
            dot_pos_of_first_quad_mul (by omega : 0 < w.norm)
              ⟨h1.1, isFIPairKClean_im_ge_one h1⟩ ⟨h2.1, isFIPairKClean_im_ge_one h2⟩
          have hc_sq : (center b₁) ^ 2 =
              (((z₁.re * z₂.re + z₁.im * z₂.im : ℤ) : ℝ) / (z₁.norm : ℝ)) * (b₁ : ℝ) ^ 2 := by
            dsimp only [center]
            have hnn : 0 ≤ (((z₁.re * z₂.re + z₁.im * z₂.im : ℤ) : ℝ) / (z₁.norm : ℝ)) * (b₁ : ℝ) ^ 2 := by
              have : (0 : ℝ) < ((z₁.re * z₂.re + z₁.im * z₂.im : ℤ) : ℝ) := by exact_mod_cast hdot_pos
              positivity
            rw [max_eq_right hnn, Real.sq_sqrt hnn]
          have hb2_lo : Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) / (2 * (2 ^ k : ℝ)) ≤ (b₂ : ℝ) := by
            have hM0h : (M₀ : ℝ) / 4 ≤ ((M₀ / 2 : ℕ) : ℝ) := by
              have : M₀ ≤ 4 * (M₀ / 2) := by omega
              have hR : (M₀ : ℝ) ≤ 4 * ((M₀ / 2 : ℕ) : ℝ) := by exact_mod_cast this
              linarith
            have hwnR : (M₁ : ℝ) / 8 ≤ (w.norm : ℝ) := by
              have h1' : (((M₀ / 2 : ℕ) : ℤ) : ℝ) ≤ (w.norm : ℝ) := Int.cast_le.mpr hw_lo
              rw [Int.cast_natCast] at h1'
              have h2' : (M₁ : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hM₁2
              linarith
            have hnorm2 : (M₁ : ℝ) * (D₀ : ℝ) / 16 ≤ ((w * z₂).norm : ℝ) := by
              rw [Zsqrtd.norm_mul, Int.cast_mul]
              have hD0R : (D₀ : ℝ) ≤ (z₂.norm : ℝ) := by exact_mod_cast hz2_lo
              nlinarith
            have hsq1 : Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) / 4 ≤ Real.sqrt ((w * z₂).norm : ℝ) := by
              calc Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) / 4 = Real.sqrt (((M₁ : ℝ) * (D₀ : ℝ)) / 16) := by
                    rw [Real.sqrt_div (by positivity)]; norm_num
                _ ≤ Real.sqrt ((w * z₂).norm : ℝ) := Real.sqrt_le_sqrt hnorm2
            have him_lo : δ_ang * (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) / 4) ≤ (4 ^ k : ℝ) * (b₂ : ℝ) ^ 2 := by
              rw [← him2_r]; exact (mul_le_mul_of_nonneg_left hsq1 hδ.le).trans h2.2.1
            have hsq2 := Real.sqrt_le_sqrt him_lo
            have hr4 : Real.sqrt (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) = ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) := by
              rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
            have h4sq : Real.sqrt (4 ^ k : ℝ) = (2 ^ k : ℝ) := by
              rw [show (4 ^ k : ℝ) = (2 ^ k : ℝ) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
                  Real.sqrt_sq (by positivity)]
            have hlhs : Real.sqrt (δ_ang * (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ)) / 4)) =
                Real.sqrt δ_ang * (((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) / 2) := by
              rw [Real.sqrt_mul hδ.le, Real.sqrt_div (Real.sqrt_nonneg _), hr4, show Real.sqrt 4 = 2 by norm_num]
            have hrhs : Real.sqrt ((4 ^ k : ℝ) * (b₂ : ℝ) ^ 2) = (2 ^ k : ℝ) * (b₂ : ℝ) := by
              rw [Real.sqrt_mul (by positivity), h4sq, Real.sqrt_sq (Nat.cast_nonneg b₂)]
            rw [hlhs, hrhs] at hsq2
            rw [div_le_iff₀ (by positivity)]; linarith
          have hsum_ge : Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) / (2 * (2 ^ k : ℝ)) ≤
              (b₂ : ℝ) + center b₁ := by
            linarith [Real.sqrt_nonneg (max 0 ((((z₁.re * z₂.re + z₁.im * z₂.im : ℤ) : ℝ) / (z₁.norm : ℝ)) * (b₁ : ℝ) ^ 2))]
          have hprod_eq : |(b₂ : ℝ) - center b₁| * ((b₂ : ℝ) + center b₁) =
              |(b₂ : ℝ) ^ 2 - (center b₁) ^ 2| := by
            rw [← abs_of_nonneg (by positivity : 0 ≤ (b₂ : ℝ) + center b₁), ← abs_mul]; congr 1; ring
          have h2k_ge1 : (1 : ℝ) ≤ (2 ^ k : ℝ) := one_le_pow₀ (by norm_num)
          have hsq2_le2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          have h4k_eq : (4 ^ k : ℝ) = (2 ^ k : ℝ) * (2 ^ k : ℝ) := by rw [← mul_pow]; norm_num
          calc |(b₂ : ℝ) - center b₁|
              = |(b₂ : ℝ) ^ 2 - (center b₁) ^ 2| / ((b₂ : ℝ) + center b₁) := by
                have hpos_sum : 0 < (b₂ : ℝ) + center b₁ :=
                  lt_of_lt_of_le (by positivity) hsum_ge
                rw [← hprod_eq, mul_div_cancel_right₀ _ hpos_sum.ne']
            _ ≤ ((c : ℝ) * Real.sqrt (2 * (M₁ : ℝ) * (D₁ : ℝ)) / ((4 ^ k : ℝ) * (D₀ : ℝ))) /
                  (Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) / (2 * (2 ^ k : ℝ))) := by
                rw [hc_sq]
                exact div_le_div₀ (by positivity) hdiff_sq (by positivity) hsum_ge
            _ = (2 * Real.sqrt 2 / (2 ^ k : ℝ)) * (c : ℝ) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) /
                  ((D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) := by
                rw [show 2 * (M₁ : ℝ) * (D₁ : ℝ) = 2 * ((M₁ : ℝ) * (D₁ : ℝ)) by ring,
                    Real.sqrt_mul (by norm_num), h4k_eq]
                field_simp [hD0p.ne', (Real.sqrt_pos.mpr hδ).ne', (by positivity : (2 ^ k : ℝ) ≠ 0),
                  (by positivity : ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) ≠ 0)]
            _ ≤ 4 * (c : ℝ) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) /
                  ((D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) := by
                have hfac : 2 * Real.sqrt 2 / (2 ^ k : ℝ) ≤ 4 := by
                  calc 2 * Real.sqrt 2 / (2 ^ k : ℝ) ≤ 2 * 2 / 1 :=
                        div_le_div₀ (by positivity) (by linarith) (by norm_num) h2k_ge1
                    _ = 4 := by norm_num
                gcongr
            _ = delta_b2 / 2 := by dsimp only [delta_b2]; ring
        have ha_le : aBand b₁ ≤ (b₂ : ℤ) := by
          have h1' : center b₁ - delta_b2 / 2 ≤ (b₂ : ℝ) := by linarith [(abs_le.mp hband).1]
          have h2' : (⌊center b₁ - delta_b2 / 2⌋ : ℝ) ≤ (b₂ : ℝ) := (Int.floor_le _).trans h1'
          have h3' : ⌊center b₁ - delta_b2 / 2⌋ ≤ (b₂ : ℤ) := by exact_mod_cast h2'
          dsimp only [aBand]; omega
        have hb_le : (b₂ : ℤ) ≤ aBand b₁ + (L : ℤ) := by
          have h1' : (b₂ : ℝ) ≤ center b₁ + delta_b2 / 2 := by linarith [(abs_le.mp hband).2]
          have h2' : center b₁ - delta_b2 / 2 - 1 < (⌊center b₁ - delta_b2 / 2⌋ : ℝ) := Int.sub_one_lt_floor _
          have h3' : delta_b2 ≤ (⌈delta_b2⌉₊ : ℝ) := Nat.le_ceil delta_b2
          have h4' : (b₂ : ℝ) < ((aBand b₁ + (L : ℤ) : ℤ) : ℝ) := by
            dsimp only [aBand, L]; push_cast; linarith
          have h5' : (b₂ : ℤ) < aBand b₁ + (L : ℤ) := by exact_mod_cast h4'
          omega
        exact ⟨⟨hb₁.pos, hb1_B⟩, ⟨ha_le, hb_le⟩, hcong⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        rcases Finset.mem_filter.mp hw₁ with ⟨_, h1_1, h1_2⟩
        rcases Finset.mem_filter.mp hw₂ with ⟨_, h2_1, h2_2⟩
        rcases h1_1.2.2.1 with ⟨b11, _, him11⟩
        rcases h1_2.2.2.1 with ⟨b12, _, him12⟩
        rcases h2_1.2.2.1 with ⟨b21, _, him21⟩
        rcases h2_2.2.2.1 with ⟨b22, _, him22⟩
        have hb1_eq : b1Of w₁ = b1Of w₂ := congrArg Sigma.fst heq
        have hb2_eq : b2Of w₁ = b2Of w₂ := by
          have h2' : (b2Of w₁ : ℤ) = (b2Of w₂ : ℤ) := eq_of_heq (Sigma.ext_iff.mp heq).2
          exact Int.ofNat.inj h2'
        have hget : ∀ (w z : GaussianInt) (b : ℕ), (w * z).im = (4 ^ k : ℤ) * (b : ℤ) ^ 2 →
            Nat.sqrt ((w * z).im.toNat / 4 ^ k) = b := fun w z b him => by
          have him_nat : (w * z).im.toNat = 4 ^ k * b ^ 2 := by
            have hnn : 0 ≤ (w * z).im := by rw [him]; positivity
            have h1' : ((w * z).im.toNat : ℤ) = (4 ^ k : ℤ) * (b : ℤ) ^ 2 := by
              rw [Int.toNat_of_nonneg hnn]; exact him
            exact_mod_cast h1'
          rw [him_nat, Nat.mul_div_cancel_left _ (by positivity), sq, Nat.sqrt_eq]
        have h11 : b11 = b21 := by
          rw [← hget w₁ z₁ b11 him11, ← hget w₂ z₁ b21 him21]; exact hb1_eq
        have h12 : b12 = b22 := by
          rw [← hget w₁ z₂ b12 him12, ← hget w₂ z₂ b22 him22]; exact hb2_eq
        have him_eq1 : (w₁ * z₁).im = (w₂ * z₁).im := by rw [him11, him21, h11]
        have him_eq2 : (w₁ * z₂).im = (w₂ * z₂).im := by rw [him12, him22, h12]
        have hre_mul : gCross z₁ z₂ * (w₁.re - w₂.re) = 0 := by
          rw [gmul_im, gmul_im] at him_eq1 him_eq2; unfold gCross
          linear_combination -z₂.re * him_eq1 + z₁.re * him_eq2
        have him_mul : gCross z₁ z₂ * (w₁.im - w₂.im) = 0 := by
          rw [gmul_im, gmul_im] at him_eq1 him_eq2; unfold gCross
          linear_combination z₂.im * him_eq1 - z₁.im * him_eq2
        have hre0 : w₁.re - w₂.re = 0 := (mul_eq_zero.mp hre_mul).resolve_left hcross_ne
        have him0 : w₁.im - w₂.im = 0 := (mul_eq_zero.mp him_mul).resolve_left hcross_ne
        ext <;> omega
    exact_mod_cast hinj_nat
  have hP_card : (Pset.card : ℝ) ≤ 6 * ((c'.divisors.card : ℝ) ^ 2) * (((B : ℝ) * (L : ℝ)) / (c' : ℝ) + (B : ℝ)) := by
    have h1 : (Pset.card : ℝ) = ∑ b₁ ∈ Finset.Icc 1 B,
        (((Finset.Icc (aBand b₁) (aBand b₁ + (L : ℤ))).filter
          (fun b₂ : ℤ => (c' : ℤ) ∣ (b₂ ^ 2 - u * (b₁ : ℤ) ^ 2))).card : ℝ) := by
      dsimp only [Pset]; rw [Finset.card_sigma, Nat.cast_sum]
    rw [h1]
    exact card_sq_pair_congr_in_band_le hc'_pos hcop_u B L aBand
  have hc'_div_le : (c'.divisors.card : ℝ) ≤ (c.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hc'_dvd_c)
  have hB_le : (B : ℝ) ≤ (2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
  have hL_le : (L : ℝ) ≤ delta_b2 + 4 := by
    dsimp only [L]; push_cast
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ delta_b2)
    linarith
  have hL_div_c' : (L : ℝ) / (c' : ℝ) ≤
      8 * (4 ^ k : ℝ) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) /
        ((D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) + 4 := by
    have hc'1 : (1 : ℝ) ≤ (c' : ℝ) := by exact_mod_cast hc'_pos
    have h1 : delta_b2 / (c' : ℝ) ≤ delta_b2 / ((c : ℝ) / (4 ^ k : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hc'_ge
    have h2 : delta_b2 / ((c : ℝ) / (4 ^ k : ℝ)) =
        8 * (4 ^ k : ℝ) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) /
          ((D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) := by
      dsimp only [delta_b2]
      have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
      field_simp [hcR, (by positivity : (4 ^ k : ℝ) ≠ 0), hD0p.ne', (Real.sqrt_pos.mpr hδ).ne',
        (by positivity : ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) ≠ 0)]
    have h3 : (4 : ℝ) / (c' : ℝ) ≤ 4 := div_le_self (by norm_num) hc'1
    calc (L : ℝ) / (c' : ℝ) ≤ (delta_b2 + 4) / (c' : ℝ) :=
          div_le_div_of_nonneg_right hL_le (by positivity)
      _ = delta_b2 / (c' : ℝ) + 4 / (c' : ℝ) := add_div _ _ _
      _ ≤ _ := by linarith
  have hbonf_le_W : bonfPairS2 P₀ r k δ_ang M₀ M₁ z₁ z₂ ≤ Bw * (Wset.card : ℝ) := by
    unfold bonfPairS2
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun w hw => ?_
    split_ifs with h
    · rw [mul_one, mul_one]
      calc radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) * bonfWeight P₀ r w
          ≤ 1 * Bw := mul_le_mul (radBump_le_one _ _ _) (hBw w hw) (bonfWeight_nonneg hr w) (by norm_num)
        _ = Bw := one_mul _
    · rw [mul_zero]
  refine hbonf_le_W.trans (mul_le_mul_of_nonneg_left (hcard_W.trans (hP_card.trans ?_)) hBw_nn)
  have hbr : ((B : ℝ) * (L : ℝ)) / (c' : ℝ) + (B : ℝ) ≤
      ((2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) *
        (8 * (4 ^ k : ℝ) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) /
          ((D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) + 4) +
      (2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) := by
    rw [mul_div_assoc]
    exact add_le_add (mul_le_mul hB_le hL_div_c' (by positivity) (by positivity)) hB_le
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hc'_div_le 2) (by norm_num))
    hbr (by positivity) (by positivity)

/-! ### Section 5: Master Clean Bonferroni Off-Diagonal Reduction Theorem -/

private lemma rpow_dominates_log_pow_clean {α : ℝ} (hα : 0 < α) (B : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → C * (Real.log x) ^ B ≤ x ^ α := by
  have h0 := isLittleO_log_rpow_rpow_atTop (B : ℝ) hα
  have hev := (h0.bound (inv_pos.mpr hC)).and (Filter.eventually_ge_atTop (16 : ℝ))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀, hX₀⟩ := hev
  refine ⟨max X₀ 16, le_max_right _ _, fun x hx => ?_⟩
  have hx16 : 16 ≤ x := le_trans (le_max_right _ _) hx
  have hbd := (hX₀ x (le_trans (le_max_left _ _) hx)).1
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_nn _), Real.rpow_natCast,
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hbd
  have hmul := mul_le_mul_of_nonneg_left hbd hC.le
  rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at hmul
  exact hmul

set_option maxHeartbeats 1600000 in
/-- **Master Clean Bonferroni Diagonal & Small-Cross Reduction (FI 1998)**:
reduces the clean layer-`k` dispersion sum from `TypeIIDispersionPreCSFI` to
`(1/8) * (D₁ * √x / (576 * (log x)^42))` plus the Bonferroni-weighted off-diagonal sum over
pairs `(z₁, z₂) ∈ gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁` with `⌊x^(1/4 - δ/2)⌋₊ < |gCross z₁ z₂|`
and `0 < z₁.re * z₂.re + z₁.im * z₂.im`. -/
theorem clean_dispersion_k_reduce_to_bonf_offdiag :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 40 →
      ∃ X_cd : ℝ, 16 ≤ X_cd ∧
        ∀ x : ℝ, X_cd ≤ x →
          ∀ (D₀ D₁ M₀ M₁ k : ℕ) (α : ℕ → ℝ),
            ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D₀ →
            D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
            1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
            D₁ * M₁ ≤ ⌊x⌋₊ →
            x / (2 * (Real.log x) ^ 8) ≤ (D₀ : ℝ) * (M₀ : ℝ) →
            k ≤ twoAdicCutoffK x →
            (∀ d, |α d| ≤ 1) →
            (∑ w ∈ (gDiskPrimary (M₀ / 2) (2 * M₁)).filter (fun w => Int.gcd w.re w.im ≤ gCut M₀ D₁),
              radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) * bonfWeight (P0Clean x) (rBonf x) w *
                (fiOddInnerSumKClean (P0Clean x) k (1 / (Real.log x) ^ 44) D₀ D₁ α w -
                 fiSmoothInnerSumKClean (P0Clean x) k (1 / (Real.log x) ^ 44) D₀ D₁ α w) ^ 2) ≤
            (1 / 8 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42)) +
            ∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter
                (fun zz => (⌊x ^ ((1 : ℝ) / 4 - δ / 2)⌋₊ : ℤ) < |gCross zz.1 zz.2| ∧
                           0 < zz.1.re * zz.2.re + zz.1.im * zz.2.im),
              α zz.1.norm.toNat * α zz.2.norm.toNat *
                (bonfPairS2 (P0Clean x) (rBonf x) k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 -
                 2 * bonfPairS1 (P0Clean x) (rBonf x) k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 +
                 bonfPairS0 (P0Clean x) (rBonf x) k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2) := by
  intro δ hδ0 hδ_le
  obtain ⟨Cd, hCd_pos, hdiv_bd⟩ := divisor_card_le_rpow (ε := δ / 16) (by positivity)
  obtain ⟨X1, hX1_16, hX1⟩ := rpow_dominates_log_pow_clean (α := δ / 8) (by positivity) 160
    (C := 10 ^ 14 * (Cd ^ 3 + 1)) (by positivity)
  obtain ⟨X2, hX2_16, hX2⟩ := rpow_dominates_log_pow_clean (α := (1 : ℝ) / 2) (by positivity) 10
    (C := 100) (by positivity)
  obtain ⟨X3, hX3_16, hX3⟩ := rpow_dominates_log_pow_clean (α := (1 : ℝ) / 8) (by positivity) 2
    (C := 16) (by positivity)
  refine ⟨max (max X1 X2) (max X3 100), le_trans (by norm_num) (le_trans (le_max_right X3 100) (le_max_right _ _)), ?_⟩
  intro x hx D₀ D₁ M₀ M₁ k α hD₀_fl hD₀₁ hD₁2 hD₁_hi hM₀ hM₀₁ hM₁2 hDM_hi hDM_lo hk hα
  have hx1 : X1 ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx)
  have hx2 : X2 ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx)
  have hx3 : X3 ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx)
  have hx100 : 100 ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx)
  have hx_pos : 0 < x := by linarith
  have hlog_ge1 : 1 ≤ Real.log x := by
    have : Real.exp 1 ≤ x := le_trans (le_of_lt Real.exp_one_lt_d9) (by linarith)
    exact (Real.le_log_iff_exp_le hx_pos).mpr this
  have hlog_pos : 0 < Real.log x := by linarith
  set δ_ang : ℝ := 1 / (Real.log x) ^ 44
  have hδ_ang_pos : 0 < δ_ang := by positivity
  set Δ_min : ℕ := ⌊x ^ ((1 : ℝ) / 4 - δ / 2)⌋₊
  set P₀ := P0Clean x
  set r := rBonf x
  have hr : Even r := rBonf_even x
  have hD0_ge_rpow : x ^ ((1 : ℝ) / 4 + δ) / 2 ≤ (D₀ : ℝ) := by
    have hfl : x ^ ((1 : ℝ) / 4 + δ) - 1 < (⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hge2 : 2 ≤ x ^ ((1 : ℝ) / 4 + δ) := by
      have h1 := hX3 x hx3
      have h2 : x ^ ((1 : ℝ) / 8) ≤ x ^ ((1 : ℝ) / 4 + δ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h3 : 16 ≤ 16 * (Real.log x) ^ 2 := by nlinarith
      linarith
    have hD0R : (⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hD₀_fl
    linarith
  have hD0_ge4 : 4 ≤ D₀ := by
    have h1 := hX3 x hx3
    have h2 : x ^ ((1 : ℝ) / 8) ≤ x ^ ((1 : ℝ) / 4 + δ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h3 : 16 ≤ 16 * (Real.log x) ^ 2 := by nlinarith
    have h4 : (4 : ℝ) ≤ (D₀ : ℝ) := by linarith
    exact_mod_cast h4
  have hD0_ge1 : 1 ≤ D₀ := by omega
  have hD1_le_rpow : (D₁ : ℝ) ≤ x ^ ((1 : ℝ) / 2 - δ) :=
    le_trans (by exact_mod_cast hD₁_hi) (Nat.floor_le (by positivity))
  have hDM_hi_R : (D₁ : ℝ) * (M₁ : ℝ) ≤ x := by
    have h1 : ((D₁ * M₁ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hDM_hi
    push_cast at h1; exact h1.trans (Nat.floor_le hx_pos.le)
  have hM0_ge4 : 4 ≤ M₀ := by
    have h1 : x / (2 * (Real.log x) ^ 8) ≤ (D₁ : ℝ) * (M₀ : ℝ) :=
      hDM_lo.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hD₀₁) (by positivity))
    have h2 : x / (2 * (Real.log x) ^ 8 * x ^ ((1 : ℝ) / 2 - δ)) ≤ (M₀ : ℝ) := by
      have hD1p : 0 < (D₁ : ℝ) := by exact_mod_cast (by omega : 0 < D₁)
      rw [div_le_iff₀ (by positivity)]
      calc x ≤ 2 * (Real.log x) ^ 8 * ((D₁ : ℝ) * (M₀ : ℝ)) := by
            have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (Real.log x) ^ 8)).mp h1; linarith
        _ ≤ 2 * (Real.log x) ^ 8 * (x ^ ((1 : ℝ) / 2 - δ) * (M₀ : ℝ)) := by gcongr
        _ = (M₀ : ℝ) * (2 * (Real.log x) ^ 8 * x ^ ((1 : ℝ) / 2 - δ)) := by ring
    have h3 := hX2 x hx2
    have h4 : 8 * (Real.log x) ^ 8 ≤ x ^ ((1 : ℝ) / 2) := by
      have hle : (Real.log x) ^ 8 ≤ (Real.log x) ^ 10 := pow_le_pow_right₀ hlog_ge1 (by norm_num)
      nlinarith [show (0 : ℝ) ≤ (Real.log x) ^ 8 by positivity]
    have h5 : 4 * (2 * (Real.log x) ^ 8 * x ^ ((1 : ℝ) / 2 - δ)) ≤ x := by
      have hxp : x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2 - δ) ≤ x := by
        rw [← Real.rpow_add hx_pos]
        calc x ^ ((1 : ℝ) / 2 + ((1 : ℝ) / 2 - δ)) ≤ x ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = x := Real.rpow_one x
      nlinarith [Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 2 - δ)]
    have hM0R : (4 : ℝ) ≤ (M₀ : ℝ) := by
      have : (4 : ℝ) ≤ x / (2 * (Real.log x) ^ 8 * x ^ ((1 : ℝ) / 2 - δ)) :=
        (le_div_iff₀ (by positivity)).mpr h5
      linarith
    exact_mod_cast hM0R
  have h2k_le : (2 ^ k : ℝ) ≤ 2 * (Real.log x) ^ 24 := by
    have hk_le : (k : ℝ) ≤ 24 * Real.log (Real.log x) / Real.log 2 + 1 := by
      have h1 : (k : ℝ) ≤ (twoAdicCutoffK x : ℝ) := by exact_mod_cast hk
      unfold twoAdicCutoffK at h1
      have harg_nn : 0 ≤ 24 * Real.log (Real.log x) / Real.log 2 :=
        div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hlog_ge1)) (Real.log_pos (by norm_num)).le
      linarith [Nat.ceil_lt_add_one harg_nn]
    calc (2 ^ k : ℝ) = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
      _ ≤ (2 : ℝ) ^ (24 * Real.log (Real.log x) / Real.log 2 + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
      _ = (2 : ℝ) ^ (24 * Real.log (Real.log x) / Real.log 2) * 2 := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]
      _ = 2 * (Real.log x) ^ 24 := by
          rw [mul_comm, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
          have harg : Real.log 2 * (24 * Real.log (Real.log x) / Real.log 2) =
              24 * Real.log (Real.log x) := by field_simp [hl2]
          rw [harg, mul_comm 24, ← Real.rpow_def_of_pos hlog_pos]; norm_cast
  have h4k_le : (4 ^ k : ℝ) ≤ 4 * (Real.log x) ^ 48 := by
    have h4eq : (4 ^ k : ℝ) = (2 ^ k : ℝ) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4eq]
    calc (2 ^ k : ℝ) ^ 2 ≤ (2 * (Real.log x) ^ 24) ^ 2 := pow_le_pow_left₀ (by positivity) h2k_le 2
      _ = 4 * (Real.log x) ^ 48 := by ring
  -- Uniform upper bound `Bw = Cd * (2 * x)^(δ/16)` on `bonfWeight P₀ r w`
  set Bw : ℝ := Cd * ((2 * (M₁ : ℝ)) ^ (δ / 16))
  have hBw_nn : 0 ≤ Bw := by positivity
  have hBw_w : ∀ w ∈ gDiskPrimary (M₀ / 2) (2 * M₁), bonfWeight P₀ r w ≤ Bw := fun w hw =>
    bonfWeight_le_on_gDiskPrimary hr (by omega : 2 ≤ M₀) hCd_pos (by positivity) hdiv_bd hw
  have hBw_le_x : Bw ≤ 2 * Cd * x ^ (δ / 16) := by
    have hM1_le_x : (M₁ : ℝ) ≤ x := by
      have h1 : (1 : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ D₁)
      nlinarith [show (0 : ℝ) ≤ (M₁ : ℝ) by positivity]
    have h2_pow : (2 : ℝ) ^ (δ / 16) ≤ 2 := by
      calc (2 : ℝ) ^ (δ / 16) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    calc Bw = Cd * ((2 : ℝ) ^ (δ / 16) * (M₁ : ℝ) ^ (δ / 16)) := by
          dsimp only [Bw]; rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
      _ ≤ Cd * (2 * x ^ (δ / 16)) := by
          gcongr
      _ = 2 * Cd * x ^ (δ / 16) := by ring
  have hexp := clean_dispersion_le_bonfPair_expand (P₀ := P₀) (r := r) (k := k) (D₀ := D₀) (D₁ := D₁)
    (M₀ := M₀) (M₁ := M₁) (δ_ang := δ_ang) hr α
  set AllPairs := gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁
  set SmallPairs := AllPairs.filter (fun zz => |gCross zz.1 zz.2| ≤ (Δ_min : ℤ))
  set OffAll := AllPairs.filter (fun zz => (Δ_min : ℤ) < |gCross zz.1 zz.2|)
  set OffPos := AllPairs.filter (fun zz => (Δ_min : ℤ) < |gCross zz.1 zz.2| ∧
      0 < zz.1.re * zz.2.re + zz.1.im * zz.2.im)
  have hoff_eq :
      (∑ zz ∈ OffAll, α zz.1.norm.toNat * α zz.2.norm.toNat *
        (bonfPairS2 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 -
         2 * bonfPairS1 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 +
         bonfPairS0 P₀ r k δ_ang M₀ M₁ zz.1 zz.2)) =
      ∑ zz ∈ OffPos, α zz.1.norm.toNat * α zz.2.norm.toNat *
        (bonfPairS2 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 -
         2 * bonfPairS1 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 +
         bonfPairS0 P₀ r k δ_ang M₀ M₁ zz.1 zz.2) := by
    have hsub : OffPos ⊆ OffAll := fun zz hzz => by
      rcases Finset.mem_filter.mp hzz with ⟨h1, h2, _⟩
      exact Finset.mem_filter.mpr ⟨h1, h2⟩
    symm
    refine Finset.sum_subset hsub fun zz hzz hnot => ?_
    have hdot : zz.1.re * zz.2.re + zz.1.im * zz.2.im ≤ 0 := by
      by_contra hpos
      apply hnot
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzz).1, (Finset.mem_filter.mp hzz).2, by omega⟩
    rcases bonfPair_eq_zero_of_dot_nonpos (P₀ := P₀) (r := r) (k := k) (δ_ang := δ_ang) (M₁ := M₁)
      (by omega : 2 ≤ M₀) hdot with ⟨h2z, h1z, h0z⟩
    rw [h2z, h1z, h0z]; ring
  have hsplit : (∑ zz ∈ AllPairs, α zz.1.norm.toNat * α zz.2.norm.toNat *
        (bonfPairS2 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 -
         2 * bonfPairS1 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 +
         bonfPairS0 P₀ r k δ_ang M₀ M₁ zz.1 zz.2)) =
      (∑ zz ∈ SmallPairs, α zz.1.norm.toNat * α zz.2.norm.toNat *
        (bonfPairS2 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 -
         2 * bonfPairS1 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 +
         bonfPairS0 P₀ r k δ_ang M₀ M₁ zz.1 zz.2)) +
      (∑ zz ∈ OffPos, α zz.1.norm.toNat * α zz.2.norm.toNat *
        (bonfPairS2 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 -
         2 * bonfPairS1 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 +
         bonfPairS0 P₀ r k δ_ang M₀ M₁ zz.1 zz.2)) := by
    rw [← hoff_eq, ← Finset.sum_filter_add_sum_filter_not AllPairs (fun zz => |gCross zz.1 zz.2| ≤ (Δ_min : ℤ))]
    congr 1; apply Finset.sum_congr _ (fun _ _ => rfl); ext zz; simp [OffAll, not_le]
  -- Bound `SmallPairs` by `(1/8) * (D₁ * √x / (576 * (log x)^42))`
  have hsmall_le : (∑ zz ∈ SmallPairs, α zz.1.norm.toNat * α zz.2.norm.toNat *
        (bonfPairS2 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 -
         2 * bonfPairS1 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 +
         bonfPairS0 P₀ r k δ_ang M₀ M₁ zz.1 zz.2)) ≤
      (1 / 8 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42)) := by
    have htri : (∑ zz ∈ SmallPairs, α zz.1.norm.toNat * α zz.2.norm.toNat *
          (bonfPairS2 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 -
           2 * bonfPairS1 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 +
           bonfPairS0 P₀ r k δ_ang M₀ M₁ zz.1 zz.2)) ≤
        (∑ zz ∈ SmallPairs, bonfPairS2 P₀ r k δ_ang M₀ M₁ zz.1 zz.2) +
        2 * (∑ zz ∈ SmallPairs, bonfPairS1 P₀ r k δ_ang M₀ M₁ zz.1 zz.2) +
        (∑ zz ∈ SmallPairs, bonfPairS0 P₀ r k δ_ang M₀ M₁ zz.1 zz.2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun zz _ => ?_
      have hαp : |α zz.1.norm.toNat * α zz.2.norm.toNat| ≤ 1 := by
        rw [abs_mul]; exact mul_le_one₀ (hα _) (abs_nonneg _) (hα _)
      have h0 := bonfPairS0_nonneg (P₀ := P₀) (k := k) hr δ_ang M₀ M₁ zz.1 zz.2
      have h1 := bonfPairS1_nonneg (P₀ := P₀) (k := k) hr δ_ang M₀ M₁ zz.1 zz.2
      have h2 := bonfPairS2_nonneg (P₀ := P₀) (k := k) hr δ_ang M₀ M₁ zz.1 zz.2
      have habs : |bonfPairS2 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 -
          2 * bonfPairS1 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 +
          bonfPairS0 P₀ r k δ_ang M₀ M₁ zz.1 zz.2| ≤
          bonfPairS2 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 +
          2 * bonfPairS1 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 +
          bonfPairS0 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 := by
        rw [abs_le]; constructor <;> linarith
      calc α zz.1.norm.toNat * α zz.2.norm.toNat * _
          ≤ |α zz.1.norm.toNat * α zz.2.norm.toNat * _| := le_abs_self _
        _ = |α zz.1.norm.toNat * α zz.2.norm.toNat| * |_| := abs_mul _ _
        _ ≤ 1 * _ := mul_le_mul hαp habs (abs_nonneg _) (by norm_num)
        _ = _ := one_mul _
    have hΔmin_le : (Δ_min : ℝ) ≤ x ^ ((1 : ℝ) / 4 - δ / 2) := Nat.floor_le (by positivity)
    have hΔmin_ge1 : 1 ≤ Δ_min := by
      apply Nat.le_floor
      have h1 := hX3 x hx3
      have h2 : x ^ ((1 : ℝ) / 8) ≤ x ^ ((1 : ℝ) / 4 - δ / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h3 : 16 ≤ 16 * (Real.log x) ^ 2 := by nlinarith
      linarith
    have hcard_small : (SmallPairs.card : ℝ) ≤ 270 * (D₁ : ℝ) * (Δ_min : ℝ) := by
      have hmaps : ∀ zz ∈ SmallPairs, gCross zz.1 zz.2 ∈ Finset.Icc (-(Δ_min : ℤ)) (Δ_min : ℤ) :=
        fun zz hzz => Finset.mem_Icc.mpr (abs_le.mp (Finset.mem_filter.mp hzz).2)
      rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
      calc ∑ c ∈ Finset.Icc (-(Δ_min : ℤ)) (Δ_min : ℤ), ((SmallPairs.filter (fun zz => gCross zz.1 zz.2 = c)).card : ℝ)
          ≤ ∑ _c ∈ Finset.Icc (-(Δ_min : ℤ)) (Δ_min : ℤ), (90 * (D₁ : ℝ)) := by
            refine Finset.sum_le_sum fun c _ => ?_
            have hsub : SmallPairs.filter (fun zz => gCross zz.1 zz.2 = c) ⊆
                AllPairs.filter (fun zz => gCross zz.1 zz.2 = c) :=
              fun zz hzz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hzz).1).1,
                (Finset.mem_filter.mp hzz).2⟩
            exact (by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans
              (card_gCross_eq_le hD0_ge1 hD₀₁ hD₁2 c)
        _ = (((Finset.Icc (-(Δ_min : ℤ)) (Δ_min : ℤ)).card : ℕ) : ℝ) * (90 * (D₁ : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * (Δ_min : ℝ)) * (90 * (D₁ : ℝ)) := by
            gcongr; rw [Int.card_Icc]; have : ((Δ_min : ℤ) + 1 - -(Δ_min : ℤ)).toNat ≤ 3 * Δ_min := by omega
            exact_mod_cast this
        _ = 270 * (D₁ : ℝ) * (Δ_min : ℝ) := by ring
    have hsqrt_MD0 : Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) ≤ 2 * Real.sqrt x / (D₁ : ℝ) := by
      have hD0p : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD0_ge1
      have hD1p : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (by omega : 0 < D₁)
      have hD12R : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁2
      have h1 : (M₁ : ℝ) / (D₀ : ℝ) ≤ 4 * x / (D₁ : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ hD0p (by positivity)]
        calc (M₁ : ℝ) * (D₁ : ℝ) ^ 2 = ((D₁ : ℝ) * (M₁ : ℝ)) * (D₁ : ℝ) := by ring
          _ ≤ x * (2 * (D₀ : ℝ)) := mul_le_mul hDM_hi_R hD12R (Nat.cast_nonneg _) hx_pos.le
          _ ≤ 4 * x * (D₀ : ℝ) := by nlinarith
      calc Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) ≤ Real.sqrt (4 * x / (D₁ : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 2 * Real.sqrt x / (D₁ : ℝ) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hD1p.le]; norm_num
    have hD1_le_sqrt : (D₁ : ℝ) ≤ Real.sqrt x := by
      rw [Real.sqrt_eq_rpow]
      exact hD1_le_rpow.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have hratio_ge1 : (1 : ℝ) ≤ 2 * Real.sqrt x / (D₁ : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < D₁) : (0 : ℝ) < (D₁ : ℝ))]; linarith
    have h2MD_rpow : (2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) ≤ 2 * x ^ ((1 : ℝ) / 4) := by
      have h1 : 2 * (M₁ : ℝ) * (D₁ : ℝ) ≤ 2 * x := by linarith
      calc (2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) ≤ (2 * x) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := Real.mul_rpow (by norm_num) hx_pos.le
        _ ≤ 2 * x ^ ((1 : ℝ) / 4) := by
            have h24 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
              calc (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 2 := Real.rpow_one 2
            gcongr
    have hD1_ge_rpow : x ^ ((1 : ℝ) / 4 + δ) / 2 ≤ (D₁ : ℝ) :=
      hD0_ge_rpow.trans (by exact_mod_cast hD₀₁)
    -- Bound S0 on SmallPairs
    have hS0_small : ∑ zz ∈ SmallPairs, bonfPairS0 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 ≤
        (1 / 32 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42)) := by
      have hpt : ∀ zz ∈ SmallPairs, bonfPairS0 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 ≤
          Bw * (2304 * (Real.log x) ^ 92 * Real.sqrt x / (D₁ : ℝ)) := by
        intro zz hzz
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hzz).1 with ⟨hz1, hz2⟩
        refine (bonfPairS0_le_pointwise hδ_ang_pos hD0_ge1 hM0_ge4 hM₀₁ hM₁2 hBw_w hBw_nn hr hz1 hz2).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hBw_nn
        have hinv : (4 ^ k : ℝ) / δ_ang ≤ 4 * (Real.log x) ^ 92 := by
          dsimp only [δ_ang]; rw [div_div_eq_mul_div, div_one]
          calc (4 ^ k : ℝ) * (Real.log x) ^ 44 ≤ (4 * (Real.log x) ^ 48) * (Real.log x) ^ 44 :=
                mul_le_mul_of_nonneg_right h4k_le (by positivity)
            _ = 4 * (Real.log x) ^ 92 := by ring
        calc 288 * (4 ^ k : ℝ) / δ_ang * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))
            = 288 * ((4 ^ k : ℝ) / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by ring
          _ ≤ 288 * (4 * (Real.log x) ^ 92) * (2 * Real.sqrt x / (D₁ : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hinv (by norm_num)) hsqrt_MD0 (Real.sqrt_nonneg _) (by positivity)
          _ = 2304 * (Real.log x) ^ 92 * Real.sqrt x / (D₁ : ℝ) := by ring
      have hX1_x := hX1 x hx1
      have hD1p : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (by omega : 0 < D₁)
      have hsum_le : ∑ zz ∈ SmallPairs, bonfPairS0 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 ≤
          (270 * (D₁ : ℝ) * x ^ ((1 : ℝ) / 4 - δ / 2)) *
            ((2 * Cd * x ^ (δ / 16)) * (2304 * (Real.log x) ^ 92 * Real.sqrt x / (D₁ : ℝ))) := by
        calc ∑ zz ∈ SmallPairs, bonfPairS0 P₀ r k δ_ang M₀ M₁ zz.1 zz.2
            ≤ (SmallPairs.card : ℝ) * (Bw * (2304 * (Real.log x) ^ 92 * Real.sqrt x / (D₁ : ℝ))) :=
              (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
          _ ≤ (270 * (D₁ : ℝ) * (Δ_min : ℝ)) * (Bw * (2304 * (Real.log x) ^ 92 * Real.sqrt x / (D₁ : ℝ))) := by gcongr
          _ ≤ (270 * (D₁ : ℝ) * x ^ ((1 : ℝ) / 4 - δ / 2)) *
                ((2 * Cd * x ^ (δ / 16)) * (2304 * (Real.log x) ^ 92 * Real.sqrt x / (D₁ : ℝ))) := by gcongr
      refine hsum_le.trans ?_
      have hsimp : (270 * (D₁ : ℝ) * x ^ ((1 : ℝ) / 4 - δ / 2)) *
            ((2 * Cd * x ^ (δ / 16)) * (2304 * (Real.log x) ^ 92 * Real.sqrt x / (D₁ : ℝ))) =
          1244160 * Cd * (Real.log x) ^ 92 * (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 16)) * Real.sqrt x := by
        field_simp [hD1p.ne']; ring
      rw [hsimp]
      have hpow : x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 16) * x ^ (δ / 8) ≤ x ^ ((1 : ℝ) / 4 + δ) := by
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hcoef : 2 * 32 * 576 * (1244160 * Cd) * (Real.log x) ^ 134 ≤ x ^ (δ / 8) := by
        have hl : (Real.log x) ^ 134 ≤ (Real.log x) ^ 160 := pow_le_pow_right₀ hlog_ge1 (by norm_num)
        have hC : 2 * 32 * 576 * (1244160 * Cd) ≤ 10 ^ 14 * (Cd ^ 3 + 1) := by
          have hCd1 : Cd ≤ Cd ^ 3 + 1 := by nlinarith only [sq_nonneg (Cd - 1), hCd_pos]
          nlinarith only [hCd1, hCd_pos]
        calc 2 * 32 * 576 * (1244160 * Cd) * (Real.log x) ^ 134
            ≤ (10 ^ 14 * (Cd ^ 3 + 1)) * (Real.log x) ^ 160 := mul_le_mul hC hl (by positivity) (by positivity)
          _ ≤ x ^ (δ / 8) := hX1_x
      rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < 576 * (Real.log x) ^ 42)]
      have h134 : (Real.log x) ^ 92 * (Real.log x) ^ 42 = (Real.log x) ^ 134 := by ring
      calc 1244160 * Cd * (Real.log x) ^ 92 * (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 16)) * Real.sqrt x *
              (576 * (Real.log x) ^ 42)
          = (1 / 64 : ℝ) * (2 * 32 * 576 * (1244160 * Cd) * ((Real.log x) ^ 92 * (Real.log x) ^ 42)) *
              (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 16)) * Real.sqrt x := by ring
        _ ≤ (1 / 64 : ℝ) * x ^ (δ / 8) * (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 16)) * Real.sqrt x := by
            rw [h134]; gcongr
        _ = (1 / 64 : ℝ) * (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 16) * x ^ (δ / 8)) * Real.sqrt x := by ring
        _ ≤ (1 / 64 : ℝ) * x ^ ((1 : ℝ) / 4 + δ) * Real.sqrt x := by gcongr
        _ ≤ (1 / 32 : ℝ) * ((D₁ : ℝ) * Real.sqrt x) := by nlinarith only [hD1_ge_rpow, Real.sqrt_nonneg x]
    -- Bound 2 * S1 on SmallPairs
    have hS1_small : 2 * (∑ zz ∈ SmallPairs, bonfPairS1 P₀ r k δ_ang M₀ M₁ zz.1 zz.2) ≤
        (1 / 32 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42)) := by
      have hpt : ∀ zz ∈ SmallPairs, bonfPairS1 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 ≤
          Bw * (1536 * (Real.log x) ^ 46 * Real.sqrt x / (D₁ : ℝ)) := by
        intro zz hzz
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hzz).1 with ⟨hz1, hz2⟩
        refine (bonfPairS1_le_pointwise hδ_ang_pos hD0_ge1 hD₀₁ hM0_ge4 hM₀₁ hM₁2 hBw_w hBw_nn hr hz1 hz2).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hBw_nn
        have hsqrt_inv : (2 ^ k : ℝ) / Real.sqrt δ_ang ≤ 2 * (Real.log x) ^ 46 := by
          dsimp only [δ_ang]
          have hsq : Real.sqrt (1 / (Real.log x) ^ 44) = 1 / (Real.log x) ^ 22 := by
            rw [Real.sqrt_div (by norm_num), Real.sqrt_one,
                show (Real.log x) ^ 44 = ((Real.log x) ^ 22) ^ 2 by ring, Real.sqrt_sq (by positivity)]
          rw [hsq, div_div_eq_mul_div, div_one]
          calc (2 ^ k : ℝ) * (Real.log x) ^ 22 ≤ (2 * (Real.log x) ^ 24) * (Real.log x) ^ 22 :=
                mul_le_mul_of_nonneg_right h2k_le (by positivity)
            _ = 2 * (Real.log x) ^ 46 := by ring
        have hratio_4 : (2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) / ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) ≤ 2 := by
          have h1 : 2 * (M₁ : ℝ) * (D₁ : ℝ) ≤ 4 * ((M₁ : ℝ) * (D₀ : ℝ)) := by
            have hD12R : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁2
            nlinarith [show (0 : ℝ) ≤ (M₁ : ℝ) by positivity]
          have h2 : (2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) ≤ (4 : ℝ) ^ ((1 : ℝ) / 4) * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) := by
            rw [← Real.mul_rpow (by norm_num) (by positivity)]
            exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
          have h4 : (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
            calc (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ (4 : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = Real.sqrt 4 := (Real.sqrt_eq_rpow 4).symm
              _ = 2 := by norm_num
          have hMD0p : 0 < ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) :=
            Real.rpow_pos_of_pos (mul_pos (by exact_mod_cast (by omega : 0 < M₁)) (by exact_mod_cast hD0_ge1)) _
          rw [div_le_iff₀ hMD0p]
          exact h2.trans (mul_le_mul_of_nonneg_right h4 hMD0p.le)
        have hbr : Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1 ≤ 4 * Real.sqrt x / (D₁ : ℝ) := by
          have h42 : 4 * Real.sqrt x / (D₁ : ℝ) = 2 * Real.sqrt x / (D₁ : ℝ) + 2 * Real.sqrt x / (D₁ : ℝ) := by ring
          linarith only [hsqrt_MD0, hratio_ge1, h42]
        calc 96 * (2 ^ k : ℝ) / Real.sqrt δ_ang *
              ((2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) / ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) *
              (Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1)
            = 96 * ((2 ^ k : ℝ) / Real.sqrt δ_ang) *
              ((2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) / ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) *
              (Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1) := by ring
          _ ≤ 96 * (2 * (Real.log x) ^ 46) * 2 * (4 * Real.sqrt x / (D₁ : ℝ)) := by gcongr
          _ = 1536 * (Real.log x) ^ 46 * Real.sqrt x / (D₁ : ℝ) := by ring
      have hX1_x := hX1 x hx1
      have hD1p : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (by omega : 0 < D₁)
      have hsum_le : 2 * (∑ zz ∈ SmallPairs, bonfPairS1 P₀ r k δ_ang M₀ M₁ zz.1 zz.2) ≤
          2 * ((270 * (D₁ : ℝ) * x ^ ((1 : ℝ) / 4 - δ / 2)) *
            ((2 * Cd * x ^ (δ / 16)) * (1536 * (Real.log x) ^ 46 * Real.sqrt x / (D₁ : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        calc ∑ zz ∈ SmallPairs, bonfPairS1 P₀ r k δ_ang M₀ M₁ zz.1 zz.2
            ≤ (SmallPairs.card : ℝ) * (Bw * (1536 * (Real.log x) ^ 46 * Real.sqrt x / (D₁ : ℝ))) :=
              (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
          _ ≤ (270 * (D₁ : ℝ) * (Δ_min : ℝ)) * (Bw * (1536 * (Real.log x) ^ 46 * Real.sqrt x / (D₁ : ℝ))) := by gcongr
          _ ≤ _ := by gcongr
      refine hsum_le.trans ?_
      have hsimp : 2 * ((270 * (D₁ : ℝ) * x ^ ((1 : ℝ) / 4 - δ / 2)) *
            ((2 * Cd * x ^ (δ / 16)) * (1536 * (Real.log x) ^ 46 * Real.sqrt x / (D₁ : ℝ)))) =
          1658880 * Cd * (Real.log x) ^ 46 * (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 16)) * Real.sqrt x := by
        field_simp [hD1p.ne']; ring
      rw [hsimp]
      have hpow : x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 16) * x ^ (δ / 8) ≤ x ^ ((1 : ℝ) / 4 + δ) := by
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hcoef : 2 * 32 * 576 * (1658880 * Cd) * (Real.log x) ^ 88 ≤ x ^ (δ / 8) := by
        have hl : (Real.log x) ^ 88 ≤ (Real.log x) ^ 160 := pow_le_pow_right₀ hlog_ge1 (by norm_num)
        have hC : 2 * 32 * 576 * (1658880 * Cd) ≤ 10 ^ 14 * (Cd ^ 3 + 1) := by
          have hCd1 : Cd ≤ Cd ^ 3 + 1 := by nlinarith only [sq_nonneg (Cd - 1), hCd_pos]
          nlinarith only [hCd1, hCd_pos]
        calc _ ≤ (10 ^ 14 * (Cd ^ 3 + 1)) * (Real.log x) ^ 160 := mul_le_mul hC hl (by positivity) (by positivity)
          _ ≤ x ^ (δ / 8) := hX1_x
      rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < 576 * (Real.log x) ^ 42)]
      have h88 : (Real.log x) ^ 46 * (Real.log x) ^ 42 = (Real.log x) ^ 88 := by ring
      calc 1658880 * Cd * (Real.log x) ^ 46 * (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 16)) * Real.sqrt x *
              (576 * (Real.log x) ^ 42)
          = (1 / 64 : ℝ) * (2 * 32 * 576 * (1658880 * Cd) * ((Real.log x) ^ 46 * (Real.log x) ^ 42)) *
              (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 16)) * Real.sqrt x := by ring
        _ ≤ (1 / 64 : ℝ) * x ^ (δ / 8) * (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 16)) * Real.sqrt x := by
            rw [h88]; gcongr
        _ = (1 / 64 : ℝ) * (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 16) * x ^ (δ / 8)) * Real.sqrt x := by ring
        _ ≤ (1 / 64 : ℝ) * x ^ ((1 : ℝ) / 4 + δ) * Real.sqrt x := by gcongr
        _ ≤ (1 / 32 : ℝ) * ((D₁ : ℝ) * Real.sqrt x) := by nlinarith only [hD1_ge_rpow, Real.sqrt_nonneg x]
    -- Bound S2 on SmallPairs (split into Δ = 0 diagonal and 1 ≤ |Δ| ≤ Δ_min)
    have hS2_small : ∑ zz ∈ SmallPairs, bonfPairS2 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 ≤
        (1 / 16 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42)) := by
      set DiagPairs := SmallPairs.filter (fun zz => gCross zz.1 zz.2 = 0)
      set NonZeroSmall := SmallPairs.filter (fun zz => gCross zz.1 zz.2 ≠ 0)
      have hsp2 : ∑ zz ∈ SmallPairs, bonfPairS2 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 =
          (∑ zz ∈ DiagPairs, bonfPairS2 P₀ r k δ_ang M₀ M₁ zz.1 zz.2) +
          (∑ zz ∈ NonZeroSmall, bonfPairS2 P₀ r k δ_ang M₀ M₁ zz.1 zz.2) :=
        (Finset.sum_filter_add_sum_filter_not SmallPairs (fun zz => gCross zz.1 zz.2 = 0) _).symm
      rw [hsp2]
      have hD1p : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (by omega : 0 < D₁)
      have hX1_x := hX1 x hx1
      -- Part A: Δ = 0 diagonal
      have hDiag : ∑ zz ∈ DiagPairs, bonfPairS2 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 ≤
          (1 / 32 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42)) := by
        have hcard_diag : (DiagPairs.card : ℝ) ≤ 90 * (D₁ : ℝ) := by
          have hsub : DiagPairs ⊆ AllPairs.filter (fun zz => gCross zz.1 zz.2 = 0) :=
            fun zz hzz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hzz).1).1,
              (Finset.mem_filter.mp hzz).2⟩
          exact (by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans
            (card_gCross_eq_le hD0_ge1 hD₀₁ hD₁2 0)
        have hpt : ∀ zz ∈ DiagPairs, bonfPairS2 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 ≤
            Bw * (192 * x ^ ((1 : ℝ) / 4) * Real.sqrt x / (D₁ : ℝ)) := by
          intro zz hzz
          have hz1 : zz.1 ∈ gBoxAll D₀ D₁ :=
            (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hzz).1).1).1
          refine (bonfPairS2_le_trivial hD0_ge1 hD₀₁ (by omega) hBw_w hBw_nn hr hz1).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ hBw_nn
          have hbr : Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1 ≤ 4 * Real.sqrt x / (D₁ : ℝ) := by
            have h42 : 4 * Real.sqrt x / (D₁ : ℝ) = 2 * Real.sqrt x / (D₁ : ℝ) + 2 * Real.sqrt x / (D₁ : ℝ) := by ring
            linarith only [hsqrt_MD0, hratio_ge1, h42]
          calc 24 * ((2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) * (Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1)
              ≤ 24 * (2 * x ^ ((1 : ℝ) / 4)) * (4 * Real.sqrt x / (D₁ : ℝ)) := by gcongr
            _ = 192 * x ^ ((1 : ℝ) / 4) * Real.sqrt x / (D₁ : ℝ) := by ring
        have hsum_le : ∑ zz ∈ DiagPairs, bonfPairS2 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 ≤
            (90 * (D₁ : ℝ)) * ((2 * Cd * x ^ (δ / 16)) * (192 * x ^ ((1 : ℝ) / 4) * Real.sqrt x / (D₁ : ℝ))) := by
          calc ∑ zz ∈ DiagPairs, bonfPairS2 P₀ r k δ_ang M₀ M₁ zz.1 zz.2
              ≤ (DiagPairs.card : ℝ) * (Bw * (192 * x ^ ((1 : ℝ) / 4) * Real.sqrt x / (D₁ : ℝ))) :=
                (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
            _ ≤ _ := by gcongr
        refine hsum_le.trans ?_
        have hsimp : (90 * (D₁ : ℝ)) * ((2 * Cd * x ^ (δ / 16)) * (192 * x ^ ((1 : ℝ) / 4) * Real.sqrt x / (D₁ : ℝ))) =
            34560 * Cd * (x ^ ((1 : ℝ) / 4) * x ^ (δ / 16)) * Real.sqrt x := by
          field_simp [hD1p.ne']; ring
        rw [hsimp]
        have hpow : x ^ ((1 : ℝ) / 4) * x ^ (δ / 16) * x ^ (δ / 8) ≤ x ^ ((1 : ℝ) / 4 + δ) := by
          rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have hcoef : 2 * 32 * 576 * (34560 * Cd) * (Real.log x) ^ 42 ≤ x ^ (δ / 8) := by
          have hl : (Real.log x) ^ 42 ≤ (Real.log x) ^ 160 := pow_le_pow_right₀ hlog_ge1 (by norm_num)
          have hC : 2 * 32 * 576 * (34560 * Cd) ≤ 10 ^ 14 * (Cd ^ 3 + 1) := by
            have hCd1 : Cd ≤ Cd ^ 3 + 1 := by nlinarith only [sq_nonneg (Cd - 1), hCd_pos]
            nlinarith only [hCd1, hCd_pos]
          calc _ ≤ (10 ^ 14 * (Cd ^ 3 + 1)) * (Real.log x) ^ 160 := mul_le_mul hC hl (by positivity) (by positivity)
            _ ≤ x ^ (δ / 8) := hX1_x
        rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < 576 * (Real.log x) ^ 42)]
        calc 34560 * Cd * (x ^ ((1 : ℝ) / 4) * x ^ (δ / 16)) * Real.sqrt x * (576 * (Real.log x) ^ 42)
            = (1 / 64 : ℝ) * (2 * 32 * 576 * (34560 * Cd) * (Real.log x) ^ 42) *
                (x ^ ((1 : ℝ) / 4) * x ^ (δ / 16)) * Real.sqrt x := by ring
          _ ≤ (1 / 64 : ℝ) * x ^ (δ / 8) * (x ^ ((1 : ℝ) / 4) * x ^ (δ / 16)) * Real.sqrt x := by gcongr
          _ = (1 / 64 : ℝ) * (x ^ ((1 : ℝ) / 4) * x ^ (δ / 16) * x ^ (δ / 8)) * Real.sqrt x := by ring
          _ ≤ (1 / 64 : ℝ) * x ^ ((1 : ℝ) / 4 + δ) * Real.sqrt x := by gcongr
          _ ≤ (1 / 32 : ℝ) * ((D₁ : ℝ) * Real.sqrt x) := by nlinarith only [hD1_ge_rpow, Real.sqrt_nonneg x]
      -- Part B: 1 ≤ |Δ| ≤ Δ_min
      have hNZ : ∑ zz ∈ NonZeroSmall, bonfPairS2 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 ≤
          (1 / 32 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42)) := by
        have hMD0_lo : x / (2 * (Real.log x) ^ 8) ≤ (M₁ : ℝ) * (D₀ : ℝ) := by
          calc x / (2 * (Real.log x) ^ 8) ≤ (D₀ : ℝ) * (M₀ : ℝ) := hDM_lo
            _ ≤ (D₀ : ℝ) * (M₁ : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hM₀₁) (Nat.cast_nonneg _)
            _ = (M₁ : ℝ) * (D₀ : ℝ) := mul_comm _ _
        have hMD0_r4 : x ^ ((1 : ℝ) / 4) / (2 * (Real.log x) ^ 2) ≤ ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) := by
          have h1 := Real.rpow_le_rpow (by positivity) hMD0_lo (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rw [Real.div_rpow hx_pos.le (by positivity), Real.mul_rpow (by norm_num) (by positivity),
              ← Real.rpow_natCast (Real.log x) 8, ← Real.rpow_mul hlog_pos.le] at h1
          norm_num at h1
          have h24 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
            calc (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          calc x ^ ((1 : ℝ) / 4) / (2 * (Real.log x) ^ 2)
              ≤ x ^ ((1 : ℝ) / 4) / ((2 : ℝ) ^ ((1 : ℝ) / 4) * (Real.log x) ^ 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right h24 (by positivity))
            _ ≤ ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) := h1
        have hpt : ∀ zz ∈ NonZeroSmall, bonfPairS2 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 ≤
            Bw * (6 * Cd ^ 2 * x ^ (δ / 8) *
              (256 * (Real.log x) ^ 72 * Real.sqrt x / (D₁ : ℝ) + 10 * x ^ ((1 : ℝ) / 4))) := by
          intro zz hzz
          rcases Finset.mem_filter.mp hzz with ⟨hsm, hne⟩
          rcases Finset.mem_filter.mp hsm with ⟨hpair, hle_min⟩
          rcases Finset.mem_product.mp hpair with ⟨hz1, hz2⟩
          set c := (gCross zz.1 zz.2).natAbs
          have hc_pos : 1 ≤ c := Int.natAbs_pos.mpr hne
          have hc_le_x : (c : ℝ) ≤ x := by
            have h1 : (c : ℤ) ≤ (Δ_min : ℤ) := by
              have := hle_min; dsimp only [c]; rwa [← Int.natCast_natAbs] at this
            have h2 : (c : ℝ) ≤ (Δ_min : ℝ) := by exact_mod_cast h1
            have h3 : x ^ ((1 : ℝ) / 4 - δ / 2) ≤ x := by
              calc x ^ ((1 : ℝ) / 4 - δ / 2) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
                _ = x := Real.rpow_one x
            linarith
          have hdiv_sq : (c.divisors.card : ℝ) ^ 2 ≤ Cd ^ 2 * x ^ (δ / 8) := by
            have h1 := hdiv_bd c hc_pos
            have h2 : (c : ℝ) ^ (δ / 16) ≤ x ^ (δ / 16) := Real.rpow_le_rpow (Nat.cast_nonneg _) hc_le_x (by positivity)
            have h3 : (c.divisors.card : ℝ) ≤ Cd * x ^ (δ / 16) := h1.trans (mul_le_mul_of_nonneg_left h2 hCd_pos.le)
            calc (c.divisors.card : ℝ) ^ 2 ≤ (Cd * x ^ (δ / 16)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2
              _ = Cd ^ 2 * (x ^ (δ / 16)) ^ 2 := by ring
              _ = Cd ^ 2 * x ^ (δ / 8) := by
                  rw [← Real.rpow_natCast (x ^ (δ / 16)) 2, ← Real.rpow_mul hx_pos.le]; congr 2; ring
          have hterm1 : 8 * (4 ^ k : ℝ) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) /
              ((D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) ≤
              128 * (Real.log x) ^ 72 * x ^ ((1 : ℝ) / 4) / (D₁ : ℝ) := by
            have hsq_del : Real.sqrt δ_ang = 1 / (Real.log x) ^ 22 := by
              dsimp only [δ_ang]
              rw [Real.sqrt_div (by norm_num), Real.sqrt_one,
                  show (Real.log x) ^ 44 = ((Real.log x) ^ 22) ^ 2 by ring, Real.sqrt_sq (by positivity)]
            have hD0_ge : (D₁ : ℝ) / 2 ≤ (D₀ : ℝ) := by
              have h1 : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁2
              linarith
            have hnum : 8 * (4 ^ k : ℝ) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) ≤
                32 * (Real.log x) ^ 48 * Real.sqrt x := by
              have hsq : Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) ≤ Real.sqrt x :=
                Real.sqrt_le_sqrt (by linarith)
              calc 8 * (4 ^ k : ℝ) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ))
                  ≤ 8 * (4 * (Real.log x) ^ 48) * Real.sqrt x :=
                    mul_le_mul (mul_le_mul_of_nonneg_left h4k_le (by norm_num)) hsq (Real.sqrt_nonneg _) (by positivity)
                _ = 32 * (Real.log x) ^ 48 * Real.sqrt x := by ring
            have hden : (D₁ : ℝ) * x ^ ((1 : ℝ) / 4) / (4 * (Real.log x) ^ 24) ≤
                (D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) := by
              rw [hsq_del]
              calc (D₁ : ℝ) * x ^ ((1 : ℝ) / 4) / (4 * (Real.log x) ^ 24)
                  = ((D₁ : ℝ) / 2) * (1 / (Real.log x) ^ 22) * (x ^ ((1 : ℝ) / 4) / (2 * (Real.log x) ^ 2)) := by
                    field_simp [hlog_pos.ne']; ring
                _ ≤ (D₀ : ℝ) * (1 / (Real.log x) ^ 22) * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) := by gcongr
            have hsqx : Real.sqrt x / x ^ ((1 : ℝ) / 4) = x ^ ((1 : ℝ) / 4) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx_pos]; norm_num
            calc 8 * (4 ^ k : ℝ) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) /
                  ((D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4))
                ≤ (32 * (Real.log x) ^ 48 * Real.sqrt x) / ((D₁ : ℝ) * x ^ ((1 : ℝ) / 4) / (4 * (Real.log x) ^ 24)) :=
                  div_le_div₀ (by positivity) hnum (by positivity) hden
              _ = 128 * (Real.log x) ^ 72 * (Real.sqrt x / x ^ ((1 : ℝ) / 4)) / (D₁ : ℝ) := by
                  field_simp [hD1p.ne', hlog_pos.ne', (by positivity : x ^ ((1 : ℝ) / 4) ≠ 0)]; ring
              _ = 128 * (Real.log x) ^ 72 * x ^ ((1 : ℝ) / 4) / (D₁ : ℝ) := by rw [hsqx]
          have hsqx_eq : x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) = Real.sqrt x := by
            rw [← Real.rpow_add hx_pos, Real.sqrt_eq_rpow]; norm_num
          refine (bonfPairS2_le_of_cross_ne_zero hδ_ang_pos hD0_ge1 hD₀₁ hM0_ge4 hM₀₁ hM₁2 hBw_w hBw_nn hr hz1 hz2 hne).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ hBw_nn
          have hbr2 : ((2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) *
                (8 * (4 ^ k : ℝ) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) /
                  ((D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) + 4) +
                (2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) ≤
              256 * (Real.log x) ^ 72 * Real.sqrt x / (D₁ : ℝ) + 10 * x ^ ((1 : ℝ) / 4) := by
            have hsum_in : 8 * (4 ^ k : ℝ) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) /
                  ((D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) + 4 ≤
                128 * (Real.log x) ^ 72 * x ^ ((1 : ℝ) / 4) / (D₁ : ℝ) + 4 := by
              linarith
            have hm1 : ((2 * (M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) *
                (8 * (4 ^ k : ℝ) * Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) /
                  ((D₀ : ℝ) * Real.sqrt δ_ang * ((M₁ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) + 4) ≤
                (2 * x ^ ((1 : ℝ) / 4)) * (128 * (Real.log x) ^ 72 * x ^ ((1 : ℝ) / 4) / (D₁ : ℝ) + 4) :=
              mul_le_mul h2MD_rpow hsum_in (by positivity) (by positivity)
            have hexp2 : (2 * x ^ ((1 : ℝ) / 4)) * (128 * (Real.log x) ^ 72 * x ^ ((1 : ℝ) / 4) / (D₁ : ℝ) + 4) +
                2 * x ^ ((1 : ℝ) / 4) =
                256 * (Real.log x) ^ 72 * Real.sqrt x / (D₁ : ℝ) + 10 * x ^ ((1 : ℝ) / 4) := by
              calc (2 * x ^ ((1 : ℝ) / 4)) * (128 * (Real.log x) ^ 72 * x ^ ((1 : ℝ) / 4) / (D₁ : ℝ) + 4) +
                    2 * x ^ ((1 : ℝ) / 4)
                  = 256 * (Real.log x) ^ 72 * (x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4)) / (D₁ : ℝ) +
                    10 * x ^ ((1 : ℝ) / 4) := by ring
                _ = 256 * (Real.log x) ^ 72 * Real.sqrt x / (D₁ : ℝ) + 10 * x ^ ((1 : ℝ) / 4) := by rw [hsqx_eq]
            linarith
          have h6 : 6 * (c.divisors.card : ℝ) ^ 2 ≤ 6 * Cd ^ 2 * x ^ (δ / 8) := by
            nlinarith only [hdiv_sq]
          exact mul_le_mul h6 hbr2 (by positivity) (by positivity)
        have hNZ_card : (NonZeroSmall.card : ℝ) ≤ 270 * (D₁ : ℝ) * x ^ ((1 : ℝ) / 4 - δ / 2) := by
          have h1 : (NonZeroSmall.card : ℝ) ≤ (SmallPairs.card : ℝ) :=
            by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
          exact h1.trans (hcard_small.trans (mul_le_mul_of_nonneg_left hΔmin_le (by positivity)))
        have hsum_le : ∑ zz ∈ NonZeroSmall, bonfPairS2 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 ≤
            (270 * (D₁ : ℝ) * x ^ ((1 : ℝ) / 4 - δ / 2)) *
              ((2 * Cd * x ^ (δ / 16)) *
                (6 * Cd ^ 2 * x ^ (δ / 8) *
                  (256 * (Real.log x) ^ 72 * Real.sqrt x / (D₁ : ℝ) + 10 * x ^ ((1 : ℝ) / 4)))) := by
          calc ∑ zz ∈ NonZeroSmall, bonfPairS2 P₀ r k δ_ang M₀ M₁ zz.1 zz.2
              ≤ (NonZeroSmall.card : ℝ) *
                  (Bw * (6 * Cd ^ 2 * x ^ (δ / 8) *
                    (256 * (Real.log x) ^ 72 * Real.sqrt x / (D₁ : ℝ) + 10 * x ^ ((1 : ℝ) / 4)))) :=
                (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
            _ ≤ _ := by gcongr
        refine hsum_le.trans ?_
        have hsplit_nz : (270 * (D₁ : ℝ) * x ^ ((1 : ℝ) / 4 - δ / 2)) *
              ((2 * Cd * x ^ (δ / 16)) *
                (6 * Cd ^ 2 * x ^ (δ / 8) *
                  (256 * (Real.log x) ^ 72 * Real.sqrt x / (D₁ : ℝ) + 10 * x ^ ((1 : ℝ) / 4)))) =
            829440 * Cd ^ 3 * (Real.log x) ^ 72 *
              (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 16) * x ^ (δ / 8)) * Real.sqrt x +
            32400 * Cd ^ 3 * (D₁ : ℝ) *
              (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 16) * x ^ (δ / 8) * x ^ ((1 : ℝ) / 4)) := by
          field_simp [hD1p.ne']; ring
        rw [hsplit_nz]
        have hNZ_t1 : 829440 * Cd ^ 3 * (Real.log x) ^ 72 *
              (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 16) * x ^ (δ / 8)) * Real.sqrt x ≤
            (1 / 64 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42)) := by
          have hpow : x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 16) * x ^ (δ / 8) * x ^ (δ / 8) ≤
              x ^ ((1 : ℝ) / 4 + δ) := by
            rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          have hcoef : 2 * 64 * 576 * (829440 * Cd ^ 3) * (Real.log x) ^ 114 ≤ x ^ (δ / 8) := by
            have hl : (Real.log x) ^ 114 ≤ (Real.log x) ^ 160 := pow_le_pow_right₀ hlog_ge1 (by norm_num)
            have hC : 2 * 64 * 576 * (829440 * Cd ^ 3) ≤ 10 ^ 14 * (Cd ^ 3 + 1) := by
              nlinarith only [pow_nonneg hCd_pos.le 3]
            calc _ ≤ (10 ^ 14 * (Cd ^ 3 + 1)) * (Real.log x) ^ 160 := mul_le_mul hC hl (by positivity) (by positivity)
              _ ≤ x ^ (δ / 8) := hX1_x
          rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < 576 * (Real.log x) ^ 42)]
          calc 829440 * Cd ^ 3 * (Real.log x) ^ 72 *
                (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 16) * x ^ (δ / 8)) * Real.sqrt x *
                (576 * (Real.log x) ^ 42)
              = (1 / 128 : ℝ) * (2 * 64 * 576 * (829440 * Cd ^ 3) * (Real.log x) ^ 114) *
                  (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 16) * x ^ (δ / 8)) * Real.sqrt x := by ring
            _ ≤ (1 / 128 : ℝ) * x ^ (δ / 8) *
                  (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 16) * x ^ (δ / 8)) * Real.sqrt x := by gcongr
            _ = (1 / 128 : ℝ) * (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 16) * x ^ (δ / 8) * x ^ (δ / 8)) *
                  Real.sqrt x := by ring
            _ ≤ (1 / 128 : ℝ) * x ^ ((1 : ℝ) / 4 + δ) * Real.sqrt x := by gcongr
            _ ≤ (1 / 64 : ℝ) * ((D₁ : ℝ) * Real.sqrt x) := by nlinarith only [hD1_ge_rpow, Real.sqrt_nonneg x]
        have hNZ_t2 : 32400 * Cd ^ 3 * (D₁ : ℝ) *
              (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 16) * x ^ (δ / 8) * x ^ ((1 : ℝ) / 4)) ≤
            (1 / 64 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42)) := by
          have hpow : x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 16) * x ^ (δ / 8) * x ^ ((1 : ℝ) / 4) * x ^ (δ / 8) ≤
              Real.sqrt x := by
            rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos,
                Real.sqrt_eq_rpow]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          have hcoef : 64 * 576 * (32400 * Cd ^ 3) * (Real.log x) ^ 42 ≤ x ^ (δ / 8) := by
            have hl : (Real.log x) ^ 42 ≤ (Real.log x) ^ 160 := pow_le_pow_right₀ hlog_ge1 (by norm_num)
            have hC : 64 * 576 * (32400 * Cd ^ 3) ≤ 10 ^ 14 * (Cd ^ 3 + 1) := by
              nlinarith only [pow_nonneg hCd_pos.le 3]
            calc _ ≤ (10 ^ 14 * (Cd ^ 3 + 1)) * (Real.log x) ^ 160 := mul_le_mul hC hl (by positivity) (by positivity)
              _ ≤ x ^ (δ / 8) := hX1_x
          rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < 576 * (Real.log x) ^ 42)]
          calc 32400 * Cd ^ 3 * (D₁ : ℝ) *
                (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 16) * x ^ (δ / 8) * x ^ ((1 : ℝ) / 4)) *
                (576 * (Real.log x) ^ 42)
              = (1 / 64 : ℝ) * (64 * 576 * (32400 * Cd ^ 3) * (Real.log x) ^ 42) *
                  (D₁ : ℝ) * (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 16) * x ^ (δ / 8) * x ^ ((1 : ℝ) / 4)) := by ring
            _ ≤ (1 / 64 : ℝ) * x ^ (δ / 8) *
                  (D₁ : ℝ) * (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 16) * x ^ (δ / 8) * x ^ ((1 : ℝ) / 4)) := by gcongr
            _ = (1 / 64 : ℝ) * (D₁ : ℝ) *
                  (x ^ ((1 : ℝ) / 4 - δ / 2) * x ^ (δ / 16) * x ^ (δ / 8) * x ^ ((1 : ℝ) / 4) * x ^ (δ / 8)) := by ring
            _ ≤ (1 / 64 : ℝ) * (D₁ : ℝ) * Real.sqrt x := by gcongr
            _ = (1 / 64 : ℝ) * ((D₁ : ℝ) * Real.sqrt x) := by ring
        linarith
      linarith
    linarith
  linarith [hexp, hsplit, hsmall_le]

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
