import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.GaussianFactorization
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.BasicSetup
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.JacobiBilinearCancellation

/-!
# Type II Gaussian Factorization, Cauchy-Schwarz Dispersion, and Linear Inversion

Implements the core algebraic-analytic dispersion engine for Stack A of the Friedlander-Iwaniec
(1998) Type II bilinear cancellation proof:

1. `bilinear_fiOddRep_eq_gaussian_sum`: exact bijection lifting any decoupled bilinear box sum
   `∑_{d ∈ [D₀, D₁]} ∑_{m ∈ [M₀, M₁]} α(d) β(m) fiOddRep(d * m)` to primary primitive
   Gaussian integers `w ∈ gBoxPrimary M₀ M₁` and primitive `z ∈ gBoxAll D₀ D₁` with `IsFIPair w z`.
2. `cauchy_dispersion_le` and `dispersion_sq_expand`: Cauchy-Schwarz elimination of `β(|w|^2)`
   against any smooth model `S_smooth(w)` with `card_gBoxPrimary_le : (gBoxPrimary M₀ M₁).card ≤ 9 * M₁`.
3. `collinear_isFIPair_eq` and `diagonal_dispersion_bound`: proves that collinear pairs
   (`gCross z₁ z₂ = 0`) collapse strictly to the diagonal `z₁ = z₂`, with total diagonal
   contribution `≤ C_diag * x^(3/4 + ε)` (giving `≪ M₁ * x^(3/4 + ε) ≪ x^(3/2 - δ/2)` whenever
   `M₁ ≤ x^(3/4 - δ)`).
4. `gaussian_pair_linear_inversion` and `pairCountFI_le_congruence_card`: for non-collinear
   `z₁, z₂` (`Δ = gCross z₁ z₂ ≠ 0`), uniquely inverts `Im(w z₁) = b₁²`, `Im(w z₂) = b₂²` into
   `Δ * w.re = b₁² z₂.re - b₂² z₁.re`, `Δ * w.im = b₂² z₁.im - b₁² z₂.im`, establishing
   injectivity of `w ↦ (b₁, b₂)` into the `Δ`-congruence box `[1, ⌊x^(1/4)⌋₊]²`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-! ### Section 1: Finite Gaussian Boxes and Exact Bijection for Bilinear `fiOddRep` Sums -/

/-- The cross product `Δ(z₁, z₂) = Im(star z₁ * z₂) = z₁.re * z₂.im - z₁.im * z₂.re`. -/
def gCross (z₁ z₂ : GaussianInt) : ℤ :=
  z₁.re * z₂.im - z₁.im * z₂.re

lemma gCross_eq_im_star_mul (z₁ z₂ : GaussianInt) :
    gCross z₁ z₂ = (star z₁ * z₂).im := by
  unfold gCross
  rw [gmul_im]
  change z₁.re * z₂.im - z₁.im * z₂.re = z₁.re * z₂.im + (-z₁.im) * z₂.re
  ring

/-- Bounding box of all Gaussian integers with norm at most `R`. -/
def gDisk (R : ℕ) : Finset GaussianInt :=
  let S : Finset ℤ := Finset.Icc (-(Nat.sqrt R : ℤ)) (Nat.sqrt R : ℤ)
  (S ×ˢ S).image (fun p => (⟨p.1, p.2⟩ : GaussianInt))

lemma mem_gDisk_of_norm_le {R : ℕ} {w : GaussianInt} (hle : w.norm ≤ (R : ℤ)) :
    w ∈ gDisk R := by
  unfold gDisk
  rw [Finset.mem_image]
  refine ⟨(w.re, w.im), ?_, by cases w; rfl⟩
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  have hnorm : w.re ^ 2 + w.im ^ 2 ≤ (R : ℤ) := by rwa [← gnorm_eq]
  have hre2 : w.re.natAbs ^ 2 ≤ R := by
    have h1 : (w.re.natAbs : ℤ) ^ 2 ≤ (R : ℤ) := by
      have : (w.re.natAbs : ℤ) ^ 2 = w.re ^ 2 := by exact_mod_cast Int.natAbs_sq w.re
      linarith [sq_nonneg w.im]
    exact_mod_cast h1
  have him2 : w.im.natAbs ^ 2 ≤ R := by
    have h1 : (w.im.natAbs : ℤ) ^ 2 ≤ (R : ℤ) := by
      have : (w.im.natAbs : ℤ) ^ 2 = w.im ^ 2 := by exact_mod_cast Int.natAbs_sq w.im
      linarith [sq_nonneg w.re]
    exact_mod_cast h1
  have hre_le : w.re.natAbs ≤ Nat.sqrt R := Nat.le_sqrt.mpr (by simpa [sq] using hre2)
  have him_le : w.im.natAbs ≤ Nat.sqrt R := Nat.le_sqrt.mpr (by simpa [sq] using him2)
  have hre_abs : |w.re| ≤ (Nat.sqrt R : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast hre_le
  have him_abs : |w.im| ≤ (Nat.sqrt R : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast him_le
  exact ⟨abs_le.mp hre_abs, abs_le.mp him_abs⟩

lemma card_gDisk_le (R : ℕ) (hR : 1 ≤ R) :
    (gDisk R).card ≤ 9 * R := by
  unfold gDisk
  set s := Nat.sqrt R
  have h1 : ((Finset.Icc (-(s : ℤ)) (s : ℤ) ×ˢ Finset.Icc (-(s : ℤ)) (s : ℤ)).image
      (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : GaussianInt))).card ≤
      (Finset.Icc (-(s : ℤ)) (s : ℤ) ×ˢ Finset.Icc (-(s : ℤ)) (s : ℤ)).card :=
    Finset.card_image_le
  have hcard_Icc : (Finset.Icc (-(s : ℤ)) (s : ℤ)).card = 2 * s + 1 := by
    rw [Int.card_Icc]; omega
  rw [Finset.card_product, hcard_Icc] at h1
  have hs_pos : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hs2 : s * s ≤ R := Nat.sqrt_le R
  have h2 : (2 * s + 1) * (2 * s + 1) ≤ 9 * (s * s) := by nlinarith
  exact h1.trans (h2.trans (Nat.mul_le_mul_left 9 hs2))

/-- Primary, primitive Gaussian integers with odd norm in `[M₀, M₁]`. -/
noncomputable def gBoxPrimary (M₀ M₁ : ℕ) : Finset GaussianInt := by
  letI := Classical.propDecidable
  exact (gDisk M₁).filter (fun w =>
    IsPrimary w ∧ IsPrimitive w ∧ Odd w.norm ∧
    (M₀ : ℤ) ≤ w.norm ∧ w.norm ≤ (M₁ : ℤ))

/-- Primitive Gaussian integers with odd norm in `[D₀, D₁]`. -/
noncomputable def gBoxAll (D₀ D₁ : ℕ) : Finset GaussianInt := by
  letI := Classical.propDecidable
  exact (gDisk D₁).filter (fun z =>
    IsPrimitive z ∧ Odd z.norm ∧
    (D₀ : ℤ) ≤ z.norm ∧ z.norm ≤ (D₁ : ℤ))

lemma mem_gBoxPrimary_iff {M₀ M₁ : ℕ} {w : GaussianInt} :
    w ∈ gBoxPrimary M₀ M₁ ↔
      IsPrimary w ∧ IsPrimitive w ∧ Odd w.norm ∧ (M₀ : ℤ) ≤ w.norm ∧ w.norm ≤ (M₁ : ℤ) := by
  unfold gBoxPrimary
  simp only [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨mem_gDisk_of_norm_le h.2.2.2.2, h⟩

lemma mem_gBoxAll_iff {D₀ D₁ : ℕ} {z : GaussianInt} :
    z ∈ gBoxAll D₀ D₁ ↔
      IsPrimitive z ∧ Odd z.norm ∧ (D₀ : ℤ) ≤ z.norm ∧ z.norm ≤ (D₁ : ℤ) := by
  unfold gBoxAll
  simp only [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨mem_gDisk_of_norm_le h.2.2.2, h⟩

lemma card_gBoxPrimary_le {M₀ M₁ : ℕ} (hM₁ : 1 ≤ M₁) :
    (gBoxPrimary M₀ M₁).card ≤ 9 * M₁ :=
  (Finset.card_le_card (fun w hw => by
    simp only [gBoxPrimary, Finset.mem_filter] at hw; exact hw.1)).trans (card_gDisk_le M₁ hM₁)

/-- Predicate stating that `w * z = a + i b^2` with `a, b ≥ 1`, `gcd(a, b) = 1`, and `Odd (a^2 + b^4)`. -/
def IsFIPair (w z : GaussianInt) : Prop :=
  1 ≤ (w * z).re ∧
  (∃ b : ℕ, 1 ≤ b ∧ (w * z).im = (b : ℤ) ^ 2 ∧ Nat.Coprime (w * z).re.toNat b) ∧
  Odd (w * z).norm

/-- Exact odd representation sum for a fixed primary `w` over `z ∈ gBoxAll D₀ D₁`. -/
noncomputable def fiOddInnerSum (D₀ D₁ : ℕ) (α : ℕ → ℝ) (w : GaussianInt) : ℝ :=
  letI := Classical.propDecidable
  ∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => IsFIPair w z), α z.norm.toNat

/-- Number of primary `w ∈ gBoxPrimary M₀ M₁` simultaneously paired with `z₁` and `z₂`. -/
noncomputable def pairCountFI (M₀ M₁ : ℕ) (z₁ z₂ : GaussianInt) : ℕ := by
  letI := Classical.propDecidable
  exact ((gBoxPrimary M₀ M₁).filter (fun w => IsFIPair w z₁ ∧ IsFIPair w z₂)).card

private lemma isPrimitive_of_mul_left {w z : GaussianInt} (h : IsPrimitive (w * z)) :
    IsPrimitive w := by
  unfold IsPrimitive at h ⊢
  set g := Int.gcd w.re w.im
  have hg_re : (g : ℤ) ∣ w.re := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
  have hg_im : (g : ℤ) ∣ w.im := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
  have h1 : (g : ℤ) ∣ (w * z).re := by
    rw [gmul_re]; exact dvd_sub (dvd_mul_of_dvd_left hg_re z.re) (dvd_mul_of_dvd_left hg_im z.im)
  have h2 : (g : ℤ) ∣ (w * z).im := by
    rw [gmul_im]; exact dvd_add (dvd_mul_of_dvd_left hg_re z.im) (dvd_mul_of_dvd_left hg_im z.re)
  have h1' : g ∣ (w * z).re.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h1)
  have h2' : g ∣ (w * z).im.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h2)
  have hg_nat : g ∣ Int.gcd (w * z).re (w * z).im := Nat.dvd_gcd h1' h2'
  rw [h] at hg_nat
  exact Nat.dvd_one.mp hg_nat

private lemma isPrimitive_of_mul_right {w z : GaussianInt} (h : IsPrimitive (w * z)) :
    IsPrimitive z := by
  rw [mul_comm] at h
  exact isPrimitive_of_mul_left h

private lemma odd_mul_norm_iff {w z : GaussianInt} :
    Odd (w * z).norm ↔ Odd w.norm ∧ Odd z.norm := by
  rw [Zsqrtd.norm_mul, Int.odd_mul]

/-- Exact Gaussian-factorization lifting of a decoupled bilinear box sum for `fiOddRep`. -/
theorem bilinear_fiOddRep_eq_gaussian_sum
    {D₀ D₁ M₀ M₁ : ℕ} (hD₀ : 1 ≤ D₀) (hM₀ : 1 ≤ M₀) (α β : ℕ → ℝ) :
    (∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M₀ M₁,
        α d * β m * (fiOddRep (d * m) : ℝ)) =
      ∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat * fiOddInnerSum D₀ D₁ α w := by
  classical
  -- Rewrite LHS as a sigma sum over `(d, m, (a, b))`
  let LSet := ((Finset.Icc D₀ D₁) ×ˢ (Finset.Icc M₀ M₁)).sigma (fun dm => fiOddRepSet (dm.1 * dm.2))
  let RSet := (gBoxPrimary M₀ M₁).sigma (fun w => (gBoxAll D₀ D₁).filter (fun z => IsFIPair w z))
  have hLHS :
      (∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M₀ M₁, α d * β m * (fiOddRep (d * m) : ℝ)) =
      ∑ p ∈ LSet, α p.1.1 * β p.1.2 := by
    dsimp only [LSet]
    rw [Finset.sum_sigma, Finset.sum_product]
    apply Finset.sum_congr rfl; intro d _
    apply Finset.sum_congr rfl; intro m _
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, fiOddRep]; ring
  have hRHS :
      (∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat * fiOddInnerSum D₀ D₁ α w) =
      ∑ q ∈ RSet, α q.2.norm.toNat * β q.1.norm.toNat := by
    dsimp only [RSet]
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl; intro w _
    unfold fiOddInnerSum
    rw [Finset.mul_sum]
    have hfilt : (gBoxAll D₀ D₁).filter (fun z => IsFIPair w z) =
        @Finset.filter _ (fun z => IsFIPair w z) (fun z => Classical.propDecidable _) (gBoxAll D₀ D₁) := by
      ext z; simp
    rw [← hfilt]
    apply Finset.sum_congr rfl; intro z _; ring
  rw [hLHS, hRHS]
  -- Bijection `RSet → LSet`: `(w, z) ↦ ((z.norm.toNat, w.norm.toNat), ((w*z).re.toNat, Nat.sqrt (w*z).im.toNat))`
  symm
  refine Finset.sum_bij
    (fun q _ => ⟨(q.2.norm.toNat, q.1.norm.toNat),
      ((q.1 * q.2).re.toNat, Nat.sqrt (q.1 * q.2).im.toNat)⟩)
    ?_ ?_ ?_ ?_
  · -- Maps `RSet` into `LSet`
    intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨hw, hz_f⟩
    rcases Finset.mem_filter.mp hz_f with ⟨hz, hpair⟩
    rcases mem_gBoxPrimary_iff.mp hw with ⟨_, _, _, hw_lo, hw_hi⟩
    rcases mem_gBoxAll_iff.mp hz with ⟨_, _, hz_lo, hz_hi⟩
    rcases hpair with ⟨hre1, ⟨b, hb1, him_eq, hcop⟩, hodd_wz⟩
    have hw_nn : 0 ≤ q.1.norm := gnorm_nonneg q.1
    have hz_nn : 0 ≤ q.2.norm := gnorm_nonneg q.2
    have hd_mem : q.2.norm.toNat ∈ Finset.Icc D₀ D₁ := by
      rw [Finset.mem_Icc]; omega
    have hm_mem : q.1.norm.toNat ∈ Finset.Icc M₀ M₁ := by
      rw [Finset.mem_Icc]; omega
    have hsqrt_eq : Nat.sqrt (q.1 * q.2).im.toNat = b := by
      have him_toNat : (q.1 * q.2).im.toNat = b * b := by
        rw [him_eq, sq]; exact_mod_cast Int.toNat_natCast (b * b)
      rw [him_toNat, Nat.sqrt_eq]
    have ha_eq : ((q.1 * q.2).re.toNat : ℤ) = (q.1 * q.2).re :=
      Int.toNat_of_nonneg (by omega)
    have hsum_eq : (q.1 * q.2).re.toNat ^ 2 + b ^ 4 = q.2.norm.toNat * q.1.norm.toNat := by
      have hZ : (((q.1 * q.2).re.toNat ^ 2 + b ^ 4 : ℕ) : ℤ) =
          ((q.2.norm.toNat * q.1.norm.toNat : ℕ) : ℤ) := by
        push_cast
        rw [ha_eq, Int.toNat_of_nonneg hz_nn, Int.toNat_of_nonneg hw_nn]
        have h1 : (q.1 * q.2).norm = q.1.norm * q.2.norm := Zsqrtd.norm_mul q.1 q.2
        rw [gnorm_eq, him_eq] at h1
        nlinarith
      exact_mod_cast hZ
    have hodd_nat : Odd ((q.1 * q.2).re.toNat ^ 2 + b ^ 4) := by
      have hZ : Odd (((q.1 * q.2).re.toNat ^ 2 + b ^ 4 : ℕ) : ℤ) := by
        have h1 : (((q.1 * q.2).re.toNat ^ 2 + b ^ 4 : ℕ) : ℤ) = (q.1 * q.2).norm := by
          push_cast; rw [ha_eq, gnorm_eq, him_eq]; ring
        rwa [h1]
      exact_mod_cast hZ
    refine Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨hd_mem, hm_mem⟩, ?_⟩
    dsimp only
    rw [hsqrt_eq]
    simp only [fiOddRepSet, Finset.mem_filter, mem_fiRepSet_iff]
    exact ⟨⟨by omega, hb1, hsum_eq⟩, hcop, hodd_nat⟩
  · -- Injective on `RSet`
    intro q₁ hq₁ q₂ hq₂ heq
    rcases Finset.mem_sigma.mp hq₁ with ⟨hw₁, hz₁_f⟩
    rcases Finset.mem_filter.mp hz₁_f with ⟨hz₁, hpair₁⟩
    rcases Finset.mem_sigma.mp hq₂ with ⟨hw₂, hz₂_f⟩
    rcases Finset.mem_filter.mp hz₂_f with ⟨hz₂, hpair₂⟩
    rcases mem_gBoxPrimary_iff.mp hw₁ with ⟨hprim₁, _, _, hw₁_lo, _⟩
    rcases mem_gBoxPrimary_iff.mp hw₂ with ⟨hprim₂, _, _, hw₂_lo, _⟩
    rcases hpair₁ with ⟨hre₁, ⟨b₁, hb₁, him₁, hcop₁⟩, hodd₁⟩
    rcases hpair₂ with ⟨hre₂, ⟨b₂, hb₂, him₂, hcop₂⟩, hodd₂⟩
    have hnorm_w : q₁.1.norm = q₂.1.norm := by
      have h := congrArg (fun p => p.1.2) heq
      dsimp only at h
      have h1 := gnorm_nonneg q₁.1
      have h2 := gnorm_nonneg q₂.1
      omega
    have hre_eq : (q₁.1 * q₁.2).re = (q₂.1 * q₂.2).re := by
      have h := congrArg (fun p => p.2.1) heq
      dsimp only at h; omega
    have hb_eq : b₁ = b₂ := by
      have h := congrArg (fun p => p.2.2) heq
      dsimp only at h
      have hs1 : Nat.sqrt (q₁.1 * q₁.2).im.toNat = b₁ := by
        have : (q₁.1 * q₁.2).im.toNat = b₁ * b₁ := by
          rw [him₁, sq]; exact_mod_cast Int.toNat_natCast (b₁ * b₁)
        rw [this, Nat.sqrt_eq]
      have hs2 : Nat.sqrt (q₂.1 * q₂.2).im.toNat = b₂ := by
        have : (q₂.1 * q₂.2).im.toNat = b₂ * b₂ := by
          rw [him₂, sq]; exact_mod_cast Int.toNat_natCast (b₂ * b₂)
        rw [this, Nat.sqrt_eq]
      omega
    have hprod_eq : q₁.1 * q₁.2 = q₂.1 * q₂.2 := by
      ext
      · exact hre_eq
      · rw [him₁, him₂, hb_eq]
    -- Use uniqueness in `gaussian_factorization_of_a2_plus_b4` to get `q₁.1 = q₂.1`
    set a := (q₁.1 * q₁.2).re.toNat
    have ha_Z : (a : ℤ) = (q₁.1 * q₁.2).re := Int.toNat_of_nonneg (by omega)
    have hα_eq : q₁.1 * q₁.2 = (⟨(a : ℤ), (b₁ : ℤ) ^ 2⟩ : GaussianInt) := by
      ext; exact ha_Z.symm; exact him₁
    have hodd_ab : Odd (a ^ 2 + b₁ ^ 4) := by
      have hZ : Odd (((a ^ 2 + b₁ ^ 4 : ℕ) : ℤ)) := by
        have h1 : (((a ^ 2 + b₁ ^ 4 : ℕ) : ℤ)) = (q₁.1 * q₁.2).norm := by
          rw [hα_eq, gnorm_eq]; push_cast; ring
        rwa [h1]
      exact_mod_cast hZ
    have hm_pos : 1 ≤ q₁.1.norm.toNat := by omega
    have hm_dvd : q₁.1.norm.toNat ∣ a ^ 2 + b₁ ^ 4 := by
      have hZ : (q₁.1.norm.toNat : ℤ) ∣ ((a ^ 2 + b₁ ^ 4 : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg (gnorm_nonneg q₁.1)]
        have h1 : ((a ^ 2 + b₁ ^ 4 : ℕ) : ℤ) = q₁.1.norm * q₁.2.norm := by
          rw [← Zsqrtd.norm_mul, hα_eq, gnorm_eq]; push_cast; ring
        exact ⟨q₁.2.norm, h1⟩
      exact_mod_cast hZ
    obtain ⟨w₀, _, hw₀_uniq⟩ := gaussian_factorization_of_a2_plus_b4 hcop₁ hodd_ab hm_pos hm_dvd
    have hw₁_eq : q₁.1 = w₀ := hw₀_uniq q₁.1 ⟨hprim₁, ⟨q₁.2, hα_eq.symm⟩, by
      rw [Int.toNat_of_nonneg (gnorm_nonneg q₁.1)]⟩
    have hw₂_eq : q₂.1 = w₀ := hw₀_uniq q₂.1 ⟨hprim₂, ⟨q₂.2, by rw [← hα_eq, hprod_eq]⟩, by
      rw [← hnorm_w, Int.toNat_of_nonneg (gnorm_nonneg q₁.1)]⟩
    have h1_eq : q₁.1 = q₂.1 := hw₁_eq.trans hw₂_eq.symm
    have hw₁_ne : q₁.1 ≠ 0 := by
      intro h0; rw [h0, Zsqrtd.norm_zero] at hw₁_lo; omega
    have h2_eq : q₁.2 = q₂.2 := mul_left_cancel₀ hw₁_ne (by rwa [← h1_eq] at hprod_eq)
    exact Sigma.ext h1_eq (heq_of_eq h2_eq)
  · -- Surjective onto `LSet`
    intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hdm, hab⟩
    rcases Finset.mem_product.mp hdm with ⟨hd_mem, hm_mem⟩
    rcases Finset.mem_Icc.mp hd_mem with ⟨hd_lo, hd_hi⟩
    rcases Finset.mem_Icc.mp hm_mem with ⟨hm_lo, hm_hi⟩
    simp only [fiOddRepSet, Finset.mem_filter] at hab
    rcases hab with ⟨hrep, hcop, hodd⟩
    rcases mem_fiRepSet_iff.mp hrep with ⟨ha1, hb1, heq_ab⟩
    have hm1 : 1 ≤ p.1.2 := le_trans hM₀ hm_lo
    have hm_dvd : p.1.2 ∣ p.2.1 ^ 2 + p.2.2 ^ 4 := ⟨p.1.1, by linarith [mul_comm p.1.1 p.1.2]⟩
    obtain ⟨w, ⟨hprim_w, ⟨z, hz_eq⟩, hwnorm⟩, _⟩ :=
      gaussian_factorization_of_a2_plus_b4 hcop hodd hm1 hm_dvd
    have hα_prim : IsPrimitive (w * z) := by
      rw [← hz_eq]
      unfold IsPrimitive
      have h1 : Nat.Coprime p.2.1 (p.2.2 ^ 2) := hcop.pow_right 2
      have h2 : Int.gcd (p.2.1 : ℤ) ((p.2.2 ^ 2 : ℕ) : ℤ) = Nat.gcd p.2.1 (p.2.2 ^ 2) :=
        Int.gcd_natCast_natCast p.2.1 (p.2.2 ^ 2)
      simpa [Nat.coprime_iff_gcd_eq_one.mp h1] using h2
    have hnorm_wz : (w * z).norm = ((p.1.1 * p.1.2 : ℕ) : ℤ) := by
      rw [← hz_eq, gnorm_eq]; dsimp only
      have : ((p.2.1 ^ 2 + p.2.2 ^ 4 : ℕ) : ℤ) = ((p.1.1 * p.1.2 : ℕ) : ℤ) := by exact_mod_cast heq_ab
      push_cast at this ⊢; linarith
    have hznorm : z.norm = (p.1.1 : ℤ) := by
      have h1 : w.norm * z.norm = ((p.1.1 * p.1.2 : ℕ) : ℤ) := by
        rw [← Zsqrtd.norm_mul]; exact hnorm_wz
      rw [hwnorm] at h1
      push_cast at h1
      have hm_ne : (p.1.2 : ℤ) ≠ 0 := by omega
      exact mul_left_cancel₀ hm_ne (by linarith)
    have hodd_wz : Odd (w * z).norm := by
      rw [hnorm_wz, ← heq_ab]; exact_mod_cast hodd
    rcases odd_mul_norm_iff.mp hodd_wz with ⟨hodd_w, hodd_z⟩
    have hw_mem : w ∈ gBoxPrimary M₀ M₁ :=
      mem_gBoxPrimary_iff.mpr ⟨hprim_w, isPrimitive_of_mul_left hα_prim, hodd_w,
        by rw [hwnorm]; exact_mod_cast hm_lo, by rw [hwnorm]; exact_mod_cast hm_hi⟩
    have hz_mem : z ∈ gBoxAll D₀ D₁ :=
      mem_gBoxAll_iff.mpr ⟨isPrimitive_of_mul_right hα_prim, hodd_z,
        by rw [hznorm]; exact_mod_cast hd_lo, by rw [hznorm]; exact_mod_cast hd_hi⟩
    have hre_eq : (w * z).re = (p.2.1 : ℤ) := by rw [← hz_eq]
    have him_eq : (w * z).im = (p.2.2 : ℤ) ^ 2 := by rw [← hz_eq]
    have hpair : IsFIPair w z := by
      refine ⟨by omega, ⟨p.2.2, hb1, him_eq, ?_⟩, hodd_wz⟩
      simpa [hre_eq] using hcop
    refine ⟨⟨w, z⟩, Finset.mem_sigma.mpr ⟨hw_mem, Finset.mem_filter.mpr ⟨hz_mem, hpair⟩⟩, ?_⟩
    have h1 : z.norm.toNat = p.1.1 := by rw [hznorm]; simp
    have h2 : w.norm.toNat = p.1.2 := by rw [hwnorm]; simp
    have h3 : (w * z).re.toNat = p.2.1 := by rw [hre_eq]; simp
    have h4 : Nat.sqrt (w * z).im.toNat = p.2.2 := by
      have : (w * z).im.toNat = p.2.2 * p.2.2 := by
        rw [him_eq, sq]; exact_mod_cast Int.toNat_natCast (p.2.2 * p.2.2)
      rw [this, Nat.sqrt_eq]
    cases p with | mk dm ab =>
    cases dm; cases ab
    dsimp only at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4]
  · intro _ _; rfl

/-! ### Section 2: Cauchy-Schwarz Dispersion and Pair-Count Expansion -/

/-- Cauchy-Schwarz dispersion inequality eliminating arbitrary bounded `β` on `w ∈ gBoxPrimary M₀ M₁`. -/
theorem cauchy_dispersion_le {D₀ D₁ M₀ M₁ : ℕ} (hM₁ : 1 ≤ M₁)
    (α β : ℕ → ℝ) (S_smooth : GaussianInt → ℝ)
    (hβ : ∀ m ∈ Finset.Icc M₀ M₁, |β m| ≤ 1) :
    (∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat * (fiOddInnerSum D₀ D₁ α w - S_smooth w)) ^ 2 ≤
      (9 * (M₁ : ℝ)) *
        ∑ w ∈ gBoxPrimary M₀ M₁, (fiOddInnerSum D₀ D₁ α w - S_smooth w) ^ 2 := by
  set W := gBoxPrimary M₀ M₁
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq W
    (fun w => β w.norm.toNat) (fun w => fiOddInnerSum D₀ D₁ α w - S_smooth w)
  have hβ2 : ∑ w ∈ W, (β w.norm.toNat) ^ 2 ≤ 9 * (M₁ : ℝ) := by
    calc ∑ w ∈ W, (β w.norm.toNat) ^ 2
        ≤ ∑ _w ∈ W, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro w hw
          rcases mem_gBoxPrimary_iff.mp hw with ⟨_, _, _, hlo, hhi⟩
          have hmem : w.norm.toNat ∈ Finset.Icc M₀ M₁ := by
            rw [Finset.mem_Icc]; omega
          rw [← sq_abs]
          simpa using pow_le_pow_left₀ (abs_nonneg _) (hβ _ hmem) 2
      _ = (W.card : ℝ) := by simp
      _ ≤ 9 * (M₁ : ℝ) := by exact_mod_cast card_gBoxPrimary_le hM₁
  exact hcs.trans (mul_le_mul_of_nonneg_right hβ2
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

/-- Exact expansion of the second moment `∑_{w ∈ W} (fiOddInnerSum D₀ D₁ α w)^2` into pairs `(z₁, z₂)`. -/
theorem dispersion_sq_expand (D₀ D₁ M₀ M₁ : ℕ) (α : ℕ → ℝ) :
    (∑ w ∈ gBoxPrimary M₀ M₁, (fiOddInnerSum D₀ D₁ α w) ^ 2) =
      ∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ gBoxAll D₀ D₁,
        α z₁.norm.toNat * α z₂.norm.toNat * (pairCountFI M₀ M₁ z₁ z₂ : ℝ) := by
  classical
  set W := gBoxPrimary M₀ M₁
  set Z := gBoxAll D₀ D₁
  have hexp : ∀ w ∈ W, (fiOddInnerSum D₀ D₁ α w) ^ 2 =
      ∑ z₁ ∈ Z, ∑ z₂ ∈ Z,
        if IsFIPair w z₁ ∧ IsFIPair w z₂ then α z₁.norm.toNat * α z₂.norm.toNat else 0 := by
    intro w _
    unfold fiOddInnerSum
    rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro z₁ _
    by_cases h1 : IsFIPair w z₁
    · simp only [h1, ↓reduceIte, true_and]
      rw [Finset.sum_filter]
    · simp only [h1, ↓reduceIte, false_and, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl hexp]
  trans (∑ z₁ ∈ Z, ∑ w ∈ W, ∑ z₂ ∈ Z,
    if IsFIPair w z₁ ∧ IsFIPair w z₂ then α z₁.norm.toNat * α z₂.norm.toNat else 0)
  · exact Finset.sum_comm
  · apply Finset.sum_congr rfl; intro z₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro z₂ _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (W.filter (fun w => IsFIPair w z₁ ∧ IsFIPair w z₂)).card =
        pairCountFI M₀ M₁ z₁ z₂ := by
      unfold pairCountFI; congr 1; ext w; simp [W]
    rw [hcard]; ring

/-! ### Section 3: Collinear Collapse and Unconditional Diagonal Bound -/

/-- Two primitive Gaussian integers with zero cross product are equal or negatives. -/
lemma eq_or_neg_of_gCross_eq_zero {z₁ z₂ : GaussianInt}
    (h₁ : IsPrimitive z₁) (h₂ : IsPrimitive z₂) (h0 : gCross z₁ z₂ = 0) :
    z₂ = z₁ ∨ z₂ = -z₁ := by
  have heq : z₁.re * z₂.im = z₁.im * z₂.re := by unfold gCross at h0; linarith
  have hdvd1 : z₁.re ∣ z₂.re := by
    have hcop : IsCoprime z₁.re z₁.im := by
      rw [Int.isCoprime_iff_gcd_eq_one]; exact h₁
    exact hcop.dvd_of_dvd_mul_left ⟨z₂.im, by linarith⟩
  have hdvd2 : z₂.re ∣ z₁.re := by
    have hcop : IsCoprime z₂.re z₂.im := by
      rw [Int.isCoprime_iff_gcd_eq_one]; exact h₂
    exact hcop.dvd_of_dvd_mul_left ⟨z₁.im, by linarith⟩
  rcases Int.associated_iff.mp (associated_of_dvd_dvd hdvd1 hdvd2) with hre_pos | hre_neg
  · by_cases hre0 : z₁.re = 0
    · have him1 : z₁.im.natAbs = 1 := by
        unfold IsPrimitive at h₁; rw [hre0, Int.gcd_zero_left] at h₁; exact h₁
      have hre20 : z₂.re = 0 := by omega
      have him2 : z₂.im.natAbs = 1 := by
        unfold IsPrimitive at h₂; rw [hre20, Int.gcd_zero_left] at h₂; exact h₂
      rcases Int.natAbs_eq_natAbs_iff.mp (him2.trans him1.symm) with him_pos | him_neg
      · left; ext <;> omega
      · right; ext; · change z₂.re = -z₁.re; omega
        · change z₂.im = -z₁.im; exact him_neg
    · left
      have him_eq : z₂.im = z₁.im := mul_left_cancel₀ hre0 (by rw [heq, ← hre_pos]; ring)
      ext; exact hre_pos.symm; exact him_eq
  · by_cases hre0 : z₁.re = 0
    · have him1 : z₁.im.natAbs = 1 := by
        unfold IsPrimitive at h₁; rw [hre0, Int.gcd_zero_left] at h₁; exact h₁
      have hre20 : z₂.re = 0 := by omega
      have him2 : z₂.im.natAbs = 1 := by
        unfold IsPrimitive at h₂; rw [hre20, Int.gcd_zero_left] at h₂; exact h₂
      rcases Int.natAbs_eq_natAbs_iff.mp (him2.trans him1.symm) with him_pos | him_neg
      · left; ext <;> omega
      · right; ext; · change z₂.re = -z₁.re; omega
        · change z₂.im = -z₁.im; exact him_neg
    · right
      have him_eq : z₂.im = -z₁.im := mul_left_cancel₀ hre0 (by rw [heq, hre_neg]; ring)
      ext; · change z₂.re = -z₁.re; omega
      · change z₂.im = -z₁.im; exact him_eq

/-- Collinear pairs sharing a common `w` with `IsFIPair` must be identical (`z₂ = z₁`). -/
lemma collinear_isFIPair_eq {w z₁ z₂ : GaussianInt}
    (h₁ : IsPrimitive z₁) (h₂ : IsPrimitive z₂)
    (hp₁ : IsFIPair w z₁) (hp₂ : IsFIPair w z₂) (h0 : gCross z₁ z₂ = 0) :
    z₂ = z₁ := by
  rcases eq_or_neg_of_gCross_eq_zero h₁ h₂ h0 with rfl | rfl
  · rfl
  · have hre1 : 1 ≤ (w * z₁).re := hp₁.1
    have hre2 : 1 ≤ (w * -z₁).re := hp₂.1
    rw [mul_neg] at hre2
    change 1 ≤ -((w * z₁).re) at hre2
    omega

/-- Unconditional diagonal dispersion bound (`gCross z₁ z₂ = 0`):
for every `ε > 0`, there exists `C_diag > 0` such that for all `x ≥ 16`, `1 ≤ D₀ ≤ D₁`, `1 ≤ M₀ ≤ M₁`
with `D₁ * M₁ ≤ ⌊x⌋₊`, and `∀ d, |α d| ≤ 1`:
`∑_{z₁, z₂ ∈ gBoxAll D₀ D₁, gCross z₁ z₂ = 0} |α(|z₁|^2) α(|z₂|^2)| * pairCountFI M₀ M₁ z₁ z₂
  ≤ C_diag * x^(3/4 + ε)`. -/
theorem diagonal_dispersion_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C_diag : ℝ, 0 < C_diag ∧
      ∀ (x : ℝ), 16 ≤ x →
        ∀ (D₀ D₁ M₀ M₁ : ℕ), 1 ≤ D₀ → 1 ≤ M₀ → D₁ * M₁ ≤ ⌊x⌋₊ →
          ∀ (α : ℕ → ℝ), (∀ d ∈ Finset.Icc D₀ D₁, |α d| ≤ 1) →
            (∑ z₁ ∈ gBoxAll D₀ D₁, ∑ z₂ ∈ (gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ = 0),
                |α z₁.norm.toNat * α z₂.norm.toNat| * (pairCountFI M₀ M₁ z₁ z₂ : ℝ)) ≤
              C_diag * x ^ ((3 : ℝ) / 4 + ε) := by
  classical
  obtain ⟨Cd, hCd_pos, hdiv⟩ := divisor_card_le_rpow hε
  refine ⟨Cd, hCd_pos, fun x hx D₀ D₁ M₀ M₁ hD₀ hM₀ hDM α hα => ?_⟩
  set Z := gBoxAll D₀ D₁
  set W := gBoxPrimary M₀ M₁
  have hx_pos : 0 < x := by linarith
  -- Collapse each collinear inner sum to `z₂ = z₁`
  have hcol_le :
      (∑ z₁ ∈ Z, ∑ z₂ ∈ Z.filter (fun z₂ => gCross z₁ z₂ = 0),
          |α z₁.norm.toNat * α z₂.norm.toNat| * (pairCountFI M₀ M₁ z₁ z₂ : ℝ)) ≤
      ∑ z ∈ Z, (pairCountFI M₀ M₁ z z : ℝ) := by
    apply Finset.sum_le_sum; intro z₁ hz₁
    have hprim₁ : IsPrimitive z₁ := (mem_gBoxAll_iff.mp hz₁).1
    have hzero : ∀ z₂ ∈ Z.filter (fun z₂ => gCross z₁ z₂ = 0), z₂ ≠ z₁ →
        |α z₁.norm.toNat * α z₂.norm.toNat| * (pairCountFI M₀ M₁ z₁ z₂ : ℝ) = 0 := by
      intro z₂ hz₂ hne
      rcases Finset.mem_filter.mp hz₂ with ⟨hz₂Z, hcross⟩
      have hprim₂ : IsPrimitive z₂ := (mem_gBoxAll_iff.mp hz₂Z).1
      have hemp : W.filter (fun w => IsFIPair w z₁ ∧ IsFIPair w z₂) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hp1 hp2
        exact hne (collinear_isFIPair_eq hprim₁ hprim₂ hp1 hp2 hcross)
      have hpc0 : pairCountFI M₀ M₁ z₁ z₂ = 0 := by
        have h1 : pairCountFI M₀ M₁ z₁ z₂ = (W.filter (fun w => IsFIPair w z₁ ∧ IsFIPair w z₂)).card := by
          unfold pairCountFI; congr 1; ext w; simp [W]
        rw [h1, hemp, Finset.card_empty]
      rw [hpc0, Nat.cast_zero, mul_zero]
    rw [Finset.sum_eq_single z₁ hzero (fun hnot => by
      exfalso; apply hnot
      exact Finset.mem_filter.mpr ⟨hz₁, by unfold gCross; ring⟩)]
    have hd_mem : z₁.norm.toNat ∈ Finset.Icc D₀ D₁ := by
      rcases mem_gBoxAll_iff.mp hz₁ with ⟨_, _, hlo, hhi⟩
      rw [Finset.mem_Icc]; omega
    have ha1 : |α z₁.norm.toNat * α z₁.norm.toNat| ≤ 1 := by
      rw [abs_mul]
      calc |α z₁.norm.toNat| * |α z₁.norm.toNat| ≤ 1 * 1 :=
            mul_le_mul (hα _ hd_mem) (hα _ hd_mem) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    simpa using mul_le_mul_of_nonneg_right ha1 (Nat.cast_nonneg (pairCountFI M₀ M₁ z₁ z₁))
  -- Identify `∑_{z ∈ Z} pairCountFI M₀ M₁ z z = ∑_{d ∈ Icc D₀ D₁} ∑_{m ∈ Icc M₀ M₁} fiOddRep (d * m)`
  have hdiag_eq :
      (∑ z ∈ Z, (pairCountFI M₀ M₁ z z : ℝ)) =
      ∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M₀ M₁, (fiOddRep (d * m) : ℝ) := by
    have h1 := bilinear_fiOddRep_eq_gaussian_sum (D₁ := D₁) (M₁ := M₁) hD₀ hM₀ (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    simp only [one_mul] at h1
    rw [h1]
    have h2 : (∑ z ∈ Z, (pairCountFI M₀ M₁ z z : ℝ)) =
        ∑ z ∈ Z, ∑ w ∈ W, if IsFIPair w z then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl; intro z _
      have hpc : pairCountFI M₀ M₁ z z = (W.filter (fun w => IsFIPair w z)).card := by
        unfold pairCountFI; congr 1; ext w; simp [W]
      rw [hpc, Finset.sum_boole]
    rw [h2, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _
    unfold fiOddInnerSum
    have hfilt : (gBoxAll D₀ D₁).filter (fun z => IsFIPair w z) =
        @Finset.filter _ (fun z => IsFIPair w z) (fun z => Classical.propDecidable _) (gBoxAll D₀ D₁) := by
      ext z; simp
    rw [← hfilt, Finset.sum_filter]
  -- Bound `∑_{d} ∑_{m} fiOddRep (d * m)` by `∑_{n ≤ ⌊x⌋₊} fiOddRep n * d(n)`
  have hsum_le_div :
      (∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M₀ M₁, (fiOddRep (d * m) : ℝ)) ≤
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiOddRep n : ℝ) * (n.divisors.card : ℝ) := by
    have hnat :
        (∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M₀ M₁, fiOddRep (d * m)) ≤
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, fiOddRep n * n.divisors.card := by
      have hfib :
          (∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M₀ M₁, fiOddRep (d * m)) =
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            ∑ p ∈ ((Finset.Icc D₀ D₁) ×ˢ (Finset.Icc M₀ M₁)).filter (fun p => p.1 * p.2 = n),
              fiOddRep n := by
        rw [← Finset.sum_product']
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2) (t := Finset.Icc 1 ⌊x⌋₊)]
        · apply Finset.sum_congr rfl; intro n _
          apply Finset.sum_congr rfl; intro p hp
          rw [(Finset.mem_filter.mp hp).2]
        · intro p hp
          rcases Finset.mem_product.mp hp with ⟨hd, hm⟩
          rcases Finset.mem_Icc.mp hd with ⟨hd1, hd2⟩
          rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
          exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (le_trans hD₀ hd1) (le_trans hM₀ hm1),
            (Nat.mul_le_mul hd2 hm2).trans hDM⟩
      rw [hfib]
      apply Finset.sum_le_sum; intro n hn
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
      apply Nat.mul_le_mul_left
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hsub : (((Finset.Icc D₀ D₁) ×ˢ (Finset.Icc M₀ M₁)).filter (fun p => p.1 * p.2 = n)).image Prod.fst ⊆
          n.divisors := by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
        exact Nat.mem_divisors.mpr ⟨⟨p.2, (Finset.mem_filter.mp hp).2.symm⟩, by omega⟩
      have hinj : Set.InjOn Prod.fst
          (↑(((Finset.Icc D₀ D₁) ×ˢ (Finset.Icc M₀ M₁)).filter (fun p => p.1 * p.2 = n)) : Set (ℕ × ℕ)) := by
        intro p₁ hp₁ p₂ hp₂ hfst
        have h1 : p₁.1 * p₁.2 = n := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1 * p₂.2 = n := (Finset.mem_filter.mp hp₂).2
        have hp1_pos : 0 < p₁.1 := by
          have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).1; omega
        have hsnd : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hp1_pos (by rw [h1, ← h2, hfst])
        exact Prod.ext hfst hsnd
      calc (((Finset.Icc D₀ D₁) ×ˢ (Finset.Icc M₀ M₁)).filter (fun p => p.1 * p.2 = n)).card
          = ((((Finset.Icc D₀ D₁) ×ˢ (Finset.Icc M₀ M₁)).filter (fun p => p.1 * p.2 = n)).image Prod.fst).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ n.divisors.card := Finset.card_le_card hsub
    exact_mod_cast hnat
  -- Bound `∑_{n ≤ ⌊x⌋₊} fiOddRep n ≤ x^(3/4)` using `frozenPairSet`
  have htot_rep : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiOddRep n : ℝ)) ≤ x ^ ((3 : ℝ) / 4) := by
    have hle_rep : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiOddRep n : ℝ)) ≤
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiRep n : ℝ) := by
      apply Finset.sum_le_sum; intro n _
      have hsub : fiOddRepSet n ⊆ fiRepSet n := fun ab hab => by
        simp only [fiOddRepSet, Finset.mem_filter] at hab; exact hab.1
      exact_mod_cast Finset.card_le_card hsub
    have hfr := frozen_double_sum_eq_sum_fiRep (by linarith : (0 : ℝ) ≤ x) (fun _ => (1 : ℝ))
    simp only [mul_one] at hfr
    have hcard_le : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiRep n : ℝ)) ≤
        (⌊Real.sqrt x⌋₊ : ℝ) * (⌊Real.sqrt (Real.sqrt x)⌋₊ : ℝ) := by
      rw [← hfr]
      calc (∑ a ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
              ∑ _b ∈ (Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x)⌋₊).filter
                (fun b : ℕ => (((a ^ 2 + b ^ 4 : ℕ) : ℝ) ≤ x)), (1 : ℝ))
          ≤ ∑ _a ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
              ∑ _b ∈ Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x)⌋₊, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro a _
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => zero_le_one)
        _ = (⌊Real.sqrt x⌋₊ : ℝ) * (⌊Real.sqrt (Real.sqrt x)⌋₊ : ℝ) := by
            simp [Finset.sum_const, Nat.card_Icc]
    have hsq_le : (⌊Real.sqrt x⌋₊ : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]; exact Nat.floor_le (Real.sqrt_nonneg x)
    have h4_le : (⌊Real.sqrt (Real.sqrt x)⌋₊ : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
      have h1 : Real.sqrt (Real.sqrt x) = x ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]; norm_num
      rw [← h1]; exact Nat.floor_le (Real.sqrt_nonneg _)
    calc (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiOddRep n : ℝ))
        ≤ (⌊Real.sqrt x⌋₊ : ℝ) * (⌊Real.sqrt (Real.sqrt x)⌋₊ : ℝ) := hle_rep.trans hcard_le
      _ ≤ x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 4) :=
          mul_le_mul hsq_le h4_le (Nat.cast_nonneg _) (by positivity)
      _ = x ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hx_pos]; norm_num
  -- Combine with `d(n) ≤ Cd * x^ε`
  have hdiv_sum :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiOddRep n : ℝ) * (n.divisors.card : ℝ)) ≤
      Cd * x ^ ((3 : ℝ) / 4 + ε) := by
    calc (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiOddRep n : ℝ) * (n.divisors.card : ℝ))
        ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiOddRep n : ℝ) * (Cd * x ^ ε) := by
          apply Finset.sum_le_sum; intro n hn
          rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
          have hn_le_x : (n : ℝ) ≤ x :=
            (by exact_mod_cast hnN : (n : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx_pos.le)
          have hd_le : (n.divisors.card : ℝ) ≤ Cd * x ^ ε :=
            (hdiv n hn1).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_x hε.le) hCd_pos.le)
          exact mul_le_mul_of_nonneg_left hd_le (Nat.cast_nonneg _)
      _ = (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiOddRep n : ℝ)) * (Cd * x ^ ε) := by rw [← Finset.sum_mul]
      _ ≤ x ^ ((3 : ℝ) / 4) * (Cd * x ^ ε) := mul_le_mul_of_nonneg_right htot_rep (by positivity)
      _ = Cd * (x ^ ((3 : ℝ) / 4) * x ^ ε) := by ring
      _ = Cd * x ^ ((3 : ℝ) / 4 + ε) := by rw [← Real.rpow_add hx_pos]
  exact hcol_le.trans (by rw [hdiag_eq]; exact hsum_le_div.trans hdiv_sum)

/-! ### Section 4: Exact 2×2 Linear Inversion Modulo `Δ = gCross z₁ z₂` -/

/-- Exact 2×2 linear inversion of `Im(w z₁) = b₁²`, `Im(w z₂) = b₂²` for `Δ = gCross z₁ z₂`. -/
theorem gaussian_pair_linear_inversion {w z₁ z₂ : GaussianInt} {b₁ b₂ : ℕ}
    (h₁ : (w * z₁).im = (b₁ : ℤ) ^ 2) (h₂ : (w * z₂).im = (b₂ : ℤ) ^ 2) :
    gCross z₁ z₂ * w.re = (b₂ : ℤ) ^ 2 * z₁.re - (b₁ : ℤ) ^ 2 * z₂.re ∧
    gCross z₁ z₂ * w.im = (b₁ : ℤ) ^ 2 * z₂.im - (b₂ : ℤ) ^ 2 * z₁.im := by
  unfold gCross
  rw [gmul_im] at h₁ h₂
  constructor
  · linear_combination z₁.re * h₂ - z₂.re * h₁
  · linear_combination z₂.im * h₁ - z₁.im * h₂

/-- Divisibility congruence on `(b₁, b₂)` modulo `Δ = gCross z₁ z₂`. -/
def PairCongruence (z₁ z₂ : GaussianInt) (b₁ b₂ : ℕ) : Prop :=
  gCross z₁ z₂ ∣ ((b₂ : ℤ) ^ 2 * z₁.re - (b₁ : ℤ) ^ 2 * z₂.re) ∧
  gCross z₁ z₂ ∣ ((b₁ : ℤ) ^ 2 * z₂.im - (b₂ : ℤ) ^ 2 * z₁.im)

/-- Upper bound on `pairCountFI M₀ M₁ z₁ z₂` by the number of solutions `(b₁, b₂) ∈ [1, ⌊x^(1/4)⌋₊]²`
to `PairCongruence z₁ z₂ b₁ b₂` whenever `gCross z₁ z₂ ≠ 0` and `D₁ * M₁ ≤ ⌊x⌋₊`. -/
theorem pairCountFI_le_congruence_card {x : ℝ} (hx : 1 ≤ x)
    {D₀ D₁ M₀ M₁ : ℕ} (hDM : D₁ * M₁ ≤ ⌊x⌋₊)
    {z₁ z₂ : GaussianInt} (hz₁ : z₁ ∈ gBoxAll D₀ D₁) (hz₂ : z₂ ∈ gBoxAll D₀ D₁)
    (hΔ : gCross z₁ z₂ ≠ 0) :
    letI := Classical.propDecidable
    pairCountFI M₀ M₁ z₁ z₂ ≤
      (((Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 4)⌋₊) ×ˢ (Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 4)⌋₊)).filter
        (fun bb => PairCongruence z₁ z₂ bb.1 bb.2)).card := by
  classical
  set B : ℕ := ⌊x ^ ((1 : ℝ) / 4)⌋₊
  set S_w := (gBoxPrimary M₀ M₁).filter (fun w => IsFIPair w z₁ ∧ IsFIPair w z₂)
  set S_b := (Finset.Icc 1 B ×ˢ Finset.Icc 1 B).filter (fun bb => PairCongruence z₁ z₂ bb.1 bb.2)
  have hx_pos : 0 < x := by linarith
  have hmaps : ∀ w ∈ S_w, (Nat.sqrt (w * z₁).im.toNat, Nat.sqrt (w * z₂).im.toNat) ∈ S_b := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hw_box, hp₁, hp₂⟩
    rcases mem_gBoxPrimary_iff.mp hw_box with ⟨_, _, _, _, hw_hi⟩
    rcases mem_gBoxAll_iff.mp hz₁ with ⟨_, _, _, hz₁_hi⟩
    rcases mem_gBoxAll_iff.mp hz₂ with ⟨_, _, _, hz₂_hi⟩
    rcases hp₁ with ⟨_, ⟨b₁, hb₁, him₁, _⟩, _⟩
    rcases hp₂ with ⟨_, ⟨b₂, hb₂, him₂, _⟩, _⟩
    have hs₁ : Nat.sqrt (w * z₁).im.toNat = b₁ := by
      have : (w * z₁).im.toNat = b₁ * b₁ := by rw [him₁, sq]; exact_mod_cast Int.toNat_natCast (b₁ * b₁)
      rw [this, Nat.sqrt_eq]
    have hs₂ : Nat.sqrt (w * z₂).im.toNat = b₂ := by
      have : (w * z₂).im.toNat = b₂ * b₂ := by rw [him₂, sq]; exact_mod_cast Int.toNat_natCast (b₂ * b₂)
      rw [this, Nat.sqrt_eq]
    rw [hs₁, hs₂]
    have hb_le : ∀ (z : GaussianInt) (b : ℕ), z.norm ≤ (D₁ : ℤ) → (w * z).im = (b : ℤ) ^ 2 → b ≤ B := by
      intro z b hz_hi him
      have hb4_le : (b : ℤ) ^ 4 ≤ (⌊x⌋₊ : ℤ) := by
        have h1 : (w * z).im ^ 2 ≤ (w * z).norm := by rw [gnorm_eq]; linarith [sq_nonneg (w * z).re]
        have h2 : (w * z).norm ≤ (D₁ : ℤ) * (M₁ : ℤ) := by
          rw [Zsqrtd.norm_mul, mul_comm]
          exact mul_le_mul hz_hi hw_hi (gnorm_nonneg w) (by omega)
        have h3 : (D₁ : ℤ) * (M₁ : ℤ) ≤ (⌊x⌋₊ : ℤ) := by exact_mod_cast hDM
        rw [him] at h1
        have h4 : ((b : ℤ) ^ 2) ^ 2 = (b : ℤ) ^ 4 := by ring
        linarith
      have hb4_R : (b : ℝ) ^ (4 : ℕ) ≤ x := by
        have h1 : (b : ℝ) ^ (4 : ℕ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hb4_le
        exact h1.trans (Nat.floor_le hx_pos.le)
      apply Nat.le_floor
      have hpow := Real.rpow_le_rpow (by positivity) hb4_R (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast (b : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg b)] at hpow
      norm_num at hpow
      exact hpow
    have hinv := gaussian_pair_linear_inversion him₁ him₂
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hb₁, hb_le z₁ b₁ hz₁_hi him₁⟩,
       Finset.mem_Icc.mpr ⟨hb₂, hb_le z₂ b₂ hz₂_hi him₂⟩⟩,
      ⟨⟨w.re, hinv.1.symm⟩, ⟨w.im, hinv.2.symm⟩⟩⟩
  have hinj : Set.InjOn (fun w : GaussianInt => (Nat.sqrt (w * z₁).im.toNat, Nat.sqrt (w * z₂).im.toNat))
      (↑S_w : Set GaussianInt) := by
    intro w₁ hw₁ w₂ hw₂ heq
    rcases (Finset.mem_filter.mp hw₁).2 with ⟨⟨_, ⟨b₁, _, him₁₁, _⟩, _⟩, ⟨_, ⟨b₂, _, him₁₂, _⟩, _⟩⟩
    rcases (Finset.mem_filter.mp hw₂).2 with ⟨⟨_, ⟨c₁, _, him₂₁, _⟩, _⟩, ⟨_, ⟨c₂, _, him₂₂, _⟩, _⟩⟩
    have hsq_eq : ∀ (x : ℤ) (b : ℕ), x = (b : ℤ) ^ 2 → Nat.sqrt x.toNat = b := fun x b hx => by
      have : x.toNat = b * b := by rw [hx, sq]; exact_mod_cast Int.toNat_natCast (b * b)
      rw [this, Nat.sqrt_eq]
    have hb₁c₁ : b₁ = c₁ := by
      have h := congrArg Prod.fst heq
      dsimp only at h
      rwa [hsq_eq _ b₁ him₁₁, hsq_eq _ c₁ him₂₁] at h
    have hb₂c₂ : b₂ = c₂ := by
      have h := congrArg Prod.snd heq
      dsimp only at h
      rwa [hsq_eq _ b₂ him₁₂, hsq_eq _ c₂ him₂₂] at h
    have hinv₁ := gaussian_pair_linear_inversion him₁₁ him₁₂
    have hinv₂ := gaussian_pair_linear_inversion him₂₁ him₂₂
    rw [← hb₁c₁, ← hb₂c₂] at hinv₂
    have hre : w₁.re = w₂.re := mul_left_cancel₀ hΔ (hinv₁.1.trans hinv₂.1.symm)
    have him : w₁.im = w₂.im := mul_left_cancel₀ hΔ (hinv₁.2.trans hinv₂.2.symm)
    ext; exact hre; exact him
  have hpc_eq : pairCountFI M₀ M₁ z₁ z₂ = S_w.card := by
    unfold pairCountFI; congr 1; ext w; simp [S_w]
  have hSb_eq : S_b.card =
      (@Finset.filter _ (fun bb : ℕ × ℕ => PairCongruence z₁ z₂ bb.1 bb.2)
        (fun bb => Classical.propDecidable _) (Finset.Icc 1 B ×ˢ Finset.Icc 1 B)).card := by
    congr 1
  rw [hpc_eq, ← hSb_eq]
  calc S_w.card = (S_w.image (fun w => (Nat.sqrt (w * z₁).im.toNat, Nat.sqrt (w * z₂).im.toNat))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ S_b.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
