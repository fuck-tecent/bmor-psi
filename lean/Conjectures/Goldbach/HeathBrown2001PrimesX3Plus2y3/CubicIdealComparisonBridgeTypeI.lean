import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicFinalClosureBridge
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicLandauNonvanishing
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicOddThetaContinuation

/-!
# Ideal Comparison Bridge (Part 1): Unconditional Nonvanishing, Prime Bridges & Sifted Type I

Provides the first layer of `CubicIdealComparisonBridge`:
1. Unconditional Case B nonvanishing (`caseB_nonvanishing_unconditional`) and full
   `Re(s) = 1` nonvanishing (`rayHeckeLExt_ne_zero_on_re_one_unconditional`) by combining
   `CubicLandauNonvanishing` with `CubicOddThetaContinuation`.
2. Integer-indexed sifted sequences `aIdealWeight N Y` (coprime cubic pairs with
   `Coprime (a^3 + 2*b^3) (primorial Y)`) and `bIdealWeight N Y` (scaled canonical ideals in
   `siftedFundDomain (3*N^3) Y`), together with exact prime-sum comparison bridges to
   `primePairCount N` and `idealCompScale N Y * siftedCubicPrimeCount (3*N^3) Y`.
3. Sifted Type I asymptotic for `aIdealWeight N Y` up to `D <= N^(2 - delta) / primorial Y`
   via inclusion-exclusion over `primeSet Y` and `TypeILargeModuliCoprime`.
4. Sifted Type I asymptotic for `bIdealWeight N Y` for every squarefree `d` coprime to
   `primorial Y` via `CubicIdealComparison.typeI_sifted_ideal_count`, together with
   multiplicative Type I density proximity `|typeIDensity d - idealTypeIDensityMul d|`.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators
open scoped Classical

noncomputable section

/-! ## Section 1: Unconditional Case B & Full `Re(s) = 1` Nonvanishing -/

/-- Unconditional Case B real-quadratic nonvanishing at `s = 1`, combining
    `CubicLandauNonvanishing.caseB_nonvanishing_of_odd_continuation` with
    `CubicOddThetaContinuation.exists_holomorphic_ext_rayHeckeL_odd`. -/
theorem caseB_nonvanishing_unconditional :
    ∀ (M : ℕ), 1 ≤ M → ∀ (χ : RayChar M),
      χ.isNontrivial → ¬ χ.sq.isNontrivial → sqShift χ = 0 →
      rayHeckeLExt χ 0 0 1 ≠ 0 :=
  caseB_nonvanishing_of_odd_continuation
    (fun _ hM χ hfu hneg => exists_holomorphic_ext_rayHeckeL_odd hM χ hfu hneg)

/-- Unconditional nonvanishing of `rayHeckeLExt χ j k (1 + i * t)` for all `M >= 1`,
    all ray characters `χ : RayChar M`, all Grossencharacter frequencies `(j, k)`, and all
    `t : ℝ` whenever `(χ, j, k, t)` is not the trivial pole `(trivial, 0, 0, 0)`. -/
theorem rayHeckeLExt_ne_zero_on_re_one_unconditional
    {M : ℕ} (hM : 1 ≤ M) (χ : RayChar M) (j k : ℤ) (t : ℝ)
    (hnt : χ.isNontrivial ∨ (j, k) ≠ (0, 0) ∨ t ≠ 0) :
    rayHeckeLExt χ j k (1 + (t : ℂ) * I) ≠ 0 :=
  rayHeckeLExt_ne_zero_on_re_one_of_caseB caseB_nonvanishing_unconditional hM χ j k t hnt

/-! ## Section 2: Sifted Sequences `aIdealWeight` / `bIdealWeight` & Prime-Sum Bridges -/

/-- Coprime pairs `(a, b)` in `[1, N]^2` with `Coprime (a^3 + 2*b^3) (primorial Y)`. -/
def siftedCubicBox (N Y : ℕ) : Finset (ℕ × ℕ) :=
  (coprimeBox N).filter (fun p => Nat.Coprime (p.1 ^ 3 + 2 * p.2 ^ 3) (primorial Y))

/-- Integer-indexed weight of `siftedCubicBox N Y` at `n`: number of sifted coprime pairs
    `(a, b) in [1, N]^2` with `a^3 + 2*b^3 = n`. -/
def aIdealWeight (N Y n : ℕ) : ℝ :=
  (((siftedCubicBox N Y).filter (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 = n)).card : ℝ)

/-- Integer-indexed weight of `siftedFundDomain (3 * N^3) Y` scaled by `idealCompScale N Y`. -/
def bIdealWeight (N Y n : ℕ) : ℝ :=
  idealCompScale N Y *
    (((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => z.norm.natAbs = n)).card : ℝ)

/-- Signed comparison difference weight between the cubic-form sequence and the ideal model. -/
def idealDiffWeight (N Y n : ℕ) : ℝ :=
  aIdealWeight N Y n - bIdealWeight N Y n

lemma aIdealWeight_nonneg (N Y n : ℕ) : 0 ≤ aIdealWeight N Y n :=
  Nat.cast_nonneg _

lemma idealCompScale_nonneg (N Y : ℕ) : 0 ≤ idealCompScale N Y := by
  unfold idealCompScale
  have h1 : 0 ≤ coprimeLatticeDensity 1 := coprimeLatticeDensity_one_pos.le
  have h2 : 0 ≤ ∏ p ∈ primeSet Y, (1 - typeIDensity p) :=
    Finset.prod_nonneg (fun p hp => (one_sub_typeIDensity_pos (Finset.mem_filter.mp hp).2).le)
  have h3 : 0 ≤ gamma0 := gamma0_pos.le
  have h4 : 0 ≤ ∏ p ∈ primeSet Y, idealLocalSurvival p :=
    Finset.prod_nonneg (fun p hp => (idealLocalSurvival_pos (Finset.mem_filter.mp hp).2).le)
  positivity

lemma bIdealWeight_nonneg (N Y n : ℕ) : 0 ≤ bIdealWeight N Y n :=
  mul_nonneg (idealCompScale_nonneg N Y) (Nat.cast_nonneg _)

/-- Every pair `(a, b) in coprimeBox N` has `1 <= a^3 + 2*b^3 <= 3 * N^3`. -/
lemma cubic_val_mem_Icc_of_mem_coprimeBox {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ coprimeBox N) :
    p.1 ^ 3 + 2 * p.2 ^ 3 ∈ Finset.Icc 1 (3 * N ^ 3) := by
  have hprod := (Finset.mem_filter.mp hp).1
  have ha := Finset.mem_Icc.mp (Finset.mem_product.mp hprod).1
  have hb := Finset.mem_Icc.mp (Finset.mem_product.mp hprod).2
  rw [Finset.mem_Icc]
  have ha3 : 1 ≤ p.1 ^ 3 := one_le_pow₀ ha.1
  have ha3le : p.1 ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left ha.2 3
  have hb3le : p.2 ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left hb.2 3
  omega

/-- Fiber-sum identity for `aIdealWeight`: summing over any subset `S` of `[1, 3*N^3]`. -/
lemma sum_aIdealWeight_eq_card_filter (N Y : ℕ) (S : Finset ℕ) :
    (∑ n ∈ S, aIdealWeight N Y n) =
      (((siftedCubicBox N Y).filter (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 ∈ S)).card : ℝ) := by
  unfold aIdealWeight
  rw [← Nat.cast_sum]
  have hcard :
      ∑ n ∈ S, ((siftedCubicBox N Y).filter (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 = n)).card =
        ((siftedCubicBox N Y).filter (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 ∈ S)).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := (siftedCubicBox N Y).filter (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 ∈ S))
      (t := S) (f := fun p : ℕ × ℕ => p.1 ^ 3 + 2 * p.2 ^ 3)
      (fun p hp => (Finset.mem_filter.mp hp).2)
    rw [h1]
    refine Finset.sum_congr rfl fun n hn => ?_
    congr 1
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ hn⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
  rw [hcard]

/-- Fiber-sum identity for `bIdealWeight`: summing over any subset `S` of `[1, 3*N^3]`. -/
lemma sum_bIdealWeight_eq_card_filter (N Y : ℕ) (S : Finset ℕ) :
    (∑ n ∈ S, bIdealWeight N Y n) =
      idealCompScale N Y *
        (((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => z.norm.natAbs ∈ S)).card : ℝ) := by
  unfold bIdealWeight
  rw [← Finset.mul_sum, ← Nat.cast_sum]
  have hcard :
      ∑ n ∈ S, ((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => z.norm.natAbs = n)).card =
        ((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => z.norm.natAbs ∈ S)).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := (siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => z.norm.natAbs ∈ S))
      (t := S) (f := fun z : CubicInt => z.norm.natAbs)
      (fun z hz => (Finset.mem_filter.mp hz).2)
    rw [h1]
    refine Finset.sum_congr rfl fun n hn => ?_
    congr 1
    ext z
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ hn⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
  rw [hcard]

/-- For every rational prime `p`, `(canonPrimesOver p).card <= 3`. -/
lemma card_canonPrimesOver_le_three {p : ℕ} (hp : p.Prime) :
    (canonPrimesOver p).card ≤ 3 := by
  have hprod := prod_pow_canonMultiplicity_norm_eq_cube hp
  have hle : p ^ (canonPrimesOver p).card ≤ p ^ 3 := by
    rw [← hprod, ← Finset.prod_const]
    refine Finset.prod_le_prod (fun π hπ => ?_)
    have hmul_pos : 1 ≤ canonMultiplicity π (p : CubicInt) :=
      canonMultiplicity_pos_of_mem_canonPrimesOver hp hπ
    have hp_le_norm : p ≤ π.norm.natAbs := by
      rcases norm_natAbs_eq_pow_of_mem_canonPrimesOver hp hπ with h1 | h2 | h3
      · omega
      · rw [h2]; exact le_self_pow₀ hp.one_lt.le (by norm_num)
      · rw [h3]; exact le_self_pow₀ hp.one_lt.le (by norm_num)
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ π.norm.natAbs ^ 1 := by simpa using hp_le_norm
      _ ≤ π.norm.natAbs ^ canonMultiplicity π (p : CubicInt) :=
        Nat.pow_le_pow_right (le_trans hp.pos hp_le_norm) hmul_pos
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle

/-- Prime-sum bridge for `aIdealWeight`: the prime sum of `aIdealWeight N Y` over
    `[1, 3*N^3]` differs from `primePairCount N` by at most `Y^2`. -/
theorem abs_primePairCount_sub_sum_aIdealWeight_le (N Y : ℕ) :
    |primePairCount N - ∑ p ∈ (Finset.Icc 1 (3 * N ^ 3)).filter Nat.Prime, aIdealWeight N Y p| ≤
      (Y : ℝ) ^ 2 := by
  rw [primePairCount_eq_coprimeBox_card, sum_aIdealWeight_eq_card_filter]
  set All := (coprimeBox N).filter (fun p => (p.1 ^ 3 + 2 * p.2 ^ 3).Prime)
  set Sift := (siftedCubicBox N Y).filter
    (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 ∈ (Finset.Icc 1 (3 * N ^ 3)).filter Nat.Prime)
  have hsub : Sift ⊆ All := by
    intro p hp
    simp only [Sift, All, siftedCubicBox, Finset.mem_filter] at hp ⊢
    exact ⟨hp.1.1, hp.2.2⟩
  have hdiff_sub : All \ Sift ⊆ (Finset.Icc 1 Y) ×ˢ (Finset.Icc 1 Y) := by
    intro p hp
    have hmemA := (Finset.mem_sdiff.mp hp).1
    have hnotS := (Finset.mem_sdiff.mp hp).2
    have ⟨hcb, hpr⟩ := Finset.mem_filter.mp hmemA
    have hIcc := cubic_val_mem_Icc_of_mem_coprimeBox hcb
    have hnotcop : ¬ Nat.Coprime (p.1 ^ 3 + 2 * p.2 ^ 3) (primorial Y) := by
      intro hcop
      exact hnotS (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hcb, hcop⟩, Finset.mem_filter.mpr ⟨hIcc, hpr⟩⟩)
    have hleY : p.1 ^ 3 + 2 * p.2 ^ 3 ≤ Y := by
      by_contra hgt
      push Not at hgt
      apply hnotcop
      rw [Nat.Prime.coprime_iff_not_dvd hpr]
      intro hdvd
      obtain ⟨q, hq_mem, hpq⟩ := prime_dvd_finset_prod hpr hdvd
      have hq_pr := (Finset.mem_filter.mp hq_mem).2
      have hq_le : q ≤ Y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq_mem).1).2
      have heq : p.1 ^ 3 + 2 * p.2 ^ 3 = q := (Nat.prime_dvd_prime_iff_eq hpr hq_pr).mp hpq
      omega
    have hprod := (Finset.mem_filter.mp hcb).1
    have ha1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hprod).1).1
    have hb1 : 1 ≤ p.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hprod).2).1
    have ha_le : p.1 ≤ p.1 ^ 3 := le_self_pow₀ ha1 (by norm_num)
    have hb_le : p.2 ≤ p.2 ^ 3 := le_self_pow₀ hb1 (by norm_num)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, by omega⟩, Finset.mem_Icc.mpr ⟨hb1, by omega⟩⟩
  have hcard_le : Sift.card ≤ All.card := Finset.card_le_card hsub
  have hdiff_card : All.card - Sift.card ≤ Y ^ 2 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hsub
    have h2 : (All \ Sift).card ≤ ((Finset.Icc 1 Y) ×ˢ (Finset.Icc 1 Y)).card :=
      Finset.card_le_card hdiff_sub
    rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, ← sq] at h2
    omega
  have hsub_eq : (All.card : ℝ) - (Sift.card : ℝ) = ((All.card - Sift.card : ℕ) : ℝ) :=
    (Nat.cast_sub hcard_le).symm
  change |(All.card : ℝ) - (Sift.card : ℝ)| ≤ (Y : ℝ) ^ 2
  rw [hsub_eq, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hdiff_card

/-- Any element `z : CubicInt` whose norm `z.norm.natAbs` is a rational prime is `Prime z`. -/
lemma prime_of_norm_natAbs_prime {z : CubicInt} (hp : z.norm.natAbs.Prime) : Prime z := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · intro hu
    have h1 := (isUnit_iff_norm_natAbs_eq_one z).mp hu
    exact hp.ne_one h1
  · intro a b hab
    have hmul : z.norm.natAbs = a.norm.natAbs * b.norm.natAbs := by
      rw [hab, CubicInt.norm_mul, Int.natAbs_mul]
    rcases hp.eq_one_or_self_of_dvd a.norm.natAbs ⟨b.norm.natAbs, hmul⟩ with ha1 | ha_self
    · left; exact (isUnit_iff_norm_natAbs_eq_one a).mpr ha1
    · right
      have hb1 : b.norm.natAbs = 1 := by
        rw [ha_self] at hmul
        exact mul_left_cancel₀ hp.ne_zero (by simpa [mul_one] using hmul.symm)
      exact (isUnit_iff_norm_natAbs_eq_one b).mpr hb1

/-- Prime-sum bridge for `bIdealWeight`: the prime sum of `bIdealWeight N Y` over `[1, 3*N^3]`
    differs from `idealCompScale N Y * siftedCubicPrimeCount (3 * N^3) Y` by at most
    `idealCompScale N Y * (3 * (Nat.sqrt (3 * N^3) : ℝ))`. -/
theorem abs_siftedCubicPrimeCount_sub_sum_bIdealWeight_le (N Y : ℕ) :
    |idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ) -
        ∑ p ∈ (Finset.Icc 1 (3 * N ^ 3)).filter Nat.Prime, bIdealWeight N Y p| ≤
      idealCompScale N Y * (3 * (Nat.sqrt (3 * N ^ 3) : ℝ)) := by
  rw [sum_bIdealWeight_eq_card_filter, ← mul_sub, abs_mul,
    abs_of_nonneg (idealCompScale_nonneg N Y)]
  refine mul_le_mul_of_nonneg_left ?_ (idealCompScale_nonneg N Y)
  set All := (siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => Prime z)
  set Deg1 := (siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter
    (fun z => z.norm.natAbs ∈ (Finset.Icc 1 (3 * N ^ 3)).filter Nat.Prime)
  have hsub : Deg1 ⊆ All := by
    intro z hz
    simp only [Deg1, All, Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, prime_of_norm_natAbs_prime hz.2.2⟩
  set BadPrimes := (Finset.Icc 1 (Nat.sqrt (3 * N ^ 3))).filter Nat.Prime
  have hdiff_sub : All \ Deg1 ⊆ BadPrimes.biUnion canonPrimesOver := by
    intro z hz
    have hmemA := (Finset.mem_sdiff.mp hz).1
    have hnotD := (Finset.mem_sdiff.mp hz).2
    have ⟨hsift, hpr⟩ := Finset.mem_filter.mp hmemA
    have ⟨hfd, _⟩ := Finset.mem_filter.mp hsift
    have ⟨hdom, hnorm_le⟩ := mem_fundDomainFinset.mp hfd
    have hcp : isCanonPrime z := ⟨hdom, hpr⟩
    obtain ⟨p, ⟨hp_pr, hp_mem⟩, _⟩ := mem_canonPrimesOver_unique hcp
    have hpos : 0 < z.norm := norm_pos_of_inFundDomain hdom
    have hnat : (z.norm.natAbs : ℤ) = z.norm := Int.natAbs_of_nonneg hpos.le
    have hnorm_le_nat : z.norm.natAbs ≤ 3 * N ^ 3 := by
      have h1 : (z.norm.natAbs : ℝ) ≤ (3 * N ^ 3 : ℕ) := by
        calc (z.norm.natAbs : ℝ) = (z.norm : ℝ) := by rw [← Int.cast_natCast, hnat]
          _ ≤ 3 * (N : ℝ) ^ 3 := hnorm_le
          _ = ((3 * N ^ 3 : ℕ) : ℝ) := by push_cast; rfl
      exact_mod_cast h1
    have hnot_deg1 : z.norm.natAbs ≠ p := by
      intro heq
      apply hnotD
      refine Finset.mem_filter.mpr ⟨hsift, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, hnorm_le_nat⟩, ?_⟩⟩
      · rw [heq]; exact hp_pr.pos
      · rw [heq]; exact hp_pr
    have hp_sq_le : p ^ 2 ≤ 3 * N ^ 3 := by
      rcases norm_natAbs_eq_pow_of_mem_canonPrimesOver hp_pr hp_mem with h1 | h2 | h3
      · exact absurd h1 hnot_deg1
      · omega
      · have hle : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right hp_pr.pos (by norm_num)
        omega
    have hp_le_sqrt : p ≤ Nat.sqrt (3 * N ^ 3) := by
      rw [Nat.le_sqrt]
      simpa [sq] using hp_sq_le
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.pos, hp_le_sqrt⟩, hp_pr⟩, hp_mem⟩
  have hcard_le : Deg1.card ≤ All.card := Finset.card_le_card hsub
  have hdiff_card : All.card - Deg1.card ≤ 3 * Nat.sqrt (3 * N ^ 3) := by
    have h1 := Finset.card_sdiff_add_card_eq_card hsub
    have h2 : (All \ Deg1).card ≤ (BadPrimes.biUnion canonPrimesOver).card :=
      Finset.card_le_card hdiff_sub
    have h3 : (BadPrimes.biUnion canonPrimesOver).card ≤ ∑ p ∈ BadPrimes, (canonPrimesOver p).card :=
      Finset.card_biUnion_le
    have h4 : ∑ p ∈ BadPrimes, (canonPrimesOver p).card ≤ ∑ _p ∈ BadPrimes, 3 :=
      Finset.sum_le_sum (fun p hp => card_canonPrimesOver_le_three (Finset.mem_filter.mp hp).2)
    rw [Finset.sum_const, smul_eq_mul] at h4
    have h5 : BadPrimes.card ≤ Nat.sqrt (3 * N ^ 3) := by
      calc BadPrimes.card ≤ (Finset.Icc 1 (Nat.sqrt (3 * N ^ 3))).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = Nat.sqrt (3 * N ^ 3) := by simp [Nat.card_Icc]
    omega
  have hsub_eq : (All.card : ℝ) - (Deg1.card : ℝ) = ((All.card - Deg1.card : ℕ) : ℝ) :=
    (Nat.cast_sub hcard_le).symm
  change |(All.card : ℝ) - (Deg1.card : ℝ)| ≤ 3 * (Nat.sqrt (3 * N ^ 3) : ℝ)
  rw [hsub_eq, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hdiff_card

/-- Reduction of the `AnalyticMellinClosureInterface.ideal_diff_of_nonvanishing` target to
    the prime-sum difference `|∑_{p <= 3*N^3} idealDiffWeight N Y p| <= δ * N^2 / log N`. -/
theorem ideal_comparison_diff_of_prime_diff
    (hprime : ∀ δ : ℝ, 0 < δ → ∀ Y₀ : ℕ, ∃ Y : ℕ, Y₀ ≤ Y ∧
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |∑ p ∈ (Finset.Icc 1 (3 * N ^ 3)).filter Nat.Prime, idealDiffWeight N Y p| ≤
          δ * ((N : ℝ) ^ 2) / Real.log (N : ℝ)) :
    ∀ δ : ℝ, 0 < δ → ∀ Y₀ : ℕ, ∃ Y : ℕ, Y₀ ≤ Y ∧
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |primePairCount N -
          idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ)| ≤
          δ * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
  intro δ hδ Y₀
  obtain ⟨Y, hYY₀, N₁, hN₁3, hN₁⟩ := hprime (δ / 3) (by positivity) Y₀
  -- Show Y^2 / (N^2 / log N) -> 0 and idealCompScale N Y * 3 * sqrt(3*N^3) / (N^2 / log N) -> 0
  have hlog_div : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (nhds 0) :=
    tendsto_log_div_nat
  have hY2_tend : Tendsto (fun N : ℕ => (Y : ℝ) ^ 2 * Real.log (N : ℝ) / (N : ℝ) ^ 2) atTop (nhds 0) := by
    have h1 := hlog_div.const_mul ((Y : ℝ) ^ 2)
    rw [mul_zero] at h1
    refine squeeze_zero' (Filter.Eventually.of_forall fun N => ?_) ?_ h1
    · by_cases hN0 : N = 0
      · subst hN0; simp
      · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
        have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
        positivity
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
      have hsq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      have hdiv : Real.log (N : ℝ) / (N : ℝ) ^ 2 ≤ Real.log (N : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_left hlog_nn (by linarith) hsq
      have hmul := mul_le_mul_of_nonneg_left hdiv (sq_nonneg (Y : ℝ))
      simpa [mul_div_assoc] using hmul
  have hC_nn : 0 ≤ idealMainTermConst Y := by
    unfold idealMainTermConst
    have h1 : 0 ≤ mainTermConst Y := mainTermConst_nonneg Y
    have h2 : 0 < gamma0 := gamma0_pos
    have h3 : 0 < ∏ p ∈ primeSet Y, Lchi3InvEulerFactor p 1 :=
      Finset.prod_pos (fun p hp => Lchi3InvEulerFactor_pos (Finset.mem_filter.mp hp).2 le_rfl)
    positivity
  have hB_tend : Tendsto (fun N : ℕ =>
      (idealMainTermConst Y * 2) * (Real.log (N : ℝ) / (N : ℝ))) atTop (nhds 0) := by
    simpa [mul_zero] using hlog_div.const_mul (idealMainTermConst Y * 2)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hY2_tend) (δ / 3) (by positivity)
  obtain ⟨N₃, hN₃⟩ := (Metric.tendsto_atTop.mp hB_tend) (δ / 3) (by positivity)
  refine ⟨Y, hYY₀, max N₁ (max N₂ (max N₃ 3)),
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)), fun N hN => ?_⟩
  have hN_ge_N₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge_N₂ : N₂ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN_ge_N₃ : N₃ ≤ N :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  have hN3 : 3 ≤ N :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hscale_pos : 0 < (N : ℝ) ^ 2 / Real.log (N : ℝ) := by positivity
  have h1 := abs_primePairCount_sub_sum_aIdealWeight_le N Y
  have h2 := abs_siftedCubicPrimeCount_sub_sum_bIdealWeight_le N Y
  have h3 := hN₁ N hN_ge_N₁
  have hsum_diff : ∑ p ∈ (Finset.Icc 1 (3 * N ^ 3)).filter Nat.Prime, idealDiffWeight N Y p =
      (∑ p ∈ (Finset.Icc 1 (3 * N ^ 3)).filter Nat.Prime, aIdealWeight N Y p) -
      (∑ p ∈ (Finset.Icc 1 (3 * N ^ 3)).filter Nat.Prime, bIdealWeight N Y p) := by
    unfold idealDiffWeight
    rw [Finset.sum_sub_distrib]
  rw [hsum_diff] at h3
  have hY2_bd : (Y : ℝ) ^ 2 ≤ (δ / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
    have hlt := hN₂ N hN_ge_N₂
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    have hmul := mul_le_mul_of_nonneg_right hlt.le hscale_pos.le
    have hlhs : (Y : ℝ) ^ 2 * Real.log (N : ℝ) / (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) =
        (Y : ℝ) ^ 2 := by field_simp [hN_pos.ne', hlog_pos.ne']
    have hrhs : δ / 3 * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) =
        (δ / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by ring
    linarith
  have hB_bd : idealCompScale N Y * (3 * (Nat.sqrt (3 * N ^ 3) : ℝ)) ≤
      (δ / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
    have hscale_eq : idealCompScale N Y = idealMainTermConst Y / (3 * (N : ℝ)) := by
      have hmul := idealCompScale_mul_three_cube (show 1 ≤ N by omega) Y
      have hN2_ne : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hN_pos.ne'
      have h1' : (idealCompScale N Y * (3 * (N : ℝ))) * (N : ℝ) ^ 2 =
          idealMainTermConst Y * (N : ℝ) ^ 2 := by
        calc (idealCompScale N Y * (3 * (N : ℝ))) * (N : ℝ) ^ 2
            = idealCompScale N Y * (3 * (N : ℝ) ^ 3) := by ring
          _ = idealMainTermConst Y * (N : ℝ) ^ 2 := hmul
      have h2' : idealCompScale N Y * (3 * (N : ℝ)) = idealMainTermConst Y :=
        mul_right_cancel₀ hN2_ne h1'
      exact eq_div_of_mul_eq (by positivity) h2'
    have hsqrt_le : (Nat.sqrt (3 * N ^ 3) : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by
      have hsq : (Nat.sqrt (3 * N ^ 3) : ℝ) ^ 2 ≤ (3 * N ^ 3 : ℕ) := by
        have hnat : Nat.sqrt (3 * N ^ 3) ^ 2 ≤ 3 * N ^ 3 := by
          simpa [sq] using Nat.sqrt_le (3 * N ^ 3)
        exact_mod_cast hnat
      have h3N3_le : ((3 * N ^ 3 : ℕ) : ℝ) ≤ (2 * (N : ℝ) ^ 2) ^ 2 := by
        push_cast
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
        nlinarith [sq_nonneg ((N : ℝ) - 1)]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt (3 * N ^ 3))]
    have hlt := hN₃ N hN_ge_N₃
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    have hmul := mul_le_mul_of_nonneg_right hlt.le hscale_pos.le
    have hrhs : δ / 3 * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) =
        (δ / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by ring
    have hlhs : idealMainTermConst Y * 2 * (Real.log (N : ℝ) / (N : ℝ)) *
        ((N : ℝ) ^ 2 / Real.log (N : ℝ)) = idealMainTermConst Y * (2 * (N : ℝ)) := by
      field_simp [hN_pos.ne', hlog_pos.ne']
    have hterm : idealCompScale N Y * (3 * (Nat.sqrt (3 * N ^ 3) : ℝ)) ≤
        idealMainTermConst Y * (2 * (N : ℝ)) := by
      rw [hscale_eq]
      have h1' : idealMainTermConst Y / (3 * (N : ℝ)) * (3 * (Nat.sqrt (3 * N ^ 3) : ℝ)) =
          idealMainTermConst Y * ((Nat.sqrt (3 * N ^ 3) : ℝ) / (N : ℝ)) := by
        field_simp [hN_pos.ne']
      rw [h1']
      refine mul_le_mul_of_nonneg_left ?_ hC_nn
      rw [div_le_iff₀ hN_pos]
      linarith
    linarith
  have hsplit : primePairCount N -
      idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ) =
      (primePairCount N - ∑ p ∈ (Finset.Icc 1 (3 * N ^ 3)).filter Nat.Prime, aIdealWeight N Y p) +
      ((∑ p ∈ (Finset.Icc 1 (3 * N ^ 3)).filter Nat.Prime, aIdealWeight N Y p) -
        (∑ p ∈ (Finset.Icc 1 (3 * N ^ 3)).filter Nat.Prime, bIdealWeight N Y p)) -
      (idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ) -
        ∑ p ∈ (Finset.Icc 1 (3 * N ^ 3)).filter Nat.Prime, bIdealWeight N Y p) := by ring
  rw [hsplit]
  have ht1 := abs_sub
    ((primePairCount N - ∑ p ∈ (Finset.Icc 1 (3 * N ^ 3)).filter Nat.Prime, aIdealWeight N Y p) +
      ((∑ p ∈ (Finset.Icc 1 (3 * N ^ 3)).filter Nat.Prime, aIdealWeight N Y p) -
        (∑ p ∈ (Finset.Icc 1 (3 * N ^ 3)).filter Nat.Prime, bIdealWeight N Y p)))
    (idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ) -
      ∑ p ∈ (Finset.Icc 1 (3 * N ^ 3)).filter Nat.Prime, bIdealWeight N Y p)
  have ht2 := abs_add_le
    (primePairCount N - ∑ p ∈ (Finset.Icc 1 (3 * N ^ 3)).filter Nat.Prime, aIdealWeight N Y p)
    ((∑ p ∈ (Finset.Icc 1 (3 * N ^ 3)).filter Nat.Prime, aIdealWeight N Y p) -
      (∑ p ∈ (Finset.Icc 1 (3 * N ^ 3)).filter Nat.Prime, bIdealWeight N Y p))
  have hsum_eps : (δ / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
      (δ / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
      (δ / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) =
      δ * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by ring
  linarith

/-! ## Section 3: Sifted Type I Asymptotics for `aIdealWeight` & `bIdealWeight` -/

/-- Exact inclusion-exclusion identity for sifted Type I sums of `aIdealWeight N Y`:
    for any `d` coprime to `primorial Y`,
      `∑_{n <= 3*N^3, d | n} aIdealWeight N Y n = ∑_{S ⊆ primeSet Y} (-1)^|S| * #(coprimeCubicDivSet N (d * ∏ p ∈ S, p))`. -/
lemma sum_typeI_aIdealWeight_eq_powerset (N Y d : ℕ) (hcop : Nat.Coprime d (primorial Y)) :
    (∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n), aIdealWeight N Y n) =
      ∑ S ∈ (primeSet Y).powerset,
        (-1 : ℝ) ^ S.card * ((coprimeCubicDivSet N (d * ∏ p ∈ S, p)).card : ℝ) := by
  rw [sum_aIdealWeight_eq_card_filter]
  have hfilt : (siftedCubicBox N Y).filter
        (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n)) =
      (coprimeCubicDivSet N d).filter
        (fun p => ∀ q ∈ primeSet Y, ¬ (q ∣ p.1 ^ 3 + 2 * p.2 ^ 3)) := by
    ext p
    simp only [siftedCubicBox, coprimeCubicDivSet, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hcb, hcop⟩, ⟨_, hdvd⟩⟩
      refine ⟨⟨hcb, hdvd⟩, fun q hq hq_dvd => ?_⟩
      have hq_pr := (Finset.mem_filter.mp hq).2
      have hq_prim : q ∣ primorial Y := Finset.dvd_prod_of_mem _ hq
      have hq1 : q ∣ 1 := hcop ▸ Nat.dvd_gcd hq_dvd hq_prim
      exact hq_pr.not_dvd_one hq1
    · rintro ⟨⟨hcb, hdvd⟩, hno⟩
      have hcop : Nat.Coprime (p.1 ^ 3 + 2 * p.2 ^ 3) (primorial Y) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne1
        obtain ⟨q, hq_pr, hq_gcd⟩ := Nat.exists_prime_and_dvd hne1
        have hq_val : q ∣ p.1 ^ 3 + 2 * p.2 ^ 3 := dvd_trans hq_gcd (Nat.gcd_dvd_left _ _)
        have hq_prim : q ∣ primorial Y := dvd_trans hq_gcd (Nat.gcd_dvd_right _ _)
        obtain ⟨r, hr_mem, hqr⟩ := prime_dvd_finset_prod hq_pr hq_prim
        have hr_pr := (Finset.mem_filter.mp hr_mem).2
        have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq_pr hr_pr).mp hqr
        exact hno q (heq ▸ hr_mem) hq_val
      exact ⟨⟨hcb, hcop⟩, ⟨cubic_val_mem_Icc_of_mem_coprimeBox hcb, hdvd⟩⟩
  rw [hfilt]
  set A := coprimeCubicDivSet N d
  have hind : ∀ p ∈ A,
      (if ∀ q ∈ primeSet Y, ¬ (q ∣ p.1 ^ 3 + 2 * p.2 ^ 3) then (1 : ℝ) else 0) =
        ∑ S ∈ (primeSet Y).powerset,
          (-1 : ℝ) ^ S.card * (if (∏ q ∈ S, q) ∣ p.1 ^ 3 + 2 * p.2 ^ 3 then (1 : ℝ) else 0) := by
    intro p _
    set D := (primeSet Y).filter (fun q => q ∣ p.1 ^ 3 + 2 * p.2 ^ 3)
    have hsum_eq : ∑ S ∈ (primeSet Y).powerset,
          (-1 : ℝ) ^ S.card * (if (∏ q ∈ S, q) ∣ p.1 ^ 3 + 2 * p.2 ^ 3 then (1 : ℝ) else 0) =
        ∑ S ∈ D.powerset, (-1 : ℝ) ^ S.card := by
      have hsub : D.powerset ⊆ (primeSet Y).powerset :=
        Finset.powerset_mono.mpr (Finset.filter_subset _ _)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun S hS => ?_
        have hSD : S ⊆ D := Finset.mem_powerset.mp hS
        have hSP : S ⊆ primeSet Y := fun q hq => (Finset.mem_filter.mp (hSD hq)).1
        have hdvd : (∏ q ∈ S, q) ∣ p.1 ^ 3 + 2 * p.2 ^ 3 :=
          (prod_primes_dvd_iff (fun q hq => (Finset.mem_filter.mp (hSP hq)).2) _).mpr
            (fun q hq => (Finset.mem_filter.mp (hSD hq)).2)
        simp [hdvd]
      · intro S hSP hnotD
        have hSsub : S ⊆ primeSet Y := Finset.mem_powerset.mp hSP
        have hndvd : ¬ ((∏ q ∈ S, q) ∣ p.1 ^ 3 + 2 * p.2 ^ 3) := by
          intro hdvd
          apply hnotD
          rw [Finset.mem_powerset]
          intro q hq
          exact Finset.mem_filter.mpr ⟨hSsub hq,
            (prod_primes_dvd_iff (fun r hr => (Finset.mem_filter.mp (hSsub hr)).2) _).mp hdvd q hq⟩
        simp [hndvd]
    rw [hsum_eq]
    have hbinom : ∑ S ∈ D.powerset, (-1 : ℝ) ^ S.card = ((-1 : ℝ) + 1) ^ D.card := by
      have := Finset.prod_add (fun _ : ℕ => (-1 : ℝ)) (fun _ : ℕ => (1 : ℝ)) D
      simp only [Finset.prod_const, one_pow, mul_one] at this
      exact this.symm
    rw [hbinom, neg_add_cancel]
    by_cases hD : D = ∅
    · have hall : ∀ q ∈ primeSet Y, ¬ (q ∣ p.1 ^ 3 + 2 * p.2 ^ 3) := by
        intro q hq hdvd
        have : q ∈ D := Finset.mem_filter.mpr ⟨hq, hdvd⟩
        rw [hD] at this; exact Finset.notMem_empty q this
      rw [hD, Finset.card_empty, pow_zero]
      split_ifs; rfl
    · have hnot : ¬ (∀ q ∈ primeSet Y, ¬ (q ∣ p.1 ^ 3 + 2 * p.2 ^ 3)) := by
        obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hD
        intro hall
        exact hall q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
      have hpos : D.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hD)
      simp only [hnot, ↓reduceIte, zero_pow hpos]
  calc ((A.filter (fun p => ∀ q ∈ primeSet Y, ¬ (q ∣ p.1 ^ 3 + 2 * p.2 ^ 3))).card : ℝ)
      = ∑ p ∈ A, (if ∀ q ∈ primeSet Y, ¬ (q ∣ p.1 ^ 3 + 2 * p.2 ^ 3) then (1 : ℝ) else 0) := by
          rw [Finset.sum_boole, Finset.filter_congr_decidable]
    _ = ∑ p ∈ A, ∑ S ∈ (primeSet Y).powerset,
          (-1 : ℝ) ^ S.card * (if (∏ q ∈ S, q) ∣ p.1 ^ 3 + 2 * p.2 ^ 3 then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl hind
    _ = ∑ S ∈ (primeSet Y).powerset, ∑ p ∈ A,
          (-1 : ℝ) ^ S.card * (if (∏ q ∈ S, q) ∣ p.1 ^ 3 + 2 * p.2 ^ 3 then (1 : ℝ) else 0) :=
          Finset.sum_comm
    _ = ∑ S ∈ (primeSet Y).powerset,
          (-1 : ℝ) ^ S.card * ((A.filter (fun p => (∏ q ∈ S, q) ∣ p.1 ^ 3 + 2 * p.2 ^ 3)).card : ℝ) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.mul_sum, Finset.sum_boole, Finset.filter_congr_decidable]
    _ = ∑ S ∈ (primeSet Y).powerset,
          (-1 : ℝ) ^ S.card * ((coprimeCubicDivSet N (d * ∏ q ∈ S, q)).card : ℝ) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          have hset : A.filter (fun p => (∏ q ∈ S, q) ∣ p.1 ^ 3 + 2 * p.2 ^ 3) =
              coprimeCubicDivSet N (d * ∏ q ∈ S, q) := by
            ext p
            simp only [A, coprimeCubicDivSet, Finset.mem_filter]
            have hSP : S ⊆ primeSet Y := Finset.mem_powerset.mp hS
            have hS_dvd : (∏ q ∈ S, q) ∣ primorial Y := Finset.prod_dvd_prod_of_subset S (primeSet Y) id hSP
            have hcopS : Nat.Coprime d (∏ q ∈ S, q) := hcop.coprime_dvd_right hS_dvd
            constructor
            · rintro ⟨⟨hcb, hd⟩, hS'⟩
              exact ⟨hcb, hcopS.mul_dvd_of_dvd_of_dvd hd hS'⟩
            · rintro ⟨hcb, hmul⟩
              exact ⟨⟨hcb, dvd_trans (dvd_mul_right d _) hmul⟩, dvd_trans (dvd_mul_left _ d) hmul⟩
          rw [hset]

/-- Euler product expansion for `∏_{p ∈ P} (1 - f p)` over `P.powerset`. -/
lemma sum_powerset_neg_one_pow_mul_prod (P : Finset ℕ) (f : ℕ → ℝ) :
    ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * (∏ p ∈ S, f p) = ∏ p ∈ P, (1 - f p) := by
  have h := Finset.prod_add (fun p : ℕ => -f p) (fun _ : ℕ => (1 : ℝ)) P
  have hlhs : ∏ p ∈ P, (-f p + 1) = ∏ p ∈ P, (1 - f p) :=
    Finset.prod_congr rfl fun _ _ => by ring
  rw [← hlhs, h]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [Finset.prod_const_one, mul_one]
  rw [show (∏ p ∈ S, -f p) = ∏ p ∈ S, ((-1 : ℝ) * f p) from
    Finset.prod_congr rfl fun _ _ => by ring]
  rw [Finset.prod_mul_distrib, Finset.prod_const]

/-- **Sifted Type I Asymptotic for `aIdealWeight N Y` up to `D <= N^(2 - δ) / primorial Y`**:
    For every `Y` and `0 < δ < 1`, there exist `C > 0` and `θ > 0` such that for all `N >= 2`
    and `1 <= D` with `D * primorial Y <= N^(2 - δ)`,
      `∑_{d <= D, sqf, Coprime d (primorial Y)} |∑_{d | n} aIdealWeight N Y n - M(N,Y) * typeIDensity d|
        <= C * N^(2 - θ)`. -/
theorem sum_abs_typeI_aIdealWeight_power_saving (Y : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (C θ : ℝ), 0 < C ∧ 0 < θ ∧ ∀ (N D : ℕ), 2 ≤ N → 1 ≤ D →
      ((D * primorial Y : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 - δ) →
      (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d (primorial Y)),
        |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n), aIdealWeight N Y n) -
          coprimeLatticeDensity 1 * (N : ℝ) ^ 2 *
            (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * typeIDensity d|) ≤
        C * (N : ℝ) ^ (2 - θ) := by
  obtain ⟨C₀, θ, hC₀_pos, hθ_pos, hmain⟩ :=
    sum_abs_coprimeCubicDivSet_sub_main_power_saving hδ0 hδ1
  refine ⟨(2 : ℝ) ^ (primeSet Y).card * C₀, θ, by positivity, hθ_pos, fun N D hN hD hD_le => ?_⟩
  set P := primeSet Y
  set D_big := D * primorial Y
  have hprim_pos : 1 ≤ primorial Y :=
    prod_primes_pos (fun p hp => (Finset.mem_filter.mp hp).2)
  have hD_big_pos : 1 ≤ D_big := Nat.mul_pos hD hprim_pos
  have hterm : ∀ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d (primorial Y)),
      |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n), aIdealWeight N Y n) -
        coprimeLatticeDensity 1 * (N : ℝ) ^ 2 *
          (∏ p ∈ P, (1 - typeIDensity p)) * typeIDensity d| ≤
      ∑ S ∈ P.powerset,
        |((coprimeCubicDivSet N (d * ∏ p ∈ S, p)).card : ℝ) -
          coprimeLatticeDensity 1 * typeIDensity (d * ∏ p ∈ S, p) * (N : ℝ) ^ 2| := by
    intro d hd
    have ⟨hd_Icc, hd_sqf, hd_cop⟩ := Finset.mem_filter.mp hd
    have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd_Icc).1
    rw [sum_typeI_aIdealWeight_eq_powerset N Y d hd_cop]
    rw [← sum_powerset_neg_one_pow_mul_prod P typeIDensity, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S hS => ?_)
    have hSP : S ⊆ P := Finset.mem_powerset.mp hS
    have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp (hSP hp)).2
    have hS_pos : 1 ≤ ∏ p ∈ S, p := prod_primes_pos hS_pr
    have hS_dvd : (∏ p ∈ S, p) ∣ primorial Y := Finset.prod_dvd_prod_of_subset S P id hSP
    have hcopS : Nat.Coprime d (∏ p ∈ S, p) := hd_cop.coprime_dvd_right hS_dvd
    have hdens_mul : typeIDensity (d * ∏ p ∈ S, p) = typeIDensity d * ∏ p ∈ S, typeIDensity p := by
      rw [typeIDensity_mul_of_coprime (by omega) (by omega) hcopS, typeIDensity_prod_of_primes hS_pr]
    have hfac : (-1 : ℝ) ^ S.card * ((coprimeCubicDivSet N (d * ∏ p ∈ S, p)).card : ℝ) -
        coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * ((-1 : ℝ) ^ S.card * ∏ p ∈ S, typeIDensity p) *
          typeIDensity d =
        (-1 : ℝ) ^ S.card * (((coprimeCubicDivSet N (d * ∏ p ∈ S, p)).card : ℝ) -
          coprimeLatticeDensity 1 * typeIDensity (d * ∏ p ∈ S, p) * (N : ℝ) ^ 2) := by
      rw [hdens_mul]; ring
    rw [hfac, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  calc ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d (primorial Y)),
        |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n), aIdealWeight N Y n) -
          coprimeLatticeDensity 1 * (N : ℝ) ^ 2 *
            (∏ p ∈ P, (1 - typeIDensity p)) * typeIDensity d|
      ≤ ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d (primorial Y)),
          ∑ S ∈ P.powerset,
            |((coprimeCubicDivSet N (d * ∏ p ∈ S, p)).card : ℝ) -
              coprimeLatticeDensity 1 * typeIDensity (d * ∏ p ∈ S, p) * (N : ℝ) ^ 2| :=
        Finset.sum_le_sum hterm
    _ = ∑ S ∈ P.powerset,
          ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d (primorial Y)),
            |((coprimeCubicDivSet N (d * ∏ p ∈ S, p)).card : ℝ) -
              coprimeLatticeDensity 1 * typeIDensity (d * ∏ p ∈ S, p) * (N : ℝ) ^ 2| :=
        Finset.sum_comm
    _ ≤ ∑ _S ∈ P.powerset, C₀ * (N : ℝ) ^ (2 - θ) := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hSP : S ⊆ P := Finset.mem_powerset.mp hS
        have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp (hSP hp)).2
        have hS_pos : 1 ≤ ∏ p ∈ S, p := prod_primes_pos hS_pr
        have hS_sqf : Squarefree (∏ p ∈ S, p) := squarefree_prod_of_primes hS_pr
        have hS_dvd : (∏ p ∈ S, p) ∣ primorial Y := Finset.prod_dvd_prod_of_subset S P id hSP
        have hS_le : ∏ p ∈ S, p ≤ primorial Y := Nat.le_of_dvd hprim_pos hS_dvd
        have hinj : Set.InjOn (fun d : ℕ => d * ∏ p ∈ S, p)
            ((Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d (primorial Y))) :=
          fun _ _ _ _ h => mul_right_cancel₀ (by omega) h
        have hsub : ((Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d (primorial Y))).image
              (fun d => d * ∏ p ∈ S, p) ⊆ (Finset.Icc 1 D_big).filter Squarefree := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨d, hd, rfl⟩
          have ⟨hd_Icc, hd_sqf, hd_cop⟩ := Finset.mem_filter.mp hd
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd_Icc).1
          have hdD : d ≤ D := (Finset.mem_Icc.mp hd_Icc).2
          have hcopS : Nat.Coprime d (∏ p ∈ S, p) := hd_cop.coprime_dvd_right hS_dvd
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hS_pos, ?_⟩, ?_⟩
          · exact Nat.mul_le_mul hdD hS_le
          · exact (Nat.squarefree_mul hcopS).mpr ⟨hd_sqf, hS_sqf⟩
        calc ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d (primorial Y)),
              |((coprimeCubicDivSet N (d * ∏ p ∈ S, p)).card : ℝ) -
                coprimeLatticeDensity 1 * typeIDensity (d * ∏ p ∈ S, p) * (N : ℝ) ^ 2|
            = ∑ m ∈ ((Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d (primorial Y))).image
                (fun d => d * ∏ p ∈ S, p),
                |((coprimeCubicDivSet N m).card : ℝ) -
                  coprimeLatticeDensity 1 * typeIDensity m * (N : ℝ) ^ 2| :=
              (Finset.sum_image (f := fun m : ℕ =>
                |((coprimeCubicDivSet N m).card : ℝ) -
                  coprimeLatticeDensity 1 * typeIDensity m * (N : ℝ) ^ 2|)
                (fun d₁ h₁ d₂ h₂ h => hinj h₁ h₂ h)).symm
          _ ≤ ∑ m ∈ (Finset.Icc 1 D_big).filter Squarefree,
                |((coprimeCubicDivSet N m).card : ℝ) -
                  coprimeLatticeDensity 1 * typeIDensity m * (N : ℝ) ^ 2| :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
          _ ≤ C₀ * (N : ℝ) ^ (2 - θ) := hmain N D_big hN hD_big_pos hD_le
    _ = (2 : ℝ) ^ P.card * C₀ * (N : ℝ) ^ (2 - θ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
        ring

/-- Multiplicative ideal Type I density `∏_{p ∈ d.primeFactors} idealTypeIDensity p`. -/
def idealTypeIDensityMul (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, idealTypeIDensity p

lemma idealTypeIDensity_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ idealTypeIDensity p := by
  unfold idealTypeIDensity
  linarith [idealLocalSurvival_le_one hp]

lemma idealTypeIDensity_le_four_div {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    idealTypeIDensity p ≤ 4 / (p : ℝ) := by
  have h1 := abs_typeIDensity_sub_idealTypeIDensity_le hp hp5
  have h2 := (abs_le.mp h1).1
  have htd : typeIDensity p = (cubicRootCount p : ℝ) / ((p : ℝ) + 1) := by
    rw [typeIDensity_prime hp, rhoCubic_eq_cubicRootCount]
  have hrc_le : (cubicRootCount p : ℝ) ≤ 3 := by exact_mod_cast cubicRootCount_le_three hp hp5
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp5r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have htd_le : typeIDensity p ≤ 3 / ((p : ℝ) + 1) := by
    rw [htd]; exact div_le_div_of_nonneg_right hrc_le (by linarith)
  have hbound : 3 / ((p : ℝ) + 1) + 6 / (p : ℝ) ^ 2 ≤ 4 / (p : ℝ) := by
    have hden1 : (0 : ℝ) < (p : ℝ) ^ 2 * ((p : ℝ) + 1) := by positivity
    rw [show 3 / ((p : ℝ) + 1) + 6 / (p : ℝ) ^ 2 =
        (3 * (p : ℝ) ^ 2 + 6 * (p : ℝ) + 6) / ((p : ℝ) ^ 2 * ((p : ℝ) + 1)) by
      field_simp [hp_pos.ne', (show (p : ℝ) + 1 ≠ 0 by linarith)]; ring]
    rw [div_le_div_iff₀ hden1 hp_pos]
    nlinarith
  linarith

/-! ## Section 5: Sifted Type I Asymptotic for `bIdealWeight` & Euler Product Proximity -/

/-- For a nonzero `z : CubicInt` and rational prime `p`, `p ∣ |N(z)|` iff some canonical
    prime `π ∈ canonPrimesOver p` divides `z`. -/
lemma prime_dvd_norm_natAbs_iff {p : ℕ} (hp : p.Prime) {z : CubicInt} (hz : z ≠ 0) :
    p ∣ z.norm.natAbs ↔ ∃ π ∈ canonPrimesOver p, π ∣ z := by
  constructor
  · intro hp_dvd_nz
    have hfac_prod : Associated (UniqueFactorizationMonoid.factors z).prod z :=
      UniqueFactorizationMonoid.factors_prod hz
    have hnorm_fac : (UniqueFactorizationMonoid.factors z).prod.norm.natAbs = z.norm.natAbs := by
      rcases hfac_prod with ⟨u, hu⟩
      conv_rhs => rw [← hu]
      rw [CubicInt.norm_mul, Int.natAbs_mul, (isUnit_iff_norm_natAbs_eq_one _).mp u.isUnit, mul_one]
    have hp_dvd_fprod : p ∣ (UniqueFactorizationMonoid.factors z).prod.norm.natAbs := by
      rwa [hnorm_fac]
    have hex_fac : ∀ M : Multiset CubicInt, p ∣ M.prod.norm.natAbs →
        ∃ q ∈ M, p ∣ q.norm.natAbs := by
      intro M
      induction M using Multiset.induction_on with
      | empty =>
        intro h
        rw [Multiset.prod_zero, CubicInt.norm_one] at h
        exact absurd h hp.not_dvd_one
      | cons a s ih =>
        intro h
        rw [Multiset.prod_cons, CubicInt.norm_mul, Int.natAbs_mul] at h
        rcases hp.dvd_mul.mp h with ha | hs
        · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
        · obtain ⟨q, hq, hqp⟩ := ih hs
          exact ⟨q, Multiset.mem_cons_of_mem hq, hqp⟩
    obtain ⟨q, hq_mem, hp_dvd_nq⟩ := hex_fac _ hp_dvd_fprod
    have hq_irr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_factor q hq_mem
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hq_ne : q ≠ 0 := hq_prime.ne_zero
    have hq_dvd_z : q ∣ z := UniqueFactorizationMonoid.dvd_of_mem_factors hq_mem
    have hcp : isCanonPrime (canonRep q) :=
      ⟨canonRep_inFundDomain hq_ne, (canonRep_associated hq_ne).prime_iff.mpr hq_prime⟩
    obtain ⟨r, ⟨hr_prime, hr_mem⟩, _⟩ := mem_canonPrimesOver_unique hcp
    have hnq_eq : (canonRep q).norm.natAbs = q.norm.natAbs := canonRep_norm_natAbs q
    have hr_pow : p ∣ r ^ 3 := by
      have hd3 := norm_natAbs_dvd_cube_of_mem_canonPrimesOver hr_prime hr_mem
      rw [hnq_eq] at hd3
      exact dvd_trans hp_dvd_nq hd3
    have hpr : p = r := (Nat.prime_dvd_prime_iff_eq hp hr_prime).mp (hp.dvd_of_dvd_pow hr_pow)
    rw [← hpr] at hr_mem
    have hc_dvd_z : canonRep q ∣ z :=
      (canonRep_associated hq_ne).dvd_iff_dvd_left.mpr hq_dvd_z
    exact ⟨canonRep q, hr_mem, hc_dvd_z⟩
  · rintro ⟨π, hπ, hdvd⟩
    have hp_dvd_npi : p ∣ π.norm.natAbs := by
      rcases norm_natAbs_eq_pow_of_mem_canonPrimesOver hp hπ with h1 | h2 | h3
      · rw [h1]
      · rw [h2]; exact dvd_pow_self p (by norm_num)
      · rw [h3]; exact dvd_pow_self p (by norm_num)
    have hnpi_dvd_nz : π.norm.natAbs ∣ z.norm.natAbs := by
      rcases hdvd with ⟨q, hq⟩
      exact ⟨q.norm.natAbs, by rw [hq, CubicInt.norm_mul, Int.natAbs_mul]⟩
    exact dvd_trans hp_dvd_npi hnpi_dvd_nz

/-- Inclusion-exclusion Type I asymptotic for `siftedFundDomain X Y` simultaneously requiring
    divisibility by `β` and by at least one canonical prime above each `p ∈ T`. -/
theorem typeI_sifted_ideal_count_forall_primes (Y : ℕ) :
    ∃ C_Y : ℝ, 0 < C_Y ∧ ∀ (T : Finset ℕ),
      (∀ p ∈ T, p.Prime ∧ Nat.Coprime p (primorial Y)) →
      ∀ (β : CubicInt), β ≠ 0 → Nat.Coprime β.norm.natAbs (primorial Y) →
        (∀ p ∈ T, ¬ (p ∣ β.norm.natAbs)) →
        ∀ X : ℝ, 0 < X →
          |(((siftedFundDomain X Y).filter
              (fun z => β ∣ z ∧ ∀ p ∈ T, ∃ π ∈ canonPrimesOver p, π ∣ z)).card : ℝ) -
            gamma0 * (X / (β.norm.natAbs : ℝ)) *
              (∏ p ∈ primeSet Y, idealLocalSurvival p) *
              (∏ p ∈ T, idealTypeIDensity p)| ≤
            C_Y * (7 : ℝ) ^ T.card *
              (X / ((β.norm.natAbs * ∏ p ∈ T, p : ℕ) : ℝ)) ^ ((2 : ℝ) / 3) := by
  obtain ⟨C_Y, hCY_pos, hCY⟩ := typeI_sifted_ideal_count Y
  refine ⟨C_Y, hCY_pos, ?_⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ β hβ hcop _ X hX
    simp only [Finset.notMem_empty, false_implies, implies_true, and_true, Finset.prod_empty,
      mul_one, Finset.card_empty, pow_zero]
    exact hCY β hβ hcop X hX
  | insert p T' hpT' ih =>
    intro hT β hβ hcop hndvd X hX
    have ⟨hp_pr, hp_copY⟩ := hT p (Finset.mem_insert_self p T')
    have hT' : ∀ q ∈ T', q.Prime ∧ Nat.Coprime q (primorial Y) :=
      fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hndvd_p : ¬ (p ∣ β.norm.natAbs) := hndvd p (Finset.mem_insert_self p T')
    set A : Finset CubicInt :=
      (siftedFundDomain X Y).filter
        (fun z => β ∣ z ∧ ∀ q ∈ T', ∃ π ∈ canonPrimesOver q, π ∣ z)
    set Pp : Finset CubicInt := canonPrimesOver p
    have hPp_cp : ∀ π ∈ Pp, isCanonPrime π :=
      fun π hπ => ((mem_canonPrimesOver_iff hp_pr).mp hπ).1
    have hA_filt : (siftedFundDomain X Y).filter
          (fun z => β ∣ z ∧ ∀ q ∈ insert p T', ∃ π ∈ canonPrimesOver q, π ∣ z) =
        A.filter (fun z => ∃ π ∈ Pp, π ∣ z) := by
      ext z
      simp only [A, Pp, Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]
      tauto
    have hcompl : ((A.filter (fun z => ∃ π ∈ Pp, π ∣ z)).card : ℝ) =
        (A.card : ℝ) - ((A.filter (fun z => ∀ π ∈ Pp, ¬ (π ∣ z))).card : ℝ) := by
      have hadd := Finset.card_filter_add_card_filter_not (s := A)
        (p := fun z => ∃ π ∈ Pp, π ∣ z)
      have hneg : A.filter (fun z => ¬ ∃ π ∈ Pp, π ∣ z) =
          A.filter (fun z => ∀ π ∈ Pp, ¬ (π ∣ z)) := by
        ext z; simp only [Finset.mem_filter, not_exists, not_and]
      rw [hneg] at hadd
      have haddR : ((A.filter (fun z => ∃ π ∈ Pp, π ∣ z)).card : ℝ) +
          ((A.filter (fun z => ∀ π ∈ Pp, ¬ (π ∣ z))).card : ℝ) = (A.card : ℝ) := by
        exact_mod_cast hadd
      linarith
    have hpow_ie := card_filter_not_dvd_eq_sum_powerset A Pp hPp_cp
    have hsum_erase : ((A.filter (fun z => ∃ π ∈ Pp, π ∣ z)).card : ℝ) =
        ∑ S ∈ Pp.powerset.erase ∅,
          (-1 : ℝ) ^ (S.card + 1) * ((A.filter (fun z => (∏ π ∈ S, π) ∣ z)).card : ℝ) := by
      rw [hcompl, hpow_ie]
      have hmem0 : (∅ : Finset CubicInt) ∈ Pp.powerset := Finset.empty_mem_powerset Pp
      rw [← Finset.add_sum_erase _ _ hmem0]
      simp only [Finset.card_empty, pow_zero, Finset.prod_empty, one_dvd, Finset.filter_true,
        one_mul, sub_add_cancel_left]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [pow_succ]; ring
    have hfilter_eq : ∀ S ∈ Pp.powerset.erase ∅,
        A.filter (fun z => (∏ π ∈ S, π) ∣ z) =
          (siftedFundDomain X Y).filter
            (fun z => (β * ∏ π ∈ S, π) ∣ z ∧ ∀ q ∈ T', ∃ π ∈ canonPrimesOver q, π ∣ z) := by
      intro S hS
      have hSP : S ⊆ Pp := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
      ext z
      simp only [A, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hzs, hβz, hT'z⟩, hSz⟩
        refine ⟨hzs, ?_, hT'z⟩
        rcases hβz with ⟨w, hw⟩
        rw [hw] at hSz
        have hS_dvd_w : (∏ π ∈ S, π) ∣ w := by
          rw [finset_prod_canonPrimes_dvd_iff (fun π hπ => hPp_cp π (hSP hπ)) w]
          intro π hπ
          have hπ_cp := hPp_cp π (hSP hπ)
          have hπ_dvd_bw : π ∣ β * w := dvd_trans (Finset.dvd_prod_of_mem _ hπ) hSz
          rcases hπ_cp.2.dvd_or_dvd hπ_dvd_bw with hπβ | hπw
          · exfalso
            have hp_dvd_β : p ∣ β.norm.natAbs :=
              (prime_dvd_norm_natAbs_iff hp_pr hβ).mpr ⟨π, hSP hπ, hπβ⟩
            exact hndvd_p hp_dvd_β
          · exact hπw
        rcases hS_dvd_w with ⟨u, hu⟩
        exact ⟨u, by rw [hw, hu]; ring⟩
      · rintro ⟨hzs, hmul, hT'z⟩
        exact ⟨⟨hzs, dvd_trans (dvd_mul_right β _) hmul, hT'z⟩,
          dvd_trans (dvd_mul_left _ β) hmul⟩
    -- Main term identity for `idealTypeIDensity p`:
    have hdens_eq : idealTypeIDensity p =
        ∑ S ∈ Pp.powerset.erase ∅,
          (-1 : ℝ) ^ (S.card + 1) / (∏ π ∈ S, (π.norm.natAbs : ℝ)) := by
      unfold idealTypeIDensity idealLocalSurvival
      rw [← sum_powerset_neg_one_pow_div_prod Pp (fun π => (π.norm.natAbs : ℝ))]
      have hmem0 : (∅ : Finset CubicInt) ∈ Pp.powerset := Finset.empty_mem_powerset Pp
      rw [← Finset.add_sum_erase _ _ hmem0]
      simp only [Finset.card_empty, pow_zero, Finset.prod_empty, div_one, sub_add_cancel_left]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [pow_succ]; ring
    rw [hA_filt, hsum_erase, Finset.prod_insert hpT', hdens_eq]
    have hmain_rew :
        gamma0 * (X / (β.norm.natAbs : ℝ)) * (∏ q ∈ primeSet Y, idealLocalSurvival q) *
          ((∑ S ∈ Pp.powerset.erase ∅,
              (-1 : ℝ) ^ (S.card + 1) / (∏ π ∈ S, (π.norm.natAbs : ℝ))) *
            ∏ q ∈ T', idealTypeIDensity q) =
        ∑ S ∈ Pp.powerset.erase ∅,
          (-1 : ℝ) ^ (S.card + 1) *
            (gamma0 * (X / ((β * ∏ π ∈ S, π).norm.natAbs : ℝ)) *
              (∏ q ∈ primeSet Y, idealLocalSurvival q) *
              (∏ q ∈ T', idealTypeIDensity q)) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [CubicInt.norm_mul, Int.natAbs_mul, norm_natAbs_finset_prod]
      push_cast
      ring
    rw [hmain_rew, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ S ∈ Pp.powerset.erase ∅,
        |(-1 : ℝ) ^ (S.card + 1) * ((A.filter (fun z => (∏ π ∈ S, π) ∣ z)).card : ℝ) -
          (-1 : ℝ) ^ (S.card + 1) *
            (gamma0 * (X / ((β * ∏ π ∈ S, π).norm.natAbs : ℝ)) *
              (∏ q ∈ primeSet Y, idealLocalSurvival q) *
              (∏ q ∈ T', idealTypeIDensity q))| ≤
        C_Y * (7 : ℝ) ^ T'.card *
          (X / ((β.norm.natAbs * ∏ q ∈ insert p T', q : ℕ) : ℝ)) ^ ((2 : ℝ) / 3) := by
      intro S hS
      have hS_ne0 : S ≠ ∅ := (Finset.mem_erase.mp hS).1
      have hSP : S ⊆ Pp := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
      rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hfilter_eq S hS]
      set γ : CubicInt := ∏ π ∈ S, π
      have hγ_ne : γ ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun π hπ => (hPp_cp π (hSP hπ)).2.ne_zero
      have hβγ_ne : β * γ ≠ 0 := mul_ne_zero hβ hγ_ne
      have hγ_norm_dvd : γ.norm.natAbs ∣ p ^ (3 * S.card) := by
        have hprod : γ.norm.natAbs = ∏ π ∈ S, π.norm.natAbs := norm_natAbs_finset_prod S
        rw [hprod]
        have hdvd : (∏ π ∈ S, π.norm.natAbs) ∣ ∏ _π ∈ S, p ^ 3 :=
          Finset.prod_dvd_prod_of_dvd _ _ fun π hπ =>
            norm_natAbs_dvd_cube_of_mem_canonPrimesOver hp_pr (hSP hπ)
        rw [Finset.prod_const, ← pow_mul] at hdvd
        exact hdvd
      have hγ_copY : Nat.Coprime γ.norm.natAbs (primorial Y) :=
        (hp_copY.pow_left (3 * S.card)).coprime_dvd_left hγ_norm_dvd
      have hβγ_copY : Nat.Coprime (β * γ).norm.natAbs (primorial Y) := by
        rw [CubicInt.norm_mul, Int.natAbs_mul]
        exact hcop.mul_left hγ_copY
      have hβγ_ndvd : ∀ q ∈ T', ¬ (q ∣ (β * γ).norm.natAbs) := by
        intro q hq hdvd_q
        have hq_pr := (hT' q hq).1
        rw [CubicInt.norm_mul, Int.natAbs_mul] at hdvd_q
        rcases hq_pr.dvd_mul.mp hdvd_q with hqβ | hqγ
        · exact hndvd q (Finset.mem_insert_of_mem hq) hqβ
        · have hqp3 : q ∣ p ^ (3 * S.card) := dvd_trans hqγ hγ_norm_dvd
          have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq_pr hp_pr).mp (hq_pr.dvd_of_dvd_pow hqp3)
          exact hpT' (hqp ▸ hq)
      have hih := ih hT' (β * γ) hβγ_ne hβγ_copY hβγ_ndvd X hX
      -- Since `S` is nonempty, `p ∣ γ.norm.natAbs`, hence `p ≤ γ.norm.natAbs`.
      obtain ⟨π₀, hπ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS_ne0
      have hp_dvd_γ : p ∣ γ.norm.natAbs := by
        have hp_dvd_π₀ : p ∣ π₀.norm.natAbs := by
          rcases norm_natAbs_eq_pow_of_mem_canonPrimesOver hp_pr (hSP hπ₀) with h1 | h2 | h3
          · rw [h1]
          · rw [h2]; exact dvd_pow_self p (by norm_num)
          · rw [h3]; exact dvd_pow_self p (by norm_num)
        have hπ₀_dvd_γ : π₀.norm.natAbs ∣ γ.norm.natAbs := by
          rw [norm_natAbs_finset_prod]
          exact Finset.dvd_prod_of_mem _ hπ₀
        exact dvd_trans hp_dvd_π₀ hπ₀_dvd_γ
      have hγ_norm_pos : 0 < γ.norm.natAbs :=
        Int.natAbs_pos.mpr (mt (CubicInt.norm_eq_zero_iff γ).mp hγ_ne)
      have hp_le_γ : p ≤ γ.norm.natAbs := Nat.le_of_dvd hγ_norm_pos hp_dvd_γ
      have hβ_norm_pos : 0 < β.norm.natAbs :=
        Int.natAbs_pos.mpr (mt (CubicInt.norm_eq_zero_iff β).mp hβ)
      have hprodT'_pos : 0 < ∏ q ∈ T', q :=
        prod_primes_pos fun q hq => (hT' q hq).1
      have hden_le : (β.norm.natAbs * ∏ q ∈ insert p T', q : ℕ) ≤
          (β * γ).norm.natAbs * ∏ q ∈ T', q := by
        rw [Finset.prod_insert hpT', CubicInt.norm_mul, Int.natAbs_mul]
        calc β.norm.natAbs * (p * ∏ q ∈ T', q)
            = (β.norm.natAbs * p) * ∏ q ∈ T', q := by ring
          _ ≤ (β.norm.natAbs * γ.norm.natAbs) * ∏ q ∈ T', q :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp_le_γ)
      have hden_pos : (0 : ℝ) < ((β.norm.natAbs * ∏ q ∈ insert p T', q : ℕ) : ℝ) := by
        have : 0 < β.norm.natAbs * ∏ q ∈ insert p T', q := by
          rw [Finset.prod_insert hpT']
          exact Nat.mul_pos hβ_norm_pos (Nat.mul_pos hp_pr.pos hprodT'_pos)
        exact_mod_cast this
      have hdiv_le : X / (((β * γ).norm.natAbs * ∏ q ∈ T', q : ℕ) : ℝ) ≤
          X / ((β.norm.natAbs * ∏ q ∈ insert p T', q : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left hX.le hden_pos (by exact_mod_cast hden_le)
      have hrpow_le : (X / (((β * γ).norm.natAbs * ∏ q ∈ T', q : ℕ) : ℝ)) ^ ((2 : ℝ) / 3) ≤
          (X / ((β.norm.natAbs * ∏ q ∈ insert p T', q : ℕ) : ℝ)) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (div_nonneg hX.le (Nat.cast_nonneg _)) hdiv_le (by norm_num)
      exact hih.trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
    calc ∑ S ∈ Pp.powerset.erase ∅,
          |(-1 : ℝ) ^ (S.card + 1) * ((A.filter (fun z => (∏ π ∈ S, π) ∣ z)).card : ℝ) -
            (-1 : ℝ) ^ (S.card + 1) *
              (gamma0 * (X / ((β * ∏ π ∈ S, π).norm.natAbs : ℝ)) *
                (∏ q ∈ primeSet Y, idealLocalSurvival q) *
                (∏ q ∈ T', idealTypeIDensity q))|
        ≤ ∑ _S ∈ Pp.powerset.erase ∅,
            C_Y * (7 : ℝ) ^ T'.card *
              (X / ((β.norm.natAbs * ∏ q ∈ insert p T', q : ℕ) : ℝ)) ^ ((2 : ℝ) / 3) :=
          Finset.sum_le_sum hterm
      _ = ((Pp.powerset.erase ∅).card : ℝ) *
            (C_Y * (7 : ℝ) ^ T'.card *
              (X / ((β.norm.natAbs * ∏ q ∈ insert p T', q : ℕ) : ℝ)) ^ ((2 : ℝ) / 3)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (7 : ℝ) *
            (C_Y * (7 : ℝ) ^ T'.card *
              (X / ((β.norm.natAbs * ∏ q ∈ insert p T', q : ℕ) : ℝ)) ^ ((2 : ℝ) / 3)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard_le : (Pp.powerset.erase ∅).card ≤ 7 := by
            rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset Pp), Finset.card_powerset]
            have h3 : Pp.card ≤ 3 := card_canonPrimesOver_le_three hp_pr
            have hpow : 2 ^ Pp.card ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) h3
            omega
          exact_mod_cast hcard_le
      _ = C_Y * (7 : ℝ) ^ (insert p T').card *
            (X / ((β.norm.natAbs * ∏ q ∈ insert p T', q : ℕ) : ℝ)) ^ ((2 : ℝ) / 3) := by
          rw [Finset.card_insert_of_notMem hpT', pow_succ]; ring

/-- Sifted Type I asymptotic for `bIdealWeight N Y` (already scaled by `idealCompScale N Y`),
    matching the exact main-term prefactor `coprimeLatticeDensity 1 * N^2 * ∏_{p ≤ Y} (1 - typeIDensity p)`
    of `aIdealWeight N Y`. -/
theorem typeI_bIdealWeight_le (Y : ℕ) :
    ∃ C_Y : ℝ, 0 < C_Y ∧ ∀ (N d : ℕ), 1 ≤ N → Squarefree d → Nat.Coprime d (primorial Y) →
      |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n), bIdealWeight N Y n) -
        coprimeLatticeDensity 1 * (N : ℝ) ^ 2 *
          (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * idealTypeIDensityMul d| ≤
        C_Y * (7 : ℝ) ^ d.primeFactors.card * (N : ℝ) *
          ((1 : ℝ) / (d : ℝ)) ^ ((2 : ℝ) / 3) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := typeI_sifted_ideal_count_forall_primes Y
  have hsc1_pos : 0 < idealCompScale 1 Y := by
    unfold idealCompScale
    have h1_pos : 0 < coprimeLatticeDensity 1 := coprimeLatticeDensity_one_pos
    have h2_pos : 0 < ∏ p ∈ primeSet Y, (1 - typeIDensity p) :=
      Finset.prod_pos fun p hp => one_sub_typeIDensity_pos (Finset.mem_filter.mp hp).2
    have h3_pos : 0 < ∏ p ∈ primeSet Y, idealLocalSurvival p :=
      Finset.prod_pos fun p hp => idealLocalSurvival_pos (Finset.mem_filter.mp hp).2
    have hg_pos : 0 < gamma0 := gamma0_pos
    positivity
  have hmainY_pos : 0 < idealMainTermConst Y := by
    have h1 := idealCompScale_mul_three_cube (N := 1) le_rfl Y
    norm_num at h1
    linarith
  refine ⟨C₀ * idealMainTermConst Y, by positivity, fun N d hN hd_sqf hd_cop => ?_⟩
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_sqf.ne_zero
  have hd_prod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd_sqf
  have hT : ∀ p ∈ d.primeFactors, p.Prime ∧ Nat.Coprime p (primorial Y) := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, hd_cop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)⟩
  have hndvd : ∀ p ∈ d.primeFactors, ¬ (p ∣ (1 : CubicInt).norm.natAbs) := by
    intro p hp h
    rw [CubicInt.norm_one] at h
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one h
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hXpos : (0 : ℝ) < 3 * (N : ℝ) ^ 3 := by positivity
  have hmain := hC₀ d.primeFactors hT 1 one_ne_zero (by simp [CubicInt.norm_one]) hndvd
    (3 * (N : ℝ) ^ 3) hXpos
  simp only [CubicInt.norm_one, Int.natAbs_one, Nat.cast_one, div_one, one_mul, hd_prod] at hmain
  have hfib : ((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => d ∣ z.norm.natAbs)).card =
      ∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n),
        ((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => z.norm.natAbs = n)).card := by
    have hmaps : ∀ z ∈ (siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => d ∣ z.norm.natAbs),
        z.norm.natAbs ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n) := by
      intro z hz
      have ⟨hzs, hdz⟩ := Finset.mem_filter.mp hz
      have hzfd := (Finset.mem_filter.mp hzs).1
      have ⟨hdom, hzle⟩ := mem_fundDomainFinset.mp hzfd
      have hzpos : 0 < z.norm := norm_pos_of_inFundDomain hdom
      have hznat : (z.norm.natAbs : ℤ) = z.norm := Int.natAbs_of_nonneg hzpos.le
      have hleR : (z.norm.natAbs : ℝ) ≤ (3 * N ^ 3 : ℕ) := by
        have : (z.norm.natAbs : ℝ) = (z.norm : ℝ) := by rw [← Int.cast_natCast, hznat]
        rw [this]; push_cast; exact hzle
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by exact_mod_cast hleR⟩, hdz⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hdn := (Finset.mem_filter.mp hn).2
    congr 1; ext z; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hzs, _⟩, rfl⟩; exact ⟨hzs, rfl⟩
    · rintro ⟨hzs, rfl⟩; exact ⟨⟨hzs, hdn⟩, rfl⟩
  have hfilt_eq : (siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => d ∣ z.norm.natAbs) =
      (siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter
        (fun z => (1 : CubicInt) ∣ z ∧ ∀ p ∈ d.primeFactors, ∃ π ∈ canonPrimesOver p, π ∣ z) := by
    ext z
    simp only [Finset.mem_filter, one_dvd, true_and]
    refine and_congr_right fun hzs => ?_
    have hz_ne : z ≠ 0 := ne_zero_of_inFundDomain (mem_fundDomainFinset.mp (Finset.mem_filter.mp hzs).1).1
    constructor
    · intro hdz p hp
      exact (prime_dvd_norm_natAbs_iff (Nat.prime_of_mem_primeFactors hp) hz_ne).mp
        (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hdz)
    · intro hex
      rw [← hd_prod]
      exact Finset.prod_primes_dvd z.norm.natAbs
        (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
        (fun p hp => (prime_dvd_norm_natAbs_iff (Nat.prime_of_mem_primeFactors hp) hz_ne).mpr (hex p hp))
  have hsum_eq : (∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n), bIdealWeight N Y n) =
      idealCompScale N Y *
        (((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter
          (fun z => (1 : CubicInt) ∣ z ∧ ∀ p ∈ d.primeFactors, ∃ π ∈ canonPrimesOver p, π ∣ z)).card : ℝ) := by
    unfold bIdealWeight
    rw [← Finset.mul_sum, ← hfilt_eq]
    congr 1
    exact_mod_cast hfib.symm
  have hsc_pos : 0 < idealCompScale N Y := by
    have h := idealCompScale_mul_three_cube hN Y
    have hrhs_pos : 0 < idealMainTermConst Y * (N : ℝ) ^ 2 := by positivity
    nlinarith [show (0 : ℝ) < 3 * (N : ℝ) ^ 3 by positivity]
  have hsc_main : idealCompScale N Y * (gamma0 * (3 * (N : ℝ) ^ 3) *
        (∏ p ∈ primeSet Y, idealLocalSurvival p)) =
      coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (∏ p ∈ primeSet Y, (1 - typeIDensity p)) := by
    unfold idealCompScale
    have hden_ne : gamma0 * (3 * (N : ℝ) ^ 3) * (∏ p ∈ primeSet Y, idealLocalSurvival p) ≠ 0 := by
      have hg : 0 < gamma0 := gamma0_pos
      have hsurv : 0 < ∏ p ∈ primeSet Y, idealLocalSurvival p :=
        Finset.prod_pos fun p hp => idealLocalSurvival_pos (Finset.mem_filter.mp hp).2
      positivity
    exact div_mul_cancel₀ _ hden_ne
  rw [hsum_eq]
  have hrew : idealCompScale N Y *
        (((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter
          (fun z => (1 : CubicInt) ∣ z ∧ ∀ p ∈ d.primeFactors, ∃ π ∈ canonPrimesOver p, π ∣ z)).card : ℝ) -
      coprimeLatticeDensity 1 * (N : ℝ) ^ 2 *
        (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * idealTypeIDensityMul d =
      idealCompScale N Y *
        ((((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter
          (fun z => (1 : CubicInt) ∣ z ∧ ∀ p ∈ d.primeFactors, ∃ π ∈ canonPrimesOver p, π ∣ z)).card : ℝ) -
          gamma0 * (3 * (N : ℝ) ^ 3) * (∏ p ∈ primeSet Y, idealLocalSurvival p) *
            (∏ p ∈ d.primeFactors, idealTypeIDensity p)) := by
    unfold idealTypeIDensityMul
    rw [mul_sub, ← mul_assoc, hsc_main]
  rw [hrew, abs_mul, abs_of_pos hsc_pos]
  have hsc_eq : idealCompScale N Y = idealMainTermConst Y / (3 * (N : ℝ)) := by
    have h := idealCompScale_mul_three_cube hN Y
    field_simp [hNpos.ne'] at h ⊢
    linarith
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hrpow : ((3 * (N : ℝ) ^ 3) / (d : ℝ)) ^ ((2 : ℝ) / 3) =
      (3 * (N : ℝ) ^ 3) ^ ((2 : ℝ) / 3) * ((1 : ℝ) / (d : ℝ)) ^ ((2 : ℝ) / 3) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; ring
  have h3N3_rpow : (3 * (N : ℝ) ^ 3) ^ ((2 : ℝ) / 3) ≤ 3 * (N : ℝ) ^ 2 := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    have hN3 : ((N : ℝ) ^ 3) ^ ((2 : ℝ) / 3) = (N : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_mul hNpos.le]
      norm_num
    have h3 : (3 : ℝ) ^ ((2 : ℝ) / 3) ≤ 3 := by
      calc (3 : ℝ) ^ ((2 : ℝ) / 3) ≤ (3 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 3 := Real.rpow_one 3
    rw [hN3]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  calc idealCompScale N Y *
        |(((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter
          (fun z => (1 : CubicInt) ∣ z ∧ ∀ p ∈ d.primeFactors, ∃ π ∈ canonPrimesOver p, π ∣ z)).card : ℝ) -
          gamma0 * (3 * (N : ℝ) ^ 3) * (∏ p ∈ primeSet Y, idealLocalSurvival p) *
            (∏ p ∈ d.primeFactors, idealTypeIDensity p)|
      ≤ idealCompScale N Y *
          (C₀ * (7 : ℝ) ^ d.primeFactors.card * ((3 * (N : ℝ) ^ 3) / (d : ℝ)) ^ ((2 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left hmain hsc_pos.le
    _ = (idealMainTermConst Y / (3 * (N : ℝ))) *
          (C₀ * (7 : ℝ) ^ d.primeFactors.card *
            ((3 * (N : ℝ) ^ 3) ^ ((2 : ℝ) / 3) * ((1 : ℝ) / (d : ℝ)) ^ ((2 : ℝ) / 3))) := by
        rw [hsc_eq, hrpow]
    _ ≤ (idealMainTermConst Y / (3 * (N : ℝ))) *
          (C₀ * (7 : ℝ) ^ d.primeFactors.card *
            ((3 * (N : ℝ) ^ 2) * ((1 : ℝ) / (d : ℝ)) ^ ((2 : ℝ) / 3))) := by
        gcongr
    _ = C₀ * idealMainTermConst Y * (7 : ℝ) ^ d.primeFactors.card * (N : ℝ) *
          ((1 : ℝ) / (d : ℝ)) ^ ((2 : ℝ) / 3) := by
        field_simp [hNpos.ne']

/-- Elementary product perturbation bound: if `|x i - 1| ≤ c i` with `0 ≤ c i` for all `i ∈ S`,
    then `|∏ i ∈ S, x i - 1| ≤ (∏ i ∈ S, (1 + c i)) - 1`. -/
lemma abs_prod_sub_one_le_prod_one_add {ι : Type*} (S : Finset ι) (x c : ι → ℝ)
    (hc : ∀ i ∈ S, 0 ≤ c i) (hx : ∀ i ∈ S, |x i - 1| ≤ c i) :
    |(∏ i ∈ S, x i) - 1| ≤ (∏ i ∈ S, (1 + c i)) - 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hca : 0 ≤ c a := hc a (Finset.mem_insert_self a s)
    have hxa : |x a - 1| ≤ c a := hx a (Finset.mem_insert_self a s)
    have hih := ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
      (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    have hprod_ge1 : 1 ≤ ∏ i ∈ s, (1 + c i) := by
      have hsub : ∀ U : Finset ι, (∀ i ∈ U, 0 ≤ c i) → 1 ≤ ∏ i ∈ U, (1 + c i) := by
        intro U
        induction U using Finset.induction_on with
        | empty => intro _; simp
        | insert b t hb ihU =>
          intro hU
          rw [Finset.prod_insert hb]
          have h1 : 1 ≤ 1 + c b := by linarith [hU b (Finset.mem_insert_self b t)]
          have h2 : 1 ≤ ∏ i ∈ t, (1 + c i) := ihU fun i hi => hU i (Finset.mem_insert_of_mem hi)
          nlinarith
      exact hsub s (fun i hi => hc i (Finset.mem_insert_of_mem hi))
    have hx_le : |x a| ≤ 1 + c a := by
      have := abs_add_le (x a - 1) 1
      simp only [sub_add_cancel, abs_one] at this
      linarith
    have hsplit : x a * (∏ i ∈ s, x i) - 1 =
        x a * ((∏ i ∈ s, x i) - 1) + (x a - 1) := by ring
    rw [hsplit]
    calc |x a * ((∏ i ∈ s, x i) - 1) + (x a - 1)|
        ≤ |x a * ((∏ i ∈ s, x i) - 1)| + |x a - 1| := abs_add_le _ _
      _ = |x a| * |(∏ i ∈ s, x i) - 1| + |x a - 1| := by rw [abs_mul]
      _ ≤ (1 + c a) * ((∏ i ∈ s, (1 + c i)) - 1) + c a := by
          gcongr
      _ = (1 + c a) * (∏ i ∈ s, (1 + c i)) - 1 := by ring

/-- Uniform Euler-product proximity: for `Y ≥ 24` and any finite set `P` of primes `p > Y`,
    `|∏_{p ∈ P} (1 - typeIDensity p) - ∏_{p ∈ P} (1 - idealTypeIDensity p)|
      ≤ (∏_{p ∈ P} (1 - idealTypeIDensity p)) * (24 / Y)`. -/
theorem abs_prod_one_sub_typeIDensity_sub_ideal_le {Y : ℕ} (hY : 24 ≤ Y) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Y < p) :
    |(∏ p ∈ P, (1 - typeIDensity p)) - (∏ p ∈ P, (1 - idealTypeIDensity p))| ≤
      (∏ p ∈ P, (1 - idealTypeIDensity p)) * (24 / (Y : ℝ)) := by
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hsurv_ge : ∀ p ∈ P, (1 / 2 : ℝ) ≤ 1 - idealTypeIDensity p := by
    intro p hp
    have ⟨hpr, hgt⟩ := hP p hp
    have h4 := idealTypeIDensity_le_four_div hpr (by omega)
    have hp8 : (8 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 8 ≤ p by omega)
    have hle : 4 / (p : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hsurv_pos : ∀ p ∈ P, 0 < 1 - idealTypeIDensity p :=
    fun p hp => lt_of_lt_of_le (by norm_num) (hsurv_ge p hp)
  have hprod_pos : 0 < ∏ p ∈ P, (1 - idealTypeIDensity p) :=
    Finset.prod_pos hsurv_pos
  have hfactor : (∏ p ∈ P, (1 - typeIDensity p)) - (∏ p ∈ P, (1 - idealTypeIDensity p)) =
      (∏ p ∈ P, (1 - idealTypeIDensity p)) *
        ((∏ p ∈ P, ((1 - typeIDensity p) / (1 - idealTypeIDensity p))) - 1) := by
    rw [Finset.prod_div_distrib, mul_sub, mul_one, mul_div_cancel₀ _ hprod_pos.ne']
  rw [hfactor, abs_mul, abs_of_pos hprod_pos]
  refine mul_le_mul_of_nonneg_left ?_ hprod_pos.le
  have hratio : ∀ p ∈ P,
      |(1 - typeIDensity p) / (1 - idealTypeIDensity p) - 1| ≤ 12 / (p : ℝ) ^ 2 := by
    intro p hp
    have ⟨hpr, hgt⟩ := hP p hp
    have hb_pos := hsurv_pos p hp
    have hb_ge := hsurv_ge p hp
    have hsub : (1 - typeIDensity p) / (1 - idealTypeIDensity p) - 1 =
        (idealTypeIDensity p - typeIDensity p) / (1 - idealTypeIDensity p) := by
      field_simp [hb_pos.ne']; ring
    rw [hsub, abs_div, abs_of_pos hb_pos, abs_sub_comm]
    have hnum := abs_typeIDensity_sub_idealTypeIDensity_le hpr (by omega)
    calc |typeIDensity p - idealTypeIDensity p| / (1 - idealTypeIDensity p)
        ≤ (6 / (p : ℝ) ^ 2) / (1 / 2) :=
          div_le_div₀ (by positivity) hnum (by norm_num) hb_ge
      _ = 12 / (p : ℝ) ^ 2 := by ring
  have hpert := abs_prod_sub_one_le_prod_one_add P
    (fun p => (1 - typeIDensity p) / (1 - idealTypeIDensity p))
    (fun p => 12 / (p : ℝ) ^ 2)
    (fun p _ => by positivity) hratio
  have hprod_exp : ∏ p ∈ P, (1 + 12 / (p : ℝ) ^ 2) ≤
      Real.exp (∑ p ∈ P, 12 / (p : ℝ) ^ 2) := by
    rw [Real.exp_sum]
    have hle : ∀ U : Finset ℕ, ∏ p ∈ U, (1 + 12 / (p : ℝ) ^ 2) ≤ ∏ p ∈ U, Real.exp (12 / (p : ℝ) ^ 2) := by
      intro U
      induction U using Finset.induction_on with
      | empty => simp
      | insert a s ha ihU =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have h1 : 1 + 12 / (a : ℝ) ^ 2 ≤ Real.exp (12 / (a : ℝ) ^ 2) := by
          linarith [Real.add_one_le_exp (12 / (a : ℝ) ^ 2)]
        have hnn1 : 0 ≤ 1 + 12 / (a : ℝ) ^ 2 := by positivity
        have hnn2 : 0 ≤ ∏ p ∈ s, (1 + 12 / (p : ℝ) ^ 2) :=
          Finset.prod_nonneg fun p _ => by positivity
        have hnn3 : 0 ≤ Real.exp (12 / (a : ℝ) ^ 2) := (Real.exp_pos _).le
        exact mul_le_mul h1 ihU hnn2 hnn3
    exact hle P
  -- Bound `∑ p ∈ P, 12 / p^2 ≤ 12 / Y` by telescoping `1 / p^2 ≤ 1 / (p - 1) - 1 / p`.
  have hsum_le : ∑ p ∈ P, 12 / (p : ℝ) ^ 2 ≤ 12 / (Y : ℝ) := by
    have hP_sub : P ⊆ Finset.Icc (Y + 1) (P.sup id + Y + 1) := by
      intro p hp
      have hgt := (hP p hp).2
      have hle : p ≤ P.sup id := Finset.le_sup (f := id) hp
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    set M : ℕ := P.sup id + Y + 1
    have htele_eq : ∀ K : ℕ, Y ≤ K →
        ∑ n ∈ Finset.Icc (Y + 1) K, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
          1 / (Y : ℝ) - 1 / (K : ℝ) := by
      intro K hYK
      induction K, hYK using Nat.le_induction with
      | base =>
        have hemp : Finset.Icc (Y + 1) Y = ∅ := by
          ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hemp]; simp
      | succ k hk ih =>
        have hIcc : Finset.Icc (Y + 1) (k + 1) = insert (k + 1) (Finset.Icc (Y + 1) k) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : k + 1 ∉ Finset.Icc (Y + 1) k := by simp
        rw [hIcc, Finset.sum_insert hnot, ih]
        simp only [Nat.add_sub_cancel]
        ring
    have htele : ∑ n ∈ Finset.Icc (Y + 1) M, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (Y : ℝ) := by
      have hterm : ∀ n ∈ Finset.Icc (Y + 1) M,
          (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
        intro n hn
        have hn1 : Y + 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hnm_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
        have hnm_pos : (0 : ℝ) < (n : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
          linarith
        rw [hnm_eq]
        rw [show 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) by
          field_simp [hnm_pos.ne', hn_pos.ne']; ring]
        refine div_le_div_of_nonneg_left (by norm_num) (mul_pos hnm_pos hn_pos) ?_
        nlinarith
      calc ∑ n ∈ Finset.Icc (Y + 1) M, (1 : ℝ) / (n : ℝ) ^ 2
          ≤ ∑ n ∈ Finset.Icc (Y + 1) M, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = 1 / (Y : ℝ) - 1 / (M : ℝ) := htele_eq M (by omega)
        _ ≤ 1 / (Y : ℝ) := by
            have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
            linarith
    calc ∑ p ∈ P, 12 / (p : ℝ) ^ 2
        = 12 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ 12 * ∑ n ∈ Finset.Icc (Y + 1) M, (1 : ℝ) / (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ => by positivity) (by norm_num)
      _ ≤ 12 * (1 / (Y : ℝ)) := mul_le_mul_of_nonneg_left htele (by norm_num)
      _ = 12 / (Y : ℝ) := by ring
  -- Since `12 / Y ≤ 1 / 2`, `exp(t) - 1 ≤ 2 * t` for `0 ≤ t ≤ 1 / 2`.
  have h12_le : 12 / (Y : ℝ) ≤ 1 / 2 := by
    have hY24 : (24 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
    rw [div_le_div_iff₀ hYpos (by norm_num)]; linarith
  have hexp_le : Real.exp (12 / (Y : ℝ)) - 1 ≤ 24 / (Y : ℝ) := by
    set t : ℝ := 12 / (Y : ℝ)
    have ht_nn : 0 ≤ t := by positivity
    have h1 := Real.exp_bound (x := t) (n := 2) (by
      rw [abs_of_nonneg ht_nn]; linarith) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h1
    have hhi := (abs_le.mp h1).2
    rw [abs_of_nonneg ht_nn] at hhi
    have h3 : ((Nat.succ 2 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3] at hhi
    have hsq : t ^ 2 * (3 / (2 * 2)) ≤ t := by nlinarith
    have h2t : 2 * t = 24 / (Y : ℝ) := by dsimp only [t]; ring
    linarith
  calc |(∏ p ∈ P, (1 - typeIDensity p) / (1 - idealTypeIDensity p)) - 1|
      ≤ (∏ p ∈ P, (1 + 12 / (p : ℝ) ^ 2)) - 1 := hpert
    _ ≤ Real.exp (∑ p ∈ P, 12 / (p : ℝ) ^ 2) - 1 := by linarith
    _ ≤ Real.exp (12 / (Y : ℝ)) - 1 := by linarith [Real.exp_le_exp.mpr hsum_le]
    _ ≤ 24 / (Y : ℝ) := hexp_le

end

end HeathBrown2001
