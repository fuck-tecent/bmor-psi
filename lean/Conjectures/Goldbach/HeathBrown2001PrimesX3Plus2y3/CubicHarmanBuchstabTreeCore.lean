import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicFinalClosureBridge
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicIdealComparisonBridgeMultiBrunCor
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRayClassSiegelWalfisz
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicShortIntervalPrimeSum

/-!
# Recursive Harman-Buchstab Tree Assembly for Heath-Brown (2001)

Assembles the recursive Buchstab decomposition of `harmanSiftSum (3 * N^3) (idealDiffWeight N Y)`
from the top prime-extraction threshold `buchstabZTop N = Nat.sqrt (3 * N^3) + 1` down to the
multi-interval Brun-Hooley Fundamental Lemma threshold `z₀ = floor(((3 * N^3 : ℕ) : ℝ)^α)`,
partitioning all tree nodes into:
1. Active internal Type I nodes (`buchstabActiveSet`), evaluated via
   `CubicIdealComparisonBridgeMultiBrunCor.exists_multi_brun_fundamental_lemma`.
2. Thin boundary strips around `X^(1/3)` and `X^(1/2)` (`buchstabThinStrip1`, `buchstabThinStrip2`),
   bounded via `CubicIdealComparisonBridgeMultiBrunCor.exists_multi_brun_thin_strip_upper`.
3. Balanced Type II leaves in `[X^(1/3 + τ), X^(1/2 - τ)]` (`buchstabTypeIIBandA`, depths `r >= 1`)
   and complementary depth-2 Type II leaves in `(X^(1/2 + τ), X^(2/3 - 2*τ))` (`buchstabTypeIIBandB`),
   proving algebraically that no other leaf region exists at any depth `r >= 1`.

Combining the Type I Fundamental Lemma, thin-strip harmonic density bounds, and an explicit
Type II comparison-cancellation hypothesis yields the exact premise of
`CubicFinalClosureBridge.final_closure_of_ideal_comparison_diff` and hence
`HeathBrown2001FrozenStatement`.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators Finset
open scoped Classical

noncomputable section

/-! ## Section 1: Prime-Sum Extraction at `buchstabZTop N` -/

/-- Top sifting threshold `floor(sqrt(3 * N^3)) + 1`, satisfying `3 * N^3 < (buchstabZTop N)^2`. -/
def buchstabZTop (N : ℕ) : ℕ :=
  Nat.sqrt (3 * N ^ 3) + 1

lemma two_le_buchstabZTop {N : ℕ} (hN : 1 ≤ N) : 2 ≤ buchstabZTop N := by
  unfold buchstabZTop
  have h1 : 1 ≤ 3 * N ^ 3 := by
    have : 1 ≤ N ^ 3 := one_le_pow₀ hN
    omega
  have hsq : 1 ≤ Nat.sqrt (3 * N ^ 3) := (Nat.le_sqrt.mpr (by omega))
  omega

lemma lt_sq_buchstabZTop (N : ℕ) : 3 * N ^ 3 < (buchstabZTop N) ^ 2 := by
  unfold buchstabZTop
  simpa [sq] using Nat.lt_succ_sqrt (3 * N ^ 3)

lemma buchstabZTop_le_two_mul_sq {N : ℕ} (hN : 1 ≤ N) : buchstabZTop N ≤ 2 * N ^ 2 := by
  unfold buchstabZTop
  have hlt : Nat.sqrt (3 * N ^ 3) < 2 * N ^ 2 := by
    rw [Nat.sqrt_lt]
    have hN3 : N ^ 3 ≤ N ^ 4 := Nat.pow_le_pow_right hN (by norm_num)
    nlinarith
  omega

/-- No pair `(a, b) in coprimeBox N` represents `1 = a^3 + 2 * b^3`. -/
lemma aIdealWeight_one_eq_zero (N Y : ℕ) : aIdealWeight N Y 1 = 0 := by
  unfold aIdealWeight
  suffices h : (siftedCubicBox N Y).filter (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 = 1) = ∅ by
    rw [h, Finset.card_empty, Nat.cast_zero]
  ext p
  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hp
  have hcb := (Finset.mem_filter.mp hp).1
  have hprod := (Finset.mem_filter.mp hcb).1
  have ha1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hprod).1).1
  have hb1 : 1 ≤ p.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hprod).2).1
  have ha3 : 1 ≤ p.1 ^ 3 := one_le_pow₀ ha1
  have hb3 : 1 ≤ p.2 ^ 3 := one_le_pow₀ hb1
  omega

/-- At most one canonical element in `fundDomainFinset X` has norm `1`. -/
lemma card_fundDomainFinset_norm_one_le (X : ℝ) :
    ((fundDomainFinset X).filter (fun z => z.norm.natAbs = 1)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro z₁ hz₁ z₂ hz₂
  have hd₁ : inFundDomain z₁ := (mem_fundDomainFinset.mp (Finset.mem_filter.mp hz₁).1).1
  have hd₂ : inFundDomain z₂ := (mem_fundDomainFinset.mp (Finset.mem_filter.mp hz₂).1).1
  have hu₁ : IsUnit z₁ := (isUnit_iff_norm_natAbs_eq_one z₁).mpr (Finset.mem_filter.mp hz₁).2
  have hu₂ : IsUnit z₂ := (isUnit_iff_norm_natAbs_eq_one z₂).mpr (Finset.mem_filter.mp hz₂).2
  have ha₁ : Associated z₁ (1 : CubicInt) := associated_one_iff_isUnit.mpr hu₁
  have ha₂ : Associated z₂ (1 : CubicInt) := associated_one_iff_isUnit.mpr hu₂
  obtain ⟨w, _, huniq⟩ := existsUnique_associated_inFundDomain (1 : CubicInt) one_ne_zero
  have hw₁ : z₁ = w := huniq z₁ ⟨ha₁, hd₁⟩
  have hw₂ : z₂ = w := huniq z₂ ⟨ha₂, hd₂⟩
  exact hw₁.trans hw₂.symm

lemma bIdealWeight_one_le (N Y : ℕ) : bIdealWeight N Y 1 ≤ idealCompScale N Y := by
  unfold bIdealWeight
  have hsub : (siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => z.norm.natAbs = 1) ⊆
      (fundDomainFinset (3 * (N : ℝ) ^ 3)).filter (fun z => z.norm.natAbs = 1) := by
    intro z hz
    have ⟨hs, h1⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, h1⟩
  have hcard : (((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter
      (fun z => z.norm.natAbs = 1)).card : ℝ) ≤ 1 := by
    exact_mod_cast le_trans (Finset.card_le_card hsub)
      (card_fundDomainFinset_norm_one_le (3 * (N : ℝ) ^ 3))
  calc idealCompScale N Y *
        (((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => z.norm.natAbs = 1)).card : ℝ)
      ≤ idealCompScale N Y * 1 := mul_le_mul_of_nonneg_left hcard (idealCompScale_nonneg N Y)
    _ = idealCompScale N Y := mul_one _

/-- For every rational prime `p`, `bIdealWeight N Y p <= 3 * idealCompScale N Y`. -/
lemma bIdealWeight_prime_le (N Y : ℕ) {p : ℕ} (hp : p.Prime) :
    bIdealWeight N Y p ≤ 3 * idealCompScale N Y := by
  unfold bIdealWeight
  have hsub : (siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => z.norm.natAbs = p) ⊆
      canonPrimesOver p := by
    intro z hz
    have ⟨hs, hnorm⟩ := Finset.mem_filter.mp hz
    have hdom : inFundDomain z := (mem_fundDomainFinset.mp (Finset.mem_filter.mp hs).1).1
    have hpr : Prime z := prime_of_norm_natAbs_prime (hnorm.symm ▸ hp)
    have hcp : isCanonPrime z := ⟨hdom, hpr⟩
    obtain ⟨q, ⟨hq_pr, hq_mem⟩, _⟩ := mem_canonPrimesOver_unique hcp
    rcases norm_natAbs_eq_pow_of_mem_canonPrimesOver hq_pr hq_mem with h1 | h2 | h3
    · have hpq : p = q := hnorm.symm.trans h1
      rwa [hpq]
    · exfalso
      have heq : p = q ^ 2 := hnorm.symm.trans h2
      have hdvd : q ∣ p := ⟨q, by rw [heq, sq]⟩
      rcases hp.eq_one_or_self_of_dvd q hdvd with hq1 | hqp
      · exact hq_pr.ne_one hq1
      · rw [hqp] at heq
        have hq2 : 2 ≤ p := hp.two_le
        nlinarith
    · exfalso
      have heq : p = q ^ 3 := hnorm.symm.trans h3
      have hdvd : q ∣ p := ⟨q ^ 2, by rw [heq]; ring⟩
      rcases hp.eq_one_or_self_of_dvd q hdvd with hq1 | hqp
      · exact hq_pr.ne_one hq1
      · rw [hqp] at heq
        have hlt : p ^ 1 < p ^ 3 := (Nat.pow_lt_pow_iff_right hp.one_lt).mpr (by norm_num)
        rw [pow_one] at hlt
        omega
  have hcard : (((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter
      (fun z => z.norm.natAbs = p)).card : ℝ) ≤ 3 := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) (card_canonPrimesOver_le_three hp)
  linarith [mul_le_mul_of_nonneg_left hcard (idealCompScale_nonneg N Y)]

/-- Upper bound for `sum_{n <= M} aIdealWeight N Y n` via the cube-root box `[1, floor(M^(1/3))]^2`. -/
lemma sum_aIdealWeight_le_rpow_two_thirds (N Y : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    (∑ n ∈ Finset.Icc 1 M, aIdealWeight N Y n) ≤ (M : ℝ) ^ ((2 : ℝ) / 3) := by
  rw [sum_aIdealWeight_eq_card_filter]
  set K : ℕ := ⌊(M : ℝ) ^ ((1 : ℝ) / 3)⌋₊
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsub : (siftedCubicBox N Y).filter (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 ∈ Finset.Icc 1 M) ⊆
      Finset.Icc 1 K ×ˢ Finset.Icc 1 K := by
    intro p hp
    have ⟨hs, hIcc⟩ := Finset.mem_filter.mp hp
    have hcb := (Finset.mem_filter.mp hs).1
    have hprod := (Finset.mem_filter.mp hcb).1
    have ha1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hprod).1).1
    have hb1 : 1 ≤ p.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hprod).2).1
    have hleM : p.1 ^ 3 + 2 * p.2 ^ 3 ≤ M := (Finset.mem_Icc.mp hIcc).2
    have haK : p.1 ≤ K := by
      refine Nat.le_floor ?_
      have ha3 : (p.1 : ℝ) ^ (3 : ℕ) ≤ (M : ℝ) := by exact_mod_cast (show p.1 ^ 3 ≤ M by omega)
      have h1 := Real.rpow_le_rpow (by positivity) ha3 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h1
    have hbK : p.2 ≤ K := by
      refine Nat.le_floor ?_
      have hb3 : (p.2 : ℝ) ^ (3 : ℕ) ≤ (M : ℝ) := by exact_mod_cast (show p.2 ^ 3 ≤ M by omega)
      have h1 := Real.rpow_le_rpow (by positivity) hb3 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h1
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haK⟩, Finset.mem_Icc.mpr ⟨hb1, hbK⟩⟩
  have hcard_nat : ((siftedCubicBox N Y).filter
      (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 ∈ Finset.Icc 1 M)).card ≤ K ^ 2 := by
    calc ((siftedCubicBox N Y).filter (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 ∈ Finset.Icc 1 M)).card
        ≤ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).card := Finset.card_le_card hsub
      _ = K ^ 2 := by simp [sq]
  have hK_le : (K : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  calc (((siftedCubicBox N Y).filter
        (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 ∈ Finset.Icc 1 M)).card : ℝ)
      ≤ (K : ℝ) ^ 2 := by exact_mod_cast hcard_nat
    _ ≤ ((M : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le 2
    _ = (M : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast ((M : ℝ) ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul hMpos.le]
        norm_num

/-- Prime-sum extraction bridge: replaces `sum_{p <= 3*N^3} idealDiffWeight N Y p` with
    `harmanSiftSum (3 * N^3) (idealDiffWeight N Y) (buchstabZTop N)` up to `O(N^(4/3)) + O_Y(N)`. -/
theorem abs_sum_primes_sub_harmanSiftSum_buchstabZTop_le {N Y : ℕ} (hN : 3 ≤ N) :
    |(∑ p ∈ (Finset.Icc 1 (3 * N ^ 3)).filter Nat.Prime, idealDiffWeight N Y p) -
      harmanSiftSum (3 * N ^ 3) (idealDiffWeight N Y) (buchstabZTop N)| ≤
      4 * (N : ℝ) ^ ((4 : ℝ) / 3) + 3 * idealMainTermConst Y * (N : ℝ) := by
  set X : ℕ := 3 * N ^ 3
  set z_top : ℕ := buchstabZTop N
  have hN1 : 1 ≤ N := by omega
  have hX1 : 1 ≤ X := by
    have : 1 ≤ N ^ 3 := one_le_pow₀ hN1
    dsimp only [X]; omega
  have hz2 : 2 ≤ z_top := two_le_buchstabZTop hN1
  have hzsq : X < z_top ^ 2 := lt_sq_buchstabZTop N
  have hz_le : z_top ≤ 2 * N ^ 2 := buchstabZTop_le_two_mul_sq hN1
  have hextract := sum_primes_Icc_eq_harmanSiftSum_sub_one (idealDiffWeight N Y) hX1 hz2 hzsq
  set P_all := (Finset.Icc 1 X).filter Nat.Prime
  set P_hi := (Finset.Icc z_top X).filter Nat.Prime
  set P_lo := (Finset.Ico 1 z_top).filter Nat.Prime
  have hz_le_X : z_top ≤ X := by
    have h2N2 : 2 * N ^ 2 ≤ 3 * N ^ 3 := by nlinarith
    exact le_trans hz_le h2N2
  have hpart : P_all = P_lo ∪ P_hi := by
    ext p
    simp only [P_all, P_lo, P_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hlt : p < z_top
      · exact Or.inl ⟨⟨h1, hlt⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, hlt⟩, hp⟩ | ⟨⟨hge, h2⟩, hp⟩)
      · exact ⟨⟨h1, by omega⟩, hp⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
  have hdisj : Disjoint P_lo P_hi := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp1).1).2
    have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1
    omega
  have hsum_eq : (∑ p ∈ P_all, idealDiffWeight N Y p) -
      harmanSiftSum X (idealDiffWeight N Y) z_top =
      (∑ p ∈ P_lo, idealDiffWeight N Y p) - idealDiffWeight N Y 1 := by
    rw [hpart, Finset.sum_union hdisj]
    linarith [hextract]
  rw [hsum_eq]
  have h1_abs : |idealDiffWeight N Y 1| ≤ idealCompScale N Y := by
    unfold idealDiffWeight
    rw [aIdealWeight_one_eq_zero, zero_sub, abs_neg, abs_of_nonneg (bIdealWeight_nonneg N Y 1)]
    exact bIdealWeight_one_le N Y
  have hlo_sub : P_lo ⊆ Finset.Icc 1 (2 * N ^ 2) := by
    intro p hp
    have ⟨hIco, _⟩ := Finset.mem_filter.mp hp
    have ⟨h1, hlt⟩ := Finset.mem_Ico.mp hIco
    exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
  have ha_lo : ∑ p ∈ P_lo, aIdealWeight N Y p ≤ 4 * (N : ℝ) ^ ((4 : ℝ) / 3) := by
    have h2N2_pos : 1 ≤ 2 * N ^ 2 := by nlinarith
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    calc ∑ p ∈ P_lo, aIdealWeight N Y p
        ≤ ∑ n ∈ Finset.Icc 1 (2 * N ^ 2), aIdealWeight N Y n :=
          Finset.sum_le_sum_of_subset_of_nonneg hlo_sub fun n _ _ => aIdealWeight_nonneg N Y n
      _ ≤ ((2 * N ^ 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := sum_aIdealWeight_le_rpow_two_thirds N Y h2N2_pos
      _ = (2 : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((4 : ℝ) / 3) := by
          push_cast
          rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast (N : ℝ) 2,
            ← Real.rpow_mul hNpos.le]
          norm_num
      _ ≤ 4 * (N : ℝ) ^ ((4 : ℝ) / 3) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ ≤ 4 := by norm_num
  have hb_lo : (∑ p ∈ P_lo, bIdealWeight N Y p) + idealCompScale N Y ≤
      3 * idealMainTermConst Y * (N : ℝ) := by
    have hcard_lo : (P_lo.card : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by
      have hc : P_lo.card ≤ (Finset.Icc 1 (2 * N ^ 2)).card := Finset.card_le_card hlo_sub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
      exact_mod_cast hc
    have hsum_b : ∑ p ∈ P_lo, bIdealWeight N Y p ≤ (2 * (N : ℝ) ^ 2) * (3 * idealCompScale N Y) := by
      calc ∑ p ∈ P_lo, bIdealWeight N Y p
          ≤ ∑ _p ∈ P_lo, (3 * idealCompScale N Y) :=
            Finset.sum_le_sum fun p hp => bIdealWeight_prime_le N Y (Finset.mem_filter.mp hp).2
        _ = (P_lo.card : ℝ) * (3 * idealCompScale N Y) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (N : ℝ) ^ 2) * (3 * idealCompScale N Y) :=
            mul_le_mul_of_nonneg_right hcard_lo (mul_nonneg (by norm_num) (idealCompScale_nonneg N Y))
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hC_nn : 0 ≤ idealMainTermConst Y := by
      unfold idealMainTermConst
      have h1 : 0 ≤ mainTermConst Y := mainTermConst_nonneg Y
      have h2 : 0 < gamma0 := gamma0_pos
      have h3 : 0 < ∏ p ∈ primeSet Y, Lchi3InvEulerFactor p 1 :=
        Finset.prod_pos fun p hp => Lchi3InvEulerFactor_pos (Finset.mem_filter.mp hp).2 le_rfl
      positivity
    have hscale_eq : idealCompScale N Y * (3 * (N : ℝ)) = idealMainTermConst Y := by
      have hmul := idealCompScale_mul_three_cube hN1 Y
      have hN2_ne : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hNpos.ne'
      refine mul_right_cancel₀ hN2_ne ?_
      calc (idealCompScale N Y * (3 * (N : ℝ))) * (N : ℝ) ^ 2
          = idealCompScale N Y * (3 * (N : ℝ) ^ 3) := by ring
        _ = idealMainTermConst Y * (N : ℝ) ^ 2 := hmul
    have h1 : (2 * (N : ℝ) ^ 2) * (3 * idealCompScale N Y) =
        2 * idealMainTermConst Y * (N : ℝ) := by
      calc (2 * (N : ℝ) ^ 2) * (3 * idealCompScale N Y)
          = 2 * (idealCompScale N Y * (3 * (N : ℝ))) * (N : ℝ) := by ring
        _ = 2 * idealMainTermConst Y * (N : ℝ) := by rw [hscale_eq]
    have h2 : idealCompScale N Y ≤ idealMainTermConst Y * (N : ℝ) := by
      have hge1 : (1 : ℝ) ≤ 3 * (N : ℝ) ^ 2 := by
        have hN3R : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith
      calc idealCompScale N Y = idealCompScale N Y * 1 := (mul_one _).symm
        _ ≤ idealCompScale N Y * (3 * (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hge1 (idealCompScale_nonneg N Y)
        _ = (idealCompScale N Y * (3 * (N : ℝ))) * (N : ℝ) := by ring
        _ = idealMainTermConst Y * (N : ℝ) := by rw [hscale_eq]
    linarith
  have hlo_abs : |∑ p ∈ P_lo, idealDiffWeight N Y p| ≤
      (∑ p ∈ P_lo, aIdealWeight N Y p) + (∑ p ∈ P_lo, bIdealWeight N Y p) := by
    unfold idealDiffWeight
    rw [Finset.sum_sub_distrib]
    have ha_nn : 0 ≤ ∑ p ∈ P_lo, aIdealWeight N Y p :=
      Finset.sum_nonneg fun p _ => aIdealWeight_nonneg N Y p
    have hb_nn : 0 ≤ ∑ p ∈ P_lo, bIdealWeight N Y p :=
      Finset.sum_nonneg fun p _ => bIdealWeight_nonneg N Y p
    have hsub_abs := abs_sub (∑ p ∈ P_lo, aIdealWeight N Y p) (∑ p ∈ P_lo, bIdealWeight N Y p)
    rw [abs_of_nonneg ha_nn, abs_of_nonneg hb_nn] at hsub_abs
    exact hsub_abs
  have htri := abs_sub (∑ p ∈ P_lo, idealDiffWeight N Y p) (idealDiffWeight N Y 1)
  linarith

/-! ## Section 2: Recursive Buchstab Tree Nodes, Exact Depth-`R` Identity & Leaf Partition -/

/-- Active (internal recursing) nodes at depth `r`: squarefree products of `r` distinct primes
    in `[z₀, z_top - 1]` with `(d : ℝ) < D_cut`. -/
def buchstabActiveSet (z₀ z_top : ℕ) (D_cut : ℝ) (r : ℕ) : Finset ℕ :=
  (primeProdSet r z₀ (z_top - 1)).filter (fun d => (d : ℝ) < D_cut)

/-- Stopping leaf nodes at depth `r >= 1`: squarefree products of `r` distinct primes in
    `[z₀, z_top - 1]` whose parent `d / d.minFac` satisfies `< D_cut` while `D_cut <= d`. -/
def buchstabLeafSet (z₀ z_top : ℕ) (D_cut : ℝ) (r : ℕ) : Finset ℕ :=
  (primeProdSet r z₀ (z_top - 1)).filter
    (fun d => ((d / d.minFac : ℕ) : ℝ) < D_cut ∧ D_cut ≤ (d : ℝ))

lemma buchstabActiveSet_zero {z₀ z_top : ℕ} {D_cut : ℝ} (hD : 1 < D_cut) :
    buchstabActiveSet z₀ z_top D_cut 0 = {1} := by
  unfold buchstabActiveSet
  rw [primeProdSet_zero]
  ext d
  simp only [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun h => h.1, fun h => ⟨h, by subst h; norm_num; exact hD⟩⟩

lemma primeProdSet_one_eq_filter_Ico {z₀ z_top : ℕ} (hz₀ : 2 ≤ z₀) (htop : 1 ≤ z_top) :
    primeProdSet 1 z₀ (z_top - 1) = (Finset.Ico z₀ z_top).filter Nat.Prime := by
  ext m
  rw [mem_primeProdSet_iff, Finset.mem_filter, Finset.mem_Ico, pow_one]
  constructor
  · rintro ⟨_, _, hsqf, hcard, hpf⟩
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard
    have hp_mem : p ∈ m.primeFactors := hp_eq ▸ Finset.mem_singleton_self p
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have ⟨hlo, hhi⟩ := hpf p hp_mem
    have hm_eq : m = p := by
      have hprod := Nat.prod_primeFactors_of_squarefree hsqf
      rw [hp_eq, Finset.prod_singleton] at hprod
      exact hprod.symm
    subst hm_eq
    exact ⟨⟨hlo, by omega⟩, hp_pr⟩
  · rintro ⟨⟨hlo, hlt⟩, hpr⟩
    have hm1 : 1 ≤ m := by omega
    have hmle : m ≤ z_top - 1 := by omega
    refine ⟨hm1, hmle, hpr.squarefree, ?_, ?_⟩
    · rw [hpr.primeFactors, Finset.card_singleton]
    · intro p hp
      rw [hpr.primeFactors, Finset.mem_singleton] at hp
      subst hp
      exact ⟨hlo, hmle⟩

lemma minFac_mem_of_mem_primeProdSet {r z₀ P_hi d : ℕ} (hr : 1 ≤ r)
    (hd : d ∈ primeProdSet r z₀ P_hi) :
    d.minFac.Prime ∧ d.minFac ∈ d.primeFactors ∧ z₀ ≤ d.minFac ∧ d.minFac ≤ P_hi := by
  have ⟨hd1, _, _, hcard, hpf⟩ := mem_primeProdSet_iff.mp hd
  have hd_ne1 : d ≠ 1 := by
    intro h1
    subst h1
    simp at hcard
    omega
  have hmf_pr : d.minFac.Prime := Nat.minFac_prime hd_ne1
  have hmf_mem : d.minFac ∈ d.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hmf_pr, Nat.minFac_dvd d, by omega⟩
  exact ⟨hmf_pr, hmf_mem, (hpf d.minFac hmf_mem).1, (hpf d.minFac hmf_mem).2⟩

lemma minFac_mul_prime_of_lt {d p : ℕ} (hd1 : 1 ≤ d) (_hd_ne1 : d ≠ 1)
    (hp : p.Prime) (hlt : p < d.minFac) :
    (d * p).minFac = p ∧ (d * p) / (d * p).minFac = d := by
  have hdp_ne1 : d * p ≠ 1 := by
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  have hle : (d * p).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_left p d)
  have hq_pr : (d * p).minFac.Prime := Nat.minFac_prime hdp_ne1
  have hge : p ≤ (d * p).minFac := by
    rcases hq_pr.dvd_mul.mp (Nat.minFac_dvd (d * p)) with hqd | hqp
    · have := Nat.minFac_le_of_dvd hq_pr.two_le hqd
      omega
    · have heq := (Nat.prime_dvd_prime_iff_eq hq_pr hp).mp hqp
      omega
  have heq : (d * p).minFac = p := le_antisymm hle hge
  exact ⟨heq, by rw [heq, Nat.mul_div_cancel d hp.pos]⟩

/-- Bijective decomposition of `primeProdSet (r + 1) U_lo P_hi` (for `r >= 1`) by smallest prime factor `minFac`. -/
lemma sum_primeProdSet_succ_minFac {r U_lo P_hi : ℕ} (hr : 1 ≤ r) (g : ℕ → ℝ) :
    ∑ m ∈ primeProdSet (r + 1) U_lo P_hi, g m =
      ∑ d ∈ primeProdSet r U_lo P_hi,
        ∑ p ∈ (Finset.Ico U_lo d.minFac).filter Nat.Prime, g (d * p) := by
  set S := primeProdSet r U_lo P_hi
  set Q : ℕ → Finset ℕ := fun d => (Finset.Ico U_lo d.minFac).filter Nat.Prime
  change ∑ m ∈ primeProdSet (r + 1) U_lo P_hi, g m = ∑ d ∈ S, ∑ p ∈ Q d, g (d * p)
  rw [Finset.sum_sigma' S Q (fun d p => g (d * p))]
  symm
  refine Finset.sum_bij (fun (x : Σ _ : ℕ, ℕ) _ => x.1 * x.2) ?_ ?_ ?_ ?_
  · rintro ⟨d, p⟩ hx
    have ⟨hd, hpQ⟩ := Finset.mem_sigma.mp hx
    have ⟨hd1, hdle, hsqf, hcard, hpf⟩ := mem_primeProdSet_iff.mp hd
    have ⟨_, _, _, hmf_hi⟩ := minFac_mem_of_mem_primeProdSet hr hd
    have ⟨hpIco, hp_pr⟩ := Finset.mem_filter.mp hpQ
    have ⟨hp_lo, hp_lt⟩ := Finset.mem_Ico.mp hpIco
    have hd_ne : d ≠ 0 := Nat.ne_of_gt hd1
    have hp_not_d : p ∉ d.primeFactors := by
      intro hmem
      have hge : d.minFac ≤ p :=
        Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hmem).two_le
          (Nat.dvd_of_mem_primeFactors hmem)
      exact lt_irrefl p (lt_of_lt_of_le hp_lt hge)
    have hcop : Nat.Coprime d p := ((Nat.Prime.coprime_iff_not_dvd hp_pr).mpr fun hdvd =>
      hp_not_d (Nat.mem_primeFactors.mpr ⟨hp_pr, hdvd, hd_ne⟩)).symm
    have hpf_eq : (d * p).primeFactors = insert p d.primeFactors := by
      rw [Nat.primeFactors_mul hd_ne hp_pr.ne_zero, hp_pr.primeFactors]
      ext q; simp
    have hp_hi : p ≤ P_hi := le_trans hp_lt.le hmf_hi
    refine mem_primeProdSet_iff.mpr ⟨Nat.mul_pos hd1 hp_pr.pos, ?_, ?_, ?_, ?_⟩
    · rw [pow_succ]; exact Nat.mul_le_mul hdle hp_hi
    · exact (Nat.squarefree_mul hcop).mpr ⟨hsqf, hp_pr.squarefree⟩
    · rw [hpf_eq, Finset.card_insert_of_notMem hp_not_d, hcard]
    · intro q hq
      rw [hpf_eq, Finset.mem_insert] at hq
      rcases hq with rfl | hq'
      · exact ⟨hp_lo, hp_hi⟩
      · exact hpf q hq'
  · rintro ⟨d₁, p₁⟩ hx₁ ⟨d₂, p₂⟩ hx₂ heq
    have hrecover : ∀ d p, (⟨d, p⟩ : Σ _ : ℕ, ℕ) ∈ S.sigma Q →
        (d * p).minFac = p ∧ (d * p) / (d * p).minFac = d := by
      intro d p hx
      have ⟨hd, hpQ⟩ := Finset.mem_sigma.mp hx
      have ⟨hd1, _, _, hcard, _⟩ := mem_primeProdSet_iff.mp hd
      have hd_ne1 : d ≠ 1 := by intro h1; subst h1; simp at hcard; omega
      have ⟨hpIco, hp_pr⟩ := Finset.mem_filter.mp hpQ
      exact minFac_mul_prime_of_lt hd1 hd_ne1 hp_pr (Finset.mem_Ico.mp hpIco).2
    have hr1 := hrecover d₁ p₁ hx₁
    have hr2 := hrecover d₂ p₂ hx₂
    have hp_eq : p₁ = p₂ := by rw [← hr1.1, heq, hr2.1]
    have hd_eq : d₁ = d₂ := by rw [← hr1.2, heq, hr2.2]
    subst hp_eq hd_eq
    rfl
  · intro m hm
    have ⟨hm1, _, hsqf, hcard, hpf⟩ := mem_primeProdSet_iff.mp hm
    have ⟨hp_pr, hp_mem, hp_lo, _⟩ := minFac_mem_of_mem_primeProdSet (by omega) hm
    set p : ℕ := m.minFac
    have hp_dvd : p ∣ m := Nat.minFac_dvd m
    set d : ℕ := m / p
    have hm_eq : m = d * p := (Nat.div_mul_cancel hp_dvd).symm
    have hd1 : 1 ≤ d := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_pr.pos
    have hd_ne : d ≠ 0 := by omega
    have hcop : Nat.Coprime d p := ((Nat.Prime.coprime_iff_not_dvd hp_pr).mpr fun hpd => by
      rcases hpd with ⟨k, hk⟩
      exact hp_pr.not_isUnit (hsqf p ⟨k, by rw [hm_eq, hk]; ring⟩)).symm
    have hsqf_d : Squarefree d := Squarefree.squarefree_of_dvd ⟨p, hm_eq⟩ hsqf
    have hpf_eq : m.primeFactors = insert p d.primeFactors := by
      rw [hm_eq, Nat.primeFactors_mul hd_ne hp_pr.ne_zero, hp_pr.primeFactors]
      ext q; simp
    have hp_not_d : p ∉ d.primeFactors := fun h =>
      (Nat.Prime.coprime_iff_not_dvd hp_pr).mp hcop.symm (Nat.dvd_of_mem_primeFactors h)
    have hcard_d : d.primeFactors.card = r := by
      rw [hpf_eq, Finset.card_insert_of_notMem hp_not_d] at hcard; omega
    have hpf_d : ∀ q ∈ d.primeFactors, U_lo ≤ q ∧ q ≤ P_hi := fun q hq =>
      hpf q (hpf_eq ▸ Finset.mem_insert_of_mem hq)
    have hd_le : d ≤ P_hi ^ r := by
      calc d = ∏ q ∈ d.primeFactors, q := (Nat.prod_primeFactors_of_squarefree hsqf_d).symm
        _ ≤ ∏ _q ∈ d.primeFactors, P_hi := Finset.prod_le_prod fun q hq => (hpf_d q hq).2
        _ = P_hi ^ r := by rw [Finset.prod_const, hcard_d]
    have hd_mem : d ∈ S := mem_primeProdSet_iff.mpr ⟨hd1, hd_le, hsqf_d, hcard_d, hpf_d⟩
    have ⟨_, hdmf_mem, _, _⟩ := minFac_mem_of_mem_primeProdSet hr hd_mem
    have hp_lt_dmf : p < d.minFac := by
      have hle : p ≤ d.minFac :=
        Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hdmf_mem).two_le
          (dvd_trans (Nat.minFac_dvd d) ⟨p, hm_eq⟩)
      have hne : p ≠ d.minFac := fun he => hp_not_d (he ▸ hdmf_mem)
      omega
    refine ⟨⟨d, p⟩, Finset.mem_sigma.mpr ⟨hd_mem,
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp_lo, hp_lt_dmf⟩, hp_pr⟩⟩, hm_eq.symm⟩
  · intro _ _; rfl

/-- One-step expansion of `buchstabActiveSet` at depth `r >= 1` into Type I `z₀`-sifted terms,
    depth `r + 1` leaves, and depth `r + 1` active nodes. -/
lemma sum_buchstabActiveSet_step {X z₀ z_top r : ℕ} {D_cut : ℝ} (w : ℕ → ℝ) (hr : 1 ≤ r) :
    ∑ d ∈ buchstabActiveSet z₀ z_top D_cut r,
        harmanSiftSum (X / d) (fun m => w (d * m)) d.minFac =
      (∑ d ∈ buchstabActiveSet z₀ z_top D_cut r,
        harmanSiftSum (X / d) (fun m => w (d * m)) z₀) -
      (∑ d ∈ buchstabLeafSet z₀ z_top D_cut (r + 1),
        harmanSiftSum (X / d) (fun m => w (d * m)) d.minFac) -
      (∑ d ∈ buchstabActiveSet z₀ z_top D_cut (r + 1),
        harmanSiftSum (X / d) (fun m => w (d * m)) d.minFac) := by
  have hstep : ∀ d ∈ buchstabActiveSet z₀ z_top D_cut r,
      harmanSiftSum (X / d) (fun m => w (d * m)) d.minFac =
        harmanSiftSum (X / d) (fun m => w (d * m)) z₀ -
          ∑ p ∈ (Finset.Ico z₀ d.minFac).filter Nat.Prime,
            harmanSiftSum (X / (d * p)) (fun m => w (d * p * m)) p := by
    intro d hd
    have hdP := (Finset.mem_filter.mp hd).1
    have ⟨_, _, hz₀_le, _⟩ := minFac_mem_of_mem_primeProdSet hr hdP
    rw [buchstab_identity (X := X / d) (fun m => w (d * m)) hz₀_le]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.div_div_eq_div_mul]
    congr 1
    ext m
    rw [mul_assoc]
  rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib]
  suffices hchild :
      (∑ d ∈ buchstabActiveSet z₀ z_top D_cut r,
        ∑ p ∈ (Finset.Ico z₀ d.minFac).filter Nat.Prime,
          harmanSiftSum (X / (d * p)) (fun m => w (d * p * m)) p) =
      (∑ d ∈ buchstabLeafSet z₀ z_top D_cut (r + 1),
        harmanSiftSum (X / d) (fun m => w (d * m)) d.minFac) +
      (∑ d ∈ buchstabActiveSet z₀ z_top D_cut (r + 1),
        harmanSiftSum (X / d) (fun m => w (d * m)) d.minFac) by
    linarith
  -- Rewrite the LHS via `sum_filter` and `sum_primeProdSet_succ_minFac`.
  have hlhs :
      (∑ d ∈ buchstabActiveSet z₀ z_top D_cut r,
        ∑ p ∈ (Finset.Ico z₀ d.minFac).filter Nat.Prime,
          harmanSiftSum (X / (d * p)) (fun m => w (d * p * m)) p) =
      ∑ m ∈ primeProdSet (r + 1) z₀ (z_top - 1),
        if ((m / m.minFac : ℕ) : ℝ) < D_cut then
          harmanSiftSum (X / m) (fun k => w (m * k)) m.minFac
        else 0 := by
    rw [sum_primeProdSet_succ_minFac hr
      (fun m => if ((m / m.minFac : ℕ) : ℝ) < D_cut then
        harmanSiftSum (X / m) (fun k => w (m * k)) m.minFac else 0)]
    unfold buchstabActiveSet
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    have ⟨hd1, _, _, hcard, _⟩ := mem_primeProdSet_iff.mp hd
    have hd_ne1 : d ≠ 1 := by intro h1; subst h1; simp at hcard; omega
    by_cases hlt : (d : ℝ) < D_cut
    · simp only [hlt, ↓reduceIte]
      refine Finset.sum_congr rfl fun p hp => ?_
      have ⟨hpIco, hp_pr⟩ := Finset.mem_filter.mp hp
      have ⟨hmf, hdiv⟩ := minFac_mul_prime_of_lt hd1 hd_ne1 hp_pr (Finset.mem_Ico.mp hpIco).2
      rw [hdiv, ite_eq_left_iff.mpr fun h => absurd hlt h, hmf]
    · simp only [hlt, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun p hp => ?_
      have ⟨hpIco, hp_pr⟩ := Finset.mem_filter.mp hp
      have ⟨_, hdiv⟩ := minFac_mul_prime_of_lt hd1 hd_ne1 hp_pr (Finset.mem_Ico.mp hpIco).2
      rw [hdiv, ite_eq_right_iff.mpr fun h => absurd h hlt]
  rw [hlhs, ← Finset.sum_filter]
  set AllChildren := (primeProdSet (r + 1) z₀ (z_top - 1)).filter
    (fun m => ((m / m.minFac : ℕ) : ℝ) < D_cut)
  rw [← Finset.sum_filter_add_sum_filter_not AllChildren (fun m => D_cut ≤ (m : ℝ))]
  congr 1
  · congr 1
    ext m
    simp only [AllChildren, buchstabLeafSet, Finset.mem_filter, and_assoc]
  · congr 1
    ext m
    simp only [AllChildren, buchstabActiveSet, Finset.mem_filter, not_le]
    constructor
    · rintro ⟨⟨hm, _⟩, hlt⟩
      exact ⟨hm, hlt⟩
    · rintro ⟨hm, hlt⟩
      have hdiv_le : ((m / m.minFac : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Nat.div_le_self m m.minFac
      exact ⟨⟨hm, lt_of_le_of_lt hdiv_le hlt⟩, hlt⟩

/-- **Exact Depth-`R` Recursive Buchstab Tree Identity**:
    Decomposes `harmanSiftSum X w z_top` into alternating Type I sums at `z₀` across depths
    `0 <= r < R`, alternating stopping leaf sums across depths `1 <= r <= R`, and the depth-`R`
    active remainder. -/
theorem harmanSiftSum_eq_buchstab_tree {X z₀ z_top : ℕ} {D_cut : ℝ} (w : ℕ → ℝ)
    (hz₀ : 2 ≤ z₀) (hz : z₀ ≤ z_top) (hD : 1 < D_cut) {R : ℕ} (hR : 1 ≤ R) :
    harmanSiftSum X w z_top =
      (∑ r ∈ Finset.range R, (-1 : ℝ) ^ r *
        ∑ d ∈ buchstabActiveSet z₀ z_top D_cut r,
          harmanSiftSum (X / d) (fun m => w (d * m)) z₀) +
      (∑ r ∈ Finset.Icc 1 R, (-1 : ℝ) ^ r *
        ∑ d ∈ buchstabLeafSet z₀ z_top D_cut r,
          harmanSiftSum (X / d) (fun m => w (d * m)) d.minFac) +
      (-1 : ℝ) ^ R *
        ∑ d ∈ buchstabActiveSet z₀ z_top D_cut R,
          harmanSiftSum (X / d) (fun m => w (d * m)) d.minFac := by
  induction R, hR using Nat.le_induction with
  | base =>
    have hrange1 : Finset.range 1 = {0} := rfl
    have hIcc1 : Finset.Icc 1 1 = {1} := by ext r; simp
    rw [hrange1, hIcc1, Finset.sum_singleton, Finset.sum_singleton, buchstabActiveSet_zero hD,
      Finset.sum_singleton]
    simp only [pow_zero, pow_one, one_mul, Nat.div_one]
    rw [buchstab_identity w hz, ← primeProdSet_one_eq_filter_Ico hz₀ (by omega)]
    -- Split `primeProdSet 1 z₀ (z_top - 1)` by `(p : ℝ) < D_cut`.
    rw [← Finset.sum_filter_add_sum_filter_not (primeProdSet 1 z₀ (z_top - 1))
      (fun d : ℕ => (d : ℝ) < D_cut)]
    have hact1 : (primeProdSet 1 z₀ (z_top - 1)).filter (fun d : ℕ => (d : ℝ) < D_cut) =
        buchstabActiveSet z₀ z_top D_cut 1 := rfl
    have hleaf1 : (primeProdSet 1 z₀ (z_top - 1)).filter (fun d : ℕ => ¬ (d : ℝ) < D_cut) =
        buchstabLeafSet z₀ z_top D_cut 1 := by
      ext d
      simp only [buchstabLeafSet, Finset.mem_filter, not_lt]
      constructor
      · rintro ⟨hd, hge⟩
        have hd_pr : d.Prime := by
          rw [primeProdSet_one_eq_filter_Ico hz₀ (by omega)] at hd
          exact (Finset.mem_filter.mp hd).2
        rw [hd_pr.minFac_eq, Nat.div_self hd_pr.pos]
        exact ⟨hd, by norm_num; exact hD, hge⟩
      · rintro ⟨hd, _, hge⟩
        exact ⟨hd, hge⟩
    have hmf_eq : ∀ d ∈ primeProdSet 1 z₀ (z_top - 1), d.minFac = d := by
      intro d hd
      rw [primeProdSet_one_eq_filter_Ico hz₀ (by omega)] at hd
      exact (Finset.mem_filter.mp hd).2.minFac_eq
    have hcongr_act :
        ∑ d ∈ buchstabActiveSet z₀ z_top D_cut 1, harmanSiftSum (X / d) (fun m => w (d * m)) d =
        ∑ d ∈ buchstabActiveSet z₀ z_top D_cut 1,
          harmanSiftSum (X / d) (fun m => w (d * m)) d.minFac :=
      Finset.sum_congr rfl fun d hd => by rw [hmf_eq d (Finset.mem_filter.mp hd).1]
    have hcongr_leaf :
        ∑ d ∈ buchstabLeafSet z₀ z_top D_cut 1, harmanSiftSum (X / d) (fun m => w (d * m)) d =
        ∑ d ∈ buchstabLeafSet z₀ z_top D_cut 1,
          harmanSiftSum (X / d) (fun m => w (d * m)) d.minFac :=
      Finset.sum_congr rfl fun d hd => by rw [hmf_eq d (Finset.mem_filter.mp hd).1]
    rw [hact1, hleaf1, hcongr_act, hcongr_leaf]
    ring
  | succ k hk ih =>
    have hIcc_succ : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot_Icc : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [ih, Finset.sum_range_succ, hIcc_succ, Finset.sum_insert hnot_Icc,
      sum_buchstabActiveSet_step w hk, pow_succ]
    ring

/-- Finite-depth termination: once `D_cut <= z₀ ^ R`, `buchstabActiveSet z₀ z_top D_cut R = ∅`. -/
lemma buchstabActiveSet_eq_empty_of_pow_ge {z₀ z_top R : ℕ} {D_cut : ℝ}
    (hpow : D_cut ≤ (z₀ : ℝ) ^ R) :
    buchstabActiveSet z₀ z_top D_cut R = ∅ := by
  ext d
  simp only [buchstabActiveSet, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hd
  have ⟨_, _, hsqf, hcard, hpf⟩ := mem_primeProdSet_iff.mp hd
  have hd_ge : z₀ ^ R ≤ d := by
    calc z₀ ^ R = ∏ _p ∈ d.primeFactors, z₀ := by rw [Finset.prod_const, hcard]
      _ ≤ ∏ p ∈ d.primeFactors, p := Finset.prod_le_prod fun p hp => (hpf p hp).1
      _ = d := Nat.prod_primeFactors_of_squarefree hsqf
  have hdR_ge : D_cut ≤ (d : ℝ) := le_trans hpow (by exact_mod_cast hd_ge)
  linarith

/-! ## Section 3: Exhaustive Leaf Classification into Thin Strips & Type II Bands A / B -/

/-- Thin Strip 1 around `X^(1/3)`: leaves at depth `r` with `X^(1/3 - τ) <= d < X^(1/3 + τ)`. -/
def buchstabThinStrip1 (z₀ z_top : ℕ) (τ X_R : ℝ) (r : ℕ) : Finset ℕ :=
  (buchstabLeafSet z₀ z_top (X_R ^ ((1 : ℝ) / 3 - τ)) r).filter
    (fun d => (d : ℝ) < X_R ^ ((1 : ℝ) / 3 + τ))

/-- Balanced Type II Band A: leaves at depth `r` with `X^(1/3 + τ) <= d <= X^(1/2 - τ)`. -/
def buchstabTypeIIBandA (z₀ z_top : ℕ) (τ X_R : ℝ) (r : ℕ) : Finset ℕ :=
  (buchstabLeafSet z₀ z_top (X_R ^ ((1 : ℝ) / 3 - τ)) r).filter
    (fun d => X_R ^ ((1 : ℝ) / 3 + τ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ X_R ^ ((1 : ℝ) / 2 - τ))

/-- Thin Strip 2 around `X^(1/2)`: leaves at depth `r` with `X^(1/2 - τ) < d <= X^(1/2 + τ)`. -/
def buchstabThinStrip2 (z₀ z_top : ℕ) (τ X_R : ℝ) (r : ℕ) : Finset ℕ :=
  (buchstabLeafSet z₀ z_top (X_R ^ ((1 : ℝ) / 3 - τ)) r).filter
    (fun d => X_R ^ ((1 : ℝ) / 2 - τ) < (d : ℝ) ∧ (d : ℝ) ≤ X_R ^ ((1 : ℝ) / 2 + τ))

/-- Complementary Type II Band B at depth `r`: leaves with `X^(1/2 + τ) < d`.
    (We prove below that this set is empty for `r = 1` and all `r >= 3`, and for `r = 2`
    every element satisfies `d < X^(2/3 - 2*τ)`.) -/
def buchstabTypeIIBandB (z₀ z_top : ℕ) (τ X_R : ℝ) (r : ℕ) : Finset ℕ :=
  (buchstabLeafSet z₀ z_top (X_R ^ ((1 : ℝ) / 3 - τ)) r).filter
    (fun d => X_R ^ ((1 : ℝ) / 2 + τ) < (d : ℝ))

/-- Triangle-inequality decomposition of each depth-`r` leaf sum into Thin Strip 1,
    Type II Band A, Thin Strip 2, and Type II Band B. -/
lemma abs_sum_buchstabLeafSet_le_four_parts {z₀ z_top r : ℕ} {τ X_R : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1 / 12) (hX1 : 1 ≤ X_R) (g : ℕ → ℝ) :
    |∑ d ∈ buchstabLeafSet z₀ z_top (X_R ^ ((1 : ℝ) / 3 - τ)) r, g d| ≤
      (∑ d ∈ buchstabThinStrip1 z₀ z_top τ X_R r, |g d|) +
      |∑ d ∈ buchstabTypeIIBandA z₀ z_top τ X_R r, g d| +
      (∑ d ∈ buchstabThinStrip2 z₀ z_top τ X_R r, |g d|) +
      |∑ d ∈ buchstabTypeIIBandB z₀ z_top τ X_R r, g d| := by
  set L := buchstabLeafSet z₀ z_top (X_R ^ ((1 : ℝ) / 3 - τ)) r
  set A1 := X_R ^ ((1 : ℝ) / 3 + τ)
  set A2 := X_R ^ ((1 : ℝ) / 2 - τ)
  set A3 := X_R ^ ((1 : ℝ) / 2 + τ)
  have hA12 : A1 ≤ A2 := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hA23 : A2 ≤ A3 := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  rw [← Finset.sum_filter_add_sum_filter_not L (fun d : ℕ => (d : ℝ) < A1)]
  set L_ge1 := L.filter (fun d : ℕ => ¬ (d : ℝ) < A1)
  rw [← Finset.sum_filter_add_sum_filter_not L_ge1 (fun d : ℕ => (d : ℝ) ≤ A2)]
  set L_gt2 := L_ge1.filter (fun d : ℕ => ¬ (d : ℝ) ≤ A2)
  rw [← Finset.sum_filter_add_sum_filter_not L_gt2 (fun d : ℕ => (d : ℝ) ≤ A3)]
  have heq1 : L.filter (fun d : ℕ => (d : ℝ) < A1) = buchstabThinStrip1 z₀ z_top τ X_R r := rfl
  have heqA : L_ge1.filter (fun d : ℕ => (d : ℝ) ≤ A2) = buchstabTypeIIBandA z₀ z_top τ X_R r := by
    ext d; simp only [L_ge1, L, A1, A2, buchstabTypeIIBandA, Finset.mem_filter, not_lt, and_assoc]
  have heq2 : L_gt2.filter (fun d : ℕ => (d : ℝ) ≤ A3) = buchstabThinStrip2 z₀ z_top τ X_R r := by
    ext d
    simp only [L_gt2, L_ge1, buchstabThinStrip2, Finset.mem_filter, not_lt, not_le]
    constructor
    · rintro ⟨⟨⟨hdL, _⟩, hgt2⟩, hle3⟩
      exact ⟨hdL, hgt2, hle3⟩
    · rintro ⟨hdL, hgt2, hle3⟩
      exact ⟨⟨⟨hdL, le_trans hA12 hgt2.le⟩, hgt2⟩, hle3⟩
  have heqB : L_gt2.filter (fun d : ℕ => ¬ (d : ℝ) ≤ A3) = buchstabTypeIIBandB z₀ z_top τ X_R r := by
    ext d
    simp only [L_gt2, L_ge1, buchstabTypeIIBandB, Finset.mem_filter, not_lt, not_le]
    constructor
    · rintro ⟨⟨⟨hdL, _⟩, _⟩, hgt3⟩
      exact ⟨hdL, hgt3⟩
    · rintro ⟨hdL, hgt3⟩
      have hgt2 : A2 < (d : ℝ) := lt_of_le_of_lt hA23 hgt3
      exact ⟨⟨⟨hdL, le_trans hA12 hgt2.le⟩, hgt2⟩, hgt3⟩
  rw [heq1, heqA, heq2, heqB]
  set S1 := buchstabThinStrip1 z₀ z_top τ X_R r
  set BA := buchstabTypeIIBandA z₀ z_top τ X_R r
  set S2 := buchstabThinStrip2 z₀ z_top τ X_R r
  set BB := buchstabTypeIIBandB z₀ z_top τ X_R r
  have ht1 := abs_add_le (∑ d ∈ S1, g d) ((∑ d ∈ BA, g d) + ((∑ d ∈ S2, g d) + (∑ d ∈ BB, g d)))
  have ht2 := abs_add_le (∑ d ∈ BA, g d) ((∑ d ∈ S2, g d) + (∑ d ∈ BB, g d))
  have ht3 := abs_add_le (∑ d ∈ S2, g d) (∑ d ∈ BB, g d)
  have hs1 := Finset.abs_sum_le_sum_abs g S1
  have hs2 := Finset.abs_sum_le_sum_abs g S2
  linarith

/-- Depth `r = 1` never enters Type II Band B when `z_top - 1 <= X_R^(1/2 + τ)`. -/
lemma buchstabTypeIIBandB_one_eq_empty {z₀ z_top : ℕ} {τ X_R : ℝ}
    (htop : ((z_top - 1 : ℕ) : ℝ) ≤ X_R ^ ((1 : ℝ) / 2 + τ)) :
    buchstabTypeIIBandB z₀ z_top τ X_R 1 = ∅ := by
  ext d
  simp only [buchstabTypeIIBandB, buchstabLeafSet, Finset.mem_filter, Finset.notMem_empty,
    iff_false, not_and]
  rintro ⟨hdP, _⟩
  have ⟨_, hdle, _⟩ := mem_primeProdSet_iff.mp hdP
  rw [pow_one] at hdle
  have hdR : (d : ℝ) ≤ X_R ^ ((1 : ℝ) / 2 + τ) := le_trans (by exact_mod_cast hdle) htop
  linarith

/-- Depth `r >= 3` never enters Thin Strip 2 or Type II Band B: every leaf at depth `r >= 3`
    satisfies `(d : ℝ) <= X_R^(1/2 - τ)`! -/
lemma buchstab_leaf_le_half_sub_of_three_le {z₀ z_top r : ℕ} {τ X_R : ℝ}
    (hr : 3 ≤ r) (hτ0 : 0 < τ) (_hτ1 : τ < 1 / 3) (hX1 : 1 ≤ X_R)
    {d : ℕ} (hd : d ∈ buchstabLeafSet z₀ z_top (X_R ^ ((1 : ℝ) / 3 - τ)) r) :
    (d : ℝ) ≤ X_R ^ ((1 : ℝ) / 2 - τ) := by
  have ⟨hdP, hpar_lt, _⟩ := Finset.mem_filter.mp hd
  have ⟨_, _, hsqf, hcard, _⟩ := mem_primeProdSet_iff.mp hdP
  have ⟨hp_pr, _, _, _⟩ := minFac_mem_of_mem_primeProdSet (by omega) hdP
  set p := d.minFac
  have hp_dvd : p ∣ d := Nat.minFac_dvd d
  set m := d / p
  have hd_eq : d = m * p := (Nat.div_mul_cancel hp_dvd).symm
  have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by
    have ⟨hd1, _⟩ := mem_primeProdSet_iff.mp hdP; omega) hp_dvd) hp_pr.pos
  have hm_ne : m ≠ 0 := by omega
  have hcop : Nat.Coprime m p := ((Nat.Prime.coprime_iff_not_dvd hp_pr).mpr fun hpm => by
    rcases hpm with ⟨k, hk⟩
    exact hp_pr.not_isUnit (hsqf p ⟨k, by rw [hd_eq, hk]; ring⟩)).symm
  have hsqf_m : Squarefree m := Squarefree.squarefree_of_dvd ⟨p, hd_eq⟩ hsqf
  have hpf_eq : d.primeFactors = insert p m.primeFactors := by
    rw [hd_eq, Nat.primeFactors_mul hm_ne hp_pr.ne_zero, hp_pr.primeFactors]
    ext q; simp
  have hp_not_m : p ∉ m.primeFactors := fun h =>
    (Nat.Prime.coprime_iff_not_dvd hp_pr).mp hcop.symm (Nat.dvd_of_mem_primeFactors h)
  have hcard_m : 2 ≤ m.primeFactors.card := by
    rw [hpf_eq, Finset.card_insert_of_notMem hp_not_m] at hcard; omega
  have hp_sq_le_m : p ^ 2 ≤ m := by
    calc p ^ 2 ≤ p ^ m.primeFactors.card := Nat.pow_le_pow_right hp_pr.pos hcard_m
      _ = ∏ _q ∈ m.primeFactors, p := (Finset.prod_const p).symm
      _ ≤ ∏ q ∈ m.primeFactors, q := Finset.prod_le_prod fun q hq =>
            Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hq).two_le
              (Nat.dvd_of_mem_primeFactors (hpf_eq ▸ Finset.mem_insert_of_mem hq))
      _ = m := Nat.prod_primeFactors_of_squarefree hsqf_m
  have hd_sq_le_m_cube : d ^ 2 ≤ m ^ 3 := by
    calc d ^ 2 = m ^ 2 * p ^ 2 := by rw [hd_eq]; ring
      _ ≤ m ^ 2 * m := Nat.mul_le_mul_left (m ^ 2) hp_sq_le_m
      _ = m ^ 3 := by ring
  have hXpos : 0 < X_R := lt_of_lt_of_le zero_lt_one hX1
  have hmR_lt : (m : ℝ) < X_R ^ ((1 : ℝ) / 3 - τ) := hpar_lt
  have hd_sq_R : (d : ℝ) ^ 2 ≤ (X_R ^ ((1 : ℝ) / 2 - τ)) ^ 2 := by
    calc (d : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by exact_mod_cast hd_sq_le_m_cube
      _ ≤ (X_R ^ ((1 : ℝ) / 3 - τ)) ^ (3 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg m) hmR_lt.le 3
      _ = X_R ^ (1 - 3 * τ) := by
          rw [← Real.rpow_natCast (X_R ^ ((1 : ℝ) / 3 - τ)) 3, ← Real.rpow_mul hXpos.le]
          congr 1; push_cast; ring
      _ ≤ X_R ^ (1 - 2 * τ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = (X_R ^ ((1 : ℝ) / 2 - τ)) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast (X_R ^ ((1 : ℝ) / 2 - τ)) 2, ← Real.rpow_mul hXpos.le]
          congr 1; push_cast; ring
  nlinarith [Nat.cast_nonneg (α := ℝ) d, Real.rpow_nonneg hXpos.le ((1 : ℝ) / 2 - τ)]

lemma buchstabTypeIIBandB_eq_empty_of_three_le {z₀ z_top r : ℕ} {τ X_R : ℝ}
    (hr : 3 ≤ r) (hτ0 : 0 < τ) (hτ1 : τ < 1 / 3) (hX1 : 1 ≤ X_R) :
    buchstabTypeIIBandB z₀ z_top τ X_R r = ∅ := by
  ext d
  simp only [buchstabTypeIIBandB, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hd
  have hle := buchstab_leaf_le_half_sub_of_three_le hr hτ0 hτ1 hX1 hd
  have hgap : X_R ^ ((1 : ℝ) / 2 - τ) ≤ X_R ^ ((1 : ℝ) / 2 + τ) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  linarith

/-- Every depth-2 leaf in Type II Band B is a product `d = p₁ * p₂` (`z₀ <= p₂ < p₁ < X_R^(1/3 - τ)`)
    satisfying `X_R^(1/2 + τ) < (d : ℝ) < X_R^(2/3 - 2*τ)`. -/
lemma buchstabTypeIIBandB_two_lt_two_thirds {z₀ z_top : ℕ} {τ X_R : ℝ}
    (hX1 : 1 ≤ X_R) {d : ℕ} (hd : d ∈ buchstabTypeIIBandB z₀ z_top τ X_R 2) :
    X_R ^ ((1 : ℝ) / 2 + τ) < (d : ℝ) ∧ (d : ℝ) < X_R ^ ((2 : ℝ) / 3 - 2 * τ) := by
  have ⟨hdL, hgt⟩ := Finset.mem_filter.mp hd
  have ⟨hdP, hpar_lt, _⟩ := Finset.mem_filter.mp hdL
  have ⟨hd1, _, hsqf, hcard, _⟩ := mem_primeProdSet_iff.mp hdP
  have ⟨hp_pr, _, _, _⟩ := minFac_mem_of_mem_primeProdSet (by norm_num) hdP
  set p₂ := d.minFac
  have hp_dvd : p₂ ∣ d := Nat.minFac_dvd d
  set p₁ := d / p₂
  have hd_eq : d = p₁ * p₂ := (Nat.div_mul_cancel hp_dvd).symm
  have hp₁_pos : 1 ≤ p₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_pr.pos
  have hp₁_ne1 : p₁ ≠ 1 := by
    intro h1
    rw [h1, one_mul] at hd_eq
    rw [hd_eq, hp_pr.primeFactors, Finset.card_singleton] at hcard
    omega
  have hp₂_le_p₁ : p₂ ≤ p₁ :=
    le_trans (Nat.minFac_le_of_dvd (Nat.minFac_prime hp₁_ne1).two_le
      (dvd_trans (Nat.minFac_dvd p₁) ⟨p₂, hd_eq⟩)) (Nat.minFac_le hp₁_pos)
  have hXpos : 0 < X_R := lt_of_lt_of_le zero_lt_one hX1
  refine ⟨hgt, ?_⟩
  have hp₁R : (p₁ : ℝ) < X_R ^ ((1 : ℝ) / 3 - τ) := hpar_lt
  have hp₂R : (p₂ : ℝ) < X_R ^ ((1 : ℝ) / 3 - τ) := lt_of_le_of_lt (by exact_mod_cast hp₂_le_p₁) hp₁R
  calc (d : ℝ) = (p₁ : ℝ) * (p₂ : ℝ) := by exact_mod_cast hd_eq
    _ < X_R ^ ((1 : ℝ) / 3 - τ) * X_R ^ ((1 : ℝ) / 3 - τ) :=
        mul_lt_mul'' hp₁R hp₂R (Nat.cast_nonneg p₁) (Nat.cast_nonneg p₂)
    _ = X_R ^ ((2 : ℝ) / 3 - 2 * τ) := by
        rw [← Real.rpow_add hXpos]; congr 1; ring

/-! ## Section 4: Unconditional `MultiBrunCor` Type I & Thin-Strip Tree Bounds -/

/-- Unified squarefree harmonic weight `∏_{p | d} (6 / p)` dominating both `typeIDensity d`
    and `idealTypeIDensityMul d` on `z₀`-rough squarefree integers (`z₀ >= 5`). -/
def buchstabW6 (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (6 / (p : ℝ))

lemma buchstabW6_nonneg (d : ℕ) : 0 ≤ buchstabW6 d :=
  Finset.prod_nonneg fun _ _ => by positivity

lemma buchstabW6_mul_prime_of_notMem {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (hnot : p ∉ m.primeFactors) :
    buchstabW6 (m * p) = buchstabW6 m * (6 / (p : ℝ)) := by
  have hpf : (m * p).primeFactors = insert p m.primeFactors := by
    rw [Nat.primeFactors_mul hm hp.ne_zero, hp.primeFactors]
    ext q; simp
  unfold buchstabW6
  rw [hpf, Finset.prod_insert hnot, mul_comm]

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hga : 0 ≤ g a := le_trans hfa (hfg a (Finset.mem_insert_self a t))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)) hga

lemma typeIDensity_le_buchstabW6 {d : ℕ} (hsqf : Squarefree d) :
    typeIDensity d ≤ buchstabW6 d := by
  have h1 : typeIDensity d = ∏ p ∈ d.primeFactors, typeIDensity p := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsqf]
    exact typeIDensity_prod_of_primes (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [h1]
  unfold buchstabW6
  refine finset_prod_le_prod_real d.primeFactors _ _ (fun p _ => typeIDensity_nonneg p) fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
  exact le_trans (typeIDensity_le_three_div hpr)
    (div_le_div_of_nonneg_right (by norm_num) hp_pos.le)

lemma idealTypeIDensityMul_le_buchstabW6 {d : ℕ} (h5 : ∀ p ∈ d.primeFactors, 5 ≤ p) :
    idealTypeIDensityMul d ≤ buchstabW6 d := by
  unfold idealTypeIDensityMul buchstabW6
  refine finset_prod_le_prod_real d.primeFactors _ _
    (fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp)) fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
  exact le_trans (idealTypeIDensity_le_four_div_prime hpr (h5 p hp))
    (div_le_div_of_nonneg_right (by norm_num) hp_pos.le)

private lemma sum_powerset_prod_eq_prod_one_add (P : Finset ℕ) (f : ℕ → ℝ) :
    (∑ T ∈ P.powerset, ∏ p ∈ T, f p) = ∏ p ∈ P, (1 + f p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union (Finset.disjoint_left.mpr fun T h1 h2 => by
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp h2
      exact ha (Finset.mem_powerset.mp h1 (Finset.mem_insert_self a U)))]
    have hinj : ∀ U₁ ∈ s.powerset, ∀ U₂ ∈ s.powerset, insert a U₁ = insert a U₂ → U₁ = U₂ := by
      intro U₁ h₁ U₂ h₂ heq
      have ha₁ : a ∉ U₁ := fun h => ha (Finset.mem_powerset.mp h₁ h)
      have ha₂ : a ∉ U₂ := fun h => ha (Finset.mem_powerset.mp h₂ h)
      have h1 := congrArg (fun T : Finset ℕ => T.erase a) heq
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using h1
    rw [Finset.sum_image hinj]
    have hpull : (∑ U ∈ s.powerset, ∏ p ∈ insert a U, f p) =
        f a * (∑ U ∈ s.powerset, ∏ p ∈ U, f p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU => ?_
      have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
      exact Finset.prod_insert haU
    rw [hpull, ih, Finset.prod_insert ha]
    ring

/-- Squarefree Euler-product bound: for any set `Dset` of squarefree integers whose prime factors
    all lie in `P`, `∑ d ∈ Dset, buchstabW6 d <= exp(∑ p ∈ P, 6 / p)`. -/
lemma sum_buchstabW6_le_exp_sum {Dset P : Finset ℕ}
    (hD : ∀ d ∈ Dset, Squarefree d ∧ d.primeFactors ⊆ P) :
    ∑ d ∈ Dset, buchstabW6 d ≤ Real.exp (∑ p ∈ P, (6 / (p : ℝ))) := by
  have hinj : ∀ d₁ ∈ Dset, ∀ d₂ ∈ Dset, d₁.primeFactors = d₂.primeFactors → d₁ = d₂ := by
    intro d₁ hd₁ d₂ hd₂ heq
    rw [← Nat.prod_primeFactors_of_squarefree (hD d₁ hd₁).1,
      ← Nat.prod_primeFactors_of_squarefree (hD d₂ hd₂).1, heq]
  have hsub : Dset.image (fun d => d.primeFactors) ⊆ P.powerset := by
    intro T hT
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hT
    exact Finset.mem_powerset.mpr (hD d hd).2
  calc ∑ d ∈ Dset, buchstabW6 d
      = ∑ T ∈ Dset.image (fun d : ℕ => d.primeFactors), ∏ p ∈ T, (6 / (p : ℝ)) :=
        (Finset.sum_image (f := fun T : Finset ℕ => ∏ p ∈ T, (6 / (p : ℝ))) hinj).symm
    _ ≤ ∑ T ∈ P.powerset, ∏ p ∈ T, (6 / (p : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          Finset.prod_nonneg fun _ _ => by positivity
    _ = ∏ p ∈ P, (1 + 6 / (p : ℝ)) := sum_powerset_prod_eq_prod_one_add P (fun p => 6 / (p : ℝ))
    _ ≤ ∏ p ∈ P, Real.exp (6 / (p : ℝ)) :=
        finset_prod_le_prod_real P _ _ (fun _ _ => by positivity) fun p _ => by
          linarith [Real.add_one_le_exp (6 / (p : ℝ))]
    _ = Real.exp (∑ p ∈ P, (6 / (p : ℝ))) := (Real.exp_sum P (fun p => 6 / (p : ℝ))).symm

/-- Polynomial-in-`1 / α` Euler-product bound: when `(N : ℝ)^(2 * α) <= z₀`, `exp 1 <= z₀`,
    and `M <= N^(2 * B_exp)` (`B_exp >= 1`), any `Dset` of squarefree integers in `[1, M]`
    with all prime factors `>= z₀` satisfies `∑ d ∈ Dset, buchstabW6 d <= exp 48 * (B_exp / α)^48`. -/
lemma sum_buchstabW6_le_exp_mul_div_pow {N z₀ M : ℕ} {α B_exp : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hB1 : 1 ≤ B_exp)
    (hN2 : 2 ≤ N) (hz₀2 : 2 ≤ z₀)
    (hz₀_lo : (N : ℝ) ^ (2 * α) ≤ (z₀ : ℝ)) (hz₀_e : Real.exp 1 ≤ (z₀ : ℝ))
    (hM_hi : (M : ℝ) ≤ (N : ℝ) ^ (2 * B_exp))
    {Dset : Finset ℕ}
    (hD : ∀ d ∈ Dset, 1 ≤ d ∧ d ≤ M ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, z₀ ≤ p) :
    ∑ d ∈ Dset, buchstabW6 d ≤ Real.exp 48 * (B_exp / α) ^ (48 : ℕ) := by
  set P := (Finset.Icc z₀ M).filter Nat.Prime
  have hD_P : ∀ d ∈ Dset, Squarefree d ∧ d.primeFactors ⊆ P := by
    intro d hd
    have ⟨hd1, hdM, hsqf, hpf⟩ := hD d hd
    refine ⟨hsqf, fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpf p hp, ?_⟩,
      Nat.prime_of_mem_primeFactors hp⟩⟩
    exact le_trans (Nat.le_of_dvd hd1 (Nat.dvd_of_mem_primeFactors hp)) hdM
  have hratio_ge1 : 1 ≤ B_exp / α := (one_le_div hα0).mpr (le_trans hα1 hB1)
  by_cases hz₀M : z₀ ≤ M
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hlogz_ge1 : 1 ≤ Real.log (z₀ : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos 1) hz₀_e
      rwa [Real.log_exp] at h
    have hlogz_pos : 0 < Real.log (z₀ : ℝ) := lt_of_lt_of_le zero_lt_one hlogz_ge1
    have hlogz_lo : 2 * α * Real.log (N : ℝ) ≤ Real.log (z₀ : ℝ) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hz₀_lo
      rwa [Real.log_rpow hNpos] at h
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hlogM_hi : Real.log (M : ℝ) ≤ 2 * B_exp * Real.log (N : ℝ) := by
      have h := Real.log_le_log hMpos hM_hi
      rwa [Real.log_rpow hNpos] at h
    have hlogM_ge : Real.log (z₀ : ℝ) ≤ Real.log (M : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hz₀M)
    have hdiv_le : Real.log (M : ℝ) / Real.log (z₀ : ℝ) ≤ B_exp / α := by
      rw [div_le_div_iff₀ hlogz_pos hα0]
      calc Real.log (M : ℝ) * α ≤ (2 * B_exp * Real.log (N : ℝ)) * α :=
            mul_le_mul_of_nonneg_right hlogM_hi hα0.le
        _ = B_exp * (2 * α * Real.log (N : ℝ)) := by ring
        _ ≤ B_exp * Real.log (z₀ : ℝ) := mul_le_mul_of_nonneg_left hlogz_lo (by linarith)
    have hlog_div : Real.log (Real.log (M : ℝ) / Real.log (z₀ : ℝ)) ≤ Real.log (B_exp / α) :=
      Real.log_le_log (div_pos (lt_of_lt_of_le hlogz_pos hlogM_ge) hlogz_pos) hdiv_le
    have hinv_z : 1 / Real.log (z₀ : ℝ) ≤ 1 := (div_le_one hlogz_pos).mpr hlogz_ge1
    have hsum_p : ∑ p ∈ P, (6 / (p : ℝ)) ≤ 48 * Real.log (B_exp / α) + 48 := by
      have h6 : ∑ p ∈ P, (6 / (p : ℝ)) = 6 * ∑ p ∈ P, ((1 : ℝ) / (p : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      rw [h6]
      have hmert := sum_inv_prime_Icc_le hz₀2 hz₀M
      linarith
    calc ∑ d ∈ Dset, buchstabW6 d
        ≤ Real.exp (∑ p ∈ P, (6 / (p : ℝ))) := sum_buchstabW6_le_exp_sum hD_P
      _ ≤ Real.exp (48 * Real.log (B_exp / α) + 48) := Real.exp_le_exp.mpr hsum_p
      _ = Real.exp 48 * Real.exp ((48 : ℕ) * Real.log (B_exp / α)) := by
          rw [add_comm, Real.exp_add]; push_cast; rfl
      _ = Real.exp 48 * (B_exp / α) ^ (48 : ℕ) := by
          rw [Real.exp_nat_mul, Real.exp_log (lt_of_lt_of_le zero_lt_one hratio_ge1)]
  · have hP_emp : P = ∅ := by
      ext p; simp only [P, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    calc ∑ d ∈ Dset, buchstabW6 d
        ≤ Real.exp (∑ p ∈ P, (6 / (p : ℝ))) := sum_buchstabW6_le_exp_sum hD_P
      _ = 1 := by rw [hP_emp, Finset.sum_empty, Real.exp_zero]
      _ ≤ Real.exp 48 * (B_exp / α) ^ (48 : ℕ) := by
          have h1 : (1 : ℝ) ≤ Real.exp 48 := Real.one_le_exp (by norm_num)
          have h2 : (1 : ℝ) ≤ (B_exp / α) ^ (48 : ℕ) := one_le_pow₀ hratio_ge1
          nlinarith

/-- Uniform harmonic band bound for `buchstabW6` on `primeProdSet r z₀ P_hi` (`r >= 1`):
    for `A <= d <= B` with `B <= K * A`, `∑ buchstabW6 d <= exp 48 * (2 / α)^48 * 24 * (log K + 1) / (α * log N)`. -/
lemma sum_buchstabW6_band_le {N z₀ P_hi r : ℕ} {α A B K : ℝ}
    (hr : 1 ≤ r) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hN2 : 2 ≤ N) (hz₀2 : 2 ≤ z₀)
    (hz₀_lo : (N : ℝ) ^ (2 * α) ≤ (z₀ : ℝ)) (hz₀_e : Real.exp 1 ≤ (z₀ : ℝ))
    (hPhi : (P_hi : ℝ) ≤ (N : ℝ) ^ (4 : ℝ))
    (hA0 : 0 < A) (hK1 : 1 ≤ K) (hBK : B ≤ K * A) :
    ∑ d ∈ (primeProdSet r z₀ P_hi).filter (fun d : ℕ => A ≤ (d : ℝ) ∧ (d : ℝ) ≤ B),
      buchstabW6 d ≤
      Real.exp 48 * (2 / α) ^ (48 : ℕ) * (24 * (Real.log K + 1) / (α * Real.log (N : ℝ))) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlogz_lo : 2 * α * Real.log (N : ℝ) ≤ Real.log (z₀ : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hz₀_lo
    rwa [Real.log_rpow hNpos] at h
  have hlogz_ge1 : 1 ≤ Real.log (z₀ : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) hz₀_e
    rwa [Real.log_exp] at h
  -- Inner prime-band bound for any `A' > 0`, `B' <= K * A'`.
  have hprime_band : ∀ {A' B' : ℝ}, 0 < A' → B' ≤ K * A' →
      ∑ q ∈ ((Finset.Icc z₀ P_hi).filter Nat.Prime).filter
        (fun q : ℕ => A' ≤ (q : ℝ) ∧ (q : ℝ) ≤ B'), (6 / (q : ℝ)) ≤
      24 * (Real.log K + 1) / (α * Real.log (N : ℝ)) := by
    intro A' B' hA' hB'
    set Sq := ((Finset.Icc z₀ P_hi).filter Nat.Prime).filter
      (fun q : ℕ => A' ≤ (q : ℝ) ∧ (q : ℝ) ≤ B')
    by_cases hSq : Sq = ∅
    · rw [hSq, Finset.sum_empty]
      have hlnK : 0 ≤ Real.log K := Real.log_nonneg hK1
      positivity
    obtain ⟨q₀, hq₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSq
    have ⟨hq₀_1, hq₀_lo, hq₀_hi⟩ := Finset.mem_filter.mp hq₀
    have hq₀_z : z₀ ≤ q₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq₀_1).1).1
    have hB'_nn : 0 ≤ B' := le_trans hA'.le (le_trans hq₀_lo hq₀_hi)
    set U₁ : ℕ := max z₀ ⌈A'⌉₊
    set U₂ : ℕ := ⌊B'⌋₊
    have hU₁2 : 2 ≤ U₁ := le_trans hz₀2 (le_max_left _ _)
    have hU₁_le_U₂ : U₁ ≤ U₂ := by
      have h1 : U₁ ≤ q₀ := max_le hq₀_z (Nat.ceil_le.mpr hq₀_lo)
      have h2 : q₀ ≤ U₂ := (Nat.le_floor_iff hB'_nn).mpr hq₀_hi
      exact le_trans h1 h2
    have hsub : Sq ⊆ (Finset.Icc U₁ U₂).filter Nat.Prime := by
      intro q hq
      have ⟨hq1, hlo, hhi⟩ := Finset.mem_filter.mp hq
      have ⟨hqIcc, hpr⟩ := Finset.mem_filter.mp hq1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨max_le (Finset.mem_Icc.mp hqIcc).1 (Nat.ceil_le.mpr hlo),
         (Nat.le_floor_iff hB'_nn).mpr hhi⟩, hpr⟩
    have hA'_le_U₁ : A' ≤ (U₁ : ℝ) :=
      le_trans (Nat.le_ceil A') (by exact_mod_cast le_max_right z₀ ⌈A'⌉₊)
    have hU₂_le_KU₁ : (U₂ : ℝ) ≤ K * (U₁ : ℝ) :=
      le_trans (Nat.floor_le hB'_nn) (le_trans hB' (mul_le_mul_of_nonneg_left hA'_le_U₁ (by linarith)))
    have hU₁_pos : (0 : ℝ) < (U₁ : ℝ) := by exact_mod_cast (show 0 < U₁ by omega)
    have hU₂_pos : (0 : ℝ) < (U₂ : ℝ) := by exact_mod_cast (show 0 < U₂ by omega)
    have hlogU₁_ge : 2 * α * Real.log (N : ℝ) ≤ Real.log (U₁ : ℝ) :=
      le_trans hlogz_lo (Real.log_le_log (by positivity) (by exact_mod_cast le_max_left z₀ ⌈A'⌉₊))
    have hlogU₁_pos : 0 < Real.log (U₁ : ℝ) := lt_of_lt_of_le (by positivity) hlogU₁_ge
    have hlog_rat : Real.log (Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ)) ≤
        Real.log K / (2 * α * Real.log (N : ℝ)) := by
      have hlogU₂_le : Real.log (U₂ : ℝ) ≤ Real.log K + Real.log (U₁ : ℝ) := by
        have h := Real.log_le_log hU₂_pos hU₂_le_KU₁
        rwa [Real.log_mul (by linarith) hU₁_pos.ne'] at h
      have hdiv_le : Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ) ≤ 1 + Real.log K / Real.log (U₁ : ℝ) := by
        rw [div_le_iff₀ hlogU₁_pos]
        have hrew : (1 + Real.log K / Real.log (U₁ : ℝ)) * Real.log (U₁ : ℝ) =
            Real.log (U₁ : ℝ) + Real.log K := by field_simp [hlogU₁_pos.ne']
        linarith
      have hdiv_pos : 0 < Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ) :=
        div_pos (lt_of_lt_of_le hlogU₁_pos (Real.log_le_log hU₁_pos (by exact_mod_cast hU₁_le_U₂))) hlogU₁_pos
      calc Real.log (Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ))
          ≤ Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ) - 1 := Real.log_le_sub_one_of_pos hdiv_pos
        _ ≤ Real.log K / Real.log (U₁ : ℝ) := by linarith
        _ ≤ Real.log K / (2 * α * Real.log (N : ℝ)) :=
            div_le_div_of_nonneg_left (Real.log_nonneg hK1) (by positivity) hlogU₁_ge
    have hinv_le : 1 / Real.log (U₁ : ℝ) ≤ 1 / (2 * α * Real.log (N : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) hlogU₁_ge
    calc ∑ q ∈ Sq, (6 / (q : ℝ))
        ≤ ∑ q ∈ (Finset.Icc U₁ U₂).filter Nat.Prime, (6 / (q : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 6 * ∑ q ∈ (Finset.Icc U₁ U₂).filter Nat.Prime, ((1 : ℝ) / (q : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
      _ ≤ 6 * (8 * (Real.log (Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ)) + 1 / Real.log (U₁ : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_inv_prime_Icc_le hU₁2 hU₁_le_U₂) (by norm_num)
      _ ≤ 6 * (8 * (Real.log K / (2 * α * Real.log (N : ℝ)) + 1 / (2 * α * Real.log (N : ℝ)))) := by
          linarith
      _ = 24 * (Real.log K + 1) / (α * Real.log (N : ℝ)) := by
          field_simp [hα0.ne', hlogN_pos.ne']; ring
  -- Outer sum over `m' in primeProdSet r' z₀ P_hi`: split `m' <= 3 * N^3`? Note `m' <= P_hi^r'`,
  -- wait: `B <= X_R` is not even needed if we bound `∑_{m' in primeProdSet r' z₀ P_hi, m' <= ⌊B⌋₊}`
  -- OR even better: if `B` is arbitrary, wait — `P_hi <= N^4`, so every prime factor of `m'` lies
  -- in `(Finset.Icc z₀ P_hi).filter Nat.Prime`, so `sum_buchstabW6_le_exp_mul_div_pow` with `M = P_hi`
  -- (`B_exp = 2`, since `P_hi <= N^(2 * 2)`) applies directly to `(primeProdSet r' z₀ P_hi).filter (fun m' => m' <= max P_hi 1)`?
  -- Wait: `m'` can exceed `P_hi` for `r' >= 2`, STILL `m'.primeFactors ⊆ (Finset.Icc z₀ P_hi).filter Nat.Prime`!!
  have houter : ∑ m' ∈ primeProdSet r' z₀ P_hi, buchstabW6 m' ≤
      Real.exp 48 * (2 / α) ^ (48 : ℕ) := by
    set P := (Finset.Icc z₀ P_hi).filter Nat.Prime
    have hD_P : ∀ m' ∈ primeProdSet r' z₀ P_hi, Squarefree m' ∧ m'.primeFactors ⊆ P := by
      intro m' hm'
      have ⟨_, _, hsqf, _, hpf⟩ := mem_primeProdSet_iff.mp hm'
      exact ⟨hsqf, fun p hp => Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr (hpf p hp), Nat.prime_of_mem_primeFactors hp⟩⟩
    have hrat1 : 1 ≤ (2 : ℝ) / α := (one_le_div hα0).mpr (by linarith)
    by_cases hz₀P : z₀ ≤ P_hi
    · have hPhi_pos : (0 : ℝ) < (P_hi : ℝ) := by exact_mod_cast (show 0 < P_hi by omega)
      have hlogP_hi : Real.log (P_hi : ℝ) ≤ 4 * Real.log (N : ℝ) := by
        have h := Real.log_le_log hPhi_pos hPhi
        rwa [Real.log_rpow hNpos] at h
      have hlogz_pos : 0 < Real.log (z₀ : ℝ) := lt_of_lt_of_le zero_lt_one hlogz_ge1
      have hlogP_ge : Real.log (z₀ : ℝ) ≤ Real.log (P_hi : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hz₀P)
      have hdiv_le : Real.log (P_hi : ℝ) / Real.log (z₀ : ℝ) ≤ 2 / α := by
        rw [div_le_div_iff₀ hlogz_pos hα0]
        calc Real.log (P_hi : ℝ) * α ≤ (4 * Real.log (N : ℝ)) * α :=
              mul_le_mul_of_nonneg_right hlogP_hi hα0.le
          _ = 2 * (2 * α * Real.log (N : ℝ)) := by ring
          _ ≤ 2 * Real.log (z₀ : ℝ) := mul_le_mul_of_nonneg_left hlogz_lo (by norm_num)
      have hlog_div : Real.log (Real.log (P_hi : ℝ) / Real.log (z₀ : ℝ)) ≤ Real.log (2 / α) :=
        Real.log_le_log (div_pos (lt_of_lt_of_le hlogz_pos hlogP_ge) hlogz_pos) hdiv_le
      have hinv_z : 1 / Real.log (z₀ : ℝ) ≤ 1 := (div_le_one hlogz_pos).mpr hlogz_ge1
      have hsum_p : ∑ p ∈ P, (6 / (p : ℝ)) ≤ 48 * Real.log (2 / α) + 48 := by
        have h6 : ∑ p ∈ P, (6 / (p : ℝ)) = 6 * ∑ p ∈ P, ((1 : ℝ) / (p : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
        rw [h6]
        have hmert := sum_inv_prime_Icc_le hz₀2 hz₀P
        linarith
      calc ∑ m' ∈ primeProdSet r' z₀ P_hi, buchstabW6 m'
          ≤ Real.exp (∑ p ∈ P, (6 / (p : ℝ))) := sum_buchstabW6_le_exp_sum hD_P
        _ ≤ Real.exp (48 * Real.log (2 / α) + 48) := Real.exp_le_exp.mpr hsum_p
        _ = Real.exp 48 * Real.exp ((48 : ℕ) * Real.log (2 / α)) := by
            rw [add_comm, Real.exp_add]; push_cast; rfl
        _ = Real.exp 48 * (2 / α) ^ (48 : ℕ) := by
            rw [Real.exp_nat_mul, Real.exp_log (lt_of_lt_of_le zero_lt_one hrat1)]
    · have hP_emp : P = ∅ := by
        ext p; simp only [P, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        omega
      calc ∑ m' ∈ primeProdSet r' z₀ P_hi, buchstabW6 m'
          ≤ Real.exp (∑ p ∈ P, (6 / (p : ℝ))) := sum_buchstabW6_le_exp_sum hD_P
        _ = 1 := by rw [hP_emp, Finset.sum_empty, Real.exp_zero]
        _ ≤ Real.exp 48 * (2 / α) ^ (48 : ℕ) := by
            have h1 : (1 : ℝ) ≤ Real.exp 48 := Real.one_le_exp (by norm_num)
            have h2 : (1 : ℝ) ≤ ((2 : ℝ) / α) ^ (48 : ℕ) := one_le_pow₀ hrat1
            nlinarith
  -- Combine `sum_primeProdSet_succ`, `hprime_band`, and `houter`.
  set B_q : ℝ := 24 * (Real.log K + 1) / (α * Real.log (N : ℝ))
  have hBq_nn : 0 ≤ B_q := by
    have := Real.log_nonneg hK1
    dsimp only [B_q]; positivity
  rw [Finset.sum_filter, sum_primeProdSet_succ]
  calc ∑ m' ∈ primeProdSet r' z₀ P_hi,
        ∑ q ∈ ((Finset.Icc z₀ P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q),
          (if A ≤ ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ B then buchstabW6 (m' * q) else 0)
      ≤ ∑ m' ∈ primeProdSet r' z₀ P_hi, buchstabW6 m' * B_q := by
        refine Finset.sum_le_sum fun m' hm' => ?_
        have ⟨hm'1, _⟩ := mem_primeProdSet_iff.mp hm'
        have hm'pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'1
        have hm'ne : m' ≠ 0 := Nat.ne_of_gt hm'1
        set Q_all := ((Finset.Icc z₀ P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q)
        rw [← Finset.sum_filter]
        have hmul_pull : ∑ q ∈ Q_all.filter (fun q => A ≤ ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ B),
              buchstabW6 (m' * q) =
            buchstabW6 m' * ∑ q ∈ Q_all.filter (fun q => A ≤ ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ B),
              (6 / (q : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q hq => ?_
          have hqQ := (Finset.mem_filter.mp hq).1
          have ⟨hq1, hlt_max⟩ := Finset.mem_filter.mp hqQ
          have hq_pr := (Finset.mem_filter.mp hq1).2
          have hall := (lt_maxPrimeFac_iff.mp hlt_max).1
          have hnot : q ∉ m'.primeFactors := fun h => lt_irrefl q (hall q h)
          exact buchstabW6_mul_prime_of_notMem hm'ne hq_pr hnot
        rw [hmul_pull]
        refine mul_le_mul_of_nonneg_left ?_ (buchstabW6_nonneg m')
        have hsub_q : Q_all.filter (fun q => A ≤ ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ B) ⊆
            ((Finset.Icc z₀ P_hi).filter Nat.Prime).filter
              (fun q : ℕ => A / (m' : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ B / (m' : ℝ)) := by
          intro q hq
          have ⟨hqQ, hlo, hhi⟩ := Finset.mem_filter.mp hq
          push_cast at hlo hhi
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqQ).1, ?_, ?_⟩
          · rw [div_le_iff₀ hm'pos]; linarith
          · rw [le_div_iff₀ hm'pos]; linarith
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_q fun _ _ _ => by positivity) ?_
        refine hprime_band (div_pos hA0 hm'pos) ?_
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hBK hm'pos.le
    _ = (∑ m' ∈ primeProdSet r' z₀ P_hi, buchstabW6 m') * B_q := (Finset.sum_mul _ _ _).symm
    _ ≤ (Real.exp 48 * (2 / α) ^ (48 : ℕ)) * B_q := mul_le_mul_of_nonneg_right houter hBq_nn


end

end HeathBrown2001
