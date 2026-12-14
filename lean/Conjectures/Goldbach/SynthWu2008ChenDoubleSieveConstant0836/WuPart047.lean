import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart041
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart042

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryKSectionDomain

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def wKSectionFixedSupport (N : Finset ℕ) (a : ℤ) (x η R S : ℝ)
    (K : WExtractedKey) (r n₁ n₂ s : ℕ) : Prop :=
  let N₁ := K.1.1 * K.1.2.1 * n₁
  let N₂ := K.1.1 * n₂
  let q₂ := K.1.2.2.1 * K.1.2.2.2.2 * (r * s)
  K.2 * r ≤ ⌊R⌋₊ ∧ wKSectionDeltaPrime K * s ≤ ⌊S⌋₊ ∧
  N₁ ∈ N ∧ N₂ ∈ N ∧
  a.natAbs.Coprime (K.1.2.2.1 * K.1.2.2.2.1) ∧ a.natAbs.Coprime q₂ ∧
  N₁.Coprime (K.1.2.2.1 * K.1.2.2.2.1) ∧ N₂.Coprime q₂ ∧
  Nat.ModEq K.1.2.2.1 N₁ N₂ ∧
  (K.1.1 : ℝ) ≤ x ^ η ∧ (K.1.2.1 : ℝ) ≤ x ^ η ∧
  (K.1.2.2.1 : ℝ) ≤ x ^ η ∧ (K.1.2.2.2.1 : ℝ) ≤ x ^ η ∧
  (K.1.2.2.2.2 : ℝ) ≤ x ^ η ∧
  (N₁.primeFactors.card : ℝ) ≤ highOmegaCutoff x ∧
  (N₂.primeFactors.card : ℝ) ≤ highOmegaCutoff x ∧
  ((wKSectionDeltaPrime K * s).primeFactors.card : ℝ) ≤ highOmegaCutoff x ∧
  s.Coprime K.2

def wKSectionCoprime (K : WExtractedKey) (a : ℤ) (r n₁ s k : ℕ) : Prop :=
  k.Coprime K.1.2.2.1 ∧ k.Coprime (K.1.2.2.2.2 * (r * s)) ∧
    a.natAbs.Coprime k ∧ (K.1.1 * K.1.2.1 * n₁).Coprime k

theorem wKSectionTuple_factor_iff
    {N : Finset ℕ} {a : ℤ} {x η R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    {K : WExtractedKey} {r n₁ n₂ s k : ℕ} (h : ℤ)
    (hf : wKSectionFixedCanonical K r n₁ n₂ s) (hk : 0 < k)
    (hkδ : k.Coprime K.1.2.2.1)
    (hkr : k.Coprime (K.1.2.2.2.2 * (r * s)))
    (hΔ : 0 < K.2) (hΔ' : 0 < wKSectionDeltaPrime K)
    (he : K.2 * wKSectionDeltaPrime K = K.1.2.2.1 * K.1.2.2.2.2) :
    (wKSectionTuple K r n₁ n₂ s h k).1 ∈
        wFactorExtractionTuples N (Ioc 0 ⌊R * S⌋₊) a
          (c2FiveSmallMask x η) R S (highOmegaCutoff x) ↔
      wKSectionFixedSupport N a x η R S K r n₁ n₂ s ∧
        k ≤ ⌊R * S⌋₊ / (K.1.2.2.1 * K.1.2.2.2.1) ∧
        a.natAbs.Coprime k ∧ (K.1.1 * K.1.2.1 * n₁).Coprime k := by
  have hv := wKSectionData_valid hf hk hkδ hkr
  have hr := hf.2.2.2.2.2.1
  have hs := hf.2.2.2.2.2.2.1
  have hδδ₁ := Nat.mul_pos hf.2.2.1 hf.2.2.2.1
  have hp : (K.2 * r) * (wKSectionDeltaPrime K * s) =
      K.1.2.2.1 * K.1.2.2.2.2 * (r * s) := by
    calc
      _ = (K.2 * wKSectionDeltaPrime K) * (r * s) := by ring
      _ = _ := by rw [he]
  have hcan : wGCDTuple
      ((K.1.2.2.1 * K.1.2.2.2.1 * k, K.1.2.2.1 * K.1.2.2.2.2 * (r * s)),
        (K.1.1 * K.1.2.1 * n₁, K.1.1 * n₂)) = wKSectionData K r n₁ n₂ s k :=
    hv.eq_canonical.symm
  have hdg := hv.d_eq.symm
  have hδg := hv.δ_eq.symm
  change (K.1.1 * K.1.2.1 * n₁).gcd (K.1.1 * n₂) = K.1.1 at hdg
  change (K.1.2.2.1 * K.1.2.2.2.1 * k).gcd
    (K.1.2.2.1 * K.1.2.2.2.2 * (r * s)) = K.1.2.2.1 at hδg
  have hq : K.1.2.2.1 * K.1.2.2.2.1 * k ∈ Ioc 0 ⌊R * S⌋₊ ↔
      k ≤ ⌊R * S⌋₊ / (K.1.2.2.1 * K.1.2.2.2.1) := by
    simp only [mem_Ioc, Nat.mul_pos hδδ₁ hk, true_and,
      Nat.le_div_iff_mul_le hδδ₁, mul_comm k]
  have haq : a.natAbs.Coprime (K.1.2.2.1 * K.1.2.2.2.1 * k) ↔
      a.natAbs.Coprime (K.1.2.2.1 * K.1.2.2.2.1) ∧ a.natAbs.Coprime k :=
    Nat.coprime_mul_iff_right
  have hnq : (K.1.1 * K.1.2.1 * n₁).Coprime (K.1.2.2.1 * K.1.2.2.2.1 * k) ↔
      (K.1.1 * K.1.2.1 * n₁).Coprime (K.1.2.2.1 * K.1.2.2.2.1) ∧
        (K.1.1 * K.1.2.1 * n₁).Coprime k := Nat.coprime_mul_iff_right
  rw [mem_wFactorExtractionTuples_iff]
  dsimp only [wKSectionTuple]
  rw [hp]
  simp only [mem_reducedModuli_fullLevel_iff, WCompatible, c2FiveSmallMask,
    wSecondExtractionDivisor, hcan, wKSectionData, hdg, hδg, hq, haq, hnq]
  dsimp only [wKSectionFixedSupport]
  constructor
  · intro ht
    tauto
  · intro ht
    have hrbox := (positive_factor_box_iff hΔ hr).mpr
      (mem_Ioc.mpr ⟨hr, (Nat.le_div_iff_mul_le hΔ).mpr
        (by simpa only [mul_comm r] using ht.1.1)⟩)
    have hsbox := (positive_factor_box_iff hΔ' hs).mpr
      (mem_Ioc.mpr ⟨hs, (Nat.le_div_iff_mul_le hΔ').mpr
        (by simpa only [mul_comm s] using ht.1.2.1)⟩)
    have hprod := supported_product_mem_fullLevel hR hS
      (mem_Ioc.mpr ⟨Nat.mul_pos hΔ hr, ht.1.1⟩)
      (mem_Ioc.mpr ⟨Nat.mul_pos hΔ' hs, ht.1.2.1⟩)
    rw [hp] at hprod
    have he' := he.symm
    tauto

def wKSectionLower (M Z : ℝ) (K : WExtractedKey) (r s : ℕ) (h : ℤ) : ℕ :=
  max 1 ⌈(h.natAbs : ℝ) * M * K.1.2.2.1 /
    (((K.1.2.2.1 * K.1.2.2.2.2 * (r * s) : ℕ) : ℝ) *
      (K.1.2.2.1 * K.1.2.2.2.1 : ℕ) * Z)⌉₊

def wKSectionUpper (R S : ℝ) (K : WExtractedKey) : ℕ :=
  ⌊R * S⌋₊ / (K.1.2.2.1 * K.1.2.2.2.1)

theorem wKSectionTuple_mem_key_iff
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {a : ℤ} {x η R S M Z : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hM : 0 < M) (hZ : 0 < Z)
    {K : WExtractedKey} {r n₁ n₂ s k : ℕ} {h : ℤ} {b : ℕ}
    (hf : wKSectionFixedCanonical K r n₁ n₂ s)
    (hΔ : 0 < K.2) (hΔ' : 0 < wKSectionDeltaPrime K)
    (he : K.2 * wKSectionDeltaPrime K = K.1.2.2.1 * K.1.2.2.2.2) :
    wKSectionTuple K r n₁ n₂ s h k ∈
        wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
          (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K ↔
      wKSectionFixedSupport N a x η R S K r n₁ n₂ s ∧
      2 ^ b ≤ h.natAbs ∧ h.natAbs < 2 ^ (b + 1) ∧
      k ∈ Icc (wKSectionLower M Z K r s h) (wKSectionUpper R S K) ∧
      wKSectionCoprime K a r n₁ s k := by
  have hQ : ∀ q ∈ Ioc 0 ⌊R * S⌋₊, 0 < q := fun _ hq => (mem_Ioc.mp hq).1
  have hnecess (ht : wKSectionTuple K r n₁ n₂ s h k ∈
      wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
        (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K) :
      0 < k ∧ k.Coprime K.1.2.2.1 ∧
        k.Coprime (K.1.2.2.2.2 * (r * s)) := by
    have hc := wKSectionTuple_canonical_of_mem hN hQ hf.1 hf.2.1
      hf.2.2.1 hf.2.2.2.1 ht
    have hz := (mem_wExtractedFrequencies_iff.mp
      (mem_filter.mp (mem_wExtractedKeyFiber_iff.mp ht).1).1).1
    have hv := (wExtractedOriginal_valid hN hQ hz).1
    rw [hc] at hv
    exact ⟨hv.k₁_pos, hv.k₁_δ, (Nat.coprime_mul_iff_left.mp hv.k_primitive).2⟩
  by_cases hc : 0 < k ∧ k.Coprime K.1.2.2.1 ∧
      k.Coprime (K.1.2.2.2.2 * (r * s))
  · obtain ⟨hk, hkδ, hkr⟩ := hc
    have hv := wKSectionData_valid hf hk hkδ hkr
    have hcan := wKSectionTuple_canonical hf hk hkδ hkr he h
    have hkey : wExtractedKey (wKSectionTuple K r n₁ n₂ s h k).1 = K := by
      rw [wExtractedKey, hcan]
      rfl
    have hfactor := wKSectionTuple_factor_iff (N := N) (a := a) (x := x) (η := η)
      hR hS h hf hk hkδ hkr hΔ hΔ' he
    have hg := hv.δ_eq.symm
    rw [Nat.gcd_comm] at hg
    have hcut := wFloorCutoff_factor_interval_iff hM hZ
      (Nat.mul_pos (Nat.mul_pos hf.2.2.1 hf.2.2.2.2.1)
        (Nat.mul_pos hf.2.2.2.2.2.1 hf.2.2.2.2.2.2.1))
      (Nat.mul_pos hf.2.2.1 hf.2.2.2.1) hg h
    dsimp only [wKSectionData] at hcut
    have hlo : 1 ≤ k := hk
    rw [mem_wExtractedKeyFiber_iff, mem_frequencyBlock_iff,
      mem_wExtractedFrequencies_iff, hfactor, hkey,
      wKSectionTuple_original he]
    dsimp only [WGCDData.original, wKSectionData, wKSectionTuple]
    have hfreq : (-(wFloorCutoff M Z (K.1.2.2.1 * K.1.2.2.2.1 * k)
        (K.1.2.2.1 * K.1.2.2.2.2 * (r * s)) : ℤ) ≤ h ∧
        h ≤ wFloorCutoff M Z (K.1.2.2.1 * K.1.2.2.2.1 * k)
          (K.1.2.2.1 * K.1.2.2.2.2 * (r * s))) ↔
        h.natAbs ≤ wFloorCutoff M Z (K.1.2.2.1 * K.1.2.2.2.1 * k)
          (K.1.2.2.1 * K.1.2.2.2.2 * (r * s)) := by omega
    rw [hfreq]
    have hswap : wFloorCutoff M Z (K.1.2.2.1 * K.1.2.2.2.1 * k)
        (K.1.2.2.1 * K.1.2.2.2.2 * (r * s)) =
        wFloorCutoff M Z (K.1.2.2.1 * K.1.2.2.2.2 * (r * s))
          (K.1.2.2.1 * K.1.2.2.2.1 * k) := by
      simp only [wFloorCutoff, Nat.lcm_comm]
    rw [hswap, hcut]
    simp only [wKSectionLower, wKSectionUpper, mem_Icc, max_le_iff,
      wKSectionCoprime, hlo, true_and]
    constructor
    · rintro ⟨⟨⟨⟨hsup, hbound, ha, hn⟩, hcut⟩, hblo, hbhi⟩, _⟩
      exact ⟨hsup, hblo, hbhi, ⟨hcut, hbound⟩, hkδ, hkr, ha, hn⟩
    · rintro ⟨hsup, hblo, hbhi, ⟨hcut, hbound⟩, _, _, ha, hn⟩
      exact ⟨⟨⟨⟨hsup, hbound, ha, hn⟩, hcut⟩, hblo, hbhi⟩, trivial⟩
  · constructor
    · exact fun ht => (hc (hnecess ht)).elim
    · intro ht
      have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 1)
        ((le_max_left 1 _).trans (mem_Icc.mp ht.2.2.2.1).1)
      exact (hc ⟨hk, ht.2.2.2.2.1, ht.2.2.2.2.2.1⟩).elim

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryKSectionReindex

open LiLiuPrereqFouvry.CoprimePartition


noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry



def wKSectionFixedGrid (x : ℝ) (N : Finset ℕ) (S : ℝ)
    (r n₁ n₂ s : ℕ) (h : ℤ) (j cap : Fin 5 → ℕ) (positive : Bool)
    (c : Finset (ℕ × ℕ)) : Prop :=
  Nat.log 2 h.natAbs = j 0 ∧ Nat.log 2 n₁ = j 2 ∧
  Nat.log 2 r = j 3 ∧ Nat.log 2 s = j 4 ∧
  h.natAbs ≤ cap 0 ∧ n₁ ≤ cap 2 ∧ r ≤ cap 3 ∧ s ≤ cap 4 ∧
  decide (0 < h) = positive ∧
  cell (wCoprimePairBound N S) (wCoprimeOrder x)
    (matrixColor (wCoprimePairBound N S) (wCoprimeOrder x) (n₂, n₁ * s)) = c

def wKSectionGridLower (M Z : ℝ) (K : WExtractedKey) (r s : ℕ)
    (h : ℤ) (j : Fin 5 → ℕ) : ℕ :=
  max (wKSectionLower M Z K r s h) (2 ^ j 1)

def wKSectionGridUpper (R S : ℝ) (K : WExtractedKey) (j cap : Fin 5 → ℕ) : ℕ :=
  min (wKSectionUpper R S K) (min (cap 1) (2 ^ (j 1 + 1) - 1))

def wKSectionCarrier (N : Finset ℕ) (a : ℤ) (x η R S M Z : ℝ)
    (K : WExtractedKey) (r n₁ n₂ s : ℕ) (h : ℤ) (b : ℕ)
    (j cap : Fin 5 → ℕ) (positive : Bool) (c : Finset (ℕ × ℕ)) : Finset ℕ :=
  (Icc (wKSectionGridLower M Z K r s h j) (wKSectionGridUpper R S K j cap)).filter
    (fun k => wKSectionFixedSupport N a x η R S K r n₁ n₂ s ∧
      2 ^ b ≤ h.natAbs ∧ h.natAbs < 2 ^ (b + 1) ∧
      wKSectionFixedGrid x N S r n₁ n₂ s h j cap positive c ∧
      wKSectionCoprime K a r n₁ s k)

def wKSectionSlice (U : Finset (WExtractedTuple × ℤ))
    (r n₁ n₂ s : ℕ) (h : ℤ) : Finset (WExtractedTuple × ℤ) :=
  U.filter (fun t => t.1.1.2.1 = r ∧
    (wGCDTuple (wExtractedOriginal t.1)).n₁ = n₁ ∧
    (wGCDTuple (wExtractedOriginal t.1)).n₂ = n₂ ∧ t.1.1.2.2 = s ∧ t.2 = h)

private theorem wu1584_grid_filter_iff
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {a : ℤ} {x η R S M Z : ℝ} {K : WExtractedKey} {r n₁ n₂ s k : ℕ}
    {h : ℤ} {b : ℕ} (hf : wKSectionFixedCanonical K r n₁ n₂ s)
    (j cap : Fin 5 → ℕ) (positive : Bool) (c : Finset (ℕ × ℕ))
    (ht : wKSectionTuple K r n₁ n₂ s h k ∈
      wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
        (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K) :
    wKSectionTuple K r n₁ n₂ s h k ∈
      wCoprimeFiber x N S
        (wAnalyticPrefix (wAnalyticDyadicBlock
          (wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
            (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K) j positive) cap) c ↔
      wKSectionFixedGrid x N S r n₁ n₂ s h j cap positive c ∧
        Nat.log 2 k = j 1 ∧ k ≤ cap 1 := by
  have hcan := wKSectionTuple_canonical_of_mem hN
    (fun _ hq => (mem_Ioc.mp hq).1) hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 ht
  have hcoords : wAnalyticCoordinates (wKSectionTuple K r n₁ n₂ s h k) =
      ![h.natAbs, k, n₁, r, s] := by
    unfold wAnalyticCoordinates
    rw [hcan]
    rfl
  have hlabel : wCoprimeLabel x N S (wKSectionTuple K r n₁ n₂ s h k) =
      cell (wCoprimePairBound N S) (wCoprimeOrder x)
        (matrixColor (wCoprimePairBound N S) (wCoprimeOrder x) (n₂, n₁ * s)) := by
    unfold wCoprimeLabel wCoprimePair
    rw [hcan]
    rfl
  simp only [wCoprimeFiber, wAnalyticPrefix, wAnalyticDyadicBlock, mem_filter,
    ht, true_and, wAnalyticDyadicKey, hcoords, funext_iff,
    Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
    Matrix.cons_val_zero, Matrix.cons_val_succ, hlabel]
  change (((Nat.log 2 h.natAbs = j 0 ∧ Nat.log 2 k = j 1 ∧
      Nat.log 2 n₁ = j 2 ∧ Nat.log 2 r = j 3 ∧ Nat.log 2 s = j 4) ∧
      decide (0 < h) = positive) ∧
      h.natAbs ≤ cap 0 ∧ k ≤ cap 1 ∧ n₁ ≤ cap 2 ∧ r ≤ cap 3 ∧ s ≤ cap 4) ∧
      _ = c ↔ _
  unfold wKSectionFixedGrid
  tauto

theorem wKSectionTuple_mem_filtered_iff
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {a : ℤ} {x η R S M Z : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hM : 0 < M) (hZ : 0 < Z)
    {K : WExtractedKey} {r n₁ n₂ s k : ℕ} {h : ℤ} {b : ℕ}
    (hf : wKSectionFixedCanonical K r n₁ n₂ s)
    (hΔ : 0 < K.2) (hΔ' : 0 < wKSectionDeltaPrime K)
    (he : K.2 * wKSectionDeltaPrime K = K.1.2.2.1 * K.1.2.2.2.2)
    (j cap : Fin 5 → ℕ) (positive : Bool) (c : Finset (ℕ × ℕ)) :
    wKSectionTuple K r n₁ n₂ s h k ∈
      wCoprimeFiber x N S
        (wAnalyticPrefix (wAnalyticDyadicBlock
          (wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
            (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K) j positive) cap) c ↔
      k ∈ wKSectionCarrier N a x η R S M Z K r n₁ n₂ s h b j cap positive c := by
  have hbase := wKSectionTuple_mem_key_iff (k := k) (h := h) (b := b) (a := a)
    (x := x) (η := η) hN hR hS hM hZ hf hΔ hΔ' he
  have hlog (hk : 0 < k) : Nat.log 2 k = j 1 ↔
      2 ^ j 1 ≤ k ∧ k ≤ 2 ^ (j 1 + 1) - 1 := by
    rw [Nat.log_eq_iff (Or.inr ⟨by decide, hk.ne'⟩)]
    have hp : 0 < 2 ^ (j 1 + 1) := by positivity
    omega
  constructor
  · intro ht
    have hb := (mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).1
    have hg := (wu1584_grid_filter_iff hN hf j cap positive c hb).mp ht
    obtain ⟨hsup, hblo, hbhi, hint, hcp⟩ := hbase.mp hb
    have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 1)
      ((le_max_left 1 _).trans (mem_Icc.mp hint).1)
    obtain ⟨hl, hu⟩ := (hlog hk).mp hg.2.1
    apply mem_filter.mpr
    refine ⟨?_, hsup, hblo, hbhi, hg.1, hcp⟩
    simpa only [wKSectionGridLower, wKSectionGridUpper, mem_Icc,
      max_le_iff, le_min_iff] using
      And.intro (And.intro (mem_Icc.mp hint).1 hl)
        (And.intro (mem_Icc.mp hint).2 (And.intro hg.2.2 hu))
  · intro hk
    obtain ⟨hint, hsup, hblo, hbhi, hg, hcp⟩ := mem_filter.mp hk
    simp only [wKSectionGridLower, wKSectionGridUpper, mem_Icc,
      max_le_iff, le_min_iff] at hint
    have hpos : 0 < k := lt_of_lt_of_le (by decide : 0 < 1)
      ((le_max_left 1 _).trans hint.1.1)
    have hb := hbase.mpr ⟨hsup, hblo, hbhi,
      mem_Icc.mpr ⟨hint.1.1, hint.2.1⟩, hcp⟩
    exact (wu1584_grid_filter_iff hN hf j cap positive c hb).mpr
      ⟨hg, (hlog hpos).mpr ⟨hint.1.2, hint.2.2.2⟩, hint.2.2.1⟩

theorem sum_wKSectionSlice
    {A : Type*} [AddCommMonoid A]
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {a : ℤ} {x η R S M Z : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hM : 0 < M) (hZ : 0 < Z)
    {K : WExtractedKey} {r n₁ n₂ s : ℕ} {h : ℤ} {b : ℕ}
    (hf : wKSectionFixedCanonical K r n₁ n₂ s)
    (hΔ : 0 < K.2) (hΔ' : 0 < wKSectionDeltaPrime K)
    (he : K.2 * wKSectionDeltaPrime K = K.1.2.2.1 * K.1.2.2.2.2)
    (j cap : Fin 5 → ℕ) (positive : Bool) (c : Finset (ℕ × ℕ))
    (F : WExtractedTuple × ℤ → A) :
    ∑ t ∈ wKSectionSlice
      (wCoprimeFiber x N S
        (wAnalyticPrefix (wAnalyticDyadicBlock
          (wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
            (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K) j positive) cap) c)
      r n₁ n₂ s h, F t =
    ∑ k ∈ wKSectionCarrier N a x η R S M Z K r n₁ n₂ s h b j cap positive c,
      F (wKSectionTuple K r n₁ n₂ s h k) := by
  let U := wCoprimeFiber x N S
    (wAnalyticPrefix (wAnalyticDyadicBlock
      (wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
        (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K) j positive) cap) c
  have hQ : ∀ q ∈ Ioc 0 ⌊R * S⌋₊, 0 < q := fun _ hq => (mem_Ioc.mp hq).1
  have hU : U ⊆ wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
      (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K := by
    intro t ht
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).1
  have hrec {t : WExtractedTuple × ℤ} (ht : t ∈ wKSectionSlice U r n₁ n₂ s h) :
      wKSectionTuple K r n₁ n₂ s h (wGCDTuple (wExtractedOriginal t.1)).k₁ = t := by
    obtain ⟨htu, hr, hn₁, hn₂, hs, hh⟩ := mem_filter.mp ht
    have ht := wExtractedKeyFiber_kSection_reconstruct hN hQ (hU htu)
    simpa only [hr, hn₁, hn₂, hs, hh] using ht
  have hmem (k : ℕ) := wKSectionTuple_mem_filtered_iff (k := k) (h := h) (b := b)
    (a := a) (x := x) (η := η) hN hR hS hM hZ hf hΔ hΔ' he j cap positive c
  refine sum_bij (fun t _ => (wGCDTuple (wExtractedOriginal t.1)).k₁) ?_ ?_ ?_ ?_
  · intro t ht
    apply (hmem _).mp
    rw [hrec ht]
    exact (mem_filter.mp ht).1
  · intro t ht u hu htu
    rw [← hrec ht, ← hrec hu, htu]
  · intro k hk
    have hu := (hmem k).mpr hk
    have hcan := wKSectionTuple_canonical_of_mem hN hQ hf.1 hf.2.1
      hf.2.2.1 hf.2.2.2.1 (hU hu)
    refine ⟨wKSectionTuple K r n₁ n₂ s h k, mem_filter.mpr ⟨hu, ?_⟩, ?_⟩
    · rw [hcan]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [hcan]
      rfl
  · intro t ht
    rw [hrec ht]

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryKSectionPair

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wKSectionCoprime_iff (K : WExtractedKey) (a : ℤ) (r n₁ s k : ℕ) :
    wKSectionCoprime K a r n₁ s k ↔
      k.Coprime (K.1.2.2.1 * (K.1.2.2.2.2 * (r * s)) *
        a.natAbs * (K.1.1 * K.1.2.1 * n₁)) := by
  rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  constructor
  · rintro ⟨hδ, hr, ha, hn⟩
    exact ⟨⟨⟨hδ, hr⟩, ha.symm⟩, hn.symm⟩
  · rintro ⟨⟨⟨hδ, hr⟩, ha⟩, hn⟩
    exact ⟨hδ, hr, ha.symm, hn.symm⟩

theorem wKSectionCarrier_inter
    (N : Finset ℕ) (a : ℤ) (x η R S M Z : ℝ) (K : WExtractedKey)
    (r n₁ n₂ n₂' s s' : ℕ) (h h' : ℤ) (b : ℕ)
    (j cap : Fin 5 → ℕ) (positive : Bool) (c : Finset (ℕ × ℕ)) :
    wKSectionCarrier N a x η R S M Z K r n₁ n₂ s h b j cap positive c ∩
      wKSectionCarrier N a x η R S M Z K r n₁ n₂' s' h' b j cap positive c =
    (Icc (max (wKSectionGridLower M Z K r s h j)
        (wKSectionGridLower M Z K r s' h' j))
      (wKSectionGridUpper R S K j cap)).filter (fun k =>
        (wKSectionFixedSupport N a x η R S K r n₁ n₂ s ∧
          2 ^ b ≤ h.natAbs ∧ h.natAbs < 2 ^ (b + 1) ∧
          wKSectionFixedGrid x N S r n₁ n₂ s h j cap positive c ∧
          wKSectionCoprime K a r n₁ s k) ∧
        (wKSectionFixedSupport N a x η R S K r n₁ n₂' s' ∧
          2 ^ b ≤ h'.natAbs ∧ h'.natAbs < 2 ^ (b + 1) ∧
          wKSectionFixedGrid x N S r n₁ n₂' s' h' j cap positive c ∧
          wKSectionCoprime K a r n₁ s' k)) := by
  ext k
  simp only [wKSectionCarrier, mem_inter, mem_filter, mem_Icc, max_le_iff]
  constructor
  · rintro ⟨⟨⟨hl, hu⟩, hp⟩, ⟨⟨hl', _⟩, hp'⟩⟩
    exact ⟨⟨⟨hl, hl'⟩, hu⟩, hp, hp'⟩
  · rintro ⟨⟨⟨hl, hl'⟩, hu⟩, hp, hp'⟩
    exact ⟨⟨⟨hl, hu⟩, hp⟩, ⟨⟨hl', hu⟩, hp'⟩⟩

theorem sum_wKSectionSlice_pair
    {A : Type*} [AddCommMonoid A]
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {a : ℤ} {x η R S M Z : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hM : 0 < M) (hZ : 0 < Z)
    {K : WExtractedKey} {r n₁ n₂ n₂' s s' : ℕ} {h h' : ℤ} {b : ℕ}
    (hf : wKSectionFixedCanonical K r n₁ n₂ s)
    (hf' : wKSectionFixedCanonical K r n₁ n₂' s')
    (hΔ : 0 < K.2) (hΔ' : 0 < wKSectionDeltaPrime K)
    (he : K.2 * wKSectionDeltaPrime K = K.1.2.2.1 * K.1.2.2.2.2)
    (j cap : Fin 5 → ℕ) (positive : Bool) (c : Finset (ℕ × ℕ))
    (F : (WExtractedTuple × ℤ) → (WExtractedTuple × ℤ) → A) :
    let U := wCoprimeFiber x N S
      (wAnalyticPrefix (wAnalyticDyadicBlock
        (wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
          (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K) j positive) cap) c
    (∑ t ∈ wKSectionSlice U r n₁ n₂ s h,
      ∑ u ∈ wKSectionSlice U r n₁ n₂' s' h',
        if (wGCDTuple (wExtractedOriginal t.1)).k₁ =
            (wGCDTuple (wExtractedOriginal u.1)).k₁ then F t u else 0) =
    ∑ k ∈ wKSectionCarrier N a x η R S M Z K r n₁ n₂ s h b j cap positive c ∩
      wKSectionCarrier N a x η R S M Z K r n₁ n₂' s' h' b j cap positive c,
      F (wKSectionTuple K r n₁ n₂ s h k) (wKSectionTuple K r n₁ n₂' s' h' k) := by
  dsimp only
  let C := wKSectionCarrier N a x η R S M Z K r n₁ n₂ s h b j cap positive c
  let C' := wKSectionCarrier N a x η R S M Z K r n₁ n₂' s' h' b j cap positive c
  have hcoord {n₂ s : ℕ} {h : ℤ}
      (hf : wKSectionFixedCanonical K r n₁ n₂ s) {k : ℕ}
      (hk : k ∈ wKSectionCarrier N a x η R S M Z K r n₁ n₂ s h b j cap positive c) :
      (wGCDTuple (wExtractedOriginal (wKSectionTuple K r n₁ n₂ s h k).1)).k₁ = k := by
    have ht := (wKSectionTuple_mem_filtered_iff hN hR hS hM hZ hf hΔ hΔ' he
      j cap positive c).mpr hk
    have hb := (mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).1
    rw [wKSectionTuple_canonical_of_mem hN (fun _ hq => (mem_Ioc.mp hq).1)
      hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hb]
    rfl
  calc
    _ = ∑ k ∈ C, ∑ l ∈ C',
        if k = l then F (wKSectionTuple K r n₁ n₂ s h k)
          (wKSectionTuple K r n₁ n₂' s' h' l) else 0 := by
      rw [sum_wKSectionSlice hN hR hS hM hZ hf hΔ hΔ' he j cap positive c]
      apply sum_congr rfl
      intro k hk
      rw [sum_wKSectionSlice hN hR hS hM hZ hf' hΔ hΔ' he j cap positive c]
      apply sum_congr rfl
      intro l hl
      rw [hcoord hf hk, hcoord hf' hl]
    _ = _ := by
      simp only [sum_ite_eq]
      rw [← sum_filter]
      apply sum_congr
      · ext k
        simp only [mem_filter, mem_inter, C, C']
      · intro k _
        rfl

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryKSectionPhase

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wKSection_DPrime_pos {K : WExtractedKey} {r n₁ n₂ s : ℕ}
    (hf : wKSectionFixedCanonical K r n₁ n₂ s) : 0 < K.D' := by
  exact Nat.mul_pos (Nat.mul_pos hf.1 hf.2.1)
    (Nat.mul_pos (Nat.mul_pos hf.2.2.1 hf.2.2.2.1) hf.2.2.2.2.1)

theorem wKSectionTuple_coprime_DPrime
    {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {P : WOriginalTuple → Prop} {R S ξ : ℝ} {b : ℕ}
    {K : WExtractedKey} {r n₁ n₂ s k : ℕ} {h : ℤ}
    (hf : wKSectionFixedCanonical K r n₁ n₂ s)
    (ht : wKSectionTuple K r n₁ n₂ s h k ∈
      wExtractedKeyFiber H N Q a P R S ξ b K) :
    k.Coprime K.D' := by
  have hcan := wKSectionTuple_canonical_of_mem hN hQ hf.1 hf.2.1
    hf.2.2.1 hf.2.2.2.1 ht
  have hz := (mem_wExtractedFrequencies_iff.mp
    (mem_filter.mp (mem_wExtractedKeyFiber_iff.mp ht).1).1).1
  obtain ⟨hv, hc⟩ := wExtractedOriginal_valid hN hQ hz
  rw [hcan] at hv
  have hp := (hv.phase_coprime hc).1
  change (n₁ * k * (r * s)).Coprime K.D' at hp
  exact (Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_left.mp hp).1).2

theorem wKSectionTuple_smallRoot_congr
    {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {P : WOriginalTuple → Prop} {R S ξ : ℝ} {b : ℕ}
    {K : WExtractedKey} {r n₁ n₂ s k l : ℕ} {h : ℤ}
    (hf : wKSectionFixedCanonical K r n₁ n₂ s)
    (ht : wKSectionTuple K r n₁ n₂ s h k ∈
      wExtractedKeyFiber H N Q a P R S ξ b K)
    (hu : wKSectionTuple K r n₁ n₂ s h l ∈
      wExtractedKeyFiber H N Q a P R S ξ b K)
    (hkl : Nat.ModEq K.D' k l) :
    wActualSmallRootFactor a (wKSectionTuple K r n₁ n₂ s h k) =
      wActualSmallRootFactor a (wKSectionTuple K r n₁ n₂ s h l) := by
  have htcan := wKSectionTuple_canonical_of_mem hN hQ hf.1 hf.2.1
    hf.2.2.1 hf.2.2.2.1 ht
  have hucan := wKSectionTuple_canonical_of_mem hN hQ hf.1 hf.2.1
    hf.2.2.1 hf.2.2.2.1 hu
  have htz := (mem_wExtractedFrequencies_iff.mp
    (mem_filter.mp (mem_wExtractedKeyFiber_iff.mp ht).1).1).1
  have huz := (mem_wExtractedFrequencies_iff.mp
    (mem_filter.mp (mem_wExtractedKeyFiber_iff.mp hu).1).1).1
  obtain ⟨hvt, hct⟩ := wExtractedOriginal_valid hN hQ htz
  obtain ⟨hvu, hcu⟩ := wExtractedOriginal_valid hN hQ huz
  rw [htcan] at hvt
  rw [hucan] at hvu
  have he := wSmallRootPhase_congr hvt.d_pos hvt.d₁_pos hvt.D_pos
    hvt.δ_coprime (hvt.small_compatible hct) (hvu.small_compatible hcu)
    hvt.k_D hvu.k_D (hvt.phase_coprime hct).1 (hvu.phase_coprime hcu).1
    (Nat.ModEq.refl _) (Nat.ModEq.refl _) (hkl.mul_right (r * s)) a
  unfold wActualSmallRootFactor
  rw [htcan, hucan]
  exact congrArg (fourier h) he

theorem wKSectionCoprime_pair_iff_of_units
    (K : WExtractedKey) (a : ℤ) (r n₁ s s' k : ℕ)
    (hkD : k.Coprime K.D') (hkq : k.Coprime (n₁ * r * s * s')) :
    (wKSectionCoprime K a r n₁ s k ∧ wKSectionCoprime K a r n₁ s' k) ↔
      k.Coprime a.natAbs := by
  rw [wKSectionCoprime_iff, wKSectionCoprime_iff]
  dsimp only [WExtractedKey.D', WExtractedKey.D] at hkD
  simp only [Nat.coprime_mul_iff_right] at hkD hkq ⊢
  tauto

theorem wKSection_sieved_phase_eq
    {K : WExtractedKey} {a : ℤ} {r n₁ s s' k : ℕ}
    [NeZero (n₁ * r * s * s')]
    (hkD : k.Coprime K.D') (d : ℤ) :
    (if wKSectionCoprime K a r n₁ s k ∧ wKSectionCoprime K a r n₁ s' k
      then reciprocalPhase (n₁ * r * s * s') d k else 0) =
      if k.Coprime a.natAbs then reciprocalPhase (n₁ * r * s * s') d k else 0 := by
  by_cases hkq : k.Coprime (n₁ * r * s * s')
  · simp only [wKSectionCoprime_pair_iff_of_units K a r n₁ s s' k hkD hkq]
  · have hz : reciprocalPhase (n₁ * r * s * s') d k = 0 := by
      rw [reciprocalPhase, ite_eq_right]
      exact fun hu => hkq ((ZMod.isUnit_iff_coprime k _).mp hu)
    simp only [hz, ite_self]

theorem wKSectionPair_phase_data
    {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {x η R S : ℝ} {b : ℕ} {K : WExtractedKey}
    {U : Finset (WExtractedTuple × ℤ)}
    (hU : U ⊆ wExtractedKeyFiber H N Q a (c2FiveSmallMask x η)
      R S (highOmegaCutoff x) b K)
    {c : Finset (ℕ × ℕ)} {r n₁ n₂ n₂' s s' k : ℕ} {h h' : ℤ}
    [NeZero (n₁ * r * s * s')]
    (hf : wKSectionFixedCanonical K r n₁ n₂ s)
    (hf' : wKSectionFixedCanonical K r n₁ n₂' s')
    (ht : wKSectionTuple K r n₁ n₂ s h k ∈ wCoprimeFiber x N S U c)
    (hu : wKSectionTuple K r n₁ n₂' s' h' k ∈ wCoprimeFiber x N S U c) :
    (K.D' * n₂ * n₂').Coprime (n₁ * r * s * s') ∧
      K.D'.Coprime (n₁ * r * s * s') ∧ k.Coprime K.D' ∧
      wActualReciprocalCorrelation K a
        (wKSectionTuple K r n₁ n₂ s h k) (wKSectionTuple K r n₁ n₂' s' h' k) =
        reciprocalPhase (n₁ * r * s * s')
          (iv3CorrelationNumerator K.1.2.1 n₁ n₂ n₂' s s' a h h' *
            wPhaseInverse (K.D' * n₂ * n₂') (n₁ * r * s * s')) k := by
  have htf := hU (mem_filter.mp ht).1
  have huf := hU (mem_filter.mp hu).1
  have htcan := wKSectionTuple_canonical_of_mem hN hQ hf.1 hf.2.1
    hf.2.2.1 hf.2.2.2.1 htf
  have hucan := wKSectionTuple_canonical_of_mem hN hQ hf'.1 hf'.2.1
    hf'.2.2.1 hf'.2.2.2.1 huf
  have hp := wCoprimeFiber_common_inverse_coprime hN hQ hU ht hu
    (by rw [htcan, hucan]; rfl) rfl (by rw [htcan, hucan]; rfl)
  rw [htcan, hucan] at hp
  change (K.D' * n₂ * n₂' * k).Coprime (n₁ * r * s * s') at hp
  obtain ⟨hB, hk⟩ := Nat.coprime_mul_iff_left.mp hp
  refine ⟨hB, (Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_left.mp hB).1).1,
    wKSectionTuple_coprime_DPrime hN hQ hf htf, ?_⟩
  unfold wActualReciprocalCorrelation wActualCorrelationModulus
    wActualCorrelationNumerator
  rw [htcan, hucan]
  exact iv3ReciprocalCircle_eq_reciprocalPhase hB hk _

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryKSectionCancellation

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def wKSectionPairResidueSum
    (N : Finset ℕ) (a : ℤ) (x η R S M Z : ℝ) (K : WExtractedKey)
    (r n₁ n₂ n₂' s s' : ℕ) (h h' : ℤ) (b : ℕ)
    (j cap : Fin 5 → ℕ) (positive : Bool) (c : Finset (ℕ × ℕ)) (v : ℕ) : ℂ :=
  ∑ k ∈ (wKSectionCarrier N a x η R S M Z K r n₁ n₂ s h b j cap positive c ∩
      wKSectionCarrier N a x η R S M Z K r n₁ n₂' s' h' b j cap positive c).filter
        (fun k => k % K.D' = v % K.D'),
    (wActualSmallRootFactor a (wKSectionTuple K r n₁ n₂ s h k) *
      star (wActualSmallRootFactor a (wKSectionTuple K r n₁ n₂' s' h' k))) *
      wActualReciprocalCorrelation K a (wKSectionTuple K r n₁ n₂ s h k)
        (wKSectionTuple K r n₁ n₂' s' h' k)

def wKSectionPairSum
    (N : Finset ℕ) (a : ℤ) (x η R S M Z : ℝ) (K : WExtractedKey)
    (r n₁ n₂ n₂' s s' : ℕ) (h h' : ℤ) (b : ℕ)
    (j cap : Fin 5 → ℕ) (positive : Bool) (c : Finset (ℕ × ℕ)) : ℂ :=
  ∑ k ∈ wKSectionCarrier N a x η R S M Z K r n₁ n₂ s h b j cap positive c ∩
      wKSectionCarrier N a x η R S M Z K r n₁ n₂' s' h' b j cap positive c,
    (wActualSmallRootFactor a (wKSectionTuple K r n₁ n₂ s h k) *
      star (wActualSmallRootFactor a (wKSectionTuple K r n₁ n₂' s' h' k))) *
      wActualReciprocalCorrelation K a (wKSectionTuple K r n₁ n₂ s h k)
        (wKSectionTuple K r n₁ n₂' s' h' k)

theorem wKSectionPairSum_eq_residues
    (N : Finset ℕ) (a : ℤ) (x η R S M Z : ℝ) (K : WExtractedKey)
    (r n₁ n₂ n₂' s s' : ℕ) (h h' : ℤ) (b : ℕ)
    (j cap : Fin 5 → ℕ) (positive : Bool) (c : Finset (ℕ × ℕ))
    (hD : 0 < K.D') :
    wKSectionPairSum N a x η R S M Z K r n₁ n₂ n₂' s s' h h' b j cap positive c =
      ∑ v ∈ range K.D',
        wKSectionPairResidueSum N a x η R S M Z K r n₁ n₂ n₂' s s'
          h h' b j cap positive c v := by
  let T := wKSectionCarrier N a x η R S M Z K r n₁ n₂ s h b j cap positive c ∩
    wKSectionCarrier N a x η R S M Z K r n₁ n₂' s' h' b j cap positive c
  let F := fun k =>
    (wActualSmallRootFactor a (wKSectionTuple K r n₁ n₂ s h k) *
      star (wActualSmallRootFactor a (wKSectionTuple K r n₁ n₂' s' h' k))) *
      wActualReciprocalCorrelation K a (wKSectionTuple K r n₁ n₂ s h k)
        (wKSectionTuple K r n₁ n₂' s' h' k)
  change ∑ k ∈ T, F k = ∑ v ∈ range K.D',
    ∑ k ∈ T.filter (fun k => k % K.D' = v % K.D'), F k
  calc
    _ = ∑ v ∈ range K.D', ∑ k ∈ T.filter (fun k => k % K.D' = v), F k :=
      (sum_fiberwise_of_maps_to (fun k _ => mem_range.mpr (Nat.mod_lt k hD)) F).symm
    _ = _ := by
      apply sum_congr rfl
      intro v hv
      rw [Nat.mod_eq_of_lt (mem_range.mp hv)]

theorem wKSectionPairResidueSum_norm_eq
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {a : ℤ} {x η R S M Z : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hM : 0 < M) (hZ : 0 < Z)
    {K : WExtractedKey} {r n₁ n₂ n₂' s s' : ℕ} {h h' : ℤ} {b k₀ : ℕ}
    [NeZero (n₁ * r * s * s')]
    (hf : wKSectionFixedCanonical K r n₁ n₂ s)
    (hf' : wKSectionFixedCanonical K r n₁ n₂' s')
    (hΔ : 0 < K.2) (hΔ' : 0 < wKSectionDeltaPrime K)
    (he : K.2 * wKSectionDeltaPrime K = K.1.2.2.1 * K.1.2.2.2.2)
    (j cap : Fin 5 → ℕ) (positive : Bool) (c : Finset (ℕ × ℕ))
    (hk₀ : k₀ ∈
      wKSectionCarrier N a x η R S M Z K r n₁ n₂ s h b j cap positive c ∩
      wKSectionCarrier N a x η R S M Z K r n₁ n₂' s' h' b j cap positive c) :
    ‖wKSectionPairResidueSum N a x η R S M Z K r n₁ n₂ n₂' s s'
      h h' b j cap positive c k₀‖ =
    ‖sievedReciprocalInterval (n₁ * r * s * s')
      (iv3CorrelationNumerator K.1.2.1 n₁ n₂ n₂' s s' a h h' *
        wPhaseInverse (K.D' * n₂ * n₂') (n₁ * r * s * s'))
      k₀ K.D' a.natAbs
      (max (wKSectionGridLower M Z K r s h j) (wKSectionGridLower M Z K r s' h' j))
      (wKSectionGridUpper R S K j cap)‖ := by
  let U := wAnalyticPrefix (wAnalyticDyadicBlock
    (wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
      (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K) j positive) cap
  have hU : U ⊆ wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
      (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K := by
    intro t ht
    exact (mem_filter.mp (mem_filter.mp ht).1).1
  have hQ : ∀ q ∈ Ioc 0 ⌊R * S⌋₊, 0 < q := fun _ hq => (mem_Ioc.mp hq).1
  have hmem (k : ℕ) := wKSectionTuple_mem_filtered_iff (k := k) (h := h) (b := b)
    (a := a) (x := x) (η := η) hN hR hS hM hZ hf hΔ hΔ' he j cap positive c
  have hmem' (k : ℕ) := wKSectionTuple_mem_filtered_iff (k := k) (h := h') (b := b)
    (a := a) (x := x) (η := η) hN hR hS hM hZ hf' hΔ hΔ' he j cap positive c
  have ht₀ := (hmem k₀).mpr (mem_inter.mp hk₀).1
  have hu₀ := (hmem' k₀).mpr (mem_inter.mp hk₀).2
  have hdata₀ := wKSectionPair_phase_data hN hQ hU hf hf' ht₀ hu₀
  have hp := (mem_filter.mp (mem_inter.mp hk₀).1).2
  have hp' := (mem_filter.mp (mem_inter.mp hk₀).2).2
  let root := wActualSmallRootFactor a (wKSectionTuple K r n₁ n₂ s h k₀) *
    star (wActualSmallRootFactor a (wKSectionTuple K r n₁ n₂' s' h' k₀))
  have heq : wKSectionPairResidueSum N a x η R S M Z K r n₁ n₂ n₂' s s'
      h h' b j cap positive c k₀ =
      root * sievedReciprocalInterval (n₁ * r * s * s')
        (iv3CorrelationNumerator K.1.2.1 n₁ n₂ n₂' s s' a h h' *
          wPhaseInverse (K.D' * n₂ * n₂') (n₁ * r * s * s'))
        k₀ K.D' a.natAbs
        (max (wKSectionGridLower M Z K r s h j) (wKSectionGridLower M Z K r s' h' j))
        (wKSectionGridUpper R S K j cap) := by
    unfold wKSectionPairResidueSum sievedReciprocalInterval
    rw [wKSectionCarrier_inter, filter_filter, sum_filter, mul_sum]
    apply sum_congr rfl
    intro k hk
    by_cases hmod : k % K.D' = k₀ % K.D'
    · have hkD : k.Coprime K.D' :=
        (Nat.ModEq.gcd_eq hmod).trans hdata₀.2.2.1
      by_cases hcp : wKSectionCoprime K a r n₁ s k ∧ wKSectionCoprime K a r n₁ s' k
      · have hck : k ∈
            wKSectionCarrier N a x η R S M Z K r n₁ n₂ s h b j cap positive c ∩
            wKSectionCarrier N a x η R S M Z K r n₁ n₂' s' h' b j cap positive c := by
          rw [wKSectionCarrier_inter]
          exact mem_filter.mpr ⟨hk, ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hcp.1⟩,
            ⟨hp'.1, hp'.2.1, hp'.2.2.1, hp'.2.2.2.1, hcp.2⟩⟩
        have ht := (hmem k).mpr (mem_inter.mp hck).1
        have hu := (hmem' k).mpr (mem_inter.mp hck).2
        have hdata := wKSectionPair_phase_data hN hQ hU hf hf' ht hu
        have hroot := wKSectionTuple_smallRoot_congr hN hQ hf
          (hU (mem_filter.mp ht).1) (hU (mem_filter.mp ht₀).1) hmod
        have hroot' := wKSectionTuple_smallRoot_congr hN hQ hf'
          (hU (mem_filter.mp hu).1) (hU (mem_filter.mp hu₀).1) hmod
        have hka : k.Coprime a.natAbs := hcp.1.2.2.1.symm
        simp only [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp'.1, hp'.2.1,
          hp'.2.2.1, hp'.2.2.2.1, hcp.1, hcp.2, hmod, and_self, ite_true, true_and,
          hroot, hroot', hdata.2.2.2, root]
        rw [ite_eq_left hka]
      · have hz := wKSection_sieved_phase_eq (a := a) (r := r) (n₁ := n₁)
          (s := s) (s' := s') hkD
          (iv3CorrelationNumerator K.1.2.1 n₁ n₂ n₂' s s' a h h' *
            wPhaseInverse (K.D' * n₂ * n₂') (n₁ * r * s * s'))
        simp only [ite_eq_right hcp] at hz
        simp only [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp'.1, hp'.2.1,
          hp'.2.2.1, hp'.2.2.2.1, true_and, hmod, and_true, ite_eq_right hcp,
          ← hz, mul_zero]
    · simp only [hmod, and_false, false_and, ite_false, mul_zero]
  rw [heq, norm_mul]
  have hroot : ‖root‖ = 1 := by
    simp only [root, norm_mul, norm_star, norm_wActualSmallRootFactor, mul_one]
  rw [hroot, one_mul]

theorem wKSectionPairResidueSum_fouvry {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (N : Finset ℕ) (a : ℤ) (x η R S M Z : ℝ) (K : WExtractedKey)
      (r n₁ n₂ n₂' s s' : ℕ) (h h' : ℤ) (b : ℕ)
      (j cap : Fin 5 → ℕ) (positive : Bool) (c : Finset (ℕ × ℕ)) (v : ℕ),
      (∀ n ∈ N, 0 < n) → a ≠ 0 → 0 ≤ R → 0 ≤ S → 0 < M → 0 < Z →
      wKSectionFixedCanonical K r n₁ n₂ s →
      wKSectionFixedCanonical K r n₁ n₂' s' →
      0 < K.2 → 0 < wKSectionDeltaPrime K →
      K.2 * wKSectionDeltaPrime K = K.1.2.2.1 * K.1.2.2.2.2 →
      ‖wKSectionPairResidueSum N a x η R S M Z K r n₁ n₂ n₂' s s'
        h h' b j cap positive c v‖ ≤
        C * (a.natAbs.divisors.card : ℝ) *
          (1 + ((wKSectionGridUpper R S K j cap -
            max (wKSectionGridLower M Z K r s h j)
              (wKSectionGridLower M Z K r s' h' j) + 1 : ℕ) : ℝ) /
              ((K.D' : ℝ) * (n₁ * r * s * s' : ℕ))) *
          Real.sqrt ((n₁ * r * s * s').gcd
            (iv3CorrelationNumerator K.1.2.1 n₁ n₂ n₂' s s' a h h').natAbs) *
          (n₁ * r * s * s' : ℕ) ^ (1 / 2 + ε : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := sievedReciprocalInterval_fouvry hε
  refine ⟨C, hC, ?_⟩
  intro N a x η R S M Z K r n₁ n₂ n₂' s s' h h' b j cap positive c v
    hN ha hR hS hM hZ hf hf' hΔ hΔ' he
  let T := wKSectionCarrier N a x η R S M Z K r n₁ n₂ s h b j cap positive c ∩
    wKSectionCarrier N a x η R S M Z K r n₁ n₂' s' h' b j cap positive c
  by_cases hne : (T.filter (fun k => k % K.D' = v % K.D')).Nonempty
  · obtain ⟨k₀, hk⟩ := hne
    obtain ⟨hk₀, hkv⟩ := mem_filter.mp hk
    have hq : 0 < n₁ * r * s * s' :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hf.2.2.2.2.2.2.2.1
        hf.2.2.2.2.2.1) hf.2.2.2.2.2.2.1) hf'.2.2.2.2.2.2.1
    let : NeZero (n₁ * r * s * s') := ⟨hq.ne'⟩
    have hsame : wKSectionPairResidueSum N a x η R S M Z K r n₁ n₂ n₂' s s'
        h h' b j cap positive c v =
        wKSectionPairResidueSum N a x η R S M Z K r n₁ n₂ n₂' s s'
          h h' b j cap positive c k₀ := by
      simp only [wKSectionPairResidueSum, hkv]
    rw [hsame, wKSectionPairResidueSum_norm_eq hN hR hS hM hZ
      hf hf' hΔ hΔ' he j cap positive c hk₀]
    let U := wAnalyticPrefix (wAnalyticDyadicBlock
      (wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
        (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K) j positive) cap
    have hU : U ⊆ wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
        (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K := by
      intro t ht
      exact (mem_filter.mp (mem_filter.mp ht).1).1
    have ht := (wKSectionTuple_mem_filtered_iff hN hR hS hM hZ hf hΔ hΔ' he
      j cap positive c).mpr (mem_inter.mp hk₀).1
    have hu := (wKSectionTuple_mem_filtered_iff hN hR hS hM hZ hf' hΔ hΔ' he
      j cap positive c).mpr (mem_inter.mp hk₀).2
    have hd := wKSectionPair_phase_data hN (fun _ hq => (mem_Ioc.mp hq).1)
      hU hf hf' ht hu
    have hb := hbound (n₁ * r * s * s') inferInstance
      (iv3CorrelationNumerator K.1.2.1 n₁ n₂ n₂' s s' a h h' *
        wPhaseInverse (K.D' * n₂ * n₂') (n₁ * r * s * s')) k₀ K.D' a.natAbs
      (max (wKSectionGridLower M Z K r s h j) (wKSectionGridLower M Z K r s' h' j))
      (wKSectionGridUpper R S K j cap) (wKSection_DPrime_pos hf) hd.2.1 hd.2.2.1
      (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ha))
    rw [iv3_gcd_inverse_twist hd.1] at hb
    exact hb
  · have hempty := not_nonempty_iff_eq_empty.mp hne
    unfold wKSectionPairResidueSum
    change ‖∑ k ∈ T.filter (fun k => k % K.D' = v % K.D'), _‖ ≤ _
    rw [hempty, sum_empty, norm_zero]
    positivity

theorem wKSectionPairSum_fouvry {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (N : Finset ℕ) (a : ℤ) (x η R S M Z : ℝ) (K : WExtractedKey)
      (r n₁ n₂ n₂' s s' : ℕ) (h h' : ℤ) (b : ℕ)
      (j cap : Fin 5 → ℕ) (positive : Bool) (c : Finset (ℕ × ℕ)),
      (∀ n ∈ N, 0 < n) → a ≠ 0 → 0 ≤ R → 0 ≤ S → 0 < M → 0 < Z →
      wKSectionFixedCanonical K r n₁ n₂ s →
      wKSectionFixedCanonical K r n₁ n₂' s' →
      0 < K.2 → 0 < wKSectionDeltaPrime K →
      K.2 * wKSectionDeltaPrime K = K.1.2.2.1 * K.1.2.2.2.2 →
      ‖wKSectionPairSum N a x η R S M Z K r n₁ n₂ n₂' s s'
        h h' b j cap positive c‖ ≤
        C * (a.natAbs.divisors.card : ℝ) *
          ((K.D' : ℝ) + ((wKSectionGridUpper R S K j cap -
            max (wKSectionGridLower M Z K r s h j)
              (wKSectionGridLower M Z K r s' h' j) + 1 : ℕ) : ℝ) /
              (n₁ * r * s * s' : ℕ)) *
          Real.sqrt ((n₁ * r * s * s').gcd
            (iv3CorrelationNumerator K.1.2.1 n₁ n₂ n₂' s s' a h h').natAbs) *
          (n₁ * r * s * s' : ℕ) ^ (1 / 2 + ε : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := wKSectionPairResidueSum_fouvry hε
  refine ⟨C, hC, ?_⟩
  intro N a x η R S M Z K r n₁ n₂ n₂' s s' h h' b j cap positive c
    hN ha hR hS hM hZ hf hf' hΔ hΔ' he
  have hD := wKSection_DPrime_pos hf
  rw [wKSectionPairSum_eq_residues N a x η R S M Z K r n₁ n₂ n₂' s s'
    h h' b j cap positive c hD]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _v ∈ range K.D',
        C * (a.natAbs.divisors.card : ℝ) *
          (1 + ((wKSectionGridUpper R S K j cap -
            max (wKSectionGridLower M Z K r s h j)
              (wKSectionGridLower M Z K r s' h' j) + 1 : ℕ) : ℝ) /
              ((K.D' : ℝ) * (n₁ * r * s * s' : ℕ))) *
          Real.sqrt ((n₁ * r * s * s').gcd
            (iv3CorrelationNumerator K.1.2.1 n₁ n₂ n₂' s s' a h h').natAbs) *
          (n₁ * r * s * s' : ℕ) ^ (1 / 2 + ε : ℝ) := by
      exact sum_le_sum (fun v _ => hbound N a x η R S M Z K r n₁ n₂ n₂' s s'
        h h' b j cap positive c v hN ha hR hS hM hZ hf hf' hΔ hΔ' he)
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      have hDr : (K.D' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
      field_simp

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryKSectionGram

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wKSectionSlice_weighted_pair_eq
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {a : ℤ} {x η R S M Z : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hM : 0 < M) (hZ : 0 < Z)
    {K : WExtractedKey} {r n₁ n₂ n₂' s s' : ℕ} {h h' : ℤ} {b : ℕ}
    (hf : wKSectionFixedCanonical K r n₁ n₂ s)
    (hf' : wKSectionFixedCanonical K r n₁ n₂' s')
    (hΔ : 0 < K.2) (hΔ' : 0 < wKSectionDeltaPrime K)
    (he : K.2 * wKSectionDeltaPrime K = K.1.2.2.1 * K.1.2.2.2.2)
    (j cap : Fin 5 → ℕ) (positive : Bool) (c : Finset (ℕ × ℕ)) (β ζ : ℕ → ℝ) :
    let U := wCoprimeFiber x N S
      (wAnalyticPrefix (wAnalyticDyadicBlock
        (wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
          (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K) j positive) cap) c
    (∑ t ∈ wKSectionSlice U r n₁ n₂ s h,
      ∑ u ∈ wKSectionSlice U r n₁ n₂' s' h',
        if (wGCDTuple (wExtractedOriginal t.1)).k₁ =
            (wGCDTuple (wExtractedOriginal u.1)).k₁ then
          ((wCorrelationInnerWeight K β ζ t : ℂ) *
            star (wCorrelationInnerWeight K β ζ u : ℂ)) *
            (wExtractedArithmeticPhase a t.2 t.1 *
              star (wExtractedArithmeticPhase a u.2 u.1)) else 0) =
      ((ζ (wKSectionDeltaPrime K * s) * β (K.1.1 * n₂) : ℝ) : ℂ) *
        star ((ζ (wKSectionDeltaPrime K * s') * β (K.1.1 * n₂') : ℝ) : ℂ) *
        wKSectionPairSum N a x η R S M Z K r n₁ n₂ n₂' s s'
          h h' b j cap positive c := by
  dsimp only
  rw [sum_wKSectionSlice_pair hN hR hS hM hZ hf hf' hΔ hΔ' he j cap positive c]
  unfold wKSectionPairSum
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  let V := wAnalyticPrefix (wAnalyticDyadicBlock
    (wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
      (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K) j positive) cap
  have hV : V ⊆ wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
      (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K := by
    intro t ht
    exact (mem_filter.mp (mem_filter.mp ht).1).1
  have ht := (wKSectionTuple_mem_filtered_iff hN hR hS hM hZ hf hΔ hΔ' he
    j cap positive c).mpr (mem_inter.mp hk).1
  have hu := (wKSectionTuple_mem_filtered_iff hN hR hS hM hZ hf' hΔ hΔ' he
    j cap positive c).mpr (mem_inter.mp hk).2
  have hQ : ∀ q ∈ Ioc 0 ⌊R * S⌋₊, 0 < q := fun _ hq => (mem_Ioc.mp hq).1
  have htcan := wKSectionTuple_canonical_of_mem hN hQ hf.1 hf.2.1 hf.2.2.1
    hf.2.2.2.1 (hV (mem_filter.mp ht).1)
  have hucan := wKSectionTuple_canonical_of_mem hN hQ hf'.1 hf'.2.1 hf'.2.2.1
    hf'.2.2.2.1 (hV (mem_filter.mp hu).1)
  have hphase := wCoprimeFiber_arithmetic_correlation hN hQ hV ht hu
    (by rw [htcan, hucan]; rfl) rfl (by rw [htcan, hucan]; rfl)
  have hweight : wCorrelationInnerWeight K β ζ (wKSectionTuple K r n₁ n₂ s h k) =
      ζ (wKSectionDeltaPrime K * s) * β (K.1.1 * n₂) := by
    unfold wCorrelationInnerWeight
    rw [htcan]
    rfl
  have hweight' : wCorrelationInnerWeight K β ζ (wKSectionTuple K r n₁ n₂' s' h' k) =
      ζ (wKSectionDeltaPrime K * s') * β (K.1.1 * n₂') := by
    unfold wCorrelationInnerWeight
    rw [hucan]
    rfl
  rw [hweight, hweight']
  exact congrArg (fun z : ℂ =>
    ((ζ (wKSectionDeltaPrime K * s) * β (K.1.1 * n₂) : ℝ) : ℂ) *
      star ((ζ (wKSectionDeltaPrime K * s') * β (K.1.1 * n₂') : ℝ) : ℂ) * z) hphase

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryGramReindex

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

abbrev WGramLabel := (ℕ × ℕ) × (ℕ × ℕ × ℤ) × (ℕ × ℕ × ℤ)

def wGramLabel (t u : WExtractedTuple × ℤ) : WGramLabel :=
  ((t.1.1.2.1, (wGCDTuple (wExtractedOriginal t.1)).n₁),
    ((wGCDTuple (wExtractedOriginal t.1)).n₂, t.1.1.2.2, t.2),
    ((wGCDTuple (wExtractedOriginal u.1)).n₂, u.1.1.2.2, u.2))

def wGramPairs (V : Finset (WExtractedTuple × ℤ)) :
    Finset ((WExtractedTuple × ℤ) × (WExtractedTuple × ℤ)) :=
  (V ×ˢ V).filter (fun p => wCorrelationOuter p.1 = wCorrelationOuter p.2)

def wGramLabels (V : Finset (WExtractedTuple × ℤ)) : Finset WGramLabel :=
  (wGramPairs V).image (fun p => wGramLabel p.1 p.2)

def wGramPrefix (N : Finset ℕ) (a : ℤ) (x η R S M Z : ℝ)
    (K : WExtractedKey) (b : ℕ) (j cap : Fin 5 → ℕ) (positive : Bool) :
    Finset (WExtractedTuple × ℤ) :=
  wAnalyticPrefix (wAnalyticDyadicBlock
    (wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
      (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K) j positive) cap

theorem wGramPrefix_subset (N : Finset ℕ) (a : ℤ) (x η R S M Z : ℝ)
    (K : WExtractedKey) (b : ℕ) (j cap : Fin 5 → ℕ) (positive : Bool) :
    wGramPrefix N a x η R S M Z K b j cap positive ⊆
      wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
        (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K := by
  intro t ht
  exact (mem_filter.mp (mem_filter.mp ht).1).1

theorem sum_wGramPairs {A : Type*} [AddCommMonoid A]
    (V : Finset (WExtractedTuple × ℤ))
    (F : (WExtractedTuple × ℤ) → (WExtractedTuple × ℤ) → A) :
    (∑ o ∈ V.image wCorrelationOuter,
      ∑ t ∈ V.filter (fun t => wCorrelationOuter t = o),
        ∑ u ∈ V.filter (fun u => wCorrelationOuter u = o), F t u) =
      ∑ p ∈ wGramPairs V, F p.1 p.2 := by
  calc
    _ = ∑ t ∈ V,
        ∑ u ∈ V.filter (fun u => wCorrelationOuter u = wCorrelationOuter t),
          F t u := by
      symm
      calc
        _ = ∑ o ∈ V.image wCorrelationOuter,
            ∑ t ∈ V.filter (fun t => wCorrelationOuter t = o),
              ∑ u ∈ V.filter (fun u => wCorrelationOuter u = wCorrelationOuter t),
                F t u :=
          (sum_fiberwise_of_maps_to
            (fun t ht => mem_image.mpr ⟨t, ht, rfl⟩) _).symm
        _ = _ := by
          apply sum_congr rfl
          intro o _
          apply sum_congr rfl
          intro t ht
          rw [(mem_filter.mp ht).2]
    _ = _ := by
      simp only [wGramPairs, sum_filter, sum_product]
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro u _
      simp only [eq_comm (a := wCorrelationOuter u)]

theorem sum_wGramLabels {A : Type*} [AddCommMonoid A]
    (V : Finset (WExtractedTuple × ℤ))
    (F : (WExtractedTuple × ℤ) → (WExtractedTuple × ℤ) → A) :
    (∑ p ∈ wGramPairs V, F p.1 p.2) =
      ∑ L ∈ wGramLabels V,
        ∑ t ∈ wKSectionSlice V L.1.1 L.1.2 L.2.1.1 L.2.1.2.1 L.2.1.2.2,
          ∑ u ∈ wKSectionSlice V L.1.1 L.1.2 L.2.2.1 L.2.2.2.1 L.2.2.2.2,
            if (wGCDTuple (wExtractedOriginal t.1)).k₁ =
                (wGCDTuple (wExtractedOriginal u.1)).k₁ then F t u else 0 := by
  rw [show (∑ p ∈ wGramPairs V, F p.1 p.2) =
      ∑ L ∈ wGramLabels V,
        ∑ p ∈ (wGramPairs V).filter (fun p => wGramLabel p.1 p.2 = L),
          F p.1 p.2 from
    (sum_fiberwise_of_maps_to
      (fun p hp => mem_image.mpr ⟨p, hp, rfl⟩) _).symm]
  apply sum_congr rfl
  intro L _
  simp only [wGramPairs, filter_filter, sum_filter, sum_product, wKSectionSlice]
  apply sum_congr rfl
  intro t _
  by_cases ht : t.1.1.2.1 = L.1.1 ∧
      (wGCDTuple (wExtractedOriginal t.1)).n₁ = L.1.2 ∧
      (wGCDTuple (wExtractedOriginal t.1)).n₂ = L.2.1.1 ∧
      t.1.1.2.2 = L.2.1.2.1 ∧ t.2 = L.2.1.2.2
  · rw [ite_eq_left ht]
    apply sum_congr rfl
    intro u _
    simp only [wCorrelationOuter, wGramLabel, Prod.ext_iff]
    split_ifs <;> simp_all only [and_true, true_and, and_self] <;> tauto
  · rw [ite_eq_right ht]
    apply sum_eq_zero
    intro u _
    simp only [wCorrelationOuter, wGramLabel, Prod.ext_iff]
    split_ifs with hp
    · exact False.elim (ht ⟨hp.2.1.1, hp.2.1.2, hp.2.2.1.1,
        hp.2.2.1.2.1, hp.2.2.1.2.2⟩)
    · rfl

theorem wGramLabels_eligible
    {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {P : WOriginalTuple → Prop} {R S ξ : ℝ} {b : ℕ}
    {K : WExtractedKey} {V : Finset (WExtractedTuple × ℤ)}
    (hV : V ⊆ wExtractedKeyFiber H N Q a P R S ξ b K)
    {L : WGramLabel} (hL : L ∈ wGramLabels V) :
    wKSectionFixedCanonical K L.1.1 L.1.2 L.2.1.1 L.2.1.2.1 ∧
    wKSectionFixedCanonical K L.1.1 L.1.2 L.2.2.1 L.2.2.2.1 ∧
    0 < K.2 ∧ 0 < wKSectionDeltaPrime K ∧
    K.2 * wKSectionDeltaPrime K = K.1.2.2.1 * K.1.2.2.2.2 := by
  obtain ⟨⟨t, u⟩, hp, rfl⟩ := mem_image.mp hL
  obtain ⟨htu, ho⟩ := mem_filter.mp hp
  obtain ⟨ht, hu⟩ := mem_product.mp htu
  have htdata := wExtractedKeyFiber_kSection_arithmetic hN hQ (hV ht)
  have hudata := wExtractedKeyFiber_kSection_arithmetic hN hQ (hV hu)
  have hr := congrArg (fun o : ℕ × ℕ × ℕ => o.2.1) ho
  have hn := congrArg (fun o : ℕ × ℕ × ℕ => o.2.2) ho
  dsimp only [wCorrelationOuter] at hr hn
  refine ⟨htdata.1, ?_, htdata.2.2.2.2⟩
  change wKSectionFixedCanonical K t.1.1.2.1
    (wGCDTuple (wExtractedOriginal t.1)).n₁
    (wGCDTuple (wExtractedOriginal u.1)).n₂ u.1.1.2.2
  rw [hr, hn]
  exact hudata.1

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryGramAggregate

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def wGramWeight (K : WExtractedKey) (β ζ : ℕ → ℝ) (L : WGramLabel) : ℝ :=
  (ζ (wKSectionDeltaPrime K * L.2.1.2.1) * β (K.1.1 * L.2.1.1)) *
    (ζ (wKSectionDeltaPrime K * L.2.2.2.1) * β (K.1.1 * L.2.2.1))

def wGramModulus (L : WGramLabel) : ℕ :=
  L.1.2 * L.1.1 * L.2.1.2.1 * L.2.2.2.1

def wGramNumerator (K : WExtractedKey) (a : ℤ) (L : WGramLabel) : ℤ :=
  iv3CorrelationNumerator K.1.2.1 L.1.2 L.2.1.1 L.2.2.1
    L.2.1.2.1 L.2.2.2.1 a L.2.1.2.2 L.2.2.2.2

def wGramSpan (R S M Z : ℝ) (K : WExtractedKey)
    (j cap : Fin 5 → ℕ) (L : WGramLabel) : ℕ :=
  wKSectionGridUpper R S K j cap -
    max (wKSectionGridLower M Z K L.1.1 L.2.1.2.1 L.2.1.2.2 j)
      (wKSectionGridLower M Z K L.1.1 L.2.2.2.1 L.2.2.2.2 j) + 1

def wGramPairSum (N : Finset ℕ) (a : ℤ) (x η R S M Z : ℝ)
    (K : WExtractedKey) (b : ℕ) (j cap : Fin 5 → ℕ) (positive : Bool)
    (c : Finset (ℕ × ℕ)) (L : WGramLabel) : ℂ :=
  wKSectionPairSum N a x η R S M Z K L.1.1 L.1.2 L.2.1.1 L.2.2.1
    L.2.1.2.1 L.2.2.2.1 L.2.1.2.2 L.2.2.2.2 b j cap positive c

def wGramPairCount (N : Finset ℕ) (a : ℤ) (x η R S M Z : ℝ)
    (K : WExtractedKey) (b : ℕ) (j cap : Fin 5 → ℕ) (positive : Bool)
    (c : Finset (ℕ × ℕ)) (L : WGramLabel) : ℕ :=
  (wKSectionCarrier N a x η R S M Z K L.1.1 L.1.2 L.2.1.1
      L.2.1.2.1 L.2.1.2.2 b j cap positive c ∩
    wKSectionCarrier N a x η R S M Z K L.1.1 L.1.2 L.2.2.1
      L.2.2.2.1 L.2.2.2.2 b j cap positive c).card

theorem wGramPairSum_norm_le_count (N : Finset ℕ) (a : ℤ) (x η R S M Z : ℝ)
    (K : WExtractedKey) (b : ℕ) (j cap : Fin 5 → ℕ) (positive : Bool)
    (c : Finset (ℕ × ℕ)) (L : WGramLabel) :
    ‖wGramPairSum N a x η R S M Z K b j cap positive c L‖ ≤
      (wGramPairCount N a x η R S M Z K b j cap positive c L : ℝ) := by
  unfold wGramPairSum wKSectionPairSum wGramPairCount
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, norm_star, norm_wActualSmallRootFactor,
    norm_wActualReciprocalCorrelation, mul_one, sum_const, nsmul_eq_mul, le_refl]

theorem wGramPairCount_le_interval (N : Finset ℕ) (a : ℤ) (x η R S M Z : ℝ)
    (K : WExtractedKey) (b : ℕ) (j cap : Fin 5 → ℕ) (positive : Bool)
    (c : Finset (ℕ × ℕ)) (L : WGramLabel) :
    wGramPairCount N a x η R S M Z K b j cap positive c L ≤
      (Icc (max (wKSectionGridLower M Z K L.1.1 L.2.1.2.1 L.2.1.2.2 j)
          (wKSectionGridLower M Z K L.1.1 L.2.2.2.1 L.2.2.2.2 j))
        (wKSectionGridUpper R S K j cap)).card := by
  unfold wGramPairCount
  rw [wKSectionCarrier_inter]
  exact card_filter_le _ _

theorem wSeparatedCorrelationEnergy_eq_gram
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {a : ℤ} {x η R S M Z : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hM : 0 < M) (hZ : 0 < Z) (K : WExtractedKey) (b : ℕ)
    (j cap : Fin 5 → ℕ) (positive : Bool) (c : Finset (ℕ × ℕ)) (β ζ : ℕ → ℝ) :
    wSeparatedCorrelationEnergy x N S
      (wGramPrefix N a x η R S M Z K b j cap positive) c K β ζ a =
      ∑ L ∈ wGramLabels (wCoprimeFiber x N S
          (wGramPrefix N a x η R S M Z K b j cap positive) c),
        wGramWeight K β ζ L *
          (wGramPairSum N a x η R S M Z K b j cap positive c L).re := by
  let U := wGramPrefix N a x η R S M Z K b j cap positive
  let V := wCoprimeFiber x N S U c
  have hU := wGramPrefix_subset N a x η R S M Z K b j cap positive
  have hV : V ⊆ wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
      (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K :=
    fun _ ht => hU (mem_filter.mp ht).1
  have hQ : ∀ q ∈ Ioc 0 ⌊R * S⌋₊, 0 < q := fun _ hq => (mem_Ioc.mp hq).1
  let F : (WExtractedTuple × ℤ) → (WExtractedTuple × ℤ) → ℂ := fun t u =>
    ((wCorrelationInnerWeight K β ζ t : ℂ) *
      star (wCorrelationInnerWeight K β ζ u : ℂ)) *
      (wExtractedArithmeticPhase a t.2 t.1 *
        star (wExtractedArithmeticPhase a u.2 u.1))
  have henergy : wSeparatedCorrelationEnergy x N S U c K β ζ a =
      (∑ p ∈ wGramPairs V, F p.1 p.2).re := by
    rw [← sum_wGramPairs V F]
    unfold wSeparatedCorrelationEnergy
    rw [Complex.re_sum]
    apply sum_congr rfl
    intro o _
    congr 1
    apply sum_congr rfl
    intro t ht
    apply sum_congr rfl
    intro u hu
    obtain ⟨ht, hto⟩ := mem_filter.mp ht
    obtain ⟨hu, huo⟩ := mem_filter.mp hu
    have ho := hto.trans huo.symm
    have hk := congrArg Prod.fst ho
    have hr := congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) ho
    have hn := congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) ho
    dsimp only [F]
    rw [wCoprimeFiber_arithmetic_correlation hN hQ hU ht hu hk hr hn]
    ring
  rw [henergy, sum_wGramLabels V F, Complex.re_sum]
  apply sum_congr rfl
  intro L hL
  obtain ⟨hf, hf', hΔ, hΔ', he⟩ := wGramLabels_eligible hN hQ hV hL
  have hsection := wKSectionSlice_weighted_pair_eq (a := a) (x := x) (η := η)
    (b := b) (h := L.2.1.2.2) (h' := L.2.2.2.2) hN hR hS hM hZ
    hf hf' hΔ hΔ' he j cap positive c β ζ
  change (∑ t ∈ wKSectionSlice V L.1.1 L.1.2 L.2.1.1 L.2.1.2.1 L.2.1.2.2,
      ∑ u ∈ wKSectionSlice V L.1.1 L.1.2 L.2.2.1 L.2.2.2.1 L.2.2.2.2,
        if (wGCDTuple (wExtractedOriginal t.1)).k₁ =
            (wGCDTuple (wExtractedOriginal u.1)).k₁ then F t u else 0).re = _
  dsimp only [F, V, U, wGramPrefix]
  rw [hsection]
  simp only [wGramWeight, wGramPairSum, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryGramAggregateBound

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def wGramFouvryCost (ε C : ℝ) (a : ℤ) (R S M Z : ℝ) (K : WExtractedKey)
    (j cap : Fin 5 → ℕ) (L : WGramLabel) : ℝ :=
  C * (a.natAbs.divisors.card : ℝ) *
    ((K.D' : ℝ) + (wGramSpan R S M Z K j cap L : ℝ) / (wGramModulus L : ℝ)) *
    Real.sqrt ((wGramModulus L).gcd (wGramNumerator K a L).natAbs) *
    (wGramModulus L : ℝ) ^ (1 / 2 + ε : ℝ)

theorem wGramWeight_mul_re_le (K : WExtractedKey) (β ζ : ℕ → ℝ)
    (L : WGramLabel) (z : ℂ) :
    wGramWeight K β ζ L * z.re ≤ |wGramWeight K β ζ L| * ‖z‖ := by
  calc
    _ ≤ |wGramWeight K β ζ L * z.re| := le_abs_self _
    _ = |wGramWeight K β ζ L| * |z.re| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)

theorem wSeparatedCorrelationEnergy_fouvry {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (N : Finset ℕ) (a : ℤ) (x η R S M Z : ℝ) (K : WExtractedKey)
      (b : ℕ) (j cap : Fin 5 → ℕ) (positive : Bool)
      (c : Finset (ℕ × ℕ)) (β ζ : ℕ → ℝ),
      (∀ n ∈ N, 0 < n) → a ≠ 0 → 0 ≤ R → 0 ≤ S → 0 < M → 0 < Z →
      wSeparatedCorrelationEnergy x N S
        (wGramPrefix N a x η R S M Z K b j cap positive) c K β ζ a ≤
        (∑ L ∈ (wGramLabels (wCoprimeFiber x N S
            (wGramPrefix N a x η R S M Z K b j cap positive) c)).filter
              (fun L => wGramNumerator K a L = 0),
          |wGramWeight K β ζ L| *
            (wGramPairCount N a x η R S M Z K b j cap positive c L : ℝ)) +
        ∑ L ∈ (wGramLabels (wCoprimeFiber x N S
            (wGramPrefix N a x η R S M Z K b j cap positive) c)).filter
              (fun L => wGramNumerator K a L ≠ 0),
          |wGramWeight K β ζ L| * wGramFouvryCost ε C a R S M Z K j cap L := by
  obtain ⟨C, hC, hbound⟩ := wKSectionPairSum_fouvry hε
  refine ⟨C, hC, ?_⟩
  intro N a x η R S M Z K b j cap positive c β ζ hN ha hR hS hM hZ
  let U := wGramPrefix N a x η R S M Z K b j cap positive
  let V := wCoprimeFiber x N S U c
  let T := wGramLabels V
  have hV : V ⊆ wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
      (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K :=
    fun _ ht => wGramPrefix_subset N a x η R S M Z K b j cap positive
      (mem_filter.mp ht).1
  rw [wSeparatedCorrelationEnergy_eq_gram hN hR hS hM hZ K b j cap positive c β ζ]
  calc
    _ ≤ ∑ L ∈ T, if wGramNumerator K a L = 0 then
          |wGramWeight K β ζ L| *
            (wGramPairCount N a x η R S M Z K b j cap positive c L : ℝ)
        else |wGramWeight K β ζ L| * wGramFouvryCost ε C a R S M Z K j cap L := by
      apply sum_le_sum
      intro L hL
      apply (wGramWeight_mul_re_le K β ζ L _).trans
      by_cases hl : wGramNumerator K a L = 0
      · rw [ite_eq_left hl]
        exact mul_le_mul_of_nonneg_left
          (wGramPairSum_norm_le_count N a x η R S M Z K b j cap positive c L)
          (abs_nonneg _)
      · rw [ite_eq_right hl]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        obtain ⟨hf, hf', hΔ, hΔ', he⟩ :=
          wGramLabels_eligible hN (fun _ hq => (mem_Ioc.mp hq).1) hV hL
        exact hbound N a x η R S M Z K L.1.1 L.1.2 L.2.1.1 L.2.2.1
          L.2.1.2.1 L.2.2.2.1 L.2.1.2.2 L.2.2.2.2 b j cap positive c
          hN ha hR hS hM hZ hf hf' hΔ hΔ' he
    _ = _ := by rw [sum_ite]

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryResonanceDomain

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem iv3_resonance_difference_ne_zero_of_support
    {d d₁ n n₂ : ℕ} {T Y : ℝ} (hc : (d₁ * n).Coprime n₂)
    (hd : (d : ℝ) ≤ Y) (hN₂ : T ≤ (d * n₂ : ℕ)) (hYT : Y < T) :
    (d₁ : ℤ) * n - n₂ ≠ 0 := by
  intro he
  have he' : d₁ * n = n₂ := by exact_mod_cast sub_eq_zero.mp he
  have hn₂ : n₂ = 1 := by
    simpa only [he', Nat.coprime_self] using hc
  rw [hn₂, mul_one] at hN₂
  linarith

theorem wKSectionFixedSupport_resonance_difference_ne_zero
    {N : Finset ℕ} {a : ℤ} {x η R S T : ℝ}
    (hNT : ∀ m ∈ N, T ≤ (m : ℝ)) (hT : x ^ η < T)
    {K : WExtractedKey} {r n n₂ s : ℕ}
    (hf : wKSectionFixedCanonical K r n n₂ s)
    (hsup : wKSectionFixedSupport N a x η R S K r n n₂ s) :
    (K.1.2.1 : ℤ) * n - n₂ ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, _⟩ := hf
  obtain ⟨_, _, _, hn₂, _, _, _, _, _, hd, _⟩ := hsup
  exact iv3_resonance_difference_ne_zero_of_support hc hd (hNT _ hn₂) hT

theorem iv3_resonance_support_gap
    {x η ε T : ℝ} (hx : 1 < x) (hη : η < ε) (hT : x ^ ε ≤ T) :
    x ^ η < T :=
  (Real.rpow_lt_rpow_of_exponent_lt hx hη).trans_le hT

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryGramResonanceReindex

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

abbrev WGramResonanceBase := (ℕ × ℕ) × ℤ × ℕ × ℕ

def wGramResonanceBase (L : WGramLabel) : WGramResonanceBase :=
  (L.1, L.2.1.2.2, L.2.2.1, L.2.2.2.1)

def wGramResonanceTriple (L : WGramLabel) : ℕ × ℕ × ℤ :=
  (L.2.1.1, L.2.1.2.1, L.2.2.2.2)

def wGramResonanceJoin (v : WGramResonanceBase) (t : ℕ × ℕ × ℤ) : WGramLabel :=
  (v.1, (t.1, t.2.1, v.2.1), (v.2.2.1, v.2.2.2, t.2.2))

theorem wGramResonanceJoin_base_triple (L : WGramLabel) :
    wGramResonanceJoin (wGramResonanceBase L) (wGramResonanceTriple L) = L := rfl

def wGramZeroLabels (K : WExtractedKey) (a : ℤ)
    (V : Finset (WExtractedTuple × ℤ)) : Finset WGramLabel :=
  (wGramLabels V).filter (fun L => wGramNumerator K a L = 0)

def wGramResonanceBases (G : Finset WGramLabel) : Finset WGramResonanceBase :=
  G.image wGramResonanceBase

def wGramResonanceFiber (G : Finset WGramLabel) (v : WGramResonanceBase) :
    Finset (ℕ × ℕ × ℤ) :=
  (G.filter (fun L => wGramResonanceBase L = v)).image wGramResonanceTriple

theorem mem_wGramResonanceFiber {G : Finset WGramLabel}
    {v : WGramResonanceBase} {t : ℕ × ℕ × ℤ} :
    t ∈ wGramResonanceFiber G v ↔ wGramResonanceJoin v t ∈ G := by
  constructor
  · intro ht
    obtain ⟨L, hL, rfl⟩ := mem_image.mp ht
    obtain ⟨hL, hv⟩ := mem_filter.mp hL
    rw [← hv, wGramResonanceJoin_base_triple]
    exact hL
  · intro ht
    exact mem_image.mpr ⟨wGramResonanceJoin v t, mem_filter.mpr ⟨ht, rfl⟩, rfl⟩

theorem sum_wGramResonanceFiber {A : Type*} [AddCommMonoid A]
    (G : Finset WGramLabel) (F : WGramLabel → A) :
    ∑ L ∈ G, F L =
      ∑ v ∈ wGramResonanceBases G,
        ∑ t ∈ wGramResonanceFiber G v, F (wGramResonanceJoin v t) := by
  rw [show (∑ L ∈ G, F L) =
      ∑ v ∈ wGramResonanceBases G,
        ∑ L ∈ G.filter (fun L => wGramResonanceBase L = v), F L from
    (sum_fiberwise_of_maps_to
      (fun L hL => mem_image.mpr ⟨L, hL, rfl⟩) F).symm]
  apply sum_congr rfl
  intro v _
  rw [wGramResonanceFiber, sum_image]
  · apply sum_congr rfl
    intro L hL
    rw [← (mem_filter.mp hL).2, wGramResonanceJoin_base_triple]
  · intro L hL L' hL' he
    have hv := (mem_filter.mp hL).2.trans (mem_filter.mp hL').2.symm
    rw [← wGramResonanceJoin_base_triple L, ← wGramResonanceJoin_base_triple L',
      hv, he]

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryGramResonanceDomain

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wGramCoprimePrefix_subset
    (N : Finset ℕ) (a : ℤ) (x η R S M Z : ℝ)
    (K : WExtractedKey) (b : ℕ) (j cap : Fin 5 → ℕ) (positive : Bool)
    (c : Finset (ℕ × ℕ)) :
    wCoprimeFiber x N S (wGramPrefix N a x η R S M Z K b j cap positive) c ⊆
      wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
        (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K := by
  intro t ht
  exact wGramPrefix_subset N a x η R S M Z K b j cap positive
    (mem_filter.mp ht).1

private theorem wu1605_actual_support
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {a : ℤ} {x η R S M Z : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hM : 0 < M) (hZ : 0 < Z) {K : WExtractedKey} {b : ℕ}
    {t : WExtractedTuple × ℤ}
    (ht : t ∈ wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
      (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K) :
    wKSectionFixedSupport N a x η R S K t.1.1.2.1
      (wGCDTuple (wExtractedOriginal t.1)).n₁
      (wGCDTuple (wExtractedOriginal t.1)).n₂ t.1.1.2.2 ∧ t.2 ≠ 0 := by
  have hQ : ∀ q ∈ Ioc 0 ⌊R * S⌋₊, 0 < q := fun _ hq => (mem_Ioc.mp hq).1
  obtain ⟨hf, _, _, _, hΔ, hΔ', he⟩ := wExtractedKeyFiber_kSection_arithmetic hN hQ ht
  have hre := wExtractedKeyFiber_kSection_reconstruct hN hQ ht
  have ht' := ht
  rw [← hre] at ht'
  have hs := (wKSectionTuple_mem_key_iff hN hR hS hM hZ hf hΔ hΔ' he).mp ht'
  refine ⟨hs.1, ?_⟩
  have hp : 0 < 2 ^ b := by positivity
  have hh := hp.trans_le hs.2.1
  exact Int.natAbs_ne_zero.mp hh.ne'

theorem wGramLabels_fixedSupport
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {a : ℤ} {x η R S M Z : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hM : 0 < M) (hZ : 0 < Z) {K : WExtractedKey} {b : ℕ}
    {V : Finset (WExtractedTuple × ℤ)}
    (hV : V ⊆ wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
      (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K)
    {L : WGramLabel} (hL : L ∈ wGramLabels V) :
    wKSectionFixedSupport N a x η R S K L.1.1 L.1.2 L.2.1.1 L.2.1.2.1 ∧
    wKSectionFixedSupport N a x η R S K L.1.1 L.1.2 L.2.2.1 L.2.2.2.1 ∧
    L.2.1.2.2 ≠ 0 ∧ L.2.2.2.2 ≠ 0 := by
  obtain ⟨⟨t, u⟩, hp, rfl⟩ := mem_image.mp hL
  obtain ⟨htu, ho⟩ := mem_filter.mp hp
  obtain ⟨ht, hu⟩ := mem_product.mp htu
  have hs := wu1605_actual_support hN hR hS hM hZ (hV ht)
  have hs' := wu1605_actual_support hN hR hS hM hZ (hV hu)
  have hr := congrArg (fun o : ℕ × ℕ × ℕ => o.2.1) ho
  have hn := congrArg (fun o : ℕ × ℕ × ℕ => o.2.2) ho
  dsimp only [wCorrelationOuter] at hr hn
  refine ⟨hs.1, ?_, hs.2, hs'.2⟩
  change wKSectionFixedSupport N a x η R S K t.1.1.2.1
    (wGCDTuple (wExtractedOriginal t.1)).n₁
    (wGCDTuple (wExtractedOriginal u.1)).n₂ u.1.1.2.2
  rw [hr, hn]
  exact hs'.1

theorem wGramZeroLabels_resonance_data
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {a : ℤ} {x η R S M Z T : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hM : 0 < M) (hZ : 0 < Z)
    (hNT : ∀ n ∈ N, T ≤ (n : ℝ)) (hT : x ^ η < T)
    {K : WExtractedKey} {b : ℕ} {V : Finset (WExtractedTuple × ℤ)}
    (hV : V ⊆ wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
      (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K)
    {L : WGramLabel} (hL : L ∈ wGramZeroLabels K a V) :
    L.2.1.2.2 * L.2.2.1 * L.2.2.2.1 ≠ 0 ∧
    (K.1.2.1 : ℤ) * L.1.2 - L.2.2.1 ≠ 0 ∧
    0 < L.2.1.1 ∧ 0 < L.2.1.2.1 ∧
    (K.1.2.1 * L.1.2).Coprime L.2.1.1 ∧
    (K.1.2.1 : ℤ) * L.1.2 - L.2.1.1 ≠ 0 ∧
    wGramNumerator K a L = 0 := by
  obtain ⟨hL, hl⟩ := mem_filter.mp hL
  obtain ⟨hf, hf', _, _, _⟩ :=
    wGramLabels_eligible hN (fun _ hq => (mem_Ioc.mp hq).1) hV hL
  obtain ⟨hsup, hsup', hh, _⟩ := wGramLabels_fixedSupport hN hR hS hM hZ hV hL
  have hcoords {r n m s : ℕ} (h : wKSectionFixedCanonical K r n m s) :
      0 < m ∧ 0 < s ∧ (K.1.2.1 * n).Coprime m := by
    obtain ⟨_, _, _, _, _, _, hs, _, hm, _, _, _, _, _, hc, _⟩ := h
    exact ⟨hm, hs, hc⟩
  have hm' : (L.2.2.1 : ℤ) ≠ 0 := by exact_mod_cast (hcoords hf').1.ne'
  have hs' : (L.2.2.2.1 : ℤ) ≠ 0 := by exact_mod_cast (hcoords hf').2.1.ne'
  exact ⟨mul_ne_zero (mul_ne_zero hh hm') hs',
    wKSectionFixedSupport_resonance_difference_ne_zero hNT hT hf' hsup',
    (hcoords hf).1, (hcoords hf).2.1, (hcoords hf).2.2,
    wKSectionFixedSupport_resonance_difference_ne_zero hNT hT hf hsup, hl⟩

theorem wGramPairCount_le_dyadic
    (N : Finset ℕ) (a : ℤ) (x η R S M Z : ℝ) (K : WExtractedKey)
    (b : ℕ) (j cap : Fin 5 → ℕ) (positive : Bool)
    (c : Finset (ℕ × ℕ)) (L : WGramLabel) :
    wGramPairCount N a x η R S M Z K b j cap positive c L ≤ 2 ^ j 1 := by
  apply (wGramPairCount_le_interval N a x η R S M Z K b j cap positive c L).trans
  have hsub :
      Icc (max (wKSectionGridLower M Z K L.1.1 L.2.1.2.1 L.2.1.2.2 j)
          (wKSectionGridLower M Z K L.1.1 L.2.2.2.1 L.2.2.2.2 j))
        (wKSectionGridUpper R S K j cap) ⊆
      Icc (2 ^ j 1) (2 ^ (j 1 + 1) - 1) := by
    intro k hk
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hk
    apply mem_Icc.mpr
    constructor
    · exact (le_max_right _ _).trans ((le_max_left _ _).trans hlo)
    · exact hhi.trans ((min_le_right _ _).trans (min_le_right _ _))
  apply (card_le_card hsub).trans
  rw [Nat.card_Icc, pow_succ]
  have hp : 0 < 2 ^ j 1 := by positivity
  omega

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryGramResonanceCount

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def wGramResonanceProduct (v : WGramResonanceBase) : ℤ :=
  v.2.1 * v.2.2.1 * v.2.2.2

section Actual

variable {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
  {a : ℤ} (ha : a ≠ 0) {x η R S M Z T : ℝ}
  (hR : 0 ≤ R) (hS : 0 ≤ S) (hM : 0 < M) (hZ : 0 < Z)
  (hNT : ∀ n ∈ N, T ≤ (n : ℝ)) (hT : x ^ η < T)
  {K : WExtractedKey} {b : ℕ} {V : Finset (WExtractedTuple × ℤ)}
  (hV : V ⊆ wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
    (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K)

include hN ha hR hS hM hZ hNT hT hV

theorem wGramResonanceFiber_card_le_divisor_sum
    {v : WGramResonanceBase} (hv : v ∈ wGramResonanceBases (wGramZeroLabels K a V)) :
    (wGramResonanceFiber (wGramZeroLabels K a V) v).card ≤
      ∑ m ∈ (wGramResonanceProduct v).natAbs.divisors,
        fouvryTau 2 ((wGramResonanceProduct v) *
          ((K.1.2.1 : ℤ) * v.1.2 - m)).natAbs := by
  obtain ⟨L, hL, rfl⟩ := mem_image.mp hv
  have hd := wGramZeroLabels_resonance_data hN hR hS hM hZ hNT hT hV hL
  apply iv3_resonance_card_le_divisor_sum ha hd.1 hd.2.1
  intro t ht
  exact (wGramZeroLabels_resonance_data hN hR hS hM hZ hNT hT hV
    (mem_wGramResonanceFiber.mp ht)).2.2

end Actual

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryGramResonanceBound

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def wGramResonanceScale (K : WExtractedKey) (ε : ℝ) (v : WGramResonanceBase) : ℝ :=
  ((wGramResonanceProduct v).natAbs : ℝ) ^ (2 * ε) *
    ((K.1.2.1 * v.1.2 + (wGramResonanceProduct v).natAbs : ℕ) : ℝ) ^ ε

theorem wGramResonanceFiber_card_le_local_scales {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (N : Finset ℕ) (a : ℤ) (x η R S M Z T : ℝ) (K : WExtractedKey)
      (b : ℕ) (V : Finset (WExtractedTuple × ℤ)),
      (∀ n ∈ N, 0 < n) → a ≠ 0 → 0 ≤ R → 0 ≤ S → 0 < M → 0 < Z →
      (∀ n ∈ N, T ≤ (n : ℝ)) → x ^ η < T →
      V ⊆ wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
        (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K →
      ∀ v ∈ wGramResonanceBases (wGramZeroLabels K a V),
        ((wGramResonanceFiber (wGramZeroLabels K a V) v).card : ℝ) ≤
          C * wGramResonanceScale K ε v := by
  obtain ⟨C, hC, hbound⟩ := iv3_resonance_divisor_sum_le_local_scales hε
  refine ⟨C, hC, ?_⟩
  intro N a x η R S M Z T K b V hN ha hR hS hM hZ hNT hT hV v hv
  have hc : ((wGramResonanceFiber (wGramZeroLabels K a V) v).card : ℝ) ≤
      ∑ m ∈ (wGramResonanceProduct v).natAbs.divisors,
        (fouvryTau 2 ((wGramResonanceProduct v) *
          ((K.1.2.1 : ℤ) * v.1.2 - m)).natAbs : ℝ) := by
    exact_mod_cast wGramResonanceFiber_card_le_divisor_sum
      hN ha hR hS hM hZ hNT hT hV hv
  apply hc.trans
  simpa only [wGramResonanceScale, mul_assoc] using
    hbound K.1.2.1 v.1.2 (wGramResonanceProduct v)
      ((wGramResonanceProduct v).natAbs : ℝ)
      ((K.1.2.1 * v.1.2 + (wGramResonanceProduct v).natAbs : ℕ) : ℝ)
      (by positivity) (by positivity) le_rfl le_rfl

theorem wGramWeight_abs_le_of_support
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {a : ℤ} {x η R S M Z : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hM : 0 < M) (hZ : 0 < Z) {K : WExtractedKey} {b : ℕ}
    {V : Finset (WExtractedTuple × ℤ)}
    (hV : V ⊆ wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
      (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K)
    (β ζ : ℕ → ℝ) {Bβ Bζ : ℝ} (hBβ : 0 ≤ Bβ) (hBζ : 0 ≤ Bζ)
    (hβ : ∀ n ∈ N, |β n| ≤ Bβ) (hζ : ∀ s ∈ Ioc 0 ⌊S⌋₊, |ζ s| ≤ Bζ)
    {L : WGramLabel} (hL : L ∈ wGramLabels V) :
    |wGramWeight K β ζ L| ≤ (Bβ * Bζ) ^ 2 := by
  obtain ⟨hf, hf', _, hΔ', _⟩ :=
    wGramLabels_eligible hN (fun _ hq => (mem_Ioc.mp hq).1) hV hL
  obtain ⟨hsup, hsup', _, _⟩ := wGramLabels_fixedSupport hN hR hS hM hZ hV hL
  have hb := hβ _ hsup.2.2.2.1
  have hb' := hβ _ hsup'.2.2.2.1
  have hz := hζ _ (mem_Ioc.mpr
    ⟨Nat.mul_pos hΔ' hf.2.2.2.2.2.2.1, hsup.2.1⟩)
  have hz' := hζ _ (mem_Ioc.mpr
    ⟨Nat.mul_pos hΔ' hf'.2.2.2.2.2.2.1, hsup'.2.1⟩)
  rw [wGramWeight, abs_mul, abs_mul, abs_mul]
  calc
    _ ≤ (Bζ * Bβ) * (Bζ * Bβ) :=
      mul_le_mul (mul_le_mul hz hb (abs_nonneg _) hBζ)
        (mul_le_mul hz' hb' (abs_nonneg _) hBζ)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hBζ hBβ)
    _ = _ := by ring

theorem wGramZeroLabels_sum_le_local_scales {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (N : Finset ℕ) (a : ℤ) (x η R S M Z T : ℝ) (K : WExtractedKey)
      (b : ℕ) (j cap : Fin 5 → ℕ) (positive : Bool) (c : Finset (ℕ × ℕ))
      (V : Finset (WExtractedTuple × ℤ)) (β ζ : ℕ → ℝ) (Bβ Bζ : ℝ),
      (∀ n ∈ N, 0 < n) → a ≠ 0 → 0 ≤ R → 0 ≤ S → 0 < M → 0 < Z →
      (∀ n ∈ N, T ≤ (n : ℝ)) → x ^ η < T →
      V ⊆ wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
        (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K →
      0 ≤ Bβ → 0 ≤ Bζ →
      (∀ n ∈ N, |β n| ≤ Bβ) → (∀ s ∈ Ioc 0 ⌊S⌋₊, |ζ s| ≤ Bζ) →
      (∑ L ∈ wGramZeroLabels K a V,
        |wGramWeight K β ζ L| *
          (wGramPairCount N a x η R S M Z K b j cap positive c L : ℝ)) ≤
        (Bβ * Bζ) ^ 2 * (2 ^ j 1 : ℕ) * C *
          ∑ v ∈ wGramResonanceBases (wGramZeroLabels K a V),
            wGramResonanceScale K ε v := by
  obtain ⟨C, hC, hcount⟩ := wGramResonanceFiber_card_le_local_scales hε
  refine ⟨C, hC, ?_⟩
  intro N a x η R S M Z T K b j cap positive c V β ζ Bβ Bζ
    hN ha hR hS hM hZ hNT hT hV hBβ hBζ hβ hζ
  rw [sum_wGramResonanceFiber, mul_sum]
  apply sum_le_sum
  intro v hv
  let E : ℝ := (Bβ * Bζ) ^ 2 * (2 ^ j 1 : ℕ)
  have hE : 0 ≤ E := mul_nonneg (sq_nonneg _) (by positivity)
  have hc := hcount N a x η R S M Z T K b V hN ha hR hS hM hZ hNT hT hV v hv
  calc
    _ ≤ ∑ _t ∈ wGramResonanceFiber (wGramZeroLabels K a V) v, E := by
      apply sum_le_sum
      intro t ht
      have hL := mem_wGramResonanceFiber.mp ht
      have hw := wGramWeight_abs_le_of_support hN hR hS hM hZ hV β ζ
        hBβ hBζ hβ hζ (mem_filter.mp hL).1
      have hk : (wGramPairCount N a x η R S M Z K b j cap positive c
          (wGramResonanceJoin v t) : ℝ) ≤ (2 ^ j 1 : ℕ) := by
        exact_mod_cast wGramPairCount_le_dyadic N a x η R S M Z K b j cap positive c
          (wGramResonanceJoin v t)
      exact mul_le_mul hw hk (by positivity) (sq_nonneg _)
    _ = E * (wGramResonanceFiber (wGramZeroLabels K a V) v).card := by
      simp only [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ E * (C * wGramResonanceScale K ε v) := mul_le_mul_of_nonneg_left hc hE
    _ = _ := by dsimp only [E]; ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySecondaryResonance

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def iv3SecondaryNumerator (d₁ n₂ n₂' : ℕ) (a h : ℤ) : ℤ :=
  a * d₁ * h * ((n₂' : ℤ) - n₂)

theorem iv3CorrelationNumerator_secondary
    {d₁ n n₂ n₂' s s' : ℕ} {a h h' : ℤ}
    (hsec : h' * s = h * s') :
    iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h' =
      (n * s' : ℕ) * iv3SecondaryNumerator d₁ n₂ n₂' a h := by
  unfold iv3CorrelationNumerator iv3SecondaryNumerator
  push_cast
  calc
    _ = a * ((h * s') * n₂' * ((d₁ : ℤ) * n - n₂) -
        (h' * s) * n₂ * ((d₁ : ℤ) * n - n₂')) := by ring
    _ = _ := by rw [hsec]; ring

theorem iv3SecondaryNumerator_ne_zero
    {d₁ n n₂ n₂' s s' : ℕ} {a h h' : ℤ}
    (hsec : h' * s = h * s')
    (hl : iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h' ≠ 0) :
    iv3SecondaryNumerator d₁ n₂ n₂' a h ≠ 0 := by
  rw [iv3CorrelationNumerator_secondary hsec] at hl
  exact (mul_ne_zero_iff.mp hl).2

theorem iv3_secondary_gcd
    {d₁ n n₂ n₂' r s s' : ℕ} {a h h' : ℤ}
    (hsec : h' * s = h * s') :
    (n * r * s * s').gcd
        (iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h').natAbs =
      (n * s') * (r * s).gcd (iv3SecondaryNumerator d₁ n₂ n₂' a h).natAbs := by
  rw [iv3CorrelationNumerator_secondary hsec, Int.natAbs_mul, Int.natAbs_natCast,
    show n * r * s * s' = (n * s') * (r * s) by ring, Nat.gcd_mul_left]

def wGramSecondaryResonant (L : WGramLabel) : Prop :=
  L.2.2.2.2 * L.2.1.2.1 = L.2.1.2.2 * L.2.2.2.1

theorem sum_wGram_nonzero_split_secondary
    (G : Finset WGramLabel) (K : WExtractedKey) (a : ℤ) (F : WGramLabel → ℝ) :
    (∑ L ∈ G.filter (fun L => wGramNumerator K a L ≠ 0), F L) =
      (∑ L ∈ G.filter (fun L =>
        wGramNumerator K a L ≠ 0 ∧ wGramSecondaryResonant L), F L) +
      ∑ L ∈ G.filter (fun L =>
        wGramNumerator K a L ≠ 0 ∧ ¬ wGramSecondaryResonant L), F L := by
  simpa only [filter_filter] using
    (sum_filter_add_sum_filter_not
      (G.filter (fun L => wGramNumerator K a L ≠ 0)) wGramSecondaryResonant F).symm

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySecondaryGcdMean

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem gcd_mul_le_gcd_mul_gcd {A : ℕ} (hA : 0 < A) (r s : ℕ) :
    (r * s).gcd A ≤ s.gcd A * r.gcd A := by
  apply Nat.le_of_dvd
    (Nat.mul_pos (Nat.gcd_pos_of_pos_right s hA) (Nat.gcd_pos_of_pos_right r hA))
  simpa only [gcd_eq_nat_gcd, Nat.gcd_comm, Nat.mul_comm] using
    gcd_mul_dvd_mul_gcd A r s

theorem sum_gcd_multiples_le {A : ℕ} (hA : A ≠ 0) (s B : ℕ) :
    (∑ r ∈ Ioc 0 B, (r * s).gcd A) ≤
      B * (s.gcd A * A.divisors.card) := by
  calc
    _ ≤ ∑ r ∈ Ioc 0 B, s.gcd A * r.gcd A :=
      sum_le_sum (fun r _ => gcd_mul_le_gcd_mul_gcd (Nat.pos_of_ne_zero hA) r s)
    _ = s.gcd A * ∑ r ∈ Ioc 0 B, r.gcd A := (mul_sum _ _ _).symm
    _ ≤ s.gcd A * (B * A.divisors.card) := by
      apply Nat.mul_le_mul_left
      simpa only [Nat.gcd_comm] using sum_gcd_le hA B
    _ = _ := by ring

theorem iv3_secondary_gcd_sum_refined
    {d₁ n n₂ n₂' s s' : ℕ} {a h h' : ℤ}
    (hsec : h' * s = h * s')
    (hl : iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h' ≠ 0) (B : ℕ) :
    (∑ r ∈ Ioc 0 B, (n * r * s * s').gcd
      (iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h').natAbs) ≤
      B * (n * s' *
        (s.gcd (iv3SecondaryNumerator d₁ n₂ n₂' a h).natAbs *
          (iv3SecondaryNumerator d₁ n₂ n₂' a h).natAbs.divisors.card)) := by
  simp_rw [iv3_secondary_gcd hsec]
  rw [← mul_sum]
  calc
    _ ≤ (n * s') * (B *
        (s.gcd (iv3SecondaryNumerator d₁ n₂ n₂' a h).natAbs *
          (iv3SecondaryNumerator d₁ n₂ n₂' a h).natAbs.divisors.card)) :=
      Nat.mul_le_mul_left _ (sum_gcd_multiples_le
        (Int.natAbs_ne_zero.mpr (iv3SecondaryNumerator_ne_zero hsec hl)) s B)
    _ = _ := by ring

theorem iv3_secondary_sqrt_gcd_sum_refined
    {d₁ n n₂ n₂' s s' : ℕ} {a h h' : ℤ}
    (hsec : h' * s = h * s')
    (hl : iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h' ≠ 0) (B : ℕ) :
    (∑ r ∈ Ioc 0 B, Real.sqrt ((n * r * s * s').gcd
      (iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h').natAbs : ℝ)) ≤
      B * Real.sqrt ((n * s' *
        (s.gcd (iv3SecondaryNumerator d₁ n₂ n₂' a h).natAbs *
          (iv3SecondaryNumerator d₁ n₂ n₂' a h).natAbs.divisors.card) : ℕ) : ℝ) := by
  let E := n * s' *
    (s.gcd (iv3SecondaryNumerator d₁ n₂ n₂' a h).natAbs *
      (iv3SecondaryNumerator d₁ n₂ n₂' a h).natAbs.divisors.card)
  have hm : (∑ r ∈ Ioc 0 B, ((n * r * s * s').gcd
      (iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h').natAbs : ℝ)) ≤
      (B : ℝ) * E := by
    exact_mod_cast iv3_secondary_gcd_sum_refined hsec hl B
  calc
    _ ≤ Real.sqrt (B : ℝ) * Real.sqrt
        (∑ r ∈ Ioc 0 B, ((n * r * s * s').gcd
          (iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h').natAbs : ℝ)) := by
      simpa using Real.sum_sqrt_mul_sqrt_le (f := fun _ : ℕ => (1 : ℝ))
        (g := fun r => ((n * r * s * s').gcd
          (iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h').natAbs : ℝ))
        (Ioc 0 B) (fun _ => by positivity) (fun _ => by positivity)
    _ ≤ Real.sqrt (B : ℝ) * Real.sqrt ((B : ℝ) * E) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg B),
        show (B : ℝ) * ((B : ℝ) * E) = (B : ℝ) ^ 2 * E by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg B)]

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryGramResonanceEnergy

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem wu1616_beta_positive
    {N : Finset ℕ} {x εSupport T : ℝ} (hx : 1 < x)
    (hSupport : x ^ εSupport ≤ T) (hNT : ∀ n ∈ N, T ≤ (n : ℝ)) :
    ∀ n ∈ N, 0 < n := by
  intro n hn
  have hp := Real.rpow_pos_of_pos (lt_trans zero_lt_one hx) εSupport
  have hnreal := hp.trans_le (hSupport.trans (hNT n hn))
  exact_mod_cast hnreal

theorem wSeparatedCorrelationEnergy_resonance_local
    {ε κ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ Czero Cnonzero : ℝ, 0 < Czero ∧ 0 < Cnonzero ∧
    ∀ (N : Finset ℕ) (a : ℤ) (x η R S M Z T εSupport : ℝ) (K : WExtractedKey)
      (b : ℕ) (j cap : Fin 5 → ℕ) (positive : Bool)
      (c : Finset (ℕ × ℕ)) (β ζ : ℕ → ℝ) (Bβ Bζ : ℝ),
      a ≠ 0 → 0 ≤ R → 0 ≤ S → 0 < M → 0 < Z →
      (∀ n ∈ N, T ≤ (n : ℝ)) → 1 < x → η < εSupport → x ^ εSupport ≤ T →
      0 ≤ Bβ → 0 ≤ Bζ →
      (∀ n ∈ N, |β n| ≤ Bβ) → (∀ s ∈ Ioc 0 ⌊S⌋₊, |ζ s| ≤ Bζ) →
      wSeparatedCorrelationEnergy x N S
        (wGramPrefix N a x η R S M Z K b j cap positive) c K β ζ a ≤
        (Bβ * Bζ) ^ 2 * (2 ^ j 1 : ℕ) * Czero *
          (∑ v ∈ wGramResonanceBases (wGramZeroLabels K a (wCoprimeFiber x N S
              (wGramPrefix N a x η R S M Z K b j cap positive) c)),
            wGramResonanceScale K ε v) +
        ∑ L ∈ (wGramLabels (wCoprimeFiber x N S
            (wGramPrefix N a x η R S M Z K b j cap positive) c)).filter
              (fun L => wGramNumerator K a L ≠ 0),
          |wGramWeight K β ζ L| *
            wGramFouvryCost κ Cnonzero a R S M Z K j cap L := by
  obtain ⟨Czero, hCzero, hzero⟩ := wGramZeroLabels_sum_le_local_scales hε
  obtain ⟨Cnonzero, hCnonzero, henergy⟩ := wSeparatedCorrelationEnergy_fouvry hκ
  refine ⟨Czero, Cnonzero, hCzero, hCnonzero, ?_⟩
  intro N a x η R S M Z T εSupport K b j cap positive c β ζ Bβ Bζ
    ha hR hS hM hZ hNT hx hη hSupport hBβ hBζ hβ hζ
  have hN := wu1616_beta_positive hx hSupport hNT
  have hT := iv3_resonance_support_gap hx hη hSupport
  have hz := hzero N a x η R S M Z T K b j cap positive c
    (wCoprimeFiber x N S (wGramPrefix N a x η R S M Z K b j cap positive) c)
    β ζ Bβ Bζ hN ha hR hS hM hZ hNT hT
    (wGramCoprimePrefix_subset N a x η R S M Z K b j cap positive c)
    hBβ hBζ hβ hζ
  exact (henergy N a x η R S M Z K b j cap positive c β ζ hN ha hR hS hM hZ).trans
    (add_le_add hz le_rfl)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryGramResonanceScaleBox

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def wGramResonanceScaleInterval (i : ℕ) : Finset ℕ :=
  Ico (2 ^ i) (2 ^ (i + 1))

theorem wGramResonanceScaleInterval_card (i : ℕ) :
    (wGramResonanceScaleInterval i).card = 2 ^ i := by
  simp only [wGramResonanceScaleInterval, Nat.card_Ico, pow_succ]
  omega

def wGramResonanceScaleFrequencies (i : ℕ) (positive : Bool) : Finset ℤ :=
  (wGramResonanceScaleInterval i).image
    (fun n : ℕ => if positive then (n : ℤ) else -(n : ℤ))

theorem wGramResonanceScaleFrequencies_card_le (i : ℕ) (positive : Bool) :
    (wGramResonanceScaleFrequencies i positive).card ≤ 2 ^ i := by
  exact (card_image_le).trans_eq (wGramResonanceScaleInterval_card i)

def wGramResonanceScaleBox (K : WExtractedKey) (F : ℕ)
    (j : Fin 5 → ℕ) (positive : Bool) : Finset WGramResonanceBase :=
  (wGramResonanceScaleInterval (j 3) ×ˢ wGramResonanceScaleInterval (j 2)) ×ˢ
    (wGramResonanceScaleFrequencies (j 0) positive ×ˢ
      (Ioc 0 (F / K.1.1) ×ˢ wGramResonanceScaleInterval (j 4)))

def wGramResonanceScaleBoxCard (K : WExtractedKey) (F : ℕ)
    (j : Fin 5 → ℕ) : ℕ :=
  2 ^ j 3 * 2 ^ j 2 * 2 ^ j 0 * (F / K.1.1) * 2 ^ j 4

theorem wGramResonanceScaleBox_card_le (K : WExtractedKey) (F : ℕ)
    (j : Fin 5 → ℕ) (positive : Bool) :
    (wGramResonanceScaleBox K F j positive).card ≤
      wGramResonanceScaleBoxCard K F j := by
  simp only [wGramResonanceScaleBox, card_product,
    wGramResonanceScaleInterval_card, Nat.card_Ioc, Nat.sub_zero]
  have hf := wGramResonanceScaleFrequencies_card_le (j 0) positive
  dsimp only [wGramResonanceScaleBoxCard]
  calc
    _ ≤ 2 ^ j 3 * 2 ^ j 2 * (2 ^ j 0 * (F / K.1.1 * 2 ^ j 4)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hf)
    _ = _ := by ring

private theorem wu1617_prefix_coordinate_mem
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {a : ℤ} {x η R S M Z : ℝ} {K : WExtractedKey} {b : ℕ}
    {j cap : Fin 5 → ℕ} {positive : Bool} {c : Finset (ℕ × ℕ)}
    {t : WExtractedTuple × ℤ}
    (ht : t ∈ wCoprimeFiber x N S
      (wGramPrefix N a x η R S M Z K b j cap positive) c) (i : Fin 5) :
    wAnalyticCoordinates t i ∈ wGramResonanceScaleInterval (j i) := by
  have hb := (mem_filter.mp (mem_filter.mp ht).1).1
  have he := congrFun (mem_filter.mp hb).2.1 i
  have hp := wAnalyticCoordinates_pos hN (fun _ hq => (mem_Ioc.mp hq).1)
    (mem_filter.mp hb).1 i
  exact mem_Ico.mpr ((Nat.log_eq_iff (Or.inr ⟨by decide, hp.ne'⟩)).mp he)

private theorem wu1617_prefix_frequency_mem
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {a : ℤ} {x η R S M Z : ℝ} {K : WExtractedKey} {b : ℕ}
    {j cap : Fin 5 → ℕ} {positive : Bool} {c : Finset (ℕ × ℕ)}
    {t : WExtractedTuple × ℤ}
    (ht : t ∈ wCoprimeFiber x N S
      (wGramPrefix N a x η R S M Z K b j cap positive) c) :
    t.2 ∈ wGramResonanceScaleFrequencies (j 0) positive := by
  have hn : t.2.natAbs ∈ wGramResonanceScaleInterval (j 0) :=
    wu1617_prefix_coordinate_mem hN ht 0
  have hs := (mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).2.2
  apply mem_image.mpr
  refine ⟨t.2.natAbs, hn, ?_⟩
  cases positive
  · have hh : t.2 ≤ 0 := by simpa using hs
    simp only [Bool.false_eq_true, ↓reduceIte, Int.natCast_natAbs,
      abs_of_nonpos hh, neg_neg]
  · have hh : 0 < t.2 := by simpa using hs
    simp only [↓reduceIte, Int.natCast_natAbs, abs_of_pos hh]

theorem wGramLabels_second_beta_le_upper
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {F : ℕ} (hNF : ∀ n ∈ N, n ≤ F)
    {a : ℤ} {x η R S M Z : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hM : 0 < M) (hZ : 0 < Z) {K : WExtractedKey} {b : ℕ}
    {V : Finset (WExtractedTuple × ℤ)}
    (hV : V ⊆ wExtractedKeyFiber (wFloorCutoff M Z) N (Ioc 0 ⌊R * S⌋₊) a
      (c2FiveSmallMask x η) R S (highOmegaCutoff x) b K)
    {L : WGramLabel} (hL : L ∈ wGramLabels V) :
    0 < K.1.1 ∧ L.2.2.1 ∈ Ioc 0 (F / K.1.1) := by
  have hf := (wGramLabels_eligible hN (fun _ hq => (mem_Ioc.mp hq).1) hV hL).2.1
  have hs := (wGramLabels_fixedSupport hN hR hS hM hZ hV hL).2.1
  refine ⟨hf.1, mem_Ioc.mpr ⟨hf.2.2.2.2.2.2.2.2.1, ?_⟩⟩
  apply (Nat.le_div_iff_mul_le hf.1).mpr
  simpa only [mul_comm] using hNF _ hs.2.2.2.1

theorem wGramResonanceBases_subset_scaleBox
    {N : Finset ℕ} (hN : ∀ n ∈ N, 0 < n)
    {F : ℕ} (hNF : ∀ n ∈ N, n ≤ F)
    {a : ℤ} {x η R S M Z : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hM : 0 < M) (hZ : 0 < Z) (K : WExtractedKey) (b : ℕ)
    (j cap : Fin 5 → ℕ) (positive : Bool) (c : Finset (ℕ × ℕ)) :
    wGramResonanceBases (wGramZeroLabels K a (wCoprimeFiber x N S
      (wGramPrefix N a x η R S M Z K b j cap positive) c)) ⊆
        wGramResonanceScaleBox K F j positive := by
  intro v hv
  obtain ⟨L, hL, rfl⟩ := mem_image.mp hv
  have hlabel := (mem_filter.mp hL).1
  have hn := (wGramLabels_second_beta_le_upper hN hNF hR hS hM hZ
    (wGramCoprimePrefix_subset N a x η R S M Z K b j cap positive c) hlabel).2
  obtain ⟨⟨t, u⟩, hp, rfl⟩ := mem_image.mp hlabel
  obtain ⟨ht, hu⟩ := mem_product.mp (mem_filter.mp hp).1
  exact mem_product.mpr
    ⟨mem_product.mpr ⟨wu1617_prefix_coordinate_mem hN ht 3, wu1617_prefix_coordinate_mem hN ht 2⟩,
      mem_product.mpr ⟨wu1617_prefix_frequency_mem hN ht,
        mem_product.mpr ⟨hn, wu1617_prefix_coordinate_mem hN hu 4⟩⟩⟩

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryMainJointNormalization

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def mainJointNumerator (a U V : ℤ) (s t : ℕ) : ℤ :=
  a * (U * t - V * s)

theorem mainJointNumerator_scale (a U V : ℤ) (g u v : ℕ) :
    mainJointNumerator a U V (g * u) (g * v) =
      (g : ℤ) * mainJointNumerator a U V u v := by
  simp only [mainJointNumerator, Nat.cast_mul]
  ring

theorem mainJointNumerator_natAbs_le (a U V : ℤ) {s t S : ℕ}
    (hs : s ≤ S) (ht : t ≤ S) :
    (mainJointNumerator a U V s t).natAbs ≤
      a.natAbs * (U.natAbs + V.natAbs) * S := by
  rw [mainJointNumerator, Int.natAbs_mul]
  calc
    _ ≤ a.natAbs * ((U * (t : ℤ)).natAbs + (V * (s : ℤ)).natAbs) :=
      Nat.mul_le_mul_left _ (Int.natAbs_sub_le _ _)
    _ = a.natAbs * (U.natAbs * t + V.natAbs * s) := by
      simp only [Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ a.natAbs * (U.natAbs * S + V.natAbs * S) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ ht)
        (Nat.mul_le_mul_left _ hs))
    _ = _ := by ring

theorem mainJoint_gcd_primitive_left (a U V : ℤ) {u v : ℕ}
    (huv : u.Coprime v) :
    u.gcd (mainJointNumerator a U V u v).natAbs = u.gcd (a * U).natAbs := by
  have h := Int.gcd_sub_mul_right_right (u : ℤ) (a * U * v) (a * V)
  have he : a * U * (v : ℤ) - a * V * u = mainJointNumerator a U V u v := by
    unfold mainJointNumerator
    ring
  rw [he] at h
  simp only [Int.gcd, Int.natAbs_natCast, Int.natAbs_mul] at h
  rw [h]
  simpa only [Int.natAbs_mul] using huv.symm.gcd_mul_right_cancel_right (a * U).natAbs

theorem mainJoint_gcd_primitive_right (a U V : ℤ) {u v : ℕ}
    (huv : u.Coprime v) :
    v.gcd (mainJointNumerator a U V u v).natAbs = v.gcd (a * V).natAbs := by
  have he : mainJointNumerator a V U v u = -mainJointNumerator a U V u v := by
    unfold mainJointNumerator
    ring
  have h := mainJoint_gcd_primitive_left a V U huv.symm
  simpa only [he, Int.natAbs_neg] using h

theorem mainJoint_gcd_normalized (a U V : ℤ) {g u v : ℕ}
    (huv : u.Coprime v) (hD : mainJointNumerator a U V u v ≠ 0) :
    ((g * u) * (g * v)).gcd
        (mainJointNumerator a U V (g * u) (g * v)).natAbs ≤
      g * g.gcd (mainJointNumerator a U V u v).natAbs *
        u.gcd (a * U).natAbs * v.gcd (a * V).natAbs := by
  have hpos := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hD)
  rw [mainJointNumerator_scale, Int.natAbs_mul, Int.natAbs_natCast,
    show g * u * (g * v) = g * (g * (u * v)) by ring, Nat.gcd_mul_left]
  calc
    _ ≤ g * ((u * v).gcd (mainJointNumerator a U V u v).natAbs *
        g.gcd (mainJointNumerator a U V u v).natAbs) :=
      Nat.mul_le_mul_left _ (gcd_mul_le_gcd_mul_gcd hpos g (u * v))
    _ ≤ g * ((v.gcd (mainJointNumerator a U V u v).natAbs *
        u.gcd (mainJointNumerator a U V u v).natAbs) *
        g.gcd (mainJointNumerator a U V u v).natAbs) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (gcd_mul_le_gcd_mul_gcd hpos u v))
    _ = _ := by
      rw [mainJoint_gcd_primitive_left a U V huv, mainJoint_gcd_primitive_right a U V huv]
      ring

theorem mainJoint_radial_mean (a U V : ℤ) {u v G L : ℕ} {T : ℝ}
    (huv : u.Coprime v) (hD : mainJointNumerator a U V u v ≠ 0)
    (hDle : (mainJointNumerator a U V u v).natAbs ≤ L)
    (hscale : ∀ g ∈ Ioc 0 G, (mainJointNumerator a U V (g * u) (g * v)).natAbs ≤ L)
    (hT : 0 ≤ T)
    (henv : ∀ n : ℕ, 0 < n → n ≤ L → (fouvryTau 2 n : ℝ) ≤ T) :
    (∑ g ∈ Ioc 0 G,
      (((g * u) * (g * v)).gcd
        (mainJointNumerator a U V (g * u) (g * v)).natAbs : ℝ) *
      fouvryTau 2 (mainJointNumerator a U V (g * u) (g * v)).natAbs) ≤
      (G : ℝ) ^ 2 * T ^ 2 * (u.gcd (a * U).natAbs : ℝ) *
        v.gcd (a * V).natAbs := by
  let D := (mainJointNumerator a U V u v).natAbs
  have hDpos : 0 < D := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hD)
  have hsum : (∑ g ∈ Ioc 0 G, (g.gcd D : ℝ)) ≤ (G : ℝ) * T := by
    calc
      _ ≤ (G : ℝ) * fouvryTau 2 D := by
        exact_mod_cast (show (∑ g ∈ Ioc 0 G, g.gcd D) ≤ G * fouvryTau 2 D by
          simpa only [Nat.gcd_comm, fouvryTau_two] using sum_gcd_le hDpos.ne' G)
      _ ≤ _ := mul_le_mul_of_nonneg_left (henv D hDpos hDle) (by positivity)
  calc
    _ ≤ ∑ g ∈ Ioc 0 G, (G : ℝ) * (g.gcd D : ℝ) *
        (u.gcd (a * U).natAbs : ℝ) * v.gcd (a * V).natAbs * T := by
      apply sum_le_sum
      intro g hg
      have hgG : (g : ℝ) ≤ G := by exact_mod_cast (mem_Ioc.mp hg).2
      have hnpos : 0 < (mainJointNumerator a U V (g * u) (g * v)).natAbs := by
        rw [mainJointNumerator_scale, Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_pos (mem_Ioc.mp hg).1 hDpos
      have hb :
          (((g * u) * (g * v)).gcd
            (mainJointNumerator a U V (g * u) (g * v)).natAbs : ℝ) ≤
          (g : ℝ) * (g.gcd D : ℝ) * (u.gcd (a * U).natAbs : ℝ) *
            v.gcd (a * V).natAbs := by
        exact_mod_cast mainJoint_gcd_normalized a U V huv hD
      exact mul_le_mul
        (hb.trans (by gcongr)) (henv _ hnpos (hscale g hg)) (by positivity) (by positivity)
    _ = ((G : ℝ) * (u.gcd (a * U).natAbs : ℝ) *
        v.gcd (a * V).natAbs * T) * ∑ g ∈ Ioc 0 G, (g.gcd D : ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro g _
      ring
    _ ≤ ((G : ℝ) * (u.gcd (a * U).natAbs : ℝ) *
        v.gcd (a * V).natAbs * T) * ((G : ℝ) * T) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySecondaryRatioCount

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def secondaryRatioPartners (H S h s : ℕ) : Finset (ℕ × ℕ) :=
  (Ioc 0 H ×ˢ Ioc 0 S).filter (fun p => p.1 * s = h * p.2)

theorem secondaryRatio_reduced_dvd {h s h' s' : ℕ} (hs : 0 < s)
    (he : h' * s = h * s') : s / s.gcd h ∣ s' := by
  have hg : 0 < s.gcd h := Nat.gcd_pos_of_pos_left h hs
  have hd : s ∣ h * s' := by rw [← he]; exact dvd_mul_left _ _
  have hd' : s ∣ s.gcd h * s' := by
    simpa only [gcd_eq_nat_gcd] using dvd_gcd_mul_of_dvd_mul hd
  have hsdecomp : s.gcd h * (s / s.gcd h) = s := by
    rw [mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left s h)]
  have he' : s.gcd h * (s / s.gcd h) ∣ s.gcd h * s' := by
    rwa [hsdecomp]
  exact (Nat.mul_dvd_mul_iff_left hg).mp he'

theorem secondaryRatioPartners_card_le {h s : ℕ} (hs : 0 < s) (H S : ℕ) :
    (secondaryRatioPartners H S h s).card ≤ S / (s / s.gcd h) := by
  calc
    _ ≤ ((Ioc 0 S).filter (fun t => s / s.gcd h ∣ t)).card := by
      apply card_le_card_of_injOn Prod.snd
      · intro p hp
        obtain ⟨hp, he⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨(mem_product.mp hp).2, secondaryRatio_reduced_dvd hs he⟩
      · intro p hp q hq he
        apply Prod.ext _ he
        apply Nat.mul_right_cancel hs
        exact (mem_filter.mp hp).2.trans
          ((congrArg (h * ·) he).trans (mem_filter.mp hq).2.symm)
    _ = _ := Nat.Ioc_filter_dvd_card_eq_div _ _

theorem secondaryRatioPartners_card_le_twice_gcd
    {h s B : ℕ} (hB : 0 < B) (hs : B ≤ s) (H : ℕ) :
    (secondaryRatioPartners H (2 * B) h s).card ≤ 2 * s.gcd h := by
  have hspos := hB.trans_le hs
  have hg : 0 < s.gcd h := Nat.gcd_pos_of_pos_left h hspos
  have hstep : 0 < s / s.gcd h := Nat.div_pos (Nat.gcd_le_left h hspos) hg
  apply (secondaryRatioPartners_card_le hspos H (2 * B)).trans
  apply le_of_mul_le_mul_right (a := s / s.gcd h) _ hstep
  calc
    (2 * B / (s / s.gcd h)) * (s / s.gcd h) ≤ 2 * B := Nat.div_mul_le_self _ _
    _ ≤ 2 * s := Nat.mul_le_mul_left _ hs
    _ = (2 * s.gcd h) * (s / s.gcd h) := by
      rw [mul_assoc, mul_comm (s.gcd h), Nat.div_mul_cancel (Nat.gcd_dvd_left s h)]

theorem sum_pair_gcd_le_log (H S : ℕ) :
    (∑ h ∈ Ioc 0 H, ∑ s ∈ Ioc 0 S, (s.gcd h : ℝ)) ≤
      (H : ℝ) * S * (1 + Real.log H) := by
  calc
    _ ≤ ∑ h ∈ Ioc 0 H, (S : ℝ) * h.divisors.card := by
      apply sum_le_sum
      intro h hh
      exact_mod_cast (show (∑ s ∈ Ioc 0 S, s.gcd h) ≤ S * h.divisors.card from by
        simpa only [Nat.gcd_comm] using sum_gcd_le (mem_Ioc.mp hh).1.ne' S)
    _ = (S : ℝ) * ∑ h ∈ Ioc 0 H, (fouvryTau 2 h : ℝ) := by
      simp only [fouvryTau_two, mul_sum]
    _ ≤ (S : ℝ) * (H * (1 + Real.log H)) :=
      mul_le_mul_of_nonneg_left (by simpa using sum_fouvryTau_le 1 H) (by positivity)
    _ = _ := by ring

theorem secondaryRatioPartners_dyadic_sum_le {B : ℕ} (hB : 0 < B) (H : ℕ) :
    (∑ h ∈ Ioc 0 H, ∑ s ∈ Ico B (2 * B),
      ((secondaryRatioPartners H (2 * B) h s).card : ℝ)) ≤
        4 * H * B * (1 + Real.log H) := by
  calc
    _ ≤ ∑ h ∈ Ioc 0 H, ∑ s ∈ Ico B (2 * B), 2 * (s.gcd h : ℝ) := by
      apply sum_le_sum
      intro h _
      apply sum_le_sum
      intro s hs
      exact_mod_cast secondaryRatioPartners_card_le_twice_gcd hB (mem_Ico.mp hs).1 H
    _ = 2 * ∑ h ∈ Ioc 0 H, ∑ s ∈ Ico B (2 * B), (s.gcd h : ℝ) := by
      simp only [mul_sum]
    _ ≤ 2 * ∑ h ∈ Ioc 0 H, ∑ s ∈ Ioc 0 (2 * B), (s.gcd h : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro h _
      apply sum_le_sum_of_subset_of_nonneg
      · intro s hs
        exact mem_Ioc.mpr ⟨hB.trans_le (mem_Ico.mp hs).1, (mem_Ico.mp hs).2.le⟩
      · intro s _ _
        positivity
    _ ≤ 2 * ((H : ℝ) * (2 * B : ℕ) * (1 + Real.log H)) :=
      mul_le_mul_of_nonneg_left (sum_pair_gcd_le_log H (2 * B)) (by norm_num)
    _ = _ := by push_cast; ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySecondaryGcdCost

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def wGramRCostEnvelope (ε C : ℝ) (a : ℤ) (R S : ℝ) (K : WExtractedKey)
    (j cap : Fin 5 → ℕ) (n s s' lo hi : ℕ) : ℝ :=
  C * (a.natAbs.divisors.card : ℝ) *
    ((K.D' : ℝ) + ((wKSectionGridUpper R S K j cap + 1 : ℕ) : ℝ) /
      (n * (lo + 1) * s * s' : ℕ)) *
    (n * hi * s * s' : ℕ) ^ (1 / 2 + ε : ℝ)

theorem wGramRCostEnvelope_nonneg {C : ℝ} (hC : 0 ≤ C)
    (ε : ℝ) (a : ℤ) (R S : ℝ) (K : WExtractedKey)
    (j cap : Fin 5 → ℕ) (n s s' lo hi : ℕ) :
    0 ≤ wGramRCostEnvelope ε C a R S K j cap n s s' lo hi := by
  unfold wGramRCostEnvelope
  positivity

theorem wGramFouvryCost_le_rEnvelope
    {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (a : ℤ) (R S M Z : ℝ) (K : WExtractedKey) (j cap : Fin 5 → ℕ)
    {n n₂ n₂' s s' r lo hi : ℕ} {h h' : ℤ}
    (hn : 0 < n) (hs : 0 < s) (hs' : 0 < s') (hr : r ∈ Ioc lo hi) :
    wGramFouvryCost ε C a R S M Z K j cap ((r, n), (n₂, s, h), (n₂', s', h')) ≤
      wGramRCostEnvelope ε C a R S K j cap n s s' lo hi *
        Real.sqrt ((n * r * s * s').gcd
          (iv3CorrelationNumerator K.1.2.1 n n₂ n₂' s s' a h h').natAbs : ℝ) := by
  have hqlo : 0 < (n * (lo + 1) * s * s' : ℝ) := by positivity
  have hqr : (n * (lo + 1) * s * s' : ℝ) ≤ (n * r * s * s' : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right s' (Nat.mul_le_mul_right s
      (Nat.mul_le_mul_left n (mem_Ioc.mp hr).1))
  have hqhi : (n * r * s * s' : ℝ) ≤ (n * hi * s * s' : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right s' (Nat.mul_le_mul_right s
      (Nat.mul_le_mul_left n (mem_Ioc.mp hr).2))
  have hspan : (wGramSpan R S M Z K j cap
      ((r, n), (n₂, s, h), (n₂', s', h')) : ℝ) ≤
      (wKSectionGridUpper R S K j cap + 1 : ℕ) := by
    exact_mod_cast Nat.add_le_add_right (Nat.sub_le _ _) 1
  have hd := div_le_div₀ (by positivity) hspan hqlo hqr
  have hp := Real.rpow_le_rpow (by positivity) hqhi (by linarith : 0 ≤ 1 / 2 + ε)
  change C * (a.natAbs.divisors.card : ℝ) *
    ((K.D' : ℝ) + (wGramSpan R S M Z K j cap
      ((r, n), (n₂, s, h), (n₂', s', h')) : ℝ) / (n * r * s * s' : ℕ)) *
    Real.sqrt _ * (n * r * s * s' : ℕ) ^ (1 / 2 + ε : ℝ) ≤ _
  unfold wGramRCostEnvelope
  push_cast at hd hp ⊢
  calc
    _ = (C * (a.natAbs.divisors.card : ℝ) *
        ((K.D' : ℝ) + (wGramSpan R S M Z K j cap
          ((r, n), (n₂, s, h), (n₂', s', h')) : ℝ) / (n * r * s * s')) *
        (n * r * s * s') ^ (1 / 2 + ε : ℝ)) * Real.sqrt _ := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) (by positivity))
        hp (by positivity) (by positivity)

theorem wGramFouvryCost_secondary_sum_refined
    {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (a : ℤ) (R S M Z : ℝ) (K : WExtractedKey) (j cap : Fin 5 → ℕ)
    {n n₂ n₂' s s' : ℕ} {h h' : ℤ}
    (hn : 0 < n) (hs : 0 < s) (hs' : 0 < s')
    (hsec : h' * s = h * s')
    (hl : iv3CorrelationNumerator K.1.2.1 n n₂ n₂' s s' a h h' ≠ 0)
    (lo hi : ℕ) :
    (∑ r ∈ Ioc lo hi, wGramFouvryCost ε C a R S M Z K j cap
      ((r, n), (n₂, s, h), (n₂', s', h'))) ≤
      wGramRCostEnvelope ε C a R S K j cap n s s' lo hi *
        (hi * Real.sqrt ((n * s' *
          (s.gcd (iv3SecondaryNumerator K.1.2.1 n₂ n₂' a h).natAbs *
            (iv3SecondaryNumerator K.1.2.1 n₂ n₂' a h).natAbs.divisors.card) : ℕ) : ℝ)) := by
  let E := wGramRCostEnvelope ε C a R S K j cap n s s' lo hi
  let f := fun r => Real.sqrt ((n * r * s * s').gcd
    (iv3CorrelationNumerator K.1.2.1 n n₂ n₂' s s' a h h').natAbs : ℝ)
  have hE : 0 ≤ E := wGramRCostEnvelope_nonneg hC ε a R S K j cap n s s' lo hi
  calc
    _ ≤ ∑ r ∈ Ioc lo hi, E * f r :=
      sum_le_sum (fun _ hr => wGramFouvryCost_le_rEnvelope
        hε hC a R S M Z K j cap hn hs hs' hr)
    _ = E * ∑ r ∈ Ioc lo hi, f r := (mul_sum _ _ _).symm
    _ ≤ E * ∑ r ∈ Ioc 0 hi, f r := by
      apply mul_le_mul_of_nonneg_left _ hE
      apply sum_le_sum_of_subset_of_nonneg
      · intro r hr
        exact mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le lo) (mem_Ioc.mp hr).1,
          (mem_Ioc.mp hr).2⟩
      · intro r _ _
        exact Real.sqrt_nonneg _
    _ ≤ _ := mul_le_mul_of_nonneg_left (iv3_secondary_sqrt_gcd_sum_refined hsec hl hi) hE

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectCoefficients

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem direct_tau_subpower (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ), 1 ≤ X → ∀ n : ℕ, (n : ℝ) ≤ X →
      (fouvryTau k n : ℝ) ≤ C * X ^ δ := by
  by_cases hk : k = 0
  · subst k
    refine ⟨1, by norm_num, fun X hX n _ => ?_⟩
    have ht : (fouvryTau 0 n : ℝ) ≤ 1 := by
      by_cases hn : n = 1 <;> simp [fouvryTau, hn]
    simpa using ht.trans (Real.one_le_rpow hX hδ.le)
  · obtain ⟨C, hC, ht⟩ := fouvryTau_le_const_rpow (by omega : 1 ≤ k) hδ
    refine ⟨C, hC, fun X hX n hn => ?_⟩
    by_cases hn0 : n = 0
    · subst n
      simpa using (mul_nonneg hC.le (Real.rpow_nonneg (by linarith) δ))
    · exact (ht n (Nat.pos_of_ne_zero hn0)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hn hδ.le) hC.le)

theorem direct_fixedOrder_envelopes (k j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ), 1 ≤ X →
      ∀ (N : Finset ℕ) (β γ ζ : ℕ → ℝ) (a : ℤ) (ξ : ℝ),
      (∀ n ∈ N, (n : ℝ) ≤ X) →
      (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ n, |γ n| ≤ (fouvryTau j n : ℝ)) →
      (∀ n, |ζ n| ≤ (fouvryTau j n : ℝ)) →
      (∀ n ∈ N, |betaClean β a n| ≤ C * X ^ δ) ∧
      (∀ n : ℕ, (n : ℝ) ≤ X → |γ n| ≤ C * X ^ δ) ∧
      (∀ n : ℕ, (n : ℝ) ≤ X → |ζ n| ≤ C * X ^ δ) ∧
      (∀ n : ℕ, (n : ℝ) ≤ X →
        |factorConvolution γ (betaLowOmega ζ ξ) n| ≤ C * X ^ δ) := by
  obtain ⟨A, hA, hAt⟩ := direct_tau_subpower k hδ
  obtain ⟨B, hB, hBt⟩ := direct_tau_subpower j hδ
  obtain ⟨D, hD, hDt⟩ := direct_tau_subpower (j + j) hδ
  refine ⟨A + B + D, by positivity, ?_⟩
  intro X hX N β γ ζ a ξ hNX hβ hγ hζ
  have hp : 0 ≤ X ^ δ := Real.rpow_nonneg (by linarith) _
  have hCA : A * X ^ δ ≤ (A + B + D) * X ^ δ := by gcongr; linarith
  have hCB : B * X ^ δ ≤ (A + B + D) * X ^ δ := by gcongr; linarith
  have hCD : D * X ^ δ ≤ (A + B + D) * X ^ δ := by gcongr; linarith
  refine ⟨fun n hn => ((betaClean_abs_le_fouvryTau hβ a n hn).trans
    (hAt X hX n (hNX n hn))).trans hCA,
    fun n hn => ((hγ n).trans (hBt X hX n hn)).trans hCB,
    fun n hn => ((hζ n).trans (hBt X hX n hn)).trans hCB, ?_⟩
  intro n hn
  exact ((factorConvolution_abs_le j j γ (betaLowOmega ζ ξ) hγ
    (fun s => (abs_betaLowOmega_le ζ ξ s).trans (hζ s)) n).trans
      (hDt X hX n hn)).trans hCD

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end
