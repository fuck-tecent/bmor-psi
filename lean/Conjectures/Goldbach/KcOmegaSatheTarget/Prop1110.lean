import Mathlib
import Conjectures.Goldbach.KcOmegaSatheTarget.Spec
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop118

/-!
# Proposition 11.10 and the case split of Section 11.9 at a target (KOM, statement layer)

The dyadic system of Section 11.9: `λ0 = B* log L`, `B = ⌊log(L^(1/100)/λ0)/log 2⌋`, marks in
`(exp(2^(i-1) λ0), exp(2^i λ0)]` prime to `N`; chains of `k` indices spaced by at least `3`;
the functions `g_J` of (2.6) (written as in `KcOmegaChainPattern`); `c⋆_J` of (11.11);
the weight `W^{λ•}` of (11.12).

`Blk1110All` collects, for one choice of `k, γ, K, B*`:
* (W) `0 ≤ W ≤ 1`                                            (Lemma 11.9, via KcOmegaChainPattern)
* (A) (11.20), the marked part                              (Proposition 11.10, via Prop 11.8)
* (L) `Σ_{p ∈ I} W(N - p) ≤ π•_j(N) + ε H⋆`                  (Lemma 11.9: W counts only Ω = j)
* (U) `π•_j(N) ≤ Σ_{p ∈ I} W(N - p) + (errors) H⋆`            (cases (1)--(5) of Section 11.9)
and `blkDecomp_of_1110` turns it into `BlkDecomp`.
-/

namespace KcSatheTarget

noncomputable section

open Finset Filter
open scoped BigOperators Classical

/-- marks of the `i`-th interval (as in KcOmegaChainPattern, with `b = N`) -/
def markP (lam0 : ℝ) (N i : ℕ) : Finset ℕ :=
  (Finset.range (Nat.floor (Real.exp (((2:ℕ)^i : ℝ) * lam0)) + 1)).filter (fun p =>
    Nat.Prime p ∧ Real.exp (((2:ℕ)^(i-1) : ℝ) * lam0) < (p:ℝ) ∧
      (p:ℝ) ≤ Real.exp (((2:ℕ)^i : ℝ) * lam0) ∧ ¬ ((p:ℤ) ∣ (N:ℤ)))

def omegaI (lam0 : ℝ) (N i n : ℕ) : ℕ :=
  ((Finset.range (n+1)).filter (fun p => Nat.Prime p ∧
    Real.exp (((2:ℕ)^(i-1) : ℝ) * lam0) < (p:ℝ) ∧ (p:ℝ) ≤ Real.exp (((2:ℕ)^i : ℝ) * lam0) ∧
      ¬ ((p:ℤ) ∣ (N:ℤ)) ∧ p ∣ n)).card

def chains (k B : ℕ) : Finset (Finset ℕ) :=
  (Finset.powersetCard k (Finset.Icc 1 B)).filter
    (fun J => ∀ i ∈ J, ∀ j ∈ J, i ≠ j → 3 ≤ i - j ∨ 3 ≤ j - i)

def AJ (lam0 : ℝ) (N : ℕ) (J : Finset ℕ) : Finset ℕ :=
  (Fintype.piFinset (fun j : J => markP lam0 N j)).image (fun f => ∏ j : J, f j)

def ZJ (B : ℕ) (J : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 B).filter (fun i => (∀ j ∈ J, i < j ∨ j + 3 ≤ i) ∧ ∃ j ∈ J, i < j)

/-- `g_J` of (2.6) -/
def gJ (lam0 : ℝ) (N B : ℕ) (J : Finset ℕ) (h : ℕ) : ℝ :=
  (∏ i ∈ ZJ B J, if omegaI lam0 N i h = 0 then (1:ℝ) else 0) *
    ∏ j ∈ J, 1 / ((omegaI lam0 N j h : ℝ) + 1)

/-- `c⋆•_J` of (11.11), with `r = j - 1` -/
def cStar (flat : Bool) (lam0 : ℝ) (N B k r : ℕ) (J : Finset ℕ) (d : ℕ) : ℝ :=
  if ArithmeticFunction.cardFactors d + k = r ∧ Nat.Coprime d N then
    gJ lam0 N B J d * (if flat then (if Squarefree d then (1:ℝ) else 0) else 1)
  else 0

/-- the weight `W^{λ•}` of (11.12) -/
def Wfun (flat : Bool) (lam lam0 : ℝ) (N B k r : ℕ) (n : ℕ) : ℝ :=
  ∑ J ∈ chains k B, ∑ a ∈ (AJ lam0 N J).filter (fun a => a ∣ n),
    cLam lam N (cStar flat lam0 N B k r J) (n / a)

/-- the system of Section 11.9: `λ0 = B* log L` -/
def lam0Of (Bs : ℝ) (N : ℕ) : ℝ := Bs * Real.log (Real.log (N:ℝ))

/-- `B = ⌊log(L^(1/100)/λ0)/log 2⌋` -/
def BOf (Bs : ℝ) (N : ℕ) : ℕ :=
  Nat.floor (Real.log (Real.log (N:ℝ) ^ ((1:ℝ)/100) / lam0Of Bs N) / Real.log 2)

/-- Lemma 11.9 + Proposition 11.10 + the case split of Section 11.9, at the target. -/
def Blk1110All : Prop :=
  ∀ R : ℝ, 0 < R → ∃ k : ℕ, 1 ≤ k ∧ ∃ γ : ℝ, 0 < γ ∧ ∃ K : ℝ, 1 ≤ K ∧
    ∀ η : ℝ, 0 < η → η ≤ 1/4 → ∀ lam : ℝ, 0 < lam → lam ≤ 1/8 →
    ∃ Bs : ℝ, 4 ≤ Bs ∧ ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (flat : Bool), DivCond flat R N →
    ∀ j : ℕ, 1 ≤ j - 1 - varpi N → ((j : ℝ) - 1 - (varpi N : ℝ)) ≤ R * Real.log (Real.log (N:ℝ)) →
      let r' : ℕ := j - 1 - varpi N
      let H : ℝ := Hstar N r'
      let α : ℝ := (r' : ℝ) / mN N
      let W : ℕ → ℝ := Wfun flat lam (lam0Of Bs N) N (BOf Bs N) k (j - 1)
      let err : ℝ := K * Real.exp (-γ * (r' : ℝ) / 3) + K * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam))
      (∀ n, 0 ≤ W n ∧ W n ≤ 1) ∧
      |(∑ p ∈ primesI η N, W (N - p)) - H * ((1 - 2 * η) * Afun flat N α)| ≤ (err + ε) * H ∧
      (∑ p ∈ primesI η N, W (N - p)) ≤ (piSel flat j N : ℝ) + ε * H ∧
      (piSel flat j N : ℝ) ≤ (∑ p ∈ primesI η N, W (N - p)) + (err + K * η + ε) * H

/-! ## The three independent parts (for parallel work)

`k` is chosen by (A) (Lemma 11.7); (W)(L) and (U) hold for every `k ≥ 1`. All parts allow every
`B* ≥ B*₀`, so that the largest of the three thresholds can be used. -/

/-- the error of (11.20) and of the case split -/
def errOf (K γ lam : ℝ) (r' : ℕ) : ℝ :=
  K * Real.exp (-γ * (r' : ℝ) / 3) + K * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam))

/-- (W)+(L): Lemma 11.9 (values in `[0,1]`, the weight counts only `Ω(N-p) = j`, squarefree case
up to flawed integers), and `H⋆ ≥ 0`. -/
def Blk1110W : Prop :=
  ∀ R : ℝ, 0 < R → ∀ k : ℕ, 1 ≤ k →
    ∀ η : ℝ, 0 < η → η ≤ 1/4 → ∀ lam : ℝ, 0 < lam → lam ≤ 1/8 →
    ∃ Bs₀ : ℝ, 4 ≤ Bs₀ ∧ ∀ Bs : ℝ, Bs₀ ≤ Bs → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (flat : Bool), DivCond flat R N →
    ∀ j : ℕ, 1 ≤ j - 1 - varpi N → ((j : ℝ) - 1 - (varpi N : ℝ)) ≤ R * Real.log (Real.log (N:ℝ)) →
      let W : ℕ → ℝ := Wfun flat lam (lam0Of Bs N) N (BOf Bs N) k (j - 1)
      0 ≤ Hstar N (j - 1 - varpi N) ∧ (∀ n, 0 ≤ W n ∧ W n ≤ 1) ∧
      (∑ p ∈ primesI η N, W (N - p)) ≤ (piSel flat j N : ℝ) + ε * Hstar N (j - 1 - varpi N)

/-- (A): Proposition 11.10 in the form (11.20); `k` from Lemma 11.7. -/
def Blk1110A : Prop :=
  ∀ R : ℝ, 0 < R → ∃ k : ℕ, 1 ≤ k ∧ ∃ γ : ℝ, 0 < γ ∧ ∃ K : ℝ, 1 ≤ K ∧
    ∀ η : ℝ, 0 < η → η ≤ 1/4 → ∀ lam : ℝ, 0 < lam → lam ≤ 1/8 →
    ∃ Bs₀ : ℝ, 4 ≤ Bs₀ ∧ ∀ Bs : ℝ, Bs₀ ≤ Bs → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (flat : Bool), DivCond flat R N →
    ∀ j : ℕ, 1 ≤ j - 1 - varpi N → ((j : ℝ) - 1 - (varpi N : ℝ)) ≤ R * Real.log (Real.log (N:ℝ)) →
      let r' : ℕ := j - 1 - varpi N
      let W : ℕ → ℝ := Wfun flat lam (lam0Of Bs N) N (BOf Bs N) k (j - 1)
      |(∑ p ∈ primesI η N, W (N - p)) - Hstar N r' * ((1 - 2 * η) * Afun flat N ((r' : ℝ) / mN N))|
        ≤ (errOf K γ lam r' + ε) * Hstar N r'

/-- (U): cases (2)--(5) of Section 11.9 (Lemma 11.11, Lemma 5.3(ii), Lemma 11.5, flawed integers). -/
def Blk1110U : Prop :=
  ∀ R : ℝ, 0 < R → ∀ k : ℕ, 1 ≤ k → ∃ γ : ℝ, 0 < γ ∧ ∃ K : ℝ, 1 ≤ K ∧
    ∀ η : ℝ, 0 < η → η ≤ 1/4 → ∀ lam : ℝ, 0 < lam → lam ≤ 1/8 →
    ∃ Bs₀ : ℝ, 4 ≤ Bs₀ ∧ ∀ Bs : ℝ, Bs₀ ≤ Bs → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (flat : Bool), DivCond flat R N →
    ∀ j : ℕ, 1 ≤ j - 1 - varpi N → ((j : ℝ) - 1 - (varpi N : ℝ)) ≤ R * Real.log (Real.log (N:ℝ)) →
      let r' : ℕ := j - 1 - varpi N
      let W : ℕ → ℝ := Wfun flat lam (lam0Of Bs N) N (BOf Bs N) k (j - 1)
      (piSel flat j N : ℝ) ≤ (∑ p ∈ primesI η N, W (N - p)) + (errOf K γ lam r' + K * η + ε) * Hstar N r'

lemma errOf_mono {K K' γ γ' lam : ℝ} (r' : ℕ) (hK : K ≤ K') (hK0 : 0 ≤ K) (hγ : γ' ≤ γ) :
    errOf K γ lam r' ≤ errOf K' γ' lam r' := by
  unfold errOf
  have hr : (0:ℝ) ≤ r' := Nat.cast_nonneg _
  have e1 : Real.exp (-γ * (r' : ℝ) / 3) ≤ Real.exp (-γ' * (r' : ℝ) / 3) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have e2 : 0 ≤ lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) := by positivity
  have := mul_le_mul hK e1 (Real.exp_pos _).le (le_trans hK0 hK)
  nlinarith [mul_le_mul_of_nonneg_right hK e2]

theorem blk1110All_of_parts (hW : Blk1110W) (hA : Blk1110A) (hU : Blk1110U) : Blk1110All := by
  intro R hR
  obtain ⟨k, hk, γA, hγA, KA, hKA, hA'⟩ := hA R hR
  obtain ⟨γU, hγU, KU, hKU, hU'⟩ := hU R hR k hk
  refine ⟨k, hk, min γA γU, lt_min hγA hγU, max KA KU, le_trans hKA (le_max_left _ _), ?_⟩
  intro η hη hη4 lam hl hl8
  obtain ⟨B1, hB1, hW1⟩ := hW R hR k hk η hη hη4 lam hl hl8
  obtain ⟨B2, hB2, hA1⟩ := hA' η hη hη4 lam hl hl8
  obtain ⟨B3, hB3, hU1⟩ := hU' η hη hη4 lam hl hl8
  refine ⟨max B1 (max B2 B3), le_trans hB1 (le_max_left _ _), ?_⟩
  intro ε hε
  obtain ⟨N1, h1⟩ := hW1 (max B1 (max B2 B3)) (le_max_left _ _) ε hε
  obtain ⟨N2, h2⟩ := hA1 (max B1 (max B2 B3)) (le_trans (le_max_left _ _) (le_max_right _ _)) ε hε
  obtain ⟨N3, h3⟩ := hU1 (max B1 (max B2 B3)) (le_trans (le_max_right _ _) (le_max_right _ _)) ε hε
  refine ⟨max N1 (max N2 N3), fun N hN flat hdiv j hj1 hj2 => ?_⟩
  obtain ⟨hH, hWb, hL⟩ := h1 N (le_trans (le_max_left _ _) hN) flat hdiv j hj1 hj2
  have a2 := h2 N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN) flat hdiv j hj1 hj2
  have a3 := h3 N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN) flat hdiv j hj1 hj2
  simp only at hH hWb hL a2 a3 ⊢
  have mA := errOf_mono (lam := lam) (j - 1 - varpi N) (le_max_left KA KU) (by linarith)
    (min_le_left γA γU)
  have mU := errOf_mono (lam := lam) (j - 1 - varpi N) (le_max_right KA KU) (by linarith)
    (min_le_right γA γU)
  unfold errOf at mA mU a2 a3
  refine ⟨hWb, ?_, hL, ?_⟩
  · refine le_trans a2 ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hH
  · refine le_trans a3 ?_
    gcongr
    · nlinarith [le_max_right KA KU]

theorem blkDecomp_of_1110 (h : Blk1110All) : BlkDecomp := by
  intro R hR
  obtain ⟨k, -, γ, hγ, K, hK, hrest⟩ := h R hR
  refine ⟨γ, hγ, K, hK, ?_⟩
  intro η hη hη4 lam hl hl8 ε hε
  obtain ⟨Bs, -, hBs⟩ := hrest η hη hη4 lam hl hl8
  obtain ⟨N₀, hN₀⟩ := hBs ε hε
  refine ⟨N₀, fun N hN flat hdiv j hj1 hj2 => ?_⟩
  exact ⟨_, hN₀ N hN flat hdiv j hj1 hj2⟩

end

end KcSatheTarget
