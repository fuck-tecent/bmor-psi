import Mathlib
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Defs
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Vaughan
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Lhs
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Reduce
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Beta18
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.CellMass
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.CellBijection
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.TailsAndSieve
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.TypeIGen
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.SharpBlockII

/-!
# Main asymptotic for the separated good-profile count `pi2b_good_sep`

Combines:
1. Vaughan's identity on rough integers (`KcShiftP71.vaughanRough`) summed over all good
   13-cell profiles `v` and valid marking chains `J ∈ ValidChain (log x) (canonIdx v)`
   via `CellBijection.sum_E_good_sep_eq_chains`.
2. Generalized per-multiplier Type I bound (`TypeIGen.perA_gen`) with `ζ' = 1 - g` and `A = 5`,
   together with `TailsAndSieve.prime_count_Ioc_asymptotic` and
   `CellMass.sum_inv_E_good_sep_approx`.
3. Sharp fixed-shift Type II bound (`SharpBlockII.sharpTypeII_for_r`) with uniform `L²`
   cofactor density `ς = C_s * L₂^(j - 1) * L^(-1/2)` (`CellBijection.Bset_cofactor_sigma`).
4. Direct unweighting of `∑ p ∈ P_gs, log p` using `log p ∈ [L - 2 L₂, L]` on `[x / L^2, x]`.
-/

noncomputable section

open scoped BigOperators
open Finset Filter

namespace Conjectures.Goldbach.KcOmegaShift2ExpJ60.ChainAsymptotic

open KcShiftP71 KcShiftP71.TypeI
open Conjectures.Goldbach.KcOmegaShift2ExpJ60.Beta18
open Conjectures.Goldbach.KcOmegaShift2ExpJ60.CellMass
open Conjectures.Goldbach.KcOmegaShift2ExpJ60.CellBijection
open Conjectures.Goldbach.KcOmegaShift2ExpJ60.TailsAndSieve
open Conjectures.Goldbach.KcOmegaShift2ExpJ60.TypeIGen
open Conjectures.Goldbach.KcOmegaShift2ExpJ60.SharpBlockII

/-! ### 1. Exact algebraic identities connecting `Fconst`, `Gtot`, `P_gs`, and Type I -/

open Classical in
/-- Total chain indicator summed over all `e ∈ E_good_sep x g n` and primes `q > zHi x g`. -/
def Gtot (x : ℕ) (g : ℝ) (n : ℕ) (u₀ : ℝ) (m : ℕ) : ℝ :=
  ∑ e ∈ E_good_sep (x : ℝ) g n,
    ∑ q ∈ rng (x : ℝ) (-2 : ℤ),
      if Nat.Prime q ∧ zHi (x : ℝ) g < (q : ℝ) ∧ u₀ ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x : ℝ) ∧
          e * q = m + 2
      then (1 : ℝ) else 0

private lemma mem_rng_neg2_of_le (x q : ℕ) (hq : q ≤ x + 2) :
    q ∈ rng (x : ℝ) (-2 : ℤ) := by
  unfold rng
  rw [Finset.mem_range]
  have hfl : Nat.floor ((x : ℝ) + ((-2 : ℤ).natAbs : ℝ)) = x + 2 := by
    have hnat : ((-2 : ℤ).natAbs : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [hnat, ← Nat.cast_add, Nat.floor_natCast]
  rw [hfl]
  omega

private lemma E_good_sep_unique {x : ℕ} {g : ℝ} (hc : GoodCutoff (x : ℝ) g) {n : ℕ}
    {e₁ e₂ q₁ q₂ : ℕ}
    (he₁ : e₁ ∈ E_good_sep (x : ℝ) g n) (he₂ : e₂ ∈ E_good_sep (x : ℝ) g n)
    (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂)
    (hgt₁ : zHi (x : ℝ) g < (q₁ : ℝ)) (hgt₂ : zHi (x : ℝ) g < (q₂ : ℝ))
    (heq : e₁ * q₁ = e₂ * q₂) : e₁ = e₂ ∧ q₁ = q₂ := by
  classical
  have he₂All : e₂ ∈ E_all (x : ℝ) g n := by
    unfold E_good_sep at he₂; exact (Finset.mem_filter.mp he₂).1
  have hsq₂ := (Finset.mem_filter.mp he₂All).2.1
  have hsub₂ := (Finset.mem_filter.mp he₂All).2.2.2
  have hq₁_dvd : q₁ ∣ e₂ * q₂ := ⟨e₁, by rw [← heq, mul_comm]⟩
  have hq₁_not_e₂ : ¬ (q₁ ∣ e₂) := by
    intro hd
    have hmem : q₁ ∈ e₂.primeFactors := Nat.mem_primeFactors.mpr ⟨hq₁, hd, hsq₂.ne_zero⟩
    have hle := ((allCellPrimes_mem_iff hc).mp (hsub₂ hmem)).2.2
    linarith
  have hq₁_dvd_q₂ : q₁ ∣ q₂ := (hq₁.dvd_mul.mp hq₁_dvd).resolve_left hq₁_not_e₂
  have hq_eq : q₁ = q₂ := (Nat.prime_dvd_prime_iff_eq hq₁ hq₂).mp hq₁_dvd_q₂
  subst hq_eq
  exact ⟨Nat.eq_of_mul_eq_mul_right hq₁.pos heq, rfl⟩

private lemma Vmass71_mul_Fconst_eq {x : ℕ} {g : ℝ} (hc : GoodCutoff (x : ℝ) g)
    {n : ℕ} {v : Fin 13 → ℕ} {r : Fin 12} {J : Fin (kThr r) → ℕ}
    (u₀ : ℝ) (m : ℕ) :
    Vmass71 (kThr r) (lamJ (x : ℝ) J) *
        Fconst (-2 : ℤ) (kThr r) (lamJ (x : ℝ) J) (cCofactor (x : ℝ) g n v r J) u₀ (x : ℝ) m =
      ∑ a ∈ Aset71 (kThr r) (lamJ (x : ℝ) J),
        ∑ b ∈ Bset (x : ℝ) g n v r J,
          ∑ q ∈ rng (x : ℝ) (-2 : ℤ),
            if Nat.Prime q ∧ zHi (x : ℝ) g < (q : ℝ) ∧ u₀ ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x : ℝ) ∧
                a * b * q = m + 2
            then (1 : ℝ) else 0 := by
  classical
  by_cases hV0 : Vmass71 (kThr r) (lamJ (x : ℝ) J) = 0
  · rw [hV0, zero_mul, Aset_empty_of_V_zero _ _ hV0, Finset.sum_empty]
  · unfold Fconst
    by_cases hwin : u₀ ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x : ℝ)
    · rw [if_pos hwin]
      have hcancel : Vmass71 (kThr r) (lamJ (x : ℝ) J) *
          (1 / Vmass71 (kThr r) (lamJ (x : ℝ) J)) = 1 := by
        field_simp
      rw [← mul_assoc, hcancel, one_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have hsub_eq : ((m : ℤ) - (-2 : ℤ)).toNat = m + 2 := by omega
      have hpos_int : (0 : ℤ) < (m : ℤ) - (-2 : ℤ) := by omega
      have hmx : m ≤ x := Nat.cast_le.mp hwin.2
      rw [hsub_eq]
      by_cases hex : a ∣ m + 2 ∧
          ∃ b ∈ Bset (x : ℝ) g n v r J, ∃ q : ℕ, Nat.Prime q ∧ zHi (x : ℝ) g < (q : ℝ) ∧
            (m + 2) / a = b * q
      · obtain ⟨hdvd, b₀, hb₀, q₀, hq₀pr, hq₀gt, hdiv⟩ := hex
        have hlhs : (if 0 < (m : ℤ) - (-2 : ℤ) ∧ a ∣ m + 2 then
            cCofactor (x : ℝ) g n v r J ((m + 2) / a) else 0) = 1 := by
          rw [if_pos ⟨hpos_int, hdvd⟩]
          unfold cCofactor
          exact if_pos ⟨b₀, hb₀, q₀, hq₀pr, hq₀gt, hdiv⟩
        rw [hlhs]
        have habq₀ : a * b₀ * q₀ = m + 2 := by
          calc a * b₀ * q₀ = a * (b₀ * q₀) := mul_assoc a b₀ q₀
            _ = a * ((m + 2) / a) := by rw [← hdiv]
            _ = m + 2 := Nat.mul_div_cancel' hdvd
        have hb₀1 : 1 ≤ b₀ := by
          unfold Bset at hb₀; simp only [Finset.mem_filter, Finset.mem_Icc] at hb₀; exact hb₀.1.1
        have hq₀_rng : q₀ ∈ rng (x : ℝ) (-2 : ℤ) := by
          apply mem_rng_neg2_of_le
          have h1 : 1 ≤ a * b₀ := Nat.mul_pos (by omega) (by omega)
          have h2 : q₀ ≤ a * b₀ * q₀ := Nat.le_mul_of_pos_left q₀ h1
          omega
        symm
        rw [Finset.sum_eq_single b₀]
        · rw [Finset.sum_eq_single q₀]
          · exact if_pos ⟨hq₀pr, hq₀gt, hwin.1, hwin.2, habq₀⟩
          · intro q _ hqne
            refine if_neg fun h => hqne ?_
            have hbq : b₀ * q = b₀ * q₀ := by
              have h1 : a * (b₀ * q) = a * (b₀ * q₀) := by
                rw [← mul_assoc, h.2.2.2.2, ← habq₀, mul_assoc]
              exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) h1
            exact (cCofactor_unique hc hb₀ hb₀ h.1 hq₀pr h.2.1 hq₀gt hbq).2
          · intro hnot; exact absurd hq₀_rng hnot
        · intro b hb hbne
          refine Finset.sum_eq_zero fun q _ => if_neg fun h => hbne ?_
          have hbq : b * q = b₀ * q₀ := by
            have h1 : a * (b * q) = a * (b₀ * q₀) := by
              rw [← mul_assoc, h.2.2.2.2, ← habq₀, mul_assoc]
            exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) h1
          exact (cCofactor_unique hc hb hb₀ h.1 hq₀pr h.2.1 hq₀gt hbq).1
        · intro hnot; exact absurd hb₀ hnot
      · have hlhs : (if 0 < (m : ℤ) - (-2 : ℤ) ∧ a ∣ m + 2 then
            cCofactor (x : ℝ) g n v r J ((m + 2) / a) else 0) = 0 := by
          by_cases hdvd : a ∣ m + 2
          · rw [if_pos ⟨hpos_int, hdvd⟩]
            unfold cCofactor
            exact if_neg fun h => hex ⟨hdvd, h⟩
          · exact if_neg fun h => hdvd h.2
        rw [hlhs]
        symm
        refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun q _ => if_neg fun h => hex ?_
        have hdvd : a ∣ m + 2 := ⟨b * q, by rw [← mul_assoc, h.2.2.2.2]⟩
        have hdiv : (m + 2) / a = b * q := by
          rw [← h.2.2.2.2, mul_assoc, Nat.mul_div_cancel_left _ (by omega : 0 < a)]
        exact ⟨hdvd, b, hb, q, h.1, h.2.1, hdiv⟩
    · rw [if_neg hwin, mul_zero]
      symm
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        Finset.sum_eq_zero fun q _ => if_neg fun h => hwin ⟨h.2.2.1, h.2.2.2.1⟩

private lemma sum_Vmass71_Fconst_eq_Gtot {x : ℕ} {g : ℝ} (hc : GoodCutoff (x : ℝ) g)
    {n : ℕ} (hzn : (zHi (x : ℝ) g) ^ n ≤ (x : ℝ)) (u₀ : ℝ) (m : ℕ) :
    (∑ v ∈ (Vec n).filter isGoodVec,
        if hgv : isGoodVec v then
          ∑ J ∈ ValidChain (Real.log (x : ℝ)) (canonIdx v hgv),
            Vmass71 (kThr (canonIdx v hgv)) (lamJ (x : ℝ) J) *
              Fconst (-2 : ℤ) (kThr (canonIdx v hgv)) (lamJ (x : ℝ) J)
                (cCofactor (x : ℝ) g n v (canonIdx v hgv) J) u₀ (x : ℝ) m
        else 0) = Gtot x g n u₀ m := by
  classical
  let f : ℕ → ℝ := fun e =>
    ∑ q ∈ rng (x : ℝ) (-2 : ℤ),
      if Nat.Prime q ∧ zHi (x : ℝ) g < (q : ℝ) ∧ u₀ ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x : ℝ) ∧
          e * q = m + 2
      then (1 : ℝ) else 0
  have hbij := sum_E_good_sep_eq_chains hc hzn f
  change _ = ∑ e ∈ E_good_sep (x : ℝ) g n, f e
  rw [hbij]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hgv : isGoodVec v
  · simp only [hgv, ↓reduceDIte]
    refine Finset.sum_congr rfl fun J _ => ?_
    exact Vmass71_mul_Fconst_eq hc u₀ m
  · simp only [hgv, ↓reduceDIte]

open Classical in
private lemma Gtot_eq_ite {x : ℕ} {g : ℝ} (hc : GoodCutoff (x : ℝ) g) {n : ℕ}
    (u₀ : ℝ) (m : ℕ) :
    Gtot x g n u₀ m =
      if u₀ ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x : ℝ) ∧
          ∃ e ∈ E_good_sep (x : ℝ) g n, ∃ q : ℕ, Nat.Prime q ∧ zHi (x : ℝ) g < (q : ℝ) ∧
            m + 2 = e * q
      then (1 : ℝ) else 0 := by
  classical
  unfold Gtot
  by_cases h : u₀ ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x : ℝ) ∧
      ∃ e ∈ E_good_sep (x : ℝ) g n, ∃ q : ℕ, Nat.Prime q ∧ zHi (x : ℝ) g < (q : ℝ) ∧
        m + 2 = e * q
  · rw [if_pos h]
    obtain ⟨hlo, hhi, e₀, he₀, q₀, hq₀pr, hq₀gt, hmq₀⟩ := h
    have hmx : m ≤ x := Nat.cast_le.mp hhi
    have he₀1 : 1 ≤ e₀ := by
      unfold E_good_sep E_all at he₀
      simp only [Finset.mem_filter, Finset.mem_Icc] at he₀
      exact he₀.1.1.1
    have hq₀_rng : q₀ ∈ rng (x : ℝ) (-2 : ℤ) := by
      apply mem_rng_neg2_of_le
      have : q₀ ≤ e₀ * q₀ := Nat.le_mul_of_pos_left q₀ (by omega)
      omega
    rw [Finset.sum_eq_single e₀]
    · rw [Finset.sum_eq_single q₀]
      · exact if_pos ⟨hq₀pr, hq₀gt, hlo, hhi, hmq₀.symm⟩
      · intro q _ hqne
        exact if_neg fun hcnd => hqne
          (E_good_sep_unique hc he₀ he₀ hcnd.1 hq₀pr hcnd.2.1 hq₀gt (hcnd.2.2.2.2.trans hmq₀)).2
      · intro hnot; exact absurd hq₀_rng hnot
    · intro e he hene
      refine Finset.sum_eq_zero fun q _ => if_neg fun hcnd => hene ?_
      exact (E_good_sep_unique hc he he₀ hcnd.1 hq₀pr hcnd.2.1 hq₀gt (hcnd.2.2.2.2.trans hmq₀)).1
    · intro hnot; exact absurd he₀ hnot
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun q _ => if_neg fun hcnd => h ?_
    exact ⟨hcnd.2.2.1, hcnd.2.2.2.1, e, he, q, hcnd.1, hcnd.2.1, hcnd.2.2.2.2.symm⟩

open Classical in
private lemma Gtot_bounds {x : ℕ} {g : ℝ} (hc : GoodCutoff (x : ℝ) g) {n : ℕ}
    (u₀ : ℝ) (m : ℕ) :
    0 ≤ Gtot x g n u₀ m ∧ Gtot x g n u₀ m ≤ 1 := by
  rw [Gtot_eq_ite hc u₀ m]
  split_ifs <;> norm_num

private lemma sum_Gtot_mul_eq_TypeI {x : ℕ} {g : ℝ} {n : ℕ} {u₀ : ℝ}
    (hu₀1 : 1 ≤ u₀) (Φ : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 x, Gtot x g n u₀ m * Φ m =
      ∑ e ∈ E_good_sep (x : ℝ) g n,
        ∑ q ∈ rng (x : ℝ) (-2 : ℤ),
          Gw (-2 : ℤ) (fun t => if zHi (x : ℝ) g < t then 1 else 0)
            (fun _ => u₀) (fun _ => (x : ℝ)) e q *
            Φ (Int.toNat ((e : ℤ) * (q : ℤ) + (-2 : ℤ))) := by
  classical
  unfold Gtot
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold Gw
  by_cases hG : Nat.Prime q ∧ u₀ ≤ (e : ℝ) * (q : ℝ) + ((-2 : ℤ) : ℝ) ∧
      (e : ℝ) * (q : ℝ) + ((-2 : ℤ) : ℝ) ≤ (x : ℝ)
  · rw [if_pos hG]
    have heq3 : 3 ≤ e * q := by
      have hreal : (3 : ℝ) ≤ ((e * q : ℕ) : ℝ) := by
        have hneg2 : ((-2 : ℤ) : ℝ) = -2 := by norm_num
        push_cast; linarith [hG.2.1, hu₀1, hneg2]
      exact_mod_cast hreal
    set m₀ : ℕ := e * q - 2
    have hm₀_eq : m₀ = Int.toNat ((e : ℤ) * (q : ℤ) + (-2 : ℤ)) := by
      dsimp [m₀]; omega
    have hm₀_add : m₀ + 2 = e * q := by dsimp [m₀]; omega
    have hm₀_real : (m₀ : ℝ) = (e : ℝ) * (q : ℝ) + ((-2 : ℤ) : ℝ) := by
      have h1 : ((m₀ + 2 : ℕ) : ℝ) = ((e * q : ℕ) : ℝ) := by rw [hm₀_add]
      have hneg2 : ((-2 : ℤ) : ℝ) = -2 := by norm_num
      push_cast at h1 ⊢; linarith
    have hm₀_Icc : m₀ ∈ Finset.Icc 1 x := by
      refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
      exact Nat.cast_le.mp (hm₀_real ▸ hG.2.2)
    rw [← hm₀_eq, Finset.sum_eq_single m₀]
    · by_cases hgt : zHi (x : ℝ) g < (q : ℝ)
      · rw [if_pos ⟨hG.1, hgt, hm₀_real ▸ hG.2.1, hm₀_real ▸ hG.2.2, hm₀_add.symm⟩]
        dsimp only
        rw [if_pos hgt]
      · rw [if_neg (fun h => hgt h.2.1)]
        dsimp only
        rw [if_neg hgt]
    · intro m _ hmne
      rw [if_neg (fun h => hmne (by omega)), zero_mul]
    · intro hnot; exact absurd hm₀_Icc hnot
  · rw [if_neg hG, zero_mul]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg fun h => hG ?_, zero_mul]
    have hm_real : (m : ℝ) = (e : ℝ) * (q : ℝ) + ((-2 : ℤ) : ℝ) := by
      have h1 : ((e * q : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by rw [h.2.2.2.2]
      push_cast at h1 ⊢; linarith
    exact ⟨h.1, hm_real ▸ h.2.2.1, hm_real ▸ h.2.2.2.1⟩

open Classical in
private lemma sum_prime_vonMangoldt_Gtot_eq {x : ℕ} {g : ℝ} (hc : GoodCutoff (x : ℝ) g)
    {n : ℕ} {z u₀ : ℝ} (hzu₀ : z < u₀) (hu₀1 : 1 ≤ u₀) :
    (∑ m ∈ (Finset.Icc 1 x).filter Nat.Prime,
        ArithmeticFunction.vonMangoldt m * Rz z m * Gtot x g n u₀ m) =
      ∑ p ∈ (Finset.range (x + 1)).filter (fun p =>
          Nat.Prime p ∧ u₀ ≤ (p : ℝ) ∧
          ∃ e ∈ E_good_sep (x : ℝ) g n,
            ∃ q : ℕ, Nat.Prime q ∧ zHi (x : ℝ) g < (q : ℝ) ∧ p + 2 = e * q),
        Real.log (p : ℝ) := by
  classical
  set P_gs := (Finset.range (x + 1)).filter (fun p =>
    Nat.Prime p ∧ u₀ ≤ (p : ℝ) ∧
    ∃ e ∈ E_good_sep (x : ℝ) g n,
      ∃ q : ℕ, Nat.Prime q ∧ zHi (x : ℝ) g < (q : ℝ) ∧ p + 2 = e * q)
  have hsub : P_gs ⊆ (Finset.Icc 1 x).filter Nat.Prime := by
    intro p hp
    obtain ⟨hrng, hpr, _, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, Nat.lt_succ_iff.mp (Finset.mem_range.mp hrng)⟩, hpr⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hrng, hpr, hlo, hex⟩ := Finset.mem_filter.mp hp
    have hpx : (p : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hrng))
    have hRz : Rz z p = 1 := by
      unfold Rz
      rw [if_pos (Or.inr (by rw [hpr.minFac_eq]; linarith))]
    have hG : Gtot x g n u₀ p = 1 := by
      rw [Gtot_eq_ite hc u₀ p, if_pos ⟨hlo, hpx, hex⟩]
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpr, hRz, hG, mul_one, mul_one]
  · intro p hp hnot
    obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hp
    have hpx_nat : p ≤ x := (Finset.mem_Icc.mp hIcc).2
    have hG0 : Gtot x g n u₀ p = 0 := by
      rw [Gtot_eq_ite hc u₀ p]
      refine if_neg fun hcnd => hnot ?_
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpx_nat), hpr, hcnd.1, hcnd.2.2⟩
    rw [hG0, mul_zero]

/-! ### 2. Main theorem: two-sided asymptotic for `pi2b_good_sep x g j` -/

private lemma goodMassR_bounds (n : ℕ) : 0 ≤ goodMassR n ∧ goodMassR n ≤ 1 := by
  have hg0 : 0 ≤ goodMassR n := by
    unfold goodMassR goodMassQ
    have hq : (0 : ℚ) ≤ ∑ v ∈ (Vec n).filter isGoodVec, multWeightQ n v := by
      refine Finset.sum_nonneg fun v _ => ?_
      unfold multWeightQ
      refine mul_nonneg
        (div_nonneg (by exact_mod_cast (Nat.factorial_pos n).le)
          (Finset.prod_nonneg fun _ _ => by exact_mod_cast (Nat.factorial_pos _).le))
        (Finset.prod_nonneg fun i _ => pow_nonneg (wQ_nonneg i) _)
    exact_mod_cast hq
  exact ⟨hg0, by linarith [goodMassR_add_badMassR n, badMassR_nonneg n]⟩

set_option maxHeartbeats 1600000 in
/-- Two-sided asymptotic for the separated good-profile prime count `pi2b_good_sep x g j`
for every fixed `j ≥ 60` and `ε > 0`. -/
theorem pi2b_good_sep_asymptotic {j : ℕ} (hj : 60 ≤ j) {ε : ℝ} (hε : 0 < ε) :
    let g : ℝ := min (ε / (10000 * (j : ℝ) ^ 3)) (1 / 2000000)
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      GoodCutoff (x : ℝ) g ∧
      (goodMassR (j - 1) - ε / 4) * H2 j x ≤ (pi2b_good_sep x g j : ℝ) ∧
      (pi2b_good_sep x g j : ℝ) ≤ (goodMassR (j - 1) + ε / 4) * H2 j x := by
  classical
  intro g
  set n : ℕ := j - 1
  have hn59 : 59 ≤ n := by omega
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg0 : 0 < g := by dsimp [g]; positivity
  have hg_le : g ≤ 1 / 2000000 := min_le_right _ _
  have hg_eps : g ≤ ε / (10000 * (j : ℝ) ^ 3) := min_le_left _ _
  have h4ng : 4 * (n : ℝ) * g ≤ ε / 2000 := by
    have hn_le_j : (n : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega)
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
    have hj2 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := one_le_pow₀ hj1
    have h1 : 4 * (n : ℝ) * g ≤ 4 * (j : ℝ) * (ε / (10000 * (j : ℝ) ^ 3)) :=
      mul_le_mul (by linarith) hg_eps hg0.le (by positivity)
    have h2 : 4 * (j : ℝ) * (ε / (10000 * (j : ℝ) ^ 3)) = (ε / 2500) / (j : ℝ) ^ 2 := by
      field_simp; ring
    have h3 : (ε / 2500) / (j : ℝ) ^ 2 ≤ ε / 2500 := div_le_self (by positivity) hj2
    linarith
  have hC2 := C2_pos
  have hfac_n_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  obtain ⟨hgm0, hgm1⟩ := goodMassR_bounds n
  -- Small relative tolerances
  set δ₁ : ℝ := min (1 / 100) (ε / 600)
  have hδ₁0 : 0 < δ₁ := by positivity
  have hδ₁_100 : δ₁ ≤ 1 / 100 := min_le_left _ _
  have hδ₁_eps : δ₁ ≤ ε / 600 := min_le_right _ _
  set δ₂ : ℝ := min (1 / 4) (ε / 10)
  have hδ₂0 : 0 < δ₂ := by positivity
  have hδ₂_4 : δ₂ ≤ 1 / 4 := min_le_left _ _
  have hδ₂_eps : δ₂ ≤ ε / 10 := min_le_right _ _
  -- Collect required analytic inputs
  obtain ⟨X_gc, hXgc3, hgc⟩ := eventually_goodCutoff hg0 hg_le
  obtain ⟨X_cnt, hXcnt3, hcnt⟩ := prime_count_Ioc_asymptotic (n := n) hg0 hg_le hδ₁0
  obtain ⟨X_mass, hXmass3, hmass⟩ := sum_inv_E_good_sep_approx (n := n) hg0 hg_le hδ₁0
  obtain ⟨C_I, hCI0, X_I, hXI3, hTypeI⟩ :=
    perA_gen (1 - g) (by linarith) (by linarith) 5 (by norm_num) (-2 : ℤ) (by decide) ⟨-1, by decide⟩
  obtain ⟨C_v, hCv0, hVmass⟩ := Vmass71_lamJ_bounds
  obtain ⟨C_s, hCs0, X_s, hXs3, hSigma⟩ := Bset_cofactor_sigma (n := n) hg0 hg_le
  -- Collect the 12 sharp Type II parameters/constants across `r : Fin 12`
  have hII_all : ∀ r : Fin 12,
      ∃ p : ℝ × ℝ × ℝ, 2 ≤ p.1 ∧ 0 < p.2.1 ∧ 3 ≤ p.2.2 ∧
      ∀ x : ℝ, p.2.2 ≤ x →
        ∀ lam : ℕ → ℝ, Fam71 x (kThr r) lam p.1 (thetaR r) →
        ∀ u₀ v₀ : ℝ, 4 * x ^ (3 / 4 : ℝ) ≤ u₀ → u₀ ≤ v₀ → v₀ ≤ x →
        ∀ c : ℕ → ℝ, (∀ w, 0 ≤ c w ∧ c w ≤ 1) →
        ∀ ς : ℝ, 0 ≤ ς →
          (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q →
            ∑ q ∈ Finset.Icc 1 (Nat.floor Q), (c q) ^ 2 ≤ ς ^ 2 * Q) →
          |T3 (Nat.floor x) (Real.exp (Real.log x ^ (1 - g))) (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ))
              (Fconst (-2 : ℤ) (kThr r) lam c u₀ v₀)| ≤
            p.2.1 * x * Real.log x ^ (-(1 / 2 : ℝ) - g) * (ς + 1 / Real.log x) *
              Real.log (Real.log x) := by
    intro r
    obtain ⟨B_r, hBr, C_r, hCr, x_r, hxr, hT⟩ := sharpTypeII_for_r r hg0 hg_le
    exact ⟨(B_r, C_r, x_r), hBr, hCr, hxr, hT⟩
  choose pII hpB hpC hpX hTII using hII_all
  set B_max : ℝ := ∑ r : Fin 12, (pII r).1
  set C_II : ℝ := ∑ r : Fin 12, (pII r).2.1
  set X_II : ℝ := ∑ r : Fin 12, (pII r).2.2
  have hB_le : ∀ r : Fin 12, (pII r).1 ≤ B_max := fun r =>
    Finset.single_le_sum (f := fun s : Fin 12 => (pII s).1)
      (fun s _ => by linarith [hpB s]) (Finset.mem_univ r)
  have hC_le : ∀ r : Fin 12, (pII r).2.1 ≤ C_II := fun r =>
    Finset.single_le_sum (f := fun s : Fin 12 => (pII s).2.1)
      (fun s _ => (hpC s).le) (Finset.mem_univ r)
  have hX_le : ∀ r : Fin 12, (pII r).2.2 ≤ X_II := fun r =>
    Finset.single_le_sum (f := fun s : Fin 12 => (pII s).2.2)
      (fun s _ => by linarith [hpX s]) (Finset.mem_univ r)
  have hCII_pos : 0 < C_II := lt_of_lt_of_le (hpC ⟨0, by decide⟩) (hC_le ⟨0, by decide⟩)
  set N_v : ℕ := ((Vec n).filter isGoodVec).card
  set K_II : ℝ := ((N_v : ℝ) * (max C_v 1) ^ 18 * (2 : ℝ) ^ 18 * C_II * (C_s + 1)) *
    (Nat.factorial n : ℝ) / (2 * C2)
  have hKII_nn : 0 ≤ K_II := by positivity
  -- Eventually in `L = Real.log x`:
  have hev_L : ∀ᶠ L : ℝ in atTop,
      Real.exp 10 ≤ L ∧
      B_max ≤ Real.log L ∧
      (n : ℝ) * L ^ (1 - 2 * g) ≤ L / 10 ∧
      Real.log 4 + 2 * Real.log L ≤ L / 4 ∧
      L ^ (1 - g) + 2 * Real.log L < L ∧
      2 * Real.log L ≤ δ₂ * L ∧
      (4 + 2 * (3 : ℝ) ^ n / δ₁) ≤ Real.exp ((Real.log L) ^ 2) ∧
      (C_I * 2 * (Nat.factorial n : ℝ) / (2 * C2)) ≤ (ε / 100) * L ^ 4 ∧
      K_II * (Real.log L) ^ 19 ≤ (ε / 100) * L ^ g ∧
      4 * L ^ 2 * (Nat.factorial n : ℝ) / (2 * C2) ≤ (ε / 100) * Real.exp (L / 2) := by
    have e1 := eventually_ge_atTop (Real.exp 10)
    have e2 := Real.tendsto_log_atTop.eventually_ge_atTop B_max
    have e3 : ∀ᶠ L : ℝ in atTop, (n : ℝ) * L ^ (1 - 2 * g) ≤ L / 10 := by
      have h1 := (tendsto_rpow_atTop (show 0 < 2 * g by linarith)).eventually_ge_atTop (10 * (n : ℝ))
      filter_upwards [h1, eventually_ge_atTop (1 : ℝ)] with L hL hL1
      have hL0 : 0 < L := by linarith
      have hmul : 10 * (n : ℝ) * L ^ (1 - 2 * g) ≤ L := by
        calc 10 * (n : ℝ) * L ^ (1 - 2 * g) ≤ L ^ (2 * g) * L ^ (1 - 2 * g) :=
              mul_le_mul_of_nonneg_right hL (by positivity)
          _ = L ^ (2 * g + (1 - 2 * g)) := (Real.rpow_add hL0 _ _).symm
          _ = L := by norm_num
      linarith
    have e4 : ∀ᶠ L : ℝ in atTop, Real.log 4 + 2 * Real.log L ≤ L / 4 := by
      have h1 : ∀ᶠ L : ℝ in atTop, Real.log L ≤ L ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
        exact Real.log_le_rpow_div (by linarith) (by norm_num)
      have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop (32 : ℝ)
      have h3 := eventually_ge_atTop (8 * Real.log 4)
      filter_upwards [h1, h2, h3, eventually_ge_atTop (1 : ℝ)] with L a1 a2 a3 hL1
      have hL0 : 0 < L := by linarith
      have hsq : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by rw [← Real.rpow_add hL0]; norm_num
      have hA : 2 * Real.log L ≤ L / 8 := by
        have : 32 * L ^ (1 / 2 : ℝ) ≤ L := by
          calc 32 * L ^ (1 / 2 : ℝ) ≤ L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right a2 (by positivity)
            _ = L := hsq
        linarith
      linarith
    have e5 : ∀ᶠ L : ℝ in atTop, L ^ (1 - g) + 2 * Real.log L < L := by
      have h1 := (tendsto_rpow_atTop hg0).eventually_ge_atTop (4 : ℝ)
      filter_upwards [h1, e4, eventually_ge_atTop (4 : ℝ)] with L hL h4 hL4
      have hL0 : 0 < L := by linarith
      have hA : 4 * L ^ (1 - g) ≤ L := by
        calc 4 * L ^ (1 - g) ≤ L ^ g * L ^ (1 - g) :=
              mul_le_mul_of_nonneg_right hL (by positivity)
          _ = L ^ (g + (1 - g)) := (Real.rpow_add hL0 _ _).symm
          _ = L := by norm_num
      have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      linarith
    have e6 : ∀ᶠ L : ℝ in atTop, 2 * Real.log L ≤ δ₂ * L := by
      have h1 : ∀ᶠ L : ℝ in atTop, Real.log L ≤ L ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
        exact Real.log_le_rpow_div (by linarith) (by norm_num)
      have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop (4 / δ₂)
      filter_upwards [h1, h2, eventually_ge_atTop (1 : ℝ)] with L a1 a2 hL1
      have hL0 : 0 < L := by linarith
      have hsq : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by rw [← Real.rpow_add hL0]; norm_num
      have hm := mul_le_mul_of_nonneg_left a2 hδ₂0.le
      rw [mul_div_cancel₀ _ hδ₂0.ne'] at hm
      calc 2 * Real.log L ≤ 4 * L ^ (1 / 2 : ℝ) := by linarith
        _ ≤ (δ₂ * L ^ (1 / 2 : ℝ)) * L ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hm (by positivity)
        _ = δ₂ * L := by rw [mul_assoc, hsq]
    have e7 : ∀ᶠ L : ℝ in atTop, (4 + 2 * (3 : ℝ) ^ n / δ₁) ≤ Real.exp ((Real.log L) ^ 2) := by
      filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max (4 + 2 * (3 : ℝ) ^ n / δ₁) 1)] with L hL
      have h1 : 1 ≤ Real.log L := (le_max_right _ _).trans hL
      have h2 : 4 + 2 * (3 : ℝ) ^ n / δ₁ ≤ Real.log L := (le_max_left _ _).trans hL
      have h3 : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
      linarith [Real.add_one_le_exp ((Real.log L) ^ 2)]
    have e8 : ∀ᶠ L : ℝ in atTop, (C_I * 2 * (Nat.factorial n : ℝ) / (2 * C2)) ≤ (ε / 100) * L ^ 4 := by
      set M := (C_I * 2 * (Nat.factorial n : ℝ) / (2 * C2)) / (ε / 100)
      filter_upwards [eventually_ge_atTop (max M 1)] with L hL
      have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
      have hLM : M ≤ L := (le_max_left _ _).trans hL
      have hLpow : L ≤ L ^ 4 := by
        calc L = L ^ 1 := (pow_one L).symm
          _ ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
      have h1 := (div_le_iff₀ (show 0 < ε / 100 by positivity)).mp (hLM.trans hLpow)
      linarith
    have e9 : ∀ᶠ L : ℝ in atTop, K_II * (Real.log L) ^ 19 ≤ (ε / 100) * L ^ g := by
      set α : ℝ := g / 38
      have hα0 : 0 < α := by positivity
      set M : ℝ := K_II * (1 / α) ^ 19 / (ε / 100)
      have h1 := (tendsto_rpow_atTop (show 0 < g / 2 by positivity)).eventually_ge_atTop M
      filter_upwards [h1, eventually_ge_atTop (1 : ℝ)] with L hL hL1
      have hL0 : 0 < L := by linarith
      have hlog : Real.log L ≤ L ^ α / α := Real.log_le_rpow_div hL0.le hα0
      have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
      have hpow19 : (Real.log L) ^ 19 ≤ (1 / α) ^ 19 * L ^ (g / 2) := by
        have hA : (Real.log L) ^ 19 ≤ (L ^ α / α) ^ 19 := pow_le_pow_left₀ hlog0 hlog 19
        have hB : (L ^ α / α) ^ 19 = (1 / α) ^ 19 * (L ^ α) ^ 19 := by
          rw [div_pow, one_div, inv_pow]; ring
        have hC : (L ^ α) ^ 19 = L ^ (g / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
          congr 1; dsimp [α]; ring
        rw [hB, hC] at hA; exact hA
      have hmul := mul_le_mul_of_nonneg_left hL (show 0 ≤ ε / 100 by positivity)
      have hEq : (ε / 100) * M = K_II * (1 / α) ^ 19 := by dsimp [M]; field_simp
      rw [hEq] at hmul
      have hLg : L ^ (g / 2) * L ^ (g / 2) = L ^ g := by
        rw [← Real.rpow_add hL0]; congr 1; ring
      calc K_II * (Real.log L) ^ 19
          ≤ K_II * ((1 / α) ^ 19 * L ^ (g / 2)) := mul_le_mul_of_nonneg_left hpow19 hKII_nn
        _ = (K_II * (1 / α) ^ 19) * L ^ (g / 2) := by ring
        _ ≤ ((ε / 100) * L ^ (g / 2)) * L ^ (g / 2) := mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = (ε / 100) * (L ^ (g / 2) * L ^ (g / 2)) := by ring
        _ = (ε / 100) * L ^ g := by rw [hLg]
    have e10 : ∀ᶠ L : ℝ in atTop,
        4 * L ^ 2 * (Nat.factorial n : ℝ) / (2 * C2) ≤ (ε / 100) * Real.exp (L / 2) := by
      set K : ℝ := 4 * (Nat.factorial n : ℝ) / (2 * C2) / (ε / 100)
      filter_upwards [eventually_ge_atTop (max (48 * K) 1)] with L hL
      have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
      have hLK : 48 * K ≤ L := (le_max_left _ _).trans hL
      have hexp := Real.pow_div_factorial_le_exp (L / 2) (by linarith) 3
      have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
      rw [hfac3] at hexp
      have hKL : K * L ^ 2 ≤ (L / 2) ^ 3 / 6 := by
        have h1 : 48 * K * L ^ 2 ≤ L ^ 3 := by nlinarith [sq_nonneg L]
        have h2 : (L / 2) ^ 3 / 6 = L ^ 3 / 48 := by ring
        linarith
      have h3 := mul_le_mul_of_nonneg_left (hKL.trans hexp) (show 0 ≤ ε / 100 by positivity)
      have hEq : (ε / 100) * (K * L ^ 2) = 4 * L ^ 2 * (Nat.factorial n : ℝ) / (2 * C2) := by
        dsimp [K]; field_simp
      linarith
    filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] with L a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hev_L
  set X_all : ℝ := max (max (max X_gc X_cnt) (max X_mass X_I))
    (max (max X_s X_II) (max 16 (Real.exp (max L₀ 20))))
  refine ⟨Nat.ceil X_all, fun x hx_nat => ?_⟩
  have hx_all : X_all ≤ (x : ℝ) := (Nat.le_ceil X_all).trans (Nat.cast_le.mpr hx_nat)
  have hx_gc : X_gc ≤ (x : ℝ) := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hx_all
  have hx_cnt : X_cnt ≤ (x : ℝ) := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hx_all
  have hx_mass : X_mass ≤ (x : ℝ) := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hx_all
  have hx_I : X_I ≤ (x : ℝ) := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hx_all
  have hx_s : X_s ≤ (x : ℝ) := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hx_all
  have hx_II : X_II ≤ (x : ℝ) := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hx_all
  have hx16r : (16 : ℝ) ≤ (x : ℝ) := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx_all
  have hx16 : 16 ≤ x := Nat.cast_le.mp hx16r
  have hx_exp : Real.exp (max L₀ 20) ≤ (x : ℝ) :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx_all
  have hx0 : (0 : ℝ) < (x : ℝ) := by linarith
  have hc : GoodCutoff (x : ℝ) g := hgc (x : ℝ) hx_gc
  refine ⟨hc, ?_⟩
  set L : ℝ := Real.log (x : ℝ)
  set L₂ : ℝ := Real.log L
  have hL_ge : max L₀ 20 ≤ L := (Real.le_log_iff_exp_le hx0).mpr hx_exp
  obtain ⟨hLe10, hBmax_le, hn_L10, hlog4_L4, hz_lt_u0_log, h2L2_le, hzMin_big,
    hCI_small, hKII_small, hpsi_small⟩ := hL₀ L ((le_max_left _ _).trans hL_ge)
  have hL20 : 20 ≤ L := (le_max_right _ _).trans hL_ge
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL2_10 : 10 ≤ L₂ := by
    dsimp [L₂]; rw [Real.le_log_iff_exp_le hLpos]; exact hLe10
  have hL2_pos : 0 < L₂ := by linarith
  have hL2_1 : 1 ≤ L₂ := by linarith
  have hH2_pos : 0 < H2 j x := H2_pos hx16
  have hH2L_eq : H2 j x * L = 2 * C2 * (x : ℝ) * L₂ ^ n / ((Nat.factorial n : ℝ) * L) := by
    unfold H2; dsimp only [L, L₂, n]; field_simp
  have hH2L_pos : 0 < H2 j x * L := mul_pos hH2_pos hLpos
  -- Common parameters `u₀ = x / L^2`, `z = exp(L^(1 - g))`, `U = x^(1/10)`.
  set u₀ : ℝ := (x : ℝ) / L ^ 2
  set z : ℝ := Real.exp (L ^ (1 - g))
  set U : ℝ := (x : ℝ) ^ (1 / 10 : ℝ)
  have hU1 : 1 ≤ U := Real.one_le_rpow (by linarith) (by norm_num)
  have hu₀_le_x : u₀ ≤ (x : ℝ) := div_le_self hx0.le (by nlinarith)
  have h4x34_le_u₀ : 4 * (x : ℝ) ^ (3 / 4 : ℝ) ≤ u₀ := by
    have h1 : 4 * L ^ 2 ≤ (x : ℝ) ^ (1 / 4 : ℝ) := by
      have hlog4_L4' : Real.log 4 + ((2 : ℕ) : ℝ) * Real.log L ≤ L / 4 := by
        norm_num; exact hlog4_L4
      have hexp := Real.exp_le_exp.mpr hlog4_L4'
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4),
        Real.exp_nat_mul, Real.exp_log hLpos] at hexp
      rw [Real.rpow_def_of_pos hx0]
      have : L * (1 / 4 : ℝ) = L / 4 := by ring
      rwa [this]
    have hsplit : (x : ℝ) ^ (3 / 4 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) = (x : ℝ) := by
      rw [← Real.rpow_add hx0]; norm_num
    rw [le_div_iff₀ (by positivity : 0 < L ^ 2)]
    calc 4 * (x : ℝ) ^ (3 / 4 : ℝ) * L ^ 2
        = (x : ℝ) ^ (3 / 4 : ℝ) * (4 * L ^ 2) := by ring
      _ ≤ (x : ℝ) ^ (3 / 4 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hx0 _).le
      _ = (x : ℝ) := hsplit
  have hU_lt_u₀ : U < u₀ := by
    have h1 : U ≤ (x : ℝ) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hpos : 0 < (x : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
    linarith
  have hu₀1 : 1 ≤ u₀ := by linarith
  have hz_lt_u₀ : z < u₀ := by
    have hz_log' : L ^ (1 - g) + ((2 : ℕ) : ℝ) * Real.log L < L := by
      norm_num; exact hz_lt_u0_log
    have hexp := Real.exp_lt_exp.mpr hz_log'
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hLpos, Real.exp_log hx0] at hexp
    exact (lt_div_iff₀ (by positivity : 0 < L ^ 2)).mpr hexp
  have hzn : (zHi (x : ℝ) g) ^ n ≤ (x : ℝ) ^ (1 / 10 : ℝ) := by
    calc (zHi (x : ℝ) g) ^ n
        ≤ (Real.exp (L ^ (1 - 2 * g))) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le hc.hzHi_le_exp n
      _ = Real.exp ((n : ℝ) * L ^ (1 - 2 * g)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (L / 10) := Real.exp_le_exp.mpr hn_L10
      _ = (x : ℝ) ^ (1 / 10 : ℝ) := by rw [Real.rpow_def_of_pos hx0]; congr 1; ring
  have hzn_le_x : (zHi (x : ℝ) g) ^ n ≤ (x : ℝ) := by
    have h1 : (x : ℝ) ^ (1 / 10 : ℝ) ≤ (x : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at h1
    exact hzn.trans h1
  -- Master Vaughan decomposition summed over all `(v, J)`!
  set T3_tot : ℝ := ∑ v ∈ (Vec n).filter isGoodVec,
    if hgv : isGoodVec v then
      ∑ J ∈ ValidChain L (canonIdx v hgv),
        Vmass71 (kThr (canonIdx v hgv)) (lamJ (x : ℝ) J) *
          T3 x z U U (Fconst (-2 : ℤ) (kThr (canonIdx v hgv)) (lamJ (x : ℝ) J)
            (cCofactor (x : ℝ) g n v (canonIdx v hgv) J) u₀ (x : ℝ))
    else 0
  set W : ℝ → ℝ := fun t => if zHi (x : ℝ) g < t then (1 : ℝ) else 0
  set T12_tot : ℝ := ∑ e ∈ E_good_sep (x : ℝ) g n,
    ∑ q ∈ rng (x : ℝ) (-2 : ℤ),
      Gw (-2 : ℤ) W (fun _ => u₀) (fun _ => (x : ℝ)) e q *
        Phi z U U (Int.toNat ((e : ℤ) * (q : ℤ) + (-2 : ℤ)))
  have hvaughan_master :
      (∑ m ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt m * Rz z m * Gtot x g n u₀ m) =
        T12_tot + T3_tot := by
    have hper : ∀ v ∈ (Vec n).filter isGoodVec,
        (if hgv : isGoodVec v then
          ∑ J ∈ ValidChain L (canonIdx v hgv),
            Vmass71 (kThr (canonIdx v hgv)) (lamJ (x : ℝ) J) *
              (∑ m ∈ Finset.Icc 1 x,
                ArithmeticFunction.vonMangoldt m * Rz z m *
                  Fconst (-2 : ℤ) (kThr (canonIdx v hgv)) (lamJ (x : ℝ) J)
                    (cCofactor (x : ℝ) g n v (canonIdx v hgv) J) u₀ (x : ℝ) m)
        else 0) =
        (if hgv : isGoodVec v then
          ∑ J ∈ ValidChain L (canonIdx v hgv),
            Vmass71 (kThr (canonIdx v hgv)) (lamJ (x : ℝ) J) *
              (∑ m ∈ Finset.Icc 1 x,
                Fconst (-2 : ℤ) (kThr (canonIdx v hgv)) (lamJ (x : ℝ) J)
                  (cCofactor (x : ℝ) g n v (canonIdx v hgv) J) u₀ (x : ℝ) m *
                  Phi z U U m)
        else 0) +
        (if hgv : isGoodVec v then
          ∑ J ∈ ValidChain L (canonIdx v hgv),
            Vmass71 (kThr (canonIdx v hgv)) (lamJ (x : ℝ) J) *
              T3 x z U U (Fconst (-2 : ℤ) (kThr (canonIdx v hgv)) (lamJ (x : ℝ) J)
                (cCofactor (x : ℝ) g n v (canonIdx v hgv) J) u₀ (x : ℝ))
        else 0) := by
      intro v _
      by_cases hgv : isGoodVec v
      · simp only [hgv, ↓reduceDIte]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun J _ => ?_
        set F := Fconst (-2 : ℤ) (kThr (canonIdx v hgv)) (lamJ (x : ℝ) J)
          (cCofactor (x : ℝ) g n v (canonIdx v hgv) J) u₀ (x : ℝ)
        have hFsupp : ∀ m, F m ≠ 0 → U < (m : ℝ) ∧ 1 ≤ m ∧ m ≤ x := by
          intro m hm
          have hwin : u₀ ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x : ℝ) := by
            by_contra hnot
            exact hm (by unfold F Fconst; exact if_neg hnot)
          exact ⟨lt_of_lt_of_le hU_lt_u₀ hwin.1,
            Nat.cast_le.mp (hu₀1.trans hwin.1), Nat.cast_le.mp hwin.2⟩
        have hvr := vaughanRough x z U U hU1 hU1 F hFsupp
        have ht12 := T1_sub_T2_eq x z U U F (fun m hm => ⟨(hFsupp m hm).2.1, (hFsupp m hm).2.2⟩)
        rw [hvr, ht12, mul_add]
      · simp only [hgv, ↓reduceDIte, add_zero]
    have hL_rew : (∑ m ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt m * Rz z m * Gtot x g n u₀ m) =
        ∑ v ∈ (Vec n).filter isGoodVec,
          if hgv : isGoodVec v then
            ∑ J ∈ ValidChain L (canonIdx v hgv),
              Vmass71 (kThr (canonIdx v hgv)) (lamJ (x : ℝ) J) *
                (∑ m ∈ Finset.Icc 1 x,
                  ArithmeticFunction.vonMangoldt m * Rz z m *
                    Fconst (-2 : ℤ) (kThr (canonIdx v hgv)) (lamJ (x : ℝ) J)
                      (cCofactor (x : ℝ) g n v (canonIdx v hgv) J) u₀ (x : ℝ) m)
          else 0 := by
      have h1 : ∀ m ∈ Finset.Icc 1 x,
          ArithmeticFunction.vonMangoldt m * Rz z m * Gtot x g n u₀ m =
          ∑ v ∈ (Vec n).filter isGoodVec,
            if hgv : isGoodVec v then
              ∑ J ∈ ValidChain L (canonIdx v hgv),
                ArithmeticFunction.vonMangoldt m * Rz z m *
                  (Vmass71 (kThr (canonIdx v hgv)) (lamJ (x : ℝ) J) *
                    Fconst (-2 : ℤ) (kThr (canonIdx v hgv)) (lamJ (x : ℝ) J)
                      (cCofactor (x : ℝ) g n v (canonIdx v hgv) J) u₀ (x : ℝ) m)
            else 0 := by
        intro m _
        rw [← sum_Vmass71_Fconst_eq_Gtot hc hzn_le_x u₀ m, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hgv : isGoodVec v
        · simp only [hgv, ↓reduceDIte, Finset.mul_sum, L]
        · simp only [hgv, ↓reduceDIte, mul_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hgv : isGoodVec v
      · simp only [hgv, ↓reduceDIte]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      · simp only [hgv, ↓reduceDIte, Finset.sum_const_zero]
    have hR_rew : T12_tot =
        ∑ v ∈ (Vec n).filter isGoodVec,
          if hgv : isGoodVec v then
            ∑ J ∈ ValidChain L (canonIdx v hgv),
              Vmass71 (kThr (canonIdx v hgv)) (lamJ (x : ℝ) J) *
                (∑ m ∈ Finset.Icc 1 x,
                  Fconst (-2 : ℤ) (kThr (canonIdx v hgv)) (lamJ (x : ℝ) J)
                    (cCofactor (x : ℝ) g n v (canonIdx v hgv) J) u₀ (x : ℝ) m *
                    Phi z U U m)
          else 0 := by
      rw [show T12_tot = ∑ m ∈ Finset.Icc 1 x, Gtot x g n u₀ m * Phi z U U m from
        (sum_Gtot_mul_eq_TypeI hu₀1 (Phi z U U)).symm]
      have h1 : ∀ m ∈ Finset.Icc 1 x,
          Gtot x g n u₀ m * Phi z U U m =
          ∑ v ∈ (Vec n).filter isGoodVec,
            if hgv : isGoodVec v then
              ∑ J ∈ ValidChain L (canonIdx v hgv),
                (Vmass71 (kThr (canonIdx v hgv)) (lamJ (x : ℝ) J) *
                  Fconst (-2 : ℤ) (kThr (canonIdx v hgv)) (lamJ (x : ℝ) J)
                    (cCofactor (x : ℝ) g n v (canonIdx v hgv) J) u₀ (x : ℝ) m) *
                  Phi z U U m
            else 0 := by
        intro m _
        rw [← sum_Vmass71_Fconst_eq_Gtot hc hzn_le_x u₀ m, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hgv : isGoodVec v
        · simp only [hgv, ↓reduceDIte, Finset.sum_mul, L]
        · simp only [hgv, ↓reduceDIte, zero_mul]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hgv : isGoodVec v
      · simp only [hgv, ↓reduceDIte]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      · simp only [hgv, ↓reduceDIte, Finset.sum_const_zero]
    rw [hL_rew, Finset.sum_congr rfl hper, Finset.sum_add_distrib, ← hR_rew]
  -- Piece 1: Bound the non-prime LHS contribution
  set P_gs := (Finset.range (x + 1)).filter (fun p =>
    Nat.Prime p ∧ u₀ ≤ (p : ℝ) ∧
    ∃ e ∈ E_good_sep (x : ℝ) g n,
      ∃ q : ℕ, Nat.Prime q ∧ zHi (x : ℝ) g < (q : ℝ) ∧ p + 2 = e * q)
  have hLHS_split :
      (∑ m ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt m * Rz z m * Gtot x g n u₀ m) -
        (∑ p ∈ P_gs, Real.log (p : ℝ)) =
      ∑ m ∈ (Finset.Icc 1 x).filter (fun m => ¬ Nat.Prime m),
        ArithmeticFunction.vonMangoldt m * Rz z m * Gtot x g n u₀ m := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 x) Nat.Prime,
      sum_prime_vonMangoldt_Gtot_eq hc hz_lt_u₀ hu₀1]
    have hPeq : ((Finset.range (x + 1)).filter (fun p =>
          Nat.Prime p ∧ u₀ ≤ (p : ℝ) ∧
          ∃ e ∈ E_good_sep (x : ℝ) g n,
            ∃ q : ℕ, Nat.Prime q ∧ zHi (x : ℝ) g < (q : ℝ) ∧ p + 2 = e * q)) = P_gs := by
      ext p; simp only [P_gs, Finset.mem_filter]
    rw [hPeq]
    ring
  have hnonprime_bd :
      0 ≤ (∑ m ∈ (Finset.Icc 1 x).filter (fun m => ¬ Nat.Prime m),
          ArithmeticFunction.vonMangoldt m * Rz z m * Gtot x g n u₀ m) ∧
      (∑ m ∈ (Finset.Icc 1 x).filter (fun m => ¬ Nat.Prime m),
          ArithmeticFunction.vonMangoldt m * Rz z m * Gtot x g n u₀ m) ≤
        (ε / 100) * (H2 j x * L) := by
    constructor
    · refine Finset.sum_nonneg fun m _ => mul_nonneg (mul_nonneg
        ArithmeticFunction.vonMangoldt_nonneg (rz_nonneg z m)) (Gtot_bounds hc u₀ m).1
    · have hle_psi :
          (∑ m ∈ (Finset.Icc 1 x).filter (fun m => ¬ Nat.Prime m),
            ArithmeticFunction.vonMangoldt m * Rz z m * Gtot x g n u₀ m) ≤
          Chebyshev.psi (x : ℝ) - Chebyshev.theta (x : ℝ) := by
        have hfl := sum_nonprime_vonMangoldt (x : ℝ)
        rw [Nat.floor_natCast] at hfl
        rw [← hfl]
        refine Finset.sum_le_sum fun m _ => ?_
        have hRz1 : Rz z m ≤ 1 := by unfold Rz; split_ifs <;> norm_num
        have hG1 : Gtot x g n u₀ m ≤ 1 := (Gtot_bounds hc u₀ m).2
        have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt m := ArithmeticFunction.vonMangoldt_nonneg
        calc ArithmeticFunction.vonMangoldt m * Rz z m * Gtot x g n u₀ m
            ≤ ArithmeticFunction.vonMangoldt m * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hRz1 hΛ0) hG1 (Gtot_bounds hc u₀ m).1 (by linarith)
          _ = ArithmeticFunction.vonMangoldt m := by ring
      have hpsitheta := Conjectures.Goldbach.ExplicitPsiSubTheta (x : ℝ) (by linarith)
      dsimp only at hpsitheta
      have hlog4_le2 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
      have hx3_le_x2 : (x : ℝ) ^ (1 / 3 : ℝ) ≤ Real.sqrt (x : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hsqrt_eq : Real.sqrt (x : ℝ) = (x : ℝ) / Real.exp (L / 2) := by
        rw [Real.sqrt_eq_rpow, eq_div_iff (Real.exp_pos _).ne', Real.rpow_def_of_pos hx0, ← Real.exp_add]
        have : L * (1 / 2 : ℝ) + L / 2 = L := by ring
        rw [this, Real.exp_log hx0]
      have h4sqrtL : Real.log 4 * Real.sqrt (x : ℝ) + 2 * (x : ℝ) ^ (1 / 3 : ℝ) * L ≤
          4 * Real.sqrt (x : ℝ) * L := by
        have h1 : Real.log 4 * Real.sqrt (x : ℝ) ≤ 2 * Real.sqrt (x : ℝ) * L := by
          have : Real.log 4 ≤ 2 * L := by linarith
          exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _) |>.trans_eq (by ring)
        have h2 : 2 * (x : ℝ) ^ (1 / 3 : ℝ) * L ≤ 2 * Real.sqrt (x : ℝ) * L :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx3_le_x2 (by norm_num)) hLpos.le
        linarith
      have hL2n1 : (1 : ℝ) ≤ L₂ ^ n := one_le_pow₀ hL2_1
      have h4_le : 4 * Real.sqrt (x : ℝ) * L ≤ (ε / 100) * (H2 j x * L) := by
        rw [hsqrt_eq, hH2L_eq]
        have h1 : 4 * ((x : ℝ) / Real.exp (L / 2)) * L ≤
            (ε / 100) * (2 * C2 * (x : ℝ) / ((Nat.factorial n : ℝ) * L)) := by
          have hmul := mul_le_mul_of_nonneg_right hpsi_small (show 0 ≤ (x : ℝ) / (L * Real.exp (L / 2)) by positivity)
          have hl : 4 * L ^ 2 * (Nat.factorial n : ℝ) / (2 * C2) * ((x : ℝ) / (L * Real.exp (L / 2))) =
              (4 * ((x : ℝ) / Real.exp (L / 2)) * L) * ((Nat.factorial n : ℝ) / (2 * C2)) := by
            field_simp
          have hr : (ε / 100) * Real.exp (L / 2) * ((x : ℝ) / (L * Real.exp (L / 2))) =
              (ε / 100) * (2 * C2 * (x : ℝ) / ((Nat.factorial n : ℝ) * L)) *
                ((Nat.factorial n : ℝ) / (2 * C2)) := by
            field_simp
          rw [hl, hr] at hmul
          exact le_of_mul_le_mul_right hmul (by positivity)
        have h2 : (ε / 100) * (2 * C2 * (x : ℝ) / ((Nat.factorial n : ℝ) * L)) ≤
            (ε / 100) * (2 * C2 * (x : ℝ) * L₂ ^ n / ((Nat.factorial n : ℝ) * L)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have := mul_le_mul_of_nonneg_left hL2n1 (show 0 ≤ 2 * C2 * (x : ℝ) by positivity)
          linarith
        exact h1.trans h2
      exact hle_psi.trans (hpsitheta.2.trans (h4sqrtL.trans h4_le))
  -- Piece 2: Type I main term `M_I` and error `|T12_tot - M_I|`
  set M_I : ℝ := ∑ e ∈ E_good_sep (x : ℝ) g n,
    Sa (-2 : ℤ) e * ∑ q ∈ rng (x : ℝ) (-2 : ℤ),
      Gw (-2 : ℤ) W (fun _ => u₀) (fun _ => (x : ℝ)) e q
  have hmass_x := (hmass (x : ℝ) hx_mass).2
  have hsum_E_le2 : ∑ e ∈ E_good_sep (x : ℝ) g n, (1 : ℝ) / (e : ℝ) ≤
      2 * L₂ ^ n / (Nat.factorial n : ℝ) := by
    refine hmass_x.2.trans (div_le_div_of_nonneg_right ?_ hfac_n_pos.le)
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hL2_pos.le n)
  have hTypeI_err : |T12_tot - M_I| ≤ (ε / 100) * (H2 j x * L) := by
    have hdiff : T12_tot - M_I = ∑ e ∈ E_good_sep (x : ℝ) g n,
        ∑ q ∈ rng (x : ℝ) (-2 : ℤ),
          Gw (-2 : ℤ) W (fun _ => u₀) (fun _ => (x : ℝ)) e q *
            (Phi z U U (Int.toNat ((e : ℤ) * (q : ℤ) + (-2 : ℤ))) - Sa (-2 : ℤ) e) := by
      dsimp [T12_tot, M_I]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hdiff]
    have hW01 : ∀ t, 0 ≤ W t ∧ W t ≤ 1 := fun t => by dsimp [W]; split_ifs <;> norm_num
    have hWmono : ∀ s t, s ≤ t → W s ≤ W t := fun s t hst => by
      dsimp [W]; split_ifs <;> linarith
    have hper_e : ∀ e ∈ E_good_sep (x : ℝ) g n,
        |∑ q ∈ rng (x : ℝ) (-2 : ℤ),
            Gw (-2 : ℤ) W (fun _ => u₀) (fun _ => (x : ℝ)) e q *
              (Phi z U U (Int.toNat ((e : ℤ) * (q : ℤ) + (-2 : ℤ))) - Sa (-2 : ℤ) e)| ≤
          C_I * (x : ℝ) * L ^ (-5 : ℝ) / (e : ℝ) := by
      intro e he
      have heAll := (Finset.mem_filter.mp he).1
      obtain ⟨heIcc, hsq, hcard, hsub⟩ := Finset.mem_filter.mp heAll
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp heIcc).1
      have hcop : Nat.Coprime e (-2 : ℤ).natAbs := by
        change Nat.Coprime e 2
        refine (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => ?_).symm
        have h2mem : 2 ∈ e.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, by omega⟩
        have hgt := ((allCellPrimes_mem_iff hc).mp (hsub h2mem)).2.1
        norm_num at hgt
        linarith [hc.hzMin_gt_three]
      have hp_le_z : ∀ p ∈ e.primeFactors, (p : ℝ) ≤ z := by
        intro p hp
        have hp_zHi := ((allCellPrimes_mem_iff hc).mp (hsub hp)).2.2
        have hpow : L ^ (1 - 2 * g) ≤ L ^ (1 - g) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        exact hp_zHi.trans (hc.hzHi_le_exp.trans (Real.exp_le_exp.mpr hpow))
      have he_le_U : (e : ℝ) ≤ U := by
        calc (e : ℝ) = ∏ p ∈ e.primeFactors, (p : ℝ) := by
              conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
              exact Nat.cast_prod _ _
          _ ≤ ∏ _p ∈ e.primeFactors, zHi (x : ℝ) g := Finset.prod_le_prod₀ (fun _ _ => by positivity)
                (fun p hp => ((allCellPrimes_mem_iff hc).mp (hsub hp)).2.2)
          _ = (zHi (x : ℝ) g) ^ n := by rw [Finset.prod_const, hcard]
          _ ≤ U := hzn
      exact hTypeI (x : ℝ) hx_I W (fun _ => u₀) (fun _ => (x : ℝ)) hW01 hWmono
        e he1 hcop hp_le_z he_le_U h4x34_le_u₀ hu₀_le_x le_rfl
    calc |∑ e ∈ E_good_sep (x : ℝ) g n,
            ∑ q ∈ rng (x : ℝ) (-2 : ℤ),
              Gw (-2 : ℤ) W (fun _ => u₀) (fun _ => (x : ℝ)) e q *
                (Phi z U U (Int.toNat ((e : ℤ) * (q : ℤ) + (-2 : ℤ))) - Sa (-2 : ℤ) e)|
        ≤ ∑ e ∈ E_good_sep (x : ℝ) g n,
            |∑ q ∈ rng (x : ℝ) (-2 : ℤ),
              Gw (-2 : ℤ) W (fun _ => u₀) (fun _ => (x : ℝ)) e q *
                (Phi z U U (Int.toNat ((e : ℤ) * (q : ℤ) + (-2 : ℤ))) - Sa (-2 : ℤ) e)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e ∈ E_good_sep (x : ℝ) g n, C_I * (x : ℝ) * L ^ (-5 : ℝ) / (e : ℝ) :=
          Finset.sum_le_sum hper_e
      _ = C_I * (x : ℝ) * L ^ (-5 : ℝ) * ∑ e ∈ E_good_sep (x : ℝ) g n, (1 : ℝ) / (e : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
      _ ≤ C_I * (x : ℝ) * L ^ (-5 : ℝ) * (2 * L₂ ^ n / (Nat.factorial n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_E_le2 (by positivity)
      _ = (C_I * 2 / (2 * C2) / L ^ 4) * (H2 j x * L) := by
          rw [hH2L_eq]
          have hLneg5 : L ^ (-5 : ℝ) = (L ^ 5)⁻¹ := by
            rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hLpos.le, Real.rpow_natCast]
          rw [hLneg5]; field_simp
      _ ≤ (ε / 100) * (H2 j x * L) := by
          refine mul_le_mul_of_nonneg_right ?_ hH2L_pos.le
          have hfac1 : (1 : ℝ) ≤ (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
          have hle_fac : C_I * 2 / (2 * C2) ≤ C_I * 2 * (Nat.factorial n : ℝ) / (2 * C2) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            nlinarith [hCI0, hfac1]
          exact (div_le_iff₀ (by positivity : 0 < L ^ 4)).mpr (hle_fac.trans hCI_small)
  -- Main term `M_I` two-sided bounds
  have hrho_upper : ∀ e ∈ E_good_sep (x : ℝ) g n, rho e ≤ 1 + δ₁ := by
    intro e he
    have heAll := (Finset.mem_filter.mp he).1
    obtain ⟨_, _, hcard, hsub⟩ := Finset.mem_filter.mp heAll
    have hzMin_4 : 4 ≤ zMin (x : ℝ) := by
      have hpos : 0 < 2 * (3 : ℝ) ^ n / δ₁ := by positivity
      unfold zMin; linarith
    have hgt : ∀ p ∈ e.primeFactors, zMin (x : ℝ) < (p : ℝ) :=
      fun p hp => ((allCellPrimes_mem_iff hc).mp (hsub hp)).2.1
    have h1 := rho_le_of_all_gt hzMin_4 hgt
    rw [hcard] at h1
    have hy0 : 0 ≤ 2 / zMin (x : ℝ) := by positivity
    have hy_le : (3 : ℝ) ^ n * (2 / zMin (x : ℝ)) ≤ δ₁ := by
      have hA : 2 * (3 : ℝ) ^ n / δ₁ ≤ zMin (x : ℝ) := by unfold zMin; linarith
      have hB := (div_le_iff₀ hδ₁0).mp hA
      rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < zMin (x : ℝ))]
      linarith
    have hy1 : 2 / zMin (x : ℝ) ≤ 1 := by
      have h3n : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      nlinarith only [hy0, hy_le, h3n, hδ₁_100]
    have hind : ∀ m : ℕ, (1 + 2 / zMin (x : ℝ)) ^ m ≤ 1 + (3 : ℝ) ^ m * (2 / zMin (x : ℝ)) := by
      intro m
      induction m with
      | zero => simp [hy0]
      | succ k ih =>
        have h3k : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        calc (1 + 2 / zMin (x : ℝ)) ^ (k + 1)
            = (1 + 2 / zMin (x : ℝ)) ^ k * (1 + 2 / zMin (x : ℝ)) := pow_succ _ _
          _ ≤ (1 + (3 : ℝ) ^ k * (2 / zMin (x : ℝ))) * (1 + 2 / zMin (x : ℝ)) :=
              mul_le_mul_of_nonneg_right ih (by linarith only [hy0])
          _ = 1 + ((3 : ℝ) ^ k + 1 + (3 : ℝ) ^ k * (2 / zMin (x : ℝ))) * (2 / zMin (x : ℝ)) := by ring
          _ ≤ 1 + ((3 : ℝ) ^ k + (3 : ℝ) ^ k + (3 : ℝ) ^ k) * (2 / zMin (x : ℝ)) := by
              have hA : (3 : ℝ) ^ k * (2 / zMin (x : ℝ)) ≤ (3 : ℝ) ^ k := by nlinarith only [h3k, hy1]
              nlinarith only [h3k, hA, hy0]
          _ = 1 + (3 : ℝ) ^ (k + 1) * (2 / zMin (x : ℝ)) := by rw [pow_succ]; ring
    linarith only [h1, hind n, hy_le]
  have hM_I_bounds :
      (goodMassR n - ε / 100) * (H2 j x * L) ≤ M_I ∧
      M_I ≤ (goodMassR n + ε / 100) * (H2 j x * L) := by
    have hcnt_x := (hcnt (x : ℝ) hx_cnt).2
    have h1mδ : 0 ≤ 1 - δ₁ := by linarith only [hδ₁_100]
    have hper_lo : ∀ e ∈ E_good_sep (x : ℝ) g n,
        2 * C2 * (1 - δ₁) * (x : ℝ) / L * ((1 : ℝ) / (e : ℝ)) ≤
          Sa (-2 : ℤ) e * ∑ q ∈ rng (x : ℝ) (-2 : ℤ),
            Gw (-2 : ℤ) W (fun _ => u₀) (fun _ => (x : ℝ)) e q := by
      intro e he
      have hq_bd := abs_le.mp (hcnt_x e (Finset.mem_filter.mp he).1)
      have hq_lo : (1 - δ₁) * (x : ℝ) / ((e : ℝ) * L) ≤
          ∑ q ∈ rng (x : ℝ) (-2 : ℤ), Gw (-2 : ℤ) W (fun _ => u₀) (fun _ => (x : ℝ)) e q := by
        have h1 : -(δ₁ * (x : ℝ) / ((e : ℝ) * L)) ≤
            (∑ q ∈ rng (x : ℝ) (-2 : ℤ), Gw (-2 : ℤ) W (fun _ => u₀) (fun _ => (x : ℝ)) e q) -
              (x : ℝ) / ((e : ℝ) * L) := hq_bd.1
        have hrew : (1 - δ₁) * (x : ℝ) / ((e : ℝ) * L) =
            (x : ℝ) / ((e : ℝ) * L) - δ₁ * (x : ℝ) / ((e : ℝ) * L) := by ring
        rw [hrew]; linarith only [h1]
      have hSa_lo : 2 * C2 ≤ Sa (-2 : ℤ) e := by
        rw [Sa_neg2_eq]; nlinarith only [hC2, rho_ge_one e]
      have hmul := mul_le_mul hSa_lo hq_lo
        (div_nonneg (mul_nonneg h1mδ hx0.le) (by positivity)) (by linarith only [hC2, hSa_lo])
      exact (le_of_eq (by ring)).trans hmul
    have hper_hi : ∀ e ∈ E_good_sep (x : ℝ) g n,
        Sa (-2 : ℤ) e * ∑ q ∈ rng (x : ℝ) (-2 : ℤ),
            Gw (-2 : ℤ) W (fun _ => u₀) (fun _ => (x : ℝ)) e q ≤
          2 * C2 * (1 + δ₁) ^ 2 * (x : ℝ) / L * ((1 : ℝ) / (e : ℝ)) := by
      intro e he
      have hq_bd := abs_le.mp (hcnt_x e (Finset.mem_filter.mp he).1)
      have hq_nn : 0 ≤ ∑ q ∈ rng (x : ℝ) (-2 : ℤ),
          Gw (-2 : ℤ) W (fun _ => u₀) (fun _ => (x : ℝ)) e q :=
        Finset.sum_nonneg fun q _ => Gw_nonneg (-2) W (fun t => by dsimp [W]; split_ifs <;> norm_num) _ _ e q
      have hq_hi : ∑ q ∈ rng (x : ℝ) (-2 : ℤ),
            Gw (-2 : ℤ) W (fun _ => u₀) (fun _ => (x : ℝ)) e q ≤
          (1 + δ₁) * (x : ℝ) / ((e : ℝ) * L) := by
        have h2 : (∑ q ∈ rng (x : ℝ) (-2 : ℤ), Gw (-2 : ℤ) W (fun _ => u₀) (fun _ => (x : ℝ)) e q) -
            (x : ℝ) / ((e : ℝ) * L) ≤ δ₁ * (x : ℝ) / ((e : ℝ) * L) := hq_bd.2
        have hrew : (1 + δ₁) * (x : ℝ) / ((e : ℝ) * L) =
            (x : ℝ) / ((e : ℝ) * L) + δ₁ * (x : ℝ) / ((e : ℝ) * L) := by ring
        rw [hrew]; linarith only [h2]
      have hSa_hi : Sa (-2 : ℤ) e ≤ 2 * C2 * (1 + δ₁) := by
        rw [Sa_neg2_eq]; exact mul_le_mul_of_nonneg_left (hrho_upper e he) (by positivity)
      have hmul := mul_le_mul hSa_hi hq_hi hq_nn (by positivity)
      exact hmul.trans (le_of_eq (by ring))
    constructor
    · have hcoef_lo : goodMassR n - ε / 100 ≤ (1 - δ₁) * (goodMassR n - 4 * (n : ℝ) * g - δ₁) := by
        have h4ng0 : 0 ≤ 4 * (n : ℝ) * g := by positivity
        nlinarith only [hgm0, hgm1, hδ₁0, hδ₁_100, hδ₁_eps, h4ng, h4ng0]
      calc (goodMassR n - ε / 100) * (H2 j x * L)
          ≤ ((1 - δ₁) * (goodMassR n - 4 * (n : ℝ) * g - δ₁)) * (H2 j x * L) :=
            mul_le_mul_of_nonneg_right hcoef_lo hH2L_pos.le
        _ = (2 * C2 * (1 - δ₁) * (x : ℝ) / L) *
              ((goodMassR n - 4 * (n : ℝ) * g - δ₁) * L₂ ^ n / (Nat.factorial n : ℝ)) := by
            rw [hH2L_eq]; field_simp
        _ ≤ (2 * C2 * (1 - δ₁) * (x : ℝ) / L) * ∑ e ∈ E_good_sep (x : ℝ) g n, (1 : ℝ) / (e : ℝ) :=
            mul_le_mul_of_nonneg_left hmass_x.1
              (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC2.le) h1mδ) hx0.le) hLpos.le)
        _ = ∑ e ∈ E_good_sep (x : ℝ) g n, 2 * C2 * (1 - δ₁) * (x : ℝ) / L * ((1 : ℝ) / (e : ℝ)) := by
            rw [Finset.mul_sum]
        _ ≤ M_I := Finset.sum_le_sum hper_lo
    · have hcoef_hi : (1 + δ₁) ^ 2 * (goodMassR n + δ₁) ≤ goodMassR n + ε / 100 := by
        have h1p : (1 + δ₁) ^ 2 ≤ 1 + 3 * δ₁ := by nlinarith only [hδ₁0, hδ₁_100]
        have h2 : (1 + δ₁) ^ 2 * (goodMassR n + δ₁) ≤ (1 + 3 * δ₁) * (goodMassR n + δ₁) :=
          mul_le_mul_of_nonneg_right h1p (by linarith only [hgm0, hδ₁0])
        nlinarith only [h2, hgm0, hgm1, hδ₁0, hδ₁_100, hδ₁_eps]
      calc M_I
          ≤ ∑ e ∈ E_good_sep (x : ℝ) g n, 2 * C2 * (1 + δ₁) ^ 2 * (x : ℝ) / L * ((1 : ℝ) / (e : ℝ)) :=
            Finset.sum_le_sum hper_hi
        _ = (2 * C2 * (1 + δ₁) ^ 2 * (x : ℝ) / L) * ∑ e ∈ E_good_sep (x : ℝ) g n, (1 : ℝ) / (e : ℝ) := by
            rw [Finset.mul_sum]
        _ ≤ (2 * C2 * (1 + δ₁) ^ 2 * (x : ℝ) / L) * ((goodMassR n + δ₁) * L₂ ^ n / (Nat.factorial n : ℝ)) :=
            mul_le_mul_of_nonneg_left hmass_x.2 (by positivity)
        _ = ((1 + δ₁) ^ 2 * (goodMassR n + δ₁)) * (H2 j x * L) := by
            rw [hH2L_eq]; field_simp
        _ ≤ (goodMassR n + ε / 100) * (H2 j x * L) :=
            mul_le_mul_of_nonneg_right hcoef_hi hH2L_pos.le
  -- Piece 3: Sharp Type II error `|T3_tot| ≤ (ε / 100) * (H2 j x * L)`
  have hT3_bd : |T3_tot| ≤ (ε / 100) * (H2 j x * L) := by
    have hsigma_x := (hSigma (x : ℝ) hx_s).2
    set ς : ℝ := C_s * L₂ ^ n * L ^ (-(1 / 2 : ℝ))
    have hς_nn : 0 ≤ ς := by positivity
    have hper_v : ∀ v ∈ (Vec n).filter isGoodVec,
        |if hgv : isGoodVec v then
          ∑ J ∈ ValidChain L (canonIdx v hgv),
            Vmass71 (kThr (canonIdx v hgv)) (lamJ (x : ℝ) J) *
              T3 x z U U (Fconst (-2 : ℤ) (kThr (canonIdx v hgv)) (lamJ (x : ℝ) J)
                (cCofactor (x : ℝ) g n v (canonIdx v hgv) J) u₀ (x : ℝ))
        else 0| ≤
        (max C_v 1) ^ 18 * (2 : ℝ) ^ 18 * C_II * (C_s + 1) * (x : ℝ) *
          L ^ (-1 - g) * L₂ ^ (n + 19) := by
      intro v _
      by_cases hgv : isGoodVec v
      · simp only [hgv, ↓reduceDIte]
        set r := canonIdx v hgv
        have hkr18 : kThr r ≤ 18 := kThr_le_eighteen r
        have hper_J : ∀ J ∈ ValidChain L r,
            |Vmass71 (kThr r) (lamJ (x : ℝ) J) *
              T3 x z U U (Fconst (-2 : ℤ) (kThr r) (lamJ (x : ℝ) J)
                (cCofactor (x : ℝ) g n v r J) u₀ (x : ℝ))| ≤
            (max C_v 1) ^ 18 * C_II * (C_s + 1) * (x : ℝ) * L ^ (-1 - g) * L₂ ^ (n + 1) := by
          intro J hJ
          have hVm := hVmass (x : ℝ) g hc r J hJ
          have hVm_le : Vmass71 (kThr r) (lamJ (x : ℝ) J) ≤ (max C_v 1) ^ 18 := by
            calc Vmass71 (kThr r) (lamJ (x : ℝ) J)
                ≤ C_v ^ (kThr r) := hVm.2
              _ ≤ (max C_v 1) ^ (kThr r) := pow_le_pow_left₀ hCv0.le (le_max_left _ _) _
              _ ≤ (max C_v 1) ^ 18 := pow_le_pow_right₀ (le_max_right _ _) hkr18
          have hFam : Fam71 (x : ℝ) (kThr r) (lamJ (x : ℝ) J) (pII r).1 (thetaR r) :=
            lamJ_fam71 hc r hJ ((hB_le r).trans hBmax_le)
          have hT3_J := hTII r (x : ℝ) ((hX_le r).trans hx_II) (lamJ (x : ℝ) J) hFam
            u₀ (x : ℝ) h4x34_le_u₀ hu₀_le_x le_rfl
            (cCofactor (x : ℝ) g n v r J) (cCofactor_bounds (x : ℝ) g n v r J)
            ς hς_nn (fun Q hQ => hsigma_x v r J Q hQ)
          rw [Nat.floor_natCast] at hT3_J
          have h1L_le : 1 / L ≤ L₂ ^ n * L ^ (-(1 / 2 : ℝ)) := by
            have hL2n1 : (1 : ℝ) ≤ L₂ ^ n := one_le_pow₀ hL2_1
            have hLneg : 1 / L ≤ L ^ (-(1 / 2 : ℝ)) := by
              rw [one_div, ← Real.rpow_neg_one L]
              exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
            calc 1 / L ≤ L ^ (-(1 / 2 : ℝ)) := hLneg
              _ = 1 * L ^ (-(1 / 2 : ℝ)) := (one_mul _).symm
              _ ≤ L₂ ^ n * L ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hL2n1 (by positivity)
          have hς_plus : ς + 1 / L ≤ (C_s + 1) * L₂ ^ n * L ^ (-(1 / 2 : ℝ)) := by
            dsimp [ς]; linarith
          have hLexp : L ^ (-(1 / 2 : ℝ) - g) * L ^ (-(1 / 2 : ℝ)) = L ^ (-1 - g) := by
            rw [← Real.rpow_add hLpos]; congr 1; ring
          have hT3_clean : |T3 x z U U (Fconst (-2 : ℤ) (kThr r) (lamJ (x : ℝ) J)
                (cCofactor (x : ℝ) g n v r J) u₀ (x : ℝ))| ≤
              C_II * (C_s + 1) * (x : ℝ) * L ^ (-1 - g) * L₂ ^ (n + 1) := by
            calc _ ≤ (pII r).2.1 * (x : ℝ) * L ^ (-(1 / 2 : ℝ) - g) * (ς + 1 / L) * L₂ := hT3_J
              _ ≤ C_II * (x : ℝ) * L ^ (-(1 / 2 : ℝ) - g) * ((C_s + 1) * L₂ ^ n * L ^ (-(1 / 2 : ℝ))) * L₂ := by
                  refine mul_le_mul_of_nonneg_right ?_ hL2_pos.le
                  refine mul_le_mul ?_ hς_plus (by positivity) (by positivity)
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC_le r) hx0.le) (by positivity)
              _ = C_II * (C_s + 1) * (x : ℝ) * (L ^ (-(1 / 2 : ℝ) - g) * L ^ (-(1 / 2 : ℝ))) * (L₂ ^ n * L₂) := by
                  ring
              _ = C_II * (C_s + 1) * (x : ℝ) * L ^ (-1 - g) * L₂ ^ (n + 1) := by
                  rw [hLexp, ← pow_succ]
          rw [abs_mul, abs_of_nonneg hVm.1]
          calc Vmass71 (kThr r) (lamJ (x : ℝ) J) * |T3 x z U U _|
              ≤ (max C_v 1) ^ 18 * (C_II * (C_s + 1) * (x : ℝ) * L ^ (-1 - g) * L₂ ^ (n + 1)) :=
                mul_le_mul hVm_le hT3_clean (abs_nonneg _) (by positivity)
            _ = (max C_v 1) ^ 18 * C_II * (C_s + 1) * (x : ℝ) * L ^ (-1 - g) * L₂ ^ (n + 1) := by ring
        have hcard_J : ((ValidChain L r).card : ℝ) ≤ (2 : ℝ) ^ 18 * L₂ ^ 18 := by
          calc ((ValidChain L r).card : ℝ)
              ≤ (2 * L₂) ^ (kThr r) := ValidChain_card_le hc r
            _ ≤ (2 * L₂) ^ 18 := pow_le_pow_right₀ (by linarith) hkr18
            _ = (2 : ℝ) ^ 18 * L₂ ^ 18 := mul_pow 2 L₂ 18
        calc |∑ J ∈ ValidChain L r, _|
            ≤ ∑ J ∈ ValidChain L r, |Vmass71 (kThr r) (lamJ (x : ℝ) J) * _| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _J ∈ ValidChain L r,
                (max C_v 1) ^ 18 * C_II * (C_s + 1) * (x : ℝ) * L ^ (-1 - g) * L₂ ^ (n + 1) :=
              Finset.sum_le_sum hper_J
          _ = ((ValidChain L r).card : ℝ) *
                ((max C_v 1) ^ 18 * C_II * (C_s + 1) * (x : ℝ) * L ^ (-1 - g) * L₂ ^ (n + 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((2 : ℝ) ^ 18 * L₂ ^ 18) *
                ((max C_v 1) ^ 18 * C_II * (C_s + 1) * (x : ℝ) * L ^ (-1 - g) * L₂ ^ (n + 1)) :=
              mul_le_mul_of_nonneg_right hcard_J (by positivity)
          _ = (max C_v 1) ^ 18 * (2 : ℝ) ^ 18 * C_II * (C_s + 1) * (x : ℝ) *
                L ^ (-1 - g) * (L₂ ^ 18 * L₂ ^ (n + 1)) := by ring
          _ = (max C_v 1) ^ 18 * (2 : ℝ) ^ 18 * C_II * (C_s + 1) * (x : ℝ) *
                L ^ (-1 - g) * L₂ ^ (n + 19) := by rw [← pow_add, show 18 + (n + 1) = n + 19 by omega]
      · simp only [hgv, ↓reduceDIte, abs_zero]; positivity
    have hLneg : L ^ (-1 - g) = L⁻¹ * (L ^ g)⁻¹ := by
      rw [show (-1 - g : ℝ) = (-1 : ℝ) + (-g) by ring, Real.rpow_add hLpos,
        Real.rpow_neg_one, Real.rpow_neg hLpos.le]
    calc |T3_tot|
        ≤ ∑ v ∈ (Vec n).filter isGoodVec,
            |if hgv : isGoodVec v then
              ∑ J ∈ ValidChain L (canonIdx v hgv),
                Vmass71 (kThr (canonIdx v hgv)) (lamJ (x : ℝ) J) *
                  T3 x z U U (Fconst (-2 : ℤ) (kThr (canonIdx v hgv)) (lamJ (x : ℝ) J)
                    (cCofactor (x : ℝ) g n v (canonIdx v hgv) J) u₀ (x : ℝ))
            else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v ∈ (Vec n).filter isGoodVec,
            (max C_v 1) ^ 18 * (2 : ℝ) ^ 18 * C_II * (C_s + 1) * (x : ℝ) *
              L ^ (-1 - g) * L₂ ^ (n + 19) := Finset.sum_le_sum hper_v
      _ = (N_v : ℝ) * ((max C_v 1) ^ 18 * (2 : ℝ) ^ 18 * C_II * (C_s + 1) * (x : ℝ) *
            L ^ (-1 - g) * L₂ ^ (n + 19)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (K_II * L₂ ^ 19 / L ^ g) * (H2 j x * L) := by
          rw [hH2L_eq, hLneg, pow_add]; dsimp [K_II]; field_simp
      _ ≤ (ε / 100) * (H2 j x * L) := by
          refine mul_le_mul_of_nonneg_right ?_ hH2L_pos.le
          exact (div_le_iff₀ (Real.rpow_pos_of_pos hLpos g)).mpr hKII_small
  -- Combine all pieces for the weighted prime sum `∑ p ∈ P_gs, Real.log p`
  have hweighted_lo : (goodMassR n - ε / 20) * (H2 j x * L) ≤ ∑ p ∈ P_gs, Real.log (p : ℝ) := by
    have h1 := (abs_le.mp hTypeI_err).1
    have h2 := (abs_le.mp hT3_bd).1
    linarith [hvaughan_master, hLHS_split, hnonprime_bd.2, hM_I_bounds.1]
  have hweighted_hi : ∑ p ∈ P_gs, Real.log (p : ℝ) ≤ (goodMassR n + ε / 20) * (H2 j x * L) := by
    have h1 := (abs_le.mp hTypeI_err).2
    have h2 := (abs_le.mp hT3_bd).2
    linarith [hvaughan_master, hLHS_split, hnonprime_bd.1, hM_I_bounds.2]
  -- Unweight `∑ p ∈ P_gs, Real.log p` using `L - 2 L₂ ≤ Real.log p ≤ L` on `P_gs`
  have hlog_bounds : ∀ p ∈ P_gs, (1 - δ₂) * L ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ L := by
    intro p hp
    obtain ⟨hrng, hpr, hlo, _⟩ := Finset.mem_filter.mp hp
    have hpx : (p : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hrng))
    have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    constructor
    · have h1 := Real.log_le_log (by positivity : 0 < u₀) hlo
      have h2 : Real.log u₀ = L - 2 * L₂ := by
        dsimp [u₀, L, L₂]
        rw [Real.log_div hx0.ne' (by positivity), Real.log_pow]; push_cast; ring
      rw [h2] at h1
      linarith
    · exact Real.log_le_log hp0 hpx
  have hcard_eq : (P_gs.card : ℝ) = (pi2b_good_sep x g j : ℝ) := by
    congr 1
    unfold pi2b_good_sep
    congr 1
    ext p
    simp only [P_gs, Finset.mem_filter, u₀, L, n]
  rw [← hcard_eq]
  constructor
  · have hsum_le : ∑ p ∈ P_gs, Real.log (p : ℝ) ≤ (P_gs.card : ℝ) * L := by
      calc ∑ p ∈ P_gs, Real.log (p : ℝ)
          ≤ ∑ _p ∈ P_gs, L := Finset.sum_le_sum fun p hp => (hlog_bounds p hp).2
        _ = (P_gs.card : ℝ) * L := by rw [Finset.sum_const, nsmul_eq_mul]
    have h1 : (goodMassR n - ε / 4) * H2 j x * L ≤ (P_gs.card : ℝ) * L := by
      have hsub : (goodMassR n - ε / 4) * (H2 j x * L) ≤ (goodMassR n - ε / 20) * (H2 j x * L) :=
        mul_le_mul_of_nonneg_right (by linarith) hH2L_pos.le
      linarith
    exact le_of_mul_le_mul_right h1 hLpos
  · have hsum_ge : (P_gs.card : ℝ) * ((1 - δ₂) * L) ≤ ∑ p ∈ P_gs, Real.log (p : ℝ) := by
      calc (P_gs.card : ℝ) * ((1 - δ₂) * L)
          = ∑ _p ∈ P_gs, (1 - δ₂) * L := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ P_gs, Real.log (p : ℝ) := Finset.sum_le_sum fun p hp => (hlog_bounds p hp).1
    have h1m_pos : 0 < 1 - δ₂ := by linarith
    have hcoeff : goodMassR n + ε / 20 ≤ (goodMassR n + ε / 4) * (1 - δ₂) := by
      -- Since `δ₂ ≤ 1/4`, `δ₂ ≤ ε/10`, and `goodMassR n ≤ 1`:
      -- `δ₂ * goodMassR n + δ₂ * (ε / 4) ≤ ε / 10 + (1 / 4) * (ε / 4) = 13/80 * ε ≤ ε / 5`.
      have hA : δ₂ * goodMassR n ≤ ε / 10 := by nlinarith only [hgm0, hgm1, hδ₂0, hδ₂_eps]
      have hB : δ₂ * (ε / 4) ≤ ε / 16 := by nlinarith only [hδ₂_4, hε]
      linarith only [hA, hB, hε]
    have h1 : (P_gs.card : ℝ) * ((1 - δ₂) * L) ≤ ((goodMassR n + ε / 4) * H2 j x) * ((1 - δ₂) * L) := by
      have h2 : (goodMassR n + ε / 20) * (H2 j x * L) ≤
          ((goodMassR n + ε / 4) * (1 - δ₂)) * (H2 j x * L) :=
        mul_le_mul_of_nonneg_right hcoeff hH2L_pos.le
      have h3 : ((goodMassR n + ε / 4) * (1 - δ₂)) * (H2 j x * L) =
          ((goodMassR n + ε / 4) * H2 j x) * ((1 - δ₂) * L) := by ring
      linarith
    exact le_of_mul_le_mul_right h1 (mul_pos h1m_pos hLpos)

end Conjectures.Goldbach.KcOmegaShift2ExpJ60.ChainAsymptotic
