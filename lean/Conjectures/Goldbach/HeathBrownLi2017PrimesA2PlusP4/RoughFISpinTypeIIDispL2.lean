import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFISpinTypeIISieveCore
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIExactIntegral
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIDispersionTypeI2b

/-!
# Weighted Dispersion Model, L² Identity, and Off-Diagonal Jacobi Reduction (Type II)

Defines the `α`-weighted discrete dispersion model `dispModelEAlpha X z₀ H M G₀ α z` and
matching off-diagonal main term `dispMainTermAlpha X z₀ H M G₀ α`, and proves:
1. `typeIIAlphaSpec_abs_le_one`, `typeIIAlphaSpec_card_div_le`, `typeIIAlphaSpec_card_gauss_le`:
   uniform divisor and Gaussian-norm multiplicity bounds (`2 ^ 201` and `2 ^ 301`) for any
   `α` satisfying `TypeIIAlphaSpec X M α`.
2. `dispModelEAlpha_sq_sum_sub_main_le`: exact weighted `L²` identity for `dispModelEAlpha`
   against `dispMainTermAlpha` for any `|α m| ≤ 1`.
3. `offdiag_canonical_sub_dispMainTermAlpha_le`: reduction of the weighted off-diagonal
   discrepancy `∑ α(|w₁|²) α(|w₂|²) canonicalPairMainTerm - dispMainTermAlpha` to the
   truncated `g > G₀` Euler tail, the `boxDensityF` boundary error, and the integrated
   fixed-`z` Jacobi bilinear sum (`WeightedFixedZJacobiProp`).
-/

open scoped BigOperators Classical
open MeasureTheory

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

section WeightedDispInterfaces

/-- `α`-weighted discrete dispersion model approximating
`∑ w ∈ primaryPrimitiveSet M, α w.norm.natAbs * gaussPosWeight X z₀ w z`. -/
noncomputable def dispModelEAlpha (X z₀ H M G₀ : ℕ) (α : ℕ → ℝ) (z : GaussianInt) : ℝ :=
  if (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im then
    8 * ∑ w ∈ primaryPrimitiveSet M,
      if ((w * z).im : ZMod 8) = 1 then
        α w.norm.natAbs * boxDensityF X z₀ H w ((z.re : ℝ), (z.im : ℝ)) *
          ∑ g ∈ oddSqfUpTo G₀, psiMod g w z / (Nat.totient g : ℝ)
      else 0
  else 0

/-- Shared `α`-weighted off-diagonal dispersion main term for both `dispModelEAlpha^2` and
`dispModelEAlpha * (∑ α * gaussPosWeight)`. -/
noncomputable def dispMainTermAlpha (X z₀ H M G₀ : ℕ) (α : ℕ → ℝ) : ℝ :=
  ∑ w₁ ∈ primaryPrimitiveSet M,
    ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
      let q := (detIm w₁ w₂).natAbs
      let q_odd := q / 2 ^ (q.factorization 2)
      α w₁.norm.natAbs * α w₂.norm.natAbs * dispC8 w₁ w₂ *
        (∑ g ∈ (oddSqfUpTo G₀).filter (fun g => g ∣ q_odd), (1 : ℝ) / (Nat.totient g : ℝ)) *
        (pairInteriorSum X z₀ H w₁ w₂ / (q : ℝ))

/-- Fixed-`z` weighted Jacobi bilinear sum over `(w₁, w₂) ∈ primaryPrimitiveSet M^2`
with `detIm w₁ w₂ ≠ 0` and `(g : ℤ) ∣ detIm w₁ w₂`, summed over all odd squarefree `d ∣ q_odd`
with `d ≥ 2`. -/
noncomputable def weightedFixedZJacobiSumG (X z₀ H M g : ℕ) (α : ℕ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∑ w₁ ∈ primaryPrimitiveSet M,
    ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ (g : ℤ) ∣ detIm w₁ w₂),
      let q := (detIm w₁ w₂).natAbs
      let q_odd := q / 2 ^ (q.factorization 2)
      α w₁.norm.natAbs * α w₂.norm.natAbs * dispC8 w₁ w₂ *
        boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z *
        ∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
          (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)

/-- Hypothesis: weighted dispersion model `dispModelEAlpha` matches `boxModel` on `z₁`-rough `β`. -/
def WeightedModelApproxProp : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ (1 : ℝ) / 1000 →
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
      let H := Nat.floor ((X : ℝ) ^ (δ / 100))
      let G₀ := Nat.floor ((Real.log (X : ℝ)) ^ 28)
      ∀ (M : ℕ) (α β : ℕ → ℝ),
        Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4 + δ)) ≤ M →
        M ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ)) →
        TypeIIAlphaSpec X M α →
        (∀ r, |β r| ≤ 1) →
        (∀ r, β r ≠ 0 → ∀ p, Nat.Prime p → p < Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200)) → ¬ p ∣ r) →
        |(∑ z ∈ zBox X M, β z.norm.natAbs * dispModelEAlpha X z₀ H M G₀ α z) -
          (∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
            if 2 ≤ d * m ∧ d * m ≤ X then α d * β m * boxModel X z₀ (d * m) else 0)| ≤
        ((1 : ℝ) / 4) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6)

/-- Hypothesis: uniform fixed-`z` cancellation of `weightedFixedZJacobiSumG` for `TypeIIAlphaSpec`
and all `g ∈ oddSqfUpTo G₀` (`G₀ = ⌊(log X)^28⌋₊`). -/
def WeightedFixedZJacobiProp : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ (1 : ℝ) / 1000 →
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
      let H := Nat.floor ((X : ℝ) ^ (δ / 100))
      let G₀ := Nat.floor ((Real.log (X : ℝ)) ^ 28)
      ∀ (M : ℕ) (α : ℕ → ℝ),
        Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4 + δ)) ≤ M →
        M ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ)) →
        TypeIIAlphaSpec X M α →
        ∀ g ∈ oddSqfUpTo G₀,
        ∀ z : ℝ × ℝ, 0 < z.1 ^ 2 + z.2 ^ 2 → z.1 ^ 2 + z.2 ^ 2 ≤ (X : ℝ) / (M : ℝ) →
          |weightedFixedZJacobiSumG X z₀ H M g α z| ≤
            (M : ℝ) ^ 2 / ((boxP1 X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 16)

end WeightedDispInterfaces

section AlphaMultiplicityBounds

lemma typeIIAlphaSpec_abs_le_one {X M : ℕ} {α : ℕ → ℝ} (hα : TypeIIAlphaSpec X M α) :
    ∀ m : ℕ, |α m| ≤ 1 := by
  rcases hα with ⟨_, _, _, _, _, hdef⟩ | ⟨_, _, _, _, _, _, _, hdef⟩
  · intro m; rw [hdef m]; split_ifs <;> norm_num
  · intro m; rw [hdef m]; split_ifs <;> norm_num

lemma typeIIAlphaSpec_support_props {X M : ℕ} {α : ℕ → ℝ} (hα : TypeIIAlphaSpec X M α)
    (hz₁_le_M : Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200)) ≤ M)
    (hz₁_ge3 : 3 ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200))) :
    ∀ d : ℕ, α d ≠ 0 →
      M ≤ d ∧ d ≤ 2 * M ∧ Odd d ∧ Squarefree d ∧ d.primeFactors.card ≤ 100 ∧
      ∀ q ∈ d.primeFactors, Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200)) ≤ q := by
  set z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200))
  rcases hα with ⟨M_lo, M_hi, hMlo, _, hMhi, hdef⟩ | ⟨P_lo, P_hi, U_set, hzP, hPP, hU, hmul, hdef⟩
  · intro d hd
    have hmem : d ∈ (Finset.Icc M_lo M_hi).filter Nat.Prime := by
      by_contra hnot; exact hd (by rw [hdef d, ite_eq_right hnot])
    rcases Finset.mem_filter.mp hmem with ⟨hdI, hpr⟩
    rcases Finset.mem_Icc.mp hdI with ⟨h1, h2⟩
    have hd_ge_z1 : z₁ ≤ d := hz₁_le_M.trans (hMlo.trans h1)
    refine ⟨hMlo.trans h1, h2.trans hMhi, hpr.odd_of_ne_two (by omega), hpr.squarefree, ?_, ?_⟩
    · rw [hpr.primeFactors, Finset.card_singleton]; omega
    · intro q hq; rw [hpr.primeFactors, Finset.mem_singleton] at hq; subst hq; exact hd_ge_z1
  · intro d hd
    have hex : ∃ p ∈ (Finset.Icc P_lo P_hi).filter Nat.Prime, ∃ u ∈ U_set, p * u = d := by
      by_contra hnot; exact hd (by rw [hdef d, ite_eq_right hnot])
    rcases hex with ⟨p, hp, u, hu, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
    rcases Finset.mem_Icc.mp hpI with ⟨hp1, hp2⟩
    obtain ⟨huz1, _, hu_odd, hu_sqf, hu_card, hu_gt⟩ := hU u hu
    obtain ⟨hM1, hM2⟩ := hmul p hp u hu
    have hp_ge_z1 : z₁ ≤ p := hzP.trans hp1
    have hp_odd : Odd p := hpr.odd_of_ne_two (by omega)
    have hp_not_dvd : ¬ p ∣ u := fun hdv => by
      have hpm : p ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hdv, by omega⟩
      have := hu_gt p hpm; omega
    have hcop : Nat.Coprime p u := hpr.coprime_iff_not_dvd.mpr hp_not_dvd
    have hpf : (p * u).primeFactors = insert p u.primeFactors := by
      rw [Nat.Coprime.primeFactors_mul hcop, hpr.primeFactors, Finset.singleton_union]
    refine ⟨hM1, hM2, hp_odd.mul hu_odd, (Nat.squarefree_mul hcop).mpr ⟨hpr.squarefree, hu_sqf⟩, ?_, ?_⟩
    · rw [hpf]; exact (Finset.card_insert_le _ _).trans (by omega)
    · intro q hq; rw [hpf, Finset.mem_insert] at hq
      rcases hq with rfl | hqu
      · exact hp_ge_z1
      · have := hu_gt q hqu; omega

/-- At most `2 ^ 200` divisors `d ∈ [M, 2 M]` with `α d ≠ 0` divide any `n ∈ [2, X]`
when `X < z₁ ^ 201`. -/
lemma typeIIAlphaSpec_card_div_le {X M : ℕ} {α : ℕ → ℝ} (hα : TypeIIAlphaSpec X M α)
    (hz₁_le_M : Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200)) ≤ M)
    (hz₁_ge3 : 3 ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200)))
    (hX_lt : X < (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200))) ^ 201) :
    ∀ n ∈ Finset.Icc 2 X,
      ((Finset.Icc M (2 * M)).filter (fun d => α d ≠ 0 ∧ d ∣ n)).card ≤ 2 ^ 200 := by
  set z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200))
  intro n hn
  rcases Finset.mem_Icc.mp hn with ⟨hn2, hnX⟩
  set P_big := n.primeFactors.filter (fun q => z₁ ≤ q)
  have hPbig_card : P_big.card ≤ 200 := by
    by_contra hgt; push Not at hgt
    have hprod_dvd : P_big.prod id ∣ n :=
      dvd_trans (Finset.prod_dvd_prod_of_subset P_big n.primeFactors id (Finset.filter_subset _ _))
        (Nat.prod_primeFactors_dvd n)
    have hprod_le : P_big.prod id ≤ n := Nat.le_of_dvd (by omega) hprod_dvd
    have hpow_le : z₁ ^ P_big.card ≤ P_big.prod id := by
      calc z₁ ^ P_big.card = P_big.prod (fun _ => z₁) := (Finset.prod_const z₁).symm
        _ ≤ P_big.prod id := Finset.prod_le_prod fun q hq => (Finset.mem_filter.mp hq).2
    have h201 : z₁ ^ 201 ≤ z₁ ^ P_big.card := Nat.pow_le_pow_right (by omega) hgt
    omega
  have hinj : Set.InjOn Nat.primeFactors
      (↑((Finset.Icc M (2 * M)).filter (fun d => α d ≠ 0 ∧ d ∣ n)) : Set ℕ) := by
    intro d₁ h1 d₂ h2 heq
    have hp1 := typeIIAlphaSpec_support_props hα hz₁_le_M hz₁_ge3 d₁ (Finset.mem_filter.mp h1).2.1
    have hp2 := typeIIAlphaSpec_support_props hα hz₁_le_M hz₁_ge3 d₂ (Finset.mem_filter.mp h2).2.1
    have hprod1 : d₁.primeFactors.prod id = d₁ := Nat.prod_primeFactors_of_squarefree hp1.2.2.2.1
    have hprod2 : d₂.primeFactors.prod id = d₂ := Nat.prod_primeFactors_of_squarefree hp2.2.2.2.1
    rw [← hprod1, ← hprod2, heq]
  have hmaps : ∀ d ∈ (Finset.Icc M (2 * M)).filter (fun d => α d ≠ 0 ∧ d ∣ n),
      d.primeFactors ∈ P_big.powerset := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨_, hαd, hdn⟩
    have hdp := typeIIAlphaSpec_support_props hα hz₁_le_M hz₁_ge3 d hαd
    rw [Finset.mem_powerset]
    intro q hq
    refine Finset.mem_filter.mpr ⟨?_, hdp.2.2.2.2.2 q hq⟩
    have hqp := Nat.mem_primeFactors.mp hq
    exact Nat.mem_primeFactors.mpr ⟨hqp.1, dvd_trans hqp.2.1 hdn, by omega⟩
  calc ((Finset.Icc M (2 * M)).filter (fun d => α d ≠ 0 ∧ d ∣ n)).card
      ≤ P_big.powerset.card := Finset.card_le_card_of_injOn Nat.primeFactors hmaps hinj
    _ = 2 ^ P_big.card := Finset.card_powerset P_big
    _ ≤ 2 ^ 200 := Nat.pow_le_pow_right (by norm_num) hPbig_card

private lemma gnorm_nonneg_w (w : GaussianInt) : 0 ≤ w.norm := by
  rw [gnorm_eq]; positivity

/-- At most `2 ^ 100` primary primitive Gaussian integers have a given squarefree odd norm `d`
with `d.primeFactors.card ≤ 100`. -/
lemma card_primaryPrimitiveSet_norm_eq_le {M d : ℕ}
    (hd_odd : Odd d) (hd_sqf : Squarefree d) :
    ((primaryPrimitiveSet M).filter (fun w => w.norm.natAbs = d)).card ≤ 2 ^ d.primeFactors.card := by
  have hrho_le : rho d ≤ 2 ^ d.primeFactors.card := rho_squarefree_le_two_pow hd_sqf
  by_cases hd0 : d = 0
  · subst hd0; exfalso; exact Nat.not_odd_zero hd_odd
  by_cases hM0 : M = 0
  · subst hM0
    have hem : primaryPrimitiveSet 0 = ∅ := by
      ext w; simp only [mem_primaryPrimitiveSet_iff, Finset.notMem_empty, iff_false]
      rintro ⟨_, h2, hpri, _⟩
      have hodd := odd_norm_of_isPrimary hpri
      have h0 : w.norm = 0 := by have := gnorm_nonneg_w w; omega
      rw [h0] at hodd; exact Int.not_odd_zero hodd
    rw [hem, Finset.filter_empty, Finset.card_empty]; exact Nat.zero_le _
  set S := (primaryPrimitiveSet M).filter (fun w => w.norm.natAbs = d)
  set F := (zBox (2 * d) 1).filter (fun z => z.norm.natAbs = d ∧ (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im)
  have hcardF : F.card = 2 * rho d :=
    card_zBox_norm_evenOdd_eq_two_mul_rho (X := 2 * d) (M := 1) (d := d) (by omega) (by omega) hd_odd hd_sqf
  let f1 : GaussianInt → GaussianInt := fun w => ⟨-w.im, w.re⟩
  let f2 : GaussianInt → GaussianInt := fun w => ⟨w.im, -w.re⟩
  have h1_sub : S.image f1 ⊆ F := by
    intro z hz; rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
    rcases Finset.mem_filter.mp hw with ⟨hwP, hwd⟩
    have hpri := (mem_primaryPrimitiveSet_iff.mp hwP).2.2.1
    have hnorm : (f1 w).norm = w.norm := by dsimp only [f1]; rw [gnorm_eq, gnorm_eq]; ring
    have hwn_nn : 0 ≤ w.norm := gnorm_nonneg_w w
    have hwn_eq : w.norm = (d : ℤ) := by rw [← hwd]; exact (Int.natAbs_of_nonneg hwn_nn).symm
    refine Finset.mem_filter.mpr ⟨mem_zBox_iff.mpr ⟨by omega, by simp [hnorm, hwn_eq]; omega⟩,
      by rw [hnorm, hwd], ?_, ?_⟩
    · dsimp only [f1]; rcases Int.even_iff.mpr hpri.2.1 with ⟨c, hc⟩; exact ⟨-c, by linarith⟩
    · dsimp only [f1]; intro ⟨c, hc⟩; rcases Int.odd_iff.mpr hpri.1 with ⟨a, ha⟩; omega
  have h2_sub : S.image f2 ⊆ F := by
    intro z hz; rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
    rcases Finset.mem_filter.mp hw with ⟨hwP, hwd⟩
    have hpri := (mem_primaryPrimitiveSet_iff.mp hwP).2.2.1
    have hnorm : (f2 w).norm = w.norm := by dsimp only [f2]; rw [gnorm_eq, gnorm_eq]; ring
    have hwn_nn : 0 ≤ w.norm := gnorm_nonneg_w w
    have hwn_eq : w.norm = (d : ℤ) := by rw [← hwd]; exact (Int.natAbs_of_nonneg hwn_nn).symm
    refine Finset.mem_filter.mpr ⟨mem_zBox_iff.mpr ⟨by omega, by simp [hnorm, hwn_eq]; omega⟩,
      by rw [hnorm, hwd], ?_, ?_⟩
    · dsimp only [f2]; rcases Int.even_iff.mpr hpri.2.1 with ⟨c, hc⟩; exact ⟨c, by linarith⟩
    · dsimp only [f2]; intro ⟨c, hc⟩; rcases Int.odd_iff.mpr hpri.1 with ⟨a, ha⟩; omega
  have hdisj : Disjoint (S.image f1) (S.image f2) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    rcases Finset.mem_image.mp h1 with ⟨w₁, hw₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨w₂, hw₂, heq⟩
    have hp1 := (mem_primaryPrimitiveSet_iff.mp (Finset.mem_filter.mp hw₁).1).2.2.1
    have hp2 := (mem_primaryPrimitiveSet_iff.mp (Finset.mem_filter.mp hw₂).1).2.2.1
    have hre := congrArg Zsqrtd.re heq; have him := congrArg Zsqrtd.im heq
    dsimp only [f1, f2] at hre him
    have hsum : (w₁.re + w₁.im) + (w₂.re + w₂.im) = 0 := by linarith
    have h1m := hp1.2.2; have h2m := hp2.2.2
    omega
  have hinj1 : Set.InjOn f1 (S : Set GaussianInt) := fun a _ b _ h => by
    have hr := congrArg Zsqrtd.re h; have hi := congrArg Zsqrtd.im h
    dsimp only [f1] at hr hi; exact Zsqrtd.ext (by linarith) (by linarith)
  have hinj2 : Set.InjOn f2 (S : Set GaussianInt) := fun a _ b _ h => by
    have hr := congrArg Zsqrtd.re h; have hi := congrArg Zsqrtd.im h
    dsimp only [f2] at hr hi; exact Zsqrtd.ext (by linarith) (by linarith)
  have h2card : 2 * S.card ≤ 2 * rho d := by
    calc 2 * S.card = (S.image f1).card + (S.image f2).card := by
          rw [Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2]; omega
      _ = (S.image f1 ∪ S.image f2).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ F.card := Finset.card_le_card (Finset.union_subset h1_sub h2_sub)
      _ = 2 * rho d := hcardF
  omega

lemma typeIIAlphaSpec_card_gauss_le {X M : ℕ} {α : ℕ → ℝ} (hα : TypeIIAlphaSpec X M α)
    (hz₁_le_M : Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200)) ≤ M)
    (hz₁_ge3 : 3 ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200)))
    (hX_lt : X < (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200))) ^ 201) :
    ∀ n ∈ Finset.Icc 2 X,
      ((primaryPrimitiveSet M).filter (fun w => α w.norm.natAbs ≠ 0 ∧ w.norm.natAbs ∣ n)).card ≤
        2 ^ 300 := by
  intro n hn
  set S_g := (primaryPrimitiveSet M).filter (fun w => α w.norm.natAbs ≠ 0 ∧ w.norm.natAbs ∣ n)
  set D_n := (Finset.Icc M (2 * M)).filter (fun d => α d ≠ 0 ∧ d ∣ n)
  have hsub : S_g ⊆ D_n.biUnion (fun d => (primaryPrimitiveSet M).filter (fun w => w.norm.natAbs = d)) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwP, hαw, hdvd⟩
    have hpp := mem_primaryPrimitiveSet_iff.mp hwP
    have hwn_nn : 0 ≤ w.norm := gnorm_nonneg_w w
    have hwn_I : w.norm.natAbs ∈ Finset.Icc M (2 * M) := by
      have h1 : (M : ℤ) ≤ (w.norm.natAbs : ℤ) := by rw [Int.natAbs_of_nonneg hwn_nn]; exact hpp.1
      have h2 : (w.norm.natAbs : ℤ) ≤ (2 * M : ℤ) := by rw [Int.natAbs_of_nonneg hwn_nn]; exact hpp.2.1
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    exact Finset.mem_biUnion.mpr ⟨w.norm.natAbs, Finset.mem_filter.mpr ⟨hwn_I, hαw, hdvd⟩,
      Finset.mem_filter.mpr ⟨hwP, rfl⟩⟩
  calc S_g.card ≤ (D_n.biUnion (fun d => (primaryPrimitiveSet M).filter (fun w => w.norm.natAbs = d))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ d ∈ D_n, ((primaryPrimitiveSet M).filter (fun w => w.norm.natAbs = d)).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ D_n, 2 ^ 100 := Finset.sum_le_sum fun d hd => by
        have hp := typeIIAlphaSpec_support_props hα hz₁_le_M hz₁_ge3 d (Finset.mem_filter.mp hd).2.1
        exact (card_primaryPrimitiveSet_norm_eq_le hp.2.2.1 hp.2.2.2.1).trans
          (Nat.pow_le_pow_right (by norm_num) hp.2.2.2.2.1)
    _ = D_n.card * 2 ^ 100 := by simp
    _ ≤ 2 ^ 200 * 2 ^ 100 := Nat.mul_le_mul_right _ (typeIIAlphaSpec_card_div_le hα hz₁_le_M hz₁_ge3 hX_lt n hn)
    _ = 2 ^ 300 := by rw [← pow_add]

end AlphaMultiplicityBounds

section WeightedDispL2

private lemma mod8_lcm_psiMod_avg_w {g₁ g₂ : ℕ} (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂)
    (hodd₁ : Odd g₁) (hodd₂ : Odd g₂) (hsq₁ : Squarefree g₁) (hsq₂ : Squarefree g₂)
    {w₁ w₂ : GaussianInt} (hprim₁ : IsPrimitive w₁) (hprim₂ : IsPrimitive w₂) :
    let L := Nat.lcm g₁ g₂
    let P := 8 * L
    (1 / (P : ℝ) ^ 2) *
      (∑ rx ∈ Finset.range P, ∑ ry ∈ Finset.range P,
        if (2 : ℤ) ∣ (rx : ℤ) ∧ ¬ (2 : ℤ) ∣ (ry : ℤ) ∧
           (((w₁ * (⟨(rx : ℤ), (ry : ℤ)⟩ : GaussianInt)).im : ZMod 8) = 1) ∧
           (((w₂ * (⟨(rx : ℤ), (ry : ℤ)⟩ : GaussianInt)).im : ZMod 8) = 1) then
          64 * (psiMod g₁ w₁ ⟨(rx : ℤ), (ry : ℤ)⟩ / (Nat.totient g₁ : ℝ)) *
               (psiMod g₂ w₂ ⟨(rx : ℤ), (ry : ℤ)⟩ / (Nat.totient g₂ : ℝ))
        else 0) =
    if g₁ = g₂ ∧ (g₁ : ℤ) ∣ detIm w₁ w₂ then dispC8 w₁ w₂ * ((1 : ℝ) / (Nat.totient g₁ : ℝ)) else 0 := by
  dsimp only
  set L := Nat.lcm g₁ g₂; set P := 8 * L
  have hL_pos : 1 ≤ L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hL_odd : Odd L := by
    have hnot2 : ¬ 2 ∣ L := by
      intro h2
      rcases Nat.prime_two.dvd_mul.mp (dvd_trans h2 (Nat.lcm_dvd_mul g₁ g₂)) with h | h
      · have h1 := Nat.odd_iff.mp hodd₁; have h2' := Nat.dvd_iff_mod_eq_zero.mp h; omega
      · have h1 := Nat.odd_iff.mp hodd₂; have h2' := Nat.dvd_iff_mod_eq_zero.mp h; omega
    rw [Nat.odd_iff]; omega
  have hcop8L : Nat.Coprime 8 L := by
    have : Nat.Coprime 2 L := Nat.coprime_two_left.mpr hL_odd
    simpa using this.pow_left 3
  have : NeZero 8 := ⟨by norm_num⟩
  have : NeZero L := ⟨by omega⟩
  have : NeZero (8 * L) := ⟨by omega⟩
  have hrew : (∑ rx ∈ Finset.range P, ∑ ry ∈ Finset.range P,
      if (2 : ℤ) ∣ (rx : ℤ) ∧ ¬ (2 : ℤ) ∣ (ry : ℤ) ∧
         (((w₁ * (⟨(rx : ℤ), (ry : ℤ)⟩ : GaussianInt)).im : ZMod 8) = 1) ∧
         (((w₂ * (⟨(rx : ℤ), (ry : ℤ)⟩ : GaussianInt)).im : ZMod 8) = 1) then
        64 * (psiMod g₁ w₁ ⟨(rx : ℤ), (ry : ℤ)⟩ / (Nat.totient g₁ : ℝ)) *
             (psiMod g₂ w₂ ⟨(rx : ℤ), (ry : ℤ)⟩ / (Nat.totient g₂ : ℝ)) else 0) =
      64 * (∑ x₈ : ZMod 8, ∑ y₈ : ZMod 8,
            if x₈.val % 2 = 0 ∧ y₈.val % 2 = 1 ∧ imMod8Pred w₁ (x₈, y₈) ∧ imMod8Pred w₂ (x₈, y₈) then (1 : ℝ) else 0) *
           (∑ xL ∈ Finset.range L, ∑ yL ∈ Finset.range L,
            (psiMod g₁ w₁ ⟨(xL : ℤ), (yL : ℤ)⟩ / (Nat.totient g₁ : ℝ)) *
            (psiMod g₂ w₂ ⟨(xL : ℤ), (yL : ℤ)⟩ / (Nat.totient g₂ : ℝ))) := by
    dsimp only [P]
    rw [sum_range_eq_zmod_local (N := 8 * L)]
    simp_rw [sum_range_eq_zmod_local (N := 8 * L)]
    rw [sum_zmod_crt_local hcop8L]; simp_rw [sum_zmod_crt_local hcop8L]
    have hfac : ∀ (x₁ y₁ : ZMod 8) (x₂ y₂ : ZMod L),
        (let rx := ((ZMod.chineseRemainder hcop8L).symm (x₁, x₂)).val
         let ry := ((ZMod.chineseRemainder hcop8L).symm (y₁, y₂)).val
         if (2 : ℤ) ∣ (rx : ℤ) ∧ ¬ (2 : ℤ) ∣ (ry : ℤ) ∧
            (((w₁ * (⟨(rx : ℤ), (ry : ℤ)⟩ : GaussianInt)).im : ZMod 8) = 1) ∧
            (((w₂ * (⟨(rx : ℤ), (ry : ℤ)⟩ : GaussianInt)).im : ZMod 8) = 1) then
           64 * (psiMod g₁ w₁ ⟨(rx : ℤ), (ry : ℤ)⟩ / (Nat.totient g₁ : ℝ)) *
                (psiMod g₂ w₂ ⟨(rx : ℤ), (ry : ℤ)⟩ / (Nat.totient g₂ : ℝ)) else 0) =
        64 * (if x₁.val % 2 = 0 ∧ y₁.val % 2 = 1 ∧ imMod8Pred w₁ (x₁, y₁) ∧ imMod8Pred w₂ (x₁, y₁) then (1 : ℝ) else 0) *
             ((psiMod g₁ w₁ ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩ / (Nat.totient g₁ : ℝ)) *
              (psiMod g₂ w₂ ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩ / (Nat.totient g₂ : ℝ))) := by
      intro x₁ y₁ x₂ y₂; dsimp only
      set rx := ((ZMod.chineseRemainder hcop8L).symm (x₁, x₂)).val
      set ry := ((ZMod.chineseRemainder hcop8L).symm (y₁, y₂)).val
      have hx8 := crt_symm_dvd_left hcop8L x₁ x₂
      have hy8 := crt_symm_dvd_left hcop8L y₁ y₂
      have hxL := crt_symm_dvd_right hcop8L x₁ x₂
      have hyL := crt_symm_dvd_right hcop8L y₁ y₂
      have hrx_z8 : (rx : ZMod 8) = x₁ := by
        have h0 : (((rx : ℤ) - (x₁.val : ℤ) : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr hx8
        push_cast at h0; rw [ZMod.natCast_zmod_val] at h0; exact sub_eq_zero.mp h0
      have hry_z8 : (ry : ZMod 8) = y₁ := by
        have h0 : (((ry : ℤ) - (y₁.val : ℤ) : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr hy8
        push_cast at h0; rw [ZMod.natCast_zmod_val] at h0; exact sub_eq_zero.mp h0
      have h2x : (2 : ℤ) ∣ (rx : ℤ) ↔ x₁.val % 2 = 0 := by
        rcases hx8 with ⟨t, ht⟩; constructor
        · rintro ⟨s, hs⟩; omega
        · intro h0; exact ⟨((rx : ℤ) / 2), by omega⟩
      have h2y : ¬ (2 : ℤ) ∣ (ry : ℤ) ↔ y₁.val % 2 = 1 := by
        rcases hy8 with ⟨t, ht⟩; constructor
        · intro hnd; by_contra hne; apply hnd; exact ⟨((ry : ℤ) / 2), by omega⟩
        · rintro h1 ⟨s, hs⟩; omega
      have him_eq : ∀ w : GaussianInt, (((w * (⟨(rx : ℤ), (ry : ℤ)⟩ : GaussianInt)).im : ZMod 8) = 1) ↔
          imMod8Pred w (x₁, y₁) := fun w => by
        unfold imMod8Pred; rw [gmul_im]; push_cast [hrx_z8, hry_z8]; rw [add_comm]
      rw [psiMod_mod_congr (z₁ := ⟨(rx : ℤ), (ry : ℤ)⟩) (z₂ := ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩)
            (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left g₁ g₂)) hxL)
            (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left g₁ g₂)) hyL),
          psiMod_mod_congr (z₁ := ⟨(rx : ℤ), (ry : ℤ)⟩) (z₂ := ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩)
            (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right g₁ g₂)) hxL)
            (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right g₁ g₂)) hyL)]
      have hcond_iff : ((2 : ℤ) ∣ (rx : ℤ) ∧ ¬ (2 : ℤ) ∣ (ry : ℤ) ∧
            (((w₁ * (⟨(rx : ℤ), (ry : ℤ)⟩ : GaussianInt)).im : ZMod 8) = 1) ∧
            (((w₂ * (⟨(rx : ℤ), (ry : ℤ)⟩ : GaussianInt)).im : ZMod 8) = 1)) ↔
          (x₁.val % 2 = 0 ∧ y₁.val % 2 = 1 ∧ imMod8Pred w₁ (x₁, y₁) ∧ imMod8Pred w₂ (x₁, y₁)) := by
        rw [h2x, h2y, him_eq w₁, him_eq w₂]
      by_cases hc : x₁.val % 2 = 0 ∧ y₁.val % 2 = 1 ∧ imMod8Pred w₁ (x₁, y₁) ∧ imMod8Pred w₂ (x₁, y₁)
      · rw [ite_eq_left (hcond_iff.mpr hc), ite_eq_left hc]; ring
      · rw [ite_eq_right (fun h => hc (hcond_iff.mp h)), ite_eq_right hc]; ring
    simp_rw [hfac]
    calc _ = ∑ x₁ : ZMod 8, ∑ y₁ : ZMod 8, ∑ x₂ : ZMod L, ∑ y₂ : ZMod L,
              64 * (if x₁.val % 2 = 0 ∧ y₁.val % 2 = 1 ∧ imMod8Pred w₁ (x₁, y₁) ∧ imMod8Pred w₂ (x₁, y₁) then (1 : ℝ) else 0) *
              ((psiMod g₁ w₁ ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩ / (Nat.totient g₁ : ℝ)) *
               (psiMod g₂ w₂ ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩ / (Nat.totient g₂ : ℝ))) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = (64 * ∑ x₁ : ZMod 8, ∑ y₁ : ZMod 8,
            if x₁.val % 2 = 0 ∧ y₁.val % 2 = 1 ∧ imMod8Pred w₁ (x₁, y₁) ∧ imMod8Pred w₂ (x₁, y₁) then (1 : ℝ) else 0) *
          (∑ x₂ : ZMod L, ∑ y₂ : ZMod L,
            (psiMod g₁ w₁ ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩ / (Nat.totient g₁ : ℝ)) *
            (psiMod g₂ w₂ ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩ / (Nat.totient g₂ : ℝ))) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; congr 1; simp_rw [← Finset.mul_sum]
      _ = _ := by
            congr 1
            symm; rw [sum_range_eq_zmod_local (N := L)]
            exact Finset.sum_congr rfl fun _ _ => sum_range_eq_zmod_local (N := L) _
  have hc8_eq : (∑ x₈ : ZMod 8, ∑ y₈ : ZMod 8,
      if x₈.val % 2 = 0 ∧ y₈.val % 2 = 1 ∧ imMod8Pred w₁ (x₈, y₈) ∧ imMod8Pred w₂ (x₈, y₈) then (1 : ℝ) else 0) =
      dispC8 w₁ w₂ := by
    unfold dispC8 z8EvenOdd
    rw [Finset.sum_filter, ← Finset.sum_product']
    have huniv : (Finset.univ : Finset (ZMod 8)) ×ˢ (Finset.univ : Finset (ZMod 8)) = Finset.univ := by ext p; simp
    rw [huniv]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h1 : z.1.val % 2 = 0 ∧ z.2.val % 2 = 1 <;>
    by_cases h2 : imMod8Pred w₁ z <;> by_cases h3 : imMod8Pred w₂ z <;> simp [h1, h2, h3]
  have horth := psiMod_orthogonality_lcm hg₁ hg₂ hsq₁ hsq₂ hprim₁ hprim₂
  dsimp only at horth
  rw [hrew, hc8_eq]
  have hP_eq : (P : ℝ) ^ 2 = 64 * (L : ℝ) ^ 2 := by dsimp only [P]; push_cast; ring
  have h1 : (1 / (P : ℝ) ^ 2) * (64 * dispC8 w₁ w₂ *
      ∑ xL ∈ Finset.range L, ∑ yL ∈ Finset.range L,
        (psiMod g₁ w₁ ⟨(xL : ℤ), (yL : ℤ)⟩ / (Nat.totient g₁ : ℝ)) *
        (psiMod g₂ w₂ ⟨(xL : ℤ), (yL : ℤ)⟩ / (Nat.totient g₂ : ℝ))) =
      dispC8 w₁ w₂ * ((1 / (L : ℝ) ^ 2) *
        ∑ xL ∈ Finset.range L, ∑ yL ∈ Finset.range L,
          (psiMod g₁ w₁ ⟨(xL : ℤ), (yL : ℤ)⟩ / (Nat.totient g₁ : ℝ)) *
          (psiMod g₂ w₂ ⟨(xL : ℤ), (yL : ℤ)⟩ / (Nat.totient g₂ : ℝ))) := by
    rw [hP_eq]; ring
  rw [h1, horth]; split_ifs <;> ring

private lemma card_tiles_cross_pairSubBoxSet_le_w {X H P N : ℕ} {w₁ w₂ : GaussianInt}
    (hP : 1 ≤ P) (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (j₁ j₂ : ℕ) :
    ((Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
      (fun ab => tileCrossesSet P (pairSubBoxSet X H w₁ w₂ j₁ j₂) ab.1 ab.2)).card ≤
    24 * (2 * N + 1) := by
  set G := Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hne1 : (w₁.re : ℝ) ≠ 0 ∨ -(w₁.im : ℝ) ≠ 0 := by
    by_contra h; push Not at h
    exact hw₁ (Zsqrtd.ext (by simp; exact Int.cast_eq_zero.mp h.1) (by simp; exact Int.cast_eq_zero.mp (neg_eq_zero.mp h.2)))
  have hne1' : (w₁.im : ℝ) ≠ 0 ∨ (w₁.re : ℝ) ≠ 0 := by
    by_contra h; push Not at h; exact hw₁ (Zsqrtd.ext (by simp; exact Int.cast_eq_zero.mp h.2) (by simp; exact Int.cast_eq_zero.mp h.1))
  have hne2 : (w₂.re : ℝ) ≠ 0 ∨ -(w₂.im : ℝ) ≠ 0 := by
    by_contra h; push Not at h
    exact hw₂ (Zsqrtd.ext (by simp; exact Int.cast_eq_zero.mp h.1) (by simp; exact Int.cast_eq_zero.mp (neg_eq_zero.mp h.2)))
  have hne2' : (w₂.im : ℝ) ≠ 0 ∨ (w₂.re : ℝ) ≠ 0 := by
    by_contra h; push Not at h; exact hw₂ (Zsqrtd.ext (by simp; exact Int.cast_eq_zero.mp h.2) (by simp; exact Int.cast_eq_zero.mp h.1))
  set L1 := G.filter (fun ab => tileCrossesLine P (w₁.re : ℝ) (-(w₁.im : ℝ)) 2 ab.1 ab.2)
  set L2 := G.filter (fun ab => tileCrossesLine P (w₁.re : ℝ) (-(w₁.im : ℝ)) (2 * (boxK X : ℝ)) ab.1 ab.2)
  set L3 := G.filter (fun ab => tileCrossesLine P (w₂.re : ℝ) (-(w₂.im : ℝ)) 2 ab.1 ab.2)
  set L4 := G.filter (fun ab => tileCrossesLine P (w₂.re : ℝ) (-(w₂.im : ℝ)) (2 * (boxK X : ℝ)) ab.1 ab.2)
  set L5 := G.filter (fun ab => tileCrossesLine P (w₁.im : ℝ) (w₁.re : ℝ) ((subLeft X H j₁ : ℝ) ^ 2) ab.1 ab.2)
  set L6 := G.filter (fun ab => tileCrossesLine P (w₁.im : ℝ) (w₁.re : ℝ) ((subRight X H j₁ : ℝ) ^ 2) ab.1 ab.2)
  set L7 := G.filter (fun ab => tileCrossesLine P (w₂.im : ℝ) (w₂.re : ℝ) ((subLeft X H j₂ : ℝ) ^ 2) ab.1 ab.2)
  set L8 := G.filter (fun ab => tileCrossesLine P (w₂.im : ℝ) (w₂.re : ℝ) ((subRight X H j₂ : ℝ) ^ 2) ab.1 ab.2)
  have hsub : G.filter (fun ab => tileCrossesSet P (pairSubBoxSet X H w₁ w₂ j₁ j₂) ab.1 ab.2) ⊆
      (((L1 ∪ L2) ∪ (L3 ∪ L4)) ∪ ((L5 ∪ L6) ∪ (L7 ∪ L8))) := by
    intro ab hab
    rcases Finset.mem_filter.mp hab with ⟨hG, ⟨z₁, hz₁, hin⟩, ⟨z₂, hz₂, hout⟩⟩
    have hz1c := tileBox_subset_closed P ab.1 ab.2 hz₁
    have hz2c := tileBox_subset_closed P ab.1 ab.2 hz₂
    rcases hin with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    have hre : ∀ w z, (w.re : ℝ) * z.1 + (-(w.im : ℝ)) * z.2 = reProdR w z := fun w z => by unfold reProdR; ring
    have him : ∀ w z, (w.im : ℝ) * z.1 + (w.re : ℝ) * z.2 = imProdR w z := fun w z => by unfold imProdR; ring
    by_cases f1 : (2 : ℝ) ≤ reProdR w₁ z₂
    · by_cases f2 : reProdR w₁ z₂ ≤ 2 * (boxK X : ℝ)
      · by_cases f3 : (2 : ℝ) ≤ reProdR w₂ z₂
        · by_cases f4 : reProdR w₂ z₂ ≤ 2 * (boxK X : ℝ)
          · by_cases f5 : (subLeft X H j₁ : ℝ) ^ 2 < imProdR w₁ z₂
            · by_cases f6 : imProdR w₁ z₂ ≤ (subRight X H j₁ : ℝ) ^ 2
              · by_cases f7 : (subLeft X H j₂ : ℝ) ^ 2 < imProdR w₂ z₂
                · have f8 : (subRight X H j₂ : ℝ) ^ 2 < imProdR w₂ z₂ := by
                    by_contra hle; push Not at hle; exact hout ⟨f1, f2, f3, f4, f5, f6, f7, hle⟩
                  exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨hG, ⟨z₁, hz1c, by rw [him]; exact h8⟩, ⟨z₂, hz2c, by rw [him]; exact f8.le⟩⟩)))
                · push Not at f7
                  exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
                    (Finset.mem_filter.mpr ⟨hG, ⟨z₂, hz2c, by rw [him]; exact f7⟩, ⟨z₁, hz1c, by rw [him]; exact h7.le⟩⟩)))
              · push Not at f6
                exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨hG, ⟨z₁, hz1c, by rw [him]; exact h6⟩, ⟨z₂, hz2c, by rw [him]; exact f6.le⟩⟩)))
            · push Not at f5
              exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨hG, ⟨z₂, hz2c, by rw [him]; exact f5⟩, ⟨z₁, hz1c, by rw [him]; exact h5.le⟩⟩)))
          · push Not at f4
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hG, ⟨z₁, hz1c, by rw [hre]; exact h4⟩, ⟨z₂, hz2c, by rw [hre]; exact f4.le⟩⟩)))
        · push Not at f3
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hG, ⟨z₂, hz2c, by rw [hre]; exact f3.le⟩, ⟨z₁, hz1c, by rw [hre]; exact h3⟩⟩)))
      · push Not at f2
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hG, ⟨z₁, hz1c, by rw [hre]; exact h2⟩, ⟨z₂, hz2c, by rw [hre]; exact f2.le⟩⟩)))
    · push Not at f1
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hG, ⟨z₂, hz2c, by rw [hre]; exact f1.le⟩, ⟨z₁, hz1c, by rw [hre]; exact h1⟩⟩)))
  have c1 : L1.card ≤ 3 * (2 * N + 1) := card_tiles_cross_line_le hP hne1
  have c2 : L2.card ≤ 3 * (2 * N + 1) := card_tiles_cross_line_le hP hne1
  have c3 : L3.card ≤ 3 * (2 * N + 1) := card_tiles_cross_line_le hP hne2
  have c4 : L4.card ≤ 3 * (2 * N + 1) := card_tiles_cross_line_le hP hne2
  have c5 : L5.card ≤ 3 * (2 * N + 1) := card_tiles_cross_line_le hP hne1'
  have c6 : L6.card ≤ 3 * (2 * N + 1) := card_tiles_cross_line_le hP hne1'
  have c7 : L7.card ≤ 3 * (2 * N + 1) := card_tiles_cross_line_le hP hne2'
  have c8 : L8.card ≤ 3 * (2 * N + 1) := card_tiles_cross_line_le hP hne2'
  have h0 := Finset.card_le_card hsub
  have u1 := Finset.card_union_le ((L1 ∪ L2) ∪ (L3 ∪ L4)) ((L5 ∪ L6) ∪ (L7 ∪ L8))
  have u2 := Finset.card_union_le (L1 ∪ L2) (L3 ∪ L4)
  have u3 := Finset.card_union_le (L5 ∪ L6) (L7 ∪ L8)
  have u4 := Finset.card_union_le L1 L2; have u5 := Finset.card_union_le L3 L4
  have u6 := Finset.card_union_le L5 L6; have u7 := Finset.card_union_le L7 L8
  omega

private lemma dispL2_per_4_bound_w {X z₀ H M G₀ : ℕ} {w₁ w₂ : GaussianInt}
    (hX : 100000 ≤ X) (hH : 1 ≤ H) (hH4 : 4 * H ≤ boxP2 X - (boxP1 X - 1))
    (hM : 1 ≤ M) (hG₀ : 1 ≤ G₀)
    (hw₁ : w₁ ∈ primaryPrimitiveSet M) (hw₂ : w₂ ∈ primaryPrimitiveSet M)
    (hdet : detIm w₁ w₂ ≠ 0)
    {g₁ g₂ j₁ j₂ : ℕ} (hg₁ : g₁ ∈ oddSqfUpTo G₀) (hg₂ : g₂ ∈ oddSqfUpTo G₀)
    (hj₁ : j₁ ∈ Finset.range H) (_hj₂ : j₂ ∈ Finset.range H) :
    |((((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) *
      (((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂)) *
      ((∑ z ∈ zBox X M,
        if ((z.re : ℝ), (z.im : ℝ)) ∈ pairSubBoxSet X H w₁ w₂ j₁ j₂ then
          (if (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im ∧ (((w₁ * z).im : ZMod 8) = 1) ∧ (((w₂ * z).im : ZMod 8) = 1) then
            64 * (psiMod g₁ w₁ z / (Nat.totient g₁ : ℝ)) * (psiMod g₂ w₂ z / (Nat.totient g₂ : ℝ)) else 0) else 0) -
       (if g₁ = g₂ ∧ (g₁ : ℤ) ∣ detIm w₁ w₂ then dispC8 w₁ w₂ * ((1 : ℝ) / (Nat.totient g₁ : ℝ)) else 0) *
        (volume (pairSubBoxSet X H w₁ w₂ j₁ j₂)).toReal)| ≤
    600000 * ((G₀ : ℝ) ^ 2 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 4) / (boxP1 X : ℝ) ^ 2 := by
  have hpp1 := mem_primaryPrimitiveSet_iff.mp hw₁
  have hpp2 := mem_primaryPrimitiveSet_iff.mp hw₂
  have hw₁_ne : w₁ ≠ 0 := fun h0 => by rw [h0] at hpp1; simp [Zsqrtd.norm] at hpp1; omega
  have hw₂_ne : w₂ ≠ 0 := fun h0 => by rw [h0] at hpp2; simp [Zsqrtd.norm] at hpp2; omega
  have hg₁' := mem_oddSqfUpTo_iff.mp hg₁; have hg₂' := mem_oddSqfUpTo_iff.mp hg₂
  set L := Nat.lcm g₁ g₂; set P := 8 * L
  have hL_pos : 1 ≤ L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hP_pos : 1 ≤ P := by omega
  have hL_le : L ≤ G₀ ^ 2 :=
    (Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.lcm_dvd_mul g₁ g₂)).trans
      (by rw [sq]; exact Nat.mul_le_mul hg₁'.2.1 hg₂'.2.1)
  have hP_le : (P : ℝ) ≤ 8 * (G₀ : ℝ) ^ 2 := by exact_mod_cast (show P ≤ 8 * G₀ ^ 2 by omega)
  set N : ℕ := Nat.sqrt (X / M) / P + 1
  let A : ℤ × ℤ → ℝ := fun xy =>
    let z : GaussianInt := ⟨xy.1, xy.2⟩
    if (2 : ℤ) ∣ xy.1 ∧ ¬ (2 : ℤ) ∣ xy.2 ∧ (((w₁ * z).im : ZMod 8) = 1) ∧ (((w₂ * z).im : ZMod 8) = 1) then
      64 * (psiMod g₁ w₁ z / (Nat.totient g₁ : ℝ)) * (psiMod g₂ w₂ z / (Nat.totient g₂ : ℝ)) else 0
  have hA_per : ∀ x y dx dy : ℤ, A (x + dx * (P : ℤ), y + dy * (P : ℤ)) = A (x, y) := by
    intro x y dx dy; dsimp only [A]
    have hP8 : (8 : ℤ) ∣ (P : ℤ) := ⟨(L : ℤ), by dsimp only [P]; push_cast; ring⟩
    have h2x : (2 : ℤ) ∣ (x + dx * (P : ℤ)) ↔ (2 : ℤ) ∣ x :=
      dvd_add_left (dvd_mul_of_dvd_right (dvd_trans ⟨4, by norm_num⟩ hP8) _)
    have h2y : ¬ (2 : ℤ) ∣ (y + dy * (P : ℤ)) ↔ ¬ (2 : ℤ) ∣ y :=
      not_congr (dvd_add_left (dvd_mul_of_dvd_right (dvd_trans ⟨4, by norm_num⟩ hP8) _))
    have hP8z : (P : ZMod 8) = 0 := by
      rw [← Int.cast_natCast, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hP8
    have h8x : ((x + dx * (P : ℤ) : ℤ) : ZMod 8) = (x : ZMod 8) := by push_cast; rw [hP8z]; ring
    have h8y : ((y + dy * (P : ℤ) : ℤ) : ZMod 8) = (y : ZMod 8) := by push_cast; rw [hP8z]; ring
    have him8 : ∀ w : GaussianInt,
        (((w * (⟨x + dx * (P : ℤ), y + dy * (P : ℤ)⟩ : GaussianInt)).im : ZMod 8) = 1) ↔
        (((w * (⟨x, y⟩ : GaussianInt)).im : ZMod 8) = 1) := fun w => by
      rw [gmul_im, gmul_im]; push_cast [h8x, h8y]; rfl
    have hpg1 : (g₁ : ℤ) ∣ (P : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_trans (Nat.dvd_lcm_left g₁ g₂) ⟨8, by dsimp only [P]; ring⟩)
    have hpg2 : (g₂ : ℤ) ∣ (P : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_trans (Nat.dvd_lcm_right g₁ g₂) ⟨8, by dsimp only [P]; ring⟩)
    rw [psiMod_mod_congr (z₁ := ⟨x + dx * (P : ℤ), y + dy * (P : ℤ)⟩) (z₂ := ⟨x, y⟩)
          (by simpa using dvd_mul_of_dvd_right hpg1 dx) (by simpa using dvd_mul_of_dvd_right hpg1 dy),
        psiMod_mod_congr (z₁ := ⟨x + dx * (P : ℤ), y + dy * (P : ℤ)⟩) (z₂ := ⟨x, y⟩)
          (by simpa using dvd_mul_of_dvd_right hpg2 dx) (by simpa using dvd_mul_of_dvd_right hpg2 dy)]
    simp only [h2x, h2y, him8 w₁, him8 w₂]
  have hA_bd : ∀ x y : ℤ, |A (x, y)| ≤ 64 := fun x y => by
    dsimp only [A]; split_ifs
    · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 64)]
      have b1 := abs_psiMod_div_totient_le_one hg₁'.1 hg₁'.2.2.2 w₁ ⟨x, y⟩
      have b2 := abs_psiMod_div_totient_le_one hg₂'.1 hg₂'.2.2.2 w₂ ⟨x, y⟩
      nlinarith [abs_nonneg (psiMod g₁ w₁ ⟨x, y⟩ / (Nat.totient g₁ : ℝ)),
                 abs_nonneg (psiMod g₂ w₂ ⟨x, y⟩ / (Nat.totient g₂ : ℝ))]
    · rw [abs_zero]; norm_num
  have hS_sub : pairSubBoxSet X H w₁ w₂ j₁ j₂ ⊆
      Set.Ico (-((N : ℤ) : ℝ) * (P : ℝ)) ((((N : ℤ) + 1 : ℤ) : ℝ) * (P : ℝ)) ×ˢ
      Set.Ico (-((N : ℤ) : ℝ) * (P : ℝ)) ((((N : ℤ) + 1 : ℤ) : ℝ) * (P : ℝ)) := by
    intro z hz
    have hz_norm : z.1 ^ 2 + z.2 ^ 2 ≤ (X : ℝ) / (M : ℝ) := by
      have hR_le : (subRight X H j₁ : ℝ) ≤ (boxP2 X : ℝ) := by exact_mod_cast subRight_le_boxP2 hX hH (Finset.mem_range.mp hj₁)
      have him_le : imProdR w₁ z ≤ (boxP2 X : ℝ) ^ 2 :=
        hz.2.2.2.2.2.1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 2)
      have hbox_le : (2 * (boxK X : ℝ)) ^ 2 + ((boxP2 X : ℝ) ^ 2) ^ 2 ≤ (X : ℝ) := by
        have hcast : (((2 * boxK X) ^ 2 + (boxP2 X) ^ 4 : ℕ) : ℝ) ≤ (X : ℝ) := by
          exact_mod_cast box_sum_le (X := X) (k := boxK X) (b := boxP2 X) le_rfl le_rfl
        push_cast at hcast; linarith
      have hwn_ge : (M : ℝ) ≤ (w₁.norm : ℝ) := by exact_mod_cast hpp1.1
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hre_sq : (reProdR w₁ z) ^ 2 ≤ (2 * (boxK X : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith [hz.1]) hz.2.1 2
      have him_sq : (imProdR w₁ z) ^ 2 ≤ ((boxP2 X : ℝ) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (le_trans (sq_nonneg _) hz.2.2.2.2.1.le) him_le 2
      have hnorm_eq := reProdR_sq_add_imProdR_sq w₁ z
      rw [le_div_iff₀ hM_pos]
      have h1 : (M : ℝ) * (z.1 ^ 2 + z.2 ^ 2) ≤ (w₁.norm : ℝ) * (z.1 ^ 2 + z.2 ^ 2) :=
        mul_le_mul_of_nonneg_right hwn_ge (by positivity)
      linarith
    have hNP : Real.sqrt ((X : ℝ) / (M : ℝ)) < (N : ℝ) * (P : ℝ) := by
      have hsq : Real.sqrt ((X : ℝ) / (M : ℝ)) < (Nat.sqrt (X / M) : ℝ) + 1 := by
        have h1 : (X : ℝ) / (M : ℝ) < ((Nat.sqrt (X / M) : ℝ) + 1) ^ 2 := by
          have hdiv : (X : ℝ) / (M : ℝ) < ((X / M : ℕ) : ℝ) + 1 := by
            have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
            rw [div_lt_iff₀ hM_pos]
            have hlt : X < (X / M + 1) * M := by rw [mul_comm]; exact Nat.lt_mul_div_succ X (by omega)
            have hltR : (X : ℝ) < (((X / M : ℕ) : ℝ) + 1) * (M : ℝ) := by exact_mod_cast hlt
            linarith
          have hsq' : ((X / M : ℕ) : ℝ) + 1 ≤ ((Nat.sqrt (X / M) : ℝ) + 1) ^ 2 := by
            have hlt := Nat.lt_succ_sqrt (X / M)
            have hnat : X / M + 1 ≤ (Nat.sqrt (X / M) + 1) ^ 2 := by
              rw [sq]; exact Nat.succ_le_of_lt (by simpa [Nat.succ_eq_add_one] using hlt)
            exact_mod_cast hnat
          linarith
        exact (Real.sqrt_lt' (by positivity)).mpr h1
      have hNP_nat : Nat.sqrt (X / M) + 1 ≤ N * P := by
        dsimp only [N]; have := Nat.lt_mul_div_succ (Nat.sqrt (X / M)) (by omega : 0 < P)
        rw [mul_comm] at this; omega
      have hNP_R : (Nat.sqrt (X / M) : ℝ) + 1 ≤ (N : ℝ) * (P : ℝ) := by exact_mod_cast hNP_nat
      linarith
    have hx_abs : |z.1| ≤ Real.sqrt ((X : ℝ) / (M : ℝ)) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [hz_norm, sq_nonneg z.2])
    have hy_abs : |z.2| ≤ Real.sqrt ((X : ℝ) / (M : ℝ)) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [hz_norm, sq_nonneg z.1])
    have hP_R : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    rw [abs_le] at hx_abs hy_abs
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (push_cast; linarith)
  set boxInt := Finset.Ico (-(N : ℤ) * (P : ℤ)) (((N : ℤ) + 1) * (P : ℤ))
  have hz_eq_box : (∑ z ∈ zBox X M, if ((z.re : ℝ), (z.im : ℝ)) ∈ pairSubBoxSet X H w₁ w₂ j₁ j₂ then A (z.re, z.im) else 0) =
      ∑ x ∈ boxInt, ∑ y ∈ boxInt, if ((x : ℝ), (y : ℝ)) ∈ pairSubBoxSet X H w₁ w₂ j₁ j₂ then A (x, y) else 0 := by
    rw [← Finset.sum_product']
    have hsub_z : (zBox X M).filter (fun z => ((z.re : ℝ), (z.im : ℝ)) ∈ pairSubBoxSet X H w₁ w₂ j₁ j₂) =
        ((boxInt ×ˢ boxInt).filter (fun xy => ((xy.1 : ℝ), (xy.2 : ℝ)) ∈ pairSubBoxSet X H w₁ w₂ j₁ j₂)).image
          (fun xy => (⟨xy.1, xy.2⟩ : GaussianInt)) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, boxInt, Finset.mem_Ico]
      constructor
      · rintro ⟨_, hzS⟩
        have hzb := hS_sub hzS
        have hx1 : -(N : ℤ) * (P : ℤ) ≤ z.re := by
          have h1 := hzb.1.1; dsimp only at h1; exact_mod_cast (by push_cast at h1 ⊢; exact h1 : ((-(N : ℤ) * (P : ℤ) : ℤ) : ℝ) ≤ (z.re : ℝ))
        have hx2 : z.re < ((N : ℤ) + 1) * (P : ℤ) := by
          have h1 := hzb.1.2; dsimp only at h1; exact_mod_cast (by push_cast at h1 ⊢; exact h1 : (z.re : ℝ) < ((((N : ℤ) + 1) * (P : ℤ) : ℤ) : ℝ))
        have hy1 : -(N : ℤ) * (P : ℤ) ≤ z.im := by
          have h1 := hzb.2.1; dsimp only at h1; exact_mod_cast (by push_cast at h1 ⊢; exact h1 : ((-(N : ℤ) * (P : ℤ) : ℤ) : ℝ) ≤ (z.im : ℝ))
        have hy2 : z.im < ((N : ℤ) + 1) * (P : ℤ) := by
          have h1 := hzb.2.2; dsimp only at h1; exact_mod_cast (by push_cast at h1 ⊢; exact h1 : (z.im : ℝ) < ((((N : ℤ) + 1) * (P : ℤ) : ℤ) : ℝ))
        exact ⟨(z.re, z.im), ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hzS⟩, rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨_, hzS⟩, rfl⟩
        have hR_le : (subRight X H j₁ : ℝ) ≤ (boxP2 X : ℝ) := by exact_mod_cast subRight_le_boxP2 hX hH (Finset.mem_range.mp hj₁)
        have hbox_le : (2 * (boxK X : ℝ)) ^ 2 + ((boxP2 X : ℝ) ^ 2) ^ 2 ≤ (X : ℝ) := by
          have hcast : (((2 * boxK X) ^ 2 + (boxP2 X) ^ 4 : ℕ) : ℝ) ≤ (X : ℝ) := by
            exact_mod_cast box_sum_le (X := X) (k := boxK X) (b := boxP2 X) le_rfl le_rfl
          push_cast at hcast; linarith
        have him_le : imProdR w₁ ((x : ℝ), (y : ℝ)) ≤ (boxP2 X : ℝ) ^ 2 :=
          hzS.2.2.2.2.2.1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 2)
        have hre_sq : (reProdR w₁ ((x : ℝ), (y : ℝ))) ^ 2 ≤ (2 * (boxK X : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by linarith [hzS.1]) hzS.2.1 2
        have him_sq : (imProdR w₁ ((x : ℝ), (y : ℝ))) ^ 2 ≤ ((boxP2 X : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (le_trans (sq_nonneg _) hzS.2.2.2.2.1.le) him_le 2
        have hnorm_eq := reProdR_sq_add_imProdR_sq w₁ ((x : ℝ), (y : ℝ))
        have hwn_ge : (M : ℝ) ≤ (w₁.norm : ℝ) := by exact_mod_cast hpp1.1
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
        have hz_norm_R : ((⟨x, y⟩ : GaussianInt).norm : ℝ) = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by rw [gnorm_eq]; push_cast; ring
        have hzn_pos : (1 : ℤ) ≤ (⟨x, y⟩ : GaussianInt).norm := by
          have h4 : (4 : ℝ) ≤ (reProdR w₁ ((x : ℝ), (y : ℝ))) ^ 2 := by
            have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hzS.1 2; linarith
          have hprod_pos : (0 : ℝ) < (w₁.norm : ℝ) * ((⟨x, y⟩ : GaussianInt).norm : ℝ) := by
            rw [hz_norm_R]; linarith [hnorm_eq, sq_nonneg (imProdR w₁ ((x : ℝ), (y : ℝ)))]
          have hwn_pos : (0 : ℝ) < (w₁.norm : ℝ) := by linarith
          have hzn_rpos : (0 : ℝ) < ((⟨x, y⟩ : GaussianInt).norm : ℝ) := pos_of_mul_pos_right hprod_pos hwn_pos.le
          have : (0 : ℤ) < (⟨x, y⟩ : GaussianInt).norm := by exact_mod_cast hzn_rpos
          omega
        have hzn_le : (⟨x, y⟩ : GaussianInt).norm ≤ (X / M : ℤ) := by
          have hmul : (M : ℤ) * (⟨x, y⟩ : GaussianInt).norm ≤ (X : ℤ) := by
            have hmulR : (M : ℝ) * ((⟨x, y⟩ : GaussianInt).norm : ℝ) ≤ (X : ℝ) := by
              rw [hz_norm_R]
              have h1 : (M : ℝ) * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) ≤ (w₁.norm : ℝ) * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right hwn_ge (by positivity)
              linarith
            exact_mod_cast hmulR
          have hnat : (⟨x, y⟩ : GaussianInt).norm.natAbs ≤ X / M := by
            rw [Nat.le_div_iff_mul_le (by omega : 0 < M)]
            have h1 : ((M * (⟨x, y⟩ : GaussianInt).norm.natAbs : ℕ) : ℤ) ≤ (X : ℤ) := by
              rw [Nat.cast_mul, Int.natAbs_of_nonneg (by omega : 0 ≤ (⟨x, y⟩ : GaussianInt).norm)]; exact hmul
            rw [mul_comm] at h1; exact_mod_cast h1
          have : ((⟨x, y⟩ : GaussianInt).norm.natAbs : ℤ) ≤ (X / M : ℤ) := by exact_mod_cast hnat
          rwa [Int.natAbs_of_nonneg (by omega : 0 ≤ (⟨x, y⟩ : GaussianInt).norm)] at this
        exact ⟨mem_zBox_iff.mpr ⟨hzn_pos, hzn_le⟩, hzS⟩
    rw [← Finset.sum_filter (s := zBox X M), ← Finset.sum_filter (s := boxInt ×ˢ boxInt), hsub_z,
      Finset.sum_image (fun a _ b _ h => Prod.ext (congrArg Zsqrtd.re h) (congrArg Zsqrtd.im h))]
  have htiling := abs_periodic_sum_sub_integral_le (N := N) hP_pos A 64 (by norm_num) hA_per hA_bd
    (pairSubBoxSet X H w₁ w₂ j₁ j₂) (measurableSet_pairSubBoxSet hdet j₁ j₂) hS_sub (24 * (2 * N + 1))
    (card_tiles_cross_pairSubBoxSet_le_w hP_pos hw₁_ne hw₂_ne j₁ j₂)
  dsimp only at htiling
  have havg_eq := mod8_lcm_psiMod_avg_w hg₁'.1 hg₂'.1 hg₁'.2.2.1 hg₂'.2.2.1 hg₁'.2.2.2 hg₂'.2.2.2 hpp1.2.2.2 hpp2.2.2.2
  dsimp only at havg_eq
  rw [havg_eq] at htiling
  rw [hz_eq_box, abs_mul]
  have hc1_nn : 0 ≤ ((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁ :=
    div_nonneg (Nat.cast_nonneg _) (subSqLen_nonneg X H j₁)
  have hc2_nn : 0 ≤ ((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂ :=
    div_nonneg (Nat.cast_nonneg _) (subSqLen_nonneg X H j₂)
  have hc1_le : ((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁ ≤ 1 / (boxP1 X : ℝ) :=
    subCoeff_le_inv_boxP1 hX (by have := subLeft_lt_subRight_of_hH4 (j := j₁) hH hH4; omega)
  have hc2_le : ((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂ ≤ 1 / (boxP1 X : ℝ) :=
    subCoeff_le_inv_boxP1 hX (by have := subLeft_lt_subRight_of_hH4 (j := j₂) hH hH4; omega)
  rw [abs_of_nonneg (mul_nonneg hc1_nn hc2_nn)]
  have hNP_bd : (P : ℝ) ^ 2 * ((24 * (2 * N + 1) : ℕ) : ℝ) ≤
      24 * (16 * (G₀ : ℝ) ^ 2 * Real.sqrt ((X : ℝ) / (M : ℝ)) + 192 * (G₀ : ℝ) ^ 4) := by
    have hN_le : (N : ℝ) * (P : ℝ) ≤ Real.sqrt ((X : ℝ) / (M : ℝ)) + (P : ℝ) := by
      have h1 : (Nat.sqrt (X / M) / P : ℕ) * P ≤ Nat.sqrt (X / M) := Nat.div_mul_le_self _ _
      have h2 : (Nat.sqrt (X / M) : ℝ) ≤ Real.sqrt ((X : ℝ) / (M : ℝ)) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
        have h3 : ((Nat.sqrt (X / M) ^ 2 : ℕ) : ℝ) ≤ ((X / M : ℕ) : ℝ) := by
          exact_mod_cast (by simpa [sq] using Nat.sqrt_le (X / M))
        have h4 : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / (M : ℝ) := Nat.cast_div_le
        push_cast at h3; linarith
      have h1R : ((Nat.sqrt (X / M) / P : ℕ) : ℝ) * (P : ℝ) ≤ (Nat.sqrt (X / M) : ℝ) := by exact_mod_cast h1
      dsimp only [N]; push_cast; linarith
    have hP2_le : (P : ℝ) ^ 2 ≤ 64 * (G₀ : ℝ) ^ 4 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg P) hP_le 2; linarith
    push_cast
    have h1 : (P : ℝ) ^ 2 * (24 * (2 * (N : ℝ) + 1)) = 24 * (2 * (P : ℝ) * ((N : ℝ) * (P : ℝ)) + (P : ℝ) ^ 2) := by ring
    rw [h1]
    have h2 : 2 * (P : ℝ) * ((N : ℝ) * (P : ℝ)) ≤ 2 * (P : ℝ) * Real.sqrt ((X : ℝ) / (M : ℝ)) + 2 * (P : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hN_le (show 0 ≤ 2 * (P : ℝ) by positivity)
      linarith [show 2 * (P : ℝ) * (Real.sqrt ((X : ℝ) / (M : ℝ)) + (P : ℝ)) =
        2 * (P : ℝ) * Real.sqrt ((X : ℝ) / (M : ℝ)) + 2 * (P : ℝ) ^ 2 by ring]
    have h3 : 2 * (P : ℝ) * Real.sqrt ((X : ℝ) / (M : ℝ)) ≤ 16 * (G₀ : ℝ) ^ 2 * Real.sqrt ((X : ℝ) / (M : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    linarith
  calc _ ≤ ((1 / (boxP1 X : ℝ)) * (1 / (boxP1 X : ℝ))) * (2 * 64 * (P : ℝ) ^ 2 * ((24 * (2 * N + 1) : ℕ) : ℝ)) :=
        mul_le_mul (mul_le_mul hc1_le hc2_le hc2_nn (by positivity)) htiling (abs_nonneg _) (by positivity)
    _ ≤ (1 / (boxP1 X : ℝ) ^ 2) * (128 * (24 * (16 * (G₀ : ℝ) ^ 2 * Real.sqrt ((X : ℝ) / (M : ℝ)) + 192 * (G₀ : ℝ) ^ 4))) := by
        have h1 : (1 / (boxP1 X : ℝ)) * (1 / (boxP1 X : ℝ)) = 1 / (boxP1 X : ℝ) ^ 2 := by ring
        rw [h1]; refine mul_le_mul_of_nonneg_left ?_ (by positivity); linarith
    _ ≤ 600000 * ((G₀ : ℝ) ^ 2 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 4) / (boxP1 X : ℝ) ^ 2 := by
        rw [one_div, inv_mul_eq_div]; refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        have hnn1 : 0 ≤ (G₀ : ℝ) ^ 2 * Real.sqrt ((X : ℝ) / (M : ℝ)) := by positivity
        have hnn2 : 0 ≤ (G₀ : ℝ) ^ 4 := by positivity
        linarith

/-- **Weighted `L²` identity** for `dispModelEAlpha X z₀ H M G₀ α` against `dispMainTermAlpha`
for any `α : ℕ → ℝ` with `|α m| ≤ 1`. -/
theorem dispModelEAlpha_sq_sum_sub_main_le {X z₀ H M G₀ : ℕ} {α : ℕ → ℝ}
    (hX : 100000 ≤ X) (hH : 1 ≤ H) (hH4 : 4 * H ≤ boxP2 X - (boxP1 X - 1))
    (hM : 1 ≤ M) (hXM : M ≤ X) (hG₀ : 1 ≤ G₀) (hα : ∀ m, |α m| ≤ 1) :
    let W := (boxP2 X - (boxP1 X - 1)) / H + 1
    |(∑ z ∈ zBox X M, (dispModelEAlpha X z₀ H M G₀ α z) ^ 2) - dispMainTermAlpha X z₀ H M G₀ α| ≤
      10368 * (G₀ : ℝ) ^ 2 * (X : ℝ) / (boxP1 X : ℝ) ^ 2 +
      200000000 * (M : ℝ) ^ 2 * (H : ℝ) ^ 2 *
        ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2 +
      11520 * (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 *
        (Real.log ((2 * M : ℕ) : ℝ) + 1) * (Real.log (G₀ : ℝ) + 1) := by
  dsimp only
  set W := (boxP2 X - (boxP1 X - 1)) / H + 1
  set Pset := primaryPrimitiveSet M
  set Gset := oddSqfUpTo G₀
  have hP1 : 4 ≤ boxP1 X := (box_params_ge hX).1
  have hGset_card : (Gset.card : ℝ) ≤ (G₀ : ℝ) := by
    have : Gset.card ≤ (Finset.Icc 1 G₀).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc] at this; exact_mod_cast (by omega : Gset.card ≤ G₀)
  let termW : GaussianInt → GaussianInt → ℝ := fun w z =>
    if (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im ∧ ((w * z).im : ZMod 8) = 1 then
      8 * boxDensityF X z₀ H w ((z.re : ℝ), (z.im : ℝ)) *
        ∑ g ∈ Gset, psiMod g w z / (Nat.totient g : ℝ)
    else 0
  have hdisp_eq : ∀ z, dispModelEAlpha X z₀ H M G₀ α z = ∑ w ∈ Pset, α w.norm.natAbs * termW w z := by
    intro z; unfold dispModelEAlpha
    by_cases hpar : (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im
    · rw [ite_eq_left hpar, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      dsimp only [termW]
      by_cases him : ((w * z).im : ZMod 8) = 1
      · rw [ite_eq_left him, ite_eq_left ⟨hpar.1, hpar.2, him⟩]; ring
      · rw [ite_eq_right him, ite_eq_right (fun h => him h.2.2), mul_zero, mul_zero]
    · rw [ite_eq_right hpar]; symm
      exact Finset.sum_eq_zero fun w _ => by
        dsimp only [termW]; rw [ite_eq_right (fun h => hpar ⟨h.1, h.2.1⟩), mul_zero]
  have hsq_split : (∑ z ∈ zBox X M, (dispModelEAlpha X z₀ H M G₀ α z) ^ 2) =
      (∑ z ∈ zBox X M, ∑ w ∈ Pset, (α w.norm.natAbs * termW w z) ^ 2) +
      (∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        (α w₁.norm.natAbs * α w₂.norm.natAbs) * ∑ z ∈ zBox X M, termW w₁ z * termW w₂ z) := by
    have h1 : ∀ z ∈ zBox X M, (dispModelEAlpha X z₀ H M G₀ α z) ^ 2 =
        (∑ w ∈ Pset, (α w.norm.natAbs * termW w z) ^ 2) +
        ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          (α w₁.norm.natAbs * α w₂.norm.natAbs) * (termW w₁ z * termW w₂ z) := by
      intro z _; rw [hdisp_eq z, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w₁ hw₁ => ?_
      have hsplit2 : (∑ w₂ ∈ Pset, α w₁.norm.natAbs * termW w₁ z * (α w₂.norm.natAbs * termW w₂ z)) =
          (∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ = 0), α w₁.norm.natAbs * termW w₁ z * (α w₂.norm.natAbs * termW w₂ z)) +
          (∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), α w₁.norm.natAbs * termW w₁ z * (α w₂.norm.natAbs * termW w₂ z)) := by
        simpa only [ne_eq] using (Finset.sum_filter_add_sum_filter_not Pset (fun w₂ => detIm w₁ w₂ = 0) _).symm
      rw [hsplit2]; congr 1
      · have hfilt_eq : Pset.filter (fun w₂ => detIm w₁ w₂ = 0) = {w₁} := by
          ext w₂; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨hw₂, hd⟩ => ((detIm_eq_zero_iff_eq_of_primaryPrimitive hw₁ hw₂).mp hd).symm,
                 fun h => h.symm ▸ ⟨hw₁, (detIm_eq_zero_iff_eq_of_primaryPrimitive hw₁ hw₁).mpr rfl⟩⟩
        rw [hfilt_eq, Finset.sum_singleton, sq]
      · exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  have hdiag : |∑ z ∈ zBox X M, ∑ w ∈ Pset, (α w.norm.natAbs * termW w z) ^ 2| ≤
      10368 * (G₀ : ℝ) ^ 2 * (X : ℝ) / (boxP1 X : ℝ) ^ 2 := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hpt : ∀ w z, (α w.norm.natAbs * termW w z) ^ 2 ≤ 64 * (G₀ : ℝ) ^ 2 / (boxP1 X : ℝ) ^ 2 := by
      intro w z
      have hαsq : (α w.norm.natAbs) ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hα _) 2).trans_eq (one_pow 2)
      have htw : (termW w z) ^ 2 ≤ 64 * (G₀ : ℝ) ^ 2 / (boxP1 X : ℝ) ^ 2 := by
        dsimp only [termW]; split_ifs
        · have hbd_nn := boxDensityF_nonneg X z₀ H w ((z.re : ℝ), (z.im : ℝ))
          have hbd_le := boxDensityF_le (z₀ := z₀) (H := H) hX w ((z.re : ℝ), (z.im : ℝ))
          have hpsi : |∑ g ∈ Gset, psiMod g w z / (Nat.totient g : ℝ)| ≤ (G₀ : ℝ) := by
            calc _ ≤ ∑ g ∈ Gset, |psiMod g w z / (Nat.totient g : ℝ)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _g ∈ Gset, (1 : ℝ) := Finset.sum_le_sum fun g hg =>
                  abs_psiMod_div_totient_le_one (mem_oddSqfUpTo_iff.mp hg).1 (mem_oddSqfUpTo_iff.mp hg).2.2.2 w z
              _ = (Gset.card : ℝ) := by simp
              _ ≤ (G₀ : ℝ) := hGset_card
          have habs : |8 * boxDensityF X z₀ H w ((z.re : ℝ), (z.im : ℝ)) *
              ∑ g ∈ Gset, psiMod g w z / (Nat.totient g : ℝ)| ≤ 8 * (G₀ : ℝ) / (boxP1 X : ℝ) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8), abs_of_nonneg hbd_nn]
            calc _ ≤ 8 * (1 / (boxP1 X : ℝ)) * (G₀ : ℝ) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hbd_le (by norm_num)) hpsi (abs_nonneg _) (by positivity)
              _ = 8 * (G₀ : ℝ) / (boxP1 X : ℝ) := by ring
          calc _ = |8 * boxDensityF X z₀ H w ((z.re : ℝ), (z.im : ℝ)) *
                    ∑ g ∈ Gset, psiMod g w z / (Nat.totient g : ℝ)| ^ 2 := (sq_abs _).symm
            _ ≤ (8 * (G₀ : ℝ) / (boxP1 X : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
            _ = 64 * (G₀ : ℝ) ^ 2 / (boxP1 X : ℝ) ^ 2 := by ring
        · rw [zero_pow (by norm_num)]; positivity
      rw [mul_pow]
      calc (α w.norm.natAbs) ^ 2 * (termW w z) ^ 2 ≤ 1 * (termW w z) ^ 2 :=
            mul_le_mul_of_nonneg_right hαsq (sq_nonneg _)
        _ = (termW w z) ^ 2 := one_mul _
        _ ≤ _ := htw
    have hcardZ : ((zBox X M).card : ℝ) ≤ 9 * ((X : ℝ) / (M : ℝ)) := by
      have h1 : (zBox X M).card ≤ 9 * (X / M) := card_zBox_le (Nat.div_pos hXM (by omega))
      have h2 : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / (M : ℝ) := Nat.cast_div_le
      have h3 : ((zBox X M).card : ℝ) ≤ 9 * ((X / M : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have hcardP : (Pset.card : ℝ) ≤ 18 * (M : ℝ) := by exact_mod_cast card_primaryPrimitiveSet_le hM
    calc _ ≤ ∑ _z ∈ zBox X M, ∑ _w ∈ Pset, (64 * (G₀ : ℝ) ^ 2 / (boxP1 X : ℝ) ^ 2) :=
          Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => hpt w z
      _ = ((zBox X M).card : ℝ) * (Pset.card : ℝ) * (64 * (G₀ : ℝ) ^ 2 / (boxP1 X : ℝ) ^ 2) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (9 * ((X : ℝ) / (M : ℝ))) * (18 * (M : ℝ)) * (64 * (G₀ : ℝ) ^ 2 / (boxP1 X : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hcardZ hcardP (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = 10368 * (G₀ : ℝ) ^ 2 * (X : ℝ) / (boxP1 X : ℝ) ^ 2 := by
          have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
          field_simp [hM_ne]; ring
  have hoff_lattice : ∀ w₁ ∈ Pset, ∀ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
      let q := (detIm w₁ w₂).natAbs
      let q_odd := q / 2 ^ (q.factorization 2)
      |(∑ z ∈ zBox X M, termW w₁ z * termW w₂ z) -
        dispC8 w₁ w₂ * (∑ g ∈ Gset.filter (fun g => g ∣ q_odd), (1 : ℝ) / (Nat.totient g : ℝ)) *
          (∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z)| ≤
      600000 * (H : ℝ) ^ 2 * ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2 := by
    intro w₁ hw₁ w₂ hw₂; dsimp only
    have hw₂P : w₂ ∈ Pset := (Finset.mem_filter.mp hw₂).1
    have hdet : detIm w₁ w₂ ≠ 0 := (Finset.mem_filter.mp hw₂).2
    have hLHS_exp : (∑ z ∈ zBox X M, termW w₁ z * termW w₂ z) =
        ∑ g₁ ∈ Gset, ∑ g₂ ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
          ((((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) *
           (((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂)) *
          ∑ z ∈ zBox X M,
            if ((z.re : ℝ), (z.im : ℝ)) ∈ pairSubBoxSet X H w₁ w₂ j₁ j₂ then
              (if (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im ∧
                  (((w₁ * z).im : ZMod 8) = 1) ∧ (((w₂ * z).im : ZMod 8) = 1) then
                64 * (psiMod g₁ w₁ z / (Nat.totient g₁ : ℝ)) * (psiMod g₂ w₂ z / (Nat.totient g₂ : ℝ)) else 0)
            else 0 := by
      have h1 : ∀ z ∈ zBox X M, termW w₁ z * termW w₂ z =
          ∑ g₁ ∈ Gset, ∑ g₂ ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
            ((((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) *
             (((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂)) *
            (if ((z.re : ℝ), (z.im : ℝ)) ∈ pairSubBoxSet X H w₁ w₂ j₁ j₂ then
              (if (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im ∧
                  (((w₁ * z).im : ZMod 8) = 1) ∧ (((w₂ * z).im : ZMod 8) = 1) then
                64 * (psiMod g₁ w₁ z / (Nat.totient g₁ : ℝ)) * (psiMod g₂ w₂ z / (Nat.totient g₂ : ℝ)) else 0) else 0) := by
        intro z _
        have hprod := boxDensityF_mul_eq_sum_indicators (X := X) (z₀ := z₀) (H := H) w₁ w₂ ((z.re : ℝ), (z.im : ℝ))
        dsimp only [termW]
        by_cases hc : (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im ∧ (((w₁ * z).im : ZMod 8) = 1) ∧ (((w₂ * z).im : ZMod 8) = 1)
        · rw [ite_eq_left ⟨hc.1, hc.2.1, hc.2.2.1⟩, ite_eq_left ⟨hc.1, hc.2.1, hc.2.2.2⟩]
          have hfact : (8 * boxDensityF X z₀ H w₁ ((z.re : ℝ), (z.im : ℝ)) * ∑ g ∈ Gset, psiMod g w₁ z / (Nat.totient g : ℝ)) *
              (8 * boxDensityF X z₀ H w₂ ((z.re : ℝ), (z.im : ℝ)) * ∑ g ∈ Gset, psiMod g w₂ z / (Nat.totient g : ℝ)) =
              (boxDensityF X z₀ H w₁ ((z.re : ℝ), (z.im : ℝ)) * boxDensityF X z₀ H w₂ ((z.re : ℝ), (z.im : ℝ))) *
              (∑ g₁ ∈ Gset, ∑ g₂ ∈ Gset, 64 * (psiMod g₁ w₁ z / (Nat.totient g₁ : ℝ)) * (psiMod g₂ w₂ z / (Nat.totient g₂ : ℝ))) := by
            have h64 : (∑ g₁ ∈ Gset, ∑ g₂ ∈ Gset, 64 * (psiMod g₁ w₁ z / (Nat.totient g₁ : ℝ)) * (psiMod g₂ w₂ z / (Nat.totient g₂ : ℝ))) =
                64 * ((∑ g₁ ∈ Gset, psiMod g₁ w₁ z / (Nat.totient g₁ : ℝ)) * (∑ g₂ ∈ Gset, psiMod g₂ w₂ z / (Nat.totient g₂ : ℝ))) := by
              rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun g₁ _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun g₂ _ => by ring
            rw [h64]; ring
          rw [hfact, hprod, Finset.sum_mul]; simp_rw [Finset.sum_mul, Finset.mul_sum]
          calc _ = ∑ j₁ ∈ Finset.range H, ∑ g₁ ∈ Gset, ∑ j₂ ∈ Finset.range H, ∑ g₂ ∈ Gset,
                    (pairSubBoxSet X H w₁ w₂ j₁ j₂).indicator (fun _ =>
                      ((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁ * (((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂))
                      ((z.re : ℝ), (z.im : ℝ)) * (64 * (psiMod g₁ w₁ z / (Nat.totient g₁ : ℝ)) * (psiMod g₂ w₂ z / (Nat.totient g₂ : ℝ))) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ g₁ ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, ∑ g₂ ∈ Gset,
                    (pairSubBoxSet X H w₁ w₂ j₁ j₂).indicator (fun _ =>
                      ((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁ * (((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂))
                      ((z.re : ℝ), (z.im : ℝ)) * (64 * (psiMod g₁ w₁ z / (Nat.totient g₁ : ℝ)) * (psiMod g₂ w₂ z / (Nat.totient g₂ : ℝ))) :=
                  Finset.sum_comm
            _ = ∑ g₁ ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ g₂ ∈ Gset, ∑ j₂ ∈ Finset.range H,
                    (pairSubBoxSet X H w₁ w₂ j₁ j₂).indicator (fun _ =>
                      ((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁ * (((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂))
                      ((z.re : ℝ), (z.im : ℝ)) * (64 * (psiMod g₁ w₁ z / (Nat.totient g₁ : ℝ)) * (psiMod g₂ w₂ z / (Nat.totient g₂ : ℝ))) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ g₁ ∈ Gset, ∑ g₂ ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
                    (pairSubBoxSet X H w₁ w₂ j₁ j₂).indicator (fun _ =>
                      ((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁ * (((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂))
                      ((z.re : ℝ), (z.im : ℝ)) * (64 * (psiMod g₁ w₁ z / (Nat.totient g₁ : ℝ)) * (psiMod g₂ w₂ z / (Nat.totient g₂ : ℝ))) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun g₂ _ =>
                  Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by
                  rw [ite_eq_left hc]; by_cases hm : ((z.re : ℝ), (z.im : ℝ)) ∈ pairSubBoxSet X H w₁ w₂ j₁ j₂
                  · rw [Set.indicator_of_mem hm, ite_eq_left hm]
                  · rw [Set.indicator_of_notMem hm, ite_eq_right hm, zero_mul, mul_zero]
        · have hlhs0 : (if (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im ∧ (((w₁ * z).im : ZMod 8) = 1) then
              8 * boxDensityF X z₀ H w₁ ((z.re : ℝ), (z.im : ℝ)) * ∑ g ∈ Gset, psiMod g w₁ z / (Nat.totient g : ℝ) else 0) *
              (if (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im ∧ (((w₂ * z).im : ZMod 8) = 1) then
              8 * boxDensityF X z₀ H w₂ ((z.re : ℝ), (z.im : ℝ)) * ∑ g ∈ Gset, psiMod g w₂ z / (Nat.totient g : ℝ) else 0) = 0 := by
            by_cases h1 : (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im ∧ (((w₁ * z).im : ZMod 8) = 1)
            · have h2 : ¬ ((2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im ∧ (((w₂ * z).im : ZMod 8) = 1)) := fun h => hc ⟨h1.1, h1.2.1, h1.2.2, h.2.2⟩
              rw [ite_eq_right h2, mul_zero]
            · rw [ite_eq_right h1, zero_mul]
          rw [hlhs0]; symm
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right hc, ite_self, mul_zero]
      rw [Finset.sum_congr rfl h1]
      calc _ = ∑ g₁ ∈ Gset, ∑ z ∈ zBox X M, ∑ g₂ ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, _ := Finset.sum_comm
        _ = ∑ g₁ ∈ Gset, ∑ g₂ ∈ Gset, ∑ z ∈ zBox X M, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ g₁ ∈ Gset, ∑ g₂ ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ z ∈ zBox X M, ∑ j₂ ∈ Finset.range H, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ g₁ ∈ Gset, ∑ g₂ ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, ∑ z ∈ zBox X M, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by simp_rw [← Finset.mul_sum]
    have hRHS_exp : dispC8 w₁ w₂ * (∑ g ∈ Gset.filter (fun g => g ∣ (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)),
          (1 : ℝ) / (Nat.totient g : ℝ)) *
        (∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z) =
        ∑ g₁ ∈ Gset, ∑ g₂ ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
          ((((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) *
           (((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂)) *
          ((if g₁ = g₂ ∧ (g₁ : ℤ) ∣ detIm w₁ w₂ then dispC8 w₁ w₂ * ((1 : ℝ) / (Nat.totient g₁ : ℝ)) else 0) *
           (volume (pairSubBoxSet X H w₁ w₂ j₁ j₂)).toReal) := by
      have hint_exp : (∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z) =
          ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
            ((((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁) *
             (((subRoughs X z₀ H j₂).card : ℝ) / subSqLen X H j₂)) *
            (volume (pairSubBoxSet X H w₁ w₂ j₁ j₂)).toReal := by
        rw [funext (boxDensityF_mul_eq_sum_indicators w₁ w₂),
          integral_finsetSum _ (fun j₁ _ => integrable_finsetSum _ fun j₂ _ => integrable_pairSubBoxIndicator hdet j₁ j₂ _)]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [integral_finsetSum _ (fun j₂ _ => integrable_pairSubBoxIndicator hdet j₁ j₂ _)]
        refine Finset.sum_congr rfl fun j₂ _ => ?_
        rw [integral_indicator_const _ (measurableSet_pairSubBoxSet hdet j₁ j₂), smul_eq_mul, mul_comm]; rfl
      have hdiag_g : dispC8 w₁ w₂ * (∑ g ∈ Gset.filter (fun g => g ∣ (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)),
            (1 : ℝ) / (Nat.totient g : ℝ)) =
          ∑ g₁ ∈ Gset, ∑ g₂ ∈ Gset, if g₁ = g₂ ∧ (g₁ : ℤ) ∣ detIm w₁ w₂ then dispC8 w₁ w₂ * ((1 : ℝ) / (Nat.totient g₁ : ℝ)) else 0 := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g₁ hg₁ => ?_
        have hodd₁ := (mem_oddSqfUpTo_iff.mp hg₁).2.2.1
        have hiff := odd_dvd_qOdd_iff_dvd_detIm (w₁ := w₁) (w₂ := w₂) hodd₁
        dsimp only at hiff
        rw [Finset.sum_eq_single g₁]
        · by_cases hd : (g₁ : ℤ) ∣ detIm w₁ w₂
          · rw [ite_eq_left (hiff.mpr hd), ite_eq_left ⟨rfl, hd⟩]
          · rw [ite_eq_right (fun h => hd (hiff.mp h)), mul_zero, ite_eq_right (fun h => hd h.2)]
        · intro g₂ _ hne; exact ite_eq_right (fun h => hne h.1.symm)
        · intro hnot; exact absurd hg₁ hnot
      rw [hdiag_g, hint_exp, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g₁ _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun g₂ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j₂ _ => by ring
    rw [hLHS_exp, hRHS_exp]; simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    calc _ ≤ ∑ g₁ ∈ Gset, ∑ g₂ ∈ Gset, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
            600000 * ((G₀ : ℝ) ^ 2 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 4) / (boxP1 X : ℝ) ^ 2 :=
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g₁ hg₁ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g₂ hg₂ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₁ hj₁ =>
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₂ hj₂ =>
                  dispL2_per_4_bound_w (z₀ := z₀) hX hH hH4 hM hG₀ hw₁ hw₂P hdet hg₁ hg₂ hj₁ hj₂)))))
      _ = (Gset.card : ℝ) ^ 2 * (H : ℝ) ^ 2 *
            (600000 * ((G₀ : ℝ) ^ 2 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 4) / (boxP1 X : ℝ) ^ 2) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (G₀ : ℝ) ^ 2 * (H : ℝ) ^ 2 *
            (600000 * ((G₀ : ℝ) ^ 2 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 4) / (boxP1 X : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hGset_card 2) (sq_nonneg _)) (by positivity)
      _ = _ := by ring
  rw [hsq_split]
  set S_off := ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
    (α w₁.norm.natAbs * α w₂.norm.natAbs) * ∑ z ∈ zBox X M, termW w₁ z * termW w₂ z
  set S_int := ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
    let q := (detIm w₁ w₂).natAbs; let q_odd := q / 2 ^ (q.factorization 2)
    (α w₁.norm.natAbs * α w₂.norm.natAbs) *
      (dispC8 w₁ w₂ * (∑ g ∈ Gset.filter (fun g => g ∣ q_odd), (1 : ℝ) / (Nat.totient g : ℝ)) *
        (∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z))
  have hα_prod : ∀ w₁ w₂ : GaussianInt, |α w₁.norm.natAbs * α w₂.norm.natAbs| ≤ 1 := fun w₁ w₂ => by
    rw [abs_mul]; exact (mul_le_mul (hα _) (hα _) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have h1 : |S_off - S_int| ≤
      200000000 * (M : ℝ) ^ 2 * (H : ℝ) ^ 2 *
        ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2 := by
    dsimp only [S_off, S_int]; simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    calc _ ≤ ∑ w₁ ∈ Pset, ∑ _w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
              600000 * (H : ℝ) ^ 2 * ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2 :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w₁ hw₁ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w₂ hw₂ => by
                rw [abs_mul]
                exact (mul_le_mul (hα_prod w₁ w₂) (hoff_lattice w₁ hw₁ w₂ hw₂) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)))
      _ ≤ ∑ _w₁ ∈ Pset, ∑ _w₂ ∈ Pset,
            600000 * (H : ℝ) ^ 2 * ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2 :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = (Pset.card : ℝ) ^ 2 * (600000 * (H : ℝ) ^ 2 * ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (18 * (M : ℝ)) ^ 2 * (600000 * (H : ℝ) ^ 2 * ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast card_primaryPrimitiveSet_le hM) 2) (by positivity)
      _ ≤ _ := by
            have hnn : 0 ≤ (M : ℝ) ^ 2 * (H : ℝ) ^ 2 * ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2 := by positivity
            have heq1 : (18 * (M : ℝ)) ^ 2 * (600000 * (H : ℝ) ^ 2 * ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2) =
              194400000 * ((M : ℝ) ^ 2 * (H : ℝ) ^ 2 * ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2) := by ring
            have heq2 : 200000000 * (M : ℝ) ^ 2 * (H : ℝ) ^ 2 * ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2 =
              200000000 * ((M : ℝ) ^ 2 * (H : ℝ) ^ 2 * ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2) := by ring
            linarith
  have h2 : |S_int - dispMainTermAlpha X z₀ H M G₀ α| ≤
      11520 * (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) * (Real.log (G₀ : ℝ) + 1) := by
    dsimp only [S_int]; unfold dispMainTermAlpha; dsimp only [Pset, Gset]; simp_rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
              (64 * (H : ℝ) * (W : ℝ) ^ 2) *
                ((∑ g ∈ Gset.filter (fun g => g ∣ (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)),
                  (1 : ℝ) / (Nat.totient g : ℝ)) / ((detIm w₁ w₂).natAbs : ℝ)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w₁ hw₁ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w₂ hw₂ => ?_))
            have hpp1 := mem_primaryPrimitiveSet_iff.mp hw₁
            have hpp2 := mem_primaryPrimitiveSet_iff.mp (Finset.mem_filter.mp hw₂).1
            have hdet := (Finset.mem_filter.mp hw₂).2
            have hfact : α w₁.norm.natAbs * α w₂.norm.natAbs *
                (dispC8 w₁ w₂ * (∑ g ∈ Gset.filter (fun g => g ∣ (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)),
                  (1 : ℝ) / (Nat.totient g : ℝ)) * (∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z)) -
                α w₁.norm.natAbs * α w₂.norm.natAbs * dispC8 w₁ w₂ *
                  (∑ g ∈ Gset.filter (fun g => g ∣ (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)),
                    (1 : ℝ) / (Nat.totient g : ℝ)) * (pairInteriorSum X z₀ H w₁ w₂ / ((detIm w₁ w₂).natAbs : ℝ)) =
                (α w₁.norm.natAbs * α w₂.norm.natAbs) *
                (dispC8 w₁ w₂ * (∑ g ∈ Gset.filter (fun g => g ∣ (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)),
                  (1 : ℝ) / (Nat.totient g : ℝ)) *
                  ((∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z) -
                    pairInteriorSum X z₀ H w₁ w₂ / ((detIm w₁ w₂).natAbs : ℝ))) := by ring
            have hG_nn : 0 ≤ ∑ g ∈ Gset.filter (fun g => g ∣ (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)),
                (1 : ℝ) / (Nat.totient g : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
            rw [hfact, abs_mul, abs_mul (dispC8 w₁ w₂ * _), abs_mul (dispC8 w₁ w₂),
              abs_of_nonneg (dispC8_nonneg w₁ w₂), abs_of_nonneg hG_nn]
            have hthm1 := boxDensityF_integral_sub_pairInteriorSum_le_pure (z₀ := z₀) hX hH hH4 hdet
            dsimp only at hthm1
            have hinner : dispC8 w₁ w₂ * (∑ g ∈ Gset.filter (fun g => g ∣ (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)),
                  (1 : ℝ) / (Nat.totient g : ℝ)) *
                  |(∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z) -
                    pairInteriorSum X z₀ H w₁ w₂ / ((detIm w₁ w₂).natAbs : ℝ)| ≤
                (64 * (H : ℝ) * (W : ℝ) ^ 2) *
                  ((∑ g ∈ Gset.filter (fun g => g ∣ (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)),
                    (1 : ℝ) / (Nat.totient g : ℝ)) / ((detIm w₁ w₂).natAbs : ℝ)) := by
              calc _ ≤ 4 * (∑ g ∈ Gset.filter (fun g => g ∣ (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)),
                        (1 : ℝ) / (Nat.totient g : ℝ)) * ((16 * (H : ℝ) * (W : ℝ) ^ 2) / ((detIm w₁ w₂).natAbs : ℝ)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_right (dispC8_le_four hpp1.2.2.1 hpp2.2.2.1)
                      (Finset.sum_nonneg fun _ _ => by positivity)) hthm1 (abs_nonneg _) (by positivity)
                _ = _ := by ring
            exact (mul_le_mul (hα_prod w₁ w₂) hinner (mul_nonneg (mul_nonneg (dispC8_nonneg _ _)
              (Finset.sum_nonneg fun _ _ => by positivity)) (abs_nonneg _)) zero_le_one).trans_eq (one_mul _)
      _ = (64 * (H : ℝ) * (W : ℝ) ^ 2) * ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
            (∑ g ∈ Gset.filter (fun g => g ∣ (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)),
              (1 : ℝ) / (Nat.totient g : ℝ)) / ((detIm w₁ w₂).natAbs : ℝ) := by simp_rw [← Finset.mul_sum]
      _ ≤ (64 * (H : ℝ) * (W : ℝ) ^ 2) * (180 * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) * (Real.log (G₀ : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (sum_inv_detIm_div_totient_le hM hG₀) (by positivity)
      _ = _ := by ring
  have hid : (∑ z ∈ zBox X M, ∑ w ∈ Pset, (α w.norm.natAbs * termW w z) ^ 2) + S_off - dispMainTermAlpha X z₀ H M G₀ α =
      (∑ z ∈ zBox X M, ∑ w ∈ Pset, (α w.norm.natAbs * termW w z) ^ 2) +
      ((S_off - S_int) + (S_int - dispMainTermAlpha X z₀ H M G₀ α)) := by ring
  rw [hid]
  have t1 := abs_add_le (∑ z ∈ zBox X M, ∑ w ∈ Pset, (α w.norm.natAbs * termW w z) ^ 2)
    ((S_off - S_int) + (S_int - dispMainTermAlpha X z₀ H M G₀ α))
  have t2 := abs_add_le (S_off - S_int) (S_int - dispMainTermAlpha X z₀ H M G₀ α)
  linarith

end WeightedDispL2

section OffdiagJacobiReduction

/-- Upper bound `pairInteriorSum X z₀ H w₁ w₂ ≤ (boxP2 X)^2`. -/
lemma pairInteriorSum_le_boxP2_sq_w {X z₀ H : ℕ} (hX : 100000 ≤ X) (hH : 1 ≤ H)
    (w₁ w₂ : GaussianInt) :
    pairInteriorSum X z₀ H w₁ w₂ ≤ (boxP2 X : ℝ) ^ 2 := by
  unfold pairInteriorSum
  have h1 : (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
      if isInteriorBox X z₀ H w₁ w₂ j₁ j₂ then
        ((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ)
      else 0) ≤
      ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
        ((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ) :=
    Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ _ => by
      split_ifs
      · exact le_rfl
      · positivity
  have h2 : (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
      ((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ)) =
      (((∑ j ∈ Finset.range H, (subRoughs X z₀ H j).card : ℕ) : ℝ)) ^ 2 := by
    rw [Nat.cast_sum, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  have hcard : (boxRoughs X z₀).card ≤ boxP2 X := by
    have hsub : boxRoughs X z₀ ⊆ Finset.Icc 1 (boxP2 X) := by
      intro p hp; unfold boxRoughs at hp
      have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Icc.mpr ⟨by have := (box_params_ge hX).1; omega, hI.2⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  have hcardR : ((boxRoughs X z₀).card : ℝ) ≤ (boxP2 X : ℝ) := by exact_mod_cast hcard
  refine h1.trans ?_
  rw [h2, sum_card_subRoughs_eq hX hH]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcardR 2

lemma pairInteriorSum_nonneg_w (X z₀ H : ℕ) (w₁ w₂ : GaussianInt) :
    0 ≤ pairInteriorSum X z₀ H w₁ w₂ := by
  unfold pairInteriorSum
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- Exact algebraic decomposition of `canonicalPairMainTerm` into:
1. the `d = 1, g ≤ G₀` Euler main term (matching `dispMainTermAlpha`),
2. the `g > G₀` Euler tail (with full `∑_{d ∣ q_odd, sqf} jacobi`), and
3. the `d ≥ 2, g ≤ G₀` Jacobi error term. -/
lemma canonicalPairMainTerm_eq_split {X z₀ H M G₀ : ℕ} {w₁ w₂ : GaussianInt}
    (hw₁ : w₁ ∈ primaryPrimitiveSet M) (hw₂ : w₂ ∈ primaryPrimitiveSet M)
    (hdet : detIm w₁ w₂ ≠ 0) :
    let q := (detIm w₁ w₂).natAbs
    let q_odd := q / 2 ^ (q.factorization 2)
    canonicalPairMainTerm X z₀ H w₁ w₂ =
      dispC8 w₁ w₂ * (∑ g ∈ (oddSqfUpTo G₀).filter (fun g => g ∣ q_odd), (1 : ℝ) / (Nat.totient g : ℝ)) *
        (pairInteriorSum X z₀ H w₁ w₂ / (q : ℝ)) +
      dispC8 w₁ w₂ *
        (∑ g ∈ (q_odd.divisors.filter Squarefree).filter (fun g => G₀ < g), (1 : ℝ) / (Nat.totient g : ℝ)) *
        (∑ d ∈ q_odd.divisors.filter Squarefree, (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) *
        (pairInteriorSum X z₀ H w₁ w₂ / (q : ℝ)) +
      dispC8 w₁ w₂ * (∑ g ∈ (oddSqfUpTo G₀).filter (fun g => g ∣ q_odd), (1 : ℝ) / (Nat.totient g : ℝ)) *
        (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
          (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) *
        (pairInteriorSum X z₀ H w₁ w₂ / (q : ℝ)) := by
  dsimp only
  set q := (detIm w₁ w₂).natAbs
  set e := q.factorization 2
  set q_odd := q / 2 ^ e
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet)
  have hq_odd_pos : 1 ≤ q_odd := Nat.ordCompl_pos 2 (by omega)
  have hodd_qodd : Odd q_odd := by
    have hnd : ¬ 2 ∣ q_odd := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    rw [Nat.odd_iff]; omega
  have hsq := sqRoots_two_mul_div_totient_eq hw₁ hw₂ hdet
  dsimp only at hsq
  have h1_mem : (1 : ℕ) ∈ q_odd.divisors.filter Squarefree :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩, squarefree_one⟩
  have hsplit_d : (∑ d ∈ q_odd.divisors.filter Squarefree, (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) =
      1 + ∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
            (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ) := by
    rw [← Finset.add_sum_erase _ _ h1_mem]
    have hjac1 : (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) 1 : ℝ) = 1 := by simp
    rw [hjac1]; congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d; simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨hne1, ⟨hdvd, hne0⟩, hsqf⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd hq_odd_pos
      exact ⟨⟨hdvd, hne0⟩, hsqf, by omega⟩
    · rintro ⟨⟨hdvd, hne0⟩, hsqf, hd2⟩; exact ⟨by omega, ⟨hdvd, hne0⟩, hsqf⟩
  have hfilter_eq : (q_odd.divisors.filter Squarefree).filter (fun g => ¬ G₀ < g) =
      (oddSqfUpTo G₀).filter (fun g => g ∣ q_odd) := by
    ext g
    simp only [Finset.mem_filter, Nat.mem_divisors, mem_oddSqfUpTo_iff, not_lt]
    constructor
    · rintro ⟨⟨⟨hdvd, _⟩, hsqf⟩, hle⟩
      have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hdvd hq_odd_pos
      have hodd_g : Odd g := by
        have hnd2 : ¬ 2 ∣ g := fun h2 => by
          have h2q : 2 ∣ q_odd := dvd_trans h2 hdvd
          have := Nat.odd_iff.mp hodd_qodd; omega
        rw [Nat.odd_iff]; omega
      exact ⟨⟨hg1, hle, hodd_g, hsqf⟩, hdvd⟩
    · rintro ⟨⟨_, hle, _, hsqf⟩, hdvd⟩
      exact ⟨⟨⟨hdvd, by omega⟩, hsqf⟩, hle⟩
  have hsplit_g : (∑ g ∈ q_odd.divisors.filter Squarefree, (1 : ℝ) / (Nat.totient g : ℝ)) =
      (∑ g ∈ (oddSqfUpTo G₀).filter (fun g => g ∣ q_odd), (1 : ℝ) / (Nat.totient g : ℝ)) +
      (∑ g ∈ (q_odd.divisors.filter Squarefree).filter (fun g => G₀ < g), (1 : ℝ) / (Nat.totient g : ℝ)) := by
    rw [← hfilter_eq, add_comm]
    exact (Finset.sum_filter_add_sum_filter_not _ (fun g => G₀ < g) _).symm
  have hpair : canonicalPairMainTerm X z₀ H w₁ w₂ =
      (((sqRoots (2 * q) (canonicalLam2 w₁ w₂)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
        pairInteriorSum X z₀ H w₁ w₂ := by
    unfold canonicalPairMainTerm pairMainTerm pairInteriorSum
    rfl
  rw [hpair, hsq]
  change (dispC8 w₁ w₂ / (q : ℝ)) *
    (∑ g ∈ q_odd.divisors.filter Squarefree, (1 : ℝ) / (Nat.totient g : ℝ)) *
    (∑ d ∈ q_odd.divisors.filter Squarefree, (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) *
    pairInteriorSum X z₀ H w₁ w₂ = _
  rw [hsplit_g]
  set G_le := ∑ g ∈ (oddSqfUpTo G₀).filter (fun g => g ∣ q_odd), (1 : ℝ) / (Nat.totient g : ℝ)
  set G_gt := ∑ g ∈ (q_odd.divisors.filter Squarefree).filter (fun g => G₀ < g), (1 : ℝ) / (Nat.totient g : ℝ)
  set J_all := ∑ d ∈ q_odd.divisors.filter Squarefree, (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)
  set J_ge2 := ∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
    (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)
  have hstep : (dispC8 w₁ w₂ / (q : ℝ)) * (G_le + G_gt) * J_all * pairInteriorSum X z₀ H w₁ w₂ =
      dispC8 w₁ w₂ * G_le * J_all * (pairInteriorSum X z₀ H w₁ w₂ / (q : ℝ)) +
      dispC8 w₁ w₂ * G_gt * J_all * (pairInteriorSum X z₀ H w₁ w₂ / (q : ℝ)) := by ring
  rw [hstep, show dispC8 w₁ w₂ * G_le * J_all * (pairInteriorSum X z₀ H w₁ w₂ / (q : ℝ)) =
      dispC8 w₁ w₂ * G_le * (1 + J_ge2) * (pairInteriorSum X z₀ H w₁ w₂ / (q : ℝ)) by rw [hsplit_d]]
  ring

set_option maxHeartbeats 600000 in
/-- Master off-diagonal reduction: bounds the discrepancy between the `α`-weighted sum of
`canonicalPairMainTerm` and `dispMainTermAlpha` by:
1. the `g > G₀` Euler tail (`sum_pairs_large_g_tail_le`),
2. the `boxDensityF` boundary error (`boxDensityF_integral_sub_pairInteriorSum_le_pure`), and
3. the integrated uniform fixed-`z` bound `B_J` on `weightedFixedZJacobiSumG`. -/
theorem offdiag_canonical_sub_dispMainTermAlpha_le :
    ∃ C_g : ℝ, 0 < C_g ∧ ∀ {X z₀ H M G₀ : ℕ} {α : ℕ → ℝ} {B_J : ℝ},
      100000 ≤ X → 1 ≤ H → 4 * H ≤ boxP2 X - (boxP1 X - 1) → 1 ≤ M → 1 ≤ G₀ →
      (∀ m, |α m| ≤ 1) → 0 ≤ B_J →
      (∀ g ∈ oddSqfUpTo G₀, ∀ z : ℝ × ℝ,
        0 < z.1 ^ 2 + z.2 ^ 2 → z.1 ^ 2 + z.2 ^ 2 ≤ (X : ℝ) / (M : ℝ) →
        |weightedFixedZJacobiSumG X z₀ H M g α z| ≤ B_J) →
      let W : ℕ := (boxP2 X - (boxP1 X - 1)) / H + 1
      |(∑ w₁ ∈ primaryPrimitiveSet M,
          ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
            α w₁.norm.natAbs * α w₂.norm.natAbs * canonicalPairMainTerm X z₀ H w₁ w₂) -
        dispMainTermAlpha X z₀ H M G₀ α| ≤
        4 * C_g * (M : ℝ) * (boxP2 X : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 2 /
          ((G₀ : ℝ) ^ ((3 : ℝ) / 5)) +
        11520 * (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 4 +
        4 * ((X : ℝ) / (M : ℝ)) * (Real.log (G₀ : ℝ) + 1) ^ 2 * B_J := by
  obtain ⟨C_g, hCg_pos, hgtail⟩ := sum_pairs_large_g_tail_le
  refine ⟨C_g, hCg_pos, fun {X z₀ H M G₀ α B_J} hX hH hH4 hM hG₀ hα hBJ_nn hBJ => ?_⟩
  dsimp only
  set Pset := primaryPrimitiveSet M
  set Gset := oddSqfUpTo G₀
  set W : ℕ := (boxP2 X - (boxP1 X - 1)) / H + 1
  have hα_prod : ∀ w₁ w₂ : GaussianInt, |α w₁.norm.natAbs * α w₂.norm.natAbs| ≤ 1 := fun w₁ w₂ => by
    rw [abs_mul]; exact (mul_le_mul (hα _) (hα _) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  let T_gt : ℝ := ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
    let q := (detIm w₁ w₂).natAbs; let q_odd := q / 2 ^ (q.factorization 2)
    α w₁.norm.natAbs * α w₂.norm.natAbs * dispC8 w₁ w₂ *
      (∑ g ∈ (q_odd.divisors.filter Squarefree).filter (fun g => G₀ < g), (1 : ℝ) / (Nat.totient g : ℝ)) *
      (∑ d ∈ q_odd.divisors.filter Squarefree, (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) *
      (pairInteriorSum X z₀ H w₁ w₂ / (q : ℝ))
  let T_bdry : ℝ := ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
    let q := (detIm w₁ w₂).natAbs; let q_odd := q / 2 ^ (q.factorization 2)
    α w₁.norm.natAbs * α w₂.norm.natAbs * dispC8 w₁ w₂ *
      (∑ g ∈ Gset.filter (fun g => g ∣ q_odd), (1 : ℝ) / (Nat.totient g : ℝ)) *
      (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
        (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) *
      (pairInteriorSum X z₀ H w₁ w₂ / (q : ℝ) -
        ∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z)
  let T_jac : ℝ := ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
    let q := (detIm w₁ w₂).natAbs; let q_odd := q / 2 ^ (q.factorization 2)
    α w₁.norm.natAbs * α w₂.norm.natAbs * dispC8 w₁ w₂ *
      (∑ g ∈ Gset.filter (fun g => g ∣ q_odd), (1 : ℝ) / (Nat.totient g : ℝ)) *
      (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
        (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) *
      (∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z)
  have hdecomp : (∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        α w₁.norm.natAbs * α w₂.norm.natAbs * canonicalPairMainTerm X z₀ H w₁ w₂) -
      dispMainTermAlpha X z₀ H M G₀ α = T_gt + T_bdry + T_jac := by
    unfold dispMainTermAlpha
    dsimp only [T_gt, T_bdry, T_jac, Pset, Gset]
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w₁ hw₁ => Finset.sum_congr rfl fun w₂ hw₂ => ?_
    have hw₂P := (Finset.mem_filter.mp hw₂).1
    have hdet := (Finset.mem_filter.mp hw₂).2
    have hsp := canonicalPairMainTerm_eq_split (X := X) (z₀ := z₀) (H := H) (G₀ := G₀) hw₁ hw₂P hdet
    dsimp only at hsp
    rw [hsp]; ring
  -- Bound 1: `g > G₀` Euler tail
  have h1 : |T_gt| ≤ 4 * C_g * (M : ℝ) * (boxP2 X : ℝ) ^ 2 *
      (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 2 / ((G₀ : ℝ) ^ ((3 : ℝ) / 5)) := by
    dsimp only [T_gt]
    calc _ ≤ ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
              (4 * (boxP2 X : ℝ) ^ 2) *
                ((1 / ((detIm w₁ w₂).natAbs : ℝ)) *
                  (∑ g ∈ (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.filter Squarefree).filter (fun g => G₀ < g),
                    (1 : ℝ) / (Nat.totient g : ℝ)) *
                  (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w₁ hw₁ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w₂ hw₂ => ?_))
            set q := (detIm w₁ w₂).natAbs
            set q_odd := q / 2 ^ (q.factorization 2)
            have hpp1 := mem_primaryPrimitiveSet_iff.mp hw₁
            have hpp2 := mem_primaryPrimitiveSet_iff.mp (Finset.mem_filter.mp hw₂).1
            have hc8_le : dispC8 w₁ w₂ ≤ 4 := dispC8_le_four hpp1.2.2.1 hpp2.2.2.1
            have hc8_nn : 0 ≤ dispC8 w₁ w₂ := dispC8_nonneg w₁ w₂
            have hG_nn : 0 ≤ ∑ g ∈ (q_odd.divisors.filter Squarefree).filter (fun g => G₀ < g),
                (1 : ℝ) / (Nat.totient g : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
            have hJ_le : |∑ d ∈ q_odd.divisors.filter Squarefree,
                (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)| ≤ (q_odd.divisors.card : ℝ) := by
              calc _ ≤ ∑ d ∈ q_odd.divisors.filter Squarefree,
                        |(jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _d ∈ q_odd.divisors.filter Squarefree, (1 : ℝ) := Finset.sum_le_sum fun d _ => by
                      have h1 : |jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d| ≤ 1 := by
                        rcases jacobiSym.trichotomy (canonicalLam2 w₁ w₂ : ℤ) d with h | h | h <;> rw [h] <;> norm_num
                      exact_mod_cast h1
                _ = ((q_odd.divisors.filter Squarefree).card : ℝ) := by simp
                _ ≤ (q_odd.divisors.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
            have hpi_nn : 0 ≤ pairInteriorSum X z₀ H w₁ w₂ := pairInteriorSum_nonneg_w X z₀ H w₁ w₂
            have hpi_le : pairInteriorSum X z₀ H w₁ w₂ ≤ (boxP2 X : ℝ) ^ 2 :=
              pairInteriorSum_le_boxP2_sq_w hX hH w₁ w₂
            have hq_nn : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
            have hrew : |α w₁.norm.natAbs * α w₂.norm.natAbs * dispC8 w₁ w₂ *
                (∑ g ∈ (q_odd.divisors.filter Squarefree).filter (fun g => G₀ < g), (1 : ℝ) / (Nat.totient g : ℝ)) *
                (∑ d ∈ q_odd.divisors.filter Squarefree, (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) *
                (pairInteriorSum X z₀ H w₁ w₂ / (q : ℝ))| =
                |α w₁.norm.natAbs * α w₂.norm.natAbs| * dispC8 w₁ w₂ *
                (∑ g ∈ (q_odd.divisors.filter Squarefree).filter (fun g => G₀ < g), (1 : ℝ) / (Nat.totient g : ℝ)) *
                |∑ d ∈ q_odd.divisors.filter Squarefree, (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)| *
                (pairInteriorSum X z₀ H w₁ w₂ / (q : ℝ)) := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc8_nn, abs_of_nonneg hG_nn,
                abs_of_nonneg (div_nonneg hpi_nn hq_nn)]
            rw [hrew]
            have hstep1 : |α w₁.norm.natAbs * α w₂.norm.natAbs| * dispC8 w₁ w₂ ≤ 4 := by
              have := mul_le_mul (hα_prod w₁ w₂) hc8_le hc8_nn zero_le_one; linarith
            have hstep2 : pairInteriorSum X z₀ H w₁ w₂ / (q : ℝ) ≤ (boxP2 X : ℝ) ^ 2 / (q : ℝ) :=
              div_le_div_of_nonneg_right hpi_le hq_nn
            calc _ ≤ 4 * (∑ g ∈ (q_odd.divisors.filter Squarefree).filter (fun g => G₀ < g),
                        (1 : ℝ) / (Nat.totient g : ℝ)) * (q_odd.divisors.card : ℝ) * ((boxP2 X : ℝ) ^ 2 / (q : ℝ)) :=
                  mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hstep1 hG_nn) hJ_le (abs_nonneg _) (by positivity))
                    hstep2 (div_nonneg hpi_nn hq_nn) (by positivity)
              _ = _ := by ring
      _ = (4 * (boxP2 X : ℝ) ^ 2) * ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
            let q := (detIm w₁ w₂).natAbs; let q_odd := q / 2 ^ (q.factorization 2)
            (1 / (q : ℝ)) *
              (∑ g ∈ (q_odd.divisors.filter Squarefree).filter (fun g => G₀ < g), (1 : ℝ) / (Nat.totient g : ℝ)) *
              (q_odd.divisors.card : ℝ) := by simp_rw [← Finset.mul_sum]
      _ ≤ (4 * (boxP2 X : ℝ) ^ 2) *
            (C_g * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 2 / ((G₀ : ℝ) ^ ((3 : ℝ) / 5))) :=
          mul_le_mul_of_nonneg_left (hgtail M G₀ hM hG₀) (by positivity)
      _ = _ := by ring
  -- Bound 2: boundary error `pairInteriorSum / q - ∫ F₁ F₂`
  have h2 : |T_bdry| ≤ 11520 * (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 4 := by
    dsimp only [T_bdry]
    have hpt : ∀ w₁ ∈ Pset, ∀ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        let q := (detIm w₁ w₂).natAbs; let q_odd := q / 2 ^ (q.factorization 2)
        |α w₁.norm.natAbs * α w₂.norm.natAbs * dispC8 w₁ w₂ *
          (∑ g ∈ Gset.filter (fun g => g ∣ q_odd), (1 : ℝ) / (Nat.totient g : ℝ)) *
          (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
            (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) *
          (pairInteriorSum X z₀ H w₁ w₂ / (q : ℝ) -
            ∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z)| ≤
        (64 * (H : ℝ) * (W : ℝ) ^ 2) * (((q.divisors.card : ℝ) ^ 2) / (q : ℝ)) := by
      intro w₁ hw₁ w₂ hw₂; dsimp only
      set q := (detIm w₁ w₂).natAbs; set q_odd := q / 2 ^ (q.factorization 2)
      have hdet := (Finset.mem_filter.mp hw₂).2
      have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet)
      have hq_odd_pos : 1 ≤ q_odd := Nat.ordCompl_pos 2 (by omega)
      have hpp1 := mem_primaryPrimitiveSet_iff.mp hw₁
      have hpp2 := mem_primaryPrimitiveSet_iff.mp (Finset.mem_filter.mp hw₂).1
      have hc8_le : dispC8 w₁ w₂ ≤ 4 := dispC8_le_four hpp1.2.2.1 hpp2.2.2.1
      have hc8_nn : 0 ≤ dispC8 w₁ w₂ := dispC8_nonneg w₁ w₂
      have hG_nn : 0 ≤ ∑ g ∈ Gset.filter (fun g => g ∣ q_odd), (1 : ℝ) / (Nat.totient g : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hqodd_dvd : q_odd ∣ q := Nat.ordCompl_dvd q 2
      have htau_le : (q_odd.divisors.card : ℝ) ≤ (q.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (fun u hu =>
          Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hu).1 hqodd_dvd, by omega⟩)
      have hG_le : (∑ g ∈ Gset.filter (fun g => g ∣ q_odd), (1 : ℝ) / (Nat.totient g : ℝ)) ≤
          (q.divisors.card : ℝ) := by
        have hsub : Gset.filter (fun g => g ∣ q_odd) ⊆ q_odd.divisors.filter Squarefree := fun g hg => by
          rcases Finset.mem_filter.mp hg with ⟨hgG, hdvd⟩
          exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, (mem_oddSqfUpTo_iff.mp hgG).2.2.2⟩
        have h1 : (∑ g ∈ Gset.filter (fun g => g ∣ q_odd), (1 : ℝ) / (Nat.totient g : ℝ)) ≤
            ∑ g ∈ q_odd.divisors.filter Squarefree, (1 : ℝ) / (Nat.totient g : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        have h2 : (∑ g ∈ q_odd.divisors.filter Squarefree, (1 : ℝ) / (Nat.totient g : ℝ)) =
            (q_odd : ℝ) / (Nat.totient q_odd : ℝ) := (qOdd_div_totient_eq_sum_sqf hq_odd_pos).symm
        have h3 : (q_odd : ℝ) / (Nat.totient q_odd : ℝ) ≤ (q_odd.divisors.card : ℝ) := by
          have hφ_pos : (0 : ℝ) < (Nat.totient q_odd : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq_odd_pos
          rw [div_le_iff₀ hφ_pos, mul_comm]
          exact_mod_cast self_le_totient_mul_divisors hq_odd_pos
        exact h1.trans ((h2.le.trans h3).trans htau_le)
      have hJ_le : |∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
          (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)| ≤ (q.divisors.card : ℝ) := by
        calc _ ≤ ∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
                  |(jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d), (1 : ℝ) :=
                Finset.sum_le_sum fun d _ => by
                  have h1 : |jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d| ≤ 1 := by
                    rcases jacobiSym.trichotomy (canonicalLam2 w₁ w₂ : ℤ) d with h | h | h <;> rw [h] <;> norm_num
                  exact_mod_cast h1
          _ = ((q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d)).card : ℝ) := by simp
          _ ≤ (q_odd.divisors.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
          _ ≤ (q.divisors.card : ℝ) := htau_le
      have hbdry : |pairInteriorSum X z₀ H w₁ w₂ / (q : ℝ) -
          ∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z| ≤
          16 * (H : ℝ) * (W : ℝ) ^ 2 / (q : ℝ) := by
        rw [abs_sub_comm]
        exact boxDensityF_integral_sub_pairInteriorSum_le_pure (z₀ := z₀) hX hH hH4 hdet
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc8_nn, abs_of_nonneg hG_nn]
      have hstep1 : |α w₁.norm.natAbs * α w₂.norm.natAbs| * dispC8 w₁ w₂ ≤ 4 := by
        have := mul_le_mul (hα_prod w₁ w₂) hc8_le hc8_nn zero_le_one; linarith
      calc _ ≤ 4 * (q.divisors.card : ℝ) * (q.divisors.card : ℝ) * (16 * (H : ℝ) * (W : ℝ) ^ 2 / (q : ℝ)) :=
            mul_le_mul (mul_le_mul (mul_le_mul hstep1 hG_le hG_nn (by norm_num)) hJ_le (abs_nonneg _) (by positivity))
              hbdry (abs_nonneg _) (by positivity)
        _ = _ := by ring
    calc _ ≤ ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
              (64 * (H : ℝ) * (W : ℝ) ^ 2) * ((((detIm w₁ w₂).natAbs.divisors.card : ℝ) ^ 2) / ((detIm w₁ w₂).natAbs : ℝ)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w₁ hw₁ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w₂ hw₂ => hpt w₁ hw₁ w₂ hw₂))
      _ = (64 * (H : ℝ) * (W : ℝ) ^ 2) *
            ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
              (((detIm w₁ w₂).natAbs.divisors.card : ℝ) ^ 2) / ((detIm w₁ w₂).natAbs : ℝ) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ (64 * (H : ℝ) * (W : ℝ) ^ 2) *
            (180 * (M : ℝ) * ∑ q ∈ Finset.Icc 1 (2 * M), ((q.divisors.card : ℝ) ^ 2 / (q : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (sum_pairs_of_detIm_le hM (fun q => (q.divisors.card : ℝ) ^ 2 / (q : ℝ)) (fun _ => by positivity))
            (by positivity)
      _ ≤ (64 * (H : ℝ) * (W : ℝ) ^ 2) *
            (180 * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 4) := by
          have hdiv2 := sum_divisors_pow_div_le 2 (2 * M) (by omega)
          have h22 : 2 ^ 2 = 4 := by norm_num
          rw [h22] at hdiv2
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv2 (by positivity)) (by positivity)
      _ = _ := by ring
  -- Bound 3: integrated fixed-`z` Jacobi bilinear sum
  have h3 : |T_jac| ≤ 4 * ((X : ℝ) / (M : ℝ)) * (Real.log (G₀ : ℝ) + 1) ^ 2 * B_J := by
    let coeffJ : GaussianInt → GaussianInt → ℝ := fun w₁ w₂ =>
      let q := (detIm w₁ w₂).natAbs; let q_odd := q / 2 ^ (q.factorization 2)
      α w₁.norm.natAbs * α w₂.norm.natAbs * dispC8 w₁ w₂ *
        ∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
          (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)
    have hint_pair : ∀ w₁ w₂ : GaussianInt, detIm w₁ w₂ ≠ 0 →
        Integrable (fun z : ℝ × ℝ => boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z) volume := fun w₁ w₂ hdet => by
      rw [funext (boxDensityF_mul_eq_sum_indicators w₁ w₂)]
      exact integrable_finsetSum _ fun j₁ _ => integrable_finsetSum _ fun j₂ _ =>
        integrable_pairSubBoxIndicator hdet j₁ j₂ _
    have hint_term : ∀ w₁ w₂ : GaussianInt, detIm w₁ w₂ ≠ 0 →
        Integrable (fun z : ℝ × ℝ =>
          α w₁.norm.natAbs * α w₂.norm.natAbs * dispC8 w₁ w₂ *
            boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z *
            ∑ d ∈ ((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.filter
              (fun d => Squarefree d ∧ 2 ≤ d), (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) volume :=
      fun w₁ w₂ hdet => by
        have heq : (fun z : ℝ × ℝ =>
            α w₁.norm.natAbs * α w₂.norm.natAbs * dispC8 w₁ w₂ *
              boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z *
              ∑ d ∈ ((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.filter
                (fun d => Squarefree d ∧ 2 ≤ d), (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) =
            fun z => coeffJ w₁ w₂ * (boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z) :=
          funext fun z => by dsimp only [coeffJ]; ring
        rw [heq]; exact (hint_pair w₁ w₂ hdet).const_mul _
    have hT_eq : T_jac = ∑ g ∈ Gset, (1 / (Nat.totient g : ℝ)) *
        ∫ z : ℝ × ℝ, weightedFixedZJacobiSumG X z₀ H M g α z := by
      dsimp only [T_jac]
      have hswap : (∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          let q := (detIm w₁ w₂).natAbs; let q_odd := q / 2 ^ (q.factorization 2)
          α w₁.norm.natAbs * α w₂.norm.natAbs * dispC8 w₁ w₂ *
            (∑ g ∈ Gset.filter (fun g => g ∣ q_odd), (1 : ℝ) / (Nat.totient g : ℝ)) *
            (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
              (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) *
            (∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z)) =
          ∑ g ∈ Gset, (1 / (Nat.totient g : ℝ)) *
            ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ (g : ℤ) ∣ detIm w₁ w₂),
              coeffJ w₁ w₂ * (∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z) := by
        have hstep1 : ∀ w₁ ∈ Pset, ∀ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
            let q := (detIm w₁ w₂).natAbs; let q_odd := q / 2 ^ (q.factorization 2)
            α w₁.norm.natAbs * α w₂.norm.natAbs * dispC8 w₁ w₂ *
              (∑ g ∈ Gset.filter (fun g => g ∣ q_odd), (1 : ℝ) / (Nat.totient g : ℝ)) *
              (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
                (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) *
              (∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z) =
            ∑ g ∈ Gset, if (g : ℤ) ∣ detIm w₁ w₂ then
              (1 / (Nat.totient g : ℝ)) *
              (coeffJ w₁ w₂ * (∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z)) else 0 := by
          intro w₁ _ w₂ _; dsimp only [coeffJ]
          have hpull : ∀ (A B C : ℝ) (s : Finset ℕ) (f : ℕ → ℝ),
              A * (∑ g ∈ s, f g) * B * C = ∑ g ∈ s, f g * (A * B * C) := fun A B C s f => by
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rw [Finset.sum_filter, hpull]
          refine Finset.sum_congr rfl fun g hg => ?_
          have hiff := odd_dvd_qOdd_iff_dvd_detIm (w₁ := w₁) (w₂ := w₂) (mem_oddSqfUpTo_iff.mp hg).2.2.1
          dsimp only at hiff
          by_cases hd : (g : ℤ) ∣ detIm w₁ w₂
          · rw [ite_eq_left (hiff.mpr hd), ite_eq_left hd]
          · rw [ite_eq_right (fun h => hd (hiff.mp h)), ite_eq_right hd, zero_mul]
        rw [Finset.sum_congr rfl fun w₁ hw₁ => Finset.sum_congr rfl fun w₂ hw₂ => hstep1 w₁ hw₁ w₂ hw₂]
        have hswap1 : (∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), ∑ g ∈ Gset,
            if (g : ℤ) ∣ detIm w₁ w₂ then
              (1 / (Nat.totient g : ℝ)) *
              (coeffJ w₁ w₂ * (∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z)) else 0) =
            ∑ g ∈ Gset, ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
            if (g : ℤ) ∣ detIm w₁ w₂ then
              (1 / (Nat.totient g : ℝ)) *
              (coeffJ w₁ w₂ * (∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z)) else 0 := by
          calc _ = ∑ w₁ ∈ Pset, ∑ g ∈ Gset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), _ :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
        rw [hswap1]
        refine Finset.sum_congr rfl fun g _ => ?_
        calc (∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), _)
            = ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ (g : ℤ) ∣ detIm w₁ w₂), _ := by
                refine Finset.sum_congr rfl fun w₁ _ => ?_
                rw [← Finset.sum_filter, Finset.filter_filter]
          _ = _ := by simp_rw [← Finset.mul_sum]
      rw [hswap]
      refine Finset.sum_congr rfl fun g _ => ?_
      congr 1
      unfold weightedFixedZJacobiSumG
      rw [integral_finsetSum _ fun w₁ _ => integrable_finsetSum _ fun w₂ hw₂ =>
            hint_term w₁ w₂ (Finset.mem_filter.mp hw₂).2.1]
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      rw [integral_finsetSum _ fun w₂ hw₂ => hint_term w₁ w₂ (Finset.mem_filter.mp hw₂).2.1]
      refine Finset.sum_congr rfl fun w₂ _ => ?_
      have heq : (fun z : ℝ × ℝ =>
          α w₁.norm.natAbs * α w₂.norm.natAbs * dispC8 w₁ w₂ *
            boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z *
            ∑ d ∈ ((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.filter
              (fun d => Squarefree d ∧ 2 ≤ d), (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) =
          fun z => coeffJ w₁ w₂ * (boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z) :=
        funext fun z => by dsimp only [coeffJ]; ring
      rw [heq, integral_const_mul]
    set R : ℝ := Real.sqrt ((X : ℝ) / (M : ℝ))
    set B : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
    have hB_meas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
    have hB_vol : (volume B).toReal = 4 * ((X : ℝ) / (M : ℝ)) := by
      have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
      have hXM_nn : 0 ≤ (X : ℝ) / (M : ℝ) := by positivity
      dsimp only [B]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
      have hsq : R * R = (X : ℝ) / (M : ℝ) := Real.mul_self_sqrt hXM_nn
      nlinarith
    have hint_g : ∀ g ∈ Gset, |∫ z : ℝ × ℝ, weightedFixedZJacobiSumG X z₀ H M g α z| ≤
        4 * ((X : ℝ) / (M : ℝ)) * B_J := by
      intro g hg
      have hpt_bd : ∀ z : ℝ × ℝ, |weightedFixedZJacobiSumG X z₀ H M g α z| ≤
          B.indicator (fun _ => B_J) z := by
        intro z
        by_cases hz : 0 < z.1 ^ 2 + z.2 ^ 2 ∧ z.1 ^ 2 + z.2 ^ 2 ≤ (X : ℝ) / (M : ℝ)
        · have hzB : z ∈ B := by
            have h1 : |z.1| ≤ R := by
              rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
            have h2 : |z.2| ≤ R := by
              rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1])
            exact ⟨abs_le.mp h1, abs_le.mp h2⟩
          rw [Set.indicator_of_mem hzB]
          exact hBJ g hg z hz.1 hz.2
        · have hzero : weightedFixedZJacobiSumG X z₀ H M g α z = 0 := by
            unfold weightedFixedZJacobiSumG
            refine Finset.sum_eq_zero fun w₁ hw₁ => Finset.sum_eq_zero fun w₂ _ => ?_
            have hbd0 : boxDensityF X z₀ H w₁ z = 0 := by
              by_contra hne
              exact hz (boxDensityF_support_zBox hX hH hM hw₁ hne)
            rw [hbd0]; ring
          rw [hzero, abs_zero]
          by_cases hzB : z ∈ B
          · rw [Set.indicator_of_mem hzB]; exact hBJ_nn
          · rw [Set.indicator_of_notMem hzB]
      have hint_ind : Integrable (B.indicator (fun _ => B_J)) volume :=
        (integrable_indicator_iff hB_meas).mpr (integrableOn_const (by
          dsimp only [B]; rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
      have hint_w : Integrable (fun z : ℝ × ℝ => weightedFixedZJacobiSumG X z₀ H M g α z) volume := by
        unfold weightedFixedZJacobiSumG
        exact integrable_finsetSum _ fun w₁ _ => integrable_finsetSum _ fun w₂ hw₂ =>
          hint_term w₁ w₂ (Finset.mem_filter.mp hw₂).2.1
      calc |∫ z : ℝ × ℝ, weightedFixedZJacobiSumG X z₀ H M g α z|
          ≤ ∫ z : ℝ × ℝ, |weightedFixedZJacobiSumG X z₀ H M g α z| := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun z : ℝ × ℝ => weightedFixedZJacobiSumG X z₀ H M g α z)
        _ ≤ ∫ z : ℝ × ℝ, B.indicator (fun _ => B_J) z :=
              integral_mono hint_w.abs hint_ind hpt_bd
        _ = (volume B).toReal * B_J := by rw [integral_indicator_const _ hB_meas, smul_eq_mul]; rfl
        _ = 4 * ((X : ℝ) / (M : ℝ)) * B_J := by rw [hB_vol]
    have hsum_G : (∑ g ∈ Gset, (1 : ℝ) / (Nat.totient g : ℝ)) ≤ (Real.log (G₀ : ℝ) + 1) ^ 2 := by
      have hsub : Gset ⊆ (Finset.Icc 1 G₀).filter Squarefree := fun g hg => by
        have h := mem_oddSqfUpTo_iff.mp hg
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩, h.2.2.2⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
        (sum_inv_totient_sqf_le hG₀)
    rw [hT_eq]
    calc _ ≤ ∑ g ∈ Gset, (1 / (Nat.totient g : ℝ)) * (4 * ((X : ℝ) / (M : ℝ)) * B_J) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g hg => by
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / (Nat.totient g : ℝ))]
            exact mul_le_mul_of_nonneg_left (hint_g g hg) (by positivity))
      _ = (∑ g ∈ Gset, (1 : ℝ) / (Nat.totient g : ℝ)) * (4 * ((X : ℝ) / (M : ℝ)) * B_J) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (Real.log (G₀ : ℝ) + 1) ^ 2 * (4 * ((X : ℝ) / (M : ℝ)) * B_J) :=
          mul_le_mul_of_nonneg_right hsum_G (by positivity)
      _ = _ := by ring
  rw [hdecomp]
  have t1 := abs_add_le (T_gt + T_bdry) T_jac
  have t2 := abs_add_le T_gt T_bdry
  linarith

end OffdiagJacobiReduction

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
