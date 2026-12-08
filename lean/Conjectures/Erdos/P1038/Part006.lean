import Conjectures.Erdos.P1038.Part006L

section
open scoped BigOperators Real
open Finset Set
namespace Erdos1038
noncomputable section
lemma scaledLagrangeCoefficient_nonneg
    {iota : Type*} [Fintype iota]
    (a d : iota → ℝ) (ha : ∀ i, 0 < a i)
    (hd : d ∈ positiveCoordinates iota) (n : ℕ) :
    0 ≤ scaledLagrangeCoefficient a n d := by
  rw [scaledLagrangeCoefficient_eq_inverseCoeff_mul_pow a d hd n]
  exact mul_nonneg
    (coeff_lagrangeInversePowerSeries_nonneg a d ha hd n)
    (pow_nonneg (inverseMonomial_pos a d).le n)
private lemma lagrangePhiValue_eq_exp_neg_logSum
    {iota : Type*} [Fintype iota]
    (a d : iota → ℝ) {s : ℝ} (hsd : ∀ i, s < d i)
    (hd : d ∈ positiveCoordinates iota) :
    lagrangePhiValue a d s =
      Real.exp (-∑ i, a i * Real.log (1 - s / d i)) := by
  classical
  have hbase (i : iota) : 0 < 1 - s / d i := by
    rw [sub_pos, div_lt_one (hd i)]
    exact hsd i
  unfold lagrangePhiValue
  calc
    (∏ i, 1 / (1 - s / d i) ^ (a i)) =
        ∏ i, Real.exp (-(Real.log (1 - s / d i) * a i)) := by
      apply Finset.prod_congr rfl
      intro i _hi
      rw [Real.rpow_def_of_pos (hbase i), one_div, ← Real.exp_neg]
    _ = Real.exp (∑ i, -(Real.log (1 - s / d i) * a i)) := by
      rw [Real.exp_sum]
    _ = Real.exp (-∑ i, a i * Real.log (1 - s / d i)) := by
      congr 1
      rw [Finset.sum_neg_distrib]
      apply congrArg Neg.neg
      apply Finset.sum_congr rfl
      intro i _hi
      ring
lemma inverseMonomial_mul_lagrangePhiValue_eq_exp_logGap
    {iota : Type*} [Fintype iota]
    (a d : iota → ℝ) {s : ℝ} (hsd : ∀ i, s < d i)
    (hd : d ∈ positiveCoordinates iota) :
    inverseMonomial a d * lagrangePhiValue a d s =
      Real.exp (-∑ i, a i * Real.log (d i - s)) := by
  classical
  have hbase (i : iota) : 0 < 1 - s / d i := by
    rw [sub_pos, div_lt_one (hd i)]
    exact hsd i
  have hlog (i : iota) :
      Real.log (d i) + Real.log (1 - s / d i) =
        Real.log (d i - s) := by
    rw [← Real.log_mul (hd i).ne' (hbase i).ne']
    congr 1
    field_simp [(hd i).ne']
  rw [inverseMonomial,
    lagrangePhiValue_eq_exp_neg_logSum a d hsd hd, ← Real.exp_add]
  congr 1
  rw [← neg_add, ← Finset.sum_add_distrib]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i _hi
  rw [← hlog i]
  ring
theorem inverseMonomial_lt_div_lagrangePhiValue_of_logPotential_pos
    {iota : Type*} [Fintype iota]
    (a d : iota → ℝ) (hd : d ∈ positiveCoordinates iota)
    {s : ℝ} (hs : 0 < s) (hsd : ∀ i, s < d i)
    (hpotential :
      0 < Real.log s + ∑ i, a i * Real.log (d i - s)) :
    inverseMonomial a d < s / lagrangePhiValue a d s := by
  have hphi : 0 < lagrangePhiValue a d s :=
    lagrangePhiValue_pos a d hd hsd
  rw [lt_div_iff₀ hphi]
  rw [inverseMonomial_mul_lagrangePhiValue_eq_exp_logGap a d hsd hd]
  calc
    Real.exp (-∑ i, a i * Real.log (d i - s)) <
        Real.exp (Real.log s) := Real.exp_lt_exp.mpr (by linarith)
    _ = s := Real.exp_log hs
theorem inverseMonomial_le_exp_neg_mul_div_lagrangePhiValue_of_logPotential
    {iota : Type*} [Fintype iota]
    (a d : iota → ℝ) (hd : d ∈ positiveCoordinates iota)
    {s p : ℝ} (hs : 0 < s) (hsd : ∀ i, s < d i)
    (hpotential :
      p ≤ Real.log s + ∑ i, a i * Real.log (d i - s)) :
    inverseMonomial a d ≤
      Real.exp (-p) * (s / lagrangePhiValue a d s) := by
  have hphi : 0 < lagrangePhiValue a d s :=
    lagrangePhiValue_pos a d hd hsd
  rw [show Real.exp (-p) * (s / lagrangePhiValue a d s) =
      (Real.exp (-p) * s) / lagrangePhiValue a d s by ring,
    le_div_iff₀ hphi,
    inverseMonomial_mul_lagrangePhiValue_eq_exp_logGap a d hsd hd]
  calc
    Real.exp (-∑ i, a i * Real.log (d i - s)) ≤
        Real.exp (-p + Real.log s) := by
      exact Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-p) * s := by
      rw [Real.exp_add, Real.exp_log hs]
private lemma summable_natCast_add_one_mul_geometric
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * q ^ n) := by
  have hnorm : ‖q‖ < (1 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hq0] using! hq1
  have hn := summable_pow_mul_geometric_of_norm_lt_one
    (R := ℝ) 1 (r := q) hnorm
  have hq := summable_geometric_of_norm_lt_one hnorm
  simpa only [pow_one, add_mul, one_mul] using! hn.add hq
theorem summable_degreeWeight_scaledLagrangeCoefficient_of_lt_comparison
    {iota : Type*} [Fintype iota]
    (a d : iota → ℝ) (ha : ∀ i, 0 < a i)
    (hd : d ∈ positiveCoordinates iota)
    {s : ℝ} (hs : 0 < s) (hsd : ∀ i, s < d i)
    (hstrict : inverseMonomial a d < s / lagrangePhiValue a d s) :
    Summable (fun n : ℕ ↦
      ((n : ℝ) + 1) * scaledLagrangeCoefficient a n d) := by
  let z : ℝ := inverseMonomial a d
  let boundary : ℝ := s / lagrangePhiValue a d s
  let zLarge : ℝ := (z + boundary) / 2
  let q : ℝ := z / zLarge
  have hz : 0 < z := inverseMonomial_pos a d
  have hstrict' : z < boundary := by
    simpa only [z, boundary] using! hstrict
  have hboundaryPos : 0 < boundary := by
    exact hz.trans hstrict'
  have hzLargePos : 0 < zLarge := by
    dsimp only [zLarge]
    exact div_pos (add_pos hz hboundaryPos) (by norm_num)
  have hzLt : z < zLarge := by
    dsimp only [zLarge]
    linarith
  have hzLargeLt : zLarge < boundary := by
    dsimp only [zLarge]
    linarith
  have hq0 : 0 ≤ q := div_nonneg hz.le hzLargePos.le
  have hq1 : q < 1 := (div_lt_one hzLargePos).2 hzLt
  have hlarge : Summable (fun n : ℕ ↦
      PowerSeries.coeff n
          (PowerSeries.lagrangeInversePowerSeries a d) * zLarge ^ n) := by
    apply summable_lagrangeInversePowerSeries_of_lt
      a d ha hd hs hsd hzLargePos.le
    simpa only [boundary] using! hzLargeLt
  let total : ℝ := ∑' n : ℕ,
    PowerSeries.coeff n
        (PowerSeries.lagrangeInversePowerSeries a d) * zLarge ^ n
  have hlargeNonneg (n : ℕ) :
      0 ≤ PowerSeries.coeff n
          (PowerSeries.lagrangeInversePowerSeries a d) * zLarge ^ n :=
    mul_nonneg
      (coeff_lagrangeInversePowerSeries_nonneg a d ha hd n)
      (pow_nonneg hzLargePos.le n)
  have htermLe (n : ℕ) :
      PowerSeries.coeff n
          (PowerSeries.lagrangeInversePowerSeries a d) * zLarge ^ n ≤
        total := by
    exact hlarge.le_tsum n (fun m _hm ↦ hlargeNonneg m)
  have hmajor : Summable (fun n : ℕ ↦
      total * (((n : ℝ) + 1) * q ^ n)) :=
    (summable_natCast_add_one_mul_geometric hq0 hq1).mul_left total
  apply Summable.of_norm_bounded hmajor
  intro n
  have hscaled :
      scaledLagrangeCoefficient a n d =
        (PowerSeries.coeff n
            (PowerSeries.lagrangeInversePowerSeries a d) * zLarge ^ n) *
          q ^ n := by
    rw [scaledLagrangeCoefficient_eq_inverseCoeff_mul_pow a d hd n]
    have hzFactor : zLarge * q = z := by
      dsimp only [q]
      field_simp [hzLargePos.ne']
    change PowerSeries.coeff n
          (PowerSeries.lagrangeInversePowerSeries a d) * z ^ n =
        (PowerSeries.coeff n
            (PowerSeries.lagrangeInversePowerSeries a d) * zLarge ^ n) *
          q ^ n
    rw [← hzFactor, mul_pow]
    ring
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by positivity)
      (scaledLagrangeCoefficient_nonneg a d ha hd n))]
  rw [hscaled]
  have hfactorNonneg : 0 ≤ ((n : ℝ) + 1) * q ^ n :=
    mul_nonneg (by positivity) (pow_nonneg hq0 n)
  calc
    ((n : ℝ) + 1) *
          ((PowerSeries.coeff n
              (PowerSeries.lagrangeInversePowerSeries a d) * zLarge ^ n) *
            q ^ n) =
        (PowerSeries.coeff n
            (PowerSeries.lagrangeInversePowerSeries a d) * zLarge ^ n) *
          (((n : ℝ) + 1) * q ^ n) := by ring
    _ ≤ total * (((n : ℝ) + 1) * q ^ n) :=
      mul_le_mul_of_nonneg_right (htermLe n) hfactorNonneg
theorem summable_scaledLagrangeCoefficient_of_degreeWeight
    {iota : Type*} [Fintype iota]
    (a d : iota → ℝ) (ha : ∀ i, 0 < a i)
    (hd : d ∈ positiveCoordinates iota)
    (hsum : Summable (fun n : ℕ ↦
      ((n : ℝ) + 1) * scaledLagrangeCoefficient a n d)) :
    Summable (fun n : ℕ ↦ scaledLagrangeCoefficient a n d) := by
  apply Summable.of_norm_bounded hsum
  intro n
  rw [Real.norm_eq_abs,
    abs_of_nonneg (scaledLagrangeCoefficient_nonneg a d ha hd n)]
  have hone : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  simpa only [one_mul] using! mul_le_mul_of_nonneg_right hone
    (scaledLagrangeCoefficient_nonneg a d ha hd n)
private lemma sum_lagrangeExponent
    {iota : Type*} [Fintype iota]
    (a : iota → ℝ) {n : ℕ} {r : iota → Fin n}
    (hr : r ∈ lagrangeMultiIndices iota n) :
    ∑ i, lagrangeExponent a n r i =
      (n : ℝ) * (∑ i, a i) + (n - 1 : ℕ) := by
  classical
  have hrNat : ∑ i, (r i : ℕ) = n - 1 := by
    change r ∈ Finset.univ.filter
      (fun r : iota → Fin n ↦ ∑ i, (r i : ℕ) = n - 1) at hr
    exact (Finset.mem_filter.mp hr).2
  have hrReal : ∑ i, ((r i : ℕ) : ℝ) = (n - 1 : ℕ) := by
    exact_mod_cast hrNat
  unfold lagrangeExponent
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hrReal]
private lemma abs_inverseMonomialDirectional_le
    {iota : Type*} [Fintype iota]
    (gamma reference target : iota → ℝ)
    (hgamma : ∀ i, 0 ≤ gamma i)
    {B : ℝ}
    (hratio : ∀ i, |(target i - reference i) / reference i| ≤ B) :
    |inverseMonomialDirectional gamma reference target| ≤
      inverseMonomial gamma reference * (B * ∑ i, gamma i) := by
  have hsum :
      |∑ i, gamma i * (target i - reference i) / reference i| ≤
        B * ∑ i, gamma i := by
    calc
      |∑ i, gamma i * (target i - reference i) / reference i| ≤
          ∑ i, |gamma i * (target i - reference i) / reference i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, gamma i * B := by
        apply Finset.sum_le_sum
        intro i _hi
        rw [show gamma i * (target i - reference i) / reference i =
            gamma i * ((target i - reference i) / reference i) by ring,
          abs_mul, abs_of_nonneg (hgamma i)]
        exact mul_le_mul_of_nonneg_left (hratio i) (hgamma i)
      _ = B * ∑ i, gamma i := by
        rw [← Finset.sum_mul]
        ring
  unfold inverseMonomialDirectional
  rw [abs_mul, abs_neg, abs_of_pos (inverseMonomial_pos gamma reference)]
  exact mul_le_mul_of_nonneg_left hsum (inverseMonomial_pos gamma reference).le
theorem abs_scaledLagrangeCoefficientDirectional_le
    {iota : Type*} [Fintype iota]
    (a reference target : iota → ℝ)
    (ha : ∀ i, 0 < a i) {n : ℕ} (hn : 0 < n)
    {B : ℝ}
    (hratio : ∀ i, |(target i - reference i) / reference i| ≤ B) :
    |scaledLagrangeCoefficientDirectional a n reference target| ≤
      B * ((n : ℝ) * (∑ i, a i) + (n - 1 : ℕ)) *
        scaledLagrangeCoefficient a n reference := by
  classical
  unfold scaledLagrangeCoefficientDirectional
  calc
    |∑ r ∈ lagrangeMultiIndices iota n,
        scaledLagrangeTermDirectional a n r reference target| ≤
      ∑ r ∈ lagrangeMultiIndices iota n,
        |scaledLagrangeTermDirectional a n r reference target| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ lagrangeMultiIndices iota n,
        (B * ((n : ℝ) * (∑ i, a i) + (n - 1 : ℕ))) *
          scaledLagrangeTerm a n r reference := by
      apply Finset.sum_le_sum
      intro r hr
      have hgamma := lagrangeExponent_nonneg a
        (fun i ↦ (ha i).le) n r
      have hpref := scaledLagrangePrefactor_pos a ha hn r
      unfold scaledLagrangeTermDirectional scaledLagrangeTerm
      rw [abs_mul, abs_of_pos hpref]
      have hmono := abs_inverseMonomialDirectional_le
        (lagrangeExponent a n r) reference target hgamma hratio
      rw [sum_lagrangeExponent a hr] at hmono
      calc
        scaledLagrangePrefactor a n r *
            |inverseMonomialDirectional
              (lagrangeExponent a n r) reference target| ≤
          scaledLagrangePrefactor a n r *
            (inverseMonomial (lagrangeExponent a n r) reference *
              (B * ((n : ℝ) * (∑ i, a i) + (n - 1 : ℕ)))) :=
          mul_le_mul_of_nonneg_left hmono hpref.le
        _ = (B * ((n : ℝ) * (∑ i, a i) + (n - 1 : ℕ))) *
            (scaledLagrangePrefactor a n r *
              inverseMonomial (lagrangeExponent a n r) reference) := by ring
    _ = B * ((n : ℝ) * (∑ i, a i) + (n - 1 : ℕ)) *
        scaledLagrangeCoefficient a n reference := by
      unfold scaledLagrangeCoefficient
      symm
      exact Finset.mul_sum _ _ _
theorem summable_scaledLagrangeCoefficientDirectional_of_degreeWeight
    {iota : Type*} [Fintype iota]
    (a reference target : iota → ℝ)
    (ha : ∀ i, 0 < a i)
    (href : reference ∈ positiveCoordinates iota)
    {B : ℝ} (hB : 0 ≤ B)
    (hratio : ∀ i, |(target i - reference i) / reference i| ≤ B)
    (hsum : Summable (fun n : ℕ ↦
      ((n : ℝ) + 1) * scaledLagrangeCoefficient a n reference)) :
    Summable (fun j : ℕ ↦
      scaledLagrangeCoefficientDirectional a (2 * j + 1)
        reference target) := by
  have hsumAlpha : 0 ≤ ∑ i, a i :=
    Finset.sum_nonneg fun i _hi ↦ (ha i).le
  let K : ℝ := B * ((∑ i, a i) + 1)
  have hmajorFull : Summable (fun n : ℕ ↦
      K * (((n : ℝ) + 1) *
        scaledLagrangeCoefficient a n reference)) := hsum.mul_left K
  have hinj : Function.Injective (fun j : ℕ ↦ 2 * j + 1) := by
    intro m n hmn
    apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
    exact Nat.add_right_cancel hmn
  have hmajor := hmajorFull.comp_injective hinj
  apply Summable.of_norm_bounded hmajor
  intro j
  let n : ℕ := 2 * j + 1
  have hn : 0 < n := by dsimp only [n]; omega
  have hdirection := abs_scaledLagrangeCoefficientDirectional_le
    a reference target ha hn hratio
  rw [Real.norm_eq_abs]
  calc
    |scaledLagrangeCoefficientDirectional a n reference target| ≤
        B * ((n : ℝ) * (∑ i, a i) + (n - 1 : ℕ)) *
          scaledLagrangeCoefficient a n reference := hdirection
    _ ≤ K * (((n : ℝ) + 1) *
          scaledLagrangeCoefficient a n reference) := by
      have hcoeff := scaledLagrangeCoefficient_nonneg a reference ha href n
      dsimp only [K]
      have hnCast : (n - 1 : ℕ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.sub_le n 1
      have hdegree :
          (n : ℝ) * (∑ i, a i) + (n - 1 : ℕ) ≤
            (n : ℝ) * ((∑ i, a i) + 1) := by
        linarith
      have hAlphaOne : 0 ≤ (∑ i, a i) + 1 := by
        linarith
      have hnStep :
          (n : ℝ) * ((∑ i, a i) + 1) ≤
            ((∑ i, a i) + 1) * ((n : ℝ) + 1) := by
        calc
          (n : ℝ) * ((∑ i, a i) + 1) ≤
              ((n : ℝ) + 1) * ((∑ i, a i) + 1) :=
            mul_le_mul_of_nonneg_right (by linarith) hAlphaOne
          _ = ((∑ i, a i) + 1) * ((n : ℝ) + 1) := by ring
      have hconstant :
          B * ((n : ℝ) * (∑ i, a i) + (n - 1 : ℕ)) ≤
            B * ((∑ i, a i) + 1) * ((n : ℝ) + 1) := by
        calc
          B * ((n : ℝ) * (∑ i, a i) + (n - 1 : ℕ)) ≤
              B * ((n : ℝ) * ((∑ i, a i) + 1)) :=
            mul_le_mul_of_nonneg_left hdegree hB
          _ ≤ B * (((∑ i, a i) + 1) * ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hnStep hB
          _ = B * ((∑ i, a i) + 1) * ((n : ℝ) + 1) := by ring
      calc
        B * ((n : ℝ) * (∑ i, a i) + (n - 1 : ℕ)) *
            scaledLagrangeCoefficient a n reference ≤
          (B * ((∑ i, a i) + 1) * ((n : ℝ) + 1)) *
            scaledLagrangeCoefficient a n reference :=
          mul_le_mul_of_nonneg_right hconstant hcoeff
        _ = B * ((∑ i, a i) + 1) *
            (((n : ℝ) + 1) *
              scaledLagrangeCoefficient a n reference) := by ring
    _ = K * ((((2 * j + 1 : ℕ) : ℝ) + 1) *
          scaledLagrangeCoefficient a (2 * j + 1) reference) := by rfl
end
end Erdos1038
end
section
open scoped BigOperators Real
open Finset Set Polynomial Filter Topology
namespace Erdos1038
noncomputable section
lemma platformResidualRefinement_relativeDisplacement_le
    {iota : Type*} [Fintype iota] [LinearOrder iota]
    (C : ResidualConfiguration iota)
    {k a : ℝ} (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (n : ℕ)
    (p : iota × Fin (n + 1)) :
    |(platformResidualRefinementTarget C n p -
          platformResidualRefinementReference C k a
            hk ha ha2 hthreshold n p) /
        platformResidualRefinementReference C k a
          hk ha ha2 hthreshold n p| ≤
      2 / a := by
  let reference := platformResidualRefinementReference C k a
    hk ha ha2 hthreshold n p
  let target := platformResidualRefinementTarget C n p
  have href := platformResidualRefinementReference_mem_Icc
    C k a hk ha ha2 hthreshold n p
  have htarget : target ∈ Icc (1 : ℝ) 2 := by
    simpa only [target, platformResidualRefinementTarget,
      refinedCoordinates] using! C.location_mem p.1
  have hrefPos : 0 < reference := ha.trans_le href.1
  have hdiff : |target - reference| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [htarget.1, htarget.2, href.1, href.2]
  change |(target - reference) / reference| ≤ 2 / a
  rw [abs_div, abs_of_pos hrefPos]
  calc
    |target - reference| / reference ≤ 2 / reference :=
      div_le_div_of_nonneg_right hdiff hrefPos.le
    _ ≤ 2 / a :=
      div_le_div_of_nonneg_left (by norm_num) ha href.1
theorem sum_platformResidualRefinementAlpha_mul
    {iota : Type*} [Fintype iota]
    (C : ResidualConfiguration iota) (k : ℝ) (n : ℕ)
    (F : iota × Fin (n + 1) → ℝ) :
    (∑ p, platformResidualRefinementAlpha C k n p * F p) =
      ∑ i, residualLagrangeAlpha C k i *
        ((1 / ((n + 1 : ℕ) : ℝ)) * ∑ j : Fin (n + 1), F (i, j)) := by
  classical
  unfold platformResidualRefinementAlpha refinedLagrangeWeight
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _hi
  calc
    (∑ y, residualLagrangeAlpha C k (i, y).1 /
          ((n + 1 : ℕ) : ℝ) * F (i, y)) =
        ∑ y, (residualLagrangeAlpha C k i /
          ((n + 1 : ℕ) : ℝ)) * F (i, y) := by rfl
    _ = (residualLagrangeAlpha C k i / ((n + 1 : ℕ) : ℝ)) *
        ∑ y, F (i, y) := by
      symm
      exact Finset.mul_sum _ _ _
    _ = residualLagrangeAlpha C k i *
        ((1 / ((n + 1 : ℕ) : ℝ)) * ∑ j, F (i, j)) := by ring
theorem platformResidualSupportingBound_of_variableProductRefinements
    {iota : Type*} [Fintype iota] [LinearOrder iota]
    (C : ResidualConfiguration iota)
    {k platformA xMinus xPlus sigmaMinus sigmaPlus M0 D : ℝ}
    (hk : 1 ≤ k) (ha : 0 < platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold k ≤ platformA)
    (mesh : ℕ → ℕ) (hmesh : ∀ n, 0 < mesh n)
    (reference : ∀ n, iota × Fin (mesh n) → ℝ)
    (href : ∀ n, reference n ∈ positiveCoordinates (iota × Fin (mesh n)))
    (hsumReference : ∀ n, Summable (fun degree ↦
      scaledLagrangeCoefficient
        (refinedLagrangeWeight (mesh n) (residualLagrangeAlpha C k))
        degree (reference n)))
    (hsumTarget : Summable (fun degree ↦
      scaledLagrangeCoefficient (residualLagrangeAlpha C k)
        degree C.location))
    (hsumDirectional : ∀ n, Summable (fun j ↦
      scaledLagrangeCoefficientDirectional
        (refinedLagrangeWeight (mesh n) (residualLagrangeAlpha C k))
        (2 * j + 1) (reference n)
        (refinedCoordinates (mesh n) C.location)))
    (hbase : Tendsto
      (fun n ↦ inverseWidthSeries
        (refinedLagrangeWeight (mesh n) (residualLagrangeAlpha C k))
        (reference n)) atTop (nhds M0))
    (hdirectional : Tendsto
      (fun n ↦ inverseWidthSeriesDirectional
        (refinedLagrangeWeight (mesh n) (residualLagrangeAlpha C k))
        (reference n) (refinedCoordinates (mesh n) C.location))
      atTop (nhds D))
    (hblocks :
      ∑ i, platformResidualTangentBlockTerm C k platformA
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤ D) :
    PlatformResidualSupportingBound C k platformA
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold M0
      (inverseWidthSeries (residualLagrangeAlpha C k) C.location) := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  apply
    EndpointNormalizationHypotheses.platformResidualSupportingBound_of_inverseSeries_refinements C
    hk ha ha2 hthreshold
    (fun n ↦ iota × Fin (mesh n))
    (fun n ↦ refinedLagrangeWeight (mesh n) (residualLagrangeAlpha C k))
    reference
    (fun n ↦ refinedCoordinates (mesh n) C.location)
    (fun n p ↦ refinedLagrangeWeight_pos (hmesh n)
      (residualLagrangeAlpha_pos C hk0) p)
    href
    (fun n ↦ refinedCoordinates_mem_positiveCoordinates
      (residual_locations_mem_positiveCoordinates C))
    hsumReference
    (fun n ↦
      (summable_scaledLagrangeCoefficient_refined_iff
        (hmesh n) (residualLagrangeAlpha C k) C.location
        (residual_locations_mem_positiveCoordinates C)).2
          hsumTarget)
    hsumDirectional
  · intro n
    exact inverseWidthSeries_refined (hmesh n)
      (residualLagrangeAlpha C k) C.location
      (residual_locations_mem_positiveCoordinates C)
  · exact hbase
  · exact hdirectional
  · exact hblocks
namespace EndpointNormalizationHypotheses
variable {f : Polynomial ℝ} (h : EndpointNormalizationHypotheses f)
theorem normalized_platformResidualSupportingBound_of_variableProductRefinements
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {platformA xMinus xPlus sigmaMinus sigmaPlus M0 D : ℝ}
    (hk : 1 ≤ normalizedEndpointResidualRatio h)
    (ha : 0 < platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold (normalizedEndpointResidualRatio h) ≤
      platformA)
    (mesh : ℕ → ℕ) (hmesh : ∀ n, 0 < mesh n)
    (reference : ∀ n, NormalizedResidualIndex h × Fin (mesh n) → ℝ)
    (href : ∀ n, reference n ∈
      positiveCoordinates (NormalizedResidualIndex h × Fin (mesh n)))
    (hsumReference : ∀ n, Summable (fun degree ↦
      scaledLagrangeCoefficient
        (refinedLagrangeWeight (mesh n)
          (residualLagrangeAlpha (h.normalizedResidualConfiguration hres)
            (normalizedEndpointResidualRatio h))) degree (reference n)))
    (hsumDirectional : ∀ n, Summable (fun j ↦
      scaledLagrangeCoefficientDirectional
        (refinedLagrangeWeight (mesh n)
          (residualLagrangeAlpha (h.normalizedResidualConfiguration hres)
            (normalizedEndpointResidualRatio h))) (2 * j + 1)
        (reference n)
        (refinedCoordinates (mesh n)
          (h.normalizedResidualConfiguration hres).location)))
    (hbase : Tendsto
      (fun n ↦ inverseWidthSeries
        (refinedLagrangeWeight (mesh n)
          (residualLagrangeAlpha (h.normalizedResidualConfiguration hres)
            (normalizedEndpointResidualRatio h))) (reference n))
      atTop (nhds M0))
    (hdirectional : Tendsto
      (fun n ↦ inverseWidthSeriesDirectional
        (refinedLagrangeWeight (mesh n)
          (residualLagrangeAlpha (h.normalizedResidualConfiguration hres)
            (normalizedEndpointResidualRatio h)))
        (reference n)
        (refinedCoordinates (mesh n)
          (h.normalizedResidualConfiguration hres).location))
      atTop (nhds D))
    (hblocks :
      ∑ i, platformResidualTangentBlockTerm
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤ D) :
    PlatformResidualSupportingBound
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
      M0 (normalizedMainComponentWidth h) := by
  rw [h.normalizedMainComponentWidth_eq_inverseWidthSeries hres]
  exact platformResidualSupportingBound_of_variableProductRefinements
    (h.normalizedResidualConfiguration hres) hk ha ha2 hthreshold
    mesh hmesh reference href hsumReference
    (h.summable_normalized_scaledLagrangeCoefficient hres)
    hsumDirectional hbase hdirectional hblocks
theorem normalized_platformResidualSupportingBound_of_canonicalStrictComparison
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {platformA xMinus xPlus sigmaMinus sigmaPlus D : ℝ}
    (hk : 1 ≤ normalizedEndpointResidualRatio h)
    (ha : 0 < platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold (normalizedEndpointResidualRatio h) ≤
      platformA)
    (hcomparison : ∀ n, ∃ s : ℝ,
      0 < s ∧
      (∀ p, s <
        platformResidualRefinementReference
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          hk ha ha2 hthreshold n p) ∧
      inverseMonomial
          (platformResidualRefinementAlpha
            (h.normalizedResidualConfiguration hres)
            (normalizedEndpointResidualRatio h) n)
          (platformResidualRefinementReference
            (h.normalizedResidualConfiguration hres)
            (normalizedEndpointResidualRatio h) platformA
            hk ha ha2 hthreshold n) <
        s / lagrangePhiValue
          (platformResidualRefinementAlpha
            (h.normalizedResidualConfiguration hres)
            (normalizedEndpointResidualRatio h) n)
          (platformResidualRefinementReference
            (h.normalizedResidualConfiguration hres)
            (normalizedEndpointResidualRatio h) platformA
            hk ha ha2 hthreshold n) s)
    (hbase : Tendsto
      (fun n ↦ inverseWidthSeries
        (platformResidualRefinementAlpha
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) n)
        (platformResidualRefinementReference
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          hk ha ha2 hthreshold n))
      atTop (nhds (xPlus - xMinus)))
    (hdirectional : Tendsto
      (fun n ↦ inverseWidthSeriesDirectional
        (platformResidualRefinementAlpha
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) n)
        (platformResidualRefinementReference
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          hk ha ha2 hthreshold n)
        (platformResidualRefinementTarget
          (h.normalizedResidualConfiguration hres) n))
      atTop (nhds D))
    (hblocks :
      ∑ i, platformResidualTangentBlockTerm
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤ D) :
    PlatformResidualSupportingBound
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
      (xPlus - xMinus) (normalizedMainComponentWidth h) := by
  let C := h.normalizedResidualConfiguration hres
  let k := normalizedEndpointResidualRatio h
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have halpha (n : ℕ) (p : NormalizedResidualIndex h × Fin (n + 1)) :
      0 < platformResidualRefinementAlpha C k n p := by
    exact refinedLagrangeWeight_pos (Nat.succ_pos n)
      (residualLagrangeAlpha_pos C hk0) p
  have href (n : ℕ) :
      platformResidualRefinementReference C k platformA
          hk ha ha2 hthreshold n ∈
        positiveCoordinates (NormalizedResidualIndex h × Fin (n + 1)) :=
    platformResidualRefinementReference_mem_positiveCoordinates
      C k platformA hk ha ha2 hthreshold n
  have hweighted (n : ℕ) : Summable (fun degree : ℕ ↦
      ((degree : ℝ) + 1) *
        scaledLagrangeCoefficient
          (platformResidualRefinementAlpha C k n) degree
          (platformResidualRefinementReference C k platformA
            hk ha ha2 hthreshold n)) := by
    obtain ⟨s, hs, hsd, hstrict⟩ := hcomparison n
    exact summable_degreeWeight_scaledLagrangeCoefficient_of_lt_comparison
      (platformResidualRefinementAlpha C k n)
      (platformResidualRefinementReference C k platformA
        hk ha ha2 hthreshold n)
      (halpha n) (href n) hs hsd hstrict
  have hsumReference (n : ℕ) : Summable (fun degree : ℕ ↦
      scaledLagrangeCoefficient
        (platformResidualRefinementAlpha C k n) degree
        (platformResidualRefinementReference C k platformA
          hk ha ha2 hthreshold n)) :=
    summable_scaledLagrangeCoefficient_of_degreeWeight
      (platformResidualRefinementAlpha C k n)
      (platformResidualRefinementReference C k platformA
        hk ha ha2 hthreshold n)
      (halpha n) (href n) (hweighted n)
  have hsumDirectional (n : ℕ) : Summable (fun j : ℕ ↦
      scaledLagrangeCoefficientDirectional
        (platformResidualRefinementAlpha C k n) (2 * j + 1)
        (platformResidualRefinementReference C k platformA
          hk ha ha2 hthreshold n)
        (platformResidualRefinementTarget C n)) := by
    apply summable_scaledLagrangeCoefficientDirectional_of_degreeWeight
      (platformResidualRefinementAlpha C k n)
      (platformResidualRefinementReference C k platformA
        hk ha ha2 hthreshold n)
      (platformResidualRefinementTarget C n)
      (halpha n) (href n) (B := 2 / platformA)
      (div_nonneg (by norm_num) ha.le)
    · exact platformResidualRefinement_relativeDisplacement_le
        C hk ha ha2 hthreshold n
    · exact hweighted n
  exact h.normalized_platformResidualSupportingBound_of_canonicalCrossingRefinement
    hres hk ha ha2 hthreshold
    (by simpa only [C, k] using! hsumReference)
    (by simpa only [C, k] using! hsumDirectional)
    (by simpa only [C, k] using! hbase)
    (by simpa only [C, k] using! hdirectional)
    (by simpa only [C, k] using! hblocks)
theorem normalized_platformResidualSupportingBound_of_canonicalPositivePotential
    (hres : endpointResidualRoots h.normalizedPolynomial ≠ 0)
    {platformA xMinus xPlus sigmaMinus sigmaPlus D s : ℝ}
    (hk : 1 ≤ normalizedEndpointResidualRatio h)
    (ha : 0 < platformA) (ha2 : platformA < 2)
    (hthreshold : platformThreshold (normalizedEndpointResidualRatio h) ≤
      platformA)
    (hs : 0 < s)
    (hsd : ∀ n p, s <
      platformResidualRefinementReference
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold n p)
    (hpotential : ∀ n,
      0 < Real.log s +
        ∑ p,
          platformResidualRefinementAlpha
              (h.normalizedResidualConfiguration hres)
              (normalizedEndpointResidualRatio h) n p *
            Real.log
              (platformResidualRefinementReference
                  (h.normalizedResidualConfiguration hres)
                  (normalizedEndpointResidualRatio h) platformA
                  hk ha ha2 hthreshold n p - s))
    (hbase : Tendsto
      (fun n ↦ inverseWidthSeries
        (platformResidualRefinementAlpha
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) n)
        (platformResidualRefinementReference
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          hk ha ha2 hthreshold n))
      atTop (nhds (xPlus - xMinus)))
    (hdirectional : Tendsto
      (fun n ↦ inverseWidthSeriesDirectional
        (platformResidualRefinementAlpha
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) n)
        (platformResidualRefinementReference
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          hk ha ha2 hthreshold n)
        (platformResidualRefinementTarget
          (h.normalizedResidualConfiguration hres) n))
      atTop (nhds D))
    (hblocks :
      ∑ i, platformResidualTangentBlockTerm
          (h.normalizedResidualConfiguration hres)
          (normalizedEndpointResidualRatio h) platformA
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤ D) :
    PlatformResidualSupportingBound
      (h.normalizedResidualConfiguration hres)
      (normalizedEndpointResidualRatio h) platformA
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
      (xPlus - xMinus) (normalizedMainComponentWidth h) := by
  apply h.normalized_platformResidualSupportingBound_of_canonicalStrictComparison
    hres hk ha ha2 hthreshold
  · intro n
    refine ⟨s, hs, hsd n, ?_⟩
    apply inverseMonomial_lt_div_lagrangePhiValue_of_logPotential_pos
    · exact platformResidualRefinementReference_mem_positiveCoordinates
        (h.normalizedResidualConfiguration hres)
        (normalizedEndpointResidualRatio h) platformA
        hk ha ha2 hthreshold n
    · exact hs
    · exact hsd n
    · exact hpotential n
  · exact hbase
  · exact hdirectional
  · exact hblocks
end EndpointNormalizationHypotheses
end
end Erdos1038
end
section
open Filter MeasureTheory Set
open scoped BigOperators Topology
namespace Erdos1038
noncomputable section
variable {iota : Type*} [Fintype iota] [LinearOrder iota]
def platformResidualBlockMassParameter
    (C : ResidualConfiguration iota) (i : iota)
    (t : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨orderedResidualLeftMass C i + C.weight i * t,
    by
      constructor
      · exact add_nonneg (orderedResidualLeftMass_mem_Icc C i).1
          (mul_nonneg (C.weight_pos i).le t.property.1)
      · have hmul : C.weight i * (t : ℝ) ≤ C.weight i := by
          simpa only [mul_one] using!
            mul_le_mul_of_nonneg_left t.property.2 (C.weight_pos i).le
        calc
          orderedResidualLeftMass C i + C.weight i * (t : ℝ) ≤
              orderedResidualLeftMass C i + C.weight i :=
            by linarith
          _ = orderedResidualRightMass C i :=
            (orderedResidualRightMass_eq_left_add_weight C i).symm
          _ ≤ 1 := (orderedResidualRightMass_mem_Icc C i).2⟩
theorem continuous_platformResidualBlockMassParameter
    (C : ResidualConfiguration iota) (i : iota) :
    Continuous (platformResidualBlockMassParameter C i) := by
  apply Continuous.subtype_mk
  fun_prop
def platformResidualBlockReferenceIntegrand
    (C : ResidualConfiguration iota) (i : iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  F (platformReferenceQuantile k a hk ha ha2 hthreshold
    (platformResidualBlockMassParameter C i
      (projIcc 0 1 zero_le_one t)))
theorem continuous_platformResidualBlockReferenceIntegrand
    (C : ResidualConfiguration iota) (i : iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (F : ℝ → ℝ) (hF : ContinuousOn F (Icc a 2)) :
    Continuous (platformResidualBlockReferenceIntegrand C i
      k a hk ha ha2 hthreshold F) := by
  have hmass : Continuous (fun t : ℝ ↦
      platformResidualBlockMassParameter C i
        (projIcc 0 1 zero_le_one t)) :=
    (continuous_platformResidualBlockMassParameter C i).comp
      continuous_projIcc
  have hquantile : Continuous (fun t : ℝ ↦
      platformReferenceQuantile k a hk ha ha2 hthreshold
        (platformResidualBlockMassParameter C i
          (projIcc 0 1 zero_le_one t))) :=
    (continuous_platformReferenceQuantile k a hk ha ha2 hthreshold).comp hmass
  exact hF.comp_continuous hquantile fun t ↦
    platformReferenceQuantile_mem_Icc
      k a hk ha ha2 hthreshold
      (platformResidualBlockMassParameter C i
        (projIcc 0 1 zero_le_one t))
lemma residualRefinementFraction_eq_uniformLeftGridPoint
    (n : ℕ) (j : Fin (n + 1)) :
    residualRefinementFraction n j =
      uniformLeftGridPoint (n + 1) j := by
  rfl
lemma platformResidualRefinementMass_eq_blockParameter
    (C : ResidualConfiguration iota) (n : ℕ)
    (p : iota × Fin (n + 1)) :
    platformResidualRefinementMass C n p =
      platformResidualBlockMassParameter C p.1
        ⟨residualRefinementFraction n p.2,
          (residualRefinementFraction_mem_Ico n p.2).1,
          (residualRefinementFraction_mem_Ico n p.2).2.le⟩ := by
  rfl
lemma platformResidualRefinementReference_eq_quantile
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (n : ℕ)
    (p : iota × Fin (n + 1)) :
    platformResidualRefinementReference C k a
        hk ha ha2 hthreshold n p =
      platformReferenceQuantile k a hk ha ha2 hthreshold
        (platformResidualBlockMassParameter C p.1
          ⟨residualRefinementFraction n p.2,
            (residualRefinementFraction_mem_Ico n p.2).1,
            (residualRefinementFraction_mem_Ico n p.2).2.le⟩) := by
  rfl
lemma platformResidualBlockReferenceIntegrand_uniformLeftGridPoint
    (C : ResidualConfiguration iota) (i : iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (F : ℝ → ℝ) (n : ℕ) (j : Fin (n + 1)) :
    platformResidualBlockReferenceIntegrand C i
        k a hk ha ha2 hthreshold F
        (uniformLeftGridPoint (n + 1) j) =
      F (platformResidualRefinementReference C k a
        hk ha ha2 hthreshold n (i, j)) := by
  unfold platformResidualBlockReferenceIntegrand
  rw [projIcc_of_mem]
  · have hgrid := uniformLeftGridPoint_mem_Icc
      (Nat.succ_pos n) j.isLt.le
    have hsub :
        (⟨uniformLeftGridPoint (n + 1) j, hgrid⟩ : Icc (0 : ℝ) 1) =
          ⟨residualRefinementFraction n j,
            (residualRefinementFraction_mem_Ico n j).1,
            (residualRefinementFraction_mem_Ico n j).2.le⟩ := by
      apply Subtype.ext
      exact (residualRefinementFraction_eq_uniformLeftGridPoint n j).symm
    rw [hsub]
    exact congrArg F
      (platformResidualRefinementReference_eq_quantile
        C k a hk ha ha2 hthreshold n (i, j)).symm
  · exact uniformLeftGridPoint_mem_Icc (Nat.succ_pos n) j.isLt.le
theorem uniformLeftRiemannSum_platformResidualBlockReferenceIntegrand
    (C : ResidualConfiguration iota) (i : iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (F : ℝ → ℝ) (n : ℕ) :
    uniformLeftRiemannSum
        (platformResidualBlockReferenceIntegrand C i
          k a hk ha ha2 hthreshold F) (n + 1) =
      (1 / ((n + 1 : ℕ) : ℝ)) *
        ∑ j : Fin (n + 1),
          F (platformResidualRefinementReference C k a
            hk ha ha2 hthreshold n (i, j)) := by
  unfold uniformLeftRiemannSum
  congr 1
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  have hjlt : j < n + 1 := Finset.mem_range.mp hj
  rw [dif_pos hjlt]
  simpa only using!
    platformResidualBlockReferenceIntegrand_uniformLeftGridPoint
      C i k a hk ha ha2 hthreshold F n ⟨j, hjlt⟩
theorem tendsto_platformResidualBlockReferenceAverage
    (C : ResidualConfiguration iota) (i : iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (F : ℝ → ℝ) (hF : ContinuousOn F (Icc a 2)) :
    Tendsto
      (fun n ↦ (1 / ((n + 1 : ℕ) : ℝ)) *
        ∑ j : Fin (n + 1),
          F (platformResidualRefinementReference C k a
            hk ha ha2 hthreshold n (i, j)))
      atTop
      (nhds (∫ t in (0 : ℝ)..1,
        platformResidualBlockReferenceIntegrand C i
          k a hk ha ha2 hthreshold F t)) := by
  have hcont := continuous_platformResidualBlockReferenceIntegrand
    C i k a hk ha ha2 hthreshold F hF
  have hriemann := tendsto_uniformLeftRiemannSum
    (platformResidualBlockReferenceIntegrand C i
      k a hk ha ha2 hthreshold F) hcont.continuousOn
  apply hriemann.congr'
  filter_upwards with n
  exact uniformLeftRiemannSum_platformResidualBlockReferenceIntegrand
    C i k a hk ha ha2 hthreshold F n
theorem tendsto_sum_platformResidualRefinementAlpha_mul_blockObservable
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (F : iota → ℝ → ℝ) (hF : ∀ i, ContinuousOn (F i) (Icc a 2)) :
    Tendsto
      (fun n ↦ ∑ p,
        platformResidualRefinementAlpha C k n p *
          F p.1 (platformResidualRefinementReference C k a
            hk ha ha2 hthreshold n p))
      atTop
      (nhds (∑ i, residualLagrangeAlpha C k i *
        (∫ t in (0 : ℝ)..1,
          platformResidualBlockReferenceIntegrand C i
            k a hk ha ha2 hthreshold (F i) t))) := by
  have hsum : Tendsto
      (fun n ↦ ∑ i, residualLagrangeAlpha C k i *
        ((1 / ((n + 1 : ℕ) : ℝ)) *
          ∑ j : Fin (n + 1),
            F i (platformResidualRefinementReference C k a
              hk ha ha2 hthreshold n (i, j))))
      atTop
      (nhds (∑ i, residualLagrangeAlpha C k i *
        (∫ t in (0 : ℝ)..1,
          platformResidualBlockReferenceIntegrand C i
            k a hk ha ha2 hthreshold (F i) t))) := by
    apply tendsto_finsetSum Finset.univ
    intro i _hi
    exact (tendsto_platformResidualBlockReferenceAverage
      C i k a hk ha ha2 hthreshold (F i) (hF i)).const_mul
        (residualLagrangeAlpha C k i)
  apply hsum.congr'
  filter_upwards with n
  symm
  exact sum_platformResidualRefinementAlpha_mul C k n
    (fun p ↦ F p.1 (platformResidualRefinementReference C k a
      hk ha ha2 hthreshold n p))
theorem tendsto_sum_platformResidualRefinementAlpha_mul_observable
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (F : ℝ → ℝ) (hF : ContinuousOn F (Icc a 2)) :
    Tendsto
      (fun n ↦ ∑ p,
        platformResidualRefinementAlpha C k n p *
          F (platformResidualRefinementReference C k a
            hk ha ha2 hthreshold n p))
      atTop
      (nhds (∑ i, residualLagrangeAlpha C k i *
        (∫ t in (0 : ℝ)..1,
          platformResidualBlockReferenceIntegrand C i
            k a hk ha ha2 hthreshold F t))) := by
  simpa only using!
    tendsto_sum_platformResidualRefinementAlpha_mul_blockObservable
      C k a hk ha ha2 hthreshold (fun _i ↦ F) (fun _i ↦ hF)
end
end Erdos1038
end
section
open Filter MeasureTheory Set
open scoped BigOperators Topology
namespace Erdos1038
noncomputable section
variable {iota : Type*} [Fintype iota] [LinearOrder iota]
def platformReferenceBlockObservableLimit
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (F : iota → ℝ → ℝ) : ℝ :=
  ∑ i, residualLagrangeAlpha C k i *
    (∫ t in (0 : ℝ)..1,
      platformResidualBlockReferenceIntegrand C i
        k a hk ha ha2 hthreshold (F i) t)
theorem tendsto_platformResidualRefinement_blockObservable
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (F : iota → ℝ → ℝ) (hF : ∀ i, ContinuousOn (F i) (Icc a 2)) :
    Tendsto
      (fun n ↦ ∑ p,
        platformResidualRefinementAlpha C k n p *
          F p.1 (platformResidualRefinementReference C k a
            hk ha ha2 hthreshold n p))
      atTop
      (nhds (platformReferenceBlockObservableLimit C k a
        hk ha ha2 hthreshold F)) := by
  exact tendsto_sum_platformResidualRefinementAlpha_mul_blockObservable
    C k a hk ha ha2 hthreshold F hF
def platformReferenceInverseMomentLimit
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (ell : ℕ) : ℝ :=
  platformReferenceBlockObservableLimit C k a hk ha ha2 hthreshold
    (fun _i d ↦ d⁻¹ ^ ell)
theorem tendsto_platformResidualRefinement_inverseMoment
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (ell : ℕ) :
    Tendsto
      (fun n ↦ ∑ p,
        platformResidualRefinementAlpha C k n p *
          (platformResidualRefinementReference C k a
            hk ha ha2 hthreshold n p)⁻¹ ^ ell)
      atTop
      (nhds (platformReferenceInverseMomentLimit C k a
        hk ha ha2 hthreshold ell)) := by
  exact tendsto_platformResidualRefinement_blockObservable
    C k a hk ha ha2 hthreshold
    (fun _i d ↦ d⁻¹ ^ ell)
    (fun _i ↦
      ((continuousOn_id (s := Icc a 2)).inv₀
        (fun d hd ↦ (ha.trans_le hd.1).ne')).pow ell)
def platformReferenceLogMomentLimit
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) : ℝ :=
  platformReferenceBlockObservableLimit C k a hk ha ha2 hthreshold
    (fun _i d ↦ Real.log d)
theorem tendsto_platformResidualRefinement_logMoment
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    Tendsto
      (fun n ↦ ∑ p,
        platformResidualRefinementAlpha C k n p *
          Real.log (platformResidualRefinementReference C k a
            hk ha ha2 hthreshold n p))
      atTop
      (nhds (platformReferenceLogMomentLimit C k a
        hk ha ha2 hthreshold)) := by
  apply tendsto_platformResidualRefinement_blockObservable
  intro i
  exact continuousOn_id.log fun d hd ↦ (ha.trans_le hd.1).ne'
theorem tendsto_inverseMonomial_platformResidualRefinementReference
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    Tendsto
      (fun n ↦ inverseMonomial
        (platformResidualRefinementAlpha C k n)
        (platformResidualRefinementReference C k a
          hk ha ha2 hthreshold n))
      atTop
      (nhds (Real.exp (-platformReferenceLogMomentLimit C k a
        hk ha ha2 hthreshold))) := by
  have hlog := tendsto_platformResidualRefinement_logMoment
    C k a hk ha ha2 hthreshold
  simpa only [inverseMonomial] using!
    (Real.continuous_exp.tendsto _).comp hlog.neg
def platformReferenceMaterialInverseMomentLimit
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (ell : ℕ) : ℝ :=
  platformReferenceBlockObservableLimit C k a hk ha ha2 hthreshold
    (fun i d ↦ (C.location i - d) * d⁻¹ ^ (ell + 1))
theorem tendsto_platformResidualRefinement_materialInverseMoment
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (ell : ℕ) :
    Tendsto
      (fun n ↦ ∑ p,
        platformResidualRefinementAlpha C k n p *
          (platformResidualRefinementTarget C n p -
            platformResidualRefinementReference C k a
              hk ha ha2 hthreshold n p) *
          (platformResidualRefinementReference C k a
              hk ha ha2 hthreshold n p)⁻¹ ^ (ell + 1))
      atTop
      (nhds (platformReferenceMaterialInverseMomentLimit C k a
        hk ha ha2 hthreshold ell)) := by
  have h := tendsto_platformResidualRefinement_blockObservable
    C k a hk ha ha2 hthreshold
    (fun i d ↦ (C.location i - d) * d⁻¹ ^ (ell + 1)) (by
      intro i
      exact (continuousOn_const.sub continuousOn_id).mul
        (((continuousOn_id (s := Icc a 2)).inv₀ fun d hd ↦
          (ha.trans_le hd.1).ne').pow (ell + 1)))
  simpa only [platformResidualRefinementTarget, refinedCoordinates,
    platformReferenceMaterialInverseMomentLimit, mul_assoc] using! h
def platformReferenceExteriorLogPotentialLimit
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (s : ℝ) : ℝ :=
  Real.log s +
    platformReferenceBlockObservableLimit C k a hk ha ha2 hthreshold
      (fun _i d ↦ Real.log (d - s))
theorem tendsto_platformResidualRefinement_exteriorLogPotential
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {s : ℝ} (hsa : s < a) :
    Tendsto
      (fun n ↦ Real.log s +
        ∑ p,
          platformResidualRefinementAlpha C k n p *
            Real.log
              (platformResidualRefinementReference C k a
                hk ha ha2 hthreshold n p - s))
      atTop
      (nhds (platformReferenceExteriorLogPotentialLimit C k a
        hk ha ha2 hthreshold s)) := by
  have h := tendsto_platformResidualRefinement_blockObservable
    C k a hk ha ha2 hthreshold
    (fun _i d ↦ Real.log (d - s)) (by
      intro i
      exact (continuousOn_id.sub continuousOn_const).log fun d hd ↦
        (sub_pos.mpr (hsa.trans_le hd.1)).ne')
  simpa only [platformReferenceExteriorLogPotentialLimit] using!
    tendsto_const_nhds.add h
theorem eventually_platformResidualRefinement_exteriorLogPotential_pos
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {s : ℝ} (hsa : s < a)
    (hlimit : 0 < platformReferenceExteriorLogPotentialLimit C k a
      hk ha ha2 hthreshold s) :
    ∀ᶠ n in atTop,
      0 < Real.log s +
        ∑ p,
          platformResidualRefinementAlpha C k n p *
            Real.log
              (platformResidualRefinementReference C k a
                hk ha ha2 hthreshold n p - s) := by
  exact (tendsto_platformResidualRefinement_exteriorLogPotential
    C k a hk ha ha2 hthreshold hsa).eventually
      (Ioi_mem_nhds hlimit)
theorem eventually_half_platformReferenceExteriorLogPotentialLimit_le
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {s : ℝ} (hsa : s < a)
    (hlimit : 0 < platformReferenceExteriorLogPotentialLimit C k a
      hk ha ha2 hthreshold s) :
    ∀ᶠ n in atTop,
      platformReferenceExteriorLogPotentialLimit C k a
          hk ha ha2 hthreshold s / 2 ≤
        Real.log s +
          ∑ p,
            platformResidualRefinementAlpha C k n p *
              Real.log
                (platformResidualRefinementReference C k a
                  hk ha ha2 hthreshold n p - s) := by
  have hhalf :
      platformReferenceExteriorLogPotentialLimit C k a
          hk ha ha2 hthreshold s / 2 <
        platformReferenceExteriorLogPotentialLimit C k a
          hk ha ha2 hthreshold s := by
    linarith
  exact (tendsto_platformResidualRefinement_exteriorLogPotential
      C k a hk ha ha2 hthreshold hsa).eventually
    (Ici_mem_nhds hhalf)
end
end Erdos1038
end
section
open MeasureTheory Set
namespace Erdos1038
noncomputable section
private lemma platformAngularDistance_pos_all
    {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (theta : ℝ) :
    0 < platformAngularDistance a theta := by
  have hradius : 0 ≤ platformRadius a := by
    unfold platformRadius
    linarith
  have hmul : platformRadius a * Real.cos theta ≤ platformRadius a :=
    by simpa only [mul_one] using!
      mul_le_mul_of_nonneg_left (Real.cos_le_one theta) hradius
  have hlower : a ≤ platformAngularDistance a theta := by
    calc
      a = platformCenter a - platformRadius a :=
        (platformCenter_sub_radius a).symm
      _ ≤ platformCenter a - platformRadius a * Real.cos theta :=
        sub_le_sub_left hmul (platformCenter a)
      _ = platformAngularDistance a theta := rfl
  exact ha.trans_le hlower
private lemma continuous_platformAngularDensity_all
    (k : ℝ) {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) :
    Continuous (platformAngularDensity k a) := by
  have hdistance : Continuous (platformAngularDistance a) := by
    unfold platformAngularDistance
    fun_prop
  have hdistance_ne : ∀ theta : ℝ, platformAngularDistance a theta ≠ 0 :=
    fun theta ↦ (platformAngularDistance_pos_all ha ha2 theta).ne'
  unfold platformAngularDensity platformDensityCoefficient
  exact continuous_const.sub (continuous_const.div hdistance hdistance_ne)
lemma hasDerivAt_platformReferenceCumulative
    (k : ℝ) {a theta : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) :
    HasDerivAt (platformReferenceCumulative k a)
      ((1 / Real.pi) * platformAngularDensity k a theta) theta := by
  have hdensity := continuous_platformAngularDensity_all k ha ha2
  have hprimitive : HasDerivAt
      (fun right ↦ ∫ phi : ℝ in 0..right,
        platformAngularDensity k a phi)
      (platformAngularDensity k a theta) theta :=
    intervalIntegral.integral_hasDerivAt_right
      (hdensity.intervalIntegrable 0 theta)
      hdensity.aestronglyMeasurable.stronglyMeasurableAtFilter
      hdensity.continuousAt
  simpa only [platformReferenceCumulative] using!
    hprimitive.const_mul (1 / Real.pi)
@[simp]
lemma platformReferenceQuantile_cumulativeMap
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (theta : Icc (0 : ℝ) Real.pi) :
    platformReferenceQuantile k a hk ha ha2 hthreshold
        (platformReferenceCumulativeMap k a hk ha ha2 hthreshold theta) =
      platformAngularDistance a theta := by
  unfold platformReferenceQuantile
  apply congrArg (platformAngularDistance a)
  simpa only [platformReferenceCutMap] using!
    congrArg Subtype.val
      (platformReferenceCutMap_leftInverse
        k a hk ha ha2 hthreshold theta)
theorem integral_platformReferenceQuantile_eq_angular
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (F : ℝ → ℝ) (hF : ContinuousOn F (Icc a 2)) :
    (∫ u in (0 : ℝ)..1,
        F (platformReferenceQuantile k a hk ha ha2 hthreshold
          (projIcc 0 1 zero_le_one u))) =
      (1 / Real.pi) *
        ∫ theta in (0 : ℝ)..Real.pi,
          platformAngularDensity k a theta *
            F (platformAngularDistance a theta) := by
  let G : ℝ → ℝ := fun u ↦
    F (platformReferenceQuantile k a hk ha ha2 hthreshold
      (projIcc 0 1 zero_le_one u))
  have hG : Continuous G := by
    have hquantile : Continuous (fun u : ℝ ↦
        platformReferenceQuantile k a hk ha ha2 hthreshold
          (projIcc 0 1 zero_le_one u)) :=
      (continuous_platformReferenceQuantile
        k a hk ha ha2 hthreshold).comp continuous_projIcc
    exact hF.comp_continuous hquantile fun u ↦
      platformReferenceQuantile_mem_Icc k a hk ha ha2 hthreshold
        (projIcc 0 1 zero_le_one u)
  have hdensity := continuous_platformAngularDensity_all k ha ha2.le
  have hderivative : ∀ theta ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (platformReferenceCumulative k a)
        ((1 / Real.pi) * platformAngularDensity k a theta) theta :=
    fun theta _ ↦ hasDerivAt_platformReferenceCumulative k ha ha2.le
  have hderivativeContinuous : ContinuousOn
      (fun theta ↦ (1 / Real.pi) * platformAngularDensity k a theta)
      (Set.uIcc (0 : ℝ) Real.pi) :=
    (continuous_const.mul hdensity).continuousOn
  have hsubstitution := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := Real.pi)
    (f := platformReferenceCumulative k a)
    (f' := fun theta ↦ (1 / Real.pi) * platformAngularDensity k a theta)
    (g := G) hderivative hderivativeContinuous hG
  rw [platformReferenceCumulative_zero,
    platformReferenceCumulative_pi k ha ha2.le] at hsubstitution
  have hcompose (theta : ℝ) (htheta : theta ∈ Set.uIcc (0 : ℝ) Real.pi) :
      G (platformReferenceCumulative k a theta) =
        F (platformAngularDistance a theta) := by
    rw [uIcc_of_le Real.pi_pos.le] at htheta
    have hcumulative := platformReferenceCumulative_mem_Icc
      hk ha ha2 hthreshold htheta
    dsimp only [G]
    rw [projIcc_of_mem zero_le_one hcumulative]
    change F (platformReferenceQuantile k a hk ha ha2 hthreshold
      (platformReferenceCumulativeMap k a hk ha ha2 hthreshold
        ⟨theta, htheta⟩)) = _
    rw [platformReferenceQuantile_cumulativeMap]
  change (∫ u in (0 : ℝ)..1, G u) = _
  calc
    (∫ u in (0 : ℝ)..1, G u) =
        ∫ theta in (0 : ℝ)..Real.pi,
          (G ∘ platformReferenceCumulative k a) theta *
            ((1 / Real.pi) * platformAngularDensity k a theta) :=
      hsubstitution.symm
    _ = ∫ theta in (0 : ℝ)..Real.pi,
          (1 / Real.pi) *
            (platformAngularDensity k a theta *
              F (platformAngularDistance a theta)) := by
      apply intervalIntegral.integral_congr
      intro theta htheta
      change G (platformReferenceCumulative k a theta) *
          ((1 / Real.pi) * platformAngularDensity k a theta) = _
      rw [hcompose theta htheta]
      ring
    _ = (1 / Real.pi) *
        ∫ theta in (0 : ℝ)..Real.pi,
          platformAngularDensity k a theta *
            F (platformAngularDistance a theta) := by
      rw [intervalIntegral.integral_const_mul]
end
end Erdos1038
end
section
open MeasureTheory Set
open scoped BigOperators
namespace Erdos1038
noncomputable section
variable {iota : Type*} [Fintype iota] [LinearOrder iota]
def platformReferenceQuantileIntegrand
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  F (platformReferenceQuantile k a hk ha ha2 hthreshold
    (projIcc 0 1 zero_le_one u))
theorem continuous_platformReferenceQuantileIntegrand
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (F : ℝ → ℝ) (hF : ContinuousOn F (Icc a 2)) :
    Continuous (platformReferenceQuantileIntegrand k a
      hk ha ha2 hthreshold F) := by
  have hquantile : Continuous (fun u : ℝ ↦
      platformReferenceQuantile k a hk ha ha2 hthreshold
        (projIcc 0 1 zero_le_one u)) :=
    (continuous_platformReferenceQuantile k a hk ha ha2 hthreshold).comp
      continuous_projIcc
  exact hF.comp_continuous hquantile fun u ↦
    platformReferenceQuantile_mem_Icc k a hk ha ha2 hthreshold
      (projIcc 0 1 zero_le_one u)
theorem weight_mul_integral_platformResidualBlockReferenceIntegrand
    (C : ResidualConfiguration iota) (i : iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (F : ℝ → ℝ) :
    C.weight i *
        (∫ t in (0 : ℝ)..1,
          platformResidualBlockReferenceIntegrand C i
            k a hk ha ha2 hthreshold F t) =
      ∫ u in orderedResidualLeftMass C i..orderedResidualRightMass C i,
        platformReferenceQuantileIntegrand k a
          hk ha ha2 hthreshold F u := by
  let G := platformReferenceQuantileIntegrand k a
    hk ha ha2 hthreshold F
  have hlocal :
      (∫ t in (0 : ℝ)..1,
        platformResidualBlockReferenceIntegrand C i
          k a hk ha ha2 hthreshold F t) =
        ∫ t in (0 : ℝ)..1,
          G (orderedResidualLeftMass C i + C.weight i * t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hmass : orderedResidualLeftMass C i + C.weight i * t ∈
        Icc (0 : ℝ) 1 :=
      (platformResidualBlockMassParameter C i ⟨t, ht⟩).property
    unfold platformResidualBlockReferenceIntegrand G
      platformReferenceQuantileIntegrand
    rw [projIcc_of_mem zero_le_one ht]
    change F (platformReferenceQuantile k a hk ha ha2 hthreshold
        (platformResidualBlockMassParameter C i ⟨t, ht⟩)) =
      F (platformReferenceQuantile k a hk ha ha2 hthreshold
        (projIcc 0 1 zero_le_one
          (orderedResidualLeftMass C i + C.weight i * t)))
    rw [projIcc_of_mem zero_le_one hmass]
    congr 2
  rw [hlocal]
  have haffine := intervalIntegral.smul_integral_comp_add_mul
    (f := G) (a := (0 : ℝ)) (b := 1)
      (C.weight i) (orderedResidualLeftMass C i)
  simpa only [smul_eq_mul, mul_zero, add_zero, mul_one,
    orderedResidualRightMass_eq_left_add_weight] using! haffine
theorem sum_integral_platformReferenceQuantileIntegrand_blocks
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (F : ℝ → ℝ) (hF : ContinuousOn F (Icc a 2)) :
    (∑ i,
      ∫ u in orderedResidualLeftMass C i..orderedResidualRightMass C i,
        platformReferenceQuantileIntegrand k a
          hk ha ha2 hthreshold F u) =
      ∫ u in (0 : ℝ)..1,
        platformReferenceQuantileIntegrand k a
          hk ha ha2 hthreshold F u := by
  let G := platformReferenceQuantileIntegrand k a
    hk ha ha2 hthreshold F
  let primitive : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, G u
  have hcontinuous : Continuous G := by
    simpa only [G] using! continuous_platformReferenceQuantileIntegrand
      k a hk ha ha2 hthreshold F hF
  have hblock (i : iota) :
      (∫ u in orderedResidualLeftMass C i..orderedResidualRightMass C i,
        G u) =
        primitive (orderedResidualRightMass C i) -
          primitive (orderedResidualLeftMass C i) := by
    have hleft : IntervalIntegrable G volume (0 : ℝ)
        (orderedResidualLeftMass C i) :=
      hcontinuous.intervalIntegrable _ _
    have hright : IntervalIntegrable G volume
        (orderedResidualLeftMass C i) (orderedResidualRightMass C i) :=
      hcontinuous.intervalIntegrable _ _
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      hleft hright
    dsimp only [primitive]
    linarith
  have htelescope := sum_apply_orderedResidualRight_sub_left C primitive
  calc
    (∑ i,
        ∫ u in orderedResidualLeftMass C i..orderedResidualRightMass C i,
          platformReferenceQuantileIntegrand k a
            hk ha ha2 hthreshold F u) =
        ∑ i,
          (primitive (orderedResidualRightMass C i) -
            primitive (orderedResidualLeftMass C i)) := by
      apply Finset.sum_congr rfl
      intro i _hi
      simpa only [G] using! hblock i
    _ = primitive 1 - primitive 0 := htelescope
    _ = ∫ u in (0 : ℝ)..1,
          platformReferenceQuantileIntegrand k a
            hk ha ha2 hthreshold F u := by
      simp only [primitive, intervalIntegral.integral_same, sub_zero, G]
theorem platformReferenceBlockObservableLimit_const_eq_quantileIntegral
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (F : ℝ → ℝ) (hF : ContinuousOn F (Icc a 2)) :
    platformReferenceBlockObservableLimit C k a hk ha ha2 hthreshold
        (fun _i ↦ F) =
      (1 / k) *
        (∫ u in (0 : ℝ)..1,
          platformReferenceQuantileIntegrand k a
            hk ha ha2 hthreshold F u) := by
  unfold platformReferenceBlockObservableLimit
  calc
    (∑ i, residualLagrangeAlpha C k i *
        (∫ t in (0 : ℝ)..1,
          platformResidualBlockReferenceIntegrand C i
            k a hk ha ha2 hthreshold F t)) =
      ∑ i, (1 / k) *
        (C.weight i *
          (∫ t in (0 : ℝ)..1,
            platformResidualBlockReferenceIntegrand C i
              k a hk ha ha2 hthreshold F t)) := by
      apply Finset.sum_congr rfl
      intro i _hi
      unfold residualLagrangeAlpha
      ring
    _ = ∑ i, (1 / k) *
        (∫ u in orderedResidualLeftMass C i..orderedResidualRightMass C i,
          platformReferenceQuantileIntegrand k a
            hk ha ha2 hthreshold F u) := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [weight_mul_integral_platformResidualBlockReferenceIntegrand]
    _ = (1 / k) *
        (∑ i,
          ∫ u in orderedResidualLeftMass C i..orderedResidualRightMass C i,
            platformReferenceQuantileIntegrand k a
              hk ha ha2 hthreshold F u) := by
      rw [Finset.mul_sum]
    _ = (1 / k) *
        (∫ u in (0 : ℝ)..1,
          platformReferenceQuantileIntegrand k a
            hk ha ha2 hthreshold F u) := by
      rw [sum_integral_platformReferenceQuantileIntegrand_blocks
        C k a hk ha ha2 hthreshold F hF]
theorem platformReferenceBlockObservableLimit_const_eq_angularIntegral
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (F : ℝ → ℝ) (hF : ContinuousOn F (Icc a 2)) :
    platformReferenceBlockObservableLimit C k a hk ha ha2 hthreshold
        (fun _i ↦ F) =
      (1 / k) * (1 / Real.pi) *
        (∫ theta in (0 : ℝ)..Real.pi,
          platformAngularDensity k a theta *
            F (platformAngularDistance a theta)) := by
  rw [platformReferenceBlockObservableLimit_const_eq_quantileIntegral
    C k a hk ha ha2 hthreshold F hF]
  change (1 / k) *
      (∫ u in (0 : ℝ)..1,
        F (platformReferenceQuantile k a hk ha ha2 hthreshold
          (projIcc 0 1 zero_le_one u))) = _
  rw [integral_platformReferenceQuantile_eq_angular
    k a hk ha ha2 hthreshold F hF]
  ring
theorem platformReferenceInverseMomentLimit_eq_quantileIntegral
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (ell : ℕ) :
    platformReferenceInverseMomentLimit C k a
        hk ha ha2 hthreshold ell =
      (1 / k) *
        (∫ u in (0 : ℝ)..1,
          platformReferenceQuantileIntegrand k a
            hk ha ha2 hthreshold (fun d ↦ d⁻¹ ^ ell) u) := by
  unfold platformReferenceInverseMomentLimit
  apply platformReferenceBlockObservableLimit_const_eq_quantileIntegral
  exact ((continuousOn_id (s := Icc a 2)).inv₀ fun d hd ↦
    (ha.trans_le hd.1).ne').pow ell
theorem platformReferenceInverseMomentLimit_eq_angularIntegral
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (ell : ℕ) :
    platformReferenceInverseMomentLimit C k a
        hk ha ha2 hthreshold ell =
      (1 / k) * (1 / Real.pi) *
        (∫ theta in (0 : ℝ)..Real.pi,
          platformAngularDensity k a theta *
            (platformAngularDistance a theta)⁻¹ ^ ell) := by
  unfold platformReferenceInverseMomentLimit
  apply platformReferenceBlockObservableLimit_const_eq_angularIntegral
  exact ((continuousOn_id (s := Icc a 2)).inv₀ fun d hd ↦
    (ha.trans_le hd.1).ne').pow ell
theorem platformReferenceLogMomentLimit_eq_quantileIntegral
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    platformReferenceLogMomentLimit C k a
        hk ha ha2 hthreshold =
      (1 / k) *
        (∫ u in (0 : ℝ)..1,
          platformReferenceQuantileIntegrand k a
            hk ha ha2 hthreshold Real.log u) := by
  unfold platformReferenceLogMomentLimit
  apply platformReferenceBlockObservableLimit_const_eq_quantileIntegral
  exact continuousOn_id.log fun d hd ↦ (ha.trans_le hd.1).ne'
theorem platformReferenceLogMomentLimit_eq_angularIntegral
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    platformReferenceLogMomentLimit C k a
        hk ha ha2 hthreshold =
      (1 / k) * (1 / Real.pi) *
        (∫ theta in (0 : ℝ)..Real.pi,
          platformAngularDensity k a theta *
            Real.log (platformAngularDistance a theta)) := by
  unfold platformReferenceLogMomentLimit
  apply platformReferenceBlockObservableLimit_const_eq_angularIntegral
  exact continuousOn_id.log fun d hd ↦ (ha.trans_le hd.1).ne'
theorem platformReferenceExteriorLogPotentialLimit_eq_quantileIntegral
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {s : ℝ} (hsa : s < a) :
    platformReferenceExteriorLogPotentialLimit C k a
        hk ha ha2 hthreshold s =
      Real.log s + (1 / k) *
        (∫ u in (0 : ℝ)..1,
          platformReferenceQuantileIntegrand k a
            hk ha ha2 hthreshold (fun d ↦ Real.log (d - s)) u) := by
  unfold platformReferenceExteriorLogPotentialLimit
  rw [platformReferenceBlockObservableLimit_const_eq_quantileIntegral]
  exact (continuousOn_id.sub continuousOn_const).log fun d hd ↦
    (sub_pos.mpr (hsa.trans_le hd.1)).ne'
theorem platformReferenceExteriorLogPotentialLimit_eq_angularIntegral
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {s : ℝ} (hsa : s < a) :
    platformReferenceExteriorLogPotentialLimit C k a
        hk ha ha2 hthreshold s =
      Real.log s + (1 / k) * (1 / Real.pi) *
        (∫ theta in (0 : ℝ)..Real.pi,
          platformAngularDensity k a theta *
            Real.log (platformAngularDistance a theta - s)) := by
  unfold platformReferenceExteriorLogPotentialLimit
  rw [platformReferenceBlockObservableLimit_const_eq_angularIntegral]
  exact (continuousOn_id.sub continuousOn_const).log fun d hd ↦
    (sub_pos.mpr (hsa.trans_le hd.1)).ne'
end
end Erdos1038
end
section
open Filter
open scoped BigOperators Topology
noncomputable section
namespace PowerSeries
def inverseMomentSeries {iota : Type*} [Fintype iota]
    (a d : iota → ℝ) : RPS :=
  mk fun r ↦ ∑ i, a i * (d i)⁻¹ ^ (r + 1)
@[simp]
lemma coeff_inverseMomentSeries {iota : Type*} [Fintype iota]
    (a d : iota → ℝ) (r : ℕ) :
    coeff r (inverseMomentSeries a d) =
      ∑ i, a i * (d i)⁻¹ ^ (r + 1) := by
  rw [inverseMomentSeries, coeff_mk]
lemma lagrangeFactorSeries_add (a b d : ℝ) :
    lagrangeFactorSeries (a + b) d =
      lagrangeFactorSeries a d * lagrangeFactorSeries b d := by
  rw [lagrangeFactorSeries, lagrangeFactorSeries,
    lagrangeFactorSeries, ← map_mul, ← binomialSeries_add]
  congr 2
  ring
lemma derivative_lagrangeFactorSeries (a d : ℝ) :
    (PowerSeries.derivative (R := ℝ)) (lagrangeFactorSeries a d) =
      C (a * d⁻¹) * lagrangeFactorSeries (a + 1) d := by
  ext r
  rw [coeff_derivative, coeff_C_mul,
    coeff_lagrangeFactorSeries, coeff_lagrangeFactorSeries]
  rw [ascPochhammer_succ_eval]
  rw [Nat.factorial_succ]
  push_cast
  have hfac : ((r.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hfac]
  have hpoch :
      (ascPochhammer ℝ r).eval a * (a + (r : ℝ)) =
        a * (ascPochhammer ℝ r).eval (a + 1) := by
    calc
      (ascPochhammer ℝ r).eval a * (a + (r : ℝ)) =
          (ascPochhammer ℝ (r + 1)).eval a :=
        (ascPochhammer_succ_eval r a).symm
      _ = a * (ascPochhammer ℝ r).eval (a + 1) := by
        rw [ascPochhammer_succ_left]
        simp
  rw [pow_succ, hpoch]
  ring
lemma derivative_prod_lagrangeFactorSeries
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    (s : Finset iota) (a d : iota → ℝ) :
    (PowerSeries.derivative (R := ℝ))
        (∏ i ∈ s, lagrangeFactorSeries (a i) (d i)) =
      (∏ i ∈ s, lagrangeFactorSeries (a i) (d i)) *
        (∑ i ∈ s, C (a i * (d i)⁻¹) *
          lagrangeFactorSeries 1 (d i)) := by
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.prod_empty, Finset.sum_empty, mul_zero] using!
        (PowerSeries.derivative_one (R := ℝ))
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi,
        (PowerSeries.derivative (R := ℝ)).leibniz,
        derivative_lagrangeFactorSeries, ih,
        lagrangeFactorSeries_add]
      simp only [smul_eq_mul]
      ring
theorem derivative_lagrangePhi_pow_eq_mul_inverseMomentSeries
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    (a d : iota → ℝ) (n : ℕ) :
    (PowerSeries.derivative (R := ℝ)) ((lagrangePhi a d) ^ n) =
      (lagrangePhi a d) ^ n *
        (C (n : ℝ) * inverseMomentSeries a d) := by
  rw [lagrangePhi_pow]
  rw [derivative_prod_lagrangeFactorSeries Finset.univ
    (fun i ↦ (n : ℝ) * a i) d]
  congr 1
  ext r
  rw [map_sum, coeff_C_mul, coeff_inverseMomentSeries]
  simp only [coeff_C_mul, coeff_lagrangeFactorSeries]
  rw [show (ascPochhammer ℝ r).eval 1 /
      (r.factorial : ℝ) = 1 by
    rw [← real_multichoose_eq_ascPochhammer_div,
      Ring.multichoose_one]]
  simp only [one_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring
end PowerSeries
namespace Erdos1038
def momentKernelCoefficient (c : ℝ) (moment : ℕ → ℝ) (r : ℕ) : ℝ :=
  Nat.strongRec (t := r) (motive := fun _ => ℝ) fun r previous ↦
    if hr : r = 0 then 1 else
      (r : ℝ)⁻¹ *
        ∑ p : ↑(Finset.HasAntidiagonal.antidiagonal (r - 1)),
          previous p.1.1 (by
            have hp := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
            omega) * (c * moment (p.1.2 + 1))
@[simp]
lemma momentKernelCoefficient_zero (c : ℝ) (moment : ℕ → ℝ) :
    momentKernelCoefficient c moment 0 = 1 := by
  rw [momentKernelCoefficient, Nat.strongRec_eq]
  simp
lemma momentKernelCoefficient_succ (c : ℝ) (moment : ℕ → ℝ)
    (r : ℕ) :
    momentKernelCoefficient c moment (r + 1) =
      ((r + 1 : ℕ) : ℝ)⁻¹ *
        ∑ p : ↑(Finset.HasAntidiagonal.antidiagonal r),
          momentKernelCoefficient c moment p.1.1 *
            (c * moment (p.1.2 + 1)) := by
  rw [momentKernelCoefficient, Nat.strongRec_eq]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceDIte]
  congr 2
theorem coeff_lagrangePhi_pow_eq_momentKernelCoefficient
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    (a d : iota → ℝ) (n r : ℕ) :
    PowerSeries.coeff r ((PowerSeries.lagrangePhi a d) ^ n) =
      momentKernelCoefficient (n : ℝ)
        (fun ell ↦ ∑ i, a i * (d i)⁻¹ ^ ell) r := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
      cases r with
      | zero =>
          rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
            map_pow, PowerSeries.lagrangePhi_constantCoeff,
            one_pow, momentKernelCoefficient_zero]
      | succ r =>
          have hder := congrArg (PowerSeries.coeff r)
            (PowerSeries.derivative_lagrangePhi_pow_eq_mul_inverseMomentSeries
              a d n)
          rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at hder
          simp only [PowerSeries.coeff_C_mul,
            PowerSeries.coeff_inverseMomentSeries] at hder
          have hsum :
              (∑ p ∈ Finset.HasAntidiagonal.antidiagonal r,
                PowerSeries.coeff p.1
                    ((PowerSeries.lagrangePhi a d) ^ n) *
                  ((n : ℝ) *
                    ∑ i, a i * (d i)⁻¹ ^ (p.2 + 1))) =
                ∑ p ∈ Finset.HasAntidiagonal.antidiagonal r,
                  momentKernelCoefficient (n : ℝ)
                      (fun ell ↦ ∑ i, a i * (d i)⁻¹ ^ ell) p.1 *
                    ((n : ℝ) *
                      ∑ i, a i * (d i)⁻¹ ^ (p.2 + 1)) := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [ih p.1 (by
              have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
              omega)]
          rw [hsum] at hder
          rw [momentKernelCoefficient_succ]
          calc
            PowerSeries.coeff (r + 1)
                ((PowerSeries.lagrangePhi a d) ^ n) =
                ((r + 1 : ℕ) : ℝ)⁻¹ *
                  (PowerSeries.coeff (r + 1)
                    ((PowerSeries.lagrangePhi a d) ^ n) *
                      ((r : ℝ) + 1)) := by
                have hr : ((r : ℝ) + 1) ≠ 0 := by positivity
                field_simp
                push_cast
                rfl
            _ = ((r + 1 : ℕ) : ℝ)⁻¹ *
                ∑ p ∈ Finset.HasAntidiagonal.antidiagonal r,
                  momentKernelCoefficient (n : ℝ)
                      (fun ell ↦ ∑ i, a i * (d i)⁻¹ ^ ell) p.1 *
                    ((n : ℝ) *
                      ∑ i, a i * (d i)⁻¹ ^ (p.2 + 1)) := by
                rw [hder]
            _ = _ := by
                congr 1
                conv_lhs =>
                  rw [← Finset.sum_attach, Finset.attach_eq_univ]
theorem tendsto_momentKernelCoefficient
    {beta : Type*} {l : Filter beta}
    (c : ℝ) {momentSequence : beta → ℕ → ℝ}
    {momentLimit : ℕ → ℝ}
    (hmoment : ∀ ell, Tendsto (fun b ↦ momentSequence b ell) l
      (nhds (momentLimit ell))) (r : ℕ) :
    Tendsto
      (fun b ↦ momentKernelCoefficient c (momentSequence b) r) l
      (nhds (momentKernelCoefficient c momentLimit r)) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
      cases r with
      | zero =>
          simpa only [momentKernelCoefficient_zero] using!
            (tendsto_const_nhds : Tendsto (fun _b : beta ↦ (1 : ℝ)) l
              (nhds 1))
      | succ r =>
          have hsum : Tendsto
              (fun b ↦ ∑ p : ↑(Finset.HasAntidiagonal.antidiagonal r),
                momentKernelCoefficient c (momentSequence b) p.1.1 *
                  (c * momentSequence b (p.1.2 + 1))) l
              (nhds (∑ p : ↑(Finset.HasAntidiagonal.antidiagonal r),
                momentKernelCoefficient c momentLimit p.1.1 *
                  (c * momentLimit (p.1.2 + 1)))) := by
            apply tendsto_finsetSum Finset.univ
            intro p hp
            exact (ih p.1.1 (by
              have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
              omega)).mul (tendsto_const_nhds.mul
                (hmoment (p.1.2 + 1)))
          simpa only [momentKernelCoefficient_succ] using!
            (tendsto_const_nhds.mul hsum : Tendsto
              (fun b ↦ ((r + 1 : ℕ) : ℝ)⁻¹ *
                ∑ p : ↑(Finset.HasAntidiagonal.antidiagonal r),
                  momentKernelCoefficient c (momentSequence b) p.1.1 *
                    (c * momentSequence b (p.1.2 + 1))) l
              (nhds (((r + 1 : ℕ) : ℝ)⁻¹ *
                ∑ p : ↑(Finset.HasAntidiagonal.antidiagonal r),
                  momentKernelCoefficient c momentLimit p.1.1 *
                    (c * momentLimit (p.1.2 + 1)))))
def momentKernelCoefficientDirectional
    (c : ℝ) (moment velocity : ℕ → ℝ) (r : ℕ) : ℝ :=
  Nat.strongRec (t := r) (motive := fun _ => ℝ) fun r previous ↦
    if hr : r = 0 then 0 else
      (r : ℝ)⁻¹ *
        ∑ p : ↑(Finset.HasAntidiagonal.antidiagonal (r - 1)),
          (previous p.1.1 (by
              have hp := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
              omega) * (c * moment (p.1.2 + 1)) +
            momentKernelCoefficient c moment p.1.1 *
              (c * velocity (p.1.2 + 1)))
@[simp]
lemma momentKernelCoefficientDirectional_zero
    (c : ℝ) (moment velocity : ℕ → ℝ) :
    momentKernelCoefficientDirectional c moment velocity 0 = 0 := by
  rw [momentKernelCoefficientDirectional, Nat.strongRec_eq]
  simp
lemma momentKernelCoefficientDirectional_succ
    (c : ℝ) (moment velocity : ℕ → ℝ) (r : ℕ) :
    momentKernelCoefficientDirectional c moment velocity (r + 1) =
      ((r + 1 : ℕ) : ℝ)⁻¹ *
        ∑ p : ↑(Finset.HasAntidiagonal.antidiagonal r),
          (momentKernelCoefficientDirectional c moment velocity p.1.1 *
              (c * moment (p.1.2 + 1)) +
            momentKernelCoefficient c moment p.1.1 *
              (c * velocity (p.1.2 + 1))) := by
  rw [momentKernelCoefficientDirectional, Nat.strongRec_eq]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
  congr 2
theorem hasDerivAt_momentKernelCoefficient
    (c : ℝ) {momentPath : ℝ → ℕ → ℝ}
    {velocity : ℕ → ℝ} {t : ℝ}
    (hmoment : ∀ ell, HasDerivAt (fun u ↦ momentPath u ell)
      (velocity ell) t) (r : ℕ) :
    HasDerivAt
      (fun u ↦ momentKernelCoefficient c (momentPath u) r)
      (momentKernelCoefficientDirectional c (momentPath t) velocity r) t := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
      cases r with
      | zero =>
          simpa only [momentKernelCoefficient_zero,
            momentKernelCoefficientDirectional_zero] using!
            (hasDerivAt_const t (1 : ℝ))
      | succ r =>
          have hsum := HasDerivAt.sum (u :=
              (Finset.univ : Finset ↑(Finset.HasAntidiagonal.antidiagonal r))) fun p hp ↦
            (ih p.1.1 (by
                have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
                omega)).mul
              ((hmoment (p.1.2 + 1)).const_mul c)
          have hscaled := hsum.const_mul (((r + 1 : ℕ) : ℝ)⁻¹)
          simpa only [momentKernelCoefficient_succ,
            momentKernelCoefficientDirectional_succ,
            Finset.sum_apply] using! hscaled
theorem tendsto_momentKernelCoefficientDirectional
    {beta : Type*} {l : Filter beta}
    (c : ℝ) {momentSequence velocitySequence : beta → ℕ → ℝ}
    {momentLimit velocityLimit : ℕ → ℝ}
    (hmoment : ∀ ell, Tendsto (fun b ↦ momentSequence b ell) l
      (nhds (momentLimit ell)))
    (hvelocity : ∀ ell, Tendsto (fun b ↦ velocitySequence b ell) l
      (nhds (velocityLimit ell))) (r : ℕ) :
    Tendsto
      (fun b ↦ momentKernelCoefficientDirectional c
        (momentSequence b) (velocitySequence b) r) l
      (nhds (momentKernelCoefficientDirectional c
        momentLimit velocityLimit r)) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
      cases r with
      | zero =>
          simpa only [momentKernelCoefficientDirectional_zero] using!
            (tendsto_const_nhds : Tendsto (fun _b : beta ↦ (0 : ℝ)) l
              (nhds 0))
      | succ r =>
          have hsum : Tendsto
              (fun b ↦ ∑ p : ↑(Finset.HasAntidiagonal.antidiagonal r),
                (momentKernelCoefficientDirectional c
                    (momentSequence b) (velocitySequence b) p.1.1 *
                      (c * momentSequence b (p.1.2 + 1)) +
                  momentKernelCoefficient c (momentSequence b) p.1.1 *
                    (c * velocitySequence b (p.1.2 + 1)))) l
              (nhds (∑ p : ↑(Finset.HasAntidiagonal.antidiagonal r),
                (momentKernelCoefficientDirectional c
                    momentLimit velocityLimit p.1.1 *
                      (c * momentLimit (p.1.2 + 1)) +
                  momentKernelCoefficient c momentLimit p.1.1 *
                    (c * velocityLimit (p.1.2 + 1))))) := by
            apply tendsto_finsetSum Finset.univ
            intro p hp
            exact ((ih p.1.1 (by
                have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
                omega)).mul (tendsto_const_nhds.mul
                  (hmoment (p.1.2 + 1)))).add
              ((tendsto_momentKernelCoefficient c hmoment p.1.1).mul
                (tendsto_const_nhds.mul (hvelocity (p.1.2 + 1))))
          simpa only [momentKernelCoefficientDirectional_succ] using!
            (tendsto_const_nhds.mul hsum : Tendsto
              (fun b ↦ ((r + 1 : ℕ) : ℝ)⁻¹ *
                ∑ p : ↑(Finset.HasAntidiagonal.antidiagonal r),
                  (momentKernelCoefficientDirectional c
                      (momentSequence b) (velocitySequence b) p.1.1 *
                        (c * momentSequence b (p.1.2 + 1)) +
                    momentKernelCoefficient c (momentSequence b) p.1.1 *
                      (c * velocitySequence b (p.1.2 + 1)))) l
              (nhds (((r + 1 : ℕ) : ℝ)⁻¹ *
                ∑ p : ↑(Finset.HasAntidiagonal.antidiagonal r),
                  (momentKernelCoefficientDirectional c
                      momentLimit velocityLimit p.1.1 *
                        (c * momentLimit (p.1.2 + 1)) +
                    momentKernelCoefficient c momentLimit p.1.1 *
                      (c * velocityLimit (p.1.2 + 1))))))
def inverseMomentDirectional {iota : Type*} [Fintype iota]
    (a reference target : iota → ℝ) (ell : ℕ) : ℝ :=
  -(ell : ℝ) *
    ∑ i, a i * (target i - reference i) *
      (reference i)⁻¹ ^ (ell + 1)
theorem hasDerivAt_inverseMoment_line
    {iota : Type*} [Fintype iota]
    (a reference target : iota → ℝ)
    (href : reference ∈ positiveCoordinates iota) (ell : ℕ) :
    HasDerivAt
      (fun t ↦ ∑ i, a i *
        ((AffineMap.lineMap (k := ℝ) reference target t) i)⁻¹ ^ ell)
      (inverseMomentDirectional a reference target ell) 0 := by
  cases ell with
  | zero =>
      simp only [pow_zero, mul_one, inverseMomentDirectional,
        Nat.cast_zero, neg_zero, zero_mul]
      exact hasDerivAt_const (0 : ℝ) (∑ i, a i)
  | succ ell =>
      have hs := HasDerivAt.sum (u := Finset.univ) fun i hi ↦ by
        have hcoord := hasDerivAt_lineMap_coordinate reference target i
        have hinv := hcoord.inv (by simpa using! (href i).ne')
        exact (hinv.pow (ell + 1)).const_mul (a i)
      convert! hs using 1
      · funext t
        simp
      · simp only [inverseMomentDirectional, Nat.cast_add,
          Nat.cast_one, AffineMap.lineMap_apply_zero]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hsub : ell + 1 - 1 = ell := by omega
        rw [hsub]
        simp only [Pi.inv_apply, AffineMap.lineMap_apply_zero]
        rw [show ell + 1 + 1 = ell + 2 by omega, pow_add]
        norm_num [div_pow]
        ring
def scaledLagrangeCoefficientMomentDirectional
    {iota : Type*} [Fintype iota]
    (a : iota → ℝ) (degree : ℕ)
    (reference target : iota → ℝ) : ℝ :=
  inverseMonomialDirectional
      (fun i ↦ (degree : ℝ) * a i) reference target *
      ((degree : ℝ)⁻¹ *
        momentKernelCoefficient (degree : ℝ)
          (fun ell ↦ ∑ i, a i * (reference i)⁻¹ ^ ell)
          (degree - 1)) +
    inverseMonomial (fun i ↦ (degree : ℝ) * a i) reference *
      ((degree : ℝ)⁻¹ *
        momentKernelCoefficientDirectional (degree : ℝ)
          (fun ell ↦ ∑ i, a i * (reference i)⁻¹ ^ ell)
          (inverseMomentDirectional a reference target) (degree - 1))
theorem scaledLagrangeCoefficientDirectional_eq_moment
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    (a : iota → ℝ) {degree : ℕ} (hdegree : 0 < degree)
    (reference target : iota → ℝ)
    (href : reference ∈ positiveCoordinates iota) :
    scaledLagrangeCoefficientDirectional a degree reference target =
      scaledLagrangeCoefficientMomentDirectional a degree
        reference target := by
  let line : ℝ → iota → ℝ :=
    AffineMap.lineMap (k := ℝ) reference target
  let momentPath : ℝ → ℕ → ℝ := fun t ell ↦
    ∑ i, a i * (line t i)⁻¹ ^ ell
  have hmoment (ell : ℕ) : HasDerivAt
      (fun t ↦ momentPath t ell)
      (inverseMomentDirectional a reference target ell) 0 := by
    simpa only [momentPath, line] using!
      hasDerivAt_inverseMoment_line a reference target href ell
  have hmomentCoefficient := hasDerivAt_momentKernelCoefficient
    (degree : ℝ) hmoment (degree - 1)
  have hscale := hasDerivAt_inverseMonomial_line
    (fun i ↦ (degree : ℝ) * a i) reference target href
  have hformula := hscale.mul
    (hmomentCoefficient.const_mul (degree : ℝ)⁻¹)
  have hpositive : ∀ᶠ t in nhds (0 : ℝ),
      line t ∈ positiveCoordinates iota := by
    change ∀ᶠ t in nhds (0 : ℝ), ∀ i, 0 < line t i
    rw [Filter.eventually_all]
    intro i
    have hcontinuous :=
      (hasDerivAt_lineMap_coordinate reference target i).continuousAt
    have hrefline : 0 < line 0 i := by
      simpa only [line, AffineMap.lineMap_apply_zero] using! href i
    exact hcontinuous.eventually (Ioi_mem_nhds hrefline)
  have hevent :
      (fun t ↦ inverseMonomial
          (fun i ↦ (degree : ℝ) * a i) (line t) *
        ((degree : ℝ)⁻¹ *
          momentKernelCoefficient (degree : ℝ) (momentPath t)
            (degree - 1))) =ᶠ[nhds (0 : ℝ)]
        (scaledLagrangeCoefficient a degree ∘ line) := by
    filter_upwards [hpositive] with t ht
    change inverseMonomial
        (fun i ↦ (degree : ℝ) * a i) (line t) *
          ((degree : ℝ)⁻¹ *
            momentKernelCoefficient (degree : ℝ) (momentPath t)
              (degree - 1)) =
      scaledLagrangeCoefficient a degree (line t)
    rw [scaledLagrangeCoefficient_eq_mul_coeff_phi_pow
      a (line t) ht hdegree]
    rw [coeff_lagrangePhi_pow_eq_momentKernelCoefficient]
  have hevent' :
      (scaledLagrangeCoefficient a degree ∘ line) =ᶠ[nhds (0 : ℝ)]
        ((inverseMonomial (fun i ↦ (degree : ℝ) * a i) ∘ line) *
          fun t ↦ (degree : ℝ)⁻¹ *
            momentKernelCoefficient (degree : ℝ) (momentPath t)
              (degree - 1)) := by
    simpa only [Function.comp_apply, Pi.mul_apply] using! hevent.symm
  have hformulaActual := hformula.congr_of_eventuallyEq (by
    simpa only [line] using! hevent')
  have hactual := hasDerivAt_scaledLagrangeCoefficient_line
    a degree (reference := reference) (target := target) href
  have hderivative := hactual.unique hformulaActual
  simpa only [scaledLagrangeCoefficientMomentDirectional,
    line, momentPath, Function.comp_apply,
    AffineMap.lineMap_apply_zero] using! hderivative
end Erdos1038
end
end
section
open Filter Set
open scoped BigOperators Topology
namespace Erdos1038
noncomputable section
variable {iota : Type*} [Fintype iota] [LinearOrder iota]
def platformReferenceScaledLagrangeCoefficientLimit
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (degree : ℕ) : ℝ :=
  Real.exp (-((degree : ℝ) *
      platformReferenceLogMomentLimit C k a hk ha ha2 hthreshold)) *
    (degree : ℝ)⁻¹ *
      momentKernelCoefficient (degree : ℝ)
        (platformReferenceInverseMomentLimit C k a
          hk ha ha2 hthreshold) (degree - 1)
def platformReferenceInverseMomentVelocityLimit
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (ell : ℕ) : ℝ :=
  -(ell : ℝ) *
    platformReferenceMaterialInverseMomentLimit C k a
      hk ha ha2 hthreshold ell
def platformReferenceScaledLagrangeCoefficientDirectionalLimit
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (degree : ℕ) : ℝ :=
  let scale := Real.exp (-((degree : ℝ) *
    platformReferenceLogMomentLimit C k a hk ha ha2 hthreshold))
  let scaleDirectional := -(scale * ((degree : ℝ) *
    platformReferenceMaterialInverseMomentLimit C k a
      hk ha ha2 hthreshold 0))
  scaleDirectional * ((degree : ℝ)⁻¹ *
      momentKernelCoefficient (degree : ℝ)
        (platformReferenceInverseMomentLimit C k a
          hk ha ha2 hthreshold) (degree - 1)) +
    scale * ((degree : ℝ)⁻¹ *
      momentKernelCoefficientDirectional (degree : ℝ)
        (platformReferenceInverseMomentLimit C k a
          hk ha ha2 hthreshold)
        (platformReferenceInverseMomentVelocityLimit C k a
          hk ha ha2 hthreshold) (degree - 1))
theorem tendsto_inverseMonomial_scaledPlatformResidualRefinementReference
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (degree : ℕ) :
    Tendsto
      (fun n ↦ inverseMonomial
        (fun p ↦ (degree : ℝ) *
          platformResidualRefinementAlpha C k n p)
        (platformResidualRefinementReference C k a
          hk ha ha2 hthreshold n))
      atTop
      (nhds (Real.exp (-((degree : ℝ) *
        platformReferenceLogMomentLimit C k a
          hk ha ha2 hthreshold)))) := by
  have hlog := tendsto_platformResidualRefinement_logMoment
    C k a hk ha ha2 hthreshold
  have hscaled := hlog.const_mul (degree : ℝ)
  have hexp := (Real.continuous_exp.tendsto _).comp hscaled.neg
  simpa only [inverseMonomial, Finset.mul_sum, mul_assoc] using! hexp
theorem tendsto_inverseMomentDirectional_platformResidualRefinement
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (ell : ℕ) :
    Tendsto
      (fun n ↦ inverseMomentDirectional
        (platformResidualRefinementAlpha C k n)
        (platformResidualRefinementReference C k a
          hk ha ha2 hthreshold n)
        (platformResidualRefinementTarget C n) ell)
      atTop
      (nhds (platformReferenceInverseMomentVelocityLimit C k a
        hk ha ha2 hthreshold ell)) := by
  have hmaterial :=
    tendsto_platformResidualRefinement_materialInverseMoment
      C k a hk ha ha2 hthreshold ell
  simpa only [inverseMomentDirectional,
    platformReferenceInverseMomentVelocityLimit, mul_assoc] using!
      hmaterial.const_mul (-(ell : ℝ))
theorem tendsto_inverseMonomialDirectional_scaledPlatformRefinement
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (degree : ℕ) :
    Tendsto
      (fun n ↦ inverseMonomialDirectional
        (fun p ↦ (degree : ℝ) *
          platformResidualRefinementAlpha C k n p)
        (platformResidualRefinementReference C k a
          hk ha ha2 hthreshold n)
        (platformResidualRefinementTarget C n))
      atTop
      (nhds (-(Real.exp (-((degree : ℝ) *
          platformReferenceLogMomentLimit C k a hk ha ha2 hthreshold)) *
        ((degree : ℝ) *
          platformReferenceMaterialInverseMomentLimit C k a
            hk ha ha2 hthreshold 0)))) := by
  have hscale :=
    tendsto_inverseMonomial_scaledPlatformResidualRefinementReference
      C k a hk ha ha2 hthreshold degree
  have hmaterial :=
    tendsto_platformResidualRefinement_materialInverseMoment
      C k a hk ha ha2 hthreshold 0
  have hproduct := hscale.mul (hmaterial.const_mul (degree : ℝ))
  apply hproduct.neg.congr'
  exact Filter.Eventually.of_forall fun n ↦ by
    unfold inverseMonomialDirectional
    simp only [div_eq_mul_inv, zero_add, pow_one]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    ring
theorem tendsto_scaledLagrangeCoefficient_platformResidualRefinement
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {degree : ℕ} (hdegree : 0 < degree) :
    Tendsto
      (fun n ↦ scaledLagrangeCoefficient
        (platformResidualRefinementAlpha C k n) degree
        (platformResidualRefinementReference C k a
          hk ha ha2 hthreshold n))
      atTop
      (nhds (platformReferenceScaledLagrangeCoefficientLimit C k a
        hk ha ha2 hthreshold degree)) := by
  have hmomentCoefficient := tendsto_momentKernelCoefficient (degree : ℝ)
    (momentSequence := fun n ell ↦ ∑ p,
      platformResidualRefinementAlpha C k n p *
        (platformResidualRefinementReference C k a
          hk ha ha2 hthreshold n p)⁻¹ ^ ell)
    (momentLimit := platformReferenceInverseMomentLimit C k a
      hk ha ha2 hthreshold)
    (fun ell ↦ tendsto_platformResidualRefinement_inverseMoment
      C k a hk ha ha2 hthreshold ell) (degree - 1)
  have hpowerCoefficient : Tendsto
      (fun n ↦ PowerSeries.coeff (degree - 1)
        ((PowerSeries.lagrangePhi
          (platformResidualRefinementAlpha C k n)
          (platformResidualRefinementReference C k a
            hk ha ha2 hthreshold n)) ^ degree))
      atTop
      (nhds (momentKernelCoefficient (degree : ℝ)
        (platformReferenceInverseMomentLimit C k a
          hk ha ha2 hthreshold) (degree - 1))) := by
    apply hmomentCoefficient.congr'
    exact Filter.Eventually.of_forall fun n ↦
      (coeff_lagrangePhi_pow_eq_momentKernelCoefficient
        (platformResidualRefinementAlpha C k n)
        (platformResidualRefinementReference C k a
          hk ha ha2 hthreshold n) degree (degree - 1)).symm
  have hscale :=
    tendsto_inverseMonomial_scaledPlatformResidualRefinementReference
      C k a hk ha ha2 hthreshold degree
  have hcoefficientProduct : Tendsto
      (fun n ↦ (degree : ℝ)⁻¹ *
        PowerSeries.coeff (degree - 1)
          ((PowerSeries.lagrangePhi
            (platformResidualRefinementAlpha C k n)
            (platformResidualRefinementReference C k a
              hk ha ha2 hthreshold n)) ^ degree))
      atTop
      (nhds ((degree : ℝ)⁻¹ *
        momentKernelCoefficient (degree : ℝ)
          (platformReferenceInverseMomentLimit C k a
            hk ha ha2 hthreshold) (degree - 1))) :=
    tendsto_const_nhds.mul hpowerCoefficient
  have hcombined : Tendsto
      (fun n ↦ inverseMonomial
          (fun p ↦ (degree : ℝ) *
            platformResidualRefinementAlpha C k n p)
          (platformResidualRefinementReference C k a
            hk ha ha2 hthreshold n) *
        ((degree : ℝ)⁻¹ *
          PowerSeries.coeff (degree - 1)
            ((PowerSeries.lagrangePhi
              (platformResidualRefinementAlpha C k n)
              (platformResidualRefinementReference C k a
                hk ha ha2 hthreshold n)) ^ degree)))
      atTop
      (nhds (Real.exp (-((degree : ℝ) *
          platformReferenceLogMomentLimit C k a hk ha ha2 hthreshold)) *
        ((degree : ℝ)⁻¹ *
          momentKernelCoefficient (degree : ℝ)
            (platformReferenceInverseMomentLimit C k a
              hk ha ha2 hthreshold) (degree - 1)))) :=
    hscale.mul hcoefficientProduct
  rw [platformReferenceScaledLagrangeCoefficientLimit]
  have hresult : Tendsto
      (fun n ↦ scaledLagrangeCoefficient
        (platformResidualRefinementAlpha C k n) degree
        (platformResidualRefinementReference C k a
          hk ha ha2 hthreshold n))
      atTop
      (nhds (Real.exp (-((degree : ℝ) *
          platformReferenceLogMomentLimit C k a hk ha ha2 hthreshold)) *
        ((degree : ℝ)⁻¹ *
          momentKernelCoefficient (degree : ℝ)
            (platformReferenceInverseMomentLimit C k a
              hk ha ha2 hthreshold) (degree - 1)))) := by
    apply hcombined.congr'
    filter_upwards with n
    rw [scaledLagrangeCoefficient_eq_mul_coeff_phi_pow
      (platformResidualRefinementAlpha C k n)
      (platformResidualRefinementReference C k a
        hk ha ha2 hthreshold n)
      (platformResidualRefinementReference_mem_positiveCoordinates
        C k a hk ha ha2 hthreshold n) hdegree]
  simpa only [mul_assoc] using! hresult
theorem tendsto_scaledLagrangeCoefficientDirectional_platformRefinement
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {degree : ℕ} (hdegree : 0 < degree) :
    Tendsto
      (fun n ↦ scaledLagrangeCoefficientDirectional
        (platformResidualRefinementAlpha C k n) degree
        (platformResidualRefinementReference C k a
          hk ha ha2 hthreshold n)
        (platformResidualRefinementTarget C n))
      atTop
      (nhds (platformReferenceScaledLagrangeCoefficientDirectionalLimit
        C k a hk ha ha2 hthreshold degree)) := by
  let momentSequence : ℕ → ℕ → ℝ := fun n ell ↦ ∑ p,
    platformResidualRefinementAlpha C k n p *
      (platformResidualRefinementReference C k a
        hk ha ha2 hthreshold n p)⁻¹ ^ ell
  let velocitySequence : ℕ → ℕ → ℝ := fun n ell ↦
    inverseMomentDirectional
      (platformResidualRefinementAlpha C k n)
      (platformResidualRefinementReference C k a
        hk ha ha2 hthreshold n)
      (platformResidualRefinementTarget C n) ell
  let momentLimit := platformReferenceInverseMomentLimit C k a
    hk ha ha2 hthreshold
  let velocityLimit := platformReferenceInverseMomentVelocityLimit C k a
    hk ha ha2 hthreshold
  have hmoment (ell : ℕ) : Tendsto (fun n ↦ momentSequence n ell)
      atTop (nhds (momentLimit ell)) := by
    simpa only [momentSequence, momentLimit] using!
      tendsto_platformResidualRefinement_inverseMoment
        C k a hk ha ha2 hthreshold ell
  have hvelocity (ell : ℕ) : Tendsto
      (fun n ↦ velocitySequence n ell)
      atTop (nhds (velocityLimit ell)) := by
    simpa only [velocitySequence, velocityLimit] using!
      tendsto_inverseMomentDirectional_platformResidualRefinement
        C k a hk ha ha2 hthreshold ell
  have hmomentCoefficient := tendsto_momentKernelCoefficient
    (degree : ℝ) hmoment (degree - 1)
  have hdirectionalCoefficient :=
    tendsto_momentKernelCoefficientDirectional
      (degree : ℝ) hmoment hvelocity (degree - 1)
  have hscale :=
    tendsto_inverseMonomial_scaledPlatformResidualRefinementReference
      C k a hk ha ha2 hthreshold degree
  have hscaleDirectional :=
    tendsto_inverseMonomialDirectional_scaledPlatformRefinement
      C k a hk ha ha2 hthreshold degree
  have hbaseProduct : Tendsto
      (fun n ↦ (degree : ℝ)⁻¹ *
        momentKernelCoefficient (degree : ℝ)
          (momentSequence n) (degree - 1)) atTop
      (nhds ((degree : ℝ)⁻¹ *
        momentKernelCoefficient (degree : ℝ)
          momentLimit (degree - 1))) :=
    tendsto_const_nhds.mul hmomentCoefficient
  have hdirectionalProduct : Tendsto
      (fun n ↦ (degree : ℝ)⁻¹ *
        momentKernelCoefficientDirectional (degree : ℝ)
          (momentSequence n) (velocitySequence n) (degree - 1)) atTop
      (nhds ((degree : ℝ)⁻¹ *
        momentKernelCoefficientDirectional (degree : ℝ)
          momentLimit velocityLimit (degree - 1))) :=
    tendsto_const_nhds.mul hdirectionalCoefficient
  have hformula := (hscaleDirectional.mul hbaseProduct).add
    (hscale.mul hdirectionalProduct)
  rw [platformReferenceScaledLagrangeCoefficientDirectionalLimit]
  apply hformula.congr'
  filter_upwards with n
  rw [scaledLagrangeCoefficientDirectional_eq_moment
    (platformResidualRefinementAlpha C k n) hdegree
    (platformResidualRefinementReference C k a
      hk ha ha2 hthreshold n)
    (platformResidualRefinementTarget C n)
    (platformResidualRefinementReference_mem_positiveCoordinates
      C k a hk ha ha2 hthreshold n)]
  rfl
end
end Erdos1038
end
section
open scoped BigOperators Real
open Finset Set
namespace Erdos1038
noncomputable section
theorem scaledLagrangeCoefficient_le_uniform_geometric_of_comparison
    {iota : Type*} [Fintype iota]
    (a d : iota → ℝ) (ha : ∀ i, 0 < a i)
    (hd : d ∈ positiveCoordinates iota)
    {s q : ℝ} (hs : 0 < s) (hsd : ∀ i, s < d i)
    (hq : q ∈ Ioo (0 : ℝ) 1)
    (hcomparison : inverseMonomial a d ≤
      q * (s / lagrangePhiValue a d s))
    (n : ℕ) :
    scaledLagrangeCoefficient a n d ≤
      s * (2 * q / (1 + q)) ^ n := by
  let z : ℝ := inverseMonomial a d
  let boundary : ℝ := s / lagrangePhiValue a d s
  let zLarge : ℝ := ((1 + q) / 2) * boundary
  let ratio : ℝ := 2 * q / (1 + q)
  have hz : 0 < z := by
    simpa only [z] using! inverseMonomial_pos a d
  have hphi : 0 < lagrangePhiValue a d s :=
    lagrangePhiValue_pos a d hd hsd
  have hboundary : 0 < boundary := by
    dsimp only [boundary]
    exact div_pos hs hphi
  have hzLe : z ≤ q * boundary := by
    simpa only [z, boundary] using! hcomparison
  have hqMid : q < (1 + q) / 2 := by linarith [hq.2]
  have hmidOne : (1 + q) / 2 < 1 := by linarith [hq.2]
  have hzLargePos : 0 < zLarge := by
    dsimp only [zLarge]
    exact mul_pos (div_pos (by linarith [hq.1]) (by norm_num)) hboundary
  have hzLargeLt : zLarge < boundary := by
    dsimp only [zLarge]
    exact mul_lt_of_lt_one_left hboundary hmidOne
  have hzLtLarge : z < zLarge := by
    exact hzLe.trans_lt (by
      dsimp only [zLarge]
      exact mul_lt_mul_of_pos_right hqMid hboundary)
  have hlarge : Summable (fun k : ℕ ↦
      PowerSeries.coeff k
          (PowerSeries.lagrangeInversePowerSeries a d) * zLarge ^ k) := by
    apply summable_lagrangeInversePowerSeries_of_lt
      a d ha hd hs hsd hzLargePos.le
    simpa only [boundary] using! hzLargeLt
  let total : ℝ := ∑' k : ℕ,
    PowerSeries.coeff k
        (PowerSeries.lagrangeInversePowerSeries a d) * zLarge ^ k
  have hlargeNonneg (k : ℕ) :
      0 ≤ PowerSeries.coeff k
          (PowerSeries.lagrangeInversePowerSeries a d) * zLarge ^ k :=
    mul_nonneg
      (coeff_lagrangeInversePowerSeries_nonneg a d ha hd k)
      (pow_nonneg hzLargePos.le k)
  have htotalNonneg : 0 ≤ total := by
    exact tsum_nonneg hlargeNonneg
  have htermLe (k : ℕ) :
      PowerSeries.coeff k
          (PowerSeries.lagrangeInversePowerSeries a d) * zLarge ^ k ≤
        total := by
    exact hlarge.le_tsum k (fun m _hm ↦ hlargeNonneg m)
  have htotalLe : total ≤ s := by
    have hvalue := lagrangeInverseValue_lt_comparison
      a d ha hd hs hsd hzLargePos.le
      (by simpa only [boundary] using! hzLargeLt)
    exact (by simpa only [total, lagrangeInverseValue] using! hvalue.le)
  have hqden : 1 + q ≠ 0 := by linarith [hq.1]
  have hratioNonneg : 0 ≤ ratio := by
    dsimp only [ratio]
    exact div_nonneg (mul_nonneg (by norm_num) hq.1.le) (by linarith [hq.1])
  have hzRatioNonneg : 0 ≤ z / zLarge :=
    div_nonneg hz.le hzLargePos.le
  have hzRatioLe : z / zLarge ≤ ratio := by
    apply (div_le_iff₀ hzLargePos).2
    calc
      z ≤ q * boundary := hzLe
      _ = ratio * zLarge := by
        dsimp only [ratio, zLarge]
        field_simp [hqden]
  have hscaled :
      scaledLagrangeCoefficient a n d =
        (PowerSeries.coeff n
            (PowerSeries.lagrangeInversePowerSeries a d) * zLarge ^ n) *
          (z / zLarge) ^ n := by
    rw [scaledLagrangeCoefficient_eq_inverseCoeff_mul_pow a d hd n]
    have hzFactor : zLarge * (z / zLarge) = z := by
      field_simp [hzLargePos.ne']
    change PowerSeries.coeff n
          (PowerSeries.lagrangeInversePowerSeries a d) * z ^ n = _
    calc
      PowerSeries.coeff n
            (PowerSeries.lagrangeInversePowerSeries a d) * z ^ n =
          PowerSeries.coeff n
            (PowerSeries.lagrangeInversePowerSeries a d) *
              (zLarge * (z / zLarge)) ^ n := by rw [hzFactor]
      _ = _ := by rw [mul_pow]; ring
  rw [hscaled]
  calc
    (PowerSeries.coeff n
          (PowerSeries.lagrangeInversePowerSeries a d) * zLarge ^ n) *
        (z / zLarge) ^ n ≤
      total * (z / zLarge) ^ n :=
        mul_le_mul_of_nonneg_right (htermLe n)
          (pow_nonneg hzRatioNonneg n)
    _ ≤ total * ratio ^ n :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hzRatioNonneg hzRatioLe n) htotalNonneg
    _ ≤ s * ratio ^ n :=
      mul_le_mul_of_nonneg_right htotalLe (pow_nonneg hratioNonneg n)
theorem summable_scaledLagrangeCoefficient_of_uniform_comparison
    {iota : Type*} [Fintype iota]
    (a d : iota → ℝ) (ha : ∀ i, 0 < a i)
    (hd : d ∈ positiveCoordinates iota)
    {s q : ℝ} (hs : 0 < s) (hsd : ∀ i, s < d i)
    (hq : q ∈ Ioo (0 : ℝ) 1)
    (hcomparison : inverseMonomial a d ≤
      q * (s / lagrangePhiValue a d s)) :
    Summable (fun n : ℕ ↦ scaledLagrangeCoefficient a n d) := by
  let ratio : ℝ := 2 * q / (1 + q)
  have hratioNonneg : 0 ≤ ratio := by
    dsimp only [ratio]
    exact div_nonneg (mul_nonneg (by norm_num) hq.1.le) (by linarith [hq.1])
  have hratioOne : ratio < 1 := by
    dsimp only [ratio]
    exact (div_lt_one (by linarith [hq.1] : 0 < 1 + q)).2 (by linarith [hq.2])
  have hratioNorm : ‖ratio‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hratioNonneg]
    exact hratioOne
  have hmajor : Summable (fun n : ℕ ↦ s * ratio ^ n) :=
    (summable_geometric_of_norm_lt_one hratioNorm).mul_left s
  apply hmajor.of_nonneg_of_le
  · intro n
    exact scaledLagrangeCoefficient_nonneg a d ha hd n
  · intro n
    exact scaledLagrangeCoefficient_le_uniform_geometric_of_comparison
      a d ha hd hs hsd hq hcomparison n
end
end Erdos1038
end
section
open Filter Topology
namespace Erdos1038
noncomputable section
theorem tendsto_inverseWidthSeries_of_dominated_coefficients
    (index : ℕ → Type*) [∀ n, Fintype (index n)]
    (alpha reference : ∀ n, index n → ℝ)
    (limitCoefficient majorant : ℕ → ℝ)
    (hmajorant : Summable majorant)
    (hcoefficient : ∀ j, Tendsto
      (fun n ↦ scaledLagrangeCoefficient
        (alpha n) (2 * j + 1) (reference n))
      atTop (nhds (limitCoefficient j)))
    (hdominated : ∀ᶠ n in atTop, ∀ j,
      ‖scaledLagrangeCoefficient
        (alpha n) (2 * j + 1) (reference n)‖ ≤ majorant j) :
    Tendsto
      (fun n ↦ inverseWidthSeries (alpha n) (reference n))
      atTop (nhds (2 * ∑' j, limitCoefficient j)) := by
  have htsum := tendsto_tsum_of_dominated_convergence
    hmajorant hcoefficient hdominated
  simpa only [inverseWidthSeries] using! htsum.const_mul (2 : ℝ)
theorem tendsto_inverseWidthSeriesDirectional_of_dominated_coefficients
    (index : ℕ → Type*) [∀ n, Fintype (index n)]
    (alpha reference target : ∀ n, index n → ℝ)
    (limitCoefficient majorant : ℕ → ℝ)
    (hmajorant : Summable majorant)
    (hcoefficient : ∀ j, Tendsto
      (fun n ↦ scaledLagrangeCoefficientDirectional
        (alpha n) (2 * j + 1) (reference n) (target n))
      atTop (nhds (limitCoefficient j)))
    (hdominated : ∀ᶠ n in atTop, ∀ j,
      ‖scaledLagrangeCoefficientDirectional
        (alpha n) (2 * j + 1) (reference n) (target n)‖ ≤ majorant j) :
    Tendsto
      (fun n ↦ inverseWidthSeriesDirectional
        (alpha n) (reference n) (target n))
      atTop (nhds (2 * ∑' j, limitCoefficient j)) := by
  have htsum := tendsto_tsum_of_dominated_convergence
    hmajorant hcoefficient hdominated
  simpa only [inverseWidthSeriesDirectional] using!
    htsum.const_mul (2 : ℝ)
theorem tendsto_inverseWidthSeries_of_dominated_coefficients_eq
    (index : ℕ → Type*) [∀ n, Fintype (index n)]
    (alpha reference : ∀ n, index n → ℝ)
    (limitCoefficient majorant : ℕ → ℝ)
    (hmajorant : Summable majorant)
    (hcoefficient : ∀ j, Tendsto
      (fun n ↦ scaledLagrangeCoefficient
        (alpha n) (2 * j + 1) (reference n))
      atTop (nhds (limitCoefficient j)))
    (hdominated : ∀ᶠ n in atTop, ∀ j,
      ‖scaledLagrangeCoefficient
        (alpha n) (2 * j + 1) (reference n)‖ ≤ majorant j)
    {limit : ℝ} (hlimit : 2 * ∑' j, limitCoefficient j = limit) :
    Tendsto
      (fun n ↦ inverseWidthSeries (alpha n) (reference n))
      atTop (nhds limit) := by
  rw [← hlimit]
  exact tendsto_inverseWidthSeries_of_dominated_coefficients
    index alpha reference limitCoefficient majorant
      hmajorant hcoefficient hdominated
theorem tendsto_inverseWidthSeriesDirectional_of_dominated_coefficients_eq
    (index : ℕ → Type*) [∀ n, Fintype (index n)]
    (alpha reference target : ∀ n, index n → ℝ)
    (limitCoefficient majorant : ℕ → ℝ)
    (hmajorant : Summable majorant)
    (hcoefficient : ∀ j, Tendsto
      (fun n ↦ scaledLagrangeCoefficientDirectional
        (alpha n) (2 * j + 1) (reference n) (target n))
      atTop (nhds (limitCoefficient j)))
    (hdominated : ∀ᶠ n in atTop, ∀ j,
      ‖scaledLagrangeCoefficientDirectional
        (alpha n) (2 * j + 1) (reference n) (target n)‖ ≤ majorant j)
    {limit : ℝ} (hlimit : 2 * ∑' j, limitCoefficient j = limit) :
    Tendsto
      (fun n ↦ inverseWidthSeriesDirectional
        (alpha n) (reference n) (target n))
      atTop (nhds limit) := by
  rw [← hlimit]
  exact tendsto_inverseWidthSeriesDirectional_of_dominated_coefficients
    index alpha reference target limitCoefficient majorant
      hmajorant hcoefficient hdominated
end
end Erdos1038
end
section
open Filter Set
open scoped BigOperators Topology
namespace Erdos1038
noncomputable section
variable {iota : Type*} [Fintype iota] [LinearOrder iota]
def platformReferenceComparisonRatio
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (s : ℝ) : ℝ :=
  Real.exp
    (-(platformReferenceExteriorLogPotentialLimit C k a
      hk ha ha2 hthreshold s / 2))
def platformReferenceCoefficientRatio
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (s : ℝ) : ℝ :=
  let q := platformReferenceComparisonRatio C k a
    hk ha ha2 hthreshold s
  2 * q / (1 + q)
def platformReferenceBaseCoefficientMajorant
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (s : ℝ)
    (j : ℕ) : ℝ :=
  s * platformReferenceCoefficientRatio C k a
    hk ha ha2 hthreshold s ^ (2 * j + 1)
theorem exp_neg_half_platformReferenceExteriorLogPotentialLimit_mem_Ioo
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {s : ℝ}
    (hlimit : 0 < platformReferenceExteriorLogPotentialLimit C k a
      hk ha ha2 hthreshold s) :
    platformReferenceComparisonRatio C k a
        hk ha ha2 hthreshold s ∈ Ioo (0 : ℝ) 1 := by
  unfold platformReferenceComparisonRatio
  constructor
  · exact Real.exp_pos _
  · rw [Real.exp_lt_one_iff]
    linarith
theorem eventually_platformResidualRefinement_uniformComparison
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {s : ℝ} (hs : 0 < s) (hsa : s < a)
    (hlimit : 0 < platformReferenceExteriorLogPotentialLimit C k a
      hk ha ha2 hthreshold s) :
    ∀ᶠ n in atTop,
      inverseMonomial
          (platformResidualRefinementAlpha C k n)
          (platformResidualRefinementReference C k a
            hk ha ha2 hthreshold n) ≤
        platformReferenceComparisonRatio C k a
            hk ha ha2 hthreshold s *
          (s / lagrangePhiValue
            (platformResidualRefinementAlpha C k n)
            (platformResidualRefinementReference C k a
              hk ha ha2 hthreshold n) s) := by
  filter_upwards
      [eventually_half_platformReferenceExteriorLogPotentialLimit_le
        C k a hk ha ha2 hthreshold hsa hlimit] with n hn
  apply
    inverseMonomial_le_exp_neg_mul_div_lagrangePhiValue_of_logPotential
      (platformResidualRefinementAlpha C k n)
      (platformResidualRefinementReference C k a
        hk ha ha2 hthreshold n)
      (platformResidualRefinementReference_mem_positiveCoordinates
        C k a hk ha ha2 hthreshold n)
      hs
  · intro p
    exact hsa.trans_le
      (platformResidualRefinementReference_mem_Icc
        C k a hk ha ha2 hthreshold n p).1
  · exact hn
theorem platformReferenceCoefficientRatio_mem_Ioo
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {s : ℝ}
    (hlimit : 0 < platformReferenceExteriorLogPotentialLimit C k a
      hk ha ha2 hthreshold s) :
    platformReferenceCoefficientRatio C k a
        hk ha ha2 hthreshold s ∈ Ioo (0 : ℝ) 1 := by
  let q := platformReferenceComparisonRatio C k a
    hk ha ha2 hthreshold s
  have hq : q ∈ Ioo (0 : ℝ) 1 := by
    simpa only [q] using!
      exp_neg_half_platformReferenceExteriorLogPotentialLimit_mem_Ioo
        C k a hk ha ha2 hthreshold hlimit
  change 2 * q / (1 + q) ∈ Ioo (0 : ℝ) 1
  constructor
  · exact div_pos (mul_pos (by norm_num) hq.1) (by linarith [hq.1])
  · exact (div_lt_one (by linarith [hq.1] : 0 < 1 + q)).2
      (by linarith [hq.2])
theorem summable_platformReferenceBaseCoefficientMajorant
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {s : ℝ}
    (hlimit : 0 < platformReferenceExteriorLogPotentialLimit C k a
      hk ha ha2 hthreshold s) :
    Summable (platformReferenceBaseCoefficientMajorant C k a
      hk ha ha2 hthreshold s) := by
  let ratio := platformReferenceCoefficientRatio C k a
    hk ha ha2 hthreshold s
  have hratio : ratio ∈ Ioo (0 : ℝ) 1 := by
    simpa only [ratio] using! platformReferenceCoefficientRatio_mem_Ioo
      C k a hk ha ha2 hthreshold hlimit
  have hnorm : ‖ratio‖ < (1 : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_pos hratio.1]
    exact hratio.2
  have hfull : Summable (fun n : ℕ ↦ s * ratio ^ n) :=
    (summable_geometric_of_norm_lt_one hnorm).mul_left s
  have hinjective : Function.Injective (fun j : ℕ ↦ 2 * j + 1) := by
    intro j l hjl
    apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
    exact Nat.add_right_cancel hjl
  simpa only [platformReferenceBaseCoefficientMajorant, ratio] using!
    hfull.comp_injective hinjective
theorem eventually_norm_scaledLagrangeCoefficient_platformResidualRefinement_le
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {s : ℝ} (hs : 0 < s) (hsa : s < a)
    (hlimit : 0 < platformReferenceExteriorLogPotentialLimit C k a
      hk ha ha2 hthreshold s) :
    ∀ᶠ n in atTop, ∀ j,
      ‖scaledLagrangeCoefficient
          (platformResidualRefinementAlpha C k n) (2 * j + 1)
          (platformResidualRefinementReference C k a
            hk ha ha2 hthreshold n)‖ ≤
        platformReferenceBaseCoefficientMajorant C k a
          hk ha ha2 hthreshold s j := by
  have hq :=
    exp_neg_half_platformReferenceExteriorLogPotentialLimit_mem_Ioo
      C k a hk ha ha2 hthreshold hlimit
  filter_upwards
      [eventually_platformResidualRefinement_uniformComparison
        C k a hk ha ha2 hthreshold hs hsa hlimit] with n hcomparison
  intro j
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have halpha (p : iota × Fin (n + 1)) :
      0 < platformResidualRefinementAlpha C k n p := by
    exact refinedLagrangeWeight_pos (Nat.succ_pos n)
      (residualLagrangeAlpha_pos C hk0) p
  have href := platformResidualRefinementReference_mem_positiveCoordinates
    C k a hk ha ha2 hthreshold n
  have hsd (p : iota × Fin (n + 1)) :
      s < platformResidualRefinementReference C k a
        hk ha ha2 hthreshold n p :=
    hsa.trans_le (platformResidualRefinementReference_mem_Icc
      C k a hk ha ha2 hthreshold n p).1
  rw [Real.norm_eq_abs, abs_of_nonneg
    (scaledLagrangeCoefficient_nonneg
      (platformResidualRefinementAlpha C k n)
      (platformResidualRefinementReference C k a
        hk ha ha2 hthreshold n) halpha href (2 * j + 1))]
  simpa only [platformReferenceBaseCoefficientMajorant,
    platformReferenceCoefficientRatio] using!
    scaledLagrangeCoefficient_le_uniform_geometric_of_comparison
      (platformResidualRefinementAlpha C k n)
      (platformResidualRefinementReference C k a
        hk ha ha2 hthreshold n)
      halpha href hs hsd hq hcomparison (2 * j + 1)
theorem tendsto_inverseWidthSeries_platformResidualRefinement
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {s : ℝ} (hs : 0 < s) (hsa : s < a)
    (hlimit : 0 < platformReferenceExteriorLogPotentialLimit C k a
      hk ha ha2 hthreshold s) :
    Tendsto
      (fun n ↦ inverseWidthSeries
        (platformResidualRefinementAlpha C k n)
        (platformResidualRefinementReference C k a
          hk ha ha2 hthreshold n))
      atTop
      (nhds (2 * ∑' j,
        platformReferenceScaledLagrangeCoefficientLimit C k a
          hk ha ha2 hthreshold (2 * j + 1))) := by
  apply tendsto_inverseWidthSeries_of_dominated_coefficients
    (fun n ↦ iota × Fin (n + 1))
    (fun n ↦ platformResidualRefinementAlpha C k n)
    (fun n ↦ platformResidualRefinementReference C k a
      hk ha ha2 hthreshold n)
    (fun j ↦ platformReferenceScaledLagrangeCoefficientLimit C k a
      hk ha ha2 hthreshold (2 * j + 1))
    (platformReferenceBaseCoefficientMajorant C k a
      hk ha ha2 hthreshold s)
  · exact summable_platformReferenceBaseCoefficientMajorant
      C k a hk ha ha2 hthreshold hlimit
  · intro j
    exact tendsto_scaledLagrangeCoefficient_platformResidualRefinement
      C k a hk ha ha2 hthreshold (by omega)
  · exact
      eventually_norm_scaledLagrangeCoefficient_platformResidualRefinement_le
        C k a hk ha ha2 hthreshold hs hsa hlimit
end
end Erdos1038
end
