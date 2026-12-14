import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIDispersionTypeI3Disp

/-!
# Type I Dispersion Closure at Level `X^(74/100)` (`boxRoughCount_typeI_74_of_jacobi`)

Closes the full Type I level-of-distribution bound up to `D = floor(X^(74/100))` for
`boxRoughCount X (floor ((log X)^30))` conditionally on `FixedZJacobiCancellationProp`.

Proof structure:
1. Split `oddSqfModuli D` into small moduli `d <= floor(X^(54/100))` (handled by
   `boxRoughCount_typeI_54_full`) and large moduli `floor(X^(54/100)) < d <= D`.
2. Partition the large-modulus range dyadically over `M = 2^i ∈ [X^(25/100), X^(46/100)]`
   using `boxRoughCount_dyadic_partition` and `sum_annulusBoxIntegral_eq_boxDensityUnit`.
3. On each dyadic block `M`, pass from the arithmetic sum to the Gaussian weight sum via
   `boxRoughCount_bilinear_sub_gaussPos_typeI_le`, replace `gaussPosWeight` by `dispModelE`
   via Cauchy-Schwarz and `disp_L2_sum_le`, and replace `dispModelE` by `annulusBoxIntegral`
   via `dispModelE_norm_fiber_sum_approx`.
4. Summing `O(log X)` dyadic blocks yields total error `≪ X^(3/4) / (log X)^(7/2)`, which
   is `<= boxRoughMainTerm X z₀ / (log X)^3` by `eventually_boxRoughMainTerm_ge`.
-/

open scoped BigOperators Classical
open MeasureTheory

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

/-- Fixed-`z` pointwise Jacobi cancellation hypothesis over `X^(25/100) <= M <= X^(46/100)`. -/
def FixedZJacobiCancellationProp : Prop :=
  ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
    let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
    let H := Nat.floor ((Real.log (X : ℝ)) ^ 14)
    let G₀ := Nat.floor ((Real.log (X : ℝ)) ^ 25)
    ∀ M : ℕ, (X : ℝ) ^ ((25 : ℝ) / 100) ≤ (M : ℝ) → (M : ℝ) ≤ (X : ℝ) ^ ((46 : ℝ) / 100) →
      let T_τ := Nat.floor ((Real.log (M : ℝ)) ^ 20)
      ∀ z : ℝ × ℝ, z.1 ≠ 0 ∨ z.2 ≠ 0 →
        |∑ w₁ ∈ primaryPrimitiveSet M,
          ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
            let q := (detIm w₁ w₂).natAbs
            let q_odd := q / 2 ^ (q.factorization 2)
            if q_odd.divisors.card ≤ T_τ then
              boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z * dispC8 w₁ w₂ *
              (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
              (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
                (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ))
            else 0| ≤
          (M : ℝ) ^ 2 / ((boxP1 X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 10)

section AssemblyHelpers

/-- If `w ∈ primaryPrimitiveSet M` and `z` does not satisfy `2 ∣ z.re ∧ ¬ 2 ∣ z.im`,
then `gaussPosWeight X z₀ w z = 0`. -/
private lemma gaussPosWeight_eq_zero_of_not_evenOdd {X z₀ M : ℕ} {w z : GaussianInt}
    (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀) (hw : w ∈ primaryPrimitiveSet M)
    (hnot : ¬ ((2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im)) :
    gaussPosWeight X z₀ w z = 0 := by
  have hpri : IsPrimary w := (mem_primaryPrimitiveSet_iff.mp hw).2.2.1
  unfold gaussPosWeight
  refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun b hb => ?_
  rw [ite_eq_right]
  intro heq
  have hodd_b : Odd b := (box_pair_bounds_and_odd hX hz₀ hk hb).2.2
  have hre : w.re * z.re - w.im * z.im = 2 * (k : ℤ) := by
    have h1 := congr_arg Zsqrtd.re heq
    dsimp only [Zsqrtd.re_mul] at h1
    linarith
  have him : w.re * z.im + w.im * z.re = (b : ℤ) ^ 2 := by
    have h1 := congr_arg Zsqrtd.im heq
    dsimp only [Zsqrtd.im_mul] at h1
    linarith
  have hodd_b2 : ((b : ℤ) ^ 2) % 2 = 1 := by
    rcases hodd_b with ⟨t, rfl⟩
    have hsq : ((2 * t + 1 : ℕ) : ℤ) ^ 2 = 2 * (2 * (t : ℤ) ^ 2 + 2 * (t : ℤ)) + 1 := by push_cast; ring
    omega
  have hwre : w.re % 2 = 1 := hpri.1
  have hwim : w.im % 2 = 0 := hpri.2.1
  have hzre_mod : z.re % 2 = 0 := by
    have h1 := congr_arg (· % 2) hre
    rw [Int.sub_emod, Int.mul_emod w.re, Int.mul_emod w.im, hwre, hwim] at h1
    omega
  have hzim_mod : z.im % 2 = 1 := by
    have h1 := congr_arg (· % 2) him
    rw [Int.add_emod, Int.mul_emod w.re, Int.mul_emod w.im, hwre, hwim, hodd_b2] at h1
    omega
  exact hnot ⟨Int.dvd_of_emod_eq_zero hzre_mod, fun hd => by
    have := Int.emod_eq_zero_of_dvd hd; omega⟩

/-- Elementary square-root subadditivity `sqrt(a + b) <= sqrt a + sqrt b`. -/
private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt (show 0 ≤ a + b by linarith),
    Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sqrt_nonneg (a + b)]

/-- Nonnegativity of `boxDensityUnit X z₀ H u`. -/
private lemma boxDensityUnit_nonneg (X z₀ H : ℕ) (u : ℝ × ℝ) :
    0 ≤ boxDensityUnit X z₀ H u := by
  unfold boxDensityUnit
  split_ifs
  · refine Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · exact div_nonneg (Nat.cast_nonneg _) (subSqLen_nonneg X H j)
    · exact le_rfl
  · exact le_rfl

/-- Integrability of `boxDensityUnit X z₀ H`. -/
private lemma boxDensityUnit_integrable (X z₀ H : ℕ) :
    Integrable (boxDensityUnit X z₀ H) volume := by
  have h1 := boxDensityF_integrable (X := X) (z₀ := z₀) (H := H) (w := 1) (by decide)
  have heq : boxDensityF X z₀ H 1 = boxDensityUnit X z₀ H := by
    ext u; rw [boxDensityF_eq_unit]; unfold reProdR imProdR; simp
  rwa [heq] at h1

/-- Upper bound `annulusBoxIntegral X z₀ H M d <= 2 * boxRoughMainTerm X z₀` and nonnegativity. -/
private lemma annulusBoxIntegral_bounds {X z₀ H M d : ℕ}
    (hX : 100000 ≤ X) (hH : 1 ≤ H) (hH4 : 4 * H ≤ boxP2 X - (boxP1 X - 1)) :
    0 ≤ annulusBoxIntegral X z₀ H M d ∧
      annulusBoxIntegral X z₀ H M d ≤ 2 * boxRoughMainTerm X z₀ := by
  unfold annulusBoxIntegral
  set A : Set (ℝ × ℝ) := {u : ℝ × ℝ | (M : ℝ) * (d : ℝ) ≤ u.1 ^ 2 + u.2 ^ 2 ∧
    u.1 ^ 2 + u.2 ^ 2 ≤ 2 * (M : ℝ) * (d : ℝ)}
  have hmeas_A : MeasurableSet A := by
    have hcont : Continuous (fun u : ℝ × ℝ => u.1 ^ 2 + u.2 ^ 2) :=
      (continuous_fst.pow 2).add (continuous_snd.pow 2)
    exact (isClosed_le continuous_const hcont).measurableSet.inter
      (isClosed_le hcont continuous_const).measurableSet
  have heq : (fun u : ℝ × ℝ =>
      if (M : ℝ) * (d : ℝ) ≤ u.1 ^ 2 + u.2 ^ 2 ∧ u.1 ^ 2 + u.2 ^ 2 ≤ 2 * (M : ℝ) * (d : ℝ) then
        boxDensityUnit X z₀ H u else 0) = A.indicator (boxDensityUnit X z₀ H) := by
    ext u
    by_cases h : (M : ℝ) * (d : ℝ) ≤ u.1 ^ 2 + u.2 ^ 2 ∧ u.1 ^ 2 + u.2 ^ 2 ≤ 2 * (M : ℝ) * (d : ℝ)
    · rw [ite_eq_left h, Set.indicator_of_mem (show u ∈ A from h)]
    · rw [ite_eq_right h, Set.indicator_of_notMem (show u ∉ A from h)]
  have hint_u := boxDensityUnit_integrable X z₀ H
  have hint_A : Integrable (A.indicator (boxDensityUnit X z₀ H)) volume := hint_u.indicator hmeas_A
  rw [heq]
  constructor
  · exact integral_nonneg fun u => by
      change 0 ≤ A.indicator (boxDensityUnit X z₀ H) u
      by_cases h : u ∈ A
      · rw [Set.indicator_of_mem h]; exact boxDensityUnit_nonneg X z₀ H u
      · rw [Set.indicator_of_notMem h]
  · have hmono : (∫ u : ℝ × ℝ, A.indicator (boxDensityUnit X z₀ H) u) ≤
        ∫ u : ℝ × ℝ, boxDensityUnit X z₀ H u :=
      integral_mono hint_A hint_u fun u => by
        by_cases h : u ∈ A
        · rw [Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h]; exact boxDensityUnit_nonneg X z₀ H u
    rw [integral_boxDensityUnit_eq hX hH hH4] at hmono
    unfold boxRoughMainTerm
    have hR_nn : (0 : ℝ) ≤ ((boxRoughs X z₀).card : ℝ) := Nat.cast_nonneg _
    nlinarith only [hmono, hR_nn]

/-- Vanishing of `annulusBoxIntegral X z₀ H M d` whenever `X / M < d` (since `M * d > X`). -/
private lemma annulusBoxIntegral_eq_zero_of_gt_div {X z₀ H M d : ℕ}
    (hX : 100000 ≤ X) (_hH : 1 ≤ H) (hM : 1 ≤ M) (hd : X / M < d) :
    annulusBoxIntegral X z₀ H M d = 0 := by
  unfold annulusBoxIntegral
  have hzero : ∀ u : ℝ × ℝ,
      (if (M : ℝ) * (d : ℝ) ≤ u.1 ^ 2 + u.2 ^ 2 ∧ u.1 ^ 2 + u.2 ^ 2 ≤ 2 * (M : ℝ) * (d : ℝ) then
        boxDensityUnit X z₀ H u else 0) = 0 := by
    intro u
    by_cases hsupp : boxDensityUnit X z₀ H u = 0
    · split_ifs <;> simp [hsupp]
    · rw [ite_eq_right]
      rintro ⟨hlo_u, _⟩
      -- Show `u.1^2 + u.2^2 <= (2 * boxK X)^2 + (boxP2 X)^4 <= X < M * d`
      have hu_le : u.1 ^ 2 + u.2 ^ 2 ≤ (2 * (boxK X : ℝ)) ^ 2 + (boxP2 X : ℝ) ^ 4 := by
        unfold boxDensityUnit at hsupp
        by_cases hre : (2 : ℝ) ≤ u.1 ∧ u.1 ≤ 2 * (boxK X : ℝ)
        · rw [ite_eq_left hre] at hsupp
          have hex : ∃ j ∈ Finset.range H,
              (subLeft X H j : ℝ) ^ 2 < u.2 ∧ u.2 ≤ (subRight X H j : ℝ) ^ 2 := by
            by_contra hall; push Not at hall
            apply hsupp; exact Finset.sum_eq_zero fun j hj => by
              rw [ite_eq_right]; intro h; exact absurd h.2 (not_le.mpr (hall j hj h.1))
          rcases hex with ⟨j, hj, hlo_j, hhi_j⟩
          have hj_lt : j < H := Finset.mem_range.mp hj
          have hR_le : (subRight X H j : ℝ) ≤ (boxP2 X : ℝ) := by
            unfold subRight
            have hstep : (j + 1) * (boxP2 X - (boxP1 X - 1)) / H ≤ boxP2 X - (boxP1 X - 1) :=
              Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (by omega : j + 1 ≤ H))
            have hP1 : boxP1 X - 1 ≤ boxP2 X := by have := box_params_ge hX; omega
            exact_mod_cast (by omega : boxP1 X - 1 + (j + 1) * (boxP2 X - (boxP1 X - 1)) / H ≤ boxP2 X)
          have hu1_sq : u.1 ^ 2 ≤ (2 * (boxK X : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) hre.2 2
          have hu2_nn : 0 ≤ u.2 := le_trans (sq_nonneg _) hlo_j.le
          have hu2_hi : u.2 ≤ (boxP2 X : ℝ) ^ 2 :=
            hhi_j.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 2)
          have hu2_sq : u.2 ^ 2 ≤ (boxP2 X : ℝ) ^ 4 := by
            have := pow_le_pow_left₀ hu2_nn hu2_hi 2
            linarith only [this, show ((boxP2 X : ℝ) ^ 2) ^ 2 = (boxP2 X : ℝ) ^ 4 by ring]
          linarith only [hu1_sq, hu2_sq]
        · rw [ite_eq_right hre] at hsupp; exact absurd rfl hsupp
      have hbox_le_X : (2 * (boxK X : ℝ)) ^ 2 + (boxP2 X : ℝ) ^ 4 ≤ (X : ℝ) := by
        have hK_le : (2 * (boxK X : ℝ)) ^ 2 ≤ (X : ℝ) / 4 := by
          have h1 : 2 * boxK X ≤ Nat.sqrt X / 2 := by unfold boxK; omega
          have h2 : (2 * (boxK X : ℝ)) ≤ Real.sqrt (X : ℝ) / 2 := by
            have h3 : 2 * (boxK X : ℝ) ≤ (Nat.sqrt X : ℝ) / 2 := by
              have : 2 * (2 * boxK X) ≤ Nat.sqrt X := by omega
              have hR : (2 : ℝ) * (2 * (boxK X : ℝ)) ≤ (Nat.sqrt X : ℝ) := by exact_mod_cast this
              linarith only [hR]
            have hsq : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
              rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
              exact_mod_cast (show (Nat.sqrt X) ^ 2 ≤ X by rw [sq]; exact Nat.sqrt_le X)
            linarith only [h3, hsq]
          have hsq := pow_le_pow_left₀ (by positivity) h2 2
          have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
          have h4 : (Real.sqrt (X : ℝ) / 2) ^ 2 = (X : ℝ) / 4 := by
            rw [div_pow, Real.sq_sqrt hXnn]; norm_num
          linarith only [hsq, h4]
        have hP2_le : (boxP2 X : ℝ) ^ 4 ≤ (X : ℝ) / 16 := by
          have h1 : (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / 2 := by
            unfold boxP2
            have h2 : (2 : ℝ) * ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 2 : ℕ) : ℝ) ≤
                (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) := by
              exact_mod_cast Nat.mul_div_le (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))) 2
            have h3 : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
              Nat.floor_le (by positivity)
            linarith only [h2, h3]
          have h4 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 4
          have hX4 : ((X : ℝ) ^ ((1 : ℝ) / 4) / 2) ^ 4 = (X : ℝ) / 16 := by
            rw [div_pow, ← Real.rpow_natCast _ 4, ← Real.rpow_mul (Nat.cast_nonneg X)]; norm_num
          linarith only [h4, hX4]
        have hX_nn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
        linarith only [hK_le, hP2_le, hX_nn]
      have hX_lt_Md : (X : ℝ) < (M : ℝ) * (d : ℝ) := by
        have h1 : X < M * d := by
          have h2 : X < M * (X / M + 1) := by
            have := Nat.div_add_mod X M
            have := Nat.mod_lt X hM
            nlinarith
          exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left M (by omega : X / M + 1 ≤ d))
        exact_mod_cast h1
      linarith only [hlo_u, hu_le, hbox_le_X, hX_lt_Md]
  simp_rw [hzero, integral_zero]

/-- Cardinality of the even-odd `zBox X M` slice supported on `S ⊆ {d ∈ oddSqfModuli D | d <= X / M}`. -/
private lemma card_zBox_evenOdd_subset_le {X M D : ℕ} {S : Finset ℕ}
    (hM : 1 ≤ M) (hM_le_X : M ≤ X) (hD : 1 ≤ D) (hD_le_X : D ≤ X)
    (hS : ∀ d ∈ S, d ∈ oddSqfModuli D ∧ d ≤ X / M) :
    (((zBox X M).filter (fun z => z.norm.natAbs ∈ S ∧ (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im)).card : ℝ) ≤
      2 * ((min D (X / M) : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) := by
  set Z := (zBox X M).filter (fun z => z.norm.natAbs ∈ S ∧ (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im)
  have hpart : Z.card = ∑ d ∈ S, (Z.filter (fun z => z.norm.natAbs = d)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun z : GaussianInt => z.norm.natAbs) (t := S)]
    intro z hz; exact (Finset.mem_filter.mp hz).2.1
  have hfib : ∀ d ∈ S, (Z.filter (fun z => z.norm.natAbs = d)).card = 2 * rho d := by
    intro d hd
    have hset : Z.filter (fun z => z.norm.natAbs = d) =
        (zBox X M).filter (fun z => z.norm.natAbs = d ∧ (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im) := by
      ext z; simp only [Z, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hzB, _, hre, him⟩, hzd⟩; exact ⟨hzB, hzd, hre, him⟩
      · rintro ⟨hzB, hzd, hre, him⟩; exact ⟨⟨hzB, hzd ▸ hd, hre, him⟩, hzd⟩
    rw [hset]
    have hd' := hS d hd
    have hmod := mem_oddSqfModuli_iff3.mp hd'.1
    exact card_zBox_norm_evenOdd_eq_two_mul_rho hmod.1 hd'.2 hmod.2.2.1 hmod.2.2.2
  have hcard_eq : (Z.card : ℝ) = 2 * ∑ d ∈ S, (rho d : ℝ) := by
    rw [hpart, Finset.sum_congr rfl hfib, ← Finset.mul_sum]; push_cast; rfl
  set K : ℕ := min D (X / M)
  have hXM_ge1 : 1 ≤ X / M := (Nat.le_div_iff_mul_le hM).mpr (by omega)
  have hK1 : 1 ≤ K := le_min hD hXM_ge1
  have hK_le_X : K ≤ X := (min_le_left D (X / M)).trans hD_le_X
  have hsub : S ⊆ oddSqfModuli K := fun d hd => by
    have hd' := hS d hd
    have hmod := mem_oddSqfModuli_iff3.mp hd'.1
    exact mem_oddSqfModuli_iff3.mpr ⟨hmod.1, le_min hmod.2.1 hd'.2, hmod.2.2.1, hmod.2.2.2⟩
  have hsum_le : (∑ d ∈ S, (rho d : ℝ)) ≤ (K : ℝ) * (Real.log (X : ℝ) + 1) := by
    calc ∑ d ∈ S, (rho d : ℝ)
        ≤ ∑ d ∈ oddSqfModuli K, (rho d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
      _ ≤ (K : ℝ) * (Real.log (K : ℝ) + 1) := sum_rho_oddSqf_le hK1
      _ ≤ (K : ℝ) * (Real.log (X : ℝ) + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
          have hKleX : (K : ℝ) ≤ (X : ℝ) := by exact_mod_cast hK_le_X
          linarith [Real.log_le_log hKpos hKleX]
  rw [hcard_eq]
  have hK_eq : (K : ℝ) = ((min D (X / M) : ℕ) : ℝ) := rfl
  rw [hK_eq] at hsum_le
  linarith only [hsum_le]

/-- Single-dyadic-block algebraic dispersion bound combining bilinear reduction, Cauchy-Schwarz
against `dispModelE`, and the norm-fiber approximation `dispModelE_norm_fiber_sum_approx`. -/
private lemma dyadic_block_abs_sum_le
    {X z₀ H G₀ M D D₀ : ℕ} {Cd A_diag A_off : ℝ}
    (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀) (hH : 1 ≤ H) (hH4 : 4 * H ≤ boxP2 X - (boxP1 X - 1))
    (hM : 1 ≤ M) (hM_le_X : M ≤ X) (hG₀ : 1 ≤ G₀) (hD1 : 1 ≤ D) (hD_le_X : D ≤ X)
    (hCd_pos : 0 < Cd)
    (hdiv : ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ Cd * (n : ℝ) ^ ((1 : ℝ) / 20))
    (hAd_nn : 0 ≤ A_diag) (hAo_nn : 0 ≤ A_off)
    (hL2 : (∑ z ∈ zBox X M,
      ((∑ w ∈ primaryPrimitiveSet M, gaussPosWeight X z₀ w z) -
        dispModelE X z₀ H M G₀ z) ^ 2) ≤ A_diag + A_off)
    (β : ℕ → ℝ) (hβ : ∀ r, |β r| ≤ 1)
    (hβ_supp : ∀ r, r ∉ (oddSqfModuli D).filter (fun d => D₀ < d) → β r = 0) :
    let S := (oddSqfModuli D).filter (fun d => D₀ < d)
    |∑ d ∈ S, β d *
        ((∑ m ∈ Finset.Icc M (2 * M),
            if 2 ≤ m * d ∧ m * d ≤ X then (boxRoughCount X z₀ (m * d) : ℝ) else 0) -
          ((rho d : ℝ) / (2 * (d : ℝ))) * annulusBoxIntegral X z₀ H M d)| ≤
      (8 * Cd * (36 * (boxK X : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 2) + 9 * ((2 * M : ℕ) : ℝ)) *
          (boxP2 X : ℝ) / ((z₀ : ℝ) ^ ((9 : ℝ) / 20)) +
        16 * Cd * ((boxK X : ℝ) + (M : ℝ)) * (Real.log ((2 * M : ℕ) : ℝ) + 1) *
          (boxP2 X : ℝ) / ((z₀ : ℝ) ^ ((9 : ℝ) / 20))) +
      (Real.sqrt (2 * (D : ℝ) * (Real.log (X : ℝ) + 1)) * Real.sqrt A_diag +
        Real.sqrt (2 * ((X : ℝ) / (M : ℝ)) * (Real.log (X : ℝ) + 1)) * Real.sqrt A_off) +
      (2 * (320 * (M : ℝ) / ((boxP1 X : ℝ) * (G₀ : ℝ)) +
            400000 * (H : ℝ) * ((G₀ : ℝ) ^ 2 * (Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1) *
              Real.sqrt (2 * (M : ℝ)) + (G₀ : ℝ) ^ 5) / (boxP1 X : ℝ)) *
          (((X : ℝ) / (M : ℝ)) * (Real.log (X : ℝ) + 1)) +
        (8 / Real.sqrt (G₀ : ℝ)) * (Real.log (X : ℝ) + 1) ^ 2 * boxRoughMainTerm X z₀) := by
  dsimp only
  set S := (oddSqfModuli D).filter (fun d => D₀ < d)
  set S_M := S.filter (fun d => d ≤ X / M)
  -- Step 1: Identify arithmetic sum over `S` with the bilinear sum over `m ∈ Icc M (2M)`, `r ∈ Icc 1 (X / M)`
  have hArith_eq :
      (∑ d ∈ S, β d *
        ∑ m ∈ Finset.Icc M (2 * M),
          if 2 ≤ m * d ∧ m * d ≤ X then (boxRoughCount X z₀ (m * d) : ℝ) else 0) =
      ∑ m ∈ Finset.Icc M (2 * M), ∑ r ∈ Finset.Icc 1 (X / M),
        if 2 ≤ m * r ∧ m * r ≤ X then β r * (boxRoughCount X z₀ (m * r) : ℝ) else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : M ≤ m := (Finset.mem_Icc.mp hm).1
    have h1 : (∑ d ∈ S, β d *
        if 2 ≤ m * d ∧ m * d ≤ X then (boxRoughCount X z₀ (m * d) : ℝ) else 0) =
        ∑ d ∈ S_M, if 2 ≤ m * d ∧ m * d ≤ X then β d * (boxRoughCount X z₀ (m * d) : ℝ) else 0 := by
      have hmul : ∀ d ∈ S,
          (β d * if 2 ≤ m * d ∧ m * d ≤ X then (boxRoughCount X z₀ (m * d) : ℝ) else 0) =
          if 2 ≤ m * d ∧ m * d ≤ X then β d * (boxRoughCount X z₀ (m * d) : ℝ) else 0 :=
        fun d _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl hmul]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ S) fun d hdS hnot => ?_
      have hd_gt : X / M < d := by
        by_contra hle; push Not at hle; exact hnot (Finset.mem_filter.mpr ⟨hdS, hle⟩)
      have hmd_gt : X < m * d := by
        have hlt : X < M * (X / M + 1) := by
          have := Nat.div_add_mod X M; have := Nat.mod_lt X hM; nlinarith
        exact lt_of_lt_of_le hlt (Nat.mul_le_mul hm1 (by omega : X / M + 1 ≤ d))
      exact ite_eq_right fun h => by omega
    rw [h1]
    have hsub_Icc : S_M ⊆ Finset.Icc 1 (X / M) := fun r hr => by
      rcases Finset.mem_filter.mp hr with ⟨hrS, hrle⟩
      have hmod := mem_oddSqfModuli_iff3.mp (Finset.mem_filter.mp hrS).1
      exact Finset.mem_Icc.mpr ⟨hmod.1, hrle⟩
    refine Finset.sum_subset hsub_Icc fun r hrI hnot => ?_
    have hr_notS : r ∉ S := fun hrS => hnot (Finset.mem_filter.mpr ⟨hrS, (Finset.mem_Icc.mp hrI).2⟩)
    rw [hβ_supp r hr_notS]; split_ifs <;> ring
  -- Step 2: Restrict main-term sum over `S` to `S_M` (terms with `d > X / M` vanish)
  have hMain_eq :
      (∑ d ∈ S, β d * (((rho d : ℝ) / (2 * (d : ℝ))) * annulusBoxIntegral X z₀ H M d)) =
      ∑ d ∈ S_M, β d * (((rho d : ℝ) / (2 * (d : ℝ))) * annulusBoxIntegral X z₀ H M d) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ S) fun d hdS hnot => ?_
    have hd_gt : X / M < d := by
      by_contra hle; push Not at hle; exact hnot (Finset.mem_filter.mpr ⟨hdS, hle⟩)
    rw [annulusBoxIntegral_eq_zero_of_gt_div hX hH hM hd_gt, mul_zero, mul_zero]
  -- Step 3: Bilinear-to-Gaussian error
  set S_G : ℝ := ∑ z ∈ zBox X M, β z.norm.natAbs * ∑ w ∈ primaryPrimitiveSet M, gaussPosWeight X z₀ w z
  set S_E : ℝ := ∑ d ∈ S_M, β d * ∑ z ∈ (zBox X M).filter (fun z => z.norm.natAbs = d), dispModelE X z₀ H M G₀ z
  set S_A : ℝ := ∑ d ∈ S, β d *
    ∑ m ∈ Finset.Icc M (2 * M),
      if 2 ≤ m * d ∧ m * d ≤ X then (boxRoughCount X z₀ (m * d) : ℝ) else 0
  set S_M_main : ℝ := ∑ d ∈ S_M, β d * (((rho d : ℝ) / (2 * (d : ℝ))) * annulusBoxIntegral X z₀ H M d)
  have hStep1 : |S_A - S_G| ≤
      8 * Cd * (36 * (boxK X : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 2) + 9 * ((2 * M : ℕ) : ℝ)) *
        (boxP2 X : ℝ) / ((z₀ : ℝ) ^ ((9 : ℝ) / 20)) +
      16 * Cd * ((boxK X : ℝ) + (M : ℝ)) * (Real.log ((2 * M : ℕ) : ℝ) + 1) *
        (boxP2 X : ℝ) / ((z₀ : ℝ) ^ ((9 : ℝ) / 20)) := by
    rw [show S_A = _ from hArith_eq]
    exact boxRoughCount_bilinear_sub_gaussPos_typeI_le hX hz₀ hM hCd_pos hdiv β hβ
      (fun r hr => hβ_supp r fun hmem => hr (Finset.mem_filter.mp hmem).1)
  -- Step 4: Cauchy-Schwarz on `|S_G - S_E|` over `Z_M`
  set Z_M := (zBox X M).filter (fun z => z.norm.natAbs ∈ S_M ∧ (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im)
  have hSG_eq : S_G = ∑ z ∈ Z_M, β z.norm.natAbs * ∑ w ∈ primaryPrimitiveSet M, gaussPosWeight X z₀ w z := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ (zBox X M)) fun z hzB hnot => ?_
    by_cases hmem : z.norm.natAbs ∈ S_M
    · have hnp : ¬ ((2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im) := fun h =>
        hnot (Finset.mem_filter.mpr ⟨hzB, hmem, h.1, h.2⟩)
      have h0 : (∑ w ∈ primaryPrimitiveSet M, gaussPosWeight X z₀ w z) = 0 :=
        Finset.sum_eq_zero fun w hw => gaussPosWeight_eq_zero_of_not_evenOdd hX hz₀ hw hnp
      rw [h0, mul_zero]
    · have hle : z.norm.natAbs ≤ X / M := by
        have hz' := mem_zBox_iff.mp hzB
        have hnn : 0 ≤ z.norm := by omega
        exact_mod_cast (Int.natAbs_of_nonneg hnn ▸ hz'.2)
      have hnotS : z.norm.natAbs ∉ S := fun hS => hmem (Finset.mem_filter.mpr ⟨hS, hle⟩)
      rw [hβ_supp _ hnotS, zero_mul]
  have hSE_eq : S_E = ∑ z ∈ Z_M, β z.norm.natAbs * dispModelE X z₀ H M G₀ z := by
    dsimp only [S_E]
    have h1 : ∀ d ∈ S_M,
        (β d * ∑ z ∈ (zBox X M).filter (fun z => z.norm.natAbs = d), dispModelE X z₀ H M G₀ z) =
        ∑ z ∈ Z_M.filter (fun z => z.norm.natAbs = d), β z.norm.natAbs * dispModelE X z₀ H M G₀ z := by
      intro d hd
      rw [Finset.mul_sum]
      have hsub : Z_M.filter (fun z => z.norm.natAbs = d) ⊆ (zBox X M).filter (fun z => z.norm.natAbs = d) :=
        fun z hz => by
          rcases Finset.mem_filter.mp hz with ⟨hzZ, hzd⟩
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzZ).1, hzd⟩
      symm
      rw [Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2]]
      refine Finset.sum_subset hsub fun z hz hnot => ?_
      rcases Finset.mem_filter.mp hz with ⟨hzB, hzd⟩
      have hnp : ¬ ((2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im) := fun h =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hzB, hzd ▸ hd, h.1, h.2⟩, hzd⟩)
      have hE0 : dispModelE X z₀ H M G₀ z = 0 := by unfold dispModelE; exact ite_eq_right hnp
      rw [hE0, mul_zero]
    rw [Finset.sum_congr rfl h1]
    exact Finset.sum_fiberwise_of_maps_to (fun z hz => (Finset.mem_filter.mp hz).2.1) _
  have hStep2 : |S_G - S_E| ≤
      Real.sqrt (2 * (D : ℝ) * (Real.log (X : ℝ) + 1)) * Real.sqrt A_diag +
      Real.sqrt (2 * ((X : ℝ) / (M : ℝ)) * (Real.log (X : ℝ) + 1)) * Real.sqrt A_off := by
    rw [hSG_eq, hSE_eq, ← Finset.sum_sub_distrib]
    have hcs_sq : (∑ z ∈ Z_M, |β z.norm.natAbs * ((∑ w ∈ primaryPrimitiveSet M, gaussPosWeight X z₀ w z) -
          dispModelE X z₀ H M G₀ z)|) ^ 2 ≤
        (Z_M.card : ℝ) * (A_diag + A_off) := by
      have h1 : (∑ z ∈ Z_M, |β z.norm.natAbs * ((∑ w ∈ primaryPrimitiveSet M, gaussPosWeight X z₀ w z) -
            dispModelE X z₀ H M G₀ z)|) ≤
          ∑ z ∈ Z_M, (1 : ℝ) * |((∑ w ∈ primaryPrimitiveSet M, gaussPosWeight X z₀ w z) -
            dispModelE X z₀ H M G₀ z)| :=
        Finset.sum_le_sum fun z _ => by
          rw [abs_mul, one_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (hβ _)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Z_M (fun _ => (1 : ℝ))
        (fun z => |(∑ w ∈ primaryPrimitiveSet M, gaussPosWeight X z₀ w z) - dispModelE X z₀ H M G₀ z|)
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
      have hsub_L2 : (∑ z ∈ Z_M, ((∑ w ∈ primaryPrimitiveSet M, gaussPosWeight X z₀ w z) -
            dispModelE X z₀ H M G₀ z) ^ 2) ≤ A_diag + A_off :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ (zBox X M))
          fun _ _ _ => sq_nonneg _).trans hL2
      exact (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) h1 2).trans
        (hcs.trans (mul_le_mul_of_nonneg_left hsub_L2 (Nat.cast_nonneg _)))
    have hdiff_abs : |∑ z ∈ Z_M, (β z.norm.natAbs * ∑ w ∈ primaryPrimitiveSet M, gaussPosWeight X z₀ w z -
          β z.norm.natAbs * dispModelE X z₀ H M G₀ z)| ≤
        Real.sqrt (Z_M.card : ℝ) * Real.sqrt (A_diag + A_off) := by
      have htri : |∑ z ∈ Z_M, (β z.norm.natAbs * ∑ w ∈ primaryPrimitiveSet M, gaussPosWeight X z₀ w z -
            β z.norm.natAbs * dispModelE X z₀ H M G₀ z)| ≤
          ∑ z ∈ Z_M, |β z.norm.natAbs * ((∑ w ∈ primaryPrimitiveSet M, gaussPosWeight X z₀ w z) -
            dispModelE X z₀ H M G₀ z)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => by rw [← mul_sub])
      have hsq : ∑ z ∈ Z_M, |β z.norm.natAbs * ((∑ w ∈ primaryPrimitiveSet M, gaussPosWeight X z₀ w z) -
            dispModelE X z₀ H M G₀ z)| ≤ Real.sqrt ((Z_M.card : ℝ) * (A_diag + A_off)) :=
        Real.le_sqrt_of_sq_le hcs_sq
      rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hsq
      exact htri.trans hsq
    have hcard_bd := card_zBox_evenOdd_subset_le (S := S_M) hM hM_le_X hD1 hD_le_X (fun d hd => by
      rcases Finset.mem_filter.mp hd with ⟨hdS, hdle⟩
      exact ⟨(Finset.mem_filter.mp hdS).1, hdle⟩)
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) + 1 := by
      have h1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
      linarith [Real.log_nonneg h1]
    have hcard_D : (Z_M.card : ℝ) ≤ 2 * (D : ℝ) * (Real.log (X : ℝ) + 1) := by
      have hmin : ((min D (X / M) : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.min_le_left D (X / M)
      exact hcard_bd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmin (by norm_num)) hlogX_nn)
    have hcard_XM : (Z_M.card : ℝ) ≤ 2 * ((X : ℝ) / (M : ℝ)) * (Real.log (X : ℝ) + 1) := by
      have hmin : ((min D (X / M) : ℕ) : ℝ) ≤ ((X / M : ℕ) : ℝ) := by exact_mod_cast Nat.min_le_right D (X / M)
      have hdiv_le : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hM)]; exact_mod_cast Nat.div_mul_le_self X M
      exact hcard_bd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hmin.trans hdiv_le) (by norm_num)) hlogX_nn)
    calc _ ≤ Real.sqrt (Z_M.card : ℝ) * Real.sqrt (A_diag + A_off) := hdiff_abs
      _ ≤ Real.sqrt (Z_M.card : ℝ) * (Real.sqrt A_diag + Real.sqrt A_off) :=
          mul_le_mul_of_nonneg_left (sqrt_add_le_sqrt_add_sqrt hAd_nn hAo_nn) (Real.sqrt_nonneg _)
      _ = Real.sqrt (Z_M.card : ℝ) * Real.sqrt A_diag + Real.sqrt (Z_M.card : ℝ) * Real.sqrt A_off := by ring
      _ ≤ Real.sqrt (2 * (D : ℝ) * (Real.log (X : ℝ) + 1)) * Real.sqrt A_diag +
            Real.sqrt (2 * ((X : ℝ) / (M : ℝ)) * (Real.log (X : ℝ) + 1)) * Real.sqrt A_off := by
          exact add_le_add (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcard_D) (Real.sqrt_nonneg _))
            (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcard_XM) (Real.sqrt_nonneg _))
  -- Step 5: Norm-fiber approximation error `|S_E - S_M_main|`
  have hStep3 : |S_E - S_M_main| ≤
      2 * (320 * (M : ℝ) / ((boxP1 X : ℝ) * (G₀ : ℝ)) +
            400000 * (H : ℝ) * ((G₀ : ℝ) ^ 2 * (Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1) *
              Real.sqrt (2 * (M : ℝ)) + (G₀ : ℝ) ^ 5) / (boxP1 X : ℝ)) *
          (((X : ℝ) / (M : ℝ)) * (Real.log (X : ℝ) + 1)) +
        (8 / Real.sqrt (G₀ : ℝ)) * (Real.log (X : ℝ) + 1) ^ 2 * boxRoughMainTerm X z₀ := by
    dsimp only [S_E, S_M_main]
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ d ∈ S_M,
        |β d * (∑ z ∈ (zBox X M).filter (fun z => z.norm.natAbs = d), dispModelE X z₀ H M G₀ z) -
          β d * (((rho d : ℝ) / (2 * (d : ℝ))) * annulusBoxIntegral X z₀ H M d)| ≤
        2 * (rho d : ℝ) * dispFiberPointwiseErr X z₀ H M G₀ d := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdS, hdle⟩
      have hmod := mem_oddSqfModuli_iff3.mp (Finset.mem_filter.mp hdS).1
      rw [← mul_sub, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hβ d)).trans
        (dispModelE_norm_fiber_sum_approx hX hH hH4 hM hG₀ hmod.1 hdle hmod.2.2.1 hmod.2.2.2)
    have htri : |∑ d ∈ S_M, (β d * (∑ z ∈ (zBox X M).filter (fun z => z.norm.natAbs = d), dispModelE X z₀ H M G₀ z) -
          β d * (((rho d : ℝ) / (2 * (d : ℝ))) * annulusBoxIntegral X z₀ H M d))| ≤
        ∑ d ∈ S_M, 2 * (rho d : ℝ) * dispFiberPointwiseErr X z₀ H M G₀ d :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt)
    set C_fib : ℝ := 320 * (M : ℝ) / ((boxP1 X : ℝ) * (G₀ : ℝ)) +
      400000 * (H : ℝ) * ((G₀ : ℝ) ^ 2 * (Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1) *
        Real.sqrt (2 * (M : ℝ)) + (G₀ : ℝ) ^ 5) / (boxP1 X : ℝ)
    have hCfib_nn : 0 ≤ C_fib := by
      have h1 : (1 : ℝ) ≤ ((G₀ ^ 2 : ℕ) : ℝ) := by
        have : 1 ≤ G₀ ^ 2 := by nlinarith
        exact_mod_cast this
      have hlog : 0 ≤ Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1 := by linarith [Real.log_nonneg h1]
      dsimp only [C_fib]; positivity
    have hsplit : (∑ d ∈ S_M, 2 * (rho d : ℝ) * dispFiberPointwiseErr X z₀ H M G₀ d) ≤
        2 * C_fib * (∑ d ∈ S_M, (rho d : ℝ)) +
        (8 / Real.sqrt (G₀ : ℝ)) * boxRoughMainTerm X z₀ * (∑ d ∈ S_M, (rho d : ℝ) / (d : ℝ)) := by
      have hterm : ∀ d ∈ S_M,
          2 * (rho d : ℝ) * dispFiberPointwiseErr X z₀ H M G₀ d ≤
          2 * C_fib * (rho d : ℝ) +
          (8 / Real.sqrt (G₀ : ℝ)) * boxRoughMainTerm X z₀ * ((rho d : ℝ) / (d : ℝ)) := by
        intro d _
        have hann := (annulusBoxIntegral_bounds (z₀ := z₀) (M := M) (d := d) hX hH hH4).2
        unfold dispFiberPointwiseErr
        have h1 : 2 * (rho d : ℝ) * (320 * (M : ℝ) / ((boxP1 X : ℝ) * (G₀ : ℝ)) +
            (2 / Real.sqrt (G₀ : ℝ)) * (annulusBoxIntegral X z₀ H M d / (d : ℝ)) +
            400000 * (H : ℝ) * ((G₀ : ℝ) ^ 2 * (Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1) *
              Real.sqrt (2 * (M : ℝ)) + (G₀ : ℝ) ^ 5) / (boxP1 X : ℝ)) =
            2 * C_fib * (rho d : ℝ) +
            (4 / Real.sqrt (G₀ : ℝ)) * ((rho d : ℝ) / (d : ℝ)) * annulusBoxIntegral X z₀ H M d := by
          dsimp only [C_fib]; ring
        rw [h1]
        have h2 : (4 / Real.sqrt (G₀ : ℝ)) * ((rho d : ℝ) / (d : ℝ)) * annulusBoxIntegral X z₀ H M d ≤
            (4 / Real.sqrt (G₀ : ℝ)) * ((rho d : ℝ) / (d : ℝ)) * (2 * boxRoughMainTerm X z₀) :=
          mul_le_mul_of_nonneg_left hann (by positivity)
        linarith only [h2,
          show (4 / Real.sqrt (G₀ : ℝ)) * ((rho d : ℝ) / (d : ℝ)) * (2 * boxRoughMainTerm X z₀) =
            (8 / Real.sqrt (G₀ : ℝ)) * boxRoughMainTerm X z₀ * ((rho d : ℝ) / (d : ℝ)) by ring]
      calc _ ≤ ∑ d ∈ S_M, (2 * C_fib * (rho d : ℝ) +
              (8 / Real.sqrt (G₀ : ℝ)) * boxRoughMainTerm X z₀ * ((rho d : ℝ) / (d : ℝ))) :=
            Finset.sum_le_sum hterm
        _ = 2 * C_fib * (∑ d ∈ S_M, (rho d : ℝ)) +
              (8 / Real.sqrt (G₀ : ℝ)) * boxRoughMainTerm X z₀ * (∑ d ∈ S_M, (rho d : ℝ) / (d : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hXM1 : 1 ≤ X / M := (Nat.le_div_iff_mul_le hM).mpr (by omega)
    have hXM_le_X : X / M ≤ X := Nat.div_le_self X M
    have hSM_sub_XM : S_M ⊆ oddSqfModuli (X / M) := fun d hd => by
      rcases Finset.mem_filter.mp hd with ⟨hdS, hdle⟩
      have hmod := mem_oddSqfModuli_iff3.mp (Finset.mem_filter.mp hdS).1
      exact mem_oddSqfModuli_iff3.mpr ⟨hmod.1, hdle, hmod.2.2.1, hmod.2.2.2⟩
    have hsum_rho : (∑ d ∈ S_M, (rho d : ℝ)) ≤ ((X : ℝ) / (M : ℝ)) * (Real.log (X : ℝ) + 1) := by
      have hdiv_le : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hM)]; exact_mod_cast Nat.div_mul_le_self X M
      have hlog_le : Real.log ((X / M : ℕ) : ℝ) + 1 ≤ Real.log (X : ℝ) + 1 := by
        have hpos : (0 : ℝ) < ((X / M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < X / M)
        have hle : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXM_le_X
        linarith [Real.log_le_log hpos hle]
      have hlog_nn : 0 ≤ Real.log ((X / M : ℕ) : ℝ) + 1 := by
        have h1 : (1 : ℝ) ≤ ((X / M : ℕ) : ℝ) := by exact_mod_cast hXM1
        linarith [Real.log_nonneg h1]
      calc ∑ d ∈ S_M, (rho d : ℝ)
          ≤ ∑ d ∈ oddSqfModuli (X / M), (rho d : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hSM_sub_XM fun _ _ _ => Nat.cast_nonneg _
        _ ≤ ((X / M : ℕ) : ℝ) * (Real.log ((X / M : ℕ) : ℝ) + 1) := sum_rho_oddSqf_le hXM1
        _ ≤ ((X : ℝ) / (M : ℝ)) * (Real.log (X : ℝ) + 1) :=
            mul_le_mul hdiv_le hlog_le hlog_nn (by positivity)
    have hsum_rho_div : (∑ d ∈ S_M, (rho d : ℝ) / (d : ℝ)) ≤ (Real.log (X : ℝ) + 1) ^ 2 := by
      have hlog_le : Real.log ((X / M : ℕ) : ℝ) + 1 ≤ Real.log (X : ℝ) + 1 := by
        have hpos : (0 : ℝ) < ((X / M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < X / M)
        have hle : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXM_le_X
        linarith [Real.log_le_log hpos hle]
      have hlog_nn : 0 ≤ Real.log ((X / M : ℕ) : ℝ) + 1 := by
        have h1 : (1 : ℝ) ≤ ((X / M : ℕ) : ℝ) := by exact_mod_cast hXM1
        linarith [Real.log_nonneg h1]
      calc ∑ d ∈ S_M, (rho d : ℝ) / (d : ℝ)
          ≤ ∑ d ∈ oddSqfModuli (X / M), (rho d : ℝ) / (d : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hSM_sub_XM fun _ _ _ => by positivity
        _ ≤ (Real.log ((X / M : ℕ) : ℝ) + 1) ^ 2 := sum_rho_div_oddSqf_le hXM1
        _ ≤ (Real.log (X : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_le 2
    have hmain_nn : 0 ≤ boxRoughMainTerm X z₀ := boxRoughMainTerm_nonneg X z₀
    have hcomb1 : 2 * C_fib * (∑ d ∈ S_M, (rho d : ℝ)) ≤
        2 * C_fib * (((X : ℝ) / (M : ℝ)) * (Real.log (X : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hsum_rho (by positivity)
    have hcomb2 : (8 / Real.sqrt (G₀ : ℝ)) * boxRoughMainTerm X z₀ * (∑ d ∈ S_M, (rho d : ℝ) / (d : ℝ)) ≤
        (8 / Real.sqrt (G₀ : ℝ)) * (Real.log (X : ℝ) + 1) ^ 2 * boxRoughMainTerm X z₀ := by
      have := mul_le_mul_of_nonneg_left hsum_rho_div (show 0 ≤ (8 / Real.sqrt (G₀ : ℝ)) * boxRoughMainTerm X z₀ by positivity)
      linarith only [this]
    linarith only [htri, hsplit, hcomb1, hcomb2]
  -- Combine Steps 3, 4, 5 via triangle inequality
  have hLHS_eq :
      (∑ d ∈ S, β d *
        ((∑ m ∈ Finset.Icc M (2 * M),
            if 2 ≤ m * d ∧ m * d ≤ X then (boxRoughCount X z₀ (m * d) : ℝ) else 0) -
          ((rho d : ℝ) / (2 * (d : ℝ))) * annulusBoxIntegral X z₀ H M d)) =
      (S_A - S_G) + (S_G - S_E) + (S_E - S_M_main) := by
    have hmul : ∀ d ∈ S,
        β d * ((∑ m ∈ Finset.Icc M (2 * M),
            if 2 ≤ m * d ∧ m * d ≤ X then (boxRoughCount X z₀ (m * d) : ℝ) else 0) -
          ((rho d : ℝ) / (2 * (d : ℝ))) * annulusBoxIntegral X z₀ H M d) =
        β d * (∑ m ∈ Finset.Icc M (2 * M),
            if 2 ≤ m * d ∧ m * d ≤ X then (boxRoughCount X z₀ (m * d) : ℝ) else 0) -
        β d * (((rho d : ℝ) / (2 * (d : ℝ))) * annulusBoxIntegral X z₀ H M d) :=
      fun d _ => by ring
    rw [Finset.sum_congr rfl hmul, Finset.sum_sub_distrib, hMain_eq]
    dsimp only [S_A, S_M_main]; ring
  rw [hLHS_eq]
  have t1 := abs_add_le ((S_A - S_G) + (S_G - S_E)) (S_E - S_M_main)
  have t2 := abs_add_le (S_A - S_G) (S_G - S_E)
  linarith only [t1, t2, hStep1, hStep2, hStep3]

/-- Asymptotic absorption of the 4 error pieces of `dyadic_block_abs_sum_le` on a single
dyadic block `M ∈ [X^(25/100), X^(46/100)]`. -/
private lemma dyadic_block_asymptotic_bound
    {X z₀ H G₀ M D : ℕ} {Cd C_diag C_off : ℝ}
    (hX : 100000 ≤ X) (hM : 1 ≤ M) (hG₀ : 1 ≤ G₀) (hD_le : (D : ℝ) ≤ (X : ℝ) ^ ((74 : ℝ) / 100))
    (hM_lo : (X : ℝ) ^ ((25 : ℝ) / 100) ≤ (M : ℝ)) (hM_hi : (M : ℝ) ≤ (X : ℝ) ^ ((46 : ℝ) / 100))
    (hCd_pos : 0 < Cd) (hCdiag_pos : 0 < C_diag) (hCoff_pos : 0 < C_off)
    (hlog_big : max 1000000 (max (10000 * Cd) (max (10000 * C_diag) (10000 * C_off))) ≤ Real.log (X : ℝ))
    (hpowX : (1000000 : ℝ) * (Real.log (X : ℝ) + 1) ^ 200 ≤ (X : ℝ) ^ ((1 : ℝ) / 1000))
    (hz0_ge : (Real.log (X : ℝ)) ^ 30 / 2 ≤ (z₀ : ℝ))
    (hH_le : (H : ℝ) ≤ (Real.log (X : ℝ)) ^ 14)
    (hG0_ge : (Real.log (X : ℝ)) ^ 25 / 2 ≤ (G₀ : ℝ))
    (hG0_le : (G₀ : ℝ) ≤ (Real.log (X : ℝ)) ^ 25) :
    (8 * Cd * (36 * (boxK X : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 2) + 9 * ((2 * M : ℕ) : ℝ)) *
        (boxP2 X : ℝ) / ((z₀ : ℝ) ^ ((9 : ℝ) / 20)) +
      16 * Cd * ((boxK X : ℝ) + (M : ℝ)) * (Real.log ((2 * M : ℕ) : ℝ) + 1) *
        (boxP2 X : ℝ) / ((z₀ : ℝ) ^ ((9 : ℝ) / 20))) +
    (Real.sqrt (2 * (D : ℝ) * (Real.log (X : ℝ) + 1)) *
        Real.sqrt (C_diag * (X : ℝ) ^ ((1 : ℝ) / 1000) * boxRoughMainTerm X z₀) +
      Real.sqrt (2 * ((X : ℝ) / (M : ℝ)) * (Real.log (X : ℝ) + 1)) *
        Real.sqrt (C_off * (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10)) +
    (2 * (320 * (M : ℝ) / ((boxP1 X : ℝ) * (G₀ : ℝ)) +
          400000 * (H : ℝ) * ((G₀ : ℝ) ^ 2 * (Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1) *
            Real.sqrt (2 * (M : ℝ)) + (G₀ : ℝ) ^ 5) / (boxP1 X : ℝ)) *
        (((X : ℝ) / (M : ℝ)) * (Real.log (X : ℝ) + 1)) +
      (8 / Real.sqrt (G₀ : ℝ)) * (Real.log (X : ℝ) + 1) ^ 2 * boxRoughMainTerm X z₀) ≤
      (2 * Real.sqrt C_off + 10) * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hlog1M : (1000000 : ℝ) ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlog_big
  have hlogCd : 10000 * Cd ≤ Real.log (X : ℝ) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlog_big)
  have hlogCdiag : 10000 * C_diag ≤ Real.log (X : ℝ) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlog_big))
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith only [hlog1M]
  have hlog1_le : Real.log (X : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) := by linarith only [hlog1M]
  have hX001 : (1000000 : ℝ) * (Real.log (X : ℝ)) ^ 200 ≤ (X : ℝ) ^ ((1 : ℝ) / 1000) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_pos.le (by linarith only []) 200) (by norm_num)).trans hpowX
  have h200_ge1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 200 := one_le_pow₀ (by linarith only [hlog1M])
  have hX001_big : (1000000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000) := by linarith only [hX001, h200_ge1]
  have hK_le : (boxK X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
    unfold boxK
    have h1 : ((Nat.sqrt X / 4 : ℕ) : ℝ) ≤ (Nat.sqrt X : ℝ) := by exact_mod_cast Nat.div_le_self _ 4
    have h2 : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) hXpos.le]
      exact_mod_cast (show (Nat.sqrt X) ^ 2 ≤ X by rw [sq]; exact Nat.sqrt_le X)
    rw [Real.sqrt_eq_rpow] at h2; linarith only [h1, h2]
  have hP2_le : (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
    unfold boxP2
    exact (by exact_mod_cast Nat.div_le_self _ 2 : ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 2 : ℕ) : ℝ) ≤ _).trans
      (Nat.floor_le (by positivity))
  have hP1_ge : (X : ℝ) ^ ((1 : ℝ) / 4) / 8 ≤ (boxP1 X : ℝ) := by
    have hX14 : (1000000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
      hX001_big.trans (Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num))
    unfold boxP1
    have h1 : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) / 4 - 1 ≤
        ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 : ℕ) : ℝ) := by
      have hdiv_r := Nat.div_add_mod (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))) 4
      have hmod_r := Nat.mod_lt (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))) (by norm_num : 0 < 4)
      have hR : (4 : ℝ) * ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 : ℕ) : ℝ) + 4 ≥
          (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) := by exact_mod_cast (by omega : _)
      linarith only [hR]
    have hfl := Nat.sub_one_lt_floor ((X : ℝ) ^ ((1 : ℝ) / 4))
    linarith only [h1, hfl, hX14]
  have hmain_le : boxRoughMainTerm X z₀ ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := by
    unfold boxRoughMainTerm
    have hR_le : ((boxRoughs X z₀).card : ℝ) ≤ (boxP2 X : ℝ) := by
      have hsub : boxRoughs X z₀ ⊆ Finset.Icc 1 (boxP2 X) := fun b hb => by
        have hbI := Finset.mem_Icc.mp (mem_boxRoughs_iff.mp hb).1
        exact Finset.mem_Icc.mpr ⟨by have := (box_params_ge hX).1; omega, hbI.2⟩
      exact_mod_cast ((Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega))
    calc (boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ)
        ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 4) :=
          mul_le_mul hK_le (hR_le.trans hP2_le) (Nat.cast_nonneg _) (by positivity)
      _ = (X : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hXpos]; norm_num
  have hM_le_X12 : (M : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
    hM_hi.trans (Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num))
  have h2M_le_X : ((2 * M : ℕ) : ℝ) ≤ (X : ℝ) := by
    have h2 : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
      (by linarith only [hX001_big] : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000)).trans
        (Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num))
    have hm : (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) = (X : ℝ) := by
      rw [← Real.rpow_add hXpos]; norm_num
    push_cast; nlinarith only [hM_le_X12, h2, hm, Real.rpow_nonneg hXpos.le ((1 : ℝ) / 2)]
  have hlog2M_le : Real.log ((2 * M : ℕ) : ℝ) + 2 ≤ 2 * Real.log (X : ℝ) := by
    have h := Real.log_le_log (by positivity) h2M_le_X; linarith only [h, hlog1M]
  set T : ℝ := (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2)
  have hT_nn : 0 ≤ T := by dsimp only [T]; positivity
  -- Piece 1: Bilinear tail <= T (since z₀^(9/20) >= (log X)^(27/2) / 2 >> Cd * (log X)^(11/2))
  have hP1 :
      (8 * Cd * (36 * (boxK X : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 2) + 9 * ((2 * M : ℕ) : ℝ)) *
          (boxP2 X : ℝ) / ((z₀ : ℝ) ^ ((9 : ℝ) / 20)) +
        16 * Cd * ((boxK X : ℝ) + (M : ℝ)) * (Real.log ((2 * M : ℕ) : ℝ) + 1) *
          (boxP2 X : ℝ) / ((z₀ : ℝ) ^ ((9 : ℝ) / 20))) ≤ T := by
    have hz_pow : (Real.log (X : ℝ)) ^ ((27 : ℝ) / 2) / 2 ≤ (z₀ : ℝ) ^ ((9 : ℝ) / 20) := by
      have h1 := Real.rpow_le_rpow (by positivity) hz0_ge (by norm_num : (0 : ℝ) ≤ (9 : ℝ) / 20)
      have h2 : ((Real.log (X : ℝ)) ^ 30 / 2) ^ ((9 : ℝ) / 20) =
          (Real.log (X : ℝ)) ^ ((27 : ℝ) / 2) / (2 : ℝ) ^ ((9 : ℝ) / 20) := by
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast _ 30,
          ← Real.rpow_mul hlog_pos.le]; norm_num
      have h2le : (2 : ℝ) ^ ((9 : ℝ) / 20) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans (Real.rpow_one 2).le
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) h2le).trans (h2 ▸ h1)
    have hX34 : (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 4) = (X : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hXpos]; norm_num
    have hnum :
        8 * Cd * (36 * (boxK X : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 2) + 9 * ((2 * M : ℕ) : ℝ)) * (boxP2 X : ℝ) +
        16 * Cd * ((boxK X : ℝ) + (M : ℝ)) * (Real.log ((2 * M : ℕ) : ℝ) + 1) * (boxP2 X : ℝ) ≤
        1000 * Cd * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ) := by
      have h1 : 36 * (boxK X : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 2) + 9 * ((2 * M : ℕ) : ℝ) ≤
          90 * (X : ℝ) ^ ((1 : ℝ) / 2) * Real.log (X : ℝ) := by
        have h2M_R : ((2 * M : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 2) := by push_cast; linarith only [hM_le_X12]
        have h1a : 36 * (boxK X : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 2) ≤
            36 * (X : ℝ) ^ ((1 : ℝ) / 2) * (2 * Real.log (X : ℝ)) := by
          have hlog_nn : 0 ≤ Real.log ((2 * M : ℕ) : ℝ) + 2 := by
            have : (1 : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * M)
            linarith [Real.log_nonneg this]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hK_le (by norm_num)) hlog2M_le hlog_nn (by positivity)
        have h1b : 9 * ((2 * M : ℕ) : ℝ) ≤ 18 * (X : ℝ) ^ ((1 : ℝ) / 2) * Real.log (X : ℝ) := by
          nlinarith only [h2M_R, hlog1M, Real.rpow_nonneg hXpos.le ((1 : ℝ) / 2)]
        linarith only [h1a, h1b]
      have h2 : ((boxK X : ℝ) + (M : ℝ)) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ≤
          4 * (X : ℝ) ^ ((1 : ℝ) / 2) * Real.log (X : ℝ) := by
        have hKM : (boxK X : ℝ) + (M : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 2) := by linarith only [hK_le, hM_le_X12]
        have hlog_nn : 0 ≤ Real.log ((2 * M : ℕ) : ℝ) + 1 := by
          have : (1 : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * M)
          linarith [Real.log_nonneg this]
        calc _ ≤ (2 * (X : ℝ) ^ ((1 : ℝ) / 2)) * (2 * Real.log (X : ℝ)) :=
              mul_le_mul hKM (by linarith only [hlog2M_le]) hlog_nn (by positivity)
          _ = 4 * (X : ℝ) ^ ((1 : ℝ) / 2) * Real.log (X : ℝ) := by ring
      have hA : 8 * Cd * (36 * (boxK X : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 2) + 9 * ((2 * M : ℕ) : ℝ)) * (boxP2 X : ℝ) ≤
          720 * Cd * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ) := by
        calc _ ≤ 8 * Cd * (90 * (X : ℝ) ^ ((1 : ℝ) / 2) * Real.log (X : ℝ)) * (X : ℝ) ^ ((1 : ℝ) / 4) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hP2_le (Nat.cast_nonneg _) (by positivity)
          _ = 720 * Cd * ((X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 4)) * Real.log (X : ℝ) := by ring
          _ = 720 * Cd * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ) := by rw [hX34]
      have hB : 16 * Cd * ((boxK X : ℝ) + (M : ℝ)) * (Real.log ((2 * M : ℕ) : ℝ) + 1) * (boxP2 X : ℝ) ≤
          64 * Cd * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ) := by
        calc _ = 16 * Cd * (((boxK X : ℝ) + (M : ℝ)) * (Real.log ((2 * M : ℕ) : ℝ) + 1)) * (boxP2 X : ℝ) := by ring
          _ ≤ 16 * Cd * (4 * (X : ℝ) ^ ((1 : ℝ) / 2) * Real.log (X : ℝ)) * (X : ℝ) ^ ((1 : ℝ) / 4) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) hP2_le (Nat.cast_nonneg _) (by positivity)
          _ = 64 * Cd * ((X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 4)) * Real.log (X : ℝ) := by ring
          _ = 64 * Cd * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ) := by rw [hX34]
      have hnn : 0 ≤ Cd * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ) := by positivity
      linarith only [hA, hB, hnn]
    have hfrac : 2000 * Cd * Real.log (X : ℝ) / (Real.log (X : ℝ)) ^ ((27 : ℝ) / 2) ≤
        1 / (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpow_add : Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2) =
          (Real.log (X : ℝ)) ^ ((11 : ℝ) / 2) := by
        calc Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2)
            = (Real.log (X : ℝ)) ^ (1 : ℝ) * (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2) := by rw [Real.rpow_one]
          _ = (Real.log (X : ℝ)) ^ ((11 : ℝ) / 2) := by rw [← Real.rpow_add hlog_pos]; norm_num
      have hpow_split : (Real.log (X : ℝ)) ^ ((27 : ℝ) / 2) =
          (Real.log (X : ℝ)) ^ (8 : ℝ) * (Real.log (X : ℝ)) ^ ((11 : ℝ) / 2) := by
        rw [← Real.rpow_add hlog_pos]; norm_num
      have h8 : 2000 * Cd ≤ (Real.log (X : ℝ)) ^ (8 : ℝ) := by
        rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact (by linarith only [hlogCd, hCd_pos] : 2000 * Cd ≤ Real.log (X : ℝ)).trans
          (le_self_pow₀ (by linarith only [hlog1M]) (by norm_num))
      have hmul := mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hlog_pos.le ((11 : ℝ) / 2))
      rw [one_mul, mul_assoc (2000 * Cd), hpow_add, hpow_split]; exact hmul
    rw [← add_div]
    calc _ ≤ 1000 * Cd * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ) / ((Real.log (X : ℝ)) ^ ((27 : ℝ) / 2) / 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hz_pow
      _ = (X : ℝ) ^ ((3 : ℝ) / 4) * (2000 * Cd * Real.log (X : ℝ) / (Real.log (X : ℝ)) ^ ((27 : ℝ) / 2)) := by ring
      _ ≤ (X : ℝ) ^ ((3 : ℝ) / 4) * (1 / (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = T := by dsimp only [T]; ring
  -- Piece 2a: Diagonal Cauchy-Schwarz <= T (huge power saving X^(1491/2000) vs X^(3/4))
  have hP2a :
      Real.sqrt (2 * (D : ℝ) * (Real.log (X : ℝ) + 1)) *
        Real.sqrt (C_diag * (X : ℝ) ^ ((1 : ℝ) / 1000) * boxRoughMainTerm X z₀) ≤ T := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.mpr ⟨hT_nn, ?_⟩
    have hT_sq : T ^ 2 = (X : ℝ) ^ ((3 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 9 := by
      dsimp only [T]
      rw [div_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hXpos.le,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog_pos.le]
      norm_num
    rw [hT_sq, le_div_iff₀ (by positivity)]
    have hpow_prod : (X : ℝ) ^ ((74 : ℝ) / 100) * (X : ℝ) ^ ((1 : ℝ) / 1000) * (X : ℝ) ^ ((3 : ℝ) / 4) =
        (X : ℝ) ^ ((1491 : ℝ) / 1000) := by
      rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 1; norm_num
    have hpow_gap : (X : ℝ) ^ ((1491 : ℝ) / 1000) * (X : ℝ) ^ ((9 : ℝ) / 1000) = (X : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_add hXpos]; congr 1; norm_num
    have hsmall : 4 * C_diag * (Real.log (X : ℝ)) ^ 10 ≤ (X : ℝ) ^ ((9 : ℝ) / 1000) := by
      have h11 : 4 * C_diag * (Real.log (X : ℝ)) ^ 10 ≤ (Real.log (X : ℝ)) ^ 11 := by
        have h1 : 4 * C_diag ≤ Real.log (X : ℝ) := by linarith only [hlogCdiag, hCdiag_pos]
        have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hlog_pos.le 10)
        linarith only [h2, show Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ 10 = (Real.log (X : ℝ)) ^ 11 by ring]
      have h11_200 : (Real.log (X : ℝ)) ^ 11 ≤ (Real.log (X : ℝ)) ^ 200 :=
        pow_le_pow_right₀ (by linarith only [hlog1M]) (by norm_num)
      have hX_mon : (X : ℝ) ^ ((1 : ℝ) / 1000) ≤ (X : ℝ) ^ ((9 : ℝ) / 1000) :=
        Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
      linarith only [h11, h11_200, hX001, hX_mon, h200_ge1]
    calc 2 * (D : ℝ) * (Real.log (X : ℝ) + 1) * (C_diag * (X : ℝ) ^ ((1 : ℝ) / 1000) * boxRoughMainTerm X z₀) *
            (Real.log (X : ℝ)) ^ 9
        ≤ 2 * (X : ℝ) ^ ((74 : ℝ) / 100) * (2 * Real.log (X : ℝ)) *
            (C_diag * (X : ℝ) ^ ((1 : ℝ) / 1000) * (X : ℝ) ^ ((3 : ℝ) / 4)) * (Real.log (X : ℝ)) ^ 9 := by
          have hm_nn : 0 ≤ boxRoughMainTerm X z₀ := boxRoughMainTerm_nonneg X z₀
          have hA : 2 * (D : ℝ) * (Real.log (X : ℝ) + 1) ≤ 2 * (X : ℝ) ^ ((74 : ℝ) / 100) * (2 * Real.log (X : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hD_le (by norm_num)) hlog1_le (by positivity) (by positivity)
          have hB : C_diag * (X : ℝ) ^ ((1 : ℝ) / 1000) * boxRoughMainTerm X z₀ ≤
              C_diag * (X : ℝ) ^ ((1 : ℝ) / 1000) * (X : ℝ) ^ ((3 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hmain_le (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul hA hB (by positivity) (by positivity)) (by positivity)
      _ = ((X : ℝ) ^ ((74 : ℝ) / 100) * (X : ℝ) ^ ((1 : ℝ) / 1000) * (X : ℝ) ^ ((3 : ℝ) / 4)) *
            (4 * C_diag * (Real.log (X : ℝ)) ^ 10) := by ring
      _ ≤ (X : ℝ) ^ ((1491 : ℝ) / 1000) * (X : ℝ) ^ ((9 : ℝ) / 1000) := by
          rw [hpow_prod]; exact mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = (X : ℝ) ^ ((3 : ℝ) / 2) := hpow_gap
  -- Piece 2b: Off-diagonal Cauchy-Schwarz <= 2 * sqrt C_off * T
  have hP2b :
      Real.sqrt (2 * ((X : ℝ) / (M : ℝ)) * (Real.log (X : ℝ) + 1)) *
        Real.sqrt (C_off * (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10) ≤
      2 * Real.sqrt C_off * T := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hT_sq : (2 * Real.sqrt C_off * T) ^ 2 = 4 * C_off * (X : ℝ) ^ ((3 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 9 := by
      dsimp only [T]
      rw [mul_pow, mul_pow, Real.sq_sqrt hCoff_pos.le, div_pow,
        ← Real.rpow_natCast ((X : ℝ) ^ ((3 : ℝ) / 4)) 2, ← Real.rpow_mul hXpos.le,
        ← Real.rpow_natCast ((Real.log (X : ℝ)) ^ ((9 : ℝ) / 2)) 2, ← Real.rpow_mul hlog_pos.le]
      norm_num; ring
    have hX32 : (X : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) = (X : ℝ) ^ ((3 : ℝ) / 2) := by
      calc (X : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) = (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]
        _ = (X : ℝ) ^ ((3 : ℝ) / 2) := by rw [← Real.rpow_add hXpos]; norm_num
    rw [hT_sq]
    have hlog_ne : Real.log (X : ℝ) ≠ 0 := hlog_pos.ne'
    have hM_ne : (M : ℝ) ≠ 0 := hMpos.ne'
    calc 2 * ((X : ℝ) / (M : ℝ)) * (Real.log (X : ℝ) + 1) *
            (C_off * (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10)
        ≤ 2 * ((X : ℝ) / (M : ℝ)) * (2 * Real.log (X : ℝ)) *
            (C_off * (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10) := by
          gcongr
      _ = 4 * C_off * ((X : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2)) / (Real.log (X : ℝ)) ^ 9 := by
          field_simp [hM_ne, hlog_ne]; ring
      _ = 4 * C_off * (X : ℝ) ^ ((3 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 9 := by rw [hX32]
  -- Piece 3a: First fiber term <= T (since G₀ >= (log X)^25 / 2)
  have hP3a :
      2 * (320 * (M : ℝ) / ((boxP1 X : ℝ) * (G₀ : ℝ))) * (((X : ℝ) / (M : ℝ)) * (Real.log (X : ℝ) + 1)) ≤ T := by
    have hX_split : (X : ℝ) = (X : ℝ) ^ ((3 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hXpos]; norm_num
    have hM_ne : (M : ℝ) ≠ 0 := hMpos.ne'
    have hX14_ne : (X : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hXpos _).ne'
    have hden : (X : ℝ) ^ ((1 : ℝ) / 4) / 8 * ((Real.log (X : ℝ)) ^ 25 / 2) ≤ (boxP1 X : ℝ) * (G₀ : ℝ) :=
      mul_le_mul hP1_ge hG0_ge (by positivity) (Nat.cast_nonneg _)
    have hfrac : 20480 * Real.log (X : ℝ) / (Real.log (X : ℝ)) ^ 25 ≤ 1 / (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2) ≤ (Real.log (X : ℝ)) ^ 6 := by
        calc Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2)
            = (Real.log (X : ℝ)) ^ (1 : ℝ) * (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2) := by rw [Real.rpow_one]
          _ = (Real.log (X : ℝ)) ^ ((11 : ℝ) / 2) := by rw [← Real.rpow_add hlog_pos]; norm_num
          _ ≤ (Real.log (X : ℝ)) ^ (6 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hlog1M]) (by norm_num)
          _ = (Real.log (X : ℝ)) ^ 6 := by rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h2 : (20480 : ℝ) * (Real.log (X : ℝ)) ^ 6 ≤ (Real.log (X : ℝ)) ^ 25 := by
        have h19 : (20480 : ℝ) ≤ (Real.log (X : ℝ)) ^ 19 :=
          (by linarith only [hlog1M] : (20480 : ℝ) ≤ Real.log (X : ℝ)).trans
            (le_self_pow₀ (by linarith only [hlog1M]) (by norm_num))
        have hmul := mul_le_mul_of_nonneg_right h19 (pow_nonneg hlog_pos.le 6)
        linarith only [hmul, show (Real.log (X : ℝ)) ^ 19 * (Real.log (X : ℝ)) ^ 6 = (Real.log (X : ℝ)) ^ 25 by ring]
      nlinarith only [h1, h2]
    calc _ ≤ 2 * (320 * (M : ℝ) / ((X : ℝ) ^ ((1 : ℝ) / 4) / 8 * ((Real.log (X : ℝ)) ^ 25 / 2))) *
              (((X : ℝ) / (M : ℝ)) * (2 * Real.log (X : ℝ))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hden) (by norm_num))
              (mul_le_mul_of_nonneg_left hlog1_le (by positivity)) (by positivity) (by positivity)
      _ = (X : ℝ) ^ ((3 : ℝ) / 4) * (20480 * Real.log (X : ℝ) / (Real.log (X : ℝ)) ^ 25) := by
            have hlog_ne : Real.log (X : ℝ) ≠ 0 := hlog_pos.ne'
            field_simp [hM_ne, hX14_ne, hlog_ne]; nlinarith only [hX_split]
      _ ≤ (X : ℝ) ^ ((3 : ℝ) / 4) * (1 / (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = T := by dsimp only [T]; ring
  -- Piece 3b: Second fiber term <= T (power saving M^(-1/2) <= X^(-1/8))
  have hP3b :
      2 * (400000 * (H : ℝ) * ((G₀ : ℝ) ^ 2 * (Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1) *
            Real.sqrt (2 * (M : ℝ)) + (G₀ : ℝ) ^ 5) / (boxP1 X : ℝ)) *
          (((X : ℝ) / (M : ℝ)) * (Real.log (X : ℝ) + 1)) ≤ T := by
    have hlogG2 : Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1 ≤ 51 * Real.log (X : ℝ) := by
      have h1 : ((G₀ ^ 2 : ℕ) : ℝ) ≤ (Real.log (X : ℝ)) ^ 50 := by
        push_cast; calc (G₀ : ℝ) ^ 2 ≤ ((Real.log (X : ℝ)) ^ 25) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hG0_le 2
          _ = (Real.log (X : ℝ)) ^ 50 := by ring
      have h2 := Real.log_le_log (show (0 : ℝ) < ((G₀ ^ 2 : ℕ) : ℝ) by exact_mod_cast Nat.pow_pos hG₀) h1
      rw [Real.log_pow] at h2
      have hll := (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith only [hlog1M] : Real.log (X : ℝ) - 1 ≤ Real.log (X : ℝ))
      push_cast at h2; rw [Nat.cast_pow]; linarith only [h2, hll, hlog1M]
    have hsqrt2M : Real.sqrt (2 * (M : ℝ)) / (M : ℝ) ≤ 2 / (X : ℝ) ^ ((1 : ℝ) / 8) := by
      have hM12 : (X : ℝ) ^ ((1 : ℝ) / 8) ≤ Real.sqrt (M : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        calc (X : ℝ) ^ ((1 : ℝ) / 8) = ((X : ℝ) ^ ((25 : ℝ) / 100)) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_mul hXpos.le]; congr 1; norm_num
          _ ≤ (M : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hM_lo (by norm_num)
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hne : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have heq : Real.sqrt 2 * Real.sqrt (M : ℝ) / (M : ℝ) = Real.sqrt 2 / Real.sqrt (M : ℝ) := by
        rw [div_eq_div_iff hMpos.ne' hne, mul_assoc, Real.mul_self_sqrt hMpos.le]
      rw [heq]
      exact div_le_div₀ (by norm_num) hsq2 (by positivity) hM12
    have hinvM : (1 : ℝ) / (M : ℝ) ≤ 1 / (X : ℝ) ^ ((1 : ℝ) / 8) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        ((Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num : (1 : ℝ) / 8 ≤ (25 : ℝ) / 100)).trans hM_lo)
    have hinner : ((G₀ : ℝ) ^ 2 * (Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1) * Real.sqrt (2 * (M : ℝ)) + (G₀ : ℝ) ^ 5) / (M : ℝ) ≤
        103 * (Real.log (X : ℝ)) ^ 125 / (X : ℝ) ^ ((1 : ℝ) / 8) := by
      have h1 : (G₀ : ℝ) ^ 2 * (Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1) * (Real.sqrt (2 * (M : ℝ)) / (M : ℝ)) ≤
          102 * (Real.log (X : ℝ)) ^ 51 / (X : ℝ) ^ ((1 : ℝ) / 8) := by
        have hlogG2_nn : 0 ≤ Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1 := by
          have : (1 : ℝ) ≤ ((G₀ ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow 2 G₀ hG₀
          linarith [Real.log_nonneg this]
        calc _ ≤ ((Real.log (X : ℝ)) ^ 25) ^ 2 * (51 * Real.log (X : ℝ)) * (2 / (X : ℝ) ^ ((1 : ℝ) / 8)) := by
                refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hG0_le 2) hlogG2 hlogG2_nn (by positivity))
                  hsqrt2M (by positivity) (by positivity)
          _ = 102 * (Real.log (X : ℝ)) ^ 51 / (X : ℝ) ^ ((1 : ℝ) / 8) := by ring
      have h51_125 : (Real.log (X : ℝ)) ^ 51 ≤ (Real.log (X : ℝ)) ^ 125 :=
        pow_le_pow_right₀ (by linarith only [hlog1M]) (by norm_num)
      have h2 : (G₀ : ℝ) ^ 5 * (1 / (M : ℝ)) ≤ (Real.log (X : ℝ)) ^ 125 / (X : ℝ) ^ ((1 : ℝ) / 8) := by
        calc _ ≤ ((Real.log (X : ℝ)) ^ 25) ^ 5 * (1 / (X : ℝ) ^ ((1 : ℝ) / 8)) :=
                mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hG0_le 5) hinvM (by positivity) (by positivity)
          _ = (Real.log (X : ℝ)) ^ 125 / (X : ℝ) ^ ((1 : ℝ) / 8) := by ring
      have heq : ((G₀ : ℝ) ^ 2 * (Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1) * Real.sqrt (2 * (M : ℝ)) + (G₀ : ℝ) ^ 5) / (M : ℝ) =
          (G₀ : ℝ) ^ 2 * (Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1) * (Real.sqrt (2 * (M : ℝ)) / (M : ℝ)) + (G₀ : ℝ) ^ 5 * (1 / (M : ℝ)) := by ring
      rw [heq]
      have h1' : 102 * (Real.log (X : ℝ)) ^ 51 / (X : ℝ) ^ ((1 : ℝ) / 8) ≤
          102 * (Real.log (X : ℝ)) ^ 125 / (X : ℝ) ^ ((1 : ℝ) / 8) :=
        div_le_div_of_nonneg_right (by linarith only [h51_125]) (by positivity)
      linarith only [h1, h1', h2,
        show 102 * (Real.log (X : ℝ)) ^ 125 / (X : ℝ) ^ ((1 : ℝ) / 8) +
            (Real.log (X : ℝ)) ^ 125 / (X : ℝ) ^ ((1 : ℝ) / 8) =
          103 * (Real.log (X : ℝ)) ^ 125 / (X : ℝ) ^ ((1 : ℝ) / 8) by ring]
    have hX_split : (X : ℝ) = (X : ℝ) ^ ((3 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hXpos]; norm_num
    have hX14_ne : (X : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hXpos _).ne'
    have hbig : 1318400000 * (Real.log (X : ℝ)) ^ 140 * (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2) ≤ (X : ℝ) ^ ((1 : ℝ) / 8) := by
      have h145 : (Real.log (X : ℝ)) ^ 140 * (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2) ≤ (Real.log (X : ℝ)) ^ 200 := by
        rw [← Real.rpow_natCast _ 140, ← Real.rpow_add hlog_pos, ← Real.rpow_natCast _ 200]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hlog1M]) (by norm_num)
      have hX10 : (13184 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 1000) ≤ (X : ℝ) ^ ((1 : ℝ) / 8) := by
        have h1 : (13184 : ℝ) ≤ (X : ℝ) ^ ((124 : ℝ) / 1000) :=
          (by linarith only [hX001_big] : (13184 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000)).trans
            (Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num))
        have hm : (X : ℝ) ^ ((124 : ℝ) / 1000) * (X : ℝ) ^ ((1 : ℝ) / 1000) = (X : ℝ) ^ ((1 : ℝ) / 8) := by
          rw [← Real.rpow_add hXpos]; congr 1; norm_num
        nlinarith only [h1, hm, Real.rpow_nonneg hXpos.le ((1 : ℝ) / 1000)]
      have h145' : 1318400000 * ((Real.log (X : ℝ)) ^ 140 * (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2)) ≤
          13184 * ((1000000 : ℝ) * (Real.log (X : ℝ)) ^ 200) := by
        linarith only [h145, pow_nonneg hlog_pos.le 200]
      linarith only [h145', hX001, hX10, Real.rpow_nonneg hXpos.le ((1 : ℝ) / 1000)]
    have hfrac : 1318400000 * (Real.log (X : ℝ)) ^ 140 / (X : ℝ) ^ ((1 : ℝ) / 8) ≤
        1 / (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hbig]
    have hrearr :
        2 * (400000 * (H : ℝ) * ((G₀ : ℝ) ^ 2 * (Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1) *
              Real.sqrt (2 * (M : ℝ)) + (G₀ : ℝ) ^ 5) / (boxP1 X : ℝ)) *
            (((X : ℝ) / (M : ℝ)) * (Real.log (X : ℝ) + 1)) =
        800000 * ((X : ℝ) / (boxP1 X : ℝ)) * (H : ℝ) * (Real.log (X : ℝ) + 1) *
          (((G₀ : ℝ) ^ 2 * (Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1) * Real.sqrt (2 * (M : ℝ)) + (G₀ : ℝ) ^ 5) / (M : ℝ)) := by ring
    rw [hrearr]
    have hXP1 : (X : ℝ) / (boxP1 X : ℝ) ≤ 8 * (X : ℝ) ^ ((3 : ℝ) / 4) := by
      calc (X : ℝ) / (boxP1 X : ℝ) ≤ (X : ℝ) / ((X : ℝ) ^ ((1 : ℝ) / 4) / 8) :=
            div_le_div_of_nonneg_left hXpos.le (by positivity) hP1_ge
        _ = 8 * (X : ℝ) ^ ((3 : ℝ) / 4) := by field_simp [hX14_ne]; nlinarith only [hX_split]
    calc _ ≤ 800000 * (8 * (X : ℝ) ^ ((3 : ℝ) / 4)) * (Real.log (X : ℝ)) ^ 14 * (2 * Real.log (X : ℝ)) *
              (103 * (Real.log (X : ℝ)) ^ 125 / (X : ℝ) ^ ((1 : ℝ) / 8)) := by
            have hlogG2_nn : 0 ≤ Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1 := by
              have : (1 : ℝ) ≤ ((G₀ ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow 2 G₀ hG₀
              linarith [Real.log_nonneg this]
            gcongr
      _ = (X : ℝ) ^ ((3 : ℝ) / 4) * (1318400000 * (Real.log (X : ℝ)) ^ 140 / (X : ℝ) ^ ((1 : ℝ) / 8)) := by ring
      _ ≤ (X : ℝ) ^ ((3 : ℝ) / 4) * (1 / (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = T := by dsimp only [T]; ring
  -- Piece 3c: Third fiber term <= T (since sqrt G₀ >= (log X)^(25/2) / 2 >> (log X)^(13/2))
  have hP3c :
      (8 / Real.sqrt (G₀ : ℝ)) * (Real.log (X : ℝ) + 1) ^ 2 * boxRoughMainTerm X z₀ ≤ T := by
    have hsqrtG : (Real.log (X : ℝ)) ^ ((25 : ℝ) / 2) / 2 ≤ Real.sqrt (G₀ : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have h1 := Real.rpow_le_rpow (by positivity) hG0_ge (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
      have h2 : ((Real.log (X : ℝ)) ^ 25 / 2) ^ ((1 : ℝ) / 2) =
          (Real.log (X : ℝ)) ^ ((25 : ℝ) / 2) / (2 : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast _ 25,
          ← Real.rpow_mul hlog_pos.le]; norm_num
      have h2le : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans (Real.rpow_one 2).le
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) h2le).trans (h2 ▸ h1)
    have hlog2 : (Real.log (X : ℝ) + 1) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ (by linarith only [hlog_pos]) hlog1_le 2
      linarith only [this, show (2 * Real.log (X : ℝ)) ^ 2 = 4 * (Real.log (X : ℝ)) ^ 2 by ring]
    have hfrac : 64 * (Real.log (X : ℝ)) ^ 2 / (Real.log (X : ℝ)) ^ ((25 : ℝ) / 2) ≤
        1 / (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2) =
          (Real.log (X : ℝ)) ^ ((13 : ℝ) / 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_add hlog_pos]; norm_num
      have h2 : (Real.log (X : ℝ)) ^ ((25 : ℝ) / 2) =
          (Real.log (X : ℝ)) ^ (6 : ℝ) * (Real.log (X : ℝ)) ^ ((13 : ℝ) / 2) := by
        rw [← Real.rpow_add hlog_pos]; norm_num
      have h6 : (64 : ℝ) ≤ (Real.log (X : ℝ)) ^ (6 : ℝ) := by
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact (by linarith only [hlog1M] : (64 : ℝ) ≤ Real.log (X : ℝ)).trans
          (le_self_pow₀ (by linarith only [hlog1M]) (by norm_num))
      have hmul := mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hlog_pos.le ((13 : ℝ) / 2))
      rw [one_mul]; nlinarith only [h1, h2, hmul]
    calc _ ≤ (8 / ((Real.log (X : ℝ)) ^ ((25 : ℝ) / 2) / 2)) * (4 * (Real.log (X : ℝ)) ^ 2) * (X : ℝ) ^ ((3 : ℝ) / 4) := by
            refine mul_le_mul (mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrtG)
              hlog2 (by positivity) (by positivity)) hmain_le (boxRoughMainTerm_nonneg X z₀) (by positivity)
      _ = (X : ℝ) ^ ((3 : ℝ) / 4) * (64 * (Real.log (X : ℝ)) ^ 2 / (Real.log (X : ℝ)) ^ ((25 : ℝ) / 2)) := by ring
      _ ≤ (X : ℝ) ^ ((3 : ℝ) / 4) * (1 / (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = T := by dsimp only [T]; ring
  -- Combine all 5 bounds (each <= T, plus 2 * sqrt C_off * T)
  have hrearr_P3 :
      2 * (320 * (M : ℝ) / ((boxP1 X : ℝ) * (G₀ : ℝ)) +
            400000 * (H : ℝ) * ((G₀ : ℝ) ^ 2 * (Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1) *
              Real.sqrt (2 * (M : ℝ)) + (G₀ : ℝ) ^ 5) / (boxP1 X : ℝ)) *
          (((X : ℝ) / (M : ℝ)) * (Real.log (X : ℝ) + 1)) =
      2 * (320 * (M : ℝ) / ((boxP1 X : ℝ) * (G₀ : ℝ))) * (((X : ℝ) / (M : ℝ)) * (Real.log (X : ℝ) + 1)) +
      2 * (400000 * (H : ℝ) * ((G₀ : ℝ) ^ 2 * (Real.log ((G₀ ^ 2 : ℕ) : ℝ) + 1) *
            Real.sqrt (2 * (M : ℝ)) + (G₀ : ℝ) ^ 5) / (boxP1 X : ℝ)) *
          (((X : ℝ) / (M : ℝ)) * (Real.log (X : ℝ) + 1)) := by ring
  rw [hrearr_P3]
  have hRHS_eq : (2 * Real.sqrt C_off + 10) * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2) =
      (2 * Real.sqrt C_off + 10) * T := by dsimp only [T]; ring
  rw [hRHS_eq]
  linarith only [hP1, hP2a, hP2b, hP3a, hP3b, hP3c, hT_nn]

/-- Large-modulus Type I error bound for `D₀ = floor (X^(54/100)) < d <= D = floor (X^(74/100))`
via dyadic partition over `M = 2^i ∈ [X^(25/100), X^(46/100)]`. -/
private lemma large_moduli_typeI_err_le
    {X : ℕ} {Cd C_diag C_off : ℝ}
    (hX100 : 100000 ≤ X) (hCd_pos : 0 < Cd) (hCdiag_pos : 0 < C_diag) (hCoff_pos : 0 < C_off)
    (hdiv : ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ Cd * (n : ℝ) ^ ((1 : ℝ) / 20))
    (hlog_big : max 1000000 (max (10000 * Cd) (max (10000 * C_diag) (10000 * C_off))) ≤ Real.log (X : ℝ))
    (hpowX : (1000000 : ℝ) * (Real.log (X : ℝ) + 1) ^ 200 ≤ (X : ℝ) ^ ((1 : ℝ) / 1000))
    (hz0_3 : 3 ≤ Nat.floor ((Real.log (X : ℝ)) ^ 30))
    (hH_1 : 1 ≤ Nat.floor ((Real.log (X : ℝ)) ^ 14))
    (h4H : 4 * Nat.floor ((Real.log (X : ℝ)) ^ 14) ≤ boxP2 X - (boxP1 X - 1))
    (hD0_1 : 1 ≤ Nat.floor ((X : ℝ) ^ ((54 : ℝ) / 100)))
    (hL2X : ∀ M : ℕ, (X : ℝ) ^ ((25 : ℝ) / 100) ≤ (M : ℝ) → (M : ℝ) ≤ (X : ℝ) ^ ((46 : ℝ) / 100) →
      (∑ z ∈ zBox X M,
        ((∑ w ∈ primaryPrimitiveSet M, gaussPosWeight X (Nat.floor ((Real.log (X : ℝ)) ^ 30)) w z) -
          dispModelE X (Nat.floor ((Real.log (X : ℝ)) ^ 30)) (Nat.floor ((Real.log (X : ℝ)) ^ 14)) M
            (Nat.floor ((Real.log (X : ℝ)) ^ 25)) z) ^ 2) ≤
        C_diag * (X : ℝ) ^ ((1 : ℝ) / 1000) * boxRoughMainTerm X (Nat.floor ((Real.log (X : ℝ)) ^ 30)) +
        C_off * (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10) :
    let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
    let D₀ := Nat.floor ((X : ℝ) ^ ((54 : ℝ) / 100))
    let D := Nat.floor ((X : ℝ) ^ ((74 : ℝ) / 100))
    (∑ d ∈ (oddSqfModuli D).filter (fun d => D₀ < d),
      |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughCount X z₀ n : ℕ) : ℝ) -
        ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀|) ≤
      (3 * Real.log (X : ℝ)) *
        ((2 * Real.sqrt C_off + 10) * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2)) +
      (Real.log (X : ℝ) + 1) ^ 2 * (X : ℝ) ^ ((1 : ℝ) / 4) := by
  dsimp only
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlog1M : (1000000 : ℝ) ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlog_big
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith only [hlog1M]
  have h200_ge1 : (1 : ℝ) ≤ (Real.log (X : ℝ) + 1) ^ 200 := one_le_pow₀ (by linarith only [hlog1M])
  have hX001_big : (1000000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000) :=
    (le_mul_of_one_le_right (by norm_num) h200_ge1).trans hpowX
  set z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
  set H := Nat.floor ((Real.log (X : ℝ)) ^ 14)
  set G₀ := Nat.floor ((Real.log (X : ℝ)) ^ 25)
  set D₀ := Nat.floor ((X : ℝ) ^ ((54 : ℝ) / 100))
  set D := Nat.floor ((X : ℝ) ^ ((74 : ℝ) / 100))
  have hz0_ge : (Real.log (X : ℝ)) ^ 30 / 2 ≤ (z₀ : ℝ) := by
    have hfl := Nat.sub_one_lt_floor ((Real.log (X : ℝ)) ^ 30)
    have hbig : (1000 : ℝ) ≤ (Real.log (X : ℝ)) ^ 30 :=
      (by linarith only [hlog1M] : (1000 : ℝ) ≤ Real.log (X : ℝ)).trans
        (le_self_pow₀ (by linarith only [hlog1M]) (by norm_num))
    linarith only [hfl, hbig]
  have hH_le : (H : ℝ) ≤ (Real.log (X : ℝ)) ^ 14 := Nat.floor_le (by positivity)
  have hG0_ge : (Real.log (X : ℝ)) ^ 25 / 2 ≤ (G₀ : ℝ) := by
    have hfl := Nat.sub_one_lt_floor ((Real.log (X : ℝ)) ^ 25)
    have hbig : (1000 : ℝ) ≤ (Real.log (X : ℝ)) ^ 25 :=
      (by linarith only [hlog1M] : (1000 : ℝ) ≤ Real.log (X : ℝ)).trans
        (le_self_pow₀ (by linarith only [hlog1M]) (by norm_num))
    linarith only [hfl, hbig]
  have hG0_le : (G₀ : ℝ) ≤ (Real.log (X : ℝ)) ^ 25 := Nat.floor_le (by positivity)
  have hG0_1 : 1 ≤ G₀ := Nat.le_floor (by
    have : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 25 := one_le_pow₀ (by linarith only [hlog1M])
    exact_mod_cast this)
  have hD0_le_D : D₀ ≤ D :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num))
  have hD1 : 1 ≤ D := le_trans hD0_1 hD0_le_D
  have hD_le_rpow : (D : ℝ) ≤ (X : ℝ) ^ ((74 : ℝ) / 100) := Nat.floor_le (by positivity)
  have hD_le_X : D ≤ X := by
    have hR : (D : ℝ) ≤ (X : ℝ) :=
      hD_le_rpow.trans ((Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num : (74 : ℝ) / 100 ≤ 1)).trans (Real.rpow_one _).le)
    exact_mod_cast hR
  set err : ℕ → ℝ := fun d =>
    ((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughCount X z₀ n : ℕ) : ℝ) -
      ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀
  set S := (oddSqfModuli D).filter (fun d => D₀ < d)
  set N_lo : ℕ := Nat.ceil ((X : ℝ) ^ ((25 : ℝ) / 100))
  set N_hi : ℕ := Nat.floor ((X : ℝ) ^ ((46 : ℝ) / 100))
  set i_lo : ℕ := Nat.clog 2 N_lo
  set i_hi : ℕ := Nat.log 2 N_hi
  have hX25_big : (1000000 : ℝ) ≤ (X : ℝ) ^ ((25 : ℝ) / 100) :=
    hX001_big.trans (Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num))
  have hNlo_ge2 : 2 ≤ N_lo := by
    have h1 : (2 : ℝ) ≤ (N_lo : ℝ) := (by linarith only [hX25_big] : (2 : ℝ) ≤ _).trans (Nat.le_ceil _)
    exact_mod_cast h1
  have h2ilo_ge : (X : ℝ) ^ ((25 : ℝ) / 100) ≤ ((2 ^ i_lo : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) N_lo)
  have h2ilo_le : ((2 ^ i_lo : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((25 : ℝ) / 100) + 2 := by
    have h1 : 2 ^ i_lo ≤ 2 * N_lo := by
      have hi1 : 1 ≤ i_lo := Nat.clog_pos (by norm_num : 1 < 2) (by omega)
      have hlt : 2 ^ (i_lo - 1) < N_lo :=
        (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (by omega)
      have hpow : 2 ^ i_lo = 2 * 2 ^ (i_lo - 1) := by
        calc 2 ^ i_lo = 2 ^ ((i_lo - 1) + 1) := by congr 1; omega
          _ = 2 * 2 ^ (i_lo - 1) := by rw [pow_succ]; ring
      omega
    have h2 : (N_lo : ℝ) < (X : ℝ) ^ ((25 : ℝ) / 100) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1R : ((2 ^ i_lo : ℕ) : ℝ) ≤ 2 * (N_lo : ℝ) := by exact_mod_cast h1
    linarith only [h1R, h2]
  have h2ihi_le : ((2 ^ i_hi : ℕ) : ℝ) ≤ (X : ℝ) ^ ((46 : ℝ) / 100) := by
    have hNhi_ne : N_hi ≠ 0 := by
      have h1 : (1 : ℝ) ≤ (X : ℝ) ^ ((46 : ℝ) / 100) := Real.one_le_rpow hX1R (by norm_num)
      have : 1 ≤ N_hi := Nat.le_floor h1
      omega
    exact (by exact_mod_cast Nat.pow_log_le_self 2 hNhi_ne : ((2 ^ i_hi : ℕ) : ℝ) ≤ (N_hi : ℝ)).trans
      (Nat.floor_le (by positivity))
  have h2ihi_succ_gt : (X : ℝ) ^ ((46 : ℝ) / 100) < ((2 ^ (i_hi + 1) : ℕ) : ℝ) := by
    have h1 : (X : ℝ) ^ ((46 : ℝ) / 100) < (N_hi : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : N_hi < 2 ^ (i_hi + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N_hi
    have h2R : (N_hi : ℝ) + 1 ≤ ((2 ^ (i_hi + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : N_hi + 1 ≤ 2 ^ (i_hi + 1))
    linarith only [h1, h2R]
  have hilo_ge1 : 1 ≤ i_lo := Nat.clog_pos (by norm_num : 1 < 2) (by omega)
  have hilo_le_hi : i_lo ≤ i_hi := by
    by_contra hlt; push Not at hlt
    have hpow : 2 ^ (i_hi + 1) ≤ 2 ^ i_lo := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpowR : ((2 ^ (i_hi + 1) : ℕ) : ℝ) ≤ ((2 ^ i_lo : ℕ) : ℝ) := by exact_mod_cast hpow
    have hgap : 2 * (X : ℝ) ^ ((25 : ℝ) / 100) + 2 < (X : ℝ) ^ ((46 : ℝ) / 100) := by
      have h1 : (X : ℝ) ^ ((25 : ℝ) / 100) * (X : ℝ) ^ ((21 : ℝ) / 100) = (X : ℝ) ^ ((46 : ℝ) / 100) := by
        rw [← Real.rpow_add hXpos]; congr 1; norm_num
      have h2 : (4 : ℝ) ≤ (X : ℝ) ^ ((21 : ℝ) / 100) :=
        (by linarith only [hX001_big] : (4 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000)).trans
          (Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num))
      nlinarith only [h1, h2, hX25_big]
    linarith only [h2ihi_succ_gt, hpowR, h2ilo_le, hgap]
  have hP1m1_ge : (X : ℝ) ^ ((1 : ℝ) / 4) / 8 ≤ ((boxP1 X - 1 : ℕ) : ℝ) := by
    have hX14 : (1000000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
      hX001_big.trans (Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num))
    have hP1_ge1 : 1 ≤ boxP1 X := by have := box_params_ge hX100; omega
    have hcast : ((boxP1 X - 1 : ℕ) : ℝ) = (boxP1 X : ℝ) - 1 := Nat.cast_sub hP1_ge1
    rw [hcast]; unfold boxP1
    have h1 : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) / 4 - 1 ≤
        ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 : ℕ) : ℝ) := by
      have hdiv_r := Nat.div_add_mod (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))) 4
      have hmod_r := Nat.mod_lt (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))) (by norm_num : 0 < 4)
      have hR : (4 : ℝ) * ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 : ℕ) : ℝ) + 4 ≥
          (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) := by exact_mod_cast (by omega : _)
      linarith only [hR]
    have hfl := Nat.sub_one_lt_floor ((X : ℝ) ^ ((1 : ℝ) / 4))
    linarith only [h1, hfl, hX14]
  have hP1m1_4 : (X : ℝ) / 4096 ≤ ((boxP1 X - 1 : ℕ) : ℝ) ^ 4 := by
    have h4 := pow_le_pow_left₀ (by positivity) hP1m1_ge 4
    have hX4 : ((X : ℝ) ^ ((1 : ℝ) / 4) / 8) ^ 4 = (X : ℝ) / 4096 := by
      rw [div_pow, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hXpos.le]; norm_num
    linarith only [h4, hX4]
  have h2ilo_D_le : ((2 ^ i_lo : ℕ) : ℝ) * (D : ℝ) < ((boxP1 X - 1 : ℕ) : ℝ) ^ 4 := by
    have h1 : ((2 ^ i_lo : ℕ) : ℝ) ≤ 3 * (X : ℝ) ^ ((25 : ℝ) / 100) := by linarith only [h2ilo_le, hX25_big]
    have h2 : ((2 ^ i_lo : ℕ) : ℝ) * (D : ℝ) ≤ 3 * (X : ℝ) ^ ((99 : ℝ) / 100) := by
      have hprod : (X : ℝ) ^ ((25 : ℝ) / 100) * (X : ℝ) ^ ((74 : ℝ) / 100) = (X : ℝ) ^ ((99 : ℝ) / 100) := by
        rw [← Real.rpow_add hXpos]; congr 1; norm_num
      calc ((2 ^ i_lo : ℕ) : ℝ) * (D : ℝ)
          ≤ (3 * (X : ℝ) ^ ((25 : ℝ) / 100)) * (X : ℝ) ^ ((74 : ℝ) / 100) :=
            mul_le_mul h1 hD_le_rpow (Nat.cast_nonneg _) (by positivity)
        _ = 3 * (X : ℝ) ^ ((99 : ℝ) / 100) := by rw [mul_assoc, hprod]
    have h3 : 3 * (X : ℝ) ^ ((99 : ℝ) / 100) < (X : ℝ) / 4096 := by
      have hgap : (20000 : ℝ) < (X : ℝ) ^ ((1 : ℝ) / 100) :=
        lt_of_lt_of_le (by linarith only [hX001_big] : (20000 : ℝ) < (X : ℝ) ^ ((1 : ℝ) / 1000))
          (Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num))
      have hm : (X : ℝ) ^ ((99 : ℝ) / 100) * (X : ℝ) ^ ((1 : ℝ) / 100) = (X : ℝ) := by
        rw [← Real.rpow_add hXpos]; norm_num
      nlinarith only [hgap, hm, Real.rpow_pos_of_pos hXpos ((99 : ℝ) / 100)]
    linarith only [h2, h3, hP1m1_4]
  set β : ℕ → ℝ := fun d => if d ∈ S then (if 0 ≤ err d then 1 else -1) else 0
  have hβ_le : ∀ r, |β r| ≤ 1 := fun r => by dsimp only [β]; split_ifs <;> norm_num
  have hβ_supp : ∀ r, r ∉ S → β r = 0 := fun r hr => by dsimp only [β]; exact ite_eq_right hr
  have hS_abs_eq : (∑ d ∈ S, |err d|) = ∑ d ∈ S, β d * err d := by
    refine Finset.sum_congr rfl fun d hd => ?_
    dsimp only [β]; rw [ite_eq_left hd]
    by_cases h0 : 0 ≤ err d
    · rw [ite_eq_left h0, abs_of_nonneg h0, one_mul]
    · rw [ite_eq_right h0, abs_of_neg (not_le.mp h0)]; ring
  have herr_decomp : ∀ d ∈ S,
      err d =
      (∑ i ∈ Finset.Icc i_lo i_hi,
        ((∑ m ∈ Finset.Icc (2 ^ i) (2 * 2 ^ i),
            if 2 ≤ m * d ∧ m * d ≤ X then (boxRoughCount X z₀ (m * d) : ℝ) else 0) -
          ((rho d : ℝ) / (2 * (d : ℝ))) * annulusBoxIntegral X z₀ H (2 ^ i) d)) -
      ((rho d : ℝ) / (d : ℝ)) * ((boxRoughs X z₀).card : ℝ) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdD, hd_gt⟩
    have hmod := mem_oddSqfModuli_iff3.mp hdD
    have hd_le_DR : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast hmod.2.1
    have hlo_R : ((2 ^ i_lo : ℕ) : ℝ) * (d : ℝ) ≤ ((boxP1 X - 1 : ℕ) : ℝ) ^ 4 :=
      (mul_le_mul_of_nonneg_left hd_le_DR (Nat.cast_nonneg _)).trans h2ilo_D_le.le
    have hlo_N : 2 ^ i_lo * d < (boxP1 X) ^ 4 := by
      have hP1_1 : 1 ≤ boxP1 X := by have := box_params_ge hX100; omega
      have hlt_pow : ((boxP1 X - 1 : ℕ) : ℝ) ^ 4 < (boxP1 X : ℝ) ^ 4 := by
        have hlt1 : ((boxP1 X - 1 : ℕ) : ℝ) < (boxP1 X : ℝ) := by exact_mod_cast (by omega : boxP1 X - 1 < boxP1 X)
        exact pow_lt_pow_left₀ hlt1 (Nat.cast_nonneg _) (by norm_num)
      have hR : ((2 ^ i_lo * d : ℕ) : ℝ) < ((boxP1 X ^ 4 : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow (boxP1 X) 4]; exact lt_of_le_of_lt hlo_R hlt_pow
      exact_mod_cast hR
    have hX_lt_hi : X < 2 ^ (i_hi + 1) * d := by
      have hd_gt_R : (X : ℝ) ^ ((54 : ℝ) / 100) < (d : ℝ) := by
        have h1 : (X : ℝ) ^ ((54 : ℝ) / 100) < (D₀ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (D₀ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : D₀ + 1 ≤ d)
        linarith only [h1, h2]
      have hmul : (X : ℝ) ^ ((46 : ℝ) / 100) * (X : ℝ) ^ ((54 : ℝ) / 100) = (X : ℝ) := by
        rw [← Real.rpow_add hXpos]; norm_num
      have hR : (X : ℝ) < ((2 ^ (i_hi + 1) * d : ℕ) : ℝ) := by
        rw [Nat.cast_mul, ← hmul]
        exact mul_lt_mul'' h2ihi_succ_gt hd_gt_R (by positivity) (by positivity)
      exact_mod_cast hR
    have hhi_R : (2 * (boxK X : ℝ)) ^ 2 + (boxP2 X : ℝ) ^ 4 ≤ ((2 ^ (i_hi + 1) : ℕ) : ℝ) * (d : ℝ) := by
      have hbox_le : (2 * (boxK X : ℝ)) ^ 2 + (boxP2 X : ℝ) ^ 4 ≤ (X : ℝ) := by
        have hK_le : (2 * (boxK X : ℝ)) ^ 2 ≤ (X : ℝ) / 4 := by
          have h1 : 2 * (2 * boxK X) ≤ Nat.sqrt X := by unfold boxK; omega
          have h2 : 2 * (boxK X : ℝ) ≤ Real.sqrt (X : ℝ) / 2 := by
            have hR : (2 : ℝ) * (2 * (boxK X : ℝ)) ≤ (Nat.sqrt X : ℝ) := by exact_mod_cast h1
            have hsq : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
              rw [Real.le_sqrt (Nat.cast_nonneg _) hXpos.le]
              exact_mod_cast (show (Nat.sqrt X) ^ 2 ≤ X by rw [sq]; exact Nat.sqrt_le X)
            linarith only [hR, hsq]
          have hsq := pow_le_pow_left₀ (by positivity) h2 2
          have h4 : (Real.sqrt (X : ℝ) / 2) ^ 2 = (X : ℝ) / 4 := by rw [div_pow, Real.sq_sqrt hXpos.le]; norm_num
          linarith only [hsq, h4]
        have hP2_le : (boxP2 X : ℝ) ^ 4 ≤ (X : ℝ) / 16 := by
          have h1 : (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / 2 := by
            unfold boxP2
            have h2 : (2 : ℝ) * ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 2 : ℕ) : ℝ) ≤
                (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) := by
              exact_mod_cast Nat.mul_div_le (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))) 2
            linarith only [h2, Nat.floor_le (show 0 ≤ (X : ℝ) ^ ((1 : ℝ) / 4) by positivity)]
          have h4 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 4
          have hX4 : ((X : ℝ) ^ ((1 : ℝ) / 4) / 2) ^ 4 = (X : ℝ) / 16 := by
            rw [div_pow, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hXpos.le]; norm_num
          linarith only [h4, hX4]
        linarith only [hK_le, hP2_le, hXpos]
      have hX_lt_R : (X : ℝ) < ((2 ^ (i_hi + 1) : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast hX_lt_hi
      linarith only [hbox_le, hX_lt_R]
    have hpart := boxRoughCount_dyadic_partition hX100 hz0_3 hmod.1 hilo_ge1 hlo_N hX_lt_hi
    have hann := sum_annulusBoxIntegral_eq_boxDensityUnit (z₀ := z₀) hX100 hH_1 h4H hmod.1 hilo_le_hi hlo_R hhi_R
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hann, ← hpart]
    dsimp only [err]; unfold boxRoughMainTerm; ring
  have hcard_blocks : ((Finset.Icc i_lo i_hi).card : ℝ) ≤ 3 * Real.log (X : ℝ) := by
    have h1 : (Finset.Icc i_lo i_hi).card ≤ i_hi + 1 := by rw [Nat.card_Icc]; omega
    have h2 : (i_hi : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
      have hpow : ((2 ^ i_hi : ℕ) : ℝ) ≤ (X : ℝ) :=
        h2ihi_le.trans ((Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num : (46 : ℝ) / 100 ≤ 1)).trans (Real.rpow_one _).le)
      have hlog := Real.log_le_log (by positivity) hpow
      push_cast at hlog; rwa [Real.log_pow] at hlog
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hihi_le : (i_hi : ℝ) ≤ 2 * Real.log (X : ℝ) := by nlinarith only [h2, hlog2]
    have h1R : ((Finset.Icc i_lo i_hi).card : ℝ) ≤ (i_hi : ℝ) + 1 := by exact_mod_cast h1
    linarith only [h1R, hihi_le, hlog1M]
  rw [hS_abs_eq, Finset.sum_congr rfl fun d hd => by rw [herr_decomp d hd, mul_sub], Finset.sum_sub_distrib]
  have hswap :
      (∑ d ∈ S, β d * ∑ i ∈ Finset.Icc i_lo i_hi,
        ((∑ m ∈ Finset.Icc (2 ^ i) (2 * 2 ^ i),
            if 2 ≤ m * d ∧ m * d ≤ X then (boxRoughCount X z₀ (m * d) : ℝ) else 0) -
          ((rho d : ℝ) / (2 * (d : ℝ))) * annulusBoxIntegral X z₀ H (2 ^ i) d)) =
      ∑ i ∈ Finset.Icc i_lo i_hi, ∑ d ∈ S, β d *
        ((∑ m ∈ Finset.Icc (2 ^ i) (2 * 2 ^ i),
            if 2 ≤ m * d ∧ m * d ≤ X then (boxRoughCount X z₀ (m * d) : ℝ) else 0) -
          ((rho d : ℝ) / (2 * (d : ℝ))) * annulusBoxIntegral X z₀ H (2 ^ i) d) := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  have hmain_part :
      (∑ d ∈ S, β d * ∑ i ∈ Finset.Icc i_lo i_hi,
        ((∑ m ∈ Finset.Icc (2 ^ i) (2 * 2 ^ i),
            if 2 ≤ m * d ∧ m * d ≤ X then (boxRoughCount X z₀ (m * d) : ℝ) else 0) -
          ((rho d : ℝ) / (2 * (d : ℝ))) * annulusBoxIntegral X z₀ H (2 ^ i) d)) ≤
      (3 * Real.log (X : ℝ)) *
        ((2 * Real.sqrt C_off + 10) * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2)) := by
    rw [hswap]
    calc _ ≤ ∑ i ∈ Finset.Icc i_lo i_hi,
            |∑ d ∈ S, β d *
              ((∑ m ∈ Finset.Icc (2 ^ i) (2 * 2 ^ i),
                  if 2 ≤ m * d ∧ m * d ≤ X then (boxRoughCount X z₀ (m * d) : ℝ) else 0) -
                ((rho d : ℝ) / (2 * (d : ℝ))) * annulusBoxIntegral X z₀ H (2 ^ i) d)| :=
          Finset.sum_le_sum fun _ _ => le_abs_self _
      _ ≤ ∑ _i ∈ Finset.Icc i_lo i_hi,
            ((2 * Real.sqrt C_off + 10) * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := Finset.mem_Icc.mp hi
          set M := 2 ^ i
          have hM1 : 1 ≤ M := Nat.one_le_pow i 2 (by norm_num)
          have hM_lo : (X : ℝ) ^ ((25 : ℝ) / 100) ≤ (M : ℝ) :=
            h2ilo_ge.trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hi'.1)
          have hM_hi : (M : ℝ) ≤ (X : ℝ) ^ ((46 : ℝ) / 100) :=
            (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hi'.2 : (M : ℝ) ≤ ((2 ^ i_hi : ℕ) : ℝ)).trans h2ihi_le
          have hM_le_X : M ≤ X := by
            have hR : (M : ℝ) ≤ (X : ℝ) :=
              hM_hi.trans ((Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num : (46 : ℝ) / 100 ≤ 1)).trans (Real.rpow_one _).le)
            exact_mod_cast hR
          have hL2M := hL2X M hM_lo hM_hi
          have hAd_nn : 0 ≤ C_diag * (X : ℝ) ^ ((1 : ℝ) / 1000) * boxRoughMainTerm X z₀ :=
            mul_nonneg (by positivity) (boxRoughMainTerm_nonneg X z₀)
          have hblk := dyadic_block_abs_sum_le (D := D) (D₀ := D₀) hX100 hz0_3 hH_1 h4H hM1 hM_le_X hG0_1 hD1 hD_le_X
            hCd_pos hdiv hAd_nn (by positivity) hL2M β hβ_le hβ_supp
          have hasym := dyadic_block_asymptotic_bound (D := D) hX100 hM1 hG0_1 hD_le_rpow hM_lo hM_hi
            hCd_pos hCdiag_pos hCoff_pos hlog_big hpowX hz0_ge hH_le hG0_ge hG0_le
          exact hblk.trans hasym
      _ = ((Finset.Icc i_lo i_hi).card : ℝ) *
            ((2 * Real.sqrt C_off + 10) * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * Real.log (X : ℝ)) *
            ((2 * Real.sqrt C_off + 10) * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hcard_blocks (by positivity)
  have hrem_part :
      -(∑ d ∈ S, β d * (((rho d : ℝ) / (d : ℝ)) * ((boxRoughs X z₀).card : ℝ))) ≤
      (Real.log (X : ℝ) + 1) ^ 2 * (X : ℝ) ^ ((1 : ℝ) / 4) := by
    have hR_le : ((boxRoughs X z₀).card : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
      have hsub : boxRoughs X z₀ ⊆ Finset.Icc 1 (boxP2 X) := fun b hb => by
        have hbI := Finset.mem_Icc.mp (mem_boxRoughs_iff.mp hb).1
        exact Finset.mem_Icc.mpr ⟨by have := (box_params_ge hX100).1; omega, hbI.2⟩
      have h1 : ((boxRoughs X z₀).card : ℝ) ≤ (boxP2 X : ℝ) := by
        exact_mod_cast ((Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega))
      have h2 : (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
        unfold boxP2
        exact (by exact_mod_cast Nat.div_le_self _ 2 : ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 2 : ℕ) : ℝ) ≤ _).trans
          (Nat.floor_le (by positivity))
      exact h1.trans h2
    have hrho_D : (∑ d ∈ S, (rho d : ℝ) / (d : ℝ)) ≤ (Real.log (X : ℝ) + 1) ^ 2 := by
      have hlogD_le : Real.log (D : ℝ) + 1 ≤ Real.log (X : ℝ) + 1 := by
        have hDp : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
        have hDX : (D : ℝ) ≤ (X : ℝ) := by exact_mod_cast hD_le_X
        linarith [Real.log_le_log hDp hDX]
      have hlogD_nn : 0 ≤ Real.log (D : ℝ) + 1 := by
        have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
        linarith [Real.log_nonneg this]
      calc ∑ d ∈ S, (rho d : ℝ) / (d : ℝ)
          ≤ ∑ d ∈ oddSqfModuli D, (rho d : ℝ) / (d : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ ≤ (Real.log (D : ℝ) + 1) ^ 2 := sum_rho_div_oddSqf_le hD1
        _ ≤ (Real.log (X : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hlogD_nn hlogD_le 2
    have hneg : -(∑ d ∈ S, β d * (((rho d : ℝ) / (d : ℝ)) * ((boxRoughs X z₀).card : ℝ))) ≤
        ∑ d ∈ S, ((rho d : ℝ) / (d : ℝ)) * ((boxRoughs X z₀).card : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun d _ => ?_
      have h1 : -β d ≤ 1 := by linarith only [(abs_le.mp (hβ_le d)).1]
      have hnn : 0 ≤ ((rho d : ℝ) / (d : ℝ)) * ((boxRoughs X z₀).card : ℝ) := by positivity
      nlinarith only [h1, hnn]
    calc _ ≤ ∑ d ∈ S, ((rho d : ℝ) / (d : ℝ)) * ((boxRoughs X z₀).card : ℝ) := hneg
      _ = (∑ d ∈ S, (rho d : ℝ) / (d : ℝ)) * ((boxRoughs X z₀).card : ℝ) := by rw [← Finset.sum_mul]
      _ ≤ (Real.log (X : ℝ) + 1) ^ 2 * (X : ℝ) ^ ((1 : ℝ) / 4) :=
          mul_le_mul hrho_D hR_le (Nat.cast_nonneg _) (by positivity)
  linarith only [hmain_part, hrem_part]

end AssemblyHelpers

/-- **Main Theorem (Type I level of distribution `X^(74/100)` from fixed-`z` Jacobi cancellation)**:
Under `FixedZJacobiCancellationProp`, the full Type I remainder for `boxRoughCount X z₀`
(with `z₀ = floor ((log X)^30)`) up to `D = floor (X^(74/100))` is bounded by
`boxRoughMainTerm X z₀ / (log X)^3` for all sufficiently large `X`. -/
theorem boxRoughCount_typeI_74_of_jacobi (hJacobi : FixedZJacobiCancellationProp) :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
      let D := Nat.floor ((X : ℝ) ^ ((74 : ℝ) / 100))
      (∑ d ∈ oddSqfModuli D,
        |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughCount X z₀ n : ℕ) : ℝ) -
          ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀|) ≤
        boxRoughMainTerm X z₀ / (Real.log (X : ℝ)) ^ 3 := by
  obtain ⟨X_J, hXJ, hJac_all⟩ := hJacobi
  obtain ⟨X_54, hX54, h54_all⟩ := boxRoughCount_typeI_54_full
  obtain ⟨X_M, hXM, hmain_ge⟩ := eventually_boxRoughMainTerm_ge
  obtain ⟨X_L2, C_diag, C_off, hXL2, hCdiag_pos, hCoff_pos, hL2_all⟩ := disp_L2_sum_le
  obtain ⟨X_off, hXoff, hoff25⟩ := eventually_posOffdiagBoundTerm_small_25
  obtain ⟨Cd, hCd_pos, hdiv⟩ := divisor_card_le_rpow (ε := (1 : ℝ) / 20) (by norm_num)
  obtain ⟨X_pw, hXpw, hpow_small⟩ :=
    eventually_mul_log_add_one_pow_le_rpow 1000000 200 (by norm_num : (0 : ℝ) < (1 : ℝ) / 1000)
  set L_thresh : ℝ :=
    max (max 1000000 (max (10000 * Cd) (max (10000 * C_diag) (10000 * C_off))))
      ((12 * Real.sqrt C_off + 100) ^ 4)
  have hev_log : ∀ᶠ X : ℕ in Filter.atTop, L_thresh ≤ Real.log (X : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop L_thresh)
  rw [Filter.eventually_atTop] at hev_log
  rcases hev_log with ⟨X_log, hXlog⟩
  set X₀ : ℕ := max (max (max X_J X_54) (max X_M X_L2)) (max (max X_off X_pw) (max X_log 100000))
  refine ⟨X₀, le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _), fun X hX => ?_⟩
  dsimp only
  have hX_J : X_J ≤ X := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hX
  have hX_54 : X_54 ≤ X := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hX
  have hX_M : X_M ≤ X := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hX
  have hX_L2 : X_L2 ≤ X := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hX
  have hX_off : X_off ≤ X := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hX
  have hX_pw : X_pw ≤ X := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hX
  have hX_log : X_log ≤ X := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hX
  have hX100 : 100000 ≤ X := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlog_ge : L_thresh ≤ Real.log (X : ℝ) := hXlog X hX_log
  have hlog_big : max 1000000 (max (10000 * Cd) (max (10000 * C_diag) (10000 * C_off))) ≤ Real.log (X : ℝ) :=
    le_trans (le_max_left _ _) hlog_ge
  have hlog1M : (1000000 : ℝ) ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlog_big
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith only [hlog1M]
  have hpowX := hpow_small X hX_pw
  have h200_ge1 : (1 : ℝ) ≤ (Real.log (X : ℝ) + 1) ^ 200 := one_le_pow₀ (by linarith only [hlog1M])
  have hX001_big : (1000000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000) :=
    (le_mul_of_one_le_right (by norm_num) h200_ge1).trans hpowX
  set z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
  set D₀ := Nat.floor ((X : ℝ) ^ ((54 : ℝ) / 100))
  set D := Nat.floor ((X : ℝ) ^ ((74 : ℝ) / 100))
  rcases h54_all X hX_54 with ⟨hD0_1, h54_bd⟩
  rcases hoff25 X hX_off with ⟨hz0_3, _, hH_1, h4H, _, _⟩
  have hM_ge := hmain_ge X hX_M
  have hJacX := hJac_all X hX_J
  have hL2X := hL2_all X hX_L2
  dsimp only at h54_bd hM_ge hJacX hL2X
  have hD0_le_D : D₀ ≤ D :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num))
  -- Split `oddSqfModuli D` into `d <= D₀` and `D₀ < d`
  set err : ℕ → ℝ := fun d =>
    ((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughCount X z₀ n : ℕ) : ℝ) -
      ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀
  set S := (oddSqfModuli D).filter (fun d => D₀ < d)
  have hsplit_D :
      (∑ d ∈ oddSqfModuli D, |err d|) =
      (∑ d ∈ oddSqfModuli D₀, |err d|) + (∑ d ∈ S, |err d|) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (oddSqfModuli D) (fun d => d ≤ D₀) (fun d => |err d|)).symm
    rw [h1]; congr 1
    · refine Finset.sum_congr (by
        ext d; simp only [Finset.mem_filter, mem_oddSqfModuli_iff3]
        constructor
        · rintro ⟨⟨h1, _, h3, h4⟩, hle⟩; exact ⟨h1, hle, h3, h4⟩
        · rintro ⟨h1, hle, h3, h4⟩; exact ⟨⟨h1, hle.trans hD0_le_D, h3, h4⟩, hle⟩) fun _ _ => rfl
    · refine Finset.sum_congr (by ext d; simp only [S, Finset.mem_filter, not_le]) fun _ _ => rfl
  have hS_bound :
      (∑ d ∈ S, |err d|) ≤
      (3 * Real.log (X : ℝ)) *
        ((2 * Real.sqrt C_off + 10) * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2)) +
      (Real.log (X : ℝ) + 1) ^ 2 * (X : ℝ) ^ ((1 : ℝ) / 4) :=
    large_moduli_typeI_err_le hX100 hCd_pos hCdiag_pos hCoff_pos hdiv hlog_big hpowX
      hz0_3 hH_1 h4H hD0_1 (fun M hM_lo hM_hi => hL2X M hM_lo hM_hi (hJacX M hM_lo hM_hi))
  -- Final comparison against `boxRoughMainTerm X z₀ / (log X)^3 >= X^(3/4) / (log X)^(13/4)`
  have htot_err :
      (∑ d ∈ oddSqfModuli D, |err d|) ≤
      (6 * Real.sqrt C_off + 32) * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((7 : ℝ) / 2) := by
    rw [hsplit_D]
    have hA : (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 10 ≤
        (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((7 : ℝ) / 2) := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      rw [← Real.rpow_natCast _ 10]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hlog1M]) (by norm_num)
    have hB : (3 * Real.log (X : ℝ)) *
          ((2 * Real.sqrt C_off + 10) * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2)) =
        (6 * Real.sqrt C_off + 30) * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((7 : ℝ) / 2) := by
      have hlog_split : (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2) =
          Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ ((7 : ℝ) / 2) := by
        calc (Real.log (X : ℝ)) ^ ((9 : ℝ) / 2)
            = (Real.log (X : ℝ)) ^ (1 : ℝ) * (Real.log (X : ℝ)) ^ ((7 : ℝ) / 2) := by
                rw [← Real.rpow_add hlog_pos]; norm_num
          _ = Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ ((7 : ℝ) / 2) := by rw [Real.rpow_one]
      have hlog_ne : Real.log (X : ℝ) ≠ 0 := hlog_pos.ne'
      rw [hlog_split]; field_simp [hlog_ne]; ring
    have hC : (Real.log (X : ℝ) + 1) ^ 2 * (X : ℝ) ^ ((1 : ℝ) / 4) ≤
        (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((7 : ℝ) / 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hlog_bd : (Real.log (X : ℝ) + 1) ^ 2 * (Real.log (X : ℝ)) ^ ((7 : ℝ) / 2) ≤
          (Real.log (X : ℝ) + 1) ^ 200 := by
        have h1 : (Real.log (X : ℝ)) ^ ((7 : ℝ) / 2) ≤ (Real.log (X : ℝ) + 1) ^ 4 := by
          have ha : (Real.log (X : ℝ)) ^ ((7 : ℝ) / 2) ≤ (Real.log (X : ℝ) + 1) ^ ((7 : ℝ) / 2) :=
            Real.rpow_le_rpow hlog_pos.le (by linarith only []) (by norm_num)
          have hb : (Real.log (X : ℝ) + 1) ^ ((7 : ℝ) / 2) ≤ (Real.log (X : ℝ) + 1) ^ (4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hlog1M]) (by norm_num)
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hb
          exact ha.trans hb
        have h2 : (Real.log (X : ℝ) + 1) ^ 2 * (Real.log (X : ℝ) + 1) ^ 4 = (Real.log (X : ℝ) + 1) ^ 6 := by ring
        have h3 : (Real.log (X : ℝ) + 1) ^ 6 ≤ (Real.log (X : ℝ) + 1) ^ 200 :=
          pow_le_pow_right₀ (by linarith only [hlog1M]) (by norm_num)
        have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg (Real.log (X : ℝ) + 1))
        exact hmul.trans (h2.le.trans h3)
      have hX_half : (Real.log (X : ℝ) + 1) ^ 200 ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
        ((le_mul_of_one_le_left (pow_nonneg (by linarith only [hlog1M]) 200) (by norm_num : (1 : ℝ) ≤ 1000000)).trans hpowX).trans
          (Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num))
      have hX34 : (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 4) = (X : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hXpos]; norm_num
      calc (Real.log (X : ℝ) + 1) ^ 2 * (X : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (X : ℝ)) ^ ((7 : ℝ) / 2)
          = ((Real.log (X : ℝ) + 1) ^ 2 * (Real.log (X : ℝ)) ^ ((7 : ℝ) / 2)) * (X : ℝ) ^ ((1 : ℝ) / 4) := by ring
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right (hlog_bd.trans hX_half) (by positivity)
        _ = (X : ℝ) ^ ((3 : ℝ) / 4) := hX34
    have hsum_eq :
        (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((7 : ℝ) / 2) +
        (6 * Real.sqrt C_off + 30) * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((7 : ℝ) / 2) +
        (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((7 : ℝ) / 2) =
        (6 * Real.sqrt C_off + 32) * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((7 : ℝ) / 2) := by ring
    have h54_bd' : (∑ d ∈ oddSqfModuli D₀, |err d|) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 10 := h54_bd
    linarith only [h54_bd', hS_bound, hA, hB, hC, hsum_eq]
  have hfinal_cmp :
      (6 * Real.sqrt C_off + 32) * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((7 : ℝ) / 2) ≤
      boxRoughMainTerm X z₀ / (Real.log (X : ℝ)) ^ 3 := by
    have hlog14 : 6 * Real.sqrt C_off + 32 ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) := by
      have hge4 : (12 * Real.sqrt C_off + 100) ^ 4 ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlog_ge
      have h1 := Real.rpow_le_rpow (by positivity) hge4 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1; linarith only [h1, Real.sqrt_nonneg C_off]
    have hden_split : (Real.log (X : ℝ)) ^ ((7 : ℝ) / 2) =
        (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) * ((Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) * (Real.log (X : ℝ)) ^ 3) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_add hlog_pos, ← Real.rpow_add hlog_pos]; congr 1; norm_num
    have h1 : (6 * Real.sqrt C_off + 32) * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((7 : ℝ) / 2) ≤
        ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)) / (Real.log (X : ℝ)) ^ 3 := by
      rw [div_div, hden_split, div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hlog14
        (show 0 ≤ (X : ℝ) ^ ((3 : ℝ) / 4) * ((Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) * (Real.log (X : ℝ)) ^ 3) by positivity)
      linarith only [hmul]
    exact h1.trans (div_le_div_of_nonneg_right hM_ge (by positivity))
  exact htot_err.trans hfinal_cmp

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
