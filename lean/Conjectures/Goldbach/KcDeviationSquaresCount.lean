import Mathlib
import Main
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.QuarticSquareSlice

/-!
Deviation count for the Goldbach formula along the squares 2 x^2 (two-sided, with the
relative threshold), by the circle method with a fourth-moment (additive energy) duality.

Plan.  For a scale X = 2 Y^2 let F be the damped von Mangoldt series and V the piecewise
major-arc model with cutoff Q of size X^(1/4).  The n-th coefficient of (F - V)(F + V) is
exp(-n/X) (Lambda * Lambda)(n) minus the model coefficient, and the model coefficient is
n exp(-n/X) S(n) up to X^(7/8+eta).  A deviation |R(n) - n S(n)| > theta n therefore forces a
coefficient of size theta X / 32.  Summing over the bad n = 2 x^2 and dualising,
(sum of norms)^4 <= (energy of F+V)^2 * sup|F-V|^2 * energy of F-V * additive energy of the
bad set, and squares have additive energy at most Y^delta |B|^2 by the divisor bound.
-/

-- @@ defs
namespace KcSq

/-- Prime weight: log p on primes, zero elsewhere. -/
noncomputable def kW (p : ℕ) : ℝ := if Nat.Prime p then Real.log (p : ℝ) else 0

/-- Twin-prime local factor. -/
noncomputable def kTwin (p : ℕ) : ℝ := if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1

/-- Twin-prime constant as an infinite product over all naturals. -/
noncomputable def kC2 : ℝ := ∏' p : ℕ, kTwin p

/-- Truncated twin product through P. -/
noncomputable def kC2P (P : ℕ) : ℝ := ∏ p ∈ Finset.range (P+1), kTwin p

/-- Weighted count of ordered prime pairs with sum n. -/
noncomputable def kR (n : ℕ) : ℝ := ∑ p ∈ Finset.range (n+1), kW p * kW (n-p)

/-- Singular series. -/
noncomputable def kS (n : ℕ) : ℝ :=
  2 * kC2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)

/-- The members x of s whose target 2 x^2 deviates by more than the relative threshold. -/
noncomputable def kBadSet (ϑ : ℝ) (s : Finset ℕ) : Finset ℕ :=
  s.filter (fun x : ℕ =>
    |kR (2 * x ^ 2) - ((2 * x ^ 2 : ℕ) : ℝ) * kS (2 * x ^ 2)| > 2 * ϑ * (x : ℝ) ^ 2)

theorem mem_kBadSet {ϑ : ℝ} {s : Finset ℕ} {x : ℕ} :
    x ∈ kBadSet ϑ s ↔ x ∈ s ∧
      |kR (2 * x ^ 2) - ((2 * x ^ 2 : ℕ) : ℝ) * kS (2 * x ^ 2)| > 2 * ϑ * (x : ℝ) ^ 2 :=
  Finset.mem_filter

theorem kBadSet_subset (ϑ : ℝ) (s : Finset ℕ) : kBadSet ϑ s ⊆ s :=
  Finset.filter_subset _ _

/-- The damped von Mangoldt exponential series at scale X. -/
noncomputable def kF (X : ℝ) : AddCircle (1:ℝ) → ℂ :=
  GoldbachDensityCircle.positiveFrequencySeries (GoldbachDensityCircle.mangoldtWeight X)

/-- The piecewise major-arc model at scale X with denominator and width cutoff Q. -/
noncomputable def kV (X : ℝ) (Q : ℕ) : AddCircle (1:ℝ) → ℂ :=
  GoldbachDensityCircle.arcModel X (Q:ℝ) Q (GoldbachDensity.majorProfile X)

/-- Trigonometric polynomial with negative frequencies in T and coefficients u. -/
noncomputable def kPoly (T : Finset ℕ) (u : ℕ → ℂ) (t : AddCircle (1:ℝ)) : ℂ :=
  ∑ n ∈ T, u n * fourier (-(n:ℤ)) t

/-- Additive energy: the number of quadruples in T with a + b = c + d. -/
def addEnergy (T : Finset ℕ) : ℕ :=
  (((T ×ˢ T) ×ˢ (T ×ˢ T)).filter
    (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card

/-! Proved shared facts (library packaging, no gaps): the trigonometric polynomial is
continuous and bounded, the two circle functions are square integrable, the coefficient
formula for (F - V)(F + V), and the arc estimates under the Riemann hypothesis for
Dirichlet characters. -/

theorem integral_fourier_eq (k : ℤ) :
    ∫ t : AddCircle (1:ℝ), fourier k t ∂AddCircle.haarAddCircle = if k = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := (1:ℝ)) k) 0
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul] at h
  rw [h]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk, eq_comm]

theorem kPoly_continuous (T : Finset ℕ) (u : ℕ → ℂ) : Continuous (kPoly T u) := by
  unfold kPoly
  exact continuous_finsetSum _ (fun n _ => continuous_const.mul (fourier (-(n:ℤ))).continuous)

theorem kPoly_norm_le (T : Finset ℕ) (u : ℕ → ℂ) (hu : ∀ n ∈ T, ‖u n‖ ≤ 1)
    (t : AddCircle (1:ℝ)) : ‖kPoly T u t‖ ≤ (T.card : ℝ) := by
  unfold kPoly
  calc ‖∑ n ∈ T, u n * fourier (-(n:ℤ)) t‖
      ≤ ∑ n ∈ T, ‖u n * fourier (-(n:ℤ)) t‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ T, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        rw [norm_mul]
        have h1 : ‖fourier (-(n:ℤ)) t‖ = 1 := by simp
        rw [h1, mul_one]
        exact hu n hn
    _ = (T.card : ℝ) := by simp

theorem kF_continuous {X : ℝ} (hX : 1 ≤ X) : Continuous (kF X) :=
  GoldbachDensityCircle.series_continuous (GoldbachDensityCircle.mangoldtWeight_summable hX)

theorem kF_memLp {X : ℝ} (hX : 1 ≤ X) :
    MeasureTheory.MemLp (kF X) 2 AddCircle.haarAddCircle :=
  (kF_continuous hX).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem kV_memLp {X : ℝ} (hX : 0 < X) (Q : ℕ) :
    MeasureTheory.MemLp (kV X Q) 2 AddCircle.haarAddCircle :=
  GoldbachDensityCircle.arcModel_memLp X (Q:ℝ) Q _ (GoldbachDensity.majorProfile_continuous hX) 2

theorem coeff_diff {X : ℝ} (hX : 1 ≤ X) (Q n : ℕ) (hs : 2 * (Q:ℝ) * Q < X) :
    fourierCoeff (fun t => (kF X t - kV X Q t) * (kF X t + kV X Q t)) (n:ℤ) =
      ((Real.exp (-(n:ℝ)/X) * GoldbachDensityTransfer.mangoldtConvolution n : ℝ) : ℂ) -
        GoldbachDensity.majorArcCoefficient X Q n := by
  have hp : 0 < X := by linarith
  have hF := kF_memLp hX
  have hV := kV_memLp hp Q
  have hint (W : AddCircle (1:ℝ) → ℂ) (hW : MeasureTheory.MemLp W 2 AddCircle.haarAddCircle) :
      MeasureTheory.Integrable (fun t => W t ^ 2) AddCircle.haarAddCircle := by
    simpa only [pow_two, Pi.mul_apply] using
      (MeasureTheory.memLp_one_iff_integrable.mp
        (hW.fun_mul hW : MeasureTheory.MemLp (fun t => W t * W t) 1 AddCircle.haarAddCircle))
  have hfun : (fun t => (kF X t - kV X Q t) * (kF X t + kV X Q t)) =
      (fun t => (kF X t) ^ 2 - (kV X Q t) ^ 2) := by
    funext t; ring
  rw [hfun]
  have hsub : fourierCoeff (fun t => (kF X t) ^ 2 - (kV X Q t) ^ 2) (n:ℤ) =
      fourierCoeff (fun t => (kF X t) ^ 2) (n:ℤ) -
        fourierCoeff (fun t => (kV X Q t) ^ 2) (n:ℤ) := by
    simp only [fourierCoeff, smul_sub]
    exact MeasureTheory.integral_sub ((hint _ hF).fourier_smul _) ((hint _ hV).fourier_smul _)
  rw [hsub]
  have h1 := GoldbachDensityCircle.mangoldt_series_coefficient hX n
  have h2 := GoldbachDensity.arcModel_coeff_eq_majorArcCoefficient Q n hp hs
    (GoldbachDensity.majorProfile_continuous hp)
  unfold kF kV
  rw [h1, h2]
  rfl

theorem arc_package {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, 1 ≤ X₀ ∧
    ∀ X : ℝ, X₀ ≤ X → ∃ Q : ℕ, 2 ≤ Q ∧ 2 * (Q:ℝ) * Q < X ∧ X ≤ (Q:ℝ) ^ 4 ∧
      (∀ t, ‖kF X t - kV X Q t‖ ≤ C * X ^ (3/4 + η)) ∧
      (∫ t, ‖kF X t + kV X Q t‖ ^ 2 ∂AddCircle.haarAddCircle) ≤ C * X ^ (1 + η) ∧
      (∫ t, ‖kF X t - kV X Q t‖ ^ 2 ∂AddCircle.haarAddCircle) ≤ C * X ^ (1 + η) := by
  obtain ⟨L, hL, Hloc⟩ := GoldbachDensity.rational_arc_error LFunction_eq_zero_re hη
  obtain ⟨B, hB, Hminor⟩ := GoldbachDensity.minor_profile_bound hη
  obtain ⟨D, hD, Henergy⟩ := GoldbachDensity.combined_arc_energy hη
  obtain ⟨E, hE, Hmodel⟩ := GoldbachDensity.major_model_energy hη
  obtain ⟨X₁, hX₁, Hcut⟩ := GoldbachDensity.exists_arc_cutoffs 2
  refine ⟨(L + B) + D + (2 * D + 8 * E), by positivity, max 256 X₁,
    hX₁.trans (le_max_right _ _), ?_⟩
  intro X hXX
  have h256 : (256:ℝ) ≤ X := (le_max_left _ _).trans hXX
  have h1 : (1:ℝ) ≤ X := by linarith
  have hp : (0:ℝ) < X := by linarith
  obtain ⟨M, Q, hPQ, hQ, hQM, hMs, hs, hdir, hwidth, hpow, hsize⟩ :=
    Hcut X ((le_max_right _ _).trans hXX)
  have hQx : (Q:ℝ) ≤ X := ((Nat.cast_le.mpr hQM).trans hMs).trans
    (Real.sqrt_le_self_iff.mpr (Or.inr h1))
  have hr1 : (0:ℝ) < X ^ (3/4 + η) := Real.rpow_pos_of_pos hp _
  have hr2 : (0:ℝ) < X ^ (1 + η) := Real.rpow_pos_of_pos hp _
  have hsup := GoldbachDensityCircle.global_error_of_rational_approximations (kF X)
    (GoldbachDensity.majorProfile X) hp (Nat.cast_nonneg Q) hs (hQ.trans_le hQM) hQM hdir hwidth
    (show 0 ≤ B * X ^ (3/4 + η) from mul_nonneg hB.le hr1.le)
    (A := L * X ^ (3/4 + η))
    (fun i hi b hb => by
      obtain ⟨hq, hqM, _, ha⟩ := GoldbachDensityCircle.mem_majorArcIndices.mp hi
      exact Hloc X i b h256 hq ha ((Nat.cast_le.mpr hqM).trans hMs) hb)
    (fun i hi b _ hminor => by
      obtain ⟨hq, hqM, _, _⟩ := GoldbachDensityCircle.mem_majorArcIndices.mp hi
      exact Hminor hp hq hQ (((Nat.cast_le.mpr hqM).trans hMs).trans
        (Real.sqrt_le_self_iff.mpr (Or.inr h1))) hsize hminor)
  have hEn : (∫ t, ‖kF X t + kV X Q t‖ ^ 2 ∂AddCircle.haarAddCircle) ≤ D * X ^ (1 + η) :=
    Henergy X Q h1 hQ hQx hs
  have hMod : (∫ t, ‖kV X Q t‖ ^ 2 ∂AddCircle.haarAddCircle) ≤ E * X ^ (1 + η) :=
    Hmodel h1 (Nat.cast_nonneg Q) hQx hs
  have hF := kF_memLp h1
  have hV := kV_memLp hp Q
  have hSgL : MeasureTheory.MemLp (fun t => kF X t + kV X Q t) 2 AddCircle.haarAddCircle :=
    hF.add hV
  have hDL : MeasureTheory.MemLp (fun t => kF X t - kV X Q t) 2 AddCircle.haarAddCircle :=
    hF.sub hV
  have hSg' : MeasureTheory.Integrable (fun t => ‖kF X t + kV X Q t‖ ^ 2)
      AddCircle.haarAddCircle := hSgL.norm.integrable_sq
  have hV' : MeasureTheory.Integrable (fun t => ‖kV X Q t‖ ^ 2) AddCircle.haarAddCircle :=
    hV.norm.integrable_sq
  have hI : (∫ t, ‖kF X t - kV X Q t‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      ∫ t, (2 * ‖kF X t + kV X Q t‖ ^ 2 + 8 * ‖kV X Q t‖ ^ 2) ∂AddCircle.haarAddCircle := by
    apply MeasureTheory.integral_mono hDL.norm.integrable_sq
      ((hSg'.const_mul 2).add (hV'.const_mul 8))
    intro t
    change ‖kF X t - kV X Q t‖ ^ 2 ≤ 2 * ‖kF X t + kV X Q t‖ ^ 2 + 8 * ‖kV X Q t‖ ^ 2
    have he : kF X t - kV X Q t = (kF X t + kV X Q t) - 2 * kV X Q t := by ring
    have hn : ‖kF X t - kV X Q t‖ ≤ ‖kF X t + kV X Q t‖ + 2 * ‖kV X Q t‖ := by
      rw [he]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      simp
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith only [hsq, sq_nonneg (‖kF X t + kV X Q t‖ - 2 * ‖kV X Q t‖)]
  rw [MeasureTheory.integral_add (hSg'.const_mul 2) (hV'.const_mul 8),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hI
  refine ⟨Q, hPQ, hs, hpow, ?_, ?_, ?_⟩
  · intro t
    refine (hsup t).trans ?_
    have h3 : L * X ^ (3/4 + η) + B * X ^ (3/4 + η) = (L + B) * X ^ (3/4 + η) := by ring
    rw [h3]
    exact mul_le_mul_of_nonneg_right (by linarith) hr1.le
  · exact hEn.trans (mul_le_mul_of_nonneg_right (by linarith) hr2.le)
  · refine hI.trans ?_
    have h4 : 2 * (D * X ^ (1 + η)) + 8 * (E * X ^ (1 + η)) ≤
        ((L + B) + D + (2 * D + 8 * E)) * X ^ (1 + η) := by
      have h5 : 0 ≤ ((L + B) + D) * X ^ (1 + η) := by positivity
      nlinarith only [h5]
    linarith

-- @@ twin

/-- The factor 1 - 1/(n-1)^2 lies in (0, 1] for n at least 3. -/
theorem twin_factor_bounds (p : ℕ) (hp : 3 ≤ p) :
    0 < 1 - 1/((p : ℝ)-1)^2 ∧ 1 - 1/((p : ℝ)-1)^2 ≤ 1 := by
  have h3 : (3:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
  have h4 : (4:ℝ) ≤ ((p:ℝ)-1)^2 := by nlinarith
  constructor
  · have h5 : 1/((p : ℝ)-1)^2 ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) h4
    linarith
  · have h5 : 0 ≤ 1/((p : ℝ)-1)^2 := by positivity
    linarith

/-- Every twin factor lies in (0, 1]. -/
theorem twin_pos_le (p : ℕ) : 0 < kTwin p ∧ kTwin p ≤ 1 := by
  unfold kTwin
  split_ifs with h
  · exact twin_factor_bounds p h.2
  · exact ⟨one_pos, le_refl _⟩

/-- Every twin factor is at least 1 - 1/(n-1)^2. -/
theorem twin_ge_factor (N : ℕ) : 1 - 1/((N:ℝ)-1)^2 ≤ kTwin N := by
  unfold kTwin
  split_ifs with h
  · exact le_refl _
  · have h5 : 0 ≤ 1/((N:ℝ)-1)^2 := by positivity
    linarith

/-- The defect 1 - kTwin p is at most 4 / p^2. -/
theorem twin_defect_le (p : ℕ) : 1 - kTwin p ≤ 4 * (1 / (p:ℝ)^2) := by
  unfold kTwin
  split_ifs with h
  · have h3 : (3:ℝ) ≤ (p:ℝ) := by exact_mod_cast h.2
    have hp0 : (0:ℝ) < (p:ℝ)^2 := by positivity
    have hq0 : (0:ℝ) < ((p:ℝ)-1)^2 := by nlinarith
    have h5 : 1 / ((p:ℝ)-1)^2 ≤ 4 * (1/(p:ℝ)^2) := by
      rw [div_le_iff₀ hq0, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hp0]
      nlinarith
    linarith
  · have h5 : (0:ℝ) ≤ 4 * (1 / (p:ℝ)^2) := by positivity
    linarith

/-- The twin factors are multipliable. -/
theorem twin_multipliable : Multipliable kTwin := by
  have hs : Summable (fun p : ℕ => ‖(1 - kTwin p)‖) := by
    have hmaj : Summable (fun n : ℕ => 4 * (1 / (n:ℝ)^2)) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 4
    refine Summable.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => ?_) hmaj
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(twin_pos_le p).2])]
    exact twin_defect_le p
  have h := multipliable_one_sub_of_summable hs
  have he : (fun p : ℕ => 1 - (1 - kTwin p)) = kTwin := by
    funext p; ring
  rw [he] at h
  exact h

/-- The products over initial segments decrease. -/
theorem twin_prod_antitone : Antitone (fun n : ℕ => ∏ i ∈ Finset.range n, kTwin i) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [Finset.prod_range_succ]
  have hpos : 0 ≤ ∏ i ∈ Finset.range n, kTwin i :=
    Finset.prod_nonneg (fun i _ => (twin_pos_le i).1.le)
  exact mul_le_of_le_one_right hpos (twin_pos_le n).2

/-- The products over initial segments tend to the twin constant. -/
theorem twin_tendsto : Filter.Tendsto (fun n : ℕ => ∏ i ∈ Finset.range n, kTwin i)
    Filter.atTop (nhds kC2) :=
  twin_multipliable.hasProd.tendsto_prod_nat

/-- Telescoping lower bound for the tail product. -/
theorem twin_tail (P : ℕ) (hP : 2 ≤ P) (N : ℕ) (hN : P + 1 ≤ N) :
    ((P:ℝ)-1)/P * (((N:ℝ)-1)/((N:ℝ)-2)) ≤ ∏ i ∈ Finset.Ico (P+1) N, kTwin i := by
  have hP2 : (2:ℝ) ≤ (P:ℝ) := by exact_mod_cast hP
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self, Finset.prod_empty]
    push_cast
    have h1 : (P:ℝ) + 1 - 1 = P := by ring
    have h2 : (P:ℝ) + 1 - 2 = P - 1 := by ring
    rw [h1, h2]
    have hne : (P:ℝ) ≠ 0 := by linarith
    have hne2 : (P:ℝ) - 1 ≠ 0 := by linarith
    apply le_of_eq
    field_simp
  | succ N hN ih =>
    rw [Finset.prod_Ico_succ_top hN]
    have hN3 : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
    have hk := twin_ge_factor N
    have hprod : 0 ≤ ∏ i ∈ Finset.Ico (P+1) N, kTwin i :=
      Finset.prod_nonneg (fun i _ => (twin_pos_le i).1.le)
    have hfac : 0 ≤ 1 - 1/((N:ℝ)-1)^2 := (twin_factor_bounds N (by omega)).1.le
    have hne1 : (N:ℝ) - 1 ≠ 0 := by linarith
    have hne2 : (N:ℝ) - 2 ≠ 0 := by linarith
    have hne : (P:ℝ) ≠ 0 := by linarith
    calc ((P:ℝ)-1)/P * ((((N+1:ℕ):ℝ)-1)/(((N+1:ℕ):ℝ)-2))
        = (((P:ℝ)-1)/P * (((N:ℝ)-1)/((N:ℝ)-2))) * (1 - 1/((N:ℝ)-1)^2) := by
          push_cast
          have h1 : (N:ℝ) + 1 - 1 = N := by ring
          have h2 : (N:ℝ) + 1 - 2 = N - 1 := by ring
          rw [h1, h2]
          field_simp
          ring
      _ ≤ (∏ i ∈ Finset.Ico (P+1) N, kTwin i) * kTwin N := mul_le_mul ih hk hfac hprod

/-- For an odd prime p the factor is 1 - 1/(p-1)^2 with (p-1)^2 at least 4. -/
theorem kTwin_pos_le (p : ℕ) : 0 < kTwin p ∧ kTwin p ≤ 1 := by
  exact twin_pos_le p

/-- kTwin p = 1 - a p with 0 <= a p <= 4 / p^2, a summable majorant;
then multipliable_one_sub_of_summable. -/
theorem kTwin_multipliable : Multipliable kTwin := by
  exact twin_multipliable

/-- Proved: positivity of the truncated twin product. -/
theorem kC2P_pos (P : ℕ) : 0 < kC2P P :=
  Finset.prod_pos (fun p _ => (kTwin_pos_le p).1)

/-- The products over range N are antitone in N and tend to kC2
(HasProd.tendsto_prod_nat), so the limit is below every one of them. -/
theorem kC2_le_kC2P (P : ℕ) : kC2 ≤ kC2P P := by
  exact twin_prod_antitone.le_of_tendsto twin_tendsto (P + 1)

/-- For N > P the product over range N is kC2P P times the product over Ico (P+1) N, and
that product is at least 1 - sum 1/(i-1)^2 >= 1 - 1/(P-1) >= 1 - 2/P (telescoping bound
1/(i-1)^2 <= 1/(i-2) - 1/(i-1) for i >= 3).  Pass to the limit with ge_of_tendsto. -/
theorem kC2P_mul_le_kC2 (P : ℕ) (hP : 2 ≤ P) : kC2P P * (1 - 2 / (P:ℝ)) ≤ kC2 := by
  refine ge_of_tendsto twin_tendsto (Filter.eventually_atTop.mpr ⟨P + 1, fun N hN => ?_⟩)
  have hP2 : (2:ℝ) ≤ (P:ℝ) := by exact_mod_cast hP
  have hN3 : (P:ℝ) + 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hsplit := Finset.prod_range_mul_prod_Ico kTwin hN
  rw [← hsplit]
  change kC2P P * (1 - 2 / (P:ℝ)) ≤ kC2P P * ∏ i ∈ Finset.Ico (P+1) N, kTwin i
  refine mul_le_mul_of_nonneg_left ?_ (kC2P_pos P).le
  refine le_trans ?_ (twin_tail P hP N hN)
  have hP0 : (0:ℝ) < (P:ℝ) := by linarith
  have h1 : 1 - 2 / (P:ℝ) ≤ ((P:ℝ)-1)/P := by
    rw [sub_div, div_self hP0.ne']
    have h2 : 1 / (P:ℝ) ≤ 2 / (P:ℝ) := div_le_div_of_nonneg_right (by norm_num) hP0.le
    linarith
  have h3 : (1:ℝ) ≤ ((N:ℝ)-1)/((N:ℝ)-2) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h4 : (0:ℝ) ≤ ((P:ℝ)-1)/P := div_nonneg (by linarith) hP0.le
  calc 1 - 2 / (P:ℝ) ≤ ((P:ℝ)-1)/P := h1
    _ = ((P:ℝ)-1)/P * 1 := (mul_one _).symm
    _ ≤ ((P:ℝ)-1)/P * (((N:ℝ)-1)/((N:ℝ)-2)) := mul_le_mul_of_nonneg_left h3 h4

-- @@ singular

/-- Local step of the finite Euler product identity at an integer q >= 3. -/
theorem singular_local_step (n q : ℕ) (hn : 0 < n) (hq : 3 ≤ q) :
    (if q.Prime then 1 + GoldbachDensity.localTerm n q else 1) =
      kTwin q * (if q ∈ n.primeFactors.filter (fun p => 2 < p) then
        ((q : ℝ)-1)/((q : ℝ)-2) else 1) := by
  have hq' : (3:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
  have h1 : (q:ℝ) - 1 ≠ 0 := by linarith
  have h2 : (q:ℝ) - 2 ≠ 0 := by linarith
  have h2q : 2 < q := by omega
  by_cases hp : q.Prime
  · by_cases hd : q ∣ n
    · have hmem : q ∈ n.primeFactors.filter (fun p => 2 < p) :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, hn.ne'⟩, h2q⟩
      rw [ite_eq_left hp, ite_eq_left hmem, kTwin, ite_eq_left ⟨hp, h2q⟩, GoldbachDensity.localTerm, ite_eq_left hd]
      field_simp
      ring
    · have hmem : q ∉ n.primeFactors.filter (fun p => 2 < p) := fun h =>
        hd (Nat.mem_primeFactors.mp (Finset.mem_filter.mp h).1).2.1
      rw [ite_eq_left hp, ite_eq_right hmem, kTwin, ite_eq_left ⟨hp, h2q⟩, GoldbachDensity.localTerm, ite_eq_right hd]
      ring
  · have hmem : q ∉ n.primeFactors.filter (fun p => 2 < p) := fun h =>
      hp (Nat.mem_primeFactors.mp (Finset.mem_filter.mp h).1).1
    rw [ite_eq_right hp, ite_eq_right hmem, kTwin, ite_eq_right (fun h => hp h.1)]
    ring

/-- The finite Euler product identity with both products written over range (P+1). -/
theorem singular_range_identity (n P : ℕ) (hn : 0 < n) (he : Even n) (hP : 2 ≤ P) :
    ∏ p ∈ Finset.range (P+1), (if p.Prime then 1 + GoldbachDensity.localTerm n p else 1) =
      2 * kC2P P * ∏ p ∈ Finset.range (P+1),
        (if p ∈ n.primeFactors.filter (fun p => 2 < p) then ((p : ℝ)-1)/((p : ℝ)-2) else 1) := by
  induction P, hP using Nat.le_induction with
  | base =>
    have he' : 2 ∣ n := even_iff_two_dvd.mp he
    norm_num [kC2P, kTwin, Finset.prod_range_succ, GoldbachDensity.localTerm, he',
      Finset.mem_filter]
  | succ k hk ih =>
    have hstep := singular_local_step n (k+1) hn (by omega)
    have hC : kC2P (k+1) = kC2P k * kTwin (k+1) := by
      unfold kC2P
      rw [Finset.prod_range_succ]
    rw [Finset.prod_range_succ, ih, hstep, hC, Finset.prod_range_succ _ (k+1)]
    ring

/-- Bounds for one factor (p-1)/(p-2) at a prime p > P. -/
theorem singular_factor_bounds (p P : ℕ) (hP : 2 ≤ P) (hp : P < p) :
    1 ≤ ((p:ℝ)-1)/((p:ℝ)-2) ∧ ((p:ℝ)-1)/((p:ℝ)-2) ≤ 1 + 1/((P:ℝ)-1) := by
  have hP' : (2:ℝ) ≤ (P:ℝ) := by exact_mod_cast hP
  have hp' : (P:ℝ) + 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have h1 : (0:ℝ) < (P:ℝ) - 1 := by linarith
  have h2 : (0:ℝ) < (p:ℝ) - 2 := by linarith
  have he : ((p:ℝ)-1)/((p:ℝ)-2) = 1 + 1/((p:ℝ)-2) := by
    field_simp
    ring
  rw [he]
  constructor
  · have h3 : (0:ℝ) < 1/((p:ℝ)-2) := one_div_pos.mpr h2
    linarith
  · have h3 : 1/((p:ℝ)-2) ≤ 1/((P:ℝ)-1) := one_div_le_one_div_of_le h1 (by linarith)
    linarith

/-- The product over the prime factors above P lies between 1 and 1 + 14/P. -/
theorem singular_tail_bounds (n P : ℕ) (hP : 2 ≤ P)
    (hcard : ((n.primeFactors.filter (fun p => 2 < p)).filter (fun p => ¬ p ≤ P)).card ≤ 3) :
    1 ≤ ∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => ¬ p ≤ P),
        ((p : ℝ)-1)/((p : ℝ)-2) ∧
      ∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => ¬ p ≤ P),
        ((p : ℝ)-1)/((p : ℝ)-2) ≤ 1 + 14 / (P:ℝ) := by
  have hP' : (2:ℝ) ≤ (P:ℝ) := by exact_mod_cast hP
  have h1 : (0:ℝ) < (P:ℝ) - 1 := by linarith
  have hu0 : (0:ℝ) ≤ 1/((P:ℝ)-1) := (one_div_pos.mpr h1).le
  have hu1 : 1/((P:ℝ)-1) ≤ 1 := by
    rw [div_le_one h1]
    linarith
  have hu2 : 1/((P:ℝ)-1) ≤ 2/(P:ℝ) := by
    rw [div_le_div_iff₀ h1 (by linarith)]
    linarith
  have hmem : ∀ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => ¬ p ≤ P),
      P < p := by
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    omega
  constructor
  · exact Finset.one_le_prod₀ (fun p hp => (singular_factor_bounds p P hP (hmem p hp)).1)
  · have h := Finset.prod_le_prod₀
      (s := (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => ¬ p ≤ P))
      (f := fun p : ℕ => ((p : ℝ)-1)/((p : ℝ)-2)) (g := fun _ => 1 + 1/((P:ℝ)-1))
      (fun p hp => le_trans zero_le_one (singular_factor_bounds p P hP (hmem p hp)).1)
      (fun p hp => (singular_factor_bounds p P hP (hmem p hp)).2)
    rw [Finset.prod_const] at h
    have h3 : (1 + 1/((P:ℝ)-1)) ^
        ((n.primeFactors.filter (fun p => 2 < p)).filter (fun p => ¬ p ≤ P)).card ≤
        (1 + 1/((P:ℝ)-1)) ^ 3 := pow_le_pow_right₀ (by linarith) hcard
    have h4 : (1 + 1/((P:ℝ)-1)) ^ 3 ≤ 1 + 7 * (1/((P:ℝ)-1)) := by
      nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hu1),
        mul_nonneg (mul_nonneg hu0 hu0) (sub_nonneg.mpr hu1)]
    have h5 : 14 / (P:ℝ) = 7 * (2 / (P:ℝ)) := by ring
    rw [h5]
    linarith

/-- The real-number core of the comparison. -/
theorem singular_real_bound (c cP A τ P : ℝ) (hP : 2 ≤ P) (hcP : 0 < cP) (h1 : c ≤ cP)
    (h2 : cP * (1 - 2 / P) ≤ c) (hA : 0 ≤ A) (hτ1 : 1 ≤ τ) (hτ2 : τ ≤ 1 + 14 / P) :
    |2 * c * (A * τ) - 2 * cP * A| ≤ 14 / P * (2 * cP * A) := by
  have hv : 0 < 1 / P := one_div_pos.mpr (by linarith)
  have hv1 : 2 * (1 / P) ≤ 1 := by
    have h3 : 2 * (1 / P) = 2 / P := by ring
    rw [h3, div_le_one (by linarith)]
    exact hP
  have e2 : 2 / P = 2 * (1 / P) := by ring
  have e14 : 14 / P = 14 * (1 / P) := by ring
  rw [e2] at h2
  rw [e14] at hτ2 ⊢
  generalize 1 / P = v at hv hv1 h2 hτ2 ⊢
  have hc0 : 0 ≤ c := le_trans (mul_nonneg hcP.le (by linarith)) h2
  have hvc : 0 ≤ v * cP := (mul_pos hv hcP).le
  have key : |c * τ - cP| ≤ 14 * v * cP := by
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hτ1)]
    · nlinarith [mul_le_mul_of_nonneg_right h1 (le_trans zero_le_one hτ1),
        mul_le_mul_of_nonneg_left hτ2 hcP.le]
  have e : 2 * c * (A * τ) - 2 * cP * A = (2 * A) * (c * τ - cP) := by ring
  rw [e, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 * A)]
  calc 2 * A * |c * τ - cP| ≤ 2 * A * (14 * v * cP) :=
        mul_le_mul_of_nonneg_left key (by linarith)
    _ = 14 * v * (2 * cP * A) := by ring

/-- Finite Euler product identity.  The prime 2 divides n and contributes 1 + 1 = 2.  An odd
prime q <= P dividing n contributes 1 + 1/(q-1) = kTwin q * (q-1)/(q-2); an odd prime not
dividing n contributes 1 - 1/(q-1)^2 = kTwin q; other q have kTwin q = 1.  Induct on P from 2
with Nat.le_induction. -/
theorem finite_singular_identity (n P : ℕ) (hn : 0 < n) (he : Even n) (hP : 2 ≤ P) :
    ∏ p ∈ GoldbachDensity.primesThrough P, (1 + GoldbachDensity.localTerm n p) =
      2 * kC2P P *
        ∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ≤ P),
          ((p : ℝ)-1)/((p : ℝ)-2) := by
  have h1 : ∏ p ∈ GoldbachDensity.primesThrough P, (1 + GoldbachDensity.localTerm n p) =
      ∏ p ∈ Finset.range (P+1),
        (if p.Prime then 1 + GoldbachDensity.localTerm n p else 1) := by
    rw [GoldbachDensity.primesThrough, Finset.prod_filter]
  have h2 : (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ≤ P) =
      (Finset.range (P+1)).filter (fun p => p ∈ n.primeFactors.filter (fun p => 2 < p)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h, hp⟩
      exact ⟨by omega, h⟩
    · rintro ⟨hp, h⟩
      exact ⟨h, by omega⟩
  rw [h1, h2, Finset.prod_filter]
  exact singular_range_identity n P hn he hP

/-- (P+1)^card <= the product of those primes, which divides n <= P^4 < (P+1)^4. -/
theorem large_prime_factors_card (n P : ℕ) (hn : 0 < n) (hnP : n ≤ P ^ 4) :
    ((n.primeFactors.filter (fun p => 2 < p)).filter (fun p => ¬ p ≤ P)).card ≤ 3 := by
  have hsub : (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => ¬ p ≤ P) ⊆
      n.primeFactors := fun p hp =>
    Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hp)
  have h1 : (P+1) ^ ((n.primeFactors.filter (fun p => 2 < p)).filter (fun p => ¬ p ≤ P)).card ≤
      ∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => ¬ p ≤ P), p := by
    apply Finset.pow_card_le_prod
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    omega
  have h2 : ∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => ¬ p ≤ P), p ≤ n :=
    Nat.le_of_dvd hn ((Finset.prod_dvd_prod_of_subset _ n.primeFactors (fun p => p) hsub).trans
      (Nat.prod_primeFactors_dvd n))
  by_contra hc
  have hc' : 4 ≤ ((n.primeFactors.filter (fun p => 2 < p)).filter (fun p => ¬ p ≤ P)).card := by
    omega
  have h3 : (P+1) ^ 4 ≤
      (P+1) ^ ((n.primeFactors.filter (fun p => 2 < p)).filter (fun p => ¬ p ≤ P)).card :=
    Nat.pow_le_pow_right (by omega) hc'
  have h4 : P ^ 4 < (P+1) ^ 4 := Nat.pow_lt_pow_left (by omega) (by norm_num)
  omega

/-- Split the product in kS n at P.  By finite_singular_identity, kS n is the finite product
times kC2 / kC2P P (in [1 - 2/P, 1]) times the product over the at most three prime factors
q > P of (q-1)/(q-2), each in [1, 1 + 1/(P-1)].  So the ratio lies in [1 - 2/P, 1 + 14/P]. -/
theorem singular_compare (n P : ℕ) (hn : 0 < n) (he : Even n) (hP : 2 ≤ P) (hnP : n ≤ P ^ 4) :
    |kS n - ∏ p ∈ GoldbachDensity.primesThrough P, (1 + GoldbachDensity.localTerm n p)| ≤
      14 / (P:ℝ) * ∏ p ∈ GoldbachDensity.primesThrough P, (1 + GoldbachDensity.localTerm n p) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not
    (n.primeFactors.filter (fun p => 2 < p)) (fun p => p ≤ P)
    (fun p : ℕ => ((p : ℝ)-1)/((p : ℝ)-2))
  obtain ⟨hτ1, hτ2⟩ := singular_tail_bounds n P hP (large_prime_factors_card n P hn hnP)
  have hA : 0 ≤ ∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ≤ P),
      ((p : ℝ)-1)/((p : ℝ)-2) := by
    apply Finset.prod_nonneg
    intro p hp
    have h2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have h3 : (3:ℝ) ≤ (p:ℝ) := by exact_mod_cast h2
    apply div_nonneg <;> linarith
  rw [finite_singular_identity n P hn he hP]
  unfold kS
  rw [← hsplit]
  exact singular_real_bound kC2 (kC2P P) _ _ (P:ℝ) (by exact_mod_cast hP) (kC2P_pos P)
    (kC2_le_kC2P P) (kC2P_mul_le_kC2 P hP) hA hτ1 hτ2

-- @@ primepower

theorem primepower_kW_nonneg (k : ℕ) : 0 ≤ kW k := by
  unfold kW
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_lt.le)
  · exact le_rfl

theorem primepower_kW_le (k : ℕ) : kW k ≤ ArithmeticFunction.vonMangoldt k := by
  unfold kW
  split_ifs with h
  · exact (ArithmeticFunction.vonMangoldt_apply_prime h).ge
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem primepower_vm_le_log (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) :
    ArithmeticFunction.vonMangoldt k ≤ Real.log (n:ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simpa using Real.log_nonneg (show (1:ℝ) ≤ (n:ℝ) by exact_mod_cast hn)
  · exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast hk0) (by exact_mod_cast hk))

theorem primepower_np_sum (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), (ArithmeticFunction.vonMangoldt k - kW k) =
      Chebyshev.psi (n:ℝ) - Chebyshev.theta (n:ℝ) := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
  have hset : Finset.range (n+1) = insert 0 (Finset.Ioc 0 n) := by
    ext k; simp
  rw [hset, Finset.sum_insert (by simp)]
  have h0 : ArithmeticFunction.vonMangoldt 0 - kW 0 = 0 := by
    simp [kW, Nat.not_prime_zero]
  rw [h0, zero_add]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : k.Prime
  · simp [kW, h, ArithmeticFunction.vonMangoldt_apply_prime h]
  · simp [kW, h]

theorem primepower_np_sum_reflect (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), (ArithmeticFunction.vonMangoldt (n-k) - kW (n-k)) =
      Chebyshev.psi (n:ℝ) - Chebyshev.theta (n:ℝ) := by
  rw [← primepower_np_sum n]
  have h := Finset.sum_range_reflect
    (fun k : ℕ => ArithmeticFunction.vonMangoldt k - kW k) (n+1)
  simpa only [Nat.add_sub_cancel] using h

/-- Termwise, since 0 <= kW k <= vonMangoldt k. -/
theorem conv_sub_kR_nonneg (n : ℕ) :
    0 ≤ GoldbachDensityTransfer.mangoldtConvolution n - kR n := by
  unfold GoldbachDensityTransfer.mangoldtConvolution kR
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_nonneg
  intro k _
  exact sub_nonneg.mpr (mul_le_mul (primepower_kW_le k) (primepower_kW_le (n-k))
    (primepower_kW_nonneg _) ArithmeticFunction.vonMangoldt_nonneg)

/-- With np k = vonMangoldt k - kW k >= 0 one has
L k * L m - w k * w m = np k * L m + w k * np m <= log n * (np k + np m) for k + m = n, and
the sum of np over range (n+1) is psi n - theta n (Chebyshev.psi_sub_theta_eq_sum_not_prime). -/
theorem conv_sub_kR_le (n : ℕ) (hn : 1 ≤ n) :
    GoldbachDensityTransfer.mangoldtConvolution n - kR n ≤
      2 * Real.log (n:ℝ) * (Chebyshev.psi (n:ℝ) - Chebyshev.theta (n:ℝ)) := by
  unfold GoldbachDensityTransfer.mangoldtConvolution kR
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range (n+1),
      ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (n-k) -
        kW k * kW (n-k) ≤
      Real.log (n:ℝ) * (ArithmeticFunction.vonMangoldt k - kW k) +
        Real.log (n:ℝ) * (ArithmeticFunction.vonMangoldt (n-k) - kW (n-k)) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : 0 ≤ ArithmeticFunction.vonMangoldt k - kW k :=
      sub_nonneg.mpr (primepower_kW_le k)
    have h2 : 0 ≤ ArithmeticFunction.vonMangoldt (n-k) - kW (n-k) :=
      sub_nonneg.mpr (primepower_kW_le (n-k))
    have h3 : ArithmeticFunction.vonMangoldt (n-k) ≤ Real.log (n:ℝ) :=
      primepower_vm_le_log n (n-k) hn (Nat.sub_le n k)
    have h4 : kW k ≤ Real.log (n:ℝ) :=
      (primepower_kW_le k).trans (primepower_vm_le_log n k hn hkn)
    have h5 := mul_le_mul_of_nonneg_left h3 h1
    have h6 := mul_le_mul_of_nonneg_right h4 h2
    linarith
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, primepower_np_sum,
    primepower_np_sum_reflect]
  ring

/-- Chebyshev.psi_sub_theta_le gives 4 sqrt n (log n)^2, and log n <= 8 n^(1/8). -/
theorem conv_sub_kR_bound : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    |GoldbachDensityTransfer.mangoldtConvolution n - kR n| ≤ C * (n:ℝ) ^ (3/4 : ℝ) := by
  refine ⟨256, by norm_num, ?_⟩
  intro n hn
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : (0:ℝ) < (n:ℝ) := by linarith
  rw [abs_of_nonneg (conv_sub_kR_nonneg n)]
  have hlog0 : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg hn1
  have hlog : Real.log (n:ℝ) ≤ 8 * (n:ℝ) ^ (1/8 : ℝ) := by
    have h := Real.log_le_rpow_div hn0.le (show (0:ℝ) < 1/8 by norm_num)
    have h2 : (n:ℝ) ^ (1/8 : ℝ) / (1/8) = 8 * (n:ℝ) ^ (1/8 : ℝ) := by ring
    rw [h2] at h
    exact h
  have hr8 : 0 ≤ (n:ℝ) ^ (1/8 : ℝ) := Real.rpow_nonneg hn0.le _
  have hsq : Real.log (n:ℝ) * Real.log (n:ℝ) ≤
      (8 * (n:ℝ) ^ (1/8 : ℝ)) * (8 * (n:ℝ) ^ (1/8 : ℝ)) :=
    mul_le_mul hlog hlog hlog0 (by positivity)
  have hpsi := Chebyshev.psi_sub_theta_le hn1
  have hs0 : 0 ≤ Real.sqrt (n:ℝ) := Real.sqrt_nonneg _
  have hpow : Real.sqrt (n:ℝ) * ((n:ℝ) ^ (1/8 : ℝ) * (n:ℝ) ^ (1/8 : ℝ)) =
      (n:ℝ) ^ (3/4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
    norm_num
  calc GoldbachDensityTransfer.mangoldtConvolution n - kR n
      ≤ 2 * Real.log (n:ℝ) * (Chebyshev.psi (n:ℝ) - Chebyshev.theta (n:ℝ)) :=
        conv_sub_kR_le n hn
    _ ≤ 2 * Real.log (n:ℝ) * (2 * Real.sqrt (n:ℝ) * Real.log (n:ℝ)) :=
        mul_le_mul_of_nonneg_left hpsi (by positivity)
    _ = 4 * Real.sqrt (n:ℝ) * (Real.log (n:ℝ) * Real.log (n:ℝ)) := by ring
    _ ≤ 4 * Real.sqrt (n:ℝ) * ((8 * (n:ℝ) ^ (1/8 : ℝ)) * (8 * (n:ℝ) ^ (1/8 : ℝ))) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 256 * (Real.sqrt (n:ℝ) * ((n:ℝ) ^ (1/8 : ℝ) * (n:ℝ) ^ (1/8 : ℝ))) := by ring
    _ = 256 * (n:ℝ) ^ (3/4 : ℝ) := by rw [hpow]

-- @@ sidon

/-- Two solutions of a^2 - b^2 = h (h nonzero) with the same natAbs (a - b) coincide. -/
theorem sidon_pair_eq (a b c d : ℕ) (h : ℤ) (hh : h ≠ 0)
    (h1 : (a:ℤ) ^ 2 - (b:ℤ) ^ 2 = h) (h2 : (c:ℤ) ^ 2 - (d:ℤ) ^ 2 = h)
    (hn : ((a:ℤ) - (b:ℤ)).natAbs = ((c:ℤ) - (d:ℤ)).natAbs) : a = c ∧ b = d := by
  have e1 : ((a:ℤ) - b) * ((a:ℤ) + b) = h := by rw [← h1]; ring
  have e2 : ((c:ℤ) - d) * ((c:ℤ) + d) = h := by rw [← h2]; ring
  have hs : (a:ℤ) - b ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at e1
    exact hh e1.symm
  rcases Int.natAbs_eq_natAbs_iff.mp hn with h3 | h3
  · have e3 : ((a:ℤ) - b) * ((a:ℤ) + b) = ((a:ℤ) - b) * ((c:ℤ) + d) := by
      rw [e1, h3, e2]
    have e4 := mul_left_cancel₀ hs e3
    constructor <;> omega
  · exfalso
    have e3 : ((a:ℤ) - b) * ((a:ℤ) + b + c + d) = 0 := by
      linear_combination e1 - e2 + ((c:ℤ) + d) * h3
    rcases mul_eq_zero.mp e3 with h4 | h4
    · exact hs h4
    · apply hs
      omega

/-- The energy of the image of B under x to 2 x^2 is at most the number of quadruples in B
with equal sums of two squares. -/
theorem sidon_energy_le (B : Finset ℕ) :
    addEnergy (B.image (fun x : ℕ => 2 * x ^ 2)) ≤
      (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).card := by
  unfold addEnergy
  refine (Finset.card_le_card ?_).trans
    (Finset.card_image_le (f := fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
      ((2 * q.1.1 ^ 2, 2 * q.1.2 ^ 2), (2 * q.2.1 ^ 2, 2 * q.2.2 ^ 2))))
  intro q hq
  obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp hq
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
  obtain ⟨h11, h12⟩ := Finset.mem_product.mp h1
  obtain ⟨h21, h22⟩ := Finset.mem_product.mp h2
  obtain ⟨x1, hx1, e1⟩ := Finset.mem_image.mp h11
  obtain ⟨x2, hx2, e2⟩ := Finset.mem_image.mp h12
  obtain ⟨x3, hx3, e3⟩ := Finset.mem_image.mp h21
  obtain ⟨x4, hx4, e4⟩ := Finset.mem_image.mp h22
  refine Finset.mem_image.mpr ⟨((x1, x2), (x3, x4)), Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
  · exact Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hx1, hx2⟩, Finset.mem_product.mpr ⟨hx3, hx4⟩⟩
  · show x1 ^ 2 + x2 ^ 2 = x3 ^ 2 + x4 ^ 2
    have e1' : 2 * x1 ^ 2 = q.1.1 := e1
    have e2' : 2 * x2 ^ 2 = q.1.2 := e2
    have e3' : 2 * x3 ^ 2 = q.2.1 := e3
    have e4' : 2 * x4 ^ 2 = q.2.2 := e4
    omega
  · show ((2 * x1 ^ 2, 2 * x2 ^ 2), (2 * x3 ^ 2, 2 * x4 ^ 2)) = q
    have e1' : 2 * x1 ^ 2 = q.1.1 := e1
    have e2' : 2 * x2 ^ 2 = q.1.2 := e2
    have e3' : 2 * x3 ^ 2 = q.2.1 := e3
    have e4' : 2 * x4 ^ 2 = q.2.2 := e4
    rw [e1', e2', e3', e4']

/-- Diagonal quadruples (x1 = x3) are determined by their first pair. -/
theorem sidon_diag_card (B : Finset ℕ) :
    ((((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 = q.2.1)).card ≤ B.card * B.card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1)
  · intro q hq
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1).1
    exact Finset.mem_coe.mpr (Finset.mem_product.mp h1).1
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hq ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ hr hqr
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hr)
    have hq3 := (Finset.mem_filter.mp hq1).2
    have hr3 := (Finset.mem_filter.mp hr1).2
    simp only at hqr hq2 hr2 hq3 hr3
    obtain ⟨ha, hb⟩ := Prod.mk.inj hqr
    subst ha hb hq2 hr2
    have hd : d ^ 2 = b ^ 2 := by omega
    have hd' : d' ^ 2 = b ^ 2 := by omega
    have e1 : d = b := Nat.pow_left_injective (by norm_num) hd
    have e2 : d' = b := Nat.pow_left_injective (by norm_num) hd'
    rw [e1, e2]

/-- Helper form of diff_squares_card, placed before its use in the fibre count. -/
theorem sidon_diff_squares_card (Y : ℕ) (h : ℤ) (hh : h ≠ 0) :
    (((Finset.range (Y+1)) ×ˢ (Finset.range (Y+1))).filter
      (fun p : ℕ × ℕ => (p.1:ℤ)^2 - (p.2:ℤ)^2 = h)).card ≤ h.natAbs.divisors.card := by
  apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => ((p.1:ℤ) - (p.2:ℤ)).natAbs)
  · intro p hp
    have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    rw [Finset.mem_coe, Nat.mem_divisors]
    refine ⟨?_, Int.natAbs_ne_zero.mpr hh⟩
    apply Int.natAbs_dvd_natAbs.mpr
    exact ⟨(p.1:ℤ) + (p.2:ℤ), by rw [← hp']; ring⟩
  · intro p hp q hq hpq
    have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    have hq' := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
    obtain ⟨e1, e2⟩ := sidon_pair_eq p.1 p.2 q.1 q.2 h hh hp' hq' hpq
    exact Prod.ext e1 e2

/-- Off-diagonal fibre over (x1, x3): the quadruples inject into the solutions of
p.1^2 - p.2^2 = x1^2 - x3^2 by sending q to (q.2.2, q.1.2). -/
theorem sidon_fibre_card (Y : ℕ) (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 Y) (x1 x3 : ℕ)
    (hne : x1 ≠ x3) :
    ((((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1, q.2.1) = (x1, x3))).card ≤
      ((x1:ℤ) ^ 2 - (x3:ℤ) ^ 2).natAbs.divisors.card := by
  have hh : (x1:ℤ) ^ 2 - (x3:ℤ) ^ 2 ≠ 0 := by
    intro h0
    apply hne
    have h1 : (x1:ℤ) ^ 2 = (x3:ℤ) ^ 2 := by linarith
    have h2 : x1 ^ 2 = x3 ^ 2 := by exact_mod_cast h1
    exact Nat.pow_left_injective (by norm_num) h2
  refine le_trans ?_ (sidon_diff_squares_card Y _ hh)
  apply Finset.card_le_card_of_injOn (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.2.2, q.1.2))
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hq3, hq4⟩ := Finset.mem_filter.mp hq1
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq3
    have h12 := (Finset.mem_product.mp h1).2
    have h22 := (Finset.mem_product.mp h2).2
    have b12 := (Finset.mem_Icc.mp (hB h12)).2
    have b22 := (Finset.mem_Icc.mp (hB h22)).2
    simp only at hq2 hq4 b12 b22
    obtain ⟨e1, e3⟩ := Prod.mk.inj hq2
    subst e1 e3
    have r1 : d < Y + 1 := by omega
    have r2 : b < Y + 1 := by omega
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr r1, Finset.mem_range.mpr r2⟩, ?_⟩)
    show (d:ℤ) ^ 2 - (b:ℤ) ^ 2 = (a:ℤ) ^ 2 - (c:ℤ) ^ 2
    have h5 : (a:ℤ) ^ 2 + (b:ℤ) ^ 2 = (c:ℤ) ^ 2 + (d:ℤ) ^ 2 := by exact_mod_cast hq4
    linarith
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hq ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ hr hqr
    have hq2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
    have hr2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2
    simp only at hqr hq2 hr2
    obtain ⟨e1, e3⟩ := Prod.mk.inj hq2
    obtain ⟨e1', e3'⟩ := Prod.mk.inj hr2
    obtain ⟨e4, e2⟩ := Prod.mk.inj hqr
    subst e1 e3 e1' e3' e4 e2
    rfl

/-- The map (a, b) to natAbs (a - b) is injective on the solutions and lands in the divisors
of natAbs h: (a - b)(a + b) = h, a + b > 0, and the sign of a - b is the sign of h. -/
theorem diff_squares_card (Y : ℕ) (h : ℤ) (hh : h ≠ 0) :
    (((Finset.range (Y+1)) ×ˢ (Finset.range (Y+1))).filter
      (fun p : ℕ × ℕ => (p.1:ℤ)^2 - (p.2:ℤ)^2 = h)).card ≤ h.natAbs.divisors.card := by
  exact sidon_diff_squares_card Y h hh

/-- x to 2 x^2 is injective, so the energy counts (x1, x2, x3, x4) in B^4 with
x1^2 + x2^2 = x3^2 + x4^2.  Fix (x1, x3): if x1 = x3 then x4 = x2; otherwise
h = x1^2 - x3^2 is nonzero with |h| <= Y^2 and diff_squares_card with the divisor bound
QuarticSquareSlice_aux.divisor_bound (at delta / 2) bounds the number of (x4, x2). -/
theorem square_energy_bound {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧
    ∀ (Y : ℕ) (B : Finset ℕ), 1 ≤ Y → B ⊆ Finset.Icc 1 Y →
      (addEnergy (B.image (fun x : ℕ => 2 * x ^ 2)) : ℝ) ≤ C * (Y:ℝ) ^ δ * (B.card:ℝ) ^ 2 := by
  obtain ⟨C0, hC0, hdiv⟩ :=
    Conjectures.Goldbach.QuarticSquareSlice_aux.divisor_bound (δ / 2) (by positivity)
  refine ⟨1 + C0, by positivity, ?_⟩
  intro Y B hY hB
  have hY1 : (1:ℝ) ≤ (Y:ℝ) := by exact_mod_cast hY
  have hY0 : (0:ℝ) ≤ (Y:ℝ) := Nat.cast_nonneg Y
  have hYδ : (1:ℝ) ≤ (Y:ℝ) ^ δ := Real.one_le_rpow hY1 hδ.le
  have hpw : ((Y:ℝ) ^ 2) ^ (δ / 2) = (Y:ℝ) ^ δ := by
    rw [← Real.rpow_natCast (Y:ℝ) 2, ← Real.rpow_mul hY0]
    congr 1
    push_cast
    ring
  have h1 := sidon_energy_le B
  have h3 := sidon_diag_card B
  have h2 := Finset.card_filter_add_card_filter_not
    (s := ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
      (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2))
    (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 = q.2.1)
  have hfib : ∀ b ∈ B ×ˢ B,
      ((((((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => ¬ q.1.1 = q.2.1)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1, q.2.1) = b)).card : ℝ) ≤ C0 * (Y:ℝ) ^ δ := by
    rintro ⟨x1, x3⟩ hb
    obtain ⟨hb1, hb3⟩ := Finset.mem_product.mp hb
    simp only at hb1 hb3
    have hx1 := (Finset.mem_Icc.mp (hB hb1)).2
    have hx3 := (Finset.mem_Icc.mp (hB hb3)).2
    by_cases hne : x1 = x3
    · have hemp : ((((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
          (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).filter
          (fun q : (ℕ × ℕ) × (ℕ × ℕ) => ¬ q.1.1 = q.2.1)).filter
          (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1, q.2.1) = (x1, x3)) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro q hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
        have hq3 := (Finset.mem_filter.mp hq1).2
        obtain ⟨e1, e3⟩ := Prod.mk.inj hq2
        apply hq3
        rw [e1, e3, hne]
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
    · have hsub : ((((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
          (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).filter
          (fun q : (ℕ × ℕ) × (ℕ × ℕ) => ¬ q.1.1 = q.2.1)).filter
          (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1, q.2.1) = (x1, x3)) ⊆
          (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
          (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).filter
          (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1, q.2.1) = (x1, x3)) := by
        intro q hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq1).1, hq2⟩
      have hc := (Finset.card_le_card hsub).trans (sidon_fibre_card Y B hB x1 x3 hne)
      have hc' : ((((((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
          (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).filter
          (fun q : (ℕ × ℕ) × (ℕ × ℕ) => ¬ q.1.1 = q.2.1)).filter
          (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1, q.2.1) = (x1, x3))).card : ℝ) ≤
          ((((x1:ℤ) ^ 2 - (x3:ℤ) ^ 2).natAbs.divisors.card : ℕ) : ℝ) := by
        exact_mod_cast hc
      refine hc'.trans ((hdiv _).trans ?_)
      rw [← hpw]
      apply mul_le_mul_of_nonneg_left _ hC0.le
      apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ (by positivity)
      rw [Nat.cast_natAbs, Int.cast_abs]
      push_cast
      have a1 : (x1:ℝ) ≤ (Y:ℝ) := by exact_mod_cast hx1
      have a3 : (x3:ℝ) ≤ (Y:ℝ) := by exact_mod_cast hx3
      have n1 : (0:ℝ) ≤ (x1:ℝ) := Nat.cast_nonneg x1
      have n3 : (0:ℝ) ≤ (x3:ℝ) := Nat.cast_nonneg x3
      rw [abs_le]
      constructor <;> nlinarith
  have hmaps : Set.MapsTo (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1, q.2.1))
      ↑((((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => ¬ q.1.1 = q.2.1)) ↑(B ×ˢ B) := by
    intro q hq
    have hq1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1).1
    obtain ⟨m1, m2⟩ := Finset.mem_product.mp hq1
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨(Finset.mem_product.mp m1).1, (Finset.mem_product.mp m2).1⟩)
  have h4 : (((((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => ¬ q.1.1 = q.2.1)).card : ℝ) ≤
      (B.card:ℝ) * (B.card:ℝ) * (C0 * (Y:ℝ) ^ δ) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
  have h1' : (addEnergy (B.image (fun x : ℕ => 2 * x ^ 2)) : ℝ) ≤
      ((((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).card : ℝ) := by
    exact_mod_cast h1
  have h2' : ((((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).card : ℝ) =
      (((((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 = q.2.1)).card : ℝ) +
      (((((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => ¬ q.1.1 = q.2.1)).card : ℝ) := by
    exact_mod_cast h2.symm
  have h3' : (((((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 = q.2.1)).card : ℝ) ≤ (B.card:ℝ) * (B.card:ℝ) := by
    exact_mod_cast h3
  have hbb : (0:ℝ) ≤ (B.card:ℝ) * (B.card:ℝ) := by positivity
  have hfin : (B.card:ℝ) * (B.card:ℝ) + (B.card:ℝ) * (B.card:ℝ) * (C0 * (Y:ℝ) ^ δ) ≤
      (1 + C0) * (Y:ℝ) ^ δ * (B.card:ℝ) ^ 2 := by
    nlinarith [mul_nonneg hbb (sub_nonneg.mpr hYδ)]
  linarith

-- @@ energy

/-- Pointwise expansion of the fourth power of the norm as a trigonometric polynomial
indexed by quadruples. -/
theorem energy_pointwise (T : Finset ℕ) (u : ℕ → ℂ) (t : AddCircle (1:ℝ)) :
    ((‖kPoly T u t‖ ^ 4 : ℝ) : ℂ) =
      ∑ q ∈ (T ×ˢ T) ×ˢ (T ×ˢ T),
        (u q.1.1 * u q.1.2 * ((starRingEnd ℂ) (u q.2.1) * (starRingEnd ℂ) (u q.2.2))) *
          fourier (((q.2.1:ℤ) + (q.2.2:ℤ)) - ((q.1.1:ℤ) + (q.1.2:ℤ))) t := by
  have hz : ((‖kPoly T u t‖ ^ 4 : ℝ) : ℂ) =
      (kPoly T u t * kPoly T u t) *
        ((starRingEnd ℂ) (kPoly T u t) * (starRingEnd ℂ) (kPoly T u t)) := by
    have h1 : kPoly T u t * (starRingEnd ℂ) (kPoly T u t) = ((‖kPoly T u t‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : (kPoly T u t * kPoly T u t) *
        ((starRingEnd ℂ) (kPoly T u t) * (starRingEnd ℂ) (kPoly T u t)) =
        (kPoly T u t * (starRingEnd ℂ) (kPoly T u t)) ^ 2 := by ring
    rw [h2, h1]
    push_cast
    ring
  have hc : (starRingEnd ℂ) (kPoly T u t) =
      ∑ n ∈ T, (starRingEnd ℂ) (u n) * fourier (n:ℤ) t := by
    unfold kPoly
    rw [map_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [map_mul, fourier_neg, Complex.conj_conj]
  rw [hz, hc]
  unfold kPoly
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_product',
    Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl (fun q _ => ?_)
  have hf : fourier (((q.2.1:ℤ) + (q.2.2:ℤ)) - ((q.1.1:ℤ) + (q.1.2:ℤ))) t =
      fourier (-(q.1.1:ℤ)) t * fourier (-(q.1.2:ℤ)) t *
        (fourier (q.2.1:ℤ) t * fourier (q.2.2:ℤ) t) := by
    rw [← fourier_add, ← fourier_add, ← fourier_add]
    congr 2
    ring
  rw [hf]
  ring


/-- The fourth power of the norm is the squared norm of the square.  Expand the square over
T x T, multiply by its conjugate, integrate termwise: the integral of fourier k is 1 for
k = 0 and 0 otherwise.  The surviving terms are the quadruples counted by addEnergy, each of
norm at most 1. -/
theorem kPoly_fourth_moment (T : Finset ℕ) (u : ℕ → ℂ) (hu : ∀ n ∈ T, ‖u n‖ ≤ 1) :
    (∫ t, ‖kPoly T u t‖ ^ 4 ∂AddCircle.haarAddCircle) ≤ (addEnergy T : ℝ) := by
  classical
  have hint : ∀ q : (ℕ × ℕ) × (ℕ × ℕ), MeasureTheory.Integrable
      (fun t : AddCircle (1:ℝ) =>
        (u q.1.1 * u q.1.2 * ((starRingEnd ℂ) (u q.2.1) * (starRingEnd ℂ) (u q.2.2))) *
          fourier (((q.2.1:ℤ) + (q.2.2:ℤ)) - ((q.1.1:ℤ) + (q.1.2:ℤ))) t)
      AddCircle.haarAddCircle := fun q =>
    (continuous_const.mul (fourier _).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI : ((∫ t, ‖kPoly T u t‖ ^ 4 ∂AddCircle.haarAddCircle : ℝ) : ℂ) =
      ∑ q ∈ ((T ×ˢ T) ×ˢ (T ×ˢ T)).filter
          (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 + q.1.2 = q.2.1 + q.2.2),
        (u q.1.1 * u q.1.2 * ((starRingEnd ℂ) (u q.2.1) * (starRingEnd ℂ) (u q.2.2))) := by
    rw [← integral_complex_ofReal]
    have hfun : (fun t : AddCircle (1:ℝ) => ((‖kPoly T u t‖ ^ 4 : ℝ) : ℂ)) =
        fun t => ∑ q ∈ (T ×ˢ T) ×ˢ (T ×ˢ T),
          (u q.1.1 * u q.1.2 * ((starRingEnd ℂ) (u q.2.1) * (starRingEnd ℂ) (u q.2.2))) *
            fourier (((q.2.1:ℤ) + (q.2.2:ℤ)) - ((q.1.1:ℤ) + (q.1.2:ℤ))) t :=
      funext (fun t => energy_pointwise T u t)
    rw [hfun, MeasureTheory.integral_finsetSum _ (fun q _ => hint q), Finset.sum_filter]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [MeasureTheory.integral_const_mul, integral_fourier_eq]
    by_cases hq : q.1.1 + q.1.2 = q.2.1 + q.2.2
    · have hk : ((q.2.1:ℤ) + (q.2.2:ℤ)) - ((q.1.1:ℤ) + (q.1.2:ℤ)) = 0 := by omega
      simp only [hk, hq, ↓reduceIte, mul_one]
    · have hk : ¬ (((q.2.1:ℤ) + (q.2.2:ℤ)) - ((q.1.1:ℤ) + (q.1.2:ℤ)) = 0) := by omega
      simp only [hk, hq, ↓reduceIte, mul_zero]
  have hle : (∫ t, ‖kPoly T u t‖ ^ 4 ∂AddCircle.haarAddCircle) ≤
      ‖((∫ t, ‖kPoly T u t‖ ^ 4 ∂AddCircle.haarAddCircle : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real]
    exact le_abs_self _
  refine hle.trans ?_
  rw [hI]
  refine (norm_sum_le _ _).trans ?_
  unfold addEnergy
  rw [Finset.card_eq_sum_ones]
  push_cast
  apply Finset.sum_le_sum
  intro q hq
  obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
  obtain ⟨h11, h12⟩ := Finset.mem_product.mp hq1
  obtain ⟨h21, h22⟩ := Finset.mem_product.mp hq2
  rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
  have a1 := hu _ h11
  have a2 := hu _ h12
  have a3 := hu _ h21
  have a4 := hu _ h22
  have n1 := norm_nonneg (u q.1.1)
  have n2 := norm_nonneg (u q.1.2)
  have n3 := norm_nonneg (u q.2.1)
  have n4 := norm_nonneg (u q.2.2)
  have b1 : ‖u q.1.1‖ * ‖u q.1.2‖ ≤ 1 :=
    (mul_le_mul a1 a2 n2 zero_le_one).trans_eq (one_mul 1)
  have b2 : ‖u q.2.1‖ * ‖u q.2.2‖ ≤ 1 :=
    (mul_le_mul a3 a4 n4 zero_le_one).trans_eq (one_mul 1)
  exact (mul_le_mul b1 b2 (mul_nonneg n3 n4) zero_le_one).trans_eq (one_mul 1)

-- @@ duality

/-- A unimodular (or zero) multiplier turning a complex number into its norm. -/
theorem duality_unit (z : ℂ) : ∃ w : ℂ, ‖w‖ ≤ 1 ∧ w * z = ((‖z‖ : ℝ) : ℂ) := by
  by_cases h0 : z = 0
  · exact ⟨0, by simp, by simp [h0]⟩
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have hn' : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
    refine ⟨(starRingEnd ℂ) z / ((‖z‖ : ℝ) : ℂ), ?_, ?_⟩
    · rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm, div_self hn]
    · rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hn']
      ring

/-- Cauchy-Schwarz for real square integrable functions on the circle. -/
theorem integral_mul_sq_le (f g : AddCircle (1:ℝ) → ℝ)
    (hf : MeasureTheory.MemLp f 2 AddCircle.haarAddCircle)
    (hg : MeasureTheory.MemLp g 2 AddCircle.haarAddCircle) :
    (∫ t, f t * g t ∂AddCircle.haarAddCircle) ^ 2 ≤
      (∫ t, f t ^ 2 ∂AddCircle.haarAddCircle) * (∫ t, g t ^ 2 ∂AddCircle.haarAddCircle) := by
  have hf2 : MeasureTheory.Integrable (fun t => f t ^ 2) AddCircle.haarAddCircle :=
    hf.integrable_sq
  have hg2 : MeasureTheory.Integrable (fun t => g t ^ 2) AddCircle.haarAddCircle :=
    hg.integrable_sq
  have hfg : MeasureTheory.Integrable (fun t => f t * g t) AddCircle.haarAddCircle :=
    hf.integrable_mul hg
  have key : ∀ x : ℝ, 0 ≤ (∫ t, g t ^ 2 ∂AddCircle.haarAddCircle) * (x * x) +
      (2 * ∫ t, f t * g t ∂AddCircle.haarAddCircle) * x +
        ∫ t, f t ^ 2 ∂AddCircle.haarAddCircle := by
    intro x
    have h0 : 0 ≤ ∫ t, (f t + x * g t) ^ 2 ∂AddCircle.haarAddCircle :=
      MeasureTheory.integral_nonneg (fun t => sq_nonneg _)
    have he : (fun t => (f t + x * g t) ^ 2) =
        fun t => (x * x) * g t ^ 2 + ((2 * x) * (f t * g t) + f t ^ 2) := by
      funext t; ring
    have hs : MeasureTheory.Integrable (fun t => (2 * x) * (f t * g t) + f t ^ 2)
        AddCircle.haarAddCircle := (hfg.const_mul _).add hf2
    rw [he, MeasureTheory.integral_add (hg2.const_mul _) hs,
      MeasureTheory.integral_add (hfg.const_mul _) hf2, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul] at h0
    linarith
  have hd := discrim_le_zero key
  unfold discrim at hd
  nlinarith only [hd]

/-- Linearity: fourierCoeff G n is the integral of fourier (-n) t smul G t. -/
theorem coeff_pairing (T : Finset ℕ) (u : ℕ → ℂ) (G : AddCircle (1:ℝ) → ℂ)
    (hG : MeasureTheory.Integrable G AddCircle.haarAddCircle) :
    ∑ n ∈ T, u n * fourierCoeff G (n:ℤ) =
      ∫ t, kPoly T u t * G t ∂AddCircle.haarAddCircle := by
  have h1 : ∀ n : ℕ, u n * fourierCoeff G (n:ℤ) =
      ∫ t, u n * (fourier (-(n:ℤ)) t * G t) ∂AddCircle.haarAddCircle := by
    intro n
    rw [MeasureTheory.integral_const_mul]
    rfl
  have h2 : (fun t => kPoly T u t * G t) =
      fun t => ∑ n ∈ T, u n * (fourier (-(n:ℤ)) t * G t) := by
    funext t
    unfold kPoly
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun n _ => by ring)
  rw [h2, MeasureTheory.integral_finsetSum]
  · exact Finset.sum_congr rfl (fun n _ => h1 n)
  · intro n _
    have h3 := (hG.fourier_smul (-(n:ℤ))).const_mul (u n)
    simpa only [smul_eq_mul] using h3

/-- Fourth-moment duality.  Choose u n of norm at most 1 with u n * c n = norm (c n), where
c n is the n-th coefficient of D * Sg.  The sum of norms is the integral of
kPoly T u * D * Sg, whose square is at most (integral of (norm kPoly * norm D)^2) times
(integral of norm Sg ^ 2); the square of the first factor is at most
(integral of norm kPoly ^ 4) times (integral of norm D ^ 4), which is at most
addEnergy T * (A^2 * integral of norm D ^ 2). -/
theorem duality_bound (D Sg : AddCircle (1:ℝ) → ℂ) (A : ℝ) (T : Finset ℕ)
    (hD : MeasureTheory.MemLp D 2 AddCircle.haarAddCircle)
    (hS : MeasureTheory.MemLp Sg 2 AddCircle.haarAddCircle)
    (hA : ∀ t, ‖D t‖ ≤ A) :
    (∑ n ∈ T, ‖fourierCoeff (fun t => D t * Sg t) (n:ℤ)‖) ^ 4 ≤
      (∫ t, ‖Sg t‖ ^ 2 ∂AddCircle.haarAddCircle) ^ 2 *
        (A ^ 2 * ∫ t, ‖D t‖ ^ 2 ∂AddCircle.haarAddCircle) * (addEnergy T : ℝ) := by
  have hG : MeasureTheory.Integrable (fun t => D t * Sg t) AddCircle.haarAddCircle :=
    hD.integrable_mul hS
  choose w hw1 hw2 using duality_unit
  have hu : ∀ n ∈ T, ‖w (fourierCoeff (fun t => D t * Sg t) (n:ℤ))‖ ≤ 1 :=
    fun n _ => hw1 _
  have hpair := coeff_pairing T (fun n => w (fourierCoeff (fun t => D t * Sg t) (n:ℤ)))
    (fun t => D t * Sg t) hG
  have hKc := kPoly_continuous T (fun n => w (fourierCoeff (fun t => D t * Sg t) (n:ℤ)))
  have hKb := kPoly_norm_le T (fun n => w (fourierCoeff (fun t => D t * Sg t) (n:ℤ))) hu
  have hM4 := kPoly_fourth_moment T (fun n => w (fourierCoeff (fun t => D t * Sg t) (n:ℤ))) hu
  generalize kPoly T (fun n => w (fourierCoeff (fun t => D t * Sg t) (n:ℤ))) = K
    at hpair hKc hKb hM4
  have hS0 : 0 ≤ ∑ n ∈ T, ‖fourierCoeff (fun t => D t * Sg t) (n:ℤ)‖ :=
    Finset.sum_nonneg (fun n _ => norm_nonneg _)
  have hsumC : ((∑ n ∈ T, ‖fourierCoeff (fun t => D t * Sg t) (n:ℤ)‖ : ℝ) : ℂ) =
      ∫ t, K t * (D t * Sg t) ∂AddCircle.haarAddCircle := by
    rw [← hpair]
    push_cast
    exact Finset.sum_congr rfl (fun n _ => (hw2 _).symm)
  have hle1 : ∑ n ∈ T, ‖fourierCoeff (fun t => D t * Sg t) (n:ℤ)‖ ≤
      ∫ t, (‖K t‖ * ‖D t‖) * ‖Sg t‖ ∂AddCircle.haarAddCircle := by
    have h1 : ‖((∑ n ∈ T, ‖fourierCoeff (fun t => D t * Sg t) (n:ℤ)‖ : ℝ) : ℂ)‖ =
        ∑ n ∈ T, ‖fourierCoeff (fun t => D t * Sg t) (n:ℤ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hS0]
    rw [← h1, hsumC]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1
    funext t
    rw [norm_mul, norm_mul, mul_assoc]
  have hf1 : MeasureTheory.MemLp (fun t => ‖K t‖ * ‖D t‖) 2 AddCircle.haarAddCircle := by
    refine MeasureTheory.MemLp.of_le_mul (c := (T.card : ℝ)) hD.norm
      (hKc.norm.aestronglyMeasurable.mul hD.norm.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall (fun t => ?_)
    rw [norm_mul, norm_norm, norm_norm]
    exact mul_le_mul_of_nonneg_right (hKb t) (norm_nonneg _)
  have hg1 : MeasureTheory.MemLp (fun t => ‖Sg t‖) 2 AddCircle.haarAddCircle := hS.norm
  have hf2 : MeasureTheory.MemLp (fun t => ‖K t‖ ^ 2) 2 AddCircle.haarAddCircle :=
    (hKc.norm.pow 2).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg2 : MeasureTheory.MemLp (fun t => ‖D t‖ ^ 2) 2 AddCircle.haarAddCircle := by
    refine MeasureTheory.MemLp.of_le_mul (c := A) hD.norm
      (hD.norm.aestronglyMeasurable.pow 2) ?_
    refine Filter.Eventually.of_forall (fun t => ?_)
    rw [norm_pow, norm_norm, pow_two]
    exact mul_le_mul_of_nonneg_right (hA t) (norm_nonneg _)
  have e1 : (fun t => (‖K t‖ * ‖D t‖) ^ 2) = fun t => ‖K t‖ ^ 2 * ‖D t‖ ^ 2 := by
    funext t; ring
  have e2 : (fun t => (‖K t‖ ^ 2) ^ 2) = fun t => ‖K t‖ ^ 4 := by
    funext t; ring
  have e3 : (fun t => (‖D t‖ ^ 2) ^ 2) = fun t => ‖D t‖ ^ 4 := by
    funext t; ring
  have hcs1 : (∫ t, (‖K t‖ * ‖D t‖) * ‖Sg t‖ ∂AddCircle.haarAddCircle) ^ 2 ≤
      (∫ t, ‖K t‖ ^ 2 * ‖D t‖ ^ 2 ∂AddCircle.haarAddCircle) *
        (∫ t, ‖Sg t‖ ^ 2 ∂AddCircle.haarAddCircle) := by
    have h := integral_mul_sq_le (fun t => ‖K t‖ * ‖D t‖) (fun t => ‖Sg t‖) hf1 hg1
    rw [← e1]
    exact h
  have hcs2 : (∫ t, ‖K t‖ ^ 2 * ‖D t‖ ^ 2 ∂AddCircle.haarAddCircle) ^ 2 ≤
      (∫ t, ‖K t‖ ^ 4 ∂AddCircle.haarAddCircle) *
        (∫ t, ‖D t‖ ^ 4 ∂AddCircle.haarAddCircle) := by
    have h := integral_mul_sq_le (fun t => ‖K t‖ ^ 2) (fun t => ‖D t‖ ^ 2) hf2 hg2
    rw [← e2, ← e3]
    exact h
  have hD4 : (∫ t, ‖D t‖ ^ 4 ∂AddCircle.haarAddCircle) ≤
      A ^ 2 * ∫ t, ‖D t‖ ^ 2 ∂AddCircle.haarAddCircle := by
    rw [← MeasureTheory.integral_const_mul]
    have hi4 : MeasureTheory.Integrable (fun t => ‖D t‖ ^ 4) AddCircle.haarAddCircle := by
      rw [← e3]
      exact hg2.integrable_sq
    apply MeasureTheory.integral_mono hi4 (hD.norm.integrable_sq.const_mul _)
    intro t
    change ‖D t‖ ^ 4 ≤ A ^ 2 * ‖D t‖ ^ 2
    have h1 : ‖D t‖ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hA t) 2
    calc ‖D t‖ ^ 4 = ‖D t‖ ^ 2 * ‖D t‖ ^ 2 := by ring
      _ ≤ A ^ 2 * ‖D t‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hI0 : (0:ℝ) ≤ ∫ t, (‖K t‖ * ‖D t‖) * ‖Sg t‖ ∂AddCircle.haarAddCircle := hS0.trans hle1
  have hP0 : (0:ℝ) ≤ ∫ t, ‖Sg t‖ ^ 2 ∂AddCircle.haarAddCircle :=
    MeasureTheory.integral_nonneg (fun t => by positivity)
  have hDD0 : (0:ℝ) ≤ ∫ t, ‖D t‖ ^ 4 ∂AddCircle.haarAddCircle :=
    MeasureTheory.integral_nonneg (fun t => by positivity)
  have hE0 : (0:ℝ) ≤ (addEnergy T : ℝ) := Nat.cast_nonneg _
  have hJ2 : (∫ t, ‖K t‖ ^ 2 * ‖D t‖ ^ 2 ∂AddCircle.haarAddCircle) ^ 2 ≤
      (addEnergy T : ℝ) * (A ^ 2 * ∫ t, ‖D t‖ ^ 2 ∂AddCircle.haarAddCircle) :=
    hcs2.trans (mul_le_mul hM4 hD4 hDD0 hE0)
  calc (∑ n ∈ T, ‖fourierCoeff (fun t => D t * Sg t) (n:ℤ)‖) ^ 4
      ≤ (∫ t, (‖K t‖ * ‖D t‖) * ‖Sg t‖ ∂AddCircle.haarAddCircle) ^ 4 :=
        pow_le_pow_left₀ hS0 hle1 4
    _ = ((∫ t, (‖K t‖ * ‖D t‖) * ‖Sg t‖ ∂AddCircle.haarAddCircle) ^ 2) ^ 2 := by ring
    _ ≤ ((∫ t, ‖K t‖ ^ 2 * ‖D t‖ ^ 2 ∂AddCircle.haarAddCircle) *
          (∫ t, ‖Sg t‖ ^ 2 ∂AddCircle.haarAddCircle)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    _ = (∫ t, ‖K t‖ ^ 2 * ‖D t‖ ^ 2 ∂AddCircle.haarAddCircle) ^ 2 *
          (∫ t, ‖Sg t‖ ^ 2 ∂AddCircle.haarAddCircle) ^ 2 := by ring
    _ ≤ ((addEnergy T : ℝ) * (A ^ 2 * ∫ t, ‖D t‖ ^ 2 ∂AddCircle.haarAddCircle)) *
          (∫ t, ‖Sg t‖ ^ 2 ∂AddCircle.haarAddCircle) ^ 2 :=
        mul_le_mul_of_nonneg_right hJ2 (sq_nonneg _)
    _ = (∫ t, ‖Sg t‖ ^ 2 ∂AddCircle.haarAddCircle) ^ 2 *
          (A ^ 2 * ∫ t, ‖D t‖ ^ 2 ∂AddCircle.haarAddCircle) * (addEnergy T : ℝ) := by ring

-- @@ mainterm

/-- For a prime p the local factor is nonnegative and at most its weighted absolute form. -/
theorem mainterm_local_bounds (n p : ℕ) (hp : Nat.Prime p) :
    0 ≤ 1 + GoldbachDensity.localTerm n p ∧
      1 + GoldbachDensity.localTerm n p ≤
        1 + Real.sqrt p * |GoldbachDensity.localTerm n p| := by
  have h2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have h1 : (1:ℝ) ≤ (p:ℝ) - 1 := by linarith
  have hs : (1:ℝ) ≤ Real.sqrt p := by
    rw [Real.one_le_sqrt]; linarith
  constructor
  · unfold GoldbachDensity.localTerm
    split_ifs with hd
    · have h3 : 0 < 1 / ((p:ℝ) - 1) := one_div_pos.mpr (by linarith)
      linarith
    · have h3 : 1 / ((p:ℝ) - 1) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      have h4 : -1 / ((p:ℝ) - 1) ^ 2 = -(1 / ((p:ℝ) - 1) ^ 2) := by ring
      linarith
  · have h := le_abs_self (GoldbachDensity.localTerm n p)
    have h0 := abs_nonneg (GoldbachDensity.localTerm n p)
    nlinarith

/-- The finite Euler product is nonnegative and bounded by the weighted product. -/
theorem mainterm_prod_bounds (n P : ℕ) :
    0 ≤ ∏ p ∈ GoldbachDensity.primesThrough P, (1 + GoldbachDensity.localTerm n p) ∧
      ∏ p ∈ GoldbachDensity.primesThrough P, (1 + GoldbachDensity.localTerm n p) ≤
        ∏ p ∈ GoldbachDensity.primesThrough P,
          (1 + Real.sqrt p * |GoldbachDensity.localTerm n p|) := by
  have hprime : ∀ p ∈ GoldbachDensity.primesThrough P, Nat.Prime p := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  constructor
  · exact Finset.prod_nonneg (fun p hp => (mainterm_local_bounds n p (hprime p hp)).1)
  · exact Finset.prod_le_prod₀ (fun p hp => (mainterm_local_bounds n p (hprime p hp)).1)
      (fun p hp => (mainterm_local_bounds n p (hprime p hp)).2)

/-- Splitting of the power X^(7/8+eta). -/
theorem mainterm_rpow_facts {X : ℝ} (η : ℝ) (hX : 1 ≤ X) :
    0 < X ^ (7/8 : ℝ) ∧ 1 ≤ X ^ (1/8 : ℝ) ∧ X ^ (7/8 : ℝ) * X ^ (1/8 : ℝ) = X ∧
      X ^ (7/8 + η) = X ^ (7/8 : ℝ) * X ^ η ∧ X ^ (7/8 + η) = X * X ^ (-1/8 + η) := by
  have hp : 0 < X := by linarith
  refine ⟨Real.rpow_pos_of_pos hp _, Real.one_le_rpow hX (by norm_num), ?_, ?_, ?_⟩
  · rw [← Real.rpow_add hp]
    norm_num
  · rw [← Real.rpow_add hp]
  · have h : X ^ (7/8 + η) = X ^ (1:ℝ) * X ^ (-1/8 + η) := by
      rw [← Real.rpow_add hp]
      congr 1
      ring
    rw [h, Real.rpow_one]

/-- From X <= Q^4 the square root of Q is at least X^(1/8). -/
theorem mainterm_sqrt_ge {X : ℝ} {Q : ℕ} (hX : 1 ≤ X) (hQ : X ≤ (Q:ℝ) ^ 4) :
    X ^ (1/8 : ℝ) ≤ Real.sqrt Q := by
  have h0 : (0:ℝ) ≤ X := by linarith
  have hQ0 : (0:ℝ) ≤ (Q:ℝ) := Nat.cast_nonneg Q
  have h1 : X ^ (1/8 : ℝ) ≤ ((Q:ℝ) ^ 4) ^ (1/8 : ℝ) := Real.rpow_le_rpow h0 hQ (by norm_num)
  have h2 : ((Q:ℝ) ^ 4) ^ (1/8 : ℝ) = Real.sqrt Q := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hQ0]
    norm_num
  rw [h2] at h1
  exact h1

/-- Triangle inequality through truncatedSingular n Q * (n * exp(-n/X)) and through the finite
product times n * exp(-n/X): majorArcCoefficient_error, truncated_singular_error, and
singular_compare with weighted_euler_bound.  Use sqrt Q >= X^(1/8), Q >= X^(1/4),
n * exp(-n/X) <= X and n^eta <= X^eta. -/
theorem major_coeff_main_term {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧
    ∀ (X : ℝ) (Q n : ℕ), 1 ≤ X → 2 ≤ Q → X ≤ (Q:ℝ) ^ 4 → 0 < n → Even n → (n:ℝ) ≤ X →
      ‖GoldbachDensity.majorArcCoefficient X Q n -
        (((n:ℝ) * Real.exp (-(n:ℝ)/X) * kS n : ℝ) : ℂ)‖ ≤ C * X ^ (7/8 + η) := by
  obtain ⟨A, hA, HA⟩ := GoldbachDensity.majorArcCoefficient_error hη
  obtain ⟨C1, hC1, H1⟩ := GoldbachDensity.truncated_singular_error hη
  obtain ⟨C2, hC2, H2⟩ := GoldbachDensity.weighted_euler_bound hη
  refine ⟨2 * A + C1 + 14 * C2, by positivity, ?_⟩
  intro X Q n hX hQ hXQ hn he hnX
  have hXpos : 0 < X := by linarith
  have hQpos : 0 < Q := by omega
  have hQr : (2:ℝ) ≤ (Q:ℝ) := by exact_mod_cast hQ
  have hnQ : n ≤ Q ^ 4 := by
    have h : (n:ℝ) ≤ ((Q ^ 4 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h
  obtain ⟨ha, hr, har, hsplit, -⟩ := mainterm_rpow_facts η hX
  have hrs : X ^ (1/8 : ℝ) ≤ Real.sqrt Q := mainterm_sqrt_ge hX hXQ
  have hb : 0 < X ^ η := Real.rpow_pos_of_pos hXpos _
  have hnb : (n:ℝ) ^ η ≤ X ^ η := Real.rpow_le_rpow (Nat.cast_nonneg n) hnX hη.le
  have hnb0 : 0 ≤ (n:ℝ) ^ η := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hs : 0 < Real.sqrt Q := by linarith
  have hsQ : Real.sqrt Q ≤ (Q:ℝ) := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  have hXs : X / Real.sqrt Q ≤ X ^ (7/8 : ℝ) := by
    rw [div_le_iff₀ hs]
    nlinarith
  have hXQ' : X / (Q:ℝ) ≤ X ^ (7/8 : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hexp : Real.exp (-(n:ℝ)/X) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div]
    have h : 0 ≤ (n:ℝ)/X := by positivity
    linarith
  have hE0 : 0 ≤ (n:ℝ) * Real.exp (-(n:ℝ)/X) := by positivity
  have hEX : (n:ℝ) * Real.exp (-(n:ℝ)/X) ≤ X := by
    have h : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    nlinarith
  have t1 := HA (X := X) (P := Q) (n := n) hXpos hQpos hn
  have t2 := H1 n Q hn hQpos
  have t3 := singular_compare n Q hn he hQ hnQ
  have hPi := mainterm_prod_bounds n Q
  have hPiC := (hPi.2).trans (H2 n Q hn)
  have hPi0 := hPi.1
  generalize (∏ p ∈ GoldbachDensity.primesThrough Q, (1 + GoldbachDensity.localTerm n p)) = Pi
    at t2 t3 hPiC hPi0
  generalize GoldbachDensity.truncatedSingular n Q = TS at t1 t2
  generalize hEdef : (n:ℝ) * Real.exp (-(n:ℝ)/X) = E at t1 hE0 hEX
  generalize hbdef : X ^ η = b at hb hnb hsplit
  generalize hadef : X ^ (7/8 : ℝ) = a at ha har hsplit hXs hXQ'
  generalize hsdef : Real.sqrt Q = s at t1 t2 hs hXs
  generalize hmdef : (n:ℝ) ^ η = m at t1 t2 hPiC hnb hnb0
  have hdecomp : GoldbachDensity.majorArcCoefficient X Q n - ((E * kS n : ℝ) : ℂ) =
      (GoldbachDensity.majorArcCoefficient X Q n - ((TS * E : ℝ) : ℂ)) +
        (((TS - Pi) * E : ℝ) : ℂ) + (((Pi - kS n) * E : ℝ) : ℂ) := by
    push_cast
    ring
  have hB1 : ‖GoldbachDensity.majorArcCoefficient X Q n - ((TS * E : ℝ) : ℂ)‖ ≤
      2 * A * (a * b) := by
    refine t1.trans ?_
    have h1 : 2 * X / s * (A * m) = 2 * (X / s) * (A * m) := by ring
    rw [h1]
    have h2 : 2 * (X / s) * (A * m) ≤ 2 * a * (A * b) := by
      apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hnb hA.le)
        (by positivity) (by positivity)
    linarith
  have hB2 : ‖(((TS - Pi) * E : ℝ) : ℂ)‖ ≤ C1 * (a * b) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hE0, abs_sub_comm]
    have h1 : |Pi - TS| * E ≤ C1 * m / s * X :=
      mul_le_mul t2 hEX hE0 (by positivity)
    have h2 : C1 * m / s * X = C1 * m * (X / s) := by ring
    have h3 : C1 * m * (X / s) ≤ C1 * b * a :=
      mul_le_mul (mul_le_mul_of_nonneg_left hnb hC1.le) hXs (by positivity) (by positivity)
    linarith
  have hB3 : ‖(((Pi - kS n) * E : ℝ) : ℂ)‖ ≤ 14 * C2 * (a * b) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hE0, abs_sub_comm]
    have hQp : (0:ℝ) < (Q:ℝ) := by linarith
    have h0 : 14 / (Q:ℝ) * Pi ≤ 14 / (Q:ℝ) * (C2 * b) :=
      mul_le_mul_of_nonneg_left (hPiC.trans (mul_le_mul_of_nonneg_left hnb hC2.le))
        (by positivity)
    have h1 : |kS n - Pi| * E ≤ 14 / (Q:ℝ) * (C2 * b) * X :=
      mul_le_mul (t3.trans h0) hEX hE0 (by positivity)
    have h2 : 14 / (Q:ℝ) * (C2 * b) * X = 14 * C2 * b * (X / (Q:ℝ)) := by ring
    have h3 : 14 * C2 * b * (X / (Q:ℝ)) ≤ 14 * C2 * b * a :=
      mul_le_mul_of_nonneg_left hXQ' (by positivity)
    linarith
  rw [hdecomp, hsplit]
  refine (norm_add_le _ _).trans ?_
  have h4 := norm_add_le (GoldbachDensity.majorArcCoefficient X Q n - ((TS * E : ℝ) : ℂ))
    (((TS - Pi) * E : ℝ) : ℂ)
  linarith

/-- With e = exp(-n/X) >= exp(-1) >= 1/4:
e * conv - coeff = e * (conv - R) + e * (R - n S) + (n e S - coeff).  The middle term has
size > theta X / 16; the other two are at most (C1 + C2) X^(7/8+eta) <= theta X / 32 for
K = 32 (C1 + C2), by conv_sub_kR_bound and major_coeff_main_term. -/
theorem bad_coeff_lower {η : ℝ} (hη : 0 < η) : ∃ K : ℝ, 0 < K ∧
    ∀ (X ϑ : ℝ) (Q n : ℕ), 1 ≤ X → 2 ≤ Q → X ≤ (Q:ℝ) ^ 4 → Even n → X / 4 ≤ (n:ℝ) →
      (n:ℝ) ≤ X → K * X ^ (-1/8 + η) ≤ ϑ → ϑ * (n:ℝ) < |kR n - (n:ℝ) * kS n| →
      ϑ * X / 32 ≤
        ‖((Real.exp (-(n:ℝ)/X) * GoldbachDensityTransfer.mangoldtConvolution n : ℝ) : ℂ) -
          GoldbachDensity.majorArcCoefficient X Q n‖ := by
  obtain ⟨C7, hC7, H7⟩ := conv_sub_kR_bound
  obtain ⟨C18, hC18, H18⟩ := major_coeff_main_term hη
  refine ⟨32 * (C7 + C18), by positivity, ?_⟩
  intro X ϑ Q n hX hQ hXQ he hXn hnX hϑ hbad
  have hXpos : 0 < X := by linarith
  have hnr : (0:ℝ) < (n:ℝ) := by linarith
  have hnpos : 0 < n := by exact_mod_cast hnr
  obtain ⟨-, -, -, -, hsplit⟩ := mainterm_rpow_facts η hX
  have hpw : 0 < X ^ (-1/8 + η) := Real.rpow_pos_of_pos hXpos _
  have hϑpos : 0 < ϑ := lt_of_lt_of_le (mul_pos (by positivity) hpw) hϑ
  have he1 : Real.exp (-(n:ℝ)/X) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div]
    have h : 0 ≤ (n:ℝ)/X := by positivity
    linarith
  have he4 : 1/4 ≤ Real.exp (-(n:ℝ)/X) := by
    have h1 : -(1:ℝ) ≤ -(n:ℝ)/X := by
      rw [neg_div, neg_le_neg_iff, div_le_one hXpos]
      exact hnX
    have h2 : Real.exp (-1) ≤ Real.exp (-(n:ℝ)/X) := Real.exp_le_exp.mpr h1
    have h4 : Real.exp 1 < 4 := by
      have h := Real.exp_one_lt_d9
      linarith
    have h5 : (1:ℝ)/4 ≤ (Real.exp 1)⁻¹ := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos 1) h4.le
    rw [Real.exp_neg] at h2
    linarith
  have hpow1 : (n:ℝ) ^ (3/4 : ℝ) ≤ X ^ (7/8 + η) :=
    (Real.rpow_le_rpow (Nat.cast_nonneg n) hnX (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
  have h7 := H7 n hnpos
  have h18 := H18 X Q n hX hQ hXQ hnpos he hnX
  generalize hedef : Real.exp (-(n:ℝ)/X) = e at he1 he4 h18
  generalize GoldbachDensityTransfer.mangoldtConvolution n = conv at h7
  generalize GoldbachDensity.majorArcCoefficient X Q n = mAC at h18
  have hu : ϑ * X / 16 ≤ ‖((e * (kR n - (n:ℝ) * kS n) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith)]
    have h1 : (1/4) * (ϑ * (n:ℝ)) ≤ e * |kR n - (n:ℝ) * kS n| :=
      mul_le_mul he4 hbad.le (by positivity) (by linarith)
    have h2 : ϑ * (X / 4) ≤ ϑ * (n:ℝ) := mul_le_mul_of_nonneg_left hXn hϑpos.le
    linarith
  have hv : ‖((e * (conv - kR n) : ℝ) : ℂ)‖ ≤ C7 * X ^ (7/8 + η) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith)]
    have h1 : e * |conv - kR n| ≤ 1 * (C7 * (n:ℝ) ^ (3/4 : ℝ)) :=
      mul_le_mul he1 h7 (abs_nonneg _) (by norm_num)
    have h2 : C7 * (n:ℝ) ^ (3/4 : ℝ) ≤ C7 * X ^ (7/8 + η) :=
      mul_le_mul_of_nonneg_left hpow1 hC7.le
    linarith
  have hsmall : (C7 + C18) * X ^ (7/8 + η) ≤ ϑ * X / 32 := by
    rw [hsplit]
    have h1 : X * (32 * (C7 + C18) * X ^ (-1/8 + η)) ≤ X * ϑ :=
      mul_le_mul_of_nonneg_left hϑ hXpos.le
    linarith
  have hdecomp : ((e * (kR n - (n:ℝ) * kS n) : ℝ) : ℂ) =
      (((e * conv : ℝ) : ℂ) - mAC) +
        ((mAC - (((n:ℝ) * e * kS n : ℝ) : ℂ)) - ((e * (conv - kR n) : ℝ) : ℂ)) := by
    push_cast
    ring
  have h3 := norm_add_le (((e * conv : ℝ) : ℂ) - mAC)
    ((mAC - (((n:ℝ) * e * kS n : ℝ) : ℂ)) - ((e * (conv - kR n) : ℝ) : ℂ))
  have h4 := norm_sub_le (mAC - (((n:ℝ) * e * kS n : ℝ) : ℂ)) ((e * (conv - kR n) : ℝ) : ℂ)
  rw [← hdecomp] at h3
  linarith

-- @@ count

/-! In this segment only scale_count_large, scale_count_all and dyadic_sum are open.
The other declarations (scale_fourth_power, final_bound, the closing of the namespace and
the main theorem) are complete and must stay as they are. -/

/-- Proved: the fourth-power inequality at one scale, from the arc estimates, the coefficient
lower bound and the duality bound.  Keep as is. -/
theorem scale_fourth_power {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧ ∃ K : ℝ, 0 < K ∧
    ∃ Y₀ : ℕ, 1 ≤ Y₀ ∧ ∀ (Y : ℕ) (ϑ : ℝ) (B : Finset ℕ), Y₀ ≤ Y →
      K * (2 * (Y:ℝ) ^ 2) ^ (-1/8 + η) ≤ ϑ → B ⊆ kBadSet ϑ (Finset.Ioc (Y / 2) Y) →
      ((B.card : ℝ) * ϑ * (2 * (Y:ℝ) ^ 2)) ^ 4 ≤
        C * (2 * (Y:ℝ) ^ 2) ^ (9/2 + 5 * η) *
          (addEnergy (B.image (fun x : ℕ => 2 * x ^ 2)) : ℝ) := by
  obtain ⟨C₁, hC₁, X₀, hX₀, Harc⟩ := arc_package hη
  obtain ⟨K, hK, Hlow⟩ := bad_coeff_lower hη
  refine ⟨32 ^ 4 * C₁ ^ 5, by positivity, K, hK, ⌈X₀⌉₊ + 1, by omega, ?_⟩
  intro Y ϑ B hY hϑ hB
  have hYX₀ : X₀ ≤ (Y:ℝ) := by
    have h1 : ((⌈X₀⌉₊ + 1 : ℕ) : ℝ) ≤ (Y:ℝ) := by exact_mod_cast hY
    push_cast at h1
    linarith [Nat.le_ceil X₀]
  have hY1 : (1:ℝ) ≤ (Y:ℝ) := hX₀.trans hYX₀
  have hX1 : X₀ ≤ 2 * (Y:ℝ) ^ 2 := by nlinarith
  have hX : (1:ℝ) ≤ 2 * (Y:ℝ) ^ 2 := hX₀.trans hX1
  have hXpos : (0:ℝ) < 2 * (Y:ℝ) ^ 2 := by linarith
  obtain ⟨Q, hQ2, hsmall, hQ4, hsup, hSg, hD⟩ := Harc (2 * (Y:ℝ) ^ 2) hX1
  have hϑpos : 0 < ϑ := lt_of_lt_of_le (mul_pos hK (Real.rpow_pos_of_pos hXpos _)) hϑ
  have hinj : Function.Injective (fun x : ℕ => 2 * x ^ 2) := by
    intro a b hab
    have h2 : a ^ 2 = b ^ 2 := by
      have h3 : 2 * a ^ 2 = 2 * b ^ 2 := hab
      omega
    exact Nat.pow_left_injective (by norm_num) h2
  have hcard : (B.image (fun x : ℕ => 2 * x ^ 2)).card = B.card :=
    Finset.card_image_of_injective _ hinj
  have hlow : ∀ n : ℕ, n ∈ (B.image (fun x : ℕ => 2 * x ^ 2) : Finset ℕ) →
      ϑ * (2 * (Y:ℝ) ^ 2) / 32 ≤
      ‖fourierCoeff (fun t => (kF (2 * (Y:ℝ) ^ 2) t - kV (2 * (Y:ℝ) ^ 2) Q t) *
        (kF (2 * (Y:ℝ) ^ 2) t + kV (2 * (Y:ℝ) ^ 2) Q t)) (n:ℤ)‖ := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hxI, hbad⟩ := mem_kBadSet.mp (hB hx)
    obtain ⟨hx1, hx2⟩ := Finset.mem_Ioc.mp hxI
    rw [coeff_diff hX Q _ hsmall]
    have hxY : (x:ℝ) ≤ (Y:ℝ) := by exact_mod_cast hx2
    have hYx : (Y:ℝ) ≤ 2 * (x:ℝ) := by
      have h3 : Y < 2 * x := by omega
      exact_mod_cast h3.le
    have hx0 : (0:ℝ) ≤ (x:ℝ) := Nat.cast_nonneg x
    have hcast : ((2 * x ^ 2 : ℕ) : ℝ) = 2 * (x:ℝ) ^ 2 := by push_cast; ring
    refine Hlow (2 * (Y:ℝ) ^ 2) ϑ Q (2 * x ^ 2) hX hQ2 hQ4 (even_two_mul _) ?_ ?_ hϑ ?_
    · rw [hcast]; nlinarith
    · rw [hcast]; nlinarith
    · rw [hcast] at hbad ⊢
      have h4 : ϑ * (2 * (x:ℝ) ^ 2) = 2 * ϑ * (x:ℝ) ^ 2 := by ring
      rw [h4]
      exact hbad
  have hsum : (B.card : ℝ) * (ϑ * (2 * (Y:ℝ) ^ 2) / 32) ≤
      ∑ n ∈ (B.image (fun x : ℕ => 2 * x ^ 2) : Finset ℕ),
        ‖fourierCoeff (fun t => (kF (2 * (Y:ℝ) ^ 2) t - kV (2 * (Y:ℝ) ^ 2) Q t) *
          (kF (2 * (Y:ℝ) ^ 2) t + kV (2 * (Y:ℝ) ^ 2) Q t)) ((n : ℕ) : ℤ)‖ := by
    rw [← hcard]
    calc ((B.image (fun x : ℕ => 2 * x ^ 2)).card : ℝ) * (ϑ * (2 * (Y:ℝ) ^ 2) / 32)
        = ∑ n ∈ (B.image (fun x : ℕ => 2 * x ^ 2) : Finset ℕ), ϑ * (2 * (Y:ℝ) ^ 2) / 32 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hlow
  have hdual := duality_bound (fun t => kF (2 * (Y:ℝ) ^ 2) t - kV (2 * (Y:ℝ) ^ 2) Q t)
    (fun t => kF (2 * (Y:ℝ) ^ 2) t + kV (2 * (Y:ℝ) ^ 2) Q t)
    (C₁ * (2 * (Y:ℝ) ^ 2) ^ (3/4 + η)) (B.image (fun x : ℕ => 2 * x ^ 2))
    ((kF_memLp hX).sub (kV_memLp hXpos Q)) ((kF_memLp hX).add (kV_memLp hXpos Q)) hsup
  have hE0 : (0:ℝ) ≤ (addEnergy (B.image (fun x : ℕ => 2 * x ^ 2)) : ℝ) := Nat.cast_nonneg _
  have hI1 : (0:ℝ) ≤ ∫ t, ‖kF (2 * (Y:ℝ) ^ 2) t + kV (2 * (Y:ℝ) ^ 2) Q t‖ ^ 2
      ∂AddCircle.haarAddCircle := MeasureTheory.integral_nonneg (fun t => by positivity)
  have hI2 : (0:ℝ) ≤ ∫ t, ‖kF (2 * (Y:ℝ) ^ 2) t - kV (2 * (Y:ℝ) ^ 2) Q t‖ ^ 2
      ∂AddCircle.haarAddCircle := MeasureTheory.integral_nonneg (fun t => by positivity)
  have hp1 : (0:ℝ) < (2 * (Y:ℝ) ^ 2) ^ (1 + η) := Real.rpow_pos_of_pos hXpos _
  have hp2 : (0:ℝ) < (2 * (Y:ℝ) ^ 2) ^ (3/4 + η) := Real.rpow_pos_of_pos hXpos _
  have hpow : ((2 * (Y:ℝ) ^ 2) ^ (1 + η)) ^ 2 *
      (((2 * (Y:ℝ) ^ 2) ^ (3/4 + η)) ^ 2 * (2 * (Y:ℝ) ^ 2) ^ (1 + η)) =
      (2 * (Y:ℝ) ^ 2) ^ (9/2 + 5 * η) := by
    rw [← Real.rpow_natCast ((2 * (Y:ℝ) ^ 2) ^ (1 + η)) 2,
      ← Real.rpow_natCast ((2 * (Y:ℝ) ^ 2) ^ (3/4 + η)) 2,
      ← Real.rpow_mul hXpos.le, ← Real.rpow_mul hXpos.le, ← Real.rpow_add hXpos,
      ← Real.rpow_add hXpos]
    congr 1
    push_cast
    ring
  have hlhs : (0:ℝ) ≤ (B.card : ℝ) * (ϑ * (2 * (Y:ℝ) ^ 2) / 32) := by positivity
  have h4 := pow_le_pow_left₀ hlhs hsum 4
  have hbound : (∫ t, ‖kF (2 * (Y:ℝ) ^ 2) t + kV (2 * (Y:ℝ) ^ 2) Q t‖ ^ 2
        ∂AddCircle.haarAddCircle) ^ 2 *
      ((C₁ * (2 * (Y:ℝ) ^ 2) ^ (3/4 + η)) ^ 2 *
        ∫ t, ‖kF (2 * (Y:ℝ) ^ 2) t - kV (2 * (Y:ℝ) ^ 2) Q t‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      (C₁ * (2 * (Y:ℝ) ^ 2) ^ (1 + η)) ^ 2 *
      ((C₁ * (2 * (Y:ℝ) ^ 2) ^ (3/4 + η)) ^ 2 * (C₁ * (2 * (Y:ℝ) ^ 2) ^ (1 + η))) := by
    apply mul_le_mul (pow_le_pow_left₀ hI1 hSg 2)
      (mul_le_mul_of_nonneg_left hD (by positivity)) (by positivity) (by positivity)
  have hfinal := (h4.trans hdual).trans (mul_le_mul_of_nonneg_right hbound hE0)
  have hrew : (C₁ * (2 * (Y:ℝ) ^ 2) ^ (1 + η)) ^ 2 *
      ((C₁ * (2 * (Y:ℝ) ^ 2) ^ (3/4 + η)) ^ 2 * (C₁ * (2 * (Y:ℝ) ^ 2) ^ (1 + η))) =
      C₁ ^ 5 * (2 * (Y:ℝ) ^ 2) ^ (9/2 + 5 * η) := by
    rw [← hpow]; ring
  rw [hrew] at hfinal
  have hscale : ((B.card : ℝ) * ϑ * (2 * (Y:ℝ) ^ 2)) ^ 4 =
      32 ^ 4 * ((B.card : ℝ) * (ϑ * (2 * (Y:ℝ) ^ 2) / 32)) ^ 4 := by ring
  rw [hscale]
  calc 32 ^ 4 * ((B.card : ℝ) * (ϑ * (2 * (Y:ℝ) ^ 2) / 32)) ^ 4
      ≤ 32 ^ 4 * (C₁ ^ 5 * (2 * (Y:ℝ) ^ 2) ^ (9/2 + 5 * η) *
          (addEnergy (B.image (fun x : ℕ => 2 * x ^ 2)) : ℝ)) :=
        mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = 32 ^ 4 * C₁ ^ 5 * (2 * (Y:ℝ) ^ 2) ^ (9/2 + 5 * η) *
          (addEnergy (B.image (fun x : ℕ => 2 * x ^ 2)) : ℝ) := by ring

/-- scale_fourth_power with eta = eps/10 and square_energy_bound with delta = eps:
(|B| theta X)^4 <= C1 X^(9/2 + eps/2) C2 Y^eps |B|^2 with X = 2 Y^2 gives
|B|^2 <= C3 (Y^(1/2+eps) / theta^2)^2.  Threshold: (2 Y^2)^(-1/8+eps/10) =
2^(-1/8+eps/10) Y^(-1/4+eps/5) <= 2^(-1/8+eps/10) Y^(-1/4+eps/2). -/
theorem scale_count_large {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∃ K : ℝ, 0 < K ∧
    ∃ Y₀ : ℕ, 1 ≤ Y₀ ∧ ∀ (Y : ℕ) (ϑ : ℝ), Y₀ ≤ Y → K * (Y:ℝ) ^ (-1/4 + ε/2) ≤ ϑ →
      ((kBadSet ϑ (Finset.Ioc (Y / 2) Y)).card : ℝ) ≤ C * (1 / ϑ ^ 2) * (Y:ℝ) ^ (1/2 + ε) := by
  have hη : 0 < ε / 10 := by positivity
  obtain ⟨C₁, hC₁, K₁, hK₁, Y₁, hY₁, H4⟩ := scale_fourth_power hη
  obtain ⟨C₂, hC₂, HE⟩ := square_energy_bound hε
  have h2pos : (0:ℝ) < (2:ℝ) ^ (-1/8 + ε/10) := Real.rpow_pos_of_pos (by norm_num) _
  have h2pos' : (0:ℝ) < (2:ℝ) ^ (1/2 + ε/2) := Real.rpow_pos_of_pos (by norm_num) _
  have hDpos : 0 < C₁ * C₂ * (2:ℝ) ^ (1/2 + ε/2) := by positivity
  refine ⟨Real.sqrt (C₁ * C₂ * (2:ℝ) ^ (1/2 + ε/2)) + 1, by positivity,
    K₁ * (2:ℝ) ^ (-1/8 + ε/10), by positivity, Y₁, hY₁, ?_⟩
  intro Y ϑ hY hϑ
  have hYn : 1 ≤ Y := hY₁.trans hY
  have hY1 : (1:ℝ) ≤ (Y:ℝ) := by exact_mod_cast hYn
  have hYpos : (0:ℝ) < (Y:ℝ) := by linarith
  have hXpos : (0:ℝ) < 2 * (Y:ℝ) ^ 2 := by positivity
  have hXrpow : ∀ e : ℝ, (2 * (Y:ℝ) ^ 2) ^ e = (2:ℝ) ^ e * (Y:ℝ) ^ (2 * e) := by
    intro e
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (Y:ℝ) 2,
      ← Real.rpow_mul hYpos.le]
    norm_num
  have hϑpos : 0 < ϑ :=
    lt_of_lt_of_le (mul_pos (by positivity) (Real.rpow_pos_of_pos hYpos _)) hϑ
  have hthr : K₁ * (2 * (Y:ℝ) ^ 2) ^ (-1/8 + ε/10) ≤ ϑ := by
    refine le_trans ?_ hϑ
    rw [hXrpow, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK₁.le
    apply mul_le_mul_of_nonneg_left _ h2pos.le
    apply Real.rpow_le_rpow_of_exponent_le hY1
    linarith
  have hBsub : kBadSet ϑ (Finset.Ioc (Y / 2) Y) ⊆ Finset.Icc 1 Y := by
    intro x hx
    have hx' := kBadSet_subset _ _ hx
    rw [Finset.mem_Ioc] at hx'
    rw [Finset.mem_Icc]
    omega
  have h4 := H4 Y ϑ (kBadSet ϑ (Finset.Ioc (Y / 2) Y)) hY hthr (Finset.Subset.refl _)
  have hE := HE Y (kBadSet ϑ (Finset.Ioc (Y / 2) Y)) hYn hBsub
  have hRpos : 0 < (Y:ℝ) ^ (1/2 + ε) := Real.rpow_pos_of_pos hYpos _
  have hN0 : (0:ℝ) ≤ ((kBadSet ϑ (Finset.Ioc (Y / 2) Y)).card : ℝ) := Nat.cast_nonneg _
  have hsplit : (2 * (Y:ℝ) ^ 2) ^ (9/2 + 5 * (ε/10)) =
      (2 * (Y:ℝ) ^ 2) ^ 4 * ((2:ℝ) ^ (1/2 + ε/2) * (Y:ℝ) ^ (1 + ε)) := by
    have he1 : (9/2 + 5 * (ε/10) : ℝ) = ((4:ℕ):ℝ) + (1/2 + ε/2) := by push_cast; ring
    have he2 : (2 * (1/2 + ε/2) : ℝ) = 1 + ε := by ring
    rw [he1, Real.rpow_add hXpos, Real.rpow_natCast, hXrpow, he2]
  have hYR : (Y:ℝ) ^ (1 + ε) * (Y:ℝ) ^ ε = ((Y:ℝ) ^ (1/2 + ε)) ^ 2 := by
    rw [← Real.rpow_add hYpos, ← Real.rpow_natCast ((Y:ℝ) ^ (1/2 + ε)) 2,
      ← Real.rpow_mul hYpos.le]
    congr 1
    push_cast
    ring
  rcases eq_or_lt_of_le hN0 with hzero | hNpos
  · rw [← hzero]
    positivity
  · have hmain : (((kBadSet ϑ (Finset.Ioc (Y / 2) Y)).card : ℝ) * ϑ ^ 2) ^ 2 *
        ((2 * (Y:ℝ) ^ 2) ^ 4 * ((kBadSet ϑ (Finset.Ioc (Y / 2) Y)).card : ℝ) ^ 2) ≤
        (C₁ * C₂ * (2:ℝ) ^ (1/2 + ε/2)) * ((Y:ℝ) ^ (1/2 + ε)) ^ 2 *
        ((2 * (Y:ℝ) ^ 2) ^ 4 * ((kBadSet ϑ (Finset.Ioc (Y / 2) Y)).card : ℝ) ^ 2) := by
      calc (((kBadSet ϑ (Finset.Ioc (Y / 2) Y)).card : ℝ) * ϑ ^ 2) ^ 2 *
            ((2 * (Y:ℝ) ^ 2) ^ 4 * ((kBadSet ϑ (Finset.Ioc (Y / 2) Y)).card : ℝ) ^ 2)
          = (((kBadSet ϑ (Finset.Ioc (Y / 2) Y)).card : ℝ) * ϑ * (2 * (Y:ℝ) ^ 2)) ^ 4 := by ring
        _ ≤ C₁ * (2 * (Y:ℝ) ^ 2) ^ (9/2 + 5 * (ε/10)) *
            (addEnergy ((kBadSet ϑ (Finset.Ioc (Y / 2) Y)).image (fun x : ℕ => 2 * x ^ 2)) : ℝ) :=
          h4
        _ ≤ C₁ * (2 * (Y:ℝ) ^ 2) ^ (9/2 + 5 * (ε/10)) *
            (C₂ * (Y:ℝ) ^ ε * ((kBadSet ϑ (Finset.Ioc (Y / 2) Y)).card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
        _ = (C₁ * C₂ * (2:ℝ) ^ (1/2 + ε/2)) * ((Y:ℝ) ^ (1/2 + ε)) ^ 2 *
            ((2 * (Y:ℝ) ^ 2) ^ 4 * ((kBadSet ϑ (Finset.Ioc (Y / 2) Y)).card : ℝ) ^ 2) := by
          rw [hsplit, ← hYR]
          ring
    have hsq0 : (((kBadSet ϑ (Finset.Ioc (Y / 2) Y)).card : ℝ) * ϑ ^ 2) ^ 2 ≤
        (C₁ * C₂ * (2:ℝ) ^ (1/2 + ε/2)) * ((Y:ℝ) ^ (1/2 + ε)) ^ 2 :=
      le_of_mul_le_mul_right hmain (by positivity)
    have hsq : (((kBadSet ϑ (Finset.Ioc (Y / 2) Y)).card : ℝ) * ϑ ^ 2) ^ 2 ≤
        (Real.sqrt (C₁ * C₂ * (2:ℝ) ^ (1/2 + ε/2)) * (Y:ℝ) ^ (1/2 + ε)) ^ 2 := by
      have hexp : (Real.sqrt (C₁ * C₂ * (2:ℝ) ^ (1/2 + ε/2)) * (Y:ℝ) ^ (1/2 + ε)) ^ 2 =
          (C₁ * C₂ * (2:ℝ) ^ (1/2 + ε/2)) * ((Y:ℝ) ^ (1/2 + ε)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hDpos.le]
      rw [hexp]
      exact hsq0
    have hle : ((kBadSet ϑ (Finset.Ioc (Y / 2) Y)).card : ℝ) * ϑ ^ 2 ≤
        Real.sqrt (C₁ * C₂ * (2:ℝ) ^ (1/2 + ε/2)) * (Y:ℝ) ^ (1/2 + ε) :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hsq
    have hrew : (Real.sqrt (C₁ * C₂ * (2:ℝ) ^ (1/2 + ε/2)) + 1) * (1 / ϑ ^ 2) *
        (Y:ℝ) ^ (1/2 + ε) =
        ((Real.sqrt (C₁ * C₂ * (2:ℝ) ^ (1/2 + ε/2)) + 1) * (Y:ℝ) ^ (1/2 + ε)) / ϑ ^ 2 := by
      ring
    rw [hrew, le_div_iff₀ (by positivity)]
    linarith

/-- Three cases: Y below Y0 (count <= Y <= Y0); theta below K Y^(-1/4+eps/2) (count <= Y
<= K^2 theta^(-2) Y^(1/2+eps)); otherwise scale_count_large. -/
theorem scale_count_all {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧
    ∀ (Y : ℕ) (ϑ : ℝ), 1 ≤ Y → 0 < ϑ → ϑ ≤ 1 →
      ((kBadSet ϑ (Finset.Ioc (Y / 2) Y)).card : ℝ) ≤ C * (1 / ϑ ^ 2) * (Y:ℝ) ^ (1/2 + ε) := by
  obtain ⟨C₁, hC₁, K, hK, Y₀, hY₀, H⟩ := scale_count_large hε
  have hY₀r : (0:ℝ) ≤ (Y₀:ℝ) := Nat.cast_nonneg _
  refine ⟨C₁ + (Y₀:ℝ) + K ^ 2, by positivity, ?_⟩
  intro Y ϑ hYn hϑ0 hϑ1
  have hY1 : (1:ℝ) ≤ (Y:ℝ) := by exact_mod_cast hYn
  have hYpos : (0:ℝ) < (Y:ℝ) := by linarith
  have hcard : ((kBadSet ϑ (Finset.Ioc (Y / 2) Y)).card : ℝ) ≤ (Y:ℝ) := by
    have h1 : (kBadSet ϑ (Finset.Ioc (Y / 2) Y)).card ≤ (Finset.Ioc (Y / 2) Y).card :=
      Finset.card_le_card (kBadSet_subset _ _)
    rw [Nat.card_Ioc] at h1
    have h2 : (kBadSet ϑ (Finset.Ioc (Y / 2) Y)).card ≤ Y := h1.trans (Nat.sub_le _ _)
    exact_mod_cast h2
  have hR1 : 1 ≤ (Y:ℝ) ^ (1/2 + ε) := Real.one_le_rpow hY1 (by linarith)
  have hϑ2 : 0 < ϑ ^ 2 := by positivity
  have hT1 : 1 ≤ 1 / ϑ ^ 2 := by
    rw [le_div_iff₀ hϑ2]
    nlinarith
  have hTR : 1 ≤ (1 / ϑ ^ 2) * (Y:ℝ) ^ (1/2 + ε) := by nlinarith
  have hK2 : 0 ≤ K ^ 2 := by positivity
  have hfin : ∀ c : ℝ, c ≤ C₁ + (Y₀:ℝ) + K ^ 2 →
      c * ((1 / ϑ ^ 2) * (Y:ℝ) ^ (1/2 + ε)) ≤
        (C₁ + (Y₀:ℝ) + K ^ 2) * (1 / ϑ ^ 2) * (Y:ℝ) ^ (1/2 + ε) := by
    intro c hc
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  rcases lt_or_ge Y Y₀ with hlt | hge
  · have h3 : (Y:ℝ) ≤ (Y₀:ℝ) := by exact_mod_cast hlt.le
    calc ((kBadSet ϑ (Finset.Ioc (Y / 2) Y)).card : ℝ) ≤ (Y:ℝ) := hcard
      _ ≤ (Y₀:ℝ) := h3
      _ ≤ (Y₀:ℝ) * ((1 / ϑ ^ 2) * (Y:ℝ) ^ (1/2 + ε)) := le_mul_of_one_le_right hY₀r hTR
      _ ≤ (C₁ + (Y₀:ℝ) + K ^ 2) * (1 / ϑ ^ 2) * (Y:ℝ) ^ (1/2 + ε) := hfin _ (by linarith)
  · rcases lt_or_ge ϑ (K * (Y:ℝ) ^ (-1/4 + ε/2)) with hsm | hbig
    · have hPpos : 0 < (Y:ℝ) ^ (-1/4 + ε/2) := Real.rpow_pos_of_pos hYpos _
      have hYP : (Y:ℝ) * ((Y:ℝ) ^ (-1/4 + ε/2)) ^ 2 = (Y:ℝ) ^ (1/2 + ε) := by
        have h1 : ((Y:ℝ) ^ (-1/4 + ε/2)) ^ 2 = (Y:ℝ) ^ (-1/2 + ε) := by
          rw [← Real.rpow_natCast ((Y:ℝ) ^ (-1/4 + ε/2)) 2, ← Real.rpow_mul hYpos.le]
          congr 1
          push_cast
          ring
        have h2 : (Y:ℝ) ^ (1/2 + ε) = (Y:ℝ) ^ ((1:ℝ) + (-1/2 + ε)) := by
          congr 1
          ring
        rw [h1, h2, Real.rpow_add hYpos 1 (-1/2 + ε), Real.rpow_one]
      have hsq : ϑ ^ 2 ≤ K ^ 2 * ((Y:ℝ) ^ (-1/4 + ε/2)) ^ 2 := by
        have h1 := pow_le_pow_left₀ hϑ0.le hsm.le 2
        rwa [mul_pow] at h1
      have h5 : (Y:ℝ) * ϑ ^ 2 ≤ K ^ 2 * (Y:ℝ) ^ (1/2 + ε) := by
        calc (Y:ℝ) * ϑ ^ 2 ≤ (Y:ℝ) * (K ^ 2 * ((Y:ℝ) ^ (-1/4 + ε/2)) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq hYpos.le
          _ = K ^ 2 * ((Y:ℝ) * ((Y:ℝ) ^ (-1/4 + ε/2)) ^ 2) := by ring
          _ = K ^ 2 * (Y:ℝ) ^ (1/2 + ε) := by rw [hYP]
      have h6 : (Y:ℝ) ≤ K ^ 2 * ((1 / ϑ ^ 2) * (Y:ℝ) ^ (1/2 + ε)) := by
        have h7 : K ^ 2 * ((1 / ϑ ^ 2) * (Y:ℝ) ^ (1/2 + ε)) =
            K ^ 2 * (Y:ℝ) ^ (1/2 + ε) / ϑ ^ 2 := by ring
        rw [h7, le_div_iff₀ hϑ2]
        exact h5
      calc ((kBadSet ϑ (Finset.Ioc (Y / 2) Y)).card : ℝ) ≤ (Y:ℝ) := hcard
        _ ≤ K ^ 2 * ((1 / ϑ ^ 2) * (Y:ℝ) ^ (1/2 + ε)) := h6
        _ ≤ (C₁ + (Y₀:ℝ) + K ^ 2) * (1 / ϑ ^ 2) * (Y:ℝ) ^ (1/2 + ε) := hfin _ (by linarith)
    · calc ((kBadSet ϑ (Finset.Ioc (Y / 2) Y)).card : ℝ)
          ≤ C₁ * (1 / ϑ ^ 2) * (Y:ℝ) ^ (1/2 + ε) := H Y ϑ hge hbig
        _ = C₁ * ((1 / ϑ ^ 2) * (Y:ℝ) ^ (1/2 + ε)) := by ring
        _ ≤ (C₁ + (Y₀:ℝ) + K ^ 2) * (1 / ϑ ^ 2) * (Y:ℝ) ^ (1/2 + ε) := hfin _ (by linarith)

/-- Strong induction on Y, using (Y / 2 : nat) <= Y / 2 and
2^(-a) / (1 - 2^(-a)) + 1 = 1 / (1 - 2^(-a)). -/
theorem dyadic_sum (a K : ℝ) (ha : 0 < a) (hK : 0 ≤ K) (f : ℕ → ℕ) (h0 : f 0 = 0)
    (hstep : ∀ Y : ℕ, 1 ≤ Y → (f Y : ℝ) ≤ (f (Y / 2) : ℝ) + K * (Y:ℝ) ^ a) :
    ∀ Y : ℕ, (f Y : ℝ) ≤ K / (1 - (2:ℝ) ^ (-a)) * (Y:ℝ) ^ a := by
  have hc1 : (2:ℝ) ^ (-a) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hc0 : 0 < (2:ℝ) ^ (-a) := Real.rpow_pos_of_pos (by norm_num) _
  have hden : 0 < 1 - (2:ℝ) ^ (-a) := by linarith
  have hKd : 0 ≤ K / (1 - (2:ℝ) ^ (-a)) := div_nonneg hK hden.le
  intro Y
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
    rcases Nat.eq_zero_or_pos Y with hY | hY
    · subst hY
      rw [h0]
      have hz : ((0:ℕ):ℝ) ^ a = 0 := by
        rw [Nat.cast_zero]
        exact Real.zero_rpow ha.ne'
      rw [hz, Nat.cast_zero, mul_zero]
    · have h1 := hstep Y hY
      have h2 := ih (Y / 2) (Nat.div_lt_self hY (by norm_num))
      have hcast : ((Y / 2 : ℕ) : ℝ) ≤ (Y:ℝ) / 2 := by
        have h3 := Nat.cast_div_le (α := ℝ) (m := Y) (n := 2)
        simpa using h3
      have hpow : ((Y / 2 : ℕ) : ℝ) ^ a ≤ ((Y:ℝ) / 2) ^ a :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hcast ha.le
      have hdiv : ((Y:ℝ) / 2) ^ a = (Y:ℝ) ^ a * (2:ℝ) ^ (-a) := by
        rw [Real.div_rpow (Nat.cast_nonneg _) (by norm_num), Real.rpow_neg (by norm_num),
          div_eq_mul_inv]
      have hYa : 0 ≤ (Y:ℝ) ^ a := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have h3 : K / (1 - (2:ℝ) ^ (-a)) * ((Y / 2 : ℕ) : ℝ) ^ a ≤
          K / (1 - (2:ℝ) ^ (-a)) * ((Y:ℝ) ^ a * (2:ℝ) ^ (-a)) := by
        rw [← hdiv]
        exact mul_le_mul_of_nonneg_left hpow hKd
      have h4 : K / (1 - (2:ℝ) ^ (-a)) * ((Y:ℝ) ^ a * (2:ℝ) ^ (-a)) + K * (Y:ℝ) ^ a =
          K / (1 - (2:ℝ) ^ (-a)) * (Y:ℝ) ^ a := by
        have hne : 1 - (2:ℝ) ^ (-a) ≠ 0 := hden.ne'
        field_simp
        ring
      linarith

/-- Proved: dyadic summation of the one-scale count.  Keep as is. -/
theorem final_bound : ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 < Cε ∧ ∀ (X ϑ : ℝ), 2 ≤ X → 0 < ϑ → ϑ ≤ 1 →
    ((kBadSet ϑ (Finset.Icc 2 (Nat.floor X))).card : ℝ) ≤ Cε * (1 / ϑ ^ 2) * X ^ (1/2 + ε) := by
  intro ε hε
  obtain ⟨C, hC, H⟩ := scale_count_all hε
  have ha : 0 < 1/2 + ε := by linarith
  have h2 : (2:ℝ) ^ (-(1/2 + ε)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hden : 0 < 1 - (2:ℝ) ^ (-(1/2 + ε)) := by linarith
  refine ⟨C / (1 - (2:ℝ) ^ (-(1/2 + ε))), div_pos hC hden, ?_⟩
  intro X ϑ hX h0 h1
  have hK : 0 ≤ C * (1 / ϑ ^ 2) := by positivity
  have hstep : ∀ Y : ℕ, 1 ≤ Y →
      (((kBadSet ϑ (Finset.Icc 1 Y)).card : ℕ) : ℝ) ≤
        (((kBadSet ϑ (Finset.Icc 1 (Y / 2))).card : ℕ) : ℝ) +
          C * (1 / ϑ ^ 2) * (Y:ℝ) ^ (1/2 + ε) := by
    intro Y hY
    have hsub : kBadSet ϑ (Finset.Icc 1 Y) ⊆
        kBadSet ϑ (Finset.Icc 1 (Y / 2)) ∪ kBadSet ϑ (Finset.Ioc (Y / 2) Y) := by
      intro x hx
      obtain ⟨hxI, hb⟩ := mem_kBadSet.mp hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hxI
      by_cases hc : x ≤ Y / 2
      · exact Finset.mem_union_left _ (mem_kBadSet.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, hc⟩, hb⟩)
      · exact Finset.mem_union_right _
          (mem_kBadSet.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hx2⟩, hb⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc' : ((kBadSet ϑ (Finset.Icc 1 Y)).card : ℝ) ≤
        ((kBadSet ϑ (Finset.Icc 1 (Y / 2))).card : ℝ) +
          ((kBadSet ϑ (Finset.Ioc (Y / 2) Y)).card : ℝ) := by exact_mod_cast hc
    linarith [H Y ϑ hY h0 h1]
  have h00 : (kBadSet ϑ (Finset.Icc 1 0)).card = 0 := by simp [kBadSet]
  have hdy := dyadic_sum (1/2 + ε) (C * (1 / ϑ ^ 2)) ha hK
    (fun Y => (kBadSet ϑ (Finset.Icc 1 Y)).card) h00 hstep (Nat.floor X)
  have hsub2 : kBadSet ϑ (Finset.Icc 2 (Nat.floor X)) ⊆
      kBadSet ϑ (Finset.Icc 1 (Nat.floor X)) := by
    intro x hx
    obtain ⟨hxI, hb⟩ := mem_kBadSet.mp hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hxI
    exact mem_kBadSet.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hx2⟩, hb⟩
  have hc2 : ((kBadSet ϑ (Finset.Icc 2 (Nat.floor X))).card : ℝ) ≤
      ((kBadSet ϑ (Finset.Icc 1 (Nat.floor X))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub2
  have hfl : ((Nat.floor X : ℕ) : ℝ) ^ (1/2 + ε) ≤ X ^ (1/2 + ε) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) ha.le
  calc ((kBadSet ϑ (Finset.Icc 2 (Nat.floor X))).card : ℝ)
      ≤ ((kBadSet ϑ (Finset.Icc 1 (Nat.floor X))).card : ℝ) := hc2
    _ ≤ C * (1 / ϑ ^ 2) / (1 - (2:ℝ) ^ (-(1/2 + ε))) * ((Nat.floor X : ℕ) : ℝ) ^ (1/2 + ε) := hdy
    _ ≤ C * (1 / ϑ ^ 2) / (1 - (2:ℝ) ^ (-(1/2 + ε))) * X ^ (1/2 + ε) :=
        mul_le_mul_of_nonneg_left hfl (by positivity)
    _ = C / (1 - (2:ℝ) ^ (-(1/2 + ε))) * (1 / ϑ ^ 2) * X ^ (1/2 + ε) := by ring

end KcSq

theorem Conjectures.Goldbach.KcDeviationSquaresCount : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let R := fun n : ℕ => ∑ p ∈ Finset.range (n+1), w p * w (n-p); let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 < Cε ∧ ∀ (X ϑ : ℝ), 2 ≤ X → 0 < ϑ → ϑ ≤ 1 → ((Finset.Icc 2 (Nat.floor X)).filter (fun x : ℕ => |R (2 * x ^ 2) - ((2 * x ^ 2 : ℕ) : ℝ) * S (2 * x ^ 2)| > 2 * ϑ * (x : ℝ) ^ 2)).card ≤ Cε * (1 / ϑ ^ 2) * X ^ (1/2 + ε)) := by
  classical
  intro w twin C2 R S ε hε
  obtain ⟨C, hC, h⟩ := KcSq.final_bound ε hε
  exact ⟨C, hC, fun X ϑ hX h0 h1 => h X ϑ hX h0 h1⟩
