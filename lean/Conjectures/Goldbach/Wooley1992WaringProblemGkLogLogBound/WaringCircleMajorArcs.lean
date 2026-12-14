import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleCore
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleSingular
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleSingularPos
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleIntegral

/-!
# Hardy-Littlewood Circle Method: Major Arcs Approximation and Lower Bound

This file proves Section 5 of the Wooley 1992 Waring circle method assembly:
- Major arc definitions `majorArc` and `majorArcs` on `[Q / P^k, 1 + Q / P^k]`
- Pairwise disjointness, measurability, and minor-arc complement separation
- Elementary block-averaging Weyl sum approximation on major arcs
- Exact major-arc main term factorization into `singularSeriesPartial` and truncated `singularIntegral`
- Uniform error bound `O_k(P^(3k - 1/2))` for `Q ≤ P^(1/4)`
- Single-residual and convolution-swapped smooth major-arc lower bounds
-/

namespace Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleAssembly

open MeasureTheory Finset

/-! ## Section 5a: Major Arc Geometry and Periodicity -/

/-- A single major arc `M(q, a) = [a/q - Q/P^k, a/q + Q/P^k]`. -/
noncomputable def majorArc (k P Q q a : ℕ) : Set ℝ :=
  Set.Icc ((a : ℝ) / (q : ℝ) - (Q : ℝ) / (P : ℝ) ^ k)
    ((a : ℝ) / (q : ℝ) + (Q : ℝ) / (P : ℝ) ^ k)

/-- The union of all major arcs for `1 ≤ q ≤ Q` and `1 ≤ a ≤ q` with `gcd(a, q) = 1`. -/
noncomputable def majorArcs (k P Q : ℕ) : Set ℝ :=
  ⋃ q ∈ Finset.Icc 1 Q,
    ⋃ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
      majorArc k P Q q a

lemma measurableSet_majorArc (k P Q q a : ℕ) : MeasurableSet (majorArc k P Q q a) :=
  measurableSet_Icc

lemma measurableSet_majorArcs (k P Q : ℕ) : MeasurableSet (majorArcs k P Q) := by
  unfold majorArcs
  refine Finset.measurableSet_biUnion _ (fun q _ => ?_)
  exact Finset.measurableSet_biUnion _ (fun a _ => measurableSet_majorArc k P Q q a)

/-- Each major arc lies inside `(Q / P^k, 1 + Q / P^k]` whenever `2 * Q^2 < P^k`. -/
lemma majorArc_subset_Ioc {k P Q q a : ℕ} (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (hQ2 : 2 * (Q : ℝ) ^ 2 < (P : ℝ) ^ k)
    (hq : q ∈ Finset.Icc 1 Q) (ha : a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)) :
    majorArc k P Q q a ⊆ Set.Ioc ((Q : ℝ) / (P : ℝ) ^ k) (1 + (Q : ℝ) / (P : ℝ) ^ k) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hPk_pos : (0 : ℝ) < (P : ℝ) ^ k := pow_pos hP_pos k
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
  have haq : a ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq_le_Q : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
  have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
  have ha_le_q : (a : ℝ) ≤ (q : ℝ) := by exact_mod_cast haq
  have hΔ_lt : 2 * ((Q : ℝ) / (P : ℝ) ^ k) < 1 / (Q : ℝ) := by
    rw [show 2 * ((Q : ℝ) / (P : ℝ) ^ k) = (2 * (Q : ℝ)) / (P : ℝ) ^ k by ring]
    rw [div_lt_div_iff₀ hPk_pos hQ_pos]
    nlinarith
  have h1Q_le : 1 / (Q : ℝ) ≤ (a : ℝ) / (q : ℝ) := by
    rw [div_le_div_iff₀ hQ_pos hq_pos]
    nlinarith
  have haq_le1 : (a : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr ha_le_q
  intro α hα
  exact ⟨by linarith [hα.1], by linarith [hα.2]⟩

/-- Distinct major arcs are pairwise disjoint whenever `2 * Q^3 < P^k`. -/
lemma majorArc_disjoint {k P Q q₁ a₁ q₂ a₂ : ℕ} (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (hQ3 : 2 * (Q : ℝ) ^ 3 < (P : ℝ) ^ k)
    (hq₁ : q₁ ∈ Finset.Icc 1 Q) (ha₁ : a₁ ∈ (Finset.Icc 1 q₁).filter (fun a => Nat.Coprime a q₁))
    (hq₂ : q₂ ∈ Finset.Icc 1 Q) (ha₂ : a₂ ∈ (Finset.Icc 1 q₂).filter (fun a => Nat.Coprime a q₂))
    (hne : (q₁, a₁) ≠ (q₂, a₂)) :
    Disjoint (majorArc k P Q q₁ a₁) (majorArc k P Q q₂ a₂) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hPk_pos : (0 : ℝ) < (P : ℝ) ^ k := pow_pos hP_pos k
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq₁).1
  have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq₂).1
  have hq₁_le : (q₁ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq₁).2
  have hq₂_le : (q₂ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq₂).2
  have hcop₁ : Nat.Coprime a₁ q₁ := (Finset.mem_filter.mp ha₁).2
  have hcop₂ : Nat.Coprime a₂ q₂ := (Finset.mem_filter.mp ha₂).2
  have hfrac_ne : (a₁ : ℤ) * (q₂ : ℤ) ≠ (a₂ : ℤ) * (q₁ : ℤ) := by
    intro heq
    have hnat : a₁ * q₂ = a₂ * q₁ := by exact_mod_cast heq
    have hq1_dvd : q₁ ∣ q₂ := by
      have hdvd : q₁ ∣ a₁ * q₂ := ⟨a₂, by linarith⟩
      exact hcop₁.symm.dvd_of_dvd_mul_left hdvd
    have hq2_dvd : q₂ ∣ q₁ := by
      have hdvd : q₂ ∣ a₂ * q₁ := ⟨a₁, by linarith⟩
      exact hcop₂.symm.dvd_of_dvd_mul_left hdvd
    have hqeq : q₁ = q₂ := Nat.dvd_antisymm hq1_dvd hq2_dvd
    subst hqeq
    have haeq : a₁ = a₂ := Nat.eq_of_mul_eq_mul_right (Finset.mem_Icc.mp hq₁).1 hnat
    exact hne (Prod.ext rfl haeq)
  have hdiff_ge1 : (1 : ℝ) ≤ |((a₁ : ℤ) * (q₂ : ℤ) - (a₂ : ℤ) * (q₁ : ℤ) : ℝ)| := by
    have hne_z : (a₁ : ℤ) * (q₂ : ℤ) - (a₂ : ℤ) * (q₁ : ℤ) ≠ 0 := sub_ne_zero.mpr hfrac_ne
    have h1 : (1 : ℤ) ≤ |(a₁ : ℤ) * (q₂ : ℤ) - (a₂ : ℤ) * (q₁ : ℤ)| := Int.one_le_abs hne_z
    exact_mod_cast h1
  have hcenter_sep : 1 / ((Q : ℝ) ^ 2) ≤ |(a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ)| := by
    have hsub : (a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ) =
        ((a₁ : ℝ) * (q₂ : ℝ) - (a₂ : ℝ) * (q₁ : ℝ)) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
      field_simp [hq₁_pos.ne', hq₂_pos.ne']
    rw [hsub, abs_div, abs_of_pos (mul_pos hq₁_pos hq₂_pos)]
    have hnum : (1 : ℝ) ≤ |(a₁ : ℝ) * (q₂ : ℝ) - (a₂ : ℝ) * (q₁ : ℝ)| := by
      simpa using hdiff_ge1
    have hden : (q₁ : ℝ) * (q₂ : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith
    calc
      1 / ((Q : ℝ) ^ 2) ≤ 1 / ((q₁ : ℝ) * (q₂ : ℝ)) :=
        one_div_le_one_div_of_le (mul_pos hq₁_pos hq₂_pos) hden
      _ ≤ |(a₁ : ℝ) * (q₂ : ℝ) - (a₂ : ℝ) * (q₁ : ℝ)| / ((q₁ : ℝ) * (q₂ : ℝ)) :=
        div_le_div_of_nonneg_right hnum (mul_pos hq₁_pos hq₂_pos).le
  have h2Δ_lt : 2 * ((Q : ℝ) / (P : ℝ) ^ k) < 1 / ((Q : ℝ) ^ 2) := by
    rw [show 2 * ((Q : ℝ) / (P : ℝ) ^ k) = (2 * (Q : ℝ)) / (P : ℝ) ^ k by ring]
    rw [div_lt_div_iff₀ hPk_pos (pow_pos hQ_pos 2)]
    nlinarith
  rw [Set.disjoint_left]
  intro α hα₁ hα₂
  have hd₁ : |α - (a₁ : ℝ) / (q₁ : ℝ)| ≤ (Q : ℝ) / (P : ℝ) ^ k :=
    abs_le.mpr ⟨by linarith [hα₁.1], by linarith [hα₁.2]⟩
  have hd₂ : |α - (a₂ : ℝ) / (q₂ : ℝ)| ≤ (Q : ℝ) / (P : ℝ) ^ k :=
    abs_le.mpr ⟨by linarith [hα₂.1], by linarith [hα₂.2]⟩
  have htri : |(a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ)| ≤
      |α - (a₁ : ℝ) / (q₁ : ℝ)| + |α - (a₂ : ℝ) / (q₂ : ℝ)| := by
    have heq : (a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ) =
        -(α - (a₁ : ℝ) / (q₁ : ℝ)) + (α - (a₂ : ℝ) / (q₂ : ℝ)) := by ring
    rw [heq]
    exact le_trans (abs_add_le _ _) (by rw [abs_neg])
  linarith

/-- Any point in `(Q/P^k, 1 + Q/P^k] \ majorArcs` is separated from every reduced fraction `a/q` with `1 ≤ q ≤ Q`. -/
lemma minorArc_not_close_to_rat {k P Q : ℕ} (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (hQ2 : 2 * (Q : ℝ) ^ 2 < (P : ℝ) ^ k)
    {α : ℝ} (hα_Ioc : α ∈ Set.Ioc ((Q : ℝ) / (P : ℝ) ^ k) (1 + (Q : ℝ) / (P : ℝ) ^ k))
    (hα_not : α ∉ majorArcs k P Q)
    {q : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ Q) {a : ℤ} (hcop : Int.gcd a q = 1) :
    (Q : ℝ) / (P : ℝ) ^ k < |α - (a : ℝ) / (q : ℝ)| := by
  by_contra hle
  push Not at hle
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hPk_pos : (0 : ℝ) < (P : ℝ) ^ k := pow_pos hP_pos k
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq_le_Q : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
  have hΔ_lt : 2 * ((Q : ℝ) / (P : ℝ) ^ k) < 1 / (Q : ℝ) := by
    rw [show 2 * ((Q : ℝ) / (P : ℝ) ^ k) = (2 * (Q : ℝ)) / (P : ℝ) ^ k by ring]
    rw [div_lt_div_iff₀ hPk_pos hQ_pos]
    nlinarith
  have ha_pos : (0 : ℝ) < (a : ℝ) / (q : ℝ) := by linarith [hα_Ioc.1, (abs_le.mp hle).2]
  have ha_gt0 : (0 : ℤ) < a := by
    have : (0 : ℝ) < (a : ℝ) := by
      have h1 := mul_pos ha_pos hq_pos
      rwa [div_mul_cancel₀ _ hq_pos.ne'] at h1
    exact_mod_cast this
  have ha_lt_q1 : (a : ℝ) / (q : ℝ) < 1 + 1 / (q : ℝ) := by
    have h1Q_le_1q : 1 / (Q : ℝ) ≤ 1 / (q : ℝ) := one_div_le_one_div_of_le hq_pos hq_le_Q
    linarith [hα_Ioc.2, (abs_le.mp hle).1]
  have ha_le_q : a ≤ (q : ℤ) := by
    have h1 : (a : ℝ) < (q : ℝ) + 1 := by
      have hmul := mul_lt_mul_of_pos_right ha_lt_q1 hq_pos
      rw [div_mul_cancel₀ _ hq_pos.ne'] at hmul
      have hr : (1 + 1 / (q : ℝ)) * (q : ℝ) = (q : ℝ) + 1 := by field_simp [hq_pos.ne']
      linarith
    have h2 : a < (q : ℤ) + 1 := by exact_mod_cast h1
    omega
  set aN : ℕ := a.toNat
  have haN_cast : (aN : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have haN_real : (aN : ℝ) = (a : ℝ) := by exact_mod_cast haN_cast
  have haN_ge1 : 1 ≤ aN := by omega
  have haN_le_q : aN ≤ q := by omega
  have hcopN : Nat.Coprime aN q := by
    unfold Nat.Coprime
    have habs : a.natAbs = aN := by omega
    rwa [← habs]
  have hmem : α ∈ majorArcs k P Q := by
    unfold majorArcs
    refine Set.mem_iUnion₂.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq1, hqQ⟩, ?_⟩
    refine Set.mem_iUnion₂.mpr ⟨aN, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨haN_ge1, haN_le_q⟩, hcopN⟩, ?_⟩
    rw [majorArc, haN_real]
    exact ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩
  exact hα_not hmem

private lemma integrableOn_finset_biUnion_aux {α E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace α] {μ : Measure α} {ι : Type*} (s : Finset ι) (t : ι → Set α)
    {f : α → E} (h : ∀ i ∈ s, IntegrableOn f (t i) μ) :
    IntegrableOn f (⋃ i ∈ s, t i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (⋃ i ∈ insert a s, t i) = t a ∪ ⋃ i ∈ s, t i := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union, exists_prop]
      aesop
    rw [heq]
    exact (h a (Finset.mem_insert_self a s)).union
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Integral of a continuous function over `majorArcs` equals the sum of centered interval integrals. -/
lemma setIntegral_majorArcs_eq_sum {k P Q : ℕ} (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (hQ3 : 2 * (Q : ℝ) ^ 3 < (P : ℝ) ^ k) {F : ℝ → ℂ} (hF : Continuous F) :
    (∫ α in majorArcs k P Q, F α) =
      ∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          ∫ β in (-(Q : ℝ) / (P : ℝ) ^ k)..((Q : ℝ) / (P : ℝ) ^ k),
            F ((a : ℝ) / (q : ℝ) + β) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hPk_pos : (0 : ℝ) < (P : ℝ) ^ k := pow_pos hP_pos k
  have hΔ_nonneg : (0 : ℝ) ≤ (Q : ℝ) / (P : ℝ) ^ k := by positivity
  unfold majorArcs
  have hdisj_q : Set.PairwiseDisjoint (↑(Finset.Icc 1 Q) : Set ℕ)
      (fun q => ⋃ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q), majorArc k P Q q a) := by
    intro q₁ hq₁ q₂ hq₂ hne
    rw [Function.onFun, Set.disjoint_iUnion_left]
    intro a₁
    rw [Set.disjoint_iUnion_left]
    intro ha₁
    rw [Set.disjoint_iUnion_right]
    intro a₂
    rw [Set.disjoint_iUnion_right]
    intro ha₂
    exact majorArc_disjoint hP hQ hQ3 hq₁ ha₁ hq₂ ha₂ (fun h => hne (congrArg Prod.fst h))
  have hint_q : ∀ q ∈ Finset.Icc 1 Q,
      IntegrableOn F (⋃ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q), majorArc k P Q q a) := by
    intro q _
    exact integrableOn_finset_biUnion_aux _ _ (fun a _ => hF.continuousOn.integrableOn_Icc)
  rw [MeasureTheory.integral_biUnion_finset (Finset.Icc 1 Q) (fun q _ =>
      Finset.measurableSet_biUnion _ (fun a _ => measurableSet_majorArc k P Q q a))
      hdisj_q hint_q]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  have hdisj_a : Set.PairwiseDisjoint (↑((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)) : Set ℕ)
      (fun a => majorArc k P Q q a) := by
    intro a₁ ha₁ a₂ ha₂ hne
    exact majorArc_disjoint hP hQ hQ3 hq ha₁ hq ha₂ (fun h => hne (congrArg Prod.snd h))
  rw [MeasureTheory.integral_biUnion_finset ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q))
      (fun a _ => measurableSet_majorArc k P Q q a)
      hdisj_a (fun a _ => hF.continuousOn.integrableOn_Icc)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  unfold majorArc
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : (a : ℝ) / (q : ℝ) - (Q : ℝ) / (P : ℝ) ^ k ≤
      (a : ℝ) / (q : ℝ) + (Q : ℝ) / (P : ℝ) ^ k)]
  have hshift := intervalIntegral.integral_comp_add_left F ((a : ℝ) / (q : ℝ))
    (a := -(Q : ℝ) / (P : ℝ) ^ k) (b := (Q : ℝ) / (P : ℝ) ^ k)
  rw [show (a : ℝ) / (q : ℝ) - (Q : ℝ) / (P : ℝ) ^ k = (a : ℝ) / (q : ℝ) + -(Q : ℝ) / (P : ℝ) ^ k by ring]
  exact hshift.symm

/-- Shift invariance of the unit-interval integral of a continuous 1-periodic function. -/
lemma intervalIntegral_shift_one_periodic {F : ℝ → ℂ} (_hF : Continuous F)
    (hper : ∀ x : ℝ, F (x + 1) = F x) (δ : ℝ) :
    (∫ α in (0 : ℝ)..1, F α) = ∫ α in δ..(1 + δ), F α := by
  have hper' : Function.Periodic F 1 := hper
  have h1 := hper'.intervalIntegral_add_eq δ 0
  simp only [zero_add] at h1
  rw [add_comm (1 : ℝ) δ]
  exact h1.symm

/-! ## Section 5b: Major-Arc Weyl Sum Approximation -/

/-- Power Lipschitz bound on `[0, M]`: `|a^k - b^k| ≤ k * M^(k-1) * |a - b|`. -/
lemma abs_pow_sub_pow_le {a b M : ℝ} (ha0 : 0 ≤ a) (haM : a ≤ M)
    (hb0 : 0 ≤ b) (hbM : b ≤ M) (k : ℕ) :
    |a ^ k - b ^ k| ≤ (k : ℝ) * M ^ (k - 1) * |a - b| := by
  have hM0 : 0 ≤ M := le_trans ha0 haM
  induction k with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have h1 : a ^ (m + 2) - b ^ (m + 2) = a * (a ^ (m + 1) - b ^ (m + 1)) + (a - b) * b ^ (m + 1) := by ring
      rw [h1]
      have ha' : |a| ≤ M := by rw [abs_of_nonneg ha0]; exact haM
      have hb' : |b ^ (m + 1)| ≤ M ^ (m + 1) := by
        rw [abs_of_nonneg (pow_nonneg hb0 _)]
        exact pow_le_pow_left₀ hb0 hbM _
      have hih : |a ^ (m + 1) - b ^ (m + 1)| ≤ ((m + 1 : ℕ) : ℝ) * M ^ m * |a - b| := by
        simpa using ih
      have hmul1 : |a| * |a ^ (m + 1) - b ^ (m + 1)| ≤ M * (((m + 1 : ℕ) : ℝ) * M ^ m * |a - b|) :=
        mul_le_mul ha' hih (abs_nonneg _) hM0
      have hmul2 : |a - b| * |b ^ (m + 1)| ≤ |a - b| * M ^ (m + 1) :=
        mul_le_mul_of_nonneg_left hb' (abs_nonneg _)
      calc
        |a * (a ^ (m + 1) - b ^ (m + 1)) + (a - b) * b ^ (m + 1)|
            ≤ |a * (a ^ (m + 1) - b ^ (m + 1))| + |(a - b) * b ^ (m + 1)| := abs_add_le _ _
        _ = |a| * |a ^ (m + 1) - b ^ (m + 1)| + |a - b| * |b ^ (m + 1)| := by rw [abs_mul, abs_mul]
        _ ≤ M * (((m + 1 : ℕ) : ℝ) * M ^ m * |a - b|) + |a - b| * M ^ (m + 1) := by linarith
        _ = ((m + 2 : ℕ) : ℝ) * M ^ (m + 1) * |a - b| := by push_cast; ring

/-- Elementary block-averaging Weyl sum approximation on major arcs:
`‖f(a/q + β) - q⁻¹ S(q, a) v(β; P)‖ ≤ 8 * k * q * (1 + P^k * |β|)`. -/
theorem norm_weylSum_sub_main_le {k P q : ℕ} (hk : 1 ≤ k) (hP : 1 ≤ P) (hq : 1 ≤ q)
    (a : ℤ) (β : ℝ) :
    ‖weylSum k P ((a : ℝ) / (q : ℝ) + β) - (q : ℂ)⁻¹ * completeSum k q a * oscIntegral k P β‖ ≤
      8 * (k : ℝ) * (q : ℝ) * (1 + (P : ℝ) ^ k * |β|) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  set M : ℕ := P / q
  have hMq_le : M * q ≤ P := Nat.div_mul_le_self P q
  have hrem_lt : P - M * q < q := by
    have hdiv := Nat.div_add_mod P q
    have hmod := Nat.mod_lt P (by omega : 0 < q)
    rw [mul_comm] at hdiv
    change M * q + P % q = P at hdiv
    omega
  -- Split weylSum into [1, M*q] and (M*q, P]
  have hsplit_sum : weylSum k P ((a : ℝ) / (q : ℝ) + β) =
      (∑ x ∈ Finset.Icc 1 (M * q), eAdd (((a : ℝ) / (q : ℝ) + β) * ((x ^ k : ℕ) : ℝ))) +
      (∑ x ∈ Finset.Ioc (M * q) P, eAdd (((a : ℝ) / (q : ℝ) + β) * ((x ^ k : ℕ) : ℝ))) := by
    unfold weylSum
    have hunion : Finset.Icc 1 P = Finset.Icc 1 (M * q) ∪ Finset.Ioc (M * q) P := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (M * q)) (Finset.Ioc (M * q) P) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1
      simp only [Finset.mem_Ioc] at hx2
      omega
    rw [hunion, Finset.sum_union hdisj]
  -- Reindex [1, M*q] as j * q + r for j ∈ range M, r ∈ Icc 1 q
  have hblock_sum :
      (∑ x ∈ Finset.Icc 1 (M * q), eAdd (((a : ℝ) / (q : ℝ) + β) * ((x ^ k : ℕ) : ℝ))) =
        ∑ r ∈ Finset.Icc 1 q,
          eAdd ((a : ℝ) * ((r ^ k : ℕ) : ℝ) / (q : ℝ)) *
            (∑ j ∈ Finset.range M, eAdd (β * (((j * q + r) ^ k : ℕ) : ℝ))) := by
    have hbij : (∑ x ∈ Finset.Icc 1 (M * q), eAdd (((a : ℝ) / (q : ℝ) + β) * ((x ^ k : ℕ) : ℝ))) =
        ∑ p ∈ Finset.Icc 1 q ×ˢ Finset.range M,
          eAdd (((a : ℝ) / (q : ℝ) + β) * (((p.2 * q + p.1) ^ k : ℕ) : ℝ)) := by
      symm
      refine Finset.sum_bij (fun p _ => p.2 * q + p.1) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hr, hj⟩
        have hr1 := (Finset.mem_Icc.mp hr).1
        have hrq := (Finset.mem_Icc.mp hr).2
        have hjM := Finset.mem_range.mp hj
        refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
        nlinarith
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_product.mp hp₁ with ⟨hr₁, _⟩
        rcases Finset.mem_product.mp hp₂ with ⟨hr₂, _⟩
        have hr1_lo := (Finset.mem_Icc.mp hr₁).1
        have hr1_hi := (Finset.mem_Icc.mp hr₁).2
        have hr2_lo := (Finset.mem_Icc.mp hr₂).1
        have hr2_hi := (Finset.mem_Icc.mp hr₂).2
        have h1 : p₁.2 * q + (p₁.1 - 1) = p₂.2 * q + (p₂.1 - 1) := by omega
        have hmod := congrArg (· % q) h1
        simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : p₁.1 - 1 < q),
          Nat.mod_eq_of_lt (by omega : p₂.1 - 1 < q)] at hmod
        have hr_eq : p₁.1 = p₂.1 := by omega
        have hj_eq : p₁.2 = p₂.2 := by
          have : p₁.2 * q = p₂.2 * q := by omega
          exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) this
        exact Prod.ext hr_eq hj_eq
      · intro x hx
        have hx1 := (Finset.mem_Icc.mp hx).1
        have hxM := (Finset.mem_Icc.mp hx).2
        set j := (x - 1) / q
        set r := (x - 1) % q + 1
        refine ⟨(r, j), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, Finset.mem_range.mpr ?_⟩, ?_⟩
        · have := Nat.mod_lt (x - 1) (by omega : 0 < q); omega
        · rw [Nat.div_lt_iff_lt_mul (by omega : 0 < q)]; omega
        · have hdiv := Nat.div_add_mod (x - 1) q
          dsimp only [j, r]
          rw [mul_comm]
          omega
      · intro p _; rfl
    rw [hbij, Finset.sum_product]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← eAdd_add]
    have hmod_eq : eAdd ((a : ℝ) * (((j * q + r) ^ k : ℕ) : ℝ) / (q : ℝ)) =
        eAdd ((a : ℝ) * ((r ^ k : ℕ) : ℝ) / (q : ℝ)) := by
      have hcong : ((a : ℤ) * (((j * q + r) ^ k : ℕ) : ℤ)) ≡ ((a : ℤ) * ((r ^ k : ℕ) : ℤ)) [ZMOD (q : ℤ)] := by
        refine Int.ModEq.mul_left a ?_
        have hbase : ((j * q + r : ℕ) : ℤ) ≡ (r : ℤ) [ZMOD (q : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          refine ⟨-(j : ℤ), ?_⟩
          push_cast; ring
        simpa [Nat.cast_pow] using hbase.pow k
      have he := eAdd_div_eq_of_modEq hq hcong
      simpa [Int.cast_mul, Int.cast_natCast] using he
    have hsplit_e : eAdd (((a : ℝ) / (q : ℝ) + β) * (((j * q + r) ^ k : ℕ) : ℝ)) =
        eAdd ((a : ℝ) * (((j * q + r) ^ k : ℕ) : ℝ) / (q : ℝ)) *
          eAdd (β * (((j * q + r) ^ k : ℕ) : ℝ)) := by
      rw [← eAdd_add]; congr 1; ring
    rw [hsplit_e, hmod_eq, ← eAdd_add]
  -- Also rewrite completeSum over Icc 1 q
  have hcomplete_Icc : completeSum k q a =
      ∑ r ∈ Finset.Icc 1 q, eAdd ((a : ℝ) * ((r ^ k : ℕ) : ℝ) / (q : ℝ)) := by
    unfold completeSum
    have hrange : Finset.range q = insert 0 (Finset.Ico 1 q) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hIcc : Finset.Icc 1 q = insert q (Finset.Ico 1 q) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    congr 1
    have hcong : ((a : ℤ) * ((0 ^ k : ℕ) : ℤ)) ≡ ((a : ℤ) * ((q ^ k : ℕ) : ℤ)) [ZMOD (q : ℤ)] := by
      rw [zero_pow (by omega : k ≠ 0)]
      rw [Int.modEq_iff_dvd]
      refine ⟨(a : ℤ) * (q : ℤ) ^ (k - 1), ?_⟩
      have hqk : (q : ℤ) ^ k = (q : ℤ) * (q : ℤ) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      push_cast; rw [hqk]; ring
    simpa [Int.cast_mul, Int.cast_natCast] using eAdd_div_eq_of_modEq hq hcong
  -- Bound each residue class r ∈ Icc 1 q
  have hres_bound : ∀ r ∈ Finset.Icc 1 q,
      ‖(∑ j ∈ Finset.range M, eAdd (β * (((j * q + r) ^ k : ℕ) : ℝ))) -
          (q : ℂ)⁻¹ * oscIntegral k P β‖ ≤
        1 + 2 * Real.pi * (k : ℝ) * (P : ℝ) ^ k * |β| := by
    intro r hr
    have hr1 := (Finset.mem_Icc.mp hr).1
    have hrq := (Finset.mem_Icc.mp hr).2
    have hcont_osc : Continuous (fun t : ℝ => eAdd (β * t ^ k)) := by
      unfold eAdd; fun_prop
    -- Split oscIntegral k P β = ∫ 0..(M*q) + ∫ (M*q)..P
    have hosc_split : oscIntegral k P β =
        (∫ t in (0 : ℝ)..((M * q : ℕ) : ℝ), eAdd (β * t ^ k)) +
        (∫ t in ((M * q : ℕ) : ℝ)..(P : ℝ), eAdd (β * t ^ k)) := by
      unfold oscIntegral
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hcont_osc.intervalIntegrable _ _) (hcont_osc.intervalIntegrable _ _)).symm
    -- Split ∫ 0..(M*q) into ∑ j ∈ range M, ∫ (j*q)..((j+1)*q)
    have hblocks_int : (∫ t in (0 : ℝ)..((M * q : ℕ) : ℝ), eAdd (β * t ^ k)) =
        ∑ j ∈ Finset.range M,
          ∫ t in ((j * q : ℕ) : ℝ)..(((j + 1) * q : ℕ) : ℝ), eAdd (β * t ^ k) := by
      have haux : ∀ n : ℕ, (∫ t in (0 : ℝ)..((n * q : ℕ) : ℝ), eAdd (β * t ^ k)) =
          ∑ j ∈ Finset.range n,
            ∫ t in ((j * q : ℕ) : ℝ)..(((j + 1) * q : ℕ) : ℝ), eAdd (β * t ^ k) := by
        intro n
        induction n with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ← ih]
          exact (intervalIntegral.integral_add_adjacent_intervals
            (hcont_osc.intervalIntegrable _ _) (hcont_osc.intervalIntegrable _ _)).symm
      exact haux M
    -- Bound each block j ∈ range M
    have hblock_err : ∀ j ∈ Finset.range M,
        ‖eAdd (β * (((j * q + r) ^ k : ℕ) : ℝ)) -
            (q : ℂ)⁻¹ * ∫ t in ((j * q : ℕ) : ℝ)..(((j + 1) * q : ℕ) : ℝ), eAdd (β * t ^ k)‖ ≤
          2 * Real.pi * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) * |β| := by
      intro j hj
      have hjM := Finset.mem_range.mp hj
      have hlo_le_hi : ((j * q : ℕ) : ℝ) ≤ (((j + 1) * q : ℕ) : ℝ) := by
        exact_mod_cast (show j * q ≤ (j + 1) * q by nlinarith)
      have hhi_le_P : (((j + 1) * q : ℕ) : ℝ) ≤ (P : ℝ) := by
        exact_mod_cast (show (j + 1) * q ≤ P by nlinarith)
      have hlen : (((j + 1) * q : ℕ) : ℝ) - ((j * q : ℕ) : ℝ) = (q : ℝ) := by
        push_cast; ring
      have hconst_int : eAdd (β * (((j * q + r) ^ k : ℕ) : ℝ)) =
          (q : ℂ)⁻¹ * ∫ _t in ((j * q : ℕ) : ℝ)..(((j + 1) * q : ℕ) : ℝ),
            eAdd (β * (((j * q + r) ^ k : ℕ) : ℝ)) := by
        rw [intervalIntegral.integral_const, hlen, Complex.real_smul, Complex.ofReal_natCast,
          ← mul_assoc, inv_mul_cancel₀ hq_ne, one_mul]
      rw [hconst_int, ← mul_sub, ← intervalIntegral.integral_sub
        (intervalIntegrable_const) (hcont_osc.intervalIntegrable _ _), norm_mul, norm_inv,
        Complex.norm_natCast]
      have hint_bound :
          ‖∫ t in ((j * q : ℕ) : ℝ)..(((j + 1) * q : ℕ) : ℝ),
              (eAdd (β * (((j * q + r) ^ k : ℕ) : ℝ)) - eAdd (β * t ^ k))‖ ≤
            (2 * Real.pi * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) * |β|) *
              |(((j + 1) * q : ℕ) : ℝ) - ((j * q : ℕ) : ℝ)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => ?_)
        rw [Set.uIoc_of_le hlo_le_hi] at ht
        have ht0 : 0 ≤ t := le_trans (by positivity) ht.1.le
        have htP : t ≤ (P : ℝ) := le_trans ht.2 hhi_le_P
        set x : ℝ := ((j * q + r : ℕ) : ℝ)
        have hx0 : 0 ≤ x := by positivity
        have hxP : x ≤ (P : ℝ) := by
          dsimp only [x]; exact_mod_cast (show j * q + r ≤ P by nlinarith)
        have hxt_diff : |x - t| ≤ (q : ℝ) := by
          have hx_lo : ((j * q : ℕ) : ℝ) ≤ x := by
            dsimp only [x]; exact_mod_cast (show j * q ≤ j * q + r by omega)
          have hx_hi : x ≤ (((j + 1) * q : ℕ) : ℝ) := by
            dsimp only [x]; exact_mod_cast (show j * q + r ≤ (j + 1) * q by nlinarith)
          exact abs_le.mpr ⟨by linarith [ht.2, hx_lo, hlen], by linarith [ht.1, hx_hi, hlen]⟩
        have hpow_diff : |x ^ k - t ^ k| ≤ (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) :=
          le_trans (abs_pow_sub_pow_le hx0 hxP ht0 htP k)
            (mul_le_mul_of_nonneg_left hxt_diff (by positivity))
        have hcast_xk : (((j * q + r) ^ k : ℕ) : ℝ) = x ^ k := by
          dsimp only [x]; push_cast; rfl
        rw [hcast_xk]
        have hfac : eAdd (β * x ^ k) - eAdd (β * t ^ k) =
            eAdd (β * t ^ k) * (eAdd (β * (x ^ k - t ^ k)) - 1) := by
          rw [mul_sub, mul_one, ← eAdd_add]; congr 2; ring
        rw [hfac, norm_mul, norm_eAdd, one_mul]
        calc
          ‖eAdd (β * (x ^ k - t ^ k)) - 1‖
              ≤ 2 * Real.pi * |β * (x ^ k - t ^ k)| := norm_eAdd_sub_one_le _
          _ = 2 * Real.pi * (|β| * |x ^ k - t ^ k|) := by rw [abs_mul]
          _ ≤ 2 * Real.pi * (|β| * ((k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ))) := by
            have := Real.pi_pos
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_diff (abs_nonneg _)) (by positivity)
          _ = 2 * Real.pi * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) * |β| := by ring
      rw [hlen, abs_of_pos hq_pos] at hint_bound
      calc
        (q : ℝ)⁻¹ * ‖∫ t in ((j * q : ℕ) : ℝ)..(((j + 1) * q : ℕ) : ℝ),
            (eAdd (β * (((j * q + r) ^ k : ℕ) : ℝ)) - eAdd (β * t ^ k))‖
            ≤ (q : ℝ)⁻¹ * ((2 * Real.pi * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) * |β|) * (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hint_bound (by positivity)
        _ = 2 * Real.pi * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) * |β| := by
          field_simp [hq_pos.ne']
    -- Tail integral bound
    have htail_bound :
        ‖(q : ℂ)⁻¹ * ∫ t in ((M * q : ℕ) : ℝ)..(P : ℝ), eAdd (β * t ^ k)‖ ≤ 1 := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have h1 : ‖∫ t in ((M * q : ℕ) : ℝ)..(P : ℝ), eAdd (β * t ^ k)‖ ≤
          1 * |(P : ℝ) - ((M * q : ℕ) : ℝ)| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => by rw [norm_eAdd])
      have hlen_le : |(P : ℝ) - ((M * q : ℕ) : ℝ)| ≤ (q : ℝ) := by
        have hnonneg : (0 : ℝ) ≤ (P : ℝ) - ((M * q : ℕ) : ℝ) := by
          have : ((M * q : ℕ) : ℝ) ≤ (P : ℝ) := by exact_mod_cast hMq_le
          linarith
        rw [abs_of_nonneg hnonneg]
        have : (P : ℝ) - ((M * q : ℕ) : ℝ) = ((P - M * q : ℕ) : ℝ) := by
          rw [Nat.cast_sub hMq_le]
        rw [this]
        exact_mod_cast hrem_lt.le
      calc
        (q : ℝ)⁻¹ * ‖∫ t in ((M * q : ℕ) : ℝ)..(P : ℝ), eAdd (β * t ^ k)‖
            ≤ (q : ℝ)⁻¹ * (1 * (q : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_trans h1 (mul_le_mul_of_nonneg_left hlen_le zero_le_one)) (by positivity)
        _ = 1 := by field_simp [hq_pos.ne']
    -- Combine blocks + tail
    rw [hosc_split, mul_add, hblocks_int, Finset.mul_sum]
    have hrew : (∑ j ∈ Finset.range M, eAdd (β * (((j * q + r) ^ k : ℕ) : ℝ))) -
        ((∑ j ∈ Finset.range M,
            (q : ℂ)⁻¹ * ∫ t in ((j * q : ℕ) : ℝ)..(((j + 1) * q : ℕ) : ℝ), eAdd (β * t ^ k)) +
          (q : ℂ)⁻¹ * ∫ t in ((M * q : ℕ) : ℝ)..(P : ℝ), eAdd (β * t ^ k)) =
        (∑ j ∈ Finset.range M,
          (eAdd (β * (((j * q + r) ^ k : ℕ) : ℝ)) -
            (q : ℂ)⁻¹ * ∫ t in ((j * q : ℕ) : ℝ)..(((j + 1) * q : ℕ) : ℝ), eAdd (β * t ^ k))) -
        (q : ℂ)⁻¹ * ∫ t in ((M * q : ℕ) : ℝ)..(P : ℝ), eAdd (β * t ^ k) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hrew]
    have hsum_err :
        ‖∑ j ∈ Finset.range M,
          (eAdd (β * (((j * q + r) ^ k : ℕ) : ℝ)) -
            (q : ℂ)⁻¹ * ∫ t in ((j * q : ℕ) : ℝ)..(((j + 1) * q : ℕ) : ℝ), eAdd (β * t ^ k))‖ ≤
          2 * Real.pi * (k : ℝ) * (P : ℝ) ^ k * |β| := by
      calc
        ‖∑ j ∈ Finset.range M, _‖
            ≤ ∑ j ∈ Finset.range M, ‖eAdd (β * (((j * q + r) ^ k : ℕ) : ℝ)) -
                (q : ℂ)⁻¹ * ∫ t in ((j * q : ℕ) : ℝ)..(((j + 1) * q : ℕ) : ℝ), eAdd (β * t ^ k)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range M, (2 * Real.pi * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) * |β|) :=
          Finset.sum_le_sum hblock_err
        _ = (M : ℝ) * (2 * Real.pi * (k : ℝ) * (P : ℝ) ^ (k - 1) * (q : ℝ) * |β|) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ((M * q : ℕ) : ℝ) * (2 * Real.pi * (k : ℝ) * (P : ℝ) ^ (k - 1) * |β|) := by
          push_cast; ring
        _ ≤ (P : ℝ) * (2 * Real.pi * (k : ℝ) * (P : ℝ) ^ (k - 1) * |β|) := by
          have hMq_real : ((M * q : ℕ) : ℝ) ≤ (P : ℝ) := by exact_mod_cast hMq_le
          have := Real.pi_pos
          exact mul_le_mul_of_nonneg_right hMq_real (by positivity)
        _ = 2 * Real.pi * (k : ℝ) * (P : ℝ) ^ k * |β| := by
          have hPk : (P : ℝ) * (P : ℝ) ^ (k - 1) = (P : ℝ) ^ k := by
            conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
          rw [show (P : ℝ) * (2 * Real.pi * (k : ℝ) * (P : ℝ) ^ (k - 1) * |β|) =
            2 * Real.pi * (k : ℝ) * ((P : ℝ) * (P : ℝ) ^ (k - 1)) * |β| by ring, hPk]
    calc
      ‖_ - _‖ ≤ ‖∑ j ∈ Finset.range M, _‖ + ‖(q : ℂ)⁻¹ * ∫ t in ((M * q : ℕ) : ℝ)..(P : ℝ), eAdd (β * t ^ k)‖ :=
        norm_sub_le _ _
      _ ≤ 2 * Real.pi * (k : ℝ) * (P : ℝ) ^ k * |β| + 1 := by linarith
      _ = 1 + 2 * Real.pi * (k : ℝ) * (P : ℝ) ^ k * |β| := by ring
  -- Combine all r ∈ Icc 1 q plus the tail sum over Ioc (M*q) P
  rw [hsplit_sum, hblock_sum, hcomplete_Icc]
  have hmain_rew : (q : ℂ)⁻¹ * (∑ r ∈ Finset.Icc 1 q, eAdd ((a : ℝ) * ((r ^ k : ℕ) : ℝ) / (q : ℝ))) *
      oscIntegral k P β =
      ∑ r ∈ Finset.Icc 1 q,
        eAdd ((a : ℝ) * ((r ^ k : ℕ) : ℝ) / (q : ℝ)) * ((q : ℂ)⁻¹ * oscIntegral k P β) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun r _ => by ring)
  rw [hmain_rew]
  have htotal_rew :
      ((∑ r ∈ Finset.Icc 1 q,
          eAdd ((a : ℝ) * ((r ^ k : ℕ) : ℝ) / (q : ℝ)) *
            (∑ j ∈ Finset.range M, eAdd (β * (((j * q + r) ^ k : ℕ) : ℝ)))) +
        ∑ x ∈ Finset.Ioc (M * q) P, eAdd (((a : ℝ) / (q : ℝ) + β) * ((x ^ k : ℕ) : ℝ))) -
      (∑ r ∈ Finset.Icc 1 q,
          eAdd ((a : ℝ) * ((r ^ k : ℕ) : ℝ) / (q : ℝ)) * ((q : ℂ)⁻¹ * oscIntegral k P β)) =
      (∑ r ∈ Finset.Icc 1 q,
          eAdd ((a : ℝ) * ((r ^ k : ℕ) : ℝ) / (q : ℝ)) *
            ((∑ j ∈ Finset.range M, eAdd (β * (((j * q + r) ^ k : ℕ) : ℝ))) -
              (q : ℂ)⁻¹ * oscIntegral k P β)) +
      (∑ x ∈ Finset.Ioc (M * q) P, eAdd (((a : ℝ) / (q : ℝ) + β) * ((x ^ k : ℕ) : ℝ))) := by
    have hsub : ∀ r, eAdd ((a : ℝ) * ((r ^ k : ℕ) : ℝ) / (q : ℝ)) *
        ((∑ j ∈ Finset.range M, eAdd (β * (((j * q + r) ^ k : ℕ) : ℝ))) - (q : ℂ)⁻¹ * oscIntegral k P β) =
        eAdd ((a : ℝ) * ((r ^ k : ℕ) : ℝ) / (q : ℝ)) *
          (∑ j ∈ Finset.range M, eAdd (β * (((j * q + r) ^ k : ℕ) : ℝ))) -
        eAdd ((a : ℝ) * ((r ^ k : ℕ) : ℝ) / (q : ℝ)) * ((q : ℂ)⁻¹ * oscIntegral k P β) :=
      fun r => mul_sub _ _ _
    simp_rw [hsub, Finset.sum_sub_distrib]
    ring
  rw [htotal_rew]
  have hpart1 :
      ‖∑ r ∈ Finset.Icc 1 q,
          eAdd ((a : ℝ) * ((r ^ k : ℕ) : ℝ) / (q : ℝ)) *
            ((∑ j ∈ Finset.range M, eAdd (β * (((j * q + r) ^ k : ℕ) : ℝ))) -
              (q : ℂ)⁻¹ * oscIntegral k P β)‖ ≤
        (q : ℝ) * (1 + 2 * Real.pi * (k : ℝ) * (P : ℝ) ^ k * |β|) := by
    calc
      ‖∑ r ∈ Finset.Icc 1 q, _‖
          ≤ ∑ r ∈ Finset.Icc 1 q,
              ‖eAdd ((a : ℝ) * ((r ^ k : ℕ) : ℝ) / (q : ℝ)) *
                ((∑ j ∈ Finset.range M, eAdd (β * (((j * q + r) ^ k : ℕ) : ℝ))) -
                  (q : ℂ)⁻¹ * oscIntegral k P β)‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Finset.Icc 1 q, (1 + 2 * Real.pi * (k : ℝ) * (P : ℝ) ^ k * |β|) := by
        refine Finset.sum_le_sum (fun r hr => ?_)
        rw [norm_mul, norm_eAdd, one_mul]
        exact hres_bound r hr
      _ = (q : ℝ) * (1 + 2 * Real.pi * (k : ℝ) * (P : ℝ) ^ k * |β|) := by
        rw [Finset.sum_const, Nat.card_Icc, show q + 1 - 1 = q by omega, nsmul_eq_mul]
  have hpart2 :
      ‖∑ x ∈ Finset.Ioc (M * q) P, eAdd (((a : ℝ) / (q : ℝ) + β) * ((x ^ k : ℕ) : ℝ))‖ ≤ (q : ℝ) := by
    calc
      ‖∑ x ∈ Finset.Ioc (M * q) P, _‖
          ≤ ∑ x ∈ Finset.Ioc (M * q) P, ‖eAdd (((a : ℝ) / (q : ℝ) + β) * ((x ^ k : ℕ) : ℝ))‖ :=
        norm_sum_le _ _
      _ = ((P - M * q : ℕ) : ℝ) := by
        simp only [norm_eAdd, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
      _ ≤ (q : ℝ) := by exact_mod_cast hrem_lt.le
  have hpi_le4 : Real.pi < 4 := Real.pi_lt_four
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  calc
    ‖_ + _‖ ≤ ‖∑ r ∈ Finset.Icc 1 q, _‖ +
        ‖∑ x ∈ Finset.Ioc (M * q) P, eAdd (((a : ℝ) / (q : ℝ) + β) * ((x ^ k : ℕ) : ℝ))‖ :=
      norm_add_le _ _
    _ ≤ (q : ℝ) * (1 + 2 * Real.pi * (k : ℝ) * (P : ℝ) ^ k * |β|) + (q : ℝ) := by linarith
    _ = (q : ℝ) * (2 + 2 * Real.pi * (k : ℝ) * (P : ℝ) ^ k * |β|) := by ring
    _ ≤ 8 * (k : ℝ) * (q : ℝ) * (1 + (P : ℝ) ^ k * |β|) := by
      have h1 : 2 + 2 * Real.pi * (k : ℝ) * (P : ℝ) ^ k * |β| ≤
          8 * (k : ℝ) * (1 + (P : ℝ) ^ k * |β|) := by
        have hterm : 2 * Real.pi * (k : ℝ) * (P : ℝ) ^ k * |β| ≤
            8 * (k : ℝ) * ((P : ℝ) ^ k * |β|) := by
          have : 0 ≤ (k : ℝ) * ((P : ℝ) ^ k * |β|) := by positivity
          nlinarith
        nlinarith
      nlinarith

/-! ## Section 5c: Power Perturbation and Major-Arc Main Term Factorization -/

/-- Power difference bound with split: `‖z^m - w^m‖ ≤ m * 2^(m-1) * (‖w‖^(m-1) * ‖z-w‖ + ‖z-w‖^m)`. -/
lemma norm_pow_sub_pow_le_split (z w : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    ‖z ^ m - w ^ m‖ ≤
      (m : ℝ) * 2 ^ (m - 1) * (‖w‖ ^ (m - 1) * ‖z - w‖ + ‖z - w‖ ^ m) := by
  have h1 : ‖z ^ m - w ^ m‖ ≤ (m : ℝ) * (‖w‖ + ‖z - w‖) ^ (m - 1) * ‖z - w‖ := by
    have haux : ∀ n : ℕ, 1 ≤ n → ‖z ^ n - w ^ n‖ ≤ (n : ℝ) * (‖w‖ + ‖z - w‖) ^ (n - 1) * ‖z - w‖ := by
      intro n hn
      induction n with
      | zero => omega
      | succ d ih =>
        cases d with
        | zero => simp
        | succ r =>
          have hstep : z ^ (r + 2) - w ^ (r + 2) = z * (z ^ (r + 1) - w ^ (r + 1)) + (z - w) * w ^ (r + 1) := by ring
          rw [hstep]
          have hz_le : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by
            have : z = w + (z - w) := by ring
            conv_lhs => rw [this]
            exact norm_add_le _ _
          have hw_le : ‖w‖ ≤ ‖w‖ + ‖z - w‖ := le_add_of_nonneg_right (norm_nonneg _)
          have hih := ih (by omega)
          have hmul1 : ‖z‖ * ‖z ^ (r + 1) - w ^ (r + 1)‖ ≤
              (‖w‖ + ‖z - w‖) * (((r + 1 : ℕ) : ℝ) * (‖w‖ + ‖z - w‖) ^ r * ‖z - w‖) :=
            mul_le_mul hz_le hih (norm_nonneg _) (by positivity)
          have hmul2 : ‖z - w‖ * ‖w ^ (r + 1)‖ ≤ ‖z - w‖ * (‖w‖ + ‖z - w‖) ^ (r + 1) := by
            rw [norm_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw_le _) (norm_nonneg _)
          calc
            ‖z * (z ^ (r + 1) - w ^ (r + 1)) + (z - w) * w ^ (r + 1)‖
                ≤ ‖z * (z ^ (r + 1) - w ^ (r + 1))‖ + ‖(z - w) * w ^ (r + 1)‖ := norm_add_le _ _
            _ = ‖z‖ * ‖z ^ (r + 1) - w ^ (r + 1)‖ + ‖z - w‖ * ‖w ^ (r + 1)‖ := by rw [norm_mul, norm_mul]
            _ ≤ (‖w‖ + ‖z - w‖) * (((r + 1 : ℕ) : ℝ) * (‖w‖ + ‖z - w‖) ^ r * ‖z - w‖) +
                ‖z - w‖ * (‖w‖ + ‖z - w‖) ^ (r + 1) := by linarith
            _ = ((r + 2 : ℕ) : ℝ) * (‖w‖ + ‖z - w‖) ^ (r + 1) * ‖z - w‖ := by push_cast; ring
    exact haux m hm
  have h2 : (‖w‖ + ‖z - w‖) ^ (m - 1) ≤ 2 ^ (m - 1) * (‖w‖ ^ (m - 1) + ‖z - w‖ ^ (m - 1)) := by
    have hmax : ‖w‖ + ‖z - w‖ ≤ 2 * max ‖w‖ ‖z - w‖ := by
      linarith [le_max_left ‖w‖ ‖z - w‖, le_max_right ‖w‖ ‖z - w‖]
    calc
      (‖w‖ + ‖z - w‖) ^ (m - 1)
          ≤ (2 * max ‖w‖ ‖z - w‖) ^ (m - 1) := pow_le_pow_left₀ (by positivity) hmax _
      _ = 2 ^ (m - 1) * (max ‖w‖ ‖z - w‖) ^ (m - 1) := mul_pow _ _ _
      _ ≤ 2 ^ (m - 1) * (‖w‖ ^ (m - 1) + ‖z - w‖ ^ (m - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total ‖w‖ ‖z - w‖ with hle | hle
        · rw [max_eq_right hle]; exact le_add_of_nonneg_left (by positivity)
        · rw [max_eq_left hle]; exact le_add_of_nonneg_right (by positivity)
  calc
    ‖z ^ m - w ^ m‖
        ≤ (m : ℝ) * (‖w‖ + ‖z - w‖) ^ (m - 1) * ‖z - w‖ := h1
    _ ≤ (m : ℝ) * (2 ^ (m - 1) * (‖w‖ ^ (m - 1) + ‖z - w‖ ^ (m - 1))) * ‖z - w‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (norm_nonneg _)
    _ = (m : ℝ) * 2 ^ (m - 1) * (‖w‖ ^ (m - 1) * ‖z - w‖ + ‖z - w‖ ^ (m - 1) * ‖z - w‖) := by ring
    _ = (m : ℝ) * 2 ^ (m - 1) * (‖w‖ ^ (m - 1) * ‖z - w‖ + ‖z - w‖ ^ m) := by
      congr 2; rw [← pow_succ, show m - 1 + 1 = m by omega]

/-- Exact evaluation of the major-arc main term sum over `q ≤ Q`, `gcd(a, q) = 1`. -/
lemma sum_majorArc_main_eq {k P Q : ℕ} (hk : 1 ≤ k) (hP : 1 ≤ P) (M : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q,
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        ∫ β in (-(Q : ℝ) / (P : ℝ) ^ k)..((Q : ℝ) / (P : ℝ) ^ k),
          ((q : ℂ)⁻¹ * completeSum k q (a : ℤ) * oscIntegral k P β) ^ (4 * k) *
            eAdd (-((a : ℝ) / (q : ℝ) + β) * (M : ℝ))) =
      singularSeriesPartial k (4 * k) Q M *
        ((P : ℂ) ^ (3 * k) *
          ∫ u in (-(Q : ℝ))..(Q : ℝ),
            oscIntegral k 1 u ^ (4 * k) * eAdd (-u * ((M : ℝ) / (P : ℝ) ^ k))) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hPk_pos : (0 : ℝ) < (P : ℝ) ^ k := pow_pos hP_pos k
  have hPk_ne : (P : ℝ) ^ k ≠ 0 := hPk_pos.ne'
  -- Rescale the β-integral via u = β * P^k
  have hint_rescale :
      (∫ β in (-(Q : ℝ) / (P : ℝ) ^ k)..((Q : ℝ) / (P : ℝ) ^ k),
          oscIntegral k P β ^ (4 * k) * eAdd (-β * (M : ℝ))) =
        (P : ℂ) ^ (3 * k) *
          ∫ u in (-(Q : ℝ))..(Q : ℝ),
            oscIntegral k 1 u ^ (4 * k) * eAdd (-u * ((M : ℝ) / (P : ℝ) ^ k)) := by
    have hrew : ∀ β : ℝ,
        oscIntegral k P β ^ (4 * k) * eAdd (-β * (M : ℝ)) =
          (P : ℂ) ^ (4 * k) *
            (oscIntegral k 1 (β * (P : ℝ) ^ k) ^ (4 * k) *
              eAdd (-(β * (P : ℝ) ^ k) * ((M : ℝ) / (P : ℝ) ^ k))) := by
      intro β
      rw [oscIntegral_scaling hP β, mul_pow, mul_assoc]
      congr 2
      congr 1
      field_simp [hPk_ne]
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_mul_right
      (fun u : ℝ => oscIntegral k 1 u ^ (4 * k) * eAdd (-u * ((M : ℝ) / (P : ℝ) ^ k)))
      hPk_ne (a := -(Q : ℝ) / (P : ℝ) ^ k) (b := (Q : ℝ) / (P : ℝ) ^ k)
    have ha_eq : -(Q : ℝ) / (P : ℝ) ^ k * (P : ℝ) ^ k = -(Q : ℝ) := by field_simp [hPk_ne]
    have hb_eq : (Q : ℝ) / (P : ℝ) ^ k * (P : ℝ) ^ k = (Q : ℝ) := by field_simp [hPk_ne]
    rw [ha_eq, hb_eq] at hcomp
    rw [hcomp, Complex.real_smul, ← mul_assoc]
    congr 1
    have hP_ne_c : (P : ℂ) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
    have hpow_c : (P : ℂ) ^ (4 * k) = (P : ℂ) ^ (3 * k) * (P : ℂ) ^ k := by
      rw [← pow_add]; congr 1; omega
    push_cast
    rw [hpow_c, mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hP_ne_c), mul_one]
  -- Factor out the β-integral from each (q, a) term
  have hfactor : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
      (∫ β in (-(Q : ℝ) / (P : ℝ) ^ k)..((Q : ℝ) / (P : ℝ) ^ k),
          ((q : ℂ)⁻¹ * completeSum k q (a : ℤ) * oscIntegral k P β) ^ (4 * k) *
            eAdd (-((a : ℝ) / (q : ℝ) + β) * (M : ℝ))) =
        (((q : ℂ)⁻¹) ^ (4 * k) * completeSum k q (a : ℤ) ^ (4 * k) *
          eAdd (-(a : ℝ) * (M : ℝ) / (q : ℝ))) *
        (∫ β in (-(Q : ℝ) / (P : ℝ) ^ k)..((Q : ℝ) / (P : ℝ) ^ k),
          oscIntegral k P β ^ (4 * k) * eAdd (-β * (M : ℝ))) := by
    intro q _ a _
    have hpoint : ∀ β : ℝ,
        ((q : ℂ)⁻¹ * completeSum k q (a : ℤ) * oscIntegral k P β) ^ (4 * k) *
          eAdd (-((a : ℝ) / (q : ℝ) + β) * (M : ℝ)) =
        (((q : ℂ)⁻¹) ^ (4 * k) * completeSum k q (a : ℤ) ^ (4 * k) *
          eAdd (-(a : ℝ) * (M : ℝ) / (q : ℝ))) *
          (oscIntegral k P β ^ (4 * k) * eAdd (-β * (M : ℝ))) := by
      intro β
      have he : eAdd (-((a : ℝ) / (q : ℝ) + β) * (M : ℝ)) =
          eAdd (-(a : ℝ) * (M : ℝ) / (q : ℝ)) * eAdd (-β * (M : ℝ)) := by
        rw [← eAdd_add]; congr 1; ring
      rw [he, mul_pow, mul_pow]
      ring
    simp_rw [hpoint]
    exact intervalIntegral.integral_const_mul _ _
  have hsum_eq :
      (∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          ∫ β in (-(Q : ℝ) / (P : ℝ) ^ k)..((Q : ℝ) / (P : ℝ) ^ k),
            ((q : ℂ)⁻¹ * completeSum k q (a : ℤ) * oscIntegral k P β) ^ (4 * k) *
              eAdd (-((a : ℝ) / (q : ℝ) + β) * (M : ℝ))) =
        (∑ q ∈ Finset.Icc 1 Q, singularTerm k (4 * k) q M) *
          (∫ β in (-(Q : ℝ) / (P : ℝ) ^ k)..((Q : ℝ) / (P : ℝ) ^ k),
            oscIntegral k P β ^ (4 * k) * eAdd (-β * (M : ℝ))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hinner :
        (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          ∫ β in (-(Q : ℝ) / (P : ℝ) ^ k)..((Q : ℝ) / (P : ℝ) ^ k),
            ((q : ℂ)⁻¹ * completeSum k q (a : ℤ) * oscIntegral k P β) ^ (4 * k) *
              eAdd (-((a : ℝ) / (q : ℝ) + β) * (M : ℝ))) =
          (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
            ((q : ℂ)⁻¹) ^ (4 * k) * completeSum k q (a : ℤ) ^ (4 * k) *
              eAdd (-(a : ℝ) * (M : ℝ) / (q : ℝ))) *
          (∫ β in (-(Q : ℝ) / (P : ℝ) ^ k)..((Q : ℝ) / (P : ℝ) ^ k),
            oscIntegral k P β ^ (4 * k) * eAdd (-β * (M : ℝ))) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun a ha => hfactor q hq a ha)
    rw [hinner]
    congr 1
    -- Show the sum over Icc 1 q equals singularTerm k (4*k) q M
    unfold singularTerm
    rw [Finset.mul_sum]
    by_cases hq_eq1 : q = 1
    · subst hq_eq1
      have h1 : (Finset.Icc 1 1).filter (fun a => Nat.Coprime a 1) = {1} := by decide
      have h2 : (Finset.range 1).filter (fun a => Nat.Coprime a 1) = {0} := by decide
      rw [h1, h2, Finset.sum_singleton, Finset.sum_singleton]
      unfold completeSum
      simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_one, Nat.cast_zero,
        zero_pow (by omega : k ≠ 0), mul_zero, eAdd_zero, one_pow, inv_one, one_mul,
        neg_zero, div_one]
      have he1 : eAdd (-(M : ℝ)) = 1 := by
        simpa [Int.cast_neg, Int.cast_natCast] using eAdd_int (-(M : ℤ))
      rw [show (-1 : ℝ) * (M : ℝ) = -(M : ℝ) by ring, show (0 : ℝ) * (M : ℝ) = 0 by ring,
        he1, eAdd_zero]
    · have hq2 : 2 ≤ q := by omega
      have hset : (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q) =
          (Finset.range q).filter (fun a => Nat.Coprime a q) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
        constructor
        · rintro ⟨⟨ha1, haq⟩, hcop⟩
          refine ⟨?_, hcop⟩
          by_contra hge
          have ha_eq : a = q := by omega
          rw [ha_eq] at hcop
          have hgcd : Nat.gcd q q = 1 := hcop
          rw [Nat.gcd_self] at hgcd
          omega
        · rintro ⟨haq, hcop⟩
          refine ⟨⟨?_, haq.le⟩, hcop⟩
          by_contra hlt
          have ha0 : a = 0 := by omega
          subst ha0
          have hgcd : Nat.gcd 0 q = 1 := hcop
          rw [Nat.gcd_zero_left] at hgcd
          omega
      rw [hset]
      refine Finset.sum_congr rfl (fun a _ => by ring)
  rw [hsum_eq, hint_rescale]
  rfl

/-! ## Section 5d: Major-Arc Error Bound and Uniform Lower Bounds -/

/-- Continuity of the unrestricted Weyl sum `weylSum k P`. -/
lemma continuous_weylSum (k P : ℕ) : Continuous (weylSum k P) := by
  unfold weylSum
  induction (Finset.Icc 1 P) using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (continuous_eAdd_mul ((a ^ k : ℕ) : ℝ)).add ih

/-- Auxiliary integral bound: `∫_{-T}^T (1 + |u|)^(-2) du ≤ 2`. -/
lemma integral_one_add_abs_pow_neg_two_le (T : ℝ) (hT : 0 ≤ T) :
    (∫ u in (-T)..T, ((1 + |u|) ^ 2)⁻¹) ≤ 2 := by
  have hcont : Continuous (fun u : ℝ => ((1 + |u|) ^ 2)⁻¹) :=
    Continuous.inv₀ ((continuous_const.add continuous_abs).pow 2)
      (fun u => by
        have hpos : (0 : ℝ) < 1 + |u| := by linarith [abs_nonneg u]
        exact pow_ne_zero 2 hpos.ne')
  have hsplit : (∫ u in (-T)..T, ((1 + |u|) ^ 2)⁻¹) =
      (∫ u in (-T)..(0 : ℝ), ((1 + |u|) ^ 2)⁻¹) + (∫ u in (0 : ℝ)..T, ((1 + |u|) ^ 2)⁻¹) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hright : (∫ u in (0 : ℝ)..T, ((1 + |u|) ^ 2)⁻¹) ≤ 1 := by
    have heq : (∫ u in (0 : ℝ)..T, ((1 + |u|) ^ 2)⁻¹) = ∫ u in (0 : ℝ)..T, ((1 + u) ^ 2)⁻¹ := by
      refine intervalIntegral.integral_congr (fun u hu => ?_)
      rw [Set.uIcc_of_le hT] at hu
      rw [abs_of_nonneg hu.1]
    rw [heq]
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun x : ℝ => -(1 + x)⁻¹) (((1 + u) ^ 2)⁻¹) u := by
      intro u hu
      rw [Set.uIcc_of_le hT] at hu
      have hpos : (0 : ℝ) < 1 + u := by linarith [hu.1]
      have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 u := (hasDerivAt_id u).const_add 1
      have h2 := h1.inv hpos.ne'
      have h3 := h2.neg
      convert h3 using 1
      ring
    have hcont' : ContinuousOn (fun u : ℝ => ((1 + u) ^ 2)⁻¹) (Set.uIcc (0 : ℝ) T) := by
      rw [Set.uIcc_of_le hT]
      exact ContinuousOn.inv₀ ((continuousOn_const.add continuousOn_id).pow 2)
        (fun u hu => by
          have hpos : (0 : ℝ) < 1 + u := by linarith [hu.1]
          exact pow_ne_zero 2 hpos.ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont'.intervalIntegrable]
    have hpos : (0 : ℝ) < 1 + T := by linarith
    have hinv_pos : (0 : ℝ) < (1 + T)⁻¹ := inv_pos.mpr hpos
    linarith [show -(1 + (0 : ℝ))⁻¹ = -1 by norm_num]
  have hleft : (∫ u in (-T)..(0 : ℝ), ((1 + |u|) ^ 2)⁻¹) = ∫ u in (0 : ℝ)..T, ((1 + |u|) ^ 2)⁻¹ := by
    have hcomp := intervalIntegral.integral_comp_neg (fun u : ℝ => ((1 + |u|) ^ 2)⁻¹)
      (a := (0 : ℝ)) (b := T)
    simp only [abs_neg, neg_zero] at hcomp
    linarith
  linarith

/-- Major-arc approximation error bound: for `k ≥ 2`, `Q ≤ P^(1/4)`, and `2 * Q^3 < P^k`,
the difference between the major-arc integral and the truncated main term is `O_k(P^(3k - 1/2))`. -/
theorem exists_majorArc_error_bound {k : ℕ} (hk : 2 ≤ k) :
    ∃ C_err : ℝ, 0 < C_err ∧ ∀ (P Q M : ℕ), 1 ≤ P → 1 ≤ Q →
      (Q : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ) → 2 * (Q : ℝ) ^ 3 < (P : ℝ) ^ k →
      ‖(∫ α in majorArcs k P Q, weylSum k P α ^ (4 * k) * eAdd (-α * (M : ℝ))) -
          singularSeriesPartial k (4 * k) Q M *
            ((P : ℂ) ^ (3 * k) *
              ∫ u in (-(Q : ℝ))..(Q : ℝ),
                oscIntegral k 1 u ^ (4 * k) * eAdd (-u * ((M : ℝ) / (P : ℝ) ^ k)))‖ ≤
        C_err * (P : ℝ) ^ ((3 * k : ℝ) - 1 / 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hε_pos : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
  obtain ⟨C_S, hC_S_pos, hC_S⟩ := norm_completeSum_le_rpow hk hε_pos
  set A₁ : ℝ := (4 * (k : ℝ)) * 2 ^ (4 * k - 1) * (4 * C_S) ^ (4 * k - 1) * (16 * (k : ℝ))
  set A₂ : ℝ := (4 * (k : ℝ)) * 2 ^ (4 * k - 1) * 2 * (16 * (k : ℝ)) ^ (4 * k)
  refine ⟨A₁ + A₂, by positivity, fun P Q M hP hQ hQ_le hQ3 => ?_⟩
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hPk_pos : (0 : ℝ) < (P : ℝ) ^ k := pow_pos hP_pos k
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hF_cont : Continuous (fun α : ℝ => weylSum k P α ^ (4 * k) * eAdd (-α * (M : ℝ))) := by
    have h2 : Continuous (fun α : ℝ => eAdd (-α * (M : ℝ))) := by
      have : (fun α : ℝ => eAdd (-α * (M : ℝ))) = (fun α : ℝ => eAdd (α * (-(M : ℝ)))) :=
        funext (fun α => by congr 1; ring)
      rw [this]
      exact continuous_eAdd_mul (-(M : ℝ))
    exact ((continuous_weylSum k P).pow (4 * k)).mul h2
  rw [setIntegral_majorArcs_eq_sum hP hQ hQ3 hF_cont, ← sum_majorArc_main_eq (by omega) hP M]
  rw [← Finset.sum_sub_distrib]
  have hQ2_le_Phalf : (Q : ℝ) ^ 2 ≤ (P : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      (Q : ℝ) ^ 2 ≤ ((P : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hQ_pos.le hQ_le 2
      _ = (P : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]; norm_num
  -- Bound each (q, a) integral difference
  have harc_bound : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
      ‖(∫ β in (-(Q : ℝ) / (P : ℝ) ^ k)..((Q : ℝ) / (P : ℝ) ^ k),
          weylSum k P ((a : ℝ) / (q : ℝ) + β) ^ (4 * k) * eAdd (-((a : ℝ) / (q : ℝ) + β) * (M : ℝ))) -
        (∫ β in (-(Q : ℝ) / (P : ℝ) ^ k)..((Q : ℝ) / (P : ℝ) ^ k),
          ((q : ℂ)⁻¹ * completeSum k q (a : ℤ) * oscIntegral k P β) ^ (4 * k) *
            eAdd (-((a : ℝ) / (q : ℝ) + β) * (M : ℝ)))‖ ≤
        (4 * (k : ℝ)) * 2 ^ (4 * k - 1) *
          ((4 * C_S) ^ (4 * k - 1) * (16 * (k : ℝ)) * (P : ℝ) ^ (3 * k - 1) +
            (2 * (Q : ℝ) / (P : ℝ) ^ k) * (16 * (k : ℝ) * (Q : ℝ) ^ 2) ^ (4 * k)) := by
    intro q hq a ha
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hq_le_Q : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
    have hcop_int : Int.gcd (a : ℤ) q = 1 := by
      have hcop := (Finset.mem_filter.mp ha).2
      simpa [Int.gcd] using hcop
    have hcont1 : Continuous (fun β : ℝ =>
        weylSum k P ((a : ℝ) / (q : ℝ) + β) ^ (4 * k) * eAdd (-((a : ℝ) / (q : ℝ) + β) * (M : ℝ))) :=
      hF_cont.comp (continuous_const.add continuous_id)
    have hcont2 : Continuous (fun β : ℝ =>
        ((q : ℂ)⁻¹ * completeSum k q (a : ℤ) * oscIntegral k P β) ^ (4 * k) *
          eAdd (-((a : ℝ) / (q : ℝ) + β) * (M : ℝ))) := by
      have hosc_c : Continuous (fun β : ℝ => oscIntegral k P β) := by
        have : (fun β : ℝ => oscIntegral k P β) = fun β => (P : ℂ) * oscIntegral k 1 (β * (P : ℝ) ^ k) :=
          funext (oscIntegral_scaling hP)
        rw [this]
        exact continuous_const.mul ((continuous_oscIntegral_unit k).comp (continuous_id.mul continuous_const))
      have he_c : Continuous (fun β : ℝ => eAdd (-((a : ℝ) / (q : ℝ) + β) * (M : ℝ))) := by
        have : (fun β : ℝ => eAdd (-((a : ℝ) / (q : ℝ) + β) * (M : ℝ))) =
            fun β => eAdd (-(a : ℝ) * (M : ℝ) / (q : ℝ)) * eAdd (β * (-(M : ℝ))) :=
          funext (fun β => by rw [← eAdd_add]; congr 1; ring)
        rw [this]
        exact continuous_const.mul (continuous_eAdd_mul (-(M : ℝ)))
      exact ((continuous_const.mul hosc_c).pow (4 * k)).mul he_c
    rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
    have hlo_le : -(Q : ℝ) / (P : ℝ) ^ k ≤ (Q : ℝ) / (P : ℝ) ^ k := by
      have hnonneg : (0 : ℝ) ≤ (Q : ℝ) / (P : ℝ) ^ k := by positivity
      linarith [show -(Q : ℝ) / (P : ℝ) ^ k = -((Q : ℝ) / (P : ℝ) ^ k) by ring]
    -- Pointwise bound on |β| ≤ Q / P^k
    have hpt : ∀ β ∈ Set.Icc (-(Q : ℝ) / (P : ℝ) ^ k) ((Q : ℝ) / (P : ℝ) ^ k),
        ‖weylSum k P ((a : ℝ) / (q : ℝ) + β) ^ (4 * k) * eAdd (-((a : ℝ) / (q : ℝ) + β) * (M : ℝ)) -
          ((q : ℂ)⁻¹ * completeSum k q (a : ℤ) * oscIntegral k P β) ^ (4 * k) *
            eAdd (-((a : ℝ) / (q : ℝ) + β) * (M : ℝ))‖ ≤
          (4 * (k : ℝ)) * 2 ^ (4 * k - 1) *
            ((4 * C_S) ^ (4 * k - 1) * (8 * (k : ℝ)) * (P : ℝ) ^ (4 * k - 1) *
                ((1 + (P : ℝ) ^ k * |β|) ^ 2)⁻¹ +
              (16 * (k : ℝ) * (Q : ℝ) ^ 2) ^ (4 * k)) := by
      intro β hβ
      have hβ_abs : |β| ≤ (Q : ℝ) / (P : ℝ) ^ k :=
        abs_le.mpr ⟨by linarith [hβ.1, show -(Q : ℝ) / (P : ℝ) ^ k = -((Q : ℝ) / (P : ℝ) ^ k) by ring], hβ.2⟩
      have hPkβ_le : (P : ℝ) ^ k * |β| ≤ (Q : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hβ_abs hPk_pos.le
        rwa [mul_div_cancel₀ _ hPk_pos.ne'] at h1
      rw [← sub_mul, norm_mul, norm_eAdd, mul_one]
      set z : ℂ := weylSum k P ((a : ℝ) / (q : ℝ) + β)
      set w : ℂ := (q : ℂ)⁻¹ * completeSum k q (a : ℤ) * oscIntegral k P β
      have hsplit := norm_pow_sub_pow_le_split z w (by omega : 1 ≤ 4 * k)
      have hE_le : ‖z - w‖ ≤ 8 * (k : ℝ) * (q : ℝ) * (1 + (P : ℝ) ^ k * |β|) :=
        norm_weylSum_sub_main_le (by omega) hP hq1 (a : ℤ) β
      have hE_crude : ‖z - w‖ ≤ 16 * (k : ℝ) * (Q : ℝ) ^ 2 := by
        have h1 : 1 + (P : ℝ) ^ k * |β| ≤ 2 * (Q : ℝ) := by linarith
        have h2 : (q : ℝ) * (1 + (P : ℝ) ^ k * |β|) ≤ (Q : ℝ) * (2 * (Q : ℝ)) :=
          mul_le_mul hq_le_Q h1 (by positivity) hQ_pos.le
        nlinarith
      have hV_le : ‖w‖ ≤ 4 * C_S * (P : ℝ) * (q : ℝ) ^ (-(1 / (2 * (k : ℝ)))) *
          (1 + (P : ℝ) ^ k * |β|) ^ (-(1 / (k : ℝ))) := by
        dsimp only [w]
        rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
        have hS := hC_S q hq1 (a : ℤ) hcop_int
        have hv := norm_oscIntegral_le hk hP β
        have hq_exp : (q : ℝ)⁻¹ * (C_S * (q : ℝ) ^ (1 - 1 / (k : ℝ) + 1 / (2 * (k : ℝ)))) =
            C_S * (q : ℝ) ^ (-(1 / (2 * (k : ℝ)))) := by
          rw [show (q : ℝ)⁻¹ = (q : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one]]
          rw [mul_left_comm, ← Real.rpow_add hq_pos]
          congr 2
          field_simp [hk_pos.ne']; ring
        have hosc_exp : 4 * (P : ℝ) / (1 + (P : ℝ) ^ k * |β|) ^ (1 / (k : ℝ)) =
            4 * (P : ℝ) * (1 + (P : ℝ) ^ k * |β|) ^ (-(1 / (k : ℝ))) := by
          rw [div_eq_mul_inv, Real.rpow_neg (by positivity)]
        have h1 : (q : ℝ)⁻¹ * ‖completeSum k q (a : ℤ)‖ * ‖oscIntegral k P β‖ ≤
            ((q : ℝ)⁻¹ * (C_S * (q : ℝ) ^ (1 - 1 / (k : ℝ) + 1 / (2 * (k : ℝ))))) *
              (4 * (P : ℝ) / (1 + (P : ℝ) ^ k * |β|) ^ (1 / (k : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hS (by positivity)) hv (norm_nonneg _) (by positivity)
        rw [hq_exp, hosc_exp] at h1
        linarith [show C_S * (q : ℝ) ^ (-(1 / (2 * (k : ℝ)))) *
            (4 * (P : ℝ) * (1 + (P : ℝ) ^ k * |β|) ^ (-(1 / (k : ℝ)))) =
            4 * C_S * (P : ℝ) * (q : ℝ) ^ (-(1 / (2 * (k : ℝ)))) *
              (1 + (P : ℝ) ^ k * |β|) ^ (-(1 / (k : ℝ))) by ring]
      -- Bound ‖w‖^(4k-1) * ‖z-w‖
      have hterm1 : ‖w‖ ^ (4 * k - 1) * ‖z - w‖ ≤
          (4 * C_S) ^ (4 * k - 1) * (8 * (k : ℝ)) * (P : ℝ) ^ (4 * k - 1) *
            ((1 + (P : ℝ) ^ k * |β|) ^ 2)⁻¹ := by
        have hV_pow : ‖w‖ ^ (4 * k - 1) ≤
            (4 * C_S) ^ (4 * k - 1) * (P : ℝ) ^ (4 * k - 1) *
              (q : ℝ) ^ (-((4 * k - 1 : ℕ) : ℝ) / (2 * (k : ℝ))) *
              (1 + (P : ℝ) ^ k * |β|) ^ (-((4 * k - 1 : ℕ) : ℝ) / (k : ℝ)) := by
          calc
            ‖w‖ ^ (4 * k - 1)
                ≤ (4 * C_S * (P : ℝ) * (q : ℝ) ^ (-(1 / (2 * (k : ℝ)))) *
                    (1 + (P : ℝ) ^ k * |β|) ^ (-(1 / (k : ℝ)))) ^ (4 * k - 1) :=
              pow_le_pow_left₀ (norm_nonneg _) hV_le _
            _ = (4 * C_S) ^ (4 * k - 1) * (P : ℝ) ^ (4 * k - 1) *
                  ((q : ℝ) ^ (-(1 / (2 * (k : ℝ))))) ^ (4 * k - 1) *
                  ((1 + (P : ℝ) ^ k * |β|) ^ (-(1 / (k : ℝ)))) ^ (4 * k - 1) := by
              simp only [mul_pow]
            _ = (4 * C_S) ^ (4 * k - 1) * (P : ℝ) ^ (4 * k - 1) *
                  (q : ℝ) ^ (-((4 * k - 1 : ℕ) : ℝ) / (2 * (k : ℝ))) *
                  (1 + (P : ℝ) ^ k * |β|) ^ (-((4 * k - 1 : ℕ) : ℝ) / (k : ℝ)) := by
              rw [← Real.rpow_natCast ((q : ℝ) ^ _), ← Real.rpow_mul hq_pos.le,
                ← Real.rpow_natCast ((1 + (P : ℝ) ^ k * |β|) ^ _), ← Real.rpow_mul (by positivity)]
              have hexp1 : -(1 / (2 * (k : ℝ))) * ((4 * k - 1 : ℕ) : ℝ) =
                  -((4 * k - 1 : ℕ) : ℝ) / (2 * (k : ℝ)) := by ring
              have hexp2 : -(1 / (k : ℝ)) * ((4 * k - 1 : ℕ) : ℝ) =
                  -((4 * k - 1 : ℕ) : ℝ) / (k : ℝ) := by ring
              rw [hexp1, hexp2]
        have hq_cancel : (q : ℝ) ^ (-((4 * k - 1 : ℕ) : ℝ) / (2 * (k : ℝ))) * (q : ℝ) ≤ 1 := by
          conv_lhs => rhs; rw [← Real.rpow_one (q : ℝ)]
          rw [← Real.rpow_add hq_pos]
          refine Real.rpow_le_one_of_one_le_of_nonpos hq_ge1 ?_
          have h4k : (2 : ℝ) * (k : ℝ) ≤ ((4 * k - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 2 * k ≤ 4 * k - 1)
          have hdiv_ge : 1 ≤ ((4 * k - 1 : ℕ) : ℝ) / (2 * (k : ℝ)) :=
            (one_le_div (by positivity)).mpr h4k
          have hneg : -((4 * k - 1 : ℕ) : ℝ) / (2 * (k : ℝ)) =
              -(((4 * k - 1 : ℕ) : ℝ) / (2 * (k : ℝ))) := by ring
          linarith
        have hu_cancel : (1 + (P : ℝ) ^ k * |β|) ^ (-((4 * k - 1 : ℕ) : ℝ) / (k : ℝ)) *
            (1 + (P : ℝ) ^ k * |β|) ≤ ((1 + (P : ℝ) ^ k * |β|) ^ 2)⁻¹ := by
          set u : ℝ := 1 + (P : ℝ) ^ k * |β|
          have hu_ge1 : (1 : ℝ) ≤ u := by dsimp only [u]; linarith [show 0 ≤ (P : ℝ) ^ k * |β| by positivity]
          have hu_pos : (0 : ℝ) < u := by linarith
          conv_lhs => rhs; rw [← Real.rpow_one u]
          rw [← Real.rpow_add hu_pos]
          rw [show (u ^ 2)⁻¹ = u ^ (-2 : ℝ) by rw [Real.rpow_neg hu_pos.le, Real.rpow_two]]
          refine Real.rpow_le_rpow_of_exponent_le hu_ge1 ?_
          have h3k : (3 : ℝ) * (k : ℝ) ≤ ((4 * k - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 3 * k ≤ 4 * k - 1)
          have hdiv_ge : 3 ≤ ((4 * k - 1 : ℕ) : ℝ) / (k : ℝ) :=
            (le_div_iff₀ hk_pos).mpr h3k
          have hneg : -((4 * k - 1 : ℕ) : ℝ) / (k : ℝ) = -(((4 * k - 1 : ℕ) : ℝ) / (k : ℝ)) := by ring
          linarith
        have hmul := mul_le_mul hV_pow hE_le (norm_nonneg _) (by positivity)
        calc
          ‖w‖ ^ (4 * k - 1) * ‖z - w‖
              ≤ ((4 * C_S) ^ (4 * k - 1) * (P : ℝ) ^ (4 * k - 1) *
                  (q : ℝ) ^ (-((4 * k - 1 : ℕ) : ℝ) / (2 * (k : ℝ))) *
                  (1 + (P : ℝ) ^ k * |β|) ^ (-((4 * k - 1 : ℕ) : ℝ) / (k : ℝ))) *
                (8 * (k : ℝ) * (q : ℝ) * (1 + (P : ℝ) ^ k * |β|)) := hmul
          _ = ((4 * C_S) ^ (4 * k - 1) * (8 * (k : ℝ)) * (P : ℝ) ^ (4 * k - 1)) *
                (((q : ℝ) ^ (-((4 * k - 1 : ℕ) : ℝ) / (2 * (k : ℝ))) * (q : ℝ)) *
                  ((1 + (P : ℝ) ^ k * |β|) ^ (-((4 * k - 1 : ℕ) : ℝ) / (k : ℝ)) *
                    (1 + (P : ℝ) ^ k * |β|))) := by ring
          _ ≤ ((4 * C_S) ^ (4 * k - 1) * (8 * (k : ℝ)) * (P : ℝ) ^ (4 * k - 1)) *
                (1 * ((1 + (P : ℝ) ^ k * |β|) ^ 2)⁻¹) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul hq_cancel hu_cancel (by positivity) zero_le_one
          _ = (4 * C_S) ^ (4 * k - 1) * (8 * (k : ℝ)) * (P : ℝ) ^ (4 * k - 1) *
                ((1 + (P : ℝ) ^ k * |β|) ^ 2)⁻¹ := by ring
      have hterm2 : ‖z - w‖ ^ (4 * k) ≤ (16 * (k : ℝ) * (Q : ℝ) ^ 2) ^ (4 * k) :=
        pow_le_pow_left₀ (norm_nonneg _) hE_crude _
      calc
        ‖z ^ (4 * k) - w ^ (4 * k)‖
            ≤ ((4 * k : ℕ) : ℝ) * 2 ^ (4 * k - 1) * (‖w‖ ^ (4 * k - 1) * ‖z - w‖ + ‖z - w‖ ^ (4 * k)) := hsplit
        _ = (4 * (k : ℝ)) * 2 ^ (4 * k - 1) * (‖w‖ ^ (4 * k - 1) * ‖z - w‖ + ‖z - w‖ ^ (4 * k)) := by
          push_cast; ring
        _ ≤ (4 * (k : ℝ)) * 2 ^ (4 * k - 1) *
              ((4 * C_S) ^ (4 * k - 1) * (8 * (k : ℝ)) * (P : ℝ) ^ (4 * k - 1) *
                  ((1 + (P : ℝ) ^ k * |β|) ^ 2)⁻¹ +
                (16 * (k : ℝ) * (Q : ℝ) ^ 2) ^ (4 * k)) := by
          refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    -- Integrate the pointwise bound over [-Q/P^k, Q/P^k]
    have hcont_u : Continuous (fun β : ℝ => ((1 + (P : ℝ) ^ k * |β|) ^ 2)⁻¹) :=
      Continuous.inv₀ ((continuous_const.add (continuous_const.mul continuous_abs)).pow 2)
        (fun β => by
          have hpos : (0 : ℝ) < 1 + (P : ℝ) ^ k * |β| := by
            linarith [show (0 : ℝ) ≤ (P : ℝ) ^ k * |β| by positivity]
          exact pow_ne_zero 2 hpos.ne')
    have hcont_rhs : Continuous (fun β : ℝ =>
        (4 * (k : ℝ)) * 2 ^ (4 * k - 1) *
          ((4 * C_S) ^ (4 * k - 1) * (8 * (k : ℝ)) * (P : ℝ) ^ (4 * k - 1) *
              ((1 + (P : ℝ) ^ k * |β|) ^ 2)⁻¹ +
            (16 * (k : ℝ) * (Q : ℝ) ^ 2) ^ (4 * k))) :=
      continuous_const.mul ((continuous_const.mul hcont_u).add continuous_const)
    have hint_le :
        ‖∫ β in (-(Q : ℝ) / (P : ℝ) ^ k)..((Q : ℝ) / (P : ℝ) ^ k),
            (weylSum k P ((a : ℝ) / (q : ℝ) + β) ^ (4 * k) * eAdd (-((a : ℝ) / (q : ℝ) + β) * (M : ℝ)) -
              ((q : ℂ)⁻¹ * completeSum k q (a : ℤ) * oscIntegral k P β) ^ (4 * k) *
                eAdd (-((a : ℝ) / (q : ℝ) + β) * (M : ℝ)))‖ ≤
          ∫ β in (-(Q : ℝ) / (P : ℝ) ^ k)..((Q : ℝ) / (P : ℝ) ^ k),
            (4 * (k : ℝ)) * 2 ^ (4 * k - 1) *
              ((4 * C_S) ^ (4 * k - 1) * (8 * (k : ℝ)) * (P : ℝ) ^ (4 * k - 1) *
                  ((1 + (P : ℝ) ^ k * |β|) ^ 2)⁻¹ +
                (16 * (k : ℝ) * (Q : ℝ) ^ 2) ^ (4 * k)) :=
      intervalIntegral.norm_integral_le_of_norm_le hlo_le
        (Filter.Eventually.of_forall (fun β hβ => hpt β ⟨hβ.1.le, hβ.2⟩))
        (hcont_rhs.intervalIntegrable _ _)
    -- Evaluate the RHS integral
    have hu_int_le : (∫ β in (-(Q : ℝ) / (P : ℝ) ^ k)..((Q : ℝ) / (P : ℝ) ^ k),
        ((1 + (P : ℝ) ^ k * |β|) ^ 2)⁻¹) ≤ 2 / (P : ℝ) ^ k := by
      have hrew : ∀ β : ℝ, ((1 + (P : ℝ) ^ k * |β|) ^ 2)⁻¹ = ((1 + |β * (P : ℝ) ^ k|) ^ 2)⁻¹ := by
        intro β
        rw [abs_mul, abs_of_pos hPk_pos, mul_comm]
      simp_rw [hrew]
      have hcomp := intervalIntegral.integral_comp_mul_right (fun u : ℝ => ((1 + |u|) ^ 2)⁻¹)
        hPk_pos.ne' (a := -(Q : ℝ) / (P : ℝ) ^ k) (b := (Q : ℝ) / (P : ℝ) ^ k)
      have ha_eq : -(Q : ℝ) / (P : ℝ) ^ k * (P : ℝ) ^ k = -(Q : ℝ) := by field_simp [hPk_pos.ne']
      have hb_eq : (Q : ℝ) / (P : ℝ) ^ k * (P : ℝ) ^ k = (Q : ℝ) := by field_simp [hPk_pos.ne']
      rw [ha_eq, hb_eq] at hcomp
      rw [hcomp, smul_eq_mul, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (integral_one_add_abs_pow_neg_two_le (Q : ℝ) hQ_pos.le) (by positivity)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hcont_u.const_mul _).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hint_le
    have hlen_arc : (Q : ℝ) / (P : ℝ) ^ k - (-(Q : ℝ) / (P : ℝ) ^ k) = 2 * (Q : ℝ) / (P : ℝ) ^ k := by ring
    rw [hlen_arc] at hint_le
    have hP_cancel : (P : ℝ) ^ (4 * k - 1) * (2 / (P : ℝ) ^ k) = 2 * (P : ℝ) ^ (3 * k - 1) := by
      have hpow : (P : ℝ) ^ (4 * k - 1) = (P : ℝ) ^ (3 * k - 1) * (P : ℝ) ^ k := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]; field_simp [hPk_pos.ne']
    calc
      ‖_‖ ≤ (4 * (k : ℝ)) * 2 ^ (4 * k - 1) *
            ((4 * C_S) ^ (4 * k - 1) * (8 * (k : ℝ)) * (P : ℝ) ^ (4 * k - 1) * (2 / (P : ℝ) ^ k) +
              (2 * (Q : ℝ) / (P : ℝ) ^ k) * (16 * (k : ℝ) * (Q : ℝ) ^ 2) ^ (4 * k)) := by
        refine le_trans hint_le (mul_le_mul_of_nonneg_left ?_ (by positivity))
        linarith [mul_le_mul_of_nonneg_left hu_int_le
          (show 0 ≤ (4 * C_S) ^ (4 * k - 1) * (8 * (k : ℝ)) * (P : ℝ) ^ (4 * k - 1) by positivity)]
      _ = (4 * (k : ℝ)) * 2 ^ (4 * k - 1) *
            ((4 * C_S) ^ (4 * k - 1) * (16 * (k : ℝ)) * (P : ℝ) ^ (3 * k - 1) +
              (2 * (Q : ℝ) / (P : ℝ) ^ k) * (16 * (k : ℝ) * (Q : ℝ) ^ 2) ^ (4 * k)) := by
        congr 1
        rw [show (4 * C_S) ^ (4 * k - 1) * (8 * (k : ℝ)) * (P : ℝ) ^ (4 * k - 1) * (2 / (P : ℝ) ^ k) =
          (4 * C_S) ^ (4 * k - 1) * (8 * (k : ℝ)) * ((P : ℝ) ^ (4 * k - 1) * (2 / (P : ℝ) ^ k)) by ring, hP_cancel]
        ring
  -- Sum over all q ∈ Icc 1 Q and a ∈ (Icc 1 q).filter (Coprime · q) (at most Q^2 terms)
  have hcount : ∑ q ∈ Finset.Icc 1 Q,
      ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).card ≤ Q ^ 2 := by
    calc
      ∑ q ∈ Finset.Icc 1 Q, ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).card
          ≤ ∑ q ∈ Finset.Icc 1 Q, (Finset.Icc 1 q).card :=
        Finset.sum_le_sum (fun q _ => Finset.card_filter_le _ _)
      _ ≤ ∑ _q ∈ Finset.Icc 1 Q, Q := by
        refine Finset.sum_le_sum (fun q hq => ?_)
        rw [Nat.card_Icc]; have := (Finset.mem_Icc.mp hq).2; omega
      _ = Q ^ 2 := by
        rw [Finset.sum_const, Nat.card_Icc, show Q + 1 - 1 = Q by omega, smul_eq_mul, sq]
  set B : ℝ := (4 * (k : ℝ)) * 2 ^ (4 * k - 1) *
    ((4 * C_S) ^ (4 * k - 1) * (16 * (k : ℝ)) * (P : ℝ) ^ (3 * k - 1) +
      (2 * (Q : ℝ) / (P : ℝ) ^ k) * (16 * (k : ℝ) * (Q : ℝ) ^ 2) ^ (4 * k))
  have hB_nonneg : 0 ≤ B := by dsimp only [B]; positivity
  have hsum_le_Q2B :
      ‖∑ q ∈ Finset.Icc 1 Q,
          ((∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
              ∫ β in (-(Q : ℝ) / (P : ℝ) ^ k)..((Q : ℝ) / (P : ℝ) ^ k),
                weylSum k P ((a : ℝ) / (q : ℝ) + β) ^ (4 * k) *
                  eAdd (-((a : ℝ) / (q : ℝ) + β) * (M : ℝ))) -
            (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
              ∫ β in (-(Q : ℝ) / (P : ℝ) ^ k)..((Q : ℝ) / (P : ℝ) ^ k),
                ((q : ℂ)⁻¹ * completeSum k q (a : ℤ) * oscIntegral k P β) ^ (4 * k) *
                  eAdd (-((a : ℝ) / (q : ℝ) + β) * (M : ℝ))))‖ ≤ (Q : ℝ) ^ 2 * B := by
    calc
      ‖∑ q ∈ Finset.Icc 1 Q,
          ((∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
              ∫ β in (-(Q : ℝ) / (P : ℝ) ^ k)..((Q : ℝ) / (P : ℝ) ^ k),
                weylSum k P ((a : ℝ) / (q : ℝ) + β) ^ (4 * k) *
                  eAdd (-((a : ℝ) / (q : ℝ) + β) * (M : ℝ))) -
            (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
              ∫ β in (-(Q : ℝ) / (P : ℝ) ^ k)..((Q : ℝ) / (P : ℝ) ^ k),
                ((q : ℂ)⁻¹ * completeSum k q (a : ℤ) * oscIntegral k P β) ^ (4 * k) *
                  eAdd (-((a : ℝ) / (q : ℝ) + β) * (M : ℝ))))‖
          ≤ ∑ q ∈ Finset.Icc 1 Q,
              ‖(∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
                  ∫ β in (-(Q : ℝ) / (P : ℝ) ^ k)..((Q : ℝ) / (P : ℝ) ^ k),
                    weylSum k P ((a : ℝ) / (q : ℝ) + β) ^ (4 * k) *
                      eAdd (-((a : ℝ) / (q : ℝ) + β) * (M : ℝ))) -
                (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
                  ∫ β in (-(Q : ℝ) / (P : ℝ) ^ k)..((Q : ℝ) / (P : ℝ) ^ k),
                    ((q : ℂ)⁻¹ * completeSum k q (a : ℤ) * oscIntegral k P β) ^ (4 * k) *
                      eAdd (-((a : ℝ) / (q : ℝ) + β) * (M : ℝ)))‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ Finset.Icc 1 Q,
            ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
              ‖(∫ β in (-(Q : ℝ) / (P : ℝ) ^ k)..((Q : ℝ) / (P : ℝ) ^ k),
                  weylSum k P ((a : ℝ) / (q : ℝ) + β) ^ (4 * k) *
                    eAdd (-((a : ℝ) / (q : ℝ) + β) * (M : ℝ))) -
                (∫ β in (-(Q : ℝ) / (P : ℝ) ^ k)..((Q : ℝ) / (P : ℝ) ^ k),
                  ((q : ℂ)⁻¹ * completeSum k q (a : ℤ) * oscIntegral k P β) ^ (4 * k) *
                    eAdd (-((a : ℝ) / (q : ℝ) + β) * (M : ℝ)))‖ := by
        refine Finset.sum_le_sum (fun q _ => ?_)
        rw [← Finset.sum_sub_distrib]
        exact norm_sum_le _ _
      _ ≤ ∑ q ∈ Finset.Icc 1 Q,
            ∑ _a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q), B :=
        Finset.sum_le_sum (fun q hq => Finset.sum_le_sum (fun a ha => harc_bound q hq a ha))
      _ = ((∑ q ∈ Finset.Icc 1 Q, ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).card : ℕ) : ℝ) * B := by
        simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum]
      _ ≤ ((Q ^ 2 : ℕ) : ℝ) * B :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) hB_nonneg
      _ = (Q : ℝ) ^ 2 * B := by push_cast; rfl
  -- Bound Q^2 * P^(3k - 1) ≤ P^(3k - 1/2) and Q^(8k + 3) / P^k ≤ P^(3k - 1/2)
  have htermA1 : (Q : ℝ) ^ 2 * (P : ℝ) ^ (3 * k - 1) ≤ (P : ℝ) ^ ((3 * k : ℝ) - 1 / 2) := by
    calc
      (Q : ℝ) ^ 2 * (P : ℝ) ^ (3 * k - 1)
          ≤ (P : ℝ) ^ (1 / 2 : ℝ) * (P : ℝ) ^ (3 * k - 1) :=
        mul_le_mul_of_nonneg_right hQ2_le_Phalf (by positivity)
      _ = (P : ℝ) ^ (1 / 2 : ℝ) * (P : ℝ) ^ ((3 * k - 1 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      _ = (P : ℝ) ^ ((1 / 2 : ℝ) + ((3 * k - 1 : ℕ) : ℝ)) := (Real.rpow_add hP_pos _ _).symm
      _ = (P : ℝ) ^ ((3 * k : ℝ) - 1 / 2) := by
        congr 1
        rw [Nat.cast_sub (by omega : 1 ≤ 3 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        ring
  have htermA2 : (Q : ℝ) ^ 2 * ((2 * (Q : ℝ) / (P : ℝ) ^ k) * ((Q : ℝ) ^ 2) ^ (4 * k)) ≤
      2 * (P : ℝ) ^ ((3 * k : ℝ) - 1 / 2) := by
    have hpow_Q : (Q : ℝ) ^ 2 * ((2 * (Q : ℝ) / (P : ℝ) ^ k) * ((Q : ℝ) ^ 2) ^ (4 * k)) =
        2 * ((Q : ℝ) ^ (8 * k + 3) / (P : ℝ) ^ k) := by
      rw [← pow_mul, show 2 * (4 * k) = 8 * k by ring]
      ring
    rw [hpow_Q]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hQ_pow_le : (Q : ℝ) ^ (8 * k + 3) ≤ (P : ℝ) ^ (((8 * k + 3 : ℕ) : ℝ) / 4) := by
      calc
        (Q : ℝ) ^ (8 * k + 3)
            ≤ ((P : ℝ) ^ (1 / 4 : ℝ)) ^ (8 * k + 3) := pow_le_pow_left₀ hQ_pos.le hQ_le _
        _ = (P : ℝ) ^ (((8 * k + 3 : ℕ) : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]; congr 1; ring
    calc
      (Q : ℝ) ^ (8 * k + 3) / (P : ℝ) ^ k
          ≤ (P : ℝ) ^ (((8 * k + 3 : ℕ) : ℝ) / 4) / (P : ℝ) ^ (k : ℝ) := by
        rw [Real.rpow_natCast]
        exact div_le_div_of_nonneg_right hQ_pow_le hPk_pos.le
      _ = (P : ℝ) ^ ((((8 * k + 3 : ℕ) : ℝ) / 4) - (k : ℝ)) := (Real.rpow_sub hP_pos _ _).symm
      _ ≤ (P : ℝ) ^ ((3 * k : ℝ) - 1 / 2) := by
        refine Real.rpow_le_rpow_of_exponent_le hP_ge1 ?_
        push_cast
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
  calc
    ‖_‖ ≤ (Q : ℝ) ^ 2 * B := hsum_le_Q2B
    _ = A₁ * ((Q : ℝ) ^ 2 * (P : ℝ) ^ (3 * k - 1)) +
        ((4 * (k : ℝ)) * 2 ^ (4 * k - 1) * (16 * (k : ℝ)) ^ (4 * k)) *
          ((Q : ℝ) ^ 2 * ((2 * (Q : ℝ) / (P : ℝ) ^ k) * ((Q : ℝ) ^ 2) ^ (4 * k))) := by
      dsimp only [A₁, B]
      rw [mul_pow (16 * (k : ℝ)) ((Q : ℝ) ^ 2) (4 * k)]
      ring
    _ ≤ A₁ * (P : ℝ) ^ ((3 * k : ℝ) - 1 / 2) +
        ((4 * (k : ℝ)) * 2 ^ (4 * k - 1) * (16 * (k : ℝ)) ^ (4 * k)) *
          (2 * (P : ℝ) ^ ((3 * k : ℝ) - 1 / 2)) := by
      have hA1_nonneg : 0 ≤ A₁ := by dsimp only [A₁]; positivity
      exact add_le_add (mul_le_mul_of_nonneg_left htermA1 hA1_nonneg)
        (mul_le_mul_of_nonneg_left htermA2 (by positivity))
    _ = (A₁ + A₂) * (P : ℝ) ^ ((3 * k : ℝ) - 1 / 2) := by dsimp only [A₂]; ring

/-- Uniform major-arc lower bound for a single residual `M ∈ [P^k, 3 * P^k]`. -/
theorem exists_majorArc_single_lower_bound {k : ℕ} (hk : 2 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∃ Q₀ P₀ : ℕ, 1 ≤ Q₀ ∧ 1 ≤ P₀ ∧
      ∀ (P Q M : ℕ), P₀ ≤ P → Q₀ ≤ Q →
        (Q : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ) → 2 * (Q : ℝ) ^ 3 < (P : ℝ) ^ k →
        (P : ℝ) ^ k ≤ (M : ℝ) → (M : ℝ) ≤ 3 * (P : ℝ) ^ k →
        c * (P : ℝ) ^ (3 * k) ≤
          (∫ α in majorArcs k P Q, weylSum k P α ^ (4 * k) * eAdd (-α * (M : ℝ))).re := by
  obtain ⟨c_S, hc_S_pos, hS_pos⟩ := exists_singularSeries_re_pos hk
  obtain ⟨C_S_tail, hC_S_tail_pos, hS_tail⟩ := exists_singularSeries_tail_bound hk
  obtain ⟨c_J, hc_J_pos, hJ_pos⟩ := exists_singularIntegral_re_pos hk
  obtain ⟨C_err, hC_err_pos, herr⟩ := exists_majorArc_error_bound hk
  -- Uniform upper bounds on ‖S(M)‖ and ‖J(ξ)‖
  have hS_norm_le : ∀ M : ℕ, ‖singularSeries k (4 * k) M‖ ≤ 1 + C_S_tail := by
    intro M
    have h1 := hS_tail 1 le_rfl M
    have hpart1 : singularSeriesPartial k (4 * k) 1 M = 1 := by
      unfold singularSeriesPartial
      rw [Finset.Icc_self, Finset.sum_singleton, singularTerm_one]
    rw [hpart1, Nat.cast_one, div_one] at h1
    calc
      ‖singularSeries k (4 * k) M‖
          = ‖1 + (singularSeries k (4 * k) M - 1)‖ := by ring_nf
      _ ≤ ‖(1 : ℂ)‖ + ‖singularSeries k (4 * k) M - 1‖ := norm_add_le _ _
      _ ≤ 1 + C_S_tail := by rw [norm_one]; linarith
  have hJ_norm_le : ∀ ξ : ℝ, ‖singularIntegral k (4 * k) ξ‖ ≤ (4 : ℝ) ^ (4 * k) * 3 := by
    intro ξ
    have h1 := singularIntegral_tail_bound hk (T := 1) le_rfl ξ
    rw [one_pow, div_one] at h1
    have hmid : ‖∫ β in (-1 : ℝ)..1, oscIntegral k 1 β ^ (4 * k) * eAdd (-β * ξ)‖ ≤
        (4 : ℝ) ^ (4 * k) * 2 := by
      have hle : ‖∫ β in (-1 : ℝ)..1, oscIntegral k 1 β ^ (4 * k) * eAdd (-β * ξ)‖ ≤
          (4 : ℝ) ^ (4 * k) * |(1 : ℝ) - (-1 : ℝ)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const (fun β _ => ?_)
        rw [norm_mul, norm_eAdd, mul_one]
        calc
          ‖oscIntegral k 1 β ^ (4 * k)‖
              ≤ (4 : ℝ) ^ (4 * k) * ((1 + |β|) ^ 4)⁻¹ := norm_oscIntegral_unit_pow_le hk β
          _ ≤ (4 : ℝ) ^ (4 * k) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine inv_le_one_of_one_le₀ ?_
            exact one_le_pow₀ (by linarith [abs_nonneg β])
          _ = (4 : ℝ) ^ (4 * k) := mul_one _
      rw [show |(1 : ℝ) - (-1 : ℝ)| = 2 by norm_num] at hle
      exact hle
    calc
      ‖singularIntegral k (4 * k) ξ‖
          = ‖(∫ β in (-1 : ℝ)..1, oscIntegral k 1 β ^ (4 * k) * eAdd (-β * ξ)) +
              (singularIntegral k (4 * k) ξ -
                ∫ β in (-1 : ℝ)..1, oscIntegral k 1 β ^ (4 * k) * eAdd (-β * ξ))‖ := by
            congr 1; ring
      _ ≤ ‖∫ β in (-1 : ℝ)..1, oscIntegral k 1 β ^ (4 * k) * eAdd (-β * ξ)‖ +
            ‖singularIntegral k (4 * k) ξ -
              ∫ β in (-1 : ℝ)..1, oscIntegral k 1 β ^ (4 * k) * eAdd (-β * ξ)‖ := norm_add_le _ _
      _ ≤ (4 : ℝ) ^ (4 * k) * 2 + (4 : ℝ) ^ (4 * k) := by linarith
      _ = (4 : ℝ) ^ (4 * k) * 3 := by ring
  set C_tail : ℝ := C_S_tail * ((4 : ℝ) ^ (4 * k) * 3) +
      (1 + C_S_tail) * (4 : ℝ) ^ (4 * k) + C_S_tail * (4 : ℝ) ^ (4 * k)
  have hC_tail_pos : 0 < C_tail := by dsimp only [C_tail]; positivity
  set c : ℝ := c_S * c_J / 2
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  set Q₀ : ℕ := max 1 (Nat.ceil (4 * C_tail / (c_S * c_J)))
  set P₀ : ℕ := max 1 (Nat.ceil ((4 * C_err / (c_S * c_J)) ^ 2))
  refine ⟨c, hc_pos, Q₀, P₀, le_max_left _ _, le_max_left _ _,
    fun P Q M hP hQ hQ_le hQ3 hM_lo hM_hi => ?_⟩
  have hP1 : 1 ≤ P := le_trans (le_max_left _ _) hP
  have hQ1 : 1 ≤ Q := le_trans (le_max_left _ _) hQ
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  have hPk_pos : (0 : ℝ) < (P : ℝ) ^ k := pow_pos hP_pos k
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
  set ξ : ℝ := (M : ℝ) / (P : ℝ) ^ k
  have hξ_mem : ξ ∈ Set.Icc (1 : ℝ) 3 := by
    refine ⟨?_, ?_⟩
    · exact (one_le_div hPk_pos).mpr hM_lo
    · exact (div_le_iff₀ hPk_pos).mpr hM_hi
  set S : ℂ := singularSeries k (4 * k) M
  set S_Q : ℂ := singularSeriesPartial k (4 * k) Q M
  set J : ℂ := singularIntegral k (4 * k) ξ
  set J_Q : ℂ := ∫ u in (-(Q : ℝ))..(Q : ℝ), oscIntegral k 1 u ^ (4 * k) * eAdd (-u * ξ)
  -- Product tail bound ‖S_Q * J_Q - S * J‖ ≤ C_tail / Q
  have hprod_tail : ‖S_Q * J_Q - S * J‖ ≤ C_tail / (Q : ℝ) := by
    have hrew : S_Q * J_Q - S * J =
        (S_Q - S) * J + S * (J_Q - J) + (S_Q - S) * (J_Q - J) := by ring
    rw [hrew]
    have hS_diff : ‖S_Q - S‖ ≤ C_S_tail / (Q : ℝ) := by
      rw [norm_sub_rev]; exact hS_tail Q hQ1 M
    have hJ_diff : ‖J_Q - J‖ ≤ (4 : ℝ) ^ (4 * k) / (Q : ℝ) := by
      rw [norm_sub_rev]
      have h1 := singularIntegral_tail_bound hk hQ_ge1 ξ
      have hQ_le_Q3 : (Q : ℝ) ≤ (Q : ℝ) ^ 3 := by
        calc (Q : ℝ) = (Q : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (Q : ℝ) ^ 3 := pow_le_pow_right₀ hQ_ge1 (by omega)
      exact le_trans h1 (div_le_div_of_nonneg_left (by positivity) hQ_pos hQ_le_Q3)
    have hJ_diff1 : ‖J_Q - J‖ ≤ (4 : ℝ) ^ (4 * k) := by
      exact le_trans hJ_diff (div_le_self (by positivity) hQ_ge1)
    calc
      ‖(S_Q - S) * J + S * (J_Q - J) + (S_Q - S) * (J_Q - J)‖
          ≤ ‖(S_Q - S) * J + S * (J_Q - J)‖ + ‖(S_Q - S) * (J_Q - J)‖ := norm_add_le _ _
      _ ≤ ‖(S_Q - S) * J‖ + ‖S * (J_Q - J)‖ + ‖(S_Q - S) * (J_Q - J)‖ := by
        linarith [norm_add_le ((S_Q - S) * J) (S * (J_Q - J))]
      _ = ‖S_Q - S‖ * ‖J‖ + ‖S‖ * ‖J_Q - J‖ + ‖S_Q - S‖ * ‖J_Q - J‖ := by
        rw [norm_mul, norm_mul, norm_mul]
      _ ≤ (C_S_tail / (Q : ℝ)) * ((4 : ℝ) ^ (4 * k) * 3) +
            (1 + C_S_tail) * ((4 : ℝ) ^ (4 * k) / (Q : ℝ)) +
            (C_S_tail / (Q : ℝ)) * (4 : ℝ) ^ (4 * k) := by
        have h1 := mul_le_mul hS_diff (hJ_norm_le ξ) (norm_nonneg _) (by positivity)
        have h2 := mul_le_mul (hS_norm_le M) hJ_diff (norm_nonneg _) (by positivity)
        have h3 := mul_le_mul hS_diff hJ_diff1 (norm_nonneg _) (by positivity)
        linarith
      _ = C_tail / (Q : ℝ) := by dsimp only [C_tail]; ring
  have htail_quarter : C_tail / (Q : ℝ) ≤ c_S * c_J / 4 := by
    have hQ_ge : 4 * C_tail / (c_S * c_J) ≤ (Q : ℝ) := by
      have h1 : (Nat.ceil (4 * C_tail / (c_S * c_J)) : ℝ) ≤ (Q : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) hQ
      exact le_trans (Nat.le_ceil _) h1
    rw [div_le_iff₀ hQ_pos]
    have hmul := mul_le_mul_of_nonneg_left hQ_ge (show 0 ≤ c_S * c_J / 4 by positivity)
    have hsimp : c_S * c_J / 4 * (4 * C_tail / (c_S * c_J)) = C_tail := by
      field_simp [hc_S_pos.ne', hc_J_pos.ne']
    linarith
  have herr_quarter : C_err * (P : ℝ) ^ ((3 * k : ℝ) - 1 / 2) ≤ (c_S * c_J / 4) * (P : ℝ) ^ (3 * k) := by
    have hP_ge : (4 * C_err / (c_S * c_J)) ^ 2 ≤ (P : ℝ) := by
      have h1 : (Nat.ceil ((4 * C_err / (c_S * c_J)) ^ 2) : ℝ) ≤ (P : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) hP
      exact le_trans (Nat.le_ceil _) h1
    have hsqrt : 4 * C_err / (c_S * c_J) ≤ (P : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hP_ge (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
      simpa using h1
    have hpow_split : (P : ℝ) ^ ((3 * k : ℝ) - 1 / 2) =
        (P : ℝ) ^ (3 * k) / (P : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_sub hP_pos, show (3 * k : ℝ) = ((3 * k : ℕ) : ℝ) by push_cast; rfl,
        Real.rpow_natCast]
    rw [hpow_split]
    have hC_le : C_err / (P : ℝ) ^ (1 / 2 : ℝ) ≤ c_S * c_J / 4 := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hP_pos _)]
      have hmul := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ c_S * c_J / 4 by positivity)
      have hsimp : c_S * c_J / 4 * (4 * C_err / (c_S * c_J)) = C_err := by
        field_simp [hc_S_pos.ne', hc_J_pos.ne']
      linarith
    calc
      C_err * ((P : ℝ) ^ (3 * k) / (P : ℝ) ^ (1 / 2 : ℝ))
          = (C_err / (P : ℝ) ^ (1 / 2 : ℝ)) * (P : ℝ) ^ (3 * k) := by ring
      _ ≤ (c_S * c_J / 4) * (P : ℝ) ^ (3 * k) :=
        mul_le_mul_of_nonneg_right hC_le (by positivity)
  -- Main term real part ≥ c_S * c_J * P^(3k)
  have hmain_re : c_S * c_J * (P : ℝ) ^ (3 * k) ≤ (S * ((P : ℂ) ^ (3 * k) * J)).re := by
    have hSJ : S * ((P : ℂ) ^ (3 * k) * J) = (((P : ℝ) ^ (3 * k) : ℝ) : ℂ) * (S * J) := by
      push_cast; ring
    rw [hSJ, Complex.re_ofReal_mul, Complex.mul_re, (hS_pos M).2, (hJ_pos ξ hξ_mem).2,
      mul_zero, sub_zero]
    have hmul : c_S * c_J ≤ S.re * J.re :=
      mul_le_mul (hS_pos M).1 (hJ_pos ξ hξ_mem).1 hc_J_pos.le (le_trans hc_S_pos.le (hS_pos M).1)
    linarith [mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ (P : ℝ) ^ (3 * k) by positivity)]
  -- Combine main term, product tail, and approximation error
  set I_maj : ℂ := ∫ α in majorArcs k P Q, weylSum k P α ^ (4 * k) * eAdd (-α * (M : ℝ))
  have herr_M : ‖I_maj - S_Q * ((P : ℂ) ^ (3 * k) * J_Q)‖ ≤ C_err * (P : ℝ) ^ ((3 * k : ℝ) - 1 / 2) :=
    herr P Q M hP1 hQ1 hQ_le hQ3
  have htot_diff : ‖I_maj - S * ((P : ℂ) ^ (3 * k) * J)‖ ≤ (c_S * c_J / 2) * (P : ℝ) ^ (3 * k) := by
    have hrew : I_maj - S * ((P : ℂ) ^ (3 * k) * J) =
        (I_maj - S_Q * ((P : ℂ) ^ (3 * k) * J_Q)) + ((P : ℂ) ^ (3 * k) * (S_Q * J_Q - S * J)) := by ring
    rw [hrew]
    have h2 : ‖(P : ℂ) ^ (3 * k) * (S_Q * J_Q - S * J)‖ ≤ (c_S * c_J / 4) * (P : ℝ) ^ (3 * k) := by
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      have := mul_le_mul_of_nonneg_left (le_trans hprod_tail htail_quarter)
        (show (0 : ℝ) ≤ (P : ℝ) ^ (3 * k) by positivity)
      linarith
    calc
      ‖_ + _‖ ≤ ‖I_maj - S_Q * ((P : ℂ) ^ (3 * k) * J_Q)‖ + ‖(P : ℂ) ^ (3 * k) * (S_Q * J_Q - S * J)‖ :=
        norm_add_le _ _
      _ ≤ (c_S * c_J / 4) * (P : ℝ) ^ (3 * k) + (c_S * c_J / 4) * (P : ℝ) ^ (3 * k) := by linarith
      _ = (c_S * c_J / 2) * (P : ℝ) ^ (3 * k) := by ring
  have hre_diff : (S * ((P : ℂ) ^ (3 * k) * J)).re - I_maj.re ≤ ‖I_maj - S * ((P : ℂ) ^ (3 * k) * J)‖ := by
    have h1 : (S * ((P : ℂ) ^ (3 * k) * J)).re - I_maj.re = (S * ((P : ℂ) ^ (3 * k) * J) - I_maj).re := by
      rw [Complex.sub_re]
    rw [h1, norm_sub_rev]
    exact Complex.re_le_norm _
  dsimp only [c]
  linarith

/-- Convolution-swapped major-arc lower bound with `l` smooth variables:
if every tuple `y ∈ (smoothSet P₁ R)^l` leaves a residual `M = N - ∑ y_j^k ∈ [P^k, 3 * P^k]`, then
`(∫ α in majorArcs k P Q, f(α)^(4k) * g(α)^l * e(-α N)).re ≥ c(k) * |A(P₁, R)|^l * P^(3k)`. -/
theorem exists_majorArc_smooth_lower_bound {k : ℕ} (hk : 2 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∃ Q₀ P₀ : ℕ, 1 ≤ Q₀ ∧ 1 ≤ P₀ ∧
      ∀ (P Q l P₁ R N : ℕ), P₀ ≤ P → Q₀ ≤ Q →
        (Q : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ) → 2 * (Q : ℝ) ^ 3 < (P : ℝ) ^ k →
        (∀ y : Fin l → ℕ, (∀ i, y i ∈ smoothSet P₁ R) →
          ∑ i, (y i) ^ k ≤ N ∧
          (P : ℝ) ^ k ≤ ((N - ∑ i, (y i) ^ k : ℕ) : ℝ) ∧
          ((N - ∑ i, (y i) ^ k : ℕ) : ℝ) ≤ 3 * (P : ℝ) ^ k) →
        c * ((smoothSet P₁ R).card : ℝ) ^ l * (P : ℝ) ^ (3 * k) ≤
          (∫ α in majorArcs k P Q,
            weylSum k P α ^ (4 * k) * smoothWeylSum k P₁ R α ^ l * eAdd (-α * (N : ℝ))).re := by
  obtain ⟨c, hc_pos, Q₀, P₀, hQ₀, hP₀, hsingle⟩ := exists_majorArc_single_lower_bound hk
  refine ⟨c, hc_pos, Q₀, P₀, hQ₀, hP₀, fun P Q l P₁ R N hP hQ hQ_le hQ3 hres => ?_⟩
  set S_l : Finset (Fin l → ℕ) := Fintype.piFinset (fun _ : Fin l => smoothSet P₁ R)
  have hS_l_card : (S_l.card : ℝ) = ((smoothSet P₁ R).card : ℝ) ^ l := by
    dsimp only [S_l]
    rw [Fintype.card_piFinset_const, Nat.cast_pow]
  have hexpand : ∀ α : ℝ,
      weylSum k P α ^ (4 * k) * smoothWeylSum k P₁ R α ^ l * eAdd (-α * (N : ℝ)) =
        ∑ y ∈ S_l,
          weylSum k P α ^ (4 * k) * eAdd (-α * ((N - ∑ i, (y i) ^ k : ℕ) : ℝ)) := by
    intro α
    have hg : smoothWeylSum k P₁ R α ^ l =
        ∑ y ∈ S_l, eAdd (α * ∑ i : Fin l, ((y i) ^ k : ℝ)) := by
      unfold smoothWeylSum
      have hprod_eq : (∑ x ∈ smoothSet P₁ R, eAdd (α * ((x ^ k : ℕ) : ℝ))) ^ l =
          ∏ _i : Fin l, (∑ x ∈ smoothSet P₁ R, eAdd (α * ((x ^ k : ℕ) : ℝ))) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod_eq, Finset.prod_sum]
      have hpi : (Finset.univ : Finset (Fin l)).pi (fun _ => smoothSet P₁ R) =
          S_l.map ⟨fun y i _ => y i, fun y₁ y₂ h => funext (fun i => congrFun (congrFun h i) (Finset.mem_univ i))⟩ := by
        ext f
        simp only [Finset.mem_pi, Finset.mem_map, S_l, Fintype.mem_piFinset]
        constructor
        · intro hf
          exact ⟨fun i => f i (Finset.mem_univ i), fun i => hf i (Finset.mem_univ i), rfl⟩
        · rintro ⟨y, hy, rfl⟩ i _
          exact hy i
      rw [hpi, Finset.sum_map]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      have he : (∏ i : Fin l, eAdd (α * (((y i) ^ k : ℕ) : ℝ))) =
          eAdd (∑ i : Fin l, α * (((y i) ^ k : ℕ) : ℝ)) := by
        clear * -
        induction (Finset.univ : Finset (Fin l)) using Finset.cons_induction with
        | empty => simp [eAdd_zero]
        | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, eAdd_add]
      change (∏ x ∈ Finset.univ.attach, eAdd (α * (((y x.1) ^ k : ℕ) : ℝ))) = _
      rw [Finset.prod_attach Finset.univ (fun i => eAdd (α * (((y i) ^ k : ℕ) : ℝ))), he,
        ← Finset.mul_sum]
      congr 2; push_cast; rfl
    rw [hg, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun y hy => ?_)
    have hy_mem : ∀ i, y i ∈ smoothSet P₁ R := (Fintype.mem_piFinset.mp hy)
    have hleN : ∑ i : Fin l, (y i) ^ k ≤ N := (hres y hy_mem).1
    rw [mul_assoc, ← eAdd_add]
    congr 2
    rw [Nat.cast_sub hleN, Nat.cast_sum]
    push_cast; ring
  simp_rw [hexpand]
  have hint_each : ∀ y ∈ S_l,
      IntegrableOn (fun α : ℝ => weylSum k P α ^ (4 * k) * eAdd (-α * ((N - ∑ i, (y i) ^ k : ℕ) : ℝ)))
        (majorArcs k P Q) := by
    intro y _
    have hcont : Continuous (fun α : ℝ =>
        weylSum k P α ^ (4 * k) * eAdd (-α * ((N - ∑ i, (y i) ^ k : ℕ) : ℝ))) := by
      have h2 : Continuous (fun α : ℝ => eAdd (-α * ((N - ∑ i, (y i) ^ k : ℕ) : ℝ))) := by
        have : (fun α : ℝ => eAdd (-α * ((N - ∑ i, (y i) ^ k : ℕ) : ℝ))) =
            fun α => eAdd (α * (-((N - ∑ i, (y i) ^ k : ℕ) : ℝ))) :=
          funext (fun α => by congr 1; ring)
        rw [this]
        exact continuous_eAdd_mul _
      exact ((continuous_weylSum k P).pow (4 * k)).mul h2
    unfold majorArcs
    exact integrableOn_finset_biUnion_aux _ _ (fun q _ =>
      integrableOn_finset_biUnion_aux _ _ (fun a _ => hcont.continuousOn.integrableOn_Icc))
  have hsum_int :
      (∫ α in majorArcs k P Q,
          ∑ y ∈ S_l, weylSum k P α ^ (4 * k) * eAdd (-α * ((N - ∑ i, (y i) ^ k : ℕ) : ℝ))) =
        ∑ y ∈ S_l, ∫ α in majorArcs k P Q,
          weylSum k P α ^ (4 * k) * eAdd (-α * ((N - ∑ i, (y i) ^ k : ℕ) : ℝ)) := by
    have haux : ∀ (s : Finset (Fin l → ℕ)),
        (∀ y ∈ s, IntegrableOn (fun α : ℝ =>
          weylSum k P α ^ (4 * k) * eAdd (-α * ((N - ∑ i, (y i) ^ k : ℕ) : ℝ))) (majorArcs k P Q)) →
        IntegrableOn (fun α : ℝ => ∑ y ∈ s,
          weylSum k P α ^ (4 * k) * eAdd (-α * ((N - ∑ i, (y i) ^ k : ℕ) : ℝ))) (majorArcs k P Q) ∧
        (∫ α in majorArcs k P Q, ∑ y ∈ s,
          weylSum k P α ^ (4 * k) * eAdd (-α * ((N - ∑ i, (y i) ^ k : ℕ) : ℝ))) =
        ∑ y ∈ s, ∫ α in majorArcs k P Q,
          weylSum k P α ^ (4 * k) * eAdd (-α * ((N - ∑ i, (y i) ^ k : ℕ) : ℝ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; exact ⟨by simp, by simp⟩
      | insert y s hy ih =>
        intro hs
        obtain ⟨hint_s, hsum_s⟩ := ih (fun z hz => hs z (Finset.mem_insert_of_mem hz))
        have hint_y := hs y (Finset.mem_insert_self y s)
        refine ⟨?_, ?_⟩
        · simp_rw [Finset.sum_insert hy]
          exact hint_y.add hint_s
        · simp_rw [Finset.sum_insert hy]
          rw [MeasureTheory.integral_add hint_y hint_s, hsum_s]
    exact (haux S_l hint_each).2
  rw [hsum_int, Complex.re_sum]
  calc
    c * ((smoothSet P₁ R).card : ℝ) ^ l * (P : ℝ) ^ (3 * k)
        = (S_l.card : ℝ) * (c * (P : ℝ) ^ (3 * k)) := by rw [hS_l_card]; ring
    _ = ∑ _y ∈ S_l, (c * (P : ℝ) ^ (3 * k)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ S_l, (∫ α in majorArcs k P Q,
          weylSum k P α ^ (4 * k) * eAdd (-α * ((N - ∑ i, (y i) ^ k : ℕ) : ℝ))).re := by
      refine Finset.sum_le_sum (fun y hy => ?_)
      have hM := hres y (Fintype.mem_piFinset.mp hy)
      exact hsingle P Q (N - ∑ i, (y i) ^ k) hP hQ hQ_le hQ3 hM.2.1 hM.2.2

end Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleAssembly
