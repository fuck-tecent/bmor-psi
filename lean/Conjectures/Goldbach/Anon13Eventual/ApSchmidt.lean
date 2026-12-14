import Conjectures.Goldbach.Anon13Eventual.ApDefs
import Conjectures.Goldbach.Anon13Eventual.ApSchmidtHeight
import Conjectures.Goldbach.Anon13Eventual.ApZero
import Conjectures.Goldbach.Anon13Eventual.ApSchmidtUnit
import Conjectures.Goldbach.Anon13Eventual.ApSchmidtAvoid
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.SubspaceTheorem

/- A lower bound on nondegenerate power sums from Schmidt's subspace theorem. -/

noncomputable section
namespace AP
open Filter Finset NumberField Height Module
open scoped Topology

namespace Schmidt

variable {ι K : Type} [Fintype ι] [Field K]

open scoped Classical in
private def forms (w : InfinitePlace K) (j : ι) (v : AbsoluteValue K ℝ) (i : ι) :
    Dual K (ι → K) :=
  if v = w.1 ∧ i = j then ∑ k, LinearMap.proj k else LinearMap.proj i

private theorem forms_independent (w : InfinitePlace K) (j : ι) (v : AbsoluteValue K ℝ) :
    LinearIndependent K (forms w j v) := by
  classical
  by_cases hv : v = w.1
  · refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
    have hgj : g j = 0 := by
      have h := congrArg (fun l : Dual K (ι → K) => l (Pi.single j 1)) hg
      have hs (i : ι) : forms w j v i (Pi.single j 1) = if i = j then 1 else 0 := by
        by_cases hi : i = j <;> simp [forms, hv, hi, LinearMap.sum_apply, Pi.single_apply]
      simpa [LinearMap.sum_apply, hs] using h
    have hproj : (∑ i, g i • (LinearMap.proj i : Dual K (ι → K))) = 0 := by
      refine Eq.trans ?_ hg
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i = j
      · simp [hi, hgj]
      · simp [forms, hi]
    exact Fintype.linearIndependent_iff.mp (NumberField.linearIndependent_proj (K := K) (ι := ι)) g hproj
  · have h : forms w j v = (fun i => LinearMap.proj i) := by
      funext i
      simp [forms, hv]
    rw [h]
    exact NumberField.linearIndependent_proj

private theorem replace_factor {α : Type} [Fintype α] (j : α) (f g : α → ℝ)
    (q : ℝ) (hj : f j = q * g j) (h : ∀ i, i ≠ j → f i = g i) :
    (∏ i, f i) = q * ∏ i, g i := by
  classical
  rw [← mul_prod_erase univ f (mem_univ j), ← mul_prod_erase univ g (mem_univ j), hj,
    mul_assoc, prod_congr rfl (fun i hi => h i (mem_erase.mp hi).1)]

variable [NumberField K]

private theorem forms_product (w : InfinitePlace K) (j : ι)
    (S : Finset (FinitePlace K)) (x : ι → K) (hj : x j ≠ 0) :
    approxProd univ S (fun v => v) (forms w j) x =
      (w (∑ i, x i) / w (x j)) ^ w.mult *
        approxProd univ S (fun v => v) (fun _ i => LinearMap.proj i) x := by
  classical
  unfold approxProd
  rw [← mul_assoc]
  congr 1
  · refine replace_factor w _ _ _ ?_ ?_
    · rw [← mul_pow]
      apply congrArg (fun y : ℝ => y ^ w.mult)
      refine replace_factor j _ _ _ ?_ ?_
      · change w (forms w j w.1 j x) / _ = _ * (w (x j) / _)
        have hs : forms w j w.1 j x = ∑ i, x i := by simp [forms, LinearMap.sum_apply]
        rw [hs, ← mul_div_assoc, div_mul_cancel₀ _ (InfinitePlace.pos_iff.mpr hj).ne']
      · intro i hi
        simp [forms, hi]
    · intro v hv
      have hne : v.1 ≠ w.1 := fun h => hv (Subtype.ext h)
      simp [forms, hne]
  · refine prod_congr rfl fun v _ => ?_
    simp [forms, (w.val_ne_finitePlace_val v).symm]

private theorem choose_exponent {C A r : ℝ} (hC : 1 < C) (hA : 0 < A)
    (hr : 0 < r) (hr1 : r < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ H : ℝ, 1 ≤ H → H ≤ C ^ (n+1) →
      r ^ n / A ≤ H ^ (-ε) := by
  have hC' : 0 < C := lt_trans zero_lt_one hC
  have hc : ContinuousAt (fun t : ℝ => r * C ^ t) 0 :=
    continuousAt_const.mul (Real.continuousAt_const_rpow hC'.ne')
  have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), r * C ^ t < 1 :=
    (hc.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hr1)))
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨ε, he, hsmall⟩ := (hpos.and hlt).exists
  have hCε : 0 < C ^ ε := Real.rpow_pos_of_pos hC' ε
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (mul_pos hr hCε).le hsmall
  refine ⟨ε, he, ?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds (div_pos hA hCε))] with n hn
  intro H hH hHC
  have hH' := lt_of_lt_of_le zero_lt_one hH
  rw [Real.rpow_neg hH'.le, ← one_div, div_le_div_iff₀ hA (Real.rpow_pos_of_pos hH' _), one_mul]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hH'.le hHC he.le)
    (pow_nonneg hr.le n)).trans ?_
  rw [← Real.rpow_natCast_mul hC'.le, mul_comm ((↑(n+1) : ℝ)) ε,
    Real.rpow_mul_natCast hC'.le, pow_succ, ← mul_assoc, ← mul_pow]
  exact ((lt_div_iff₀ hCε).mp hn).le

private theorem small_ratio {H A r t ε : ℝ} {n m k : ℕ}
    (hA : 0 < A) (hH : 1 ≤ H) (he : 0 < ε) (hm : 0 < m)
    (h : r ^ n / A ≤ H ^ (-ε)) (ht : 0 ≤ t) (ht' : t < r ^ n) :
    (t / A) ^ m * (1 / H ^ k) ≤ H ^ (-(k : ℝ) - ε) := by
  have hH' := lt_of_lt_of_le zero_lt_one hH
  have htr := (div_le_div_of_nonneg_right ht'.le hA.le).trans h
  have hpow := pow_le_of_le_one (div_nonneg ht hA.le)
    (htr.trans (Real.rpow_le_one_of_one_le_of_nonpos hH (neg_nonpos.mpr he.le))) hm.ne'
  rw [sub_eq_add_neg, add_comm, Real.rpow_add hH', Real.rpow_neg hH'.le (k : ℝ),
    Real.rpow_natCast, one_div]
  exact mul_le_mul_of_nonneg_right (hpow.trans htr) (by positivity)

private theorem number_field [Nontrivial ι] (σ : K →+* ℂ) (a z : ι → K)
    (ha : ∀ i, a i ≠ 0) (hs : Sep (fun i => σ (z i)))
    (hz : ∀ i, IsAlgebraic ℚ (σ (z i))) (hu : ∀ i, ‖σ (z i)‖ = 1)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    ∀ᶠ n : ℕ in atTop, r ^ n ≤ ‖σ (∑ i, a i * z i ^ n)‖ := by
  classical
  let w := InfinitePlace.mk σ
  obtain ⟨j⟩ := (inferInstance : Nonempty ι)
  have hA : 0 < w (a j) := InfinitePlace.pos_iff.mpr (ha j)
  have hz0 (i : ι) : z i ≠ 0 := (map_ne_zero σ).mp (hs.1 i)
  obtain ⟨S, hS⟩ := schmidt_unit a z ha hz0
  obtain ⟨C, hC, hHC⟩ := schmidt_height a z
  obtain ⟨ε, he, hab⟩ := choose_exponent hC hA hr hr1
  obtain ⟨T, hT, hsub⟩ := NumberField.exists_finset_submodule_of_approxProd_le
    univ S (forms w j) (fun v _ => forms_independent w j v.1)
      (fun v _ => forms_independent w j v.1) he
  filter_upwards [hab, schmidt_avoid nonzero_tail σ a z ha hs hz T hT] with n hbound hn
  let x (i : ι) := a i * z i ^ n
  have hxj : x j ≠ 0 := mul_ne_zero (ha j) (pow_ne_zero _ (hz0 j))
  have hx : x ≠ 0 := fun h => hxj (congrFun h j)
  have hwj : w (x j) = w (a j) := by
    change ‖σ (a j * z j ^ n)‖ = ‖σ (a j)‖
    rw [map_mul, map_pow, norm_mul, norm_pow, hu, one_pow, mul_one]
  by_contra! hsmall
  have hfit : approxProd univ S (fun v => v) (forms w j) x ≤
      mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) := by
    rw [forms_product w j S x hxj, hwj, show approxProd univ S (fun v => v)
      (fun _ i => LinearMap.proj i) x = 1 / mulHeight x ^ Fintype.card ι from hS n]
    exact small_ratio hA (one_le_mulHeight x) he InfinitePlace.mult_pos
      (hbound _ (one_le_mulHeight x) (hHC n)) (w.1.nonneg _) hsmall
  obtain ⟨W, hW, hxW⟩ := hsub x hx hfit
  exact hn W hW hxW

end Schmidt

/-- A nondegenerate power sum with algebraic coefficients and algebraic bases on
the unit circle eventually dominates every positive geometric decay. -/
theorem schmidt {ι : Type} [Fintype ι] [Nonempty ι] (a z : ι → ℂ)
    (hs : Sep z) (ha : ∀ i, a i ≠ 0) (haa : ∀ i, IsAlgebraic ℚ (a i))
    (hz : ∀ i, IsAlgebraic ℚ (z i)) (hu : ∀ i, ‖z i‖ = 1)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    ∀ᶠ n : ℕ in atTop, r ^ n ≤ ‖powerSum a z n‖ := by
  classical
  rcases subsingleton_or_nontrivial ι with h | h
  · obtain ⟨j⟩ := (inferInstance : Nonempty ι)
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1
    filter_upwards [hlim.eventually (gt_mem_nhds (norm_pos_iff.mpr (ha j)))] with n hn
    have he : (univ : Finset ι) = {j} := by
      ext i
      exact ⟨fun _ => mem_singleton.mpr (h.elim i j), fun _ => mem_univ _⟩
    rw [powerSum, he, sum_singleton, norm_mul, norm_pow, hu, one_pow, mul_one]
    exact hn.le
  · let S := Set.range a ∪ Set.range z
    let K := IntermediateField.adjoin ℚ S
    have hS : S.Finite := (Set.finite_range a).union (Set.finite_range z)
    let : Finite S := hS
    have hi : ∀ x ∈ S, IsIntegral ℚ x := by
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact (haa i).isIntegral
      · exact (hz i).isIntegral
    let : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hi
    let : NumberField K := NumberField.mk
    let σ : K →+* ℂ := K.subtype
    let a' : ι → K := fun i => ⟨a i, IntermediateField.subset_adjoin ℚ S
      (Or.inl (Set.mem_range_self i))⟩
    let z' : ι → K := fun i => ⟨z i, IntermediateField.subset_adjoin ℚ S
      (Or.inr (Set.mem_range_self i))⟩
    have ha' (i : ι) : a' i ≠ 0 := (map_ne_zero σ).mp (ha i)
    filter_upwards [Schmidt.number_field σ a' z' ha' hs hz hu r hr hr1] with n hn
    simp only [map_sum, map_mul, map_pow] at hn
    exact hn

end AP
