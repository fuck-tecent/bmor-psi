import Mathlib
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

namespace Conjectures.Goldbach.AlpogeRouteRatiosPeriodicNumeratorLEnvelopeAux

theorem complete_sum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) :
    ∑ k ∈ Finset.range q, χ (k : ZMod q) = 0 := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    rw [← Fin.sum_univ_eq_sum_range]
    convert χ.sum_eq_zero_of_ne_one hne using 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem partial_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hne : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)‖ ≤ (q : ℝ) + 1 := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hr (m : ℕ) : ‖∑ k ∈ Finset.range m, χ (k : ZMod q)‖ ≤ (q : ℝ) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm : m < q
      · calc
          _ ≤ ∑ k ∈ Finset.range m, ‖χ (k : ZMod q)‖ := norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum fun k _ => χ.norm_le_one _
          _ ≤ (q : ℝ) := by simpa using (Nat.cast_le.mpr hm.le : (m : ℝ) ≤ q)
      · have hmq : m = q + (m - q) := by omega
        conv_lhs => rw [hmq, Finset.sum_range_add, complete_sum χ hne, zero_add]
        simpa only [Nat.cast_add, ZMod.natCast_self, zero_add] using ih (m - q) (by omega)
  have htotal : ∑ k ∈ Finset.range (n+1), χ (k : ZMod q) =
      χ 0 + ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q) := by
    rw [Nat.range_succ_eq_Icc_zero,
      ← Finset.insert_Icc_add_one_left_eq_Icc n.zero_le, Finset.sum_insert (by simp)]
    simp
  have hdiff : (∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)) =
      (∑ k ∈ Finset.range (n+1), χ (k : ZMod q)) - χ 0 := by rw [htotal]; abel
  rw [hdiff]
  exact (norm_sub_le ..).trans (by
    have h1 := hr (n + 1)
    have h2 := χ.norm_le_one (0 : ZMod q)
    linarith)

theorem partial_norm_le_card {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)‖ ≤ (n : ℝ) := by
  calc ‖∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)‖
      ≤ ∑ k ∈ Finset.Icc 1 n, ‖χ (k : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := Finset.sum_le_sum fun k _ => χ.norm_le_one _
    _ = (n : ℝ) := by simp

open MeasureTheory Set in
theorem main {q : ℕ} [NeZero q] (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1)
    (s : ℂ) (h1 : 3 / 8 ≤ s.re) (h2 : s.re ≤ 5 / 8) :
    ‖χ.LFunction s‖ ≤ 6 * (q : ℝ) ^ (1 - s.re) * (1 + |s.im|) := by
  have hσ : 0 < s.re := by linarith
  have hQ : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ0 : (0 : ℝ) < q := by linarith
  have hnorm : ‖s‖ ≤ 5 / 8 + |s.im| := by
    have h := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hσ] at h
    linarith
  rw [GoldbachDensityProgression.nonprincipal_LFunction_eq_partial_integral χ hne s hσ, norm_mul]
  generalize hσdef : s.re = σ at h1 h2 hσ hnorm ⊢
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℝ, g = fun t : ℝ =>
      if t ≤ (q : ℝ) then t ^ (-σ) else ((q : ℝ) + 1) * t ^ (-(σ + 1)) := ⟨_, rfl⟩
  have hgt : ∀ t : ℝ, t ≤ (q : ℝ) → g t = t ^ (-σ) := by
    intro t ht
    rw [hgdef]
    exact if_pos ht
  have hgt' : ∀ t : ℝ, (q : ℝ) < t → g t = ((q : ℝ) + 1) * t ^ (-(σ + 1)) := by
    intro t ht
    rw [hgdef]
    exact if_neg (not_le.mpr ht)
  have he : -(σ + 1) < -1 := by linarith
  have hg1 : IntegrableOn g (Ioc 1 (q : ℝ)) := by
    have hi : IntervalIntegrable (fun t : ℝ => t ^ (-σ)) volume 1 (q : ℝ) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hi
    exact h.congr_fun (fun t (ht : t ∈ Ioc (1 : ℝ) (q : ℝ)) => (hgt t ht.2).symm) measurableSet_Ioc
  have hg2 : IntegrableOn g (Ioi (q : ℝ)) := by
    have h : IntegrableOn (fun t : ℝ => ((q : ℝ) + 1) * t ^ (-(σ + 1))) (Ioi (q : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt he hQ0).const_mul ((q : ℝ) + 1)
    exact h.congr_fun (fun t (ht : t ∈ Ioi (q : ℝ)) => (hgt' t ht).symm) measurableSet_Ioi
  have hunion : Ioc 1 (q : ℝ) ∪ Ioi (q : ℝ) = Ioi 1 :=
    Ioc_union_Ioi_eq_Ioi (by linarith)
  have hg : IntegrableOn g (Ioi 1) := by
    rw [← hunion]
    exact hg1.union hg2
  have hint : ∫ t in Ioi (1 : ℝ), g t =
      ((q : ℝ) ^ (-σ + 1) - 1 ^ (-σ + 1)) / (-σ + 1) +
        ((q : ℝ) + 1) * (-(q : ℝ) ^ (-(σ + 1) + 1) / (-(σ + 1) + 1)) := by
    rw [← hunion, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hg1 hg2]
    congr 1
    · rw [setIntegral_congr_fun measurableSet_Ioc (fun t (ht : t ∈ Ioc (1 : ℝ) (q : ℝ)) => hgt t ht.2),
        ← intervalIntegral.integral_of_le (by linarith), integral_rpow (Or.inl (by linarith))]
    · rw [setIntegral_congr_fun measurableSet_Ioi (fun t (ht : t ∈ Ioi (q : ℝ)) => hgt' t ht),
        integral_const_mul, integral_Ioi_rpow_of_lt he hQ0]
  have hpt : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi (1 : ℝ))),
      ‖(∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1))‖ ≤ g t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : (0 : ℝ) < t := zero_lt_one.trans ht
    have hre : (-(s + 1)).re = -(σ + 1) := by
      rw [Complex.neg_re, Complex.add_re, Complex.one_re, hσdef]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht', hre]
    have hpow : 0 ≤ t ^ (-(σ + 1)) := Real.rpow_nonneg ht'.le _
    by_cases htq : t ≤ (q : ℝ)
    · rw [hgt t htq]
      have hfl : ((⌊t⌋₊ : ℕ) : ℝ) ≤ t := Nat.floor_le ht'.le
      have hS := partial_norm_le_card χ ⌊t⌋₊
      have hsplit : t ^ (-σ) = t ^ (1 : ℝ) * t ^ (-(σ + 1)) := by
        rw [← Real.rpow_add ht']
        congr 1
        ring
      rw [hsplit, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (hS.trans hfl) hpow
    · rw [hgt' t (not_le.mp htq)]
      exact mul_le_mul_of_nonneg_right (partial_norm χ hne _) hpow
  have hI := norm_integral_le_of_norm_le hg hpt
  rw [hint] at hI
  have hP : (q : ℝ) ^ (-σ + 1) = (q : ℝ) ^ (1 - σ) := by
    congr 1
    ring
  have hR : (q : ℝ) ^ (-(σ + 1) + 1) = (q : ℝ) ^ (-σ) := by
    congr 1
    ring
  have hRP : (q : ℝ) ^ (-σ) * (q : ℝ) = (q : ℝ) ^ (1 - σ) := by
    rw [← hP, Real.rpow_add_one hQ0.ne']
  rw [hP, hR, Real.one_rpow] at hI
  have hRpos : 0 < (q : ℝ) ^ (-σ) := Real.rpow_pos_of_pos hQ0 _
  have hPpos : 0 < (q : ℝ) ^ (1 - σ) := Real.rpow_pos_of_pos hQ0 _
  generalize (q : ℝ) ^ (1 - σ) = P at hI hRP hPpos ⊢
  generalize (q : ℝ) ^ (-σ) = R at hI hRP hRpos
  have h3R : 3 * R ≤ P := by nlinarith
  have hI1 : (P - 1) / (-σ + 1) ≤ P / (1 - σ) := by
    rw [show (-σ + 1) = 1 - σ by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hI2 : ((q : ℝ) + 1) * (-R / (-(σ + 1) + 1)) ≤ (4 / 3) * P / σ := by
    have e : ((q : ℝ) + 1) * (-R / (-(σ + 1) + 1)) = (((q : ℝ) + 1) * R) / σ := by
      rw [show (-(σ + 1) + 1) = -σ by ring, neg_div_neg_eq, mul_div_assoc]
    rw [e]
    exact div_le_div_of_nonneg_right (by nlinarith) hσ.le
  have hsum : P / (1 - σ) + (4 / 3) * P / σ ≤ (11 / 2) * P := by
    have h1σ : 0 < 1 - σ := by linarith
    rw [div_add_div _ _ h1σ.ne' hσ.ne', div_le_iff₀ (mul_pos h1σ hσ)]
    nlinarith [mul_nonneg hPpos.le (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)),
      mul_nonneg hPpos.le (sub_nonneg.mpr h1)]
  have hfinal : ‖∫ t in Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1))‖ ≤ (11 / 2) * P := by
    linarith
  have habs : 0 ≤ |s.im| := abs_nonneg _
  calc ‖s‖ * ‖∫ t in Ioi (1 : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1))‖
      ≤ (5 / 8 + |s.im|) * ((11 / 2) * P) :=
        mul_le_mul hnorm hfinal (norm_nonneg _) (by linarith)
    _ ≤ 6 * P * (1 + |s.im|) := by nlinarith [mul_nonneg hPpos.le habs]

end Conjectures.Goldbach.AlpogeRouteRatiosPeriodicNumeratorLEnvelopeAux


theorem Conjectures.Goldbach.AlpogeRouteRatiosPeriodicNumeratorLEnvelope : (∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ s : ℂ, 3/8 ≤ s.re → s.re ≤ 5/8 →
        ‖χ.LFunction s‖ ≤ 6*(q : ℝ)^(1-s.re)*(1+|s.im|)) := by
  intro q _ hq χ hχ s h1 h2
  have hne : χ ≠ 1 := by
    intro h
    rw [h, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hχ
    omega
  exact Conjectures.Goldbach.AlpogeRouteRatiosPeriodicNumeratorLEnvelopeAux.main hq χ hne s h1 h2
