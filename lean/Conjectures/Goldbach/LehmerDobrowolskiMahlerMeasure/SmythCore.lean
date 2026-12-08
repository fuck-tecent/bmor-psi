import Mathlib
import Conjectures.Goldbach.LehmerDobrowolskiMahlerMeasure.JensenKronecker

namespace LehmerDobrowolski

open MeasureTheory

lemma reverse_coeff_eq {R : Type*} [CommRing R] (P : Polynomial R) {k : ℕ}
    (hk : k ≤ P.natDegree) : P.reverse.coeff k = P.coeff (P.natDegree - k) := by
  rw [Polynomial.coeff_reverse, Polynomial.revAt_le hk]

lemma natDegree_reverse_le {R : Type*} [Semiring R] (P : Polynomial R) :
    P.reverse.natDegree ≤ P.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [Polynomial.coeff_reverse, Polynomial.revAt_eq_self_of_lt hn]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt hn

lemma reverse_natDegree_eq {R : Type*} [CommRing R] [IsDomain R] (P : Polynomial R)
    (hP0 : P.eval 0 ≠ 0) : P.reverse.natDegree = P.natDegree := by
  have h0 : P.coeff 0 ≠ 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  refine le_antisymm (natDegree_reverse_le P) ?_
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [reverse_coeff_eq P le_rfl, Nat.sub_self]
  exact h0

lemma reverse_ne_zero {R : Type*} [CommRing R] [IsDomain R] (P : Polynomial R)
    (hP0 : P.eval 0 ≠ 0) : P.reverse ≠ 0 := by
  intro h
  have h0 : P.coeff 0 ≠ 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  have hc := congrArg (fun q : Polynomial R => q.coeff P.natDegree) h
  rw [reverse_coeff_eq P le_rfl, Nat.sub_self, Polynomial.coeff_zero] at hc
  exact h0 hc

lemma reverse_leadingCoeff {R : Type*} [CommRing R] [IsDomain R] (P : Polynomial R)
    (hP0 : P.eval 0 ≠ 0) : P.reverse.leadingCoeff = P.coeff 0 := by
  rw [Polynomial.leadingCoeff, reverse_natDegree_eq P hP0, reverse_coeff_eq P le_rfl, Nat.sub_self]

lemma reverse_eval_zero {R : Type*} [CommRing R] (P : Polynomial R) :
    P.reverse.eval 0 = P.leadingCoeff := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, reverse_coeff_eq P (Nat.zero_le _), Nat.sub_zero,
    Polynomial.leadingCoeff]

lemma eval_reverse_eq (P : Polynomial ℂ) (z : ℂ) (hz : z ≠ 0) :
    P.reverse.eval z = z ^ P.natDegree * P.eval z⁻¹ := by
  rw [Polynomial.eval_eq_sum_range' (n := P.natDegree + 1) (Nat.lt_succ_of_le (natDegree_reverse_le P)),
      Polynomial.eval_eq_sum_range' (n := P.natDegree + 1) (Nat.lt_succ_self P.natDegree),
      Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun k => z ^ P.natDegree * (P.coeff k * z⁻¹ ^ k)) (P.natDegree + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : P.natDegree + 1 - 1 - k = P.natDegree - k := by omega
  rw [hsub, reverse_coeff_eq P hk']
  have hpow : z ^ P.natDegree * (z⁻¹ ^ (P.natDegree - k)) = z ^ k := by
    rw [inv_pow]
    have hsplit : z ^ P.natDegree = z ^ k * z ^ (P.natDegree - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk']
    rw [hsplit, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz), mul_one]
  calc P.coeff (P.natDegree - k) * z ^ k
      = P.coeff (P.natDegree - k) * (z ^ P.natDegree * z⁻¹ ^ (P.natDegree - k)) := by rw [hpow]
    _ = z ^ P.natDegree * (P.coeff (P.natDegree - k) * z⁻¹ ^ (P.natDegree - k)) := by ring

lemma reverse_map_eq (P : Polynomial ℤ) :
    P.reverse.map (Int.castRingHom ℂ) = (P.map (Int.castRingHom ℂ)).reverse := by
  have hdeg : (P.map (Int.castRingHom ℂ)).natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  ext k
  rw [Polynomial.coeff_map, Polynomial.coeff_reverse, Polynomial.coeff_reverse, hdeg,
    Polynomial.coeff_map]

lemma mahler_reverse (P : Polynomial ℤ) (hP : P ≠ 0) (hP0 : P.eval 0 ≠ 0) :
    mahler P.reverse = mahler P := by
  have hrev_ne : P.reverse ≠ 0 := reverse_ne_zero P hP0
  have hlog : Real.log (mahler P.reverse) = Real.log (mahler P) := by
    rw [jensen_mahler P.reverse hrev_ne, jensen_mahler P hP]
    have hpt : ∀ θ : ℝ, ‖(P.reverse.map (Int.castRingHom ℂ)).eval (circlePt θ)‖ =
        ‖(P.map (Int.castRingHom ℂ)).eval (circlePt (-θ))‖ := by
      intro θ
      have hne : circlePt θ ≠ 0 := by
        intro h0
        have := norm_circlePt θ
        rw [h0, norm_zero] at this
        norm_num at this
      have hinv : (circlePt θ)⁻¹ = circlePt (-θ) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← circlePt_add]; simp [circlePt]
      rw [reverse_map_eq, eval_reverse_eq _ _ hne, norm_mul, norm_pow, norm_circlePt, one_pow, one_mul, hinv]
    simp_rw [hpt]
    let g : ℝ → ℝ := fun θ => Real.log ‖(P.map (Int.castRingHom ℂ)).eval (circlePt θ)‖
    change ∫ θ in (0 : ℝ)..1, g (-θ) = ∫ θ in (0 : ℝ)..1, g θ
    rw [intervalIntegral.integral_comp_neg g]
    have hper : Function.Periodic g 1 := by
      intro θ; dsimp only [g]; rw [circlePt_periodic θ]
    have hpeq := hper.intervalIntegral_add_eq (-1) 0
    norm_num at hpeq
    exact hpeq
  exact Real.log_injOn_pos (mahler_pos P.reverse hrev_ne) (mahler_pos P hP) hlog

lemma exists_plastic : ∃ θ₀ : ℝ, 1 < θ₀ ∧ θ₀ ^ 3 - θ₀ - 1 = 0 := by
  let f : ℝ → ℝ := fun x => x ^ 3 - x - 1
  have hcont : ContinuousOn f (Set.Icc 1 2) := by
    dsimp only [f]; fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 2) := by
    dsimp only [f]; constructor <;> norm_num
  rcases intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont hmem with ⟨θ₀, hθI, hθ0⟩
  have hgt : 1 < θ₀ := by
    rcases lt_or_eq_of_le hθI.1 with hlt | rfl
    · exact hlt
    · dsimp only [f] at hθ0; norm_num at hθ0
  exact ⟨θ₀, hgt, hθ0⟩

/-! #### Orthogonality and Bessel/Parseval inequality for absolutely convergent series -/

lemma integral_circlePt_int (m : ℤ) :
    ∫ θ in (0 : ℝ)..1, circlePt ((m : ℝ) * θ) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm; simp [circlePt]
  · simp only [hm, ↓reduceIte]
    have hc : (2 * Real.pi * Complex.I * (m : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hm
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => circlePt ((m : ℝ) * x) / (2 * Real.pi * Complex.I * (m : ℂ)))
          (circlePt ((m : ℝ) * θ)) θ := by
      intro θ _
      have harg : (fun x : ℝ => circlePt ((m : ℝ) * x) / (2 * Real.pi * Complex.I * (m : ℂ))) =
          (fun x : ℝ => Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ)) * (x : ℂ)) / (2 * Real.pi * Complex.I * (m : ℂ))) := by
        funext x; unfold circlePt; congr 2; push_cast; ring
      have hval : circlePt ((m : ℝ) * θ) = Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ)) * (θ : ℂ)) := by
        unfold circlePt; congr 1; push_cast; ring
      rw [harg, hval]
      have h1 : HasDerivAt (fun x : ℝ => (2 * Real.pi * Complex.I * (m : ℂ)) * (x : ℂ))
          (2 * Real.pi * Complex.I * (m : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (2 * Real.pi * Complex.I * (m : ℂ))
      have h2 := h1.cexp.div_const (2 * Real.pi * Complex.I * (m : ℂ))
      convert h2 using 1
      field_simp
    have hcont : Continuous (fun θ : ℝ => circlePt ((m : ℝ) * θ)) :=
      continuous_circlePt.comp (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    have h1 : circlePt ((m : ℝ) * 1) = 1 := by
      rw [mul_one]
      have := circlePt_periodic.int_mul m 0
      simpa [circlePt] using this
    have h0 : circlePt ((m : ℝ) * 0) = 1 := by simp [circlePt]
    rw [h1, h0, sub_self]

lemma integral_circlePt_mul_conj (a b : ℕ) :
    ∫ θ in (0 : ℝ)..1, circlePt ((a : ℝ) * θ) * starRingEnd ℂ (circlePt ((b : ℝ) * θ)) =
      if a = b then 1 else 0 := by
  have hfun : (fun θ : ℝ => circlePt ((a : ℝ) * θ) * starRingEnd ℂ (circlePt ((b : ℝ) * θ))) =
      (fun θ : ℝ => circlePt ((((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * θ)) := by
    funext θ
    rw [circlePt_conj, ← circlePt_add]
    congr 1; push_cast; ring
  rw [hfun, integral_circlePt_int ((a : ℤ) - (b : ℤ))]
  have hiff : ((a : ℤ) - (b : ℤ) = 0) ↔ a = b := by omega
  simp [hiff]

lemma integral_finset_sum_complex {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ) (a b : ℝ)
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    ∫ θ in a..b, ∑ i ∈ s, g i θ = ∑ i ∈ s, ∫ θ in a..b, g i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    have hxint := hg x (Finset.mem_insert_self x s)
    have hsint : IntervalIntegrable (fun θ => ∑ i ∈ s, g i θ) volume a b := by
      have h : ∀ i ∈ s, IntervalIntegrable (g i) volume a b :=
        fun i hi => hg i (Finset.mem_insert_of_mem hi)
      clear ih hxint hx hg x
      induction s using Finset.induction_on with
      | empty => simp [intervalIntegrable_const]
      | @insert y t hy iht =>
        simp_rw [Finset.sum_insert hy]
        exact (h y (Finset.mem_insert_self y t)).add
          (iht fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [intervalIntegral.integral_add hxint hsint, ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

lemma integral_tsum_mul_conj_circlePt (a : ℕ → ℂ) (ha : Summable (fun n => ‖a n‖)) (m : ℕ) :
    ∫ θ in (0 : ℝ)..1, (∑' n : ℕ, a n * circlePt ((n : ℝ) * θ)) * starRingEnd ℂ (circlePt ((m : ℝ) * θ)) =
      a m := by
  let f : ℕ → ℝ → ℂ := fun N θ =>
    (∑ n ∈ Finset.range N, a n * circlePt ((n : ℝ) * θ)) * starRingEnd ℂ (circlePt ((m : ℝ) * θ))
  have hlim : ∀ θ : ℝ, Filter.Tendsto (fun N => f N θ) Filter.atTop
      (nhds ((∑' n : ℕ, a n * circlePt ((n : ℝ) * θ)) * starRingEnd ℂ (circlePt ((m : ℝ) * θ)))) := by
    intro θ
    have hs : Summable (fun n : ℕ => a n * circlePt ((n : ℝ) * θ)) := by
      refine Summable.of_norm ?_
      simpa [norm_mul, norm_circlePt] using ha
    exact (hs.hasSum.tendsto_sum_nat).mul_const _
  have hbound : ∀ N θ, ‖f N θ‖ ≤ ∑' n : ℕ, ‖a n‖ := by
    intro N θ
    dsimp only [f]
    rw [norm_mul, Complex.norm_conj, norm_circlePt, mul_one]
    calc ‖∑ n ∈ Finset.range N, a n * circlePt ((n : ℝ) * θ)‖
        ≤ ∑ n ∈ Finset.range N, ‖a n * circlePt ((n : ℝ) * θ)‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.range N, ‖a n‖ := by simp [norm_circlePt]
      _ ≤ ∑' n : ℕ, ‖a n‖ := ha.sum_le_tsum (Finset.range N) (fun n _ => norm_nonneg _)
  have hmeas : ∀ N, AEStronglyMeasurable (f N) (volume.restrict (Set.uIoc 0 1)) := by
    intro N
    refine Continuous.aestronglyMeasurable ?_
    dsimp only [f]
    have hc1 : Continuous (fun θ : ℝ => ∑ n ∈ Finset.range N, a n * circlePt ((n : ℝ) * θ)) := by
      have := continuous_circlePt; fun_prop
    have hc2 : Continuous (fun θ : ℝ => starRingEnd ℂ (circlePt ((m : ℝ) * θ))) :=
      Complex.continuous_conj.comp (continuous_circlePt.comp (continuous_const.mul continuous_id))
    exact hc1.mul hc2
  have htend := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => ∑' n : ℕ, ‖a n‖)
    (Filter.Eventually.of_forall hmeas)
    (Filter.Eventually.of_forall fun N => Filter.Eventually.of_forall fun θ _ => hbound N θ)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ => hlim θ)
  have hval : ∀ N : ℕ, m < N → ∫ θ in (0 : ℝ)..1, f N θ = a m := by
    intro N hN
    have hsplit : (fun θ : ℝ => f N θ) =
        (fun θ : ℝ => ∑ n ∈ Finset.range N, a n * (circlePt ((n : ℝ) * θ) * starRingEnd ℂ (circlePt ((m : ℝ) * θ)))) := by
      funext θ; dsimp only [f]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ => by ring
    rw [hsplit]
    have hint : ∀ n ∈ Finset.range N, IntervalIntegrable
        (fun θ : ℝ => a n * (circlePt ((n : ℝ) * θ) * starRingEnd ℂ (circlePt ((m : ℝ) * θ)))) volume 0 1 := by
      intro n _
      refine Continuous.intervalIntegrable ?_ 0 1
      exact continuous_const.mul ((continuous_circlePt.comp (continuous_const.mul continuous_id)).mul
        (Complex.continuous_conj.comp (continuous_circlePt.comp (continuous_const.mul continuous_id))))
    rw [integral_finset_sum_complex _ _ _ _ hint]
    have hterms : ∀ n ∈ Finset.range N,
        ∫ θ in (0 : ℝ)..1, a n * (circlePt ((n : ℝ) * θ) * starRingEnd ℂ (circlePt ((m : ℝ) * θ))) =
          if n = m then a n else 0 := by
      intro n _
      rw [intervalIntegral.integral_const_mul, integral_circlePt_mul_conj]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterms, Finset.sum_ite_eq']
    simp [Finset.mem_range.mpr hN]
  have hconst : Filter.Tendsto (fun N => ∫ θ in (0 : ℝ)..1, f N θ) Filter.atTop (nhds (a m)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop m] with N hN
    exact (hval N hN).symm
  exact tendsto_nhds_unique htend hconst

lemma continuous_tsum_circlePt (a : ℕ → ℂ) (ha : Summable (fun n => ‖a n‖)) :
    Continuous (fun θ : ℝ => ∑' n : ℕ, a n * circlePt ((n : ℝ) * θ)) := by
  refine continuous_tsum (fun n => continuous_const.mul (continuous_circlePt.comp (continuous_const.mul continuous_id)))
    ha (fun n θ => by rw [norm_mul, norm_circlePt, mul_one])

lemma parseval_poly_le (u : ℕ → ℝ) (hu : Summable (fun n => |u n|))
    (hbound : ∀ θ : ℝ, ‖∑' n : ℕ, (u n : ℂ) * circlePt ((n : ℝ) * θ)‖ ≤ 1)
    (S F : Finset ℕ) (q : ℕ → ℝ) :
    ∑ m ∈ F, (∑ r ∈ S, if r ≤ m then u (m - r) * q r else 0) ^ 2 ≤ ∑ r ∈ S, (q r) ^ 2 := by
  let v : ℕ → ℝ := fun m => ∑ r ∈ S, if r ≤ m then u (m - r) * q r else 0
  let U : ℝ → ℂ := fun θ => ∑' n : ℕ, (u n : ℂ) * circlePt ((n : ℝ) * θ)
  let Q : ℝ → ℂ := fun θ => ∑ r ∈ S, (q r : ℂ) * circlePt ((r : ℝ) * θ)
  let V : ℝ → ℂ := fun θ => U θ * Q θ
  let PF : ℝ → ℂ := fun θ => ∑ m ∈ F, (v m : ℂ) * circlePt ((m : ℝ) * θ)
  have huC : Summable (fun n => ‖(u n : ℂ)‖) := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hu
  have hv_sum : Summable (fun m => ‖(v m : ℂ)‖) := by
    have hterm : ∀ r ∈ S, Summable (fun m : ℕ => ‖if r ≤ m then ((u (m - r) * q r : ℝ) : ℂ) else 0‖) := by
      intro r _
      have hshift : Summable (fun m : ℕ => |u m| * |q r|) := hu.mul_right |q r|
      rw [← summable_nat_add_iff r]
      refine hshift.congr fun m => ?_
      have hle : r ≤ m + r := Nat.le_add_left r m
      simp [hle, Nat.add_sub_cancel, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have htot := summable_sum hterm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) htot
    dsimp only [v]
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc |∑ r ∈ S, if r ≤ m then u (m - r) * q r else 0|
        ≤ ∑ r ∈ S, |if r ≤ m then u (m - r) * q r else 0| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r ∈ S, ‖if r ≤ m then ((u (m - r) * q r : ℝ) : ℂ) else 0‖ := by
          refine Finset.sum_congr rfl fun r _ => ?_
          split_ifs <;> simp [Complex.norm_real, Real.norm_eq_abs]
  have hV_tsum : ∀ θ : ℝ, V θ = ∑' m : ℕ, (v m : ℂ) * circlePt ((m : ℝ) * θ) := by
    intro θ
    dsimp only [V, U, Q]
    rw [Finset.mul_sum]
    have hhs : ∀ r ∈ S, HasSum (fun m : ℕ => (if r ≤ m then ((u (m - r) * q r : ℝ) : ℂ) else 0) * circlePt ((m : ℝ) * θ))
        ((∑' n : ℕ, (u n : ℂ) * circlePt ((n : ℝ) * θ)) * ((q r : ℂ) * circlePt ((r : ℝ) * θ))) := by
      intro r _
      have hbase : HasSum (fun n : ℕ => (u n : ℂ) * circlePt ((n : ℝ) * θ))
          (∑' n : ℕ, (u n : ℂ) * circlePt ((n : ℝ) * θ)) :=
        (Summable.of_norm (by simpa [norm_mul, norm_circlePt] using huC)).hasSum
      have hmul := hbase.mul_right ((q r : ℂ) * circlePt ((r : ℝ) * θ))
      have hshift : HasSum (fun m : ℕ => (if r ≤ m then ((u (m - r) * q r : ℝ) : ℂ) else 0) * circlePt ((m : ℝ) * θ))
          ((∑' n : ℕ, (u n : ℂ) * circlePt ((n : ℝ) * θ)) * ((q r : ℂ) * circlePt ((r : ℝ) * θ))) := by
        rw [← hasSum_nat_add_iff' r]
        have hzero : ∑ i ∈ Finset.range r, (if r ≤ i then ((u (i - r) * q r : ℝ) : ℂ) else 0) * circlePt ((i : ℝ) * θ) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hlt : ¬ r ≤ i := not_le.mpr (Finset.mem_range.mp hi)
          simp [hlt]
        rw [hzero, sub_zero]
        refine hmul.congr_fun fun n => ?_
        have hle : r ≤ n + r := Nat.le_add_left r n
        simp only [hle, ↓reduceIte, Nat.add_sub_cancel, Complex.ofReal_mul]
        have hcadd : circlePt (((n + r : ℕ) : ℝ) * θ) = circlePt ((n : ℝ) * θ) * circlePt ((r : ℝ) * θ) := by
          rw [← circlePt_add]; congr 1; push_cast; ring
        rw [hcadd]; ring
      exact hshift
    have hsum_all := hasSum_sum hhs
    symm
    refine HasSum.tsum_eq ?_
    refine hsum_all.congr_fun fun m => ?_
    dsimp only [v]
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  -- Integrals of ‖Q‖^2, ‖PF‖^2, and V * conj PF
  have hQc : Continuous Q := by dsimp only [Q]; have := continuous_circlePt; fun_prop
  have hPFc : Continuous PF := by dsimp only [PF]; have := continuous_circlePt; fun_prop
  have hVc : Continuous V := (continuous_tsum_circlePt (fun n => (u n : ℂ)) huC).mul hQc
  have hint_Q : ∫ θ in (0 : ℝ)..1, ‖Q θ‖ ^ 2 = ∑ r ∈ S, (q r) ^ 2 := by
    have hQsq : ∀ θ : ℝ, ((‖Q θ‖ ^ 2 : ℝ) : ℂ) =
        ∑ r ∈ S, ∑ s ∈ S, ((q r * q s : ℝ) : ℂ) * (circlePt ((r : ℝ) * θ) * starRingEnd ℂ (circlePt ((s : ℝ) * θ))) := by
      intro θ
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      dsimp only [Q]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring
    have hC : ∫ θ in (0 : ℝ)..1, ((‖Q θ‖ ^ 2 : ℝ) : ℂ) = ((∑ r ∈ S, (q r) ^ 2 : ℝ) : ℂ) := by
      simp_rw [hQsq]
      have hint1 : ∀ r ∈ S, IntervalIntegrable
          (fun θ : ℝ => ∑ s ∈ S, ((q r * q s : ℝ) : ℂ) * (circlePt ((r : ℝ) * θ) * starRingEnd ℂ (circlePt ((s : ℝ) * θ)))) volume 0 1 := by
        intro r _
        refine Continuous.intervalIntegrable ?_ 0 1
        have := continuous_circlePt; fun_prop
      rw [integral_finset_sum_complex _ _ _ _ hint1, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hint2 : ∀ s ∈ S, IntervalIntegrable
          (fun θ : ℝ => ((q r * q s : ℝ) : ℂ) * (circlePt ((r : ℝ) * θ) * starRingEnd ℂ (circlePt ((s : ℝ) * θ)))) volume 0 1 := by
        intro s _
        refine Continuous.intervalIntegrable ?_ 0 1
        have := continuous_circlePt; fun_prop
      rw [integral_finset_sum_complex _ _ _ _ hint2]
      have hinner : ∀ s ∈ S, ∫ θ in (0 : ℝ)..1,
          ((q r * q s : ℝ) : ℂ) * (circlePt ((r : ℝ) * θ) * starRingEnd ℂ (circlePt ((s : ℝ) * θ))) =
          if r = s then ((q r * q s : ℝ) : ℂ) else 0 := by
        intro s _
        rw [intervalIntegral.integral_const_mul, integral_circlePt_mul_conj]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq]
      simp [hr, sq]
    have hre := congrArg Complex.re hC
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm
      ((Complex.continuous_ofReal.comp (hQc.norm.pow 2)).intervalIntegrable (μ := volume) 0 1)
    simpa [Complex.reCLM_apply, ← Complex.ofReal_pow] using hcomm.trans hre
  have hint_PF : ∫ θ in (0 : ℝ)..1, ‖PF θ‖ ^ 2 = ∑ m ∈ F, (v m) ^ 2 := by
    have hPsq : ∀ θ : ℝ, ((‖PF θ‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ F, ∑ n ∈ F, ((v m * v n : ℝ) : ℂ) * (circlePt ((m : ℝ) * θ) * starRingEnd ℂ (circlePt ((n : ℝ) * θ))) := by
      intro θ
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      dsimp only [PF]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring
    have hC : ∫ θ in (0 : ℝ)..1, ((‖PF θ‖ ^ 2 : ℝ) : ℂ) = ((∑ m ∈ F, (v m) ^ 2 : ℝ) : ℂ) := by
      simp_rw [hPsq]
      have hint1 : ∀ m ∈ F, IntervalIntegrable
          (fun θ : ℝ => ∑ n ∈ F, ((v m * v n : ℝ) : ℂ) * (circlePt ((m : ℝ) * θ) * starRingEnd ℂ (circlePt ((n : ℝ) * θ)))) volume 0 1 := by
        intro m _
        refine Continuous.intervalIntegrable ?_ 0 1
        have := continuous_circlePt; fun_prop
      rw [integral_finset_sum_complex _ _ _ _ hint1, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hint2 : ∀ n ∈ F, IntervalIntegrable
          (fun θ : ℝ => ((v m * v n : ℝ) : ℂ) * (circlePt ((m : ℝ) * θ) * starRingEnd ℂ (circlePt ((n : ℝ) * θ)))) volume 0 1 := by
        intro n _
        refine Continuous.intervalIntegrable ?_ 0 1
        have := continuous_circlePt; fun_prop
      rw [integral_finset_sum_complex _ _ _ _ hint2]
      have hinner : ∀ n ∈ F, ∫ θ in (0 : ℝ)..1,
          ((v m * v n : ℝ) : ℂ) * (circlePt ((m : ℝ) * θ) * starRingEnd ℂ (circlePt ((n : ℝ) * θ))) =
          if m = n then ((v m * v n : ℝ) : ℂ) else 0 := by
        intro n _
        rw [intervalIntegral.integral_const_mul, integral_circlePt_mul_conj]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq]
      simp [hm, sq]
    have hre := congrArg Complex.re hC
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm
      ((Complex.continuous_ofReal.comp (hPFc.norm.pow 2)).intervalIntegrable (μ := volume) 0 1)
    simpa [Complex.reCLM_apply, ← Complex.ofReal_pow] using hcomm.trans hre
  have hint_cross : ∫ θ in (0 : ℝ)..1, (V θ * starRingEnd ℂ (PF θ)).re = ∑ m ∈ F, (v m) ^ 2 := by
    have hC : ∫ θ in (0 : ℝ)..1, V θ * starRingEnd ℂ (PF θ) = ((∑ m ∈ F, (v m) ^ 2 : ℝ) : ℂ) := by
      have hexp : (fun θ : ℝ => V θ * starRingEnd ℂ (PF θ)) =
          (fun θ : ℝ => ∑ m ∈ F, (v m : ℂ) * (V θ * starRingEnd ℂ (circlePt ((m : ℝ) * θ)))) := by
        funext θ
        dsimp only [PF]
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_mul, Complex.conj_ofReal]; ring
      rw [hexp]
      have hintm : ∀ m ∈ F, IntervalIntegrable
          (fun θ : ℝ => (v m : ℂ) * (V θ * starRingEnd ℂ (circlePt ((m : ℝ) * θ)))) volume 0 1 := by
        intro m _
        refine Continuous.intervalIntegrable ?_ 0 1
        exact continuous_const.mul (hVc.mul (Complex.continuous_conj.comp
          (continuous_circlePt.comp (continuous_const.mul continuous_id))))
      rw [integral_finset_sum_complex _ _ _ _ hintm, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_const_mul]
      simp_rw [hV_tsum]
      rw [integral_tsum_mul_conj_circlePt (fun n => (v n : ℂ)) hv_sum m]
      push_cast; ring
    have hre := congrArg Complex.re hC
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm
      ((hVc.mul (Complex.continuous_conj.comp hPFc)).intervalIntegrable (μ := volume) 0 1)
    simpa [Complex.reCLM_apply, ← Complex.ofReal_pow] using hcomm.trans hre
  -- Bessel's inequality: 0 ≤ ∫ ‖V - PF‖^2 = ∫ ‖V‖^2 - ∑_{m ∈ F} (v m)^2 ≤ ∫ ‖Q‖^2 - ∑_{m ∈ F} (v m)^2
  have hbessel : 0 ≤ ∫ θ in (0 : ℝ)..1, ‖V θ - PF θ‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun θ _ => sq_nonneg _
  have hnorm_sub : ∀ θ : ℝ, ‖V θ - PF θ‖ ^ 2 =
      ‖V θ‖ ^ 2 - 2 * (V θ * starRingEnd ℂ (PF θ)).re + ‖PF θ‖ ^ 2 := by
    intro θ
    have hex : (V θ - PF θ) * starRingEnd ℂ (V θ - PF θ) =
        V θ * starRingEnd ℂ (V θ) - (V θ * starRingEnd ℂ (PF θ) + PF θ * starRingEnd ℂ (V θ)) +
        PF θ * starRingEnd ℂ (PF θ) := by
      rw [map_sub]; ring
    have hre_sym : (PF θ * starRingEnd ℂ (V θ)).re = (V θ * starRingEnd ℂ (PF θ)).re := by
      have := Complex.conj_re (V θ * starRingEnd ℂ (PF θ))
      rw [map_mul, Complex.conj_conj, mul_comm] at this
      exact this
    have hre_ex := congrArg Complex.re hex
    simp only [Complex.add_re, Complex.sub_re, hre_sym] at hre_ex
    rw [Complex.mul_conj', Complex.mul_conj', Complex.mul_conj',
      ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow] at hre_ex
    simp only [Complex.ofReal_re] at hre_ex
    linarith
  simp_rw [hnorm_sub] at hbessel
  have hiV : IntervalIntegrable (fun θ => ‖V θ‖ ^ 2) volume 0 1 := (hVc.norm.pow 2).intervalIntegrable 0 1
  have hiC : IntervalIntegrable (fun θ => 2 * (V θ * starRingEnd ℂ (PF θ)).re) volume 0 1 :=
    (continuous_const.mul (Complex.continuous_re.comp (hVc.mul (Complex.continuous_conj.comp hPFc)))).intervalIntegrable 0 1
  have hiP : IntervalIntegrable (fun θ => ‖PF θ‖ ^ 2) volume 0 1 := (hPFc.norm.pow 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hiV.sub hiC) hiP, intervalIntegral.integral_sub hiV hiC,
    intervalIntegral.integral_const_mul, hint_cross, hint_PF] at hbessel
  have hVQ : ∫ θ in (0 : ℝ)..1, ‖V θ‖ ^ 2 ≤ ∫ θ in (0 : ℝ)..1, ‖Q θ‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on (by norm_num) hiV ((hQc.norm.pow 2).intervalIntegrable 0 1) ?_
    intro θ _
    dsimp only [V]
    rw [norm_mul, mul_pow]
    have hU1 : ‖U θ‖ ^ 2 ≤ 1 := by
      have h1 := hbound θ
      have h0 : 0 ≤ ‖U θ‖ := norm_nonneg _
      nlinarith
    nlinarith [sq_nonneg ‖Q θ‖]
  linarith

/-! #### Algebraic Smyth contradiction from Parseval -/

private abbrev ParsevalHyp (u : ℕ → ℝ) : Prop :=
  ∀ (S F : Finset ℕ) (q : ℕ → ℝ),
    ∑ m ∈ F, (∑ r ∈ S, if r ≤ m then u (m - r) * q r else 0) ^ 2 ≤ ∑ r ∈ S, (q r) ^ 2

lemma parseval_two_term {u : ℕ → ℝ} (hp : ParsevalHyp u)
    (k : ℕ) (hk : 0 < k) (t : ℝ) :
    (u 0) ^ 2 + (u k + u 0 * t) ^ 2 ≤ 1 + t ^ 2 := by
  let S : Finset ℕ := {0, k}
  let q : ℕ → ℝ := fun r => if r = 0 then 1 else t
  have h0k : (0 : ℕ) ≠ k := hk.ne
  have h := hp S S q
  have hR : ∑ r ∈ S, (q r) ^ 2 = 1 + t ^ 2 := by
    dsimp only [S, q]
    rw [Finset.sum_pair h0k]
    simp [h0k.symm]
  have hL : ∑ m ∈ S, (∑ r ∈ S, if r ≤ m then u (m - r) * q r else 0) ^ 2 =
      (u 0) ^ 2 + (u k + u 0 * t) ^ 2 := by
    dsimp only [S, q]
    rw [Finset.sum_pair h0k, Finset.sum_pair h0k, Finset.sum_pair h0k]
    have hnot : ¬ k ≤ 0 := by omega
    simp [hnot, h0k.symm]
  linarith

lemma parseval_three_term {u : ℕ → ℝ} (hp : ParsevalHyp u)
    (k : ℕ) (hk : 0 < k) (t₁ t₂ : ℝ) :
    (u 0) ^ 2 + (u k + u 0 * t₁) ^ 2 + (u (2 * k) + u k * t₁ + u 0 * t₂) ^ 2 ≤ 1 + t₁ ^ 2 + t₂ ^ 2 := by
  let S : Finset ℕ := {0, k, 2 * k}
  let q : ℕ → ℝ := fun r => if r = 0 then 1 else if r = k then t₁ else t₂
  have h0k : (0 : ℕ) ≠ k := by omega
  have h02k : (0 : ℕ) ≠ 2 * k := by omega
  have hk2k : k ≠ 2 * k := by omega
  have h := hp S S q
  have hS3 : ∀ g : ℕ → ℝ, ∑ r ∈ S, g r = g 0 + g k + g (2 * k) := by
    intro g
    dsimp only [S]
    rw [Finset.sum_insert (by simp [h0k, h02k]), Finset.sum_pair hk2k]
    ring
  rw [hS3, hS3] at h
  simp only [hS3, q, ↓reduceIte, h0k.symm, h02k.symm, hk2k.symm, Nat.zero_le, Nat.sub_zero,
    Nat.sub_self, mul_one] at h
  have h1 : ¬ k ≤ 0 := by omega
  have h2 : ¬ 2 * k ≤ 0 := by omega
  have h3 : ¬ 2 * k ≤ k := by omega
  have h4 : k ≤ 2 * k := by omega
  have h5 : 2 * k - k = k := by omega
  simp only [h1, h2, h3, h4, h5, le_refl, ↓reduceIte, add_zero] at h
  linarith

lemma parseval_four_term {u : ℕ → ℝ} (hp : ParsevalHyp u)
    {j k l : ℕ} (hj : 0 < j) (hjk : j < k) (hl : l = j + k) (q0 q1 q2 q3 : ℝ) :
    (u 0 * q0) ^ 2 + (u j * q0 + u 0 * q1) ^ 2 +
      (u k * q0 + u (k - j) * q1 + u 0 * q2) ^ 2 +
      (u l * q0 + u k * q1 + u j * q2 + u 0 * q3) ^ 2 ≤
      q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2 := by
  let S : Finset ℕ := {0, j, k, l}
  let q : ℕ → ℝ := fun r => if r = 0 then q0 else if r = j then q1 else if r = k then q2 else q3
  have h0j : (0 : ℕ) ≠ j := by omega
  have h0k : (0 : ℕ) ≠ k := by omega
  have h0l : (0 : ℕ) ≠ l := by omega
  have hjk' : j ≠ k := by omega
  have hjl : j ≠ l := by omega
  have hkl : k ≠ l := by omega
  have h := hp S S q
  have hS4 : ∀ g : ℕ → ℝ, ∑ r ∈ S, g r = g 0 + g j + g k + g l := by
    intro g
    dsimp only [S]
    rw [Finset.sum_insert (by simp [h0j, h0k, h0l]),
        Finset.sum_insert (by simp [hjk', hjl]),
        Finset.sum_pair hkl]
    ring
  rw [hS4, hS4] at h
  simp only [hS4, q, ↓reduceIte, h0j.symm, h0k.symm, h0l.symm, hjk'.symm, hjl.symm, hkl.symm,
    Nat.zero_le, Nat.sub_zero, Nat.sub_self] at h
  have hnj0 : ¬ j ≤ 0 := by omega
  have hnk0 : ¬ k ≤ 0 := by omega
  have hnl0 : ¬ l ≤ 0 := by omega
  have hnkj : ¬ k ≤ j := by omega
  have hnlj : ¬ l ≤ j := by omega
  have hnlk : ¬ l ≤ k := by omega
  have hjk_le : j ≤ k := by omega
  have hjl_le : j ≤ l := by omega
  have hkl_le : k ≤ l := by omega
  have hlj : l - j = k := by omega
  have hlk : l - k = j := by omega
  simp only [hnj0, hnk0, hnl0, hnkj, hnlj, hnlk, hjk_le, hjl_le, hkl_le, hlj, hlk, le_refl,
    ↓reduceIte, add_zero] at h
  linarith

lemma smyth_abs_ck_le {u : ℕ → ℝ} (hp : ParsevalHyp u)
    (hc0 : 0 < u 0) (hc1 : u 0 < 1) (k : ℕ) (hk : 0 < k) :
    |u k| ≤ 1 - (u 0) ^ 2 := by
  have ha : 0 < 1 - (u 0) ^ 2 := by nlinarith
  have ht := parseval_two_term hp k hk (u 0 * u k / (1 - (u 0) ^ 2))
  have hmul : (1 - (u 0) ^ 2) * ((u 0) ^ 2 + (u k + u 0 * (u 0 * u k / (1 - (u 0) ^ 2))) ^ 2) ≤
      (1 - (u 0) ^ 2) * (1 + (u 0 * u k / (1 - (u 0) ^ 2)) ^ 2) :=
    mul_le_mul_of_nonneg_left ht ha.le
  have hne : (1 - (u 0) ^ 2) ≠ 0 := ha.ne'
  have hsq : (u k) ^ 2 ≤ (1 - (u 0) ^ 2) ^ 2 := by
    have hsimp : (1 - (u 0) ^ 2) * (1 + (u 0 * u k / (1 - (u 0) ^ 2)) ^ 2) -
        (1 - (u 0) ^ 2) * ((u 0) ^ 2 + (u k + u 0 * (u 0 * u k / (1 - (u 0) ^ 2))) ^ 2) =
        ((1 - (u 0) ^ 2) ^ 2 - (u k) ^ 2) / (1 - (u 0) ^ 2) * (1 - (u 0) ^ 2) := by
      field_simp; ring
    rw [div_mul_cancel₀ _ hne] at hsimp
    linarith
  exact abs_le_of_sq_le_sq hsq ha.le

lemma smyth_second_schur {u : ℕ → ℝ} (hp : ParsevalHyp u)
    (hc0 : 0 < u 0) (hc1 : u 0 < 1) (k : ℕ) (hk : 0 < k) :
    u (2 * k) ≤ 1 - (u 0) ^ 2 - (u k) ^ 2 / (1 - u 0) ∧
    -(u (2 * k)) ≤ 1 - (u 0) ^ 2 - (u k) ^ 2 / (1 + u 0) := by
  set c := u 0
  have ha : 0 < 1 - c ^ 2 := by nlinarith
  have h1m : 0 < 1 - c := by linarith
  have h1p : 0 < 1 + c := by linarith
  have hne_a : 1 - c ^ 2 ≠ 0 := ha.ne'
  have hne_m : 1 - c ≠ 0 := h1m.ne'
  have hne_p : 1 + c ≠ 0 := h1p.ne'
  constructor
  · let t₁ : ℝ := u k / (1 - c)
    let t₂ : ℝ := c * (u (2 * k) + u k * t₁) / (1 - c ^ 2)
    have ht := parseval_three_term hp k hk t₁ t₂
    have hcancel : u k + c * t₁ = t₁ := by dsimp only [t₁]; field_simp; ring
    rw [hcancel] at ht
    have hsq : (u (2 * k) + u k * t₁) ^ 2 ≤ (1 - c ^ 2) ^ 2 := by
      have hid : (1 - c ^ 2) * (1 + t₁ ^ 2 + t₂ ^ 2 - (c ^ 2 + t₁ ^ 2 + (u (2 * k) + u k * t₁ + c * t₂) ^ 2)) =
          (1 - c ^ 2) ^ 2 - (u (2 * k) + u k * t₁) ^ 2 := by
        dsimp only [t₂]; field_simp; ring
      have hge : 0 ≤ (1 - c ^ 2) * (1 + t₁ ^ 2 + t₂ ^ 2 - (c ^ 2 + t₁ ^ 2 + (u (2 * k) + u k * t₁ + c * t₂) ^ 2)) :=
        mul_nonneg ha.le (by linarith)
      linarith
    have hle := (abs_le.mp (abs_le_of_sq_le_sq hsq ha.le)).2
    have htk : u k * t₁ = (u k) ^ 2 / (1 - c) := by dsimp only [t₁]; ring
    linarith
  · let t₁ : ℝ := -(u k) / (1 + c)
    let t₂ : ℝ := c * (u (2 * k) + u k * t₁) / (1 - c ^ 2)
    have ht := parseval_three_term hp k hk t₁ t₂
    have hcancel : u k + c * t₁ = -t₁ := by dsimp only [t₁]; field_simp; ring
    rw [hcancel, neg_sq] at ht
    have hsq : (u (2 * k) + u k * t₁) ^ 2 ≤ (1 - c ^ 2) ^ 2 := by
      have hid : (1 - c ^ 2) * (1 + t₁ ^ 2 + t₂ ^ 2 - (c ^ 2 + t₁ ^ 2 + (u (2 * k) + u k * t₁ + c * t₂) ^ 2)) =
          (1 - c ^ 2) ^ 2 - (u (2 * k) + u k * t₁) ^ 2 := by
        dsimp only [t₂]; field_simp; ring
      have hge : 0 ≤ (1 - c ^ 2) * (1 + t₁ ^ 2 + t₂ ^ 2 - (c ^ 2 + t₁ ^ 2 + (u (2 * k) + u k * t₁ + c * t₂) ^ 2)) :=
        mul_nonneg ha.le (by linarith)
      linarith
    have hle := (abs_le.mp (abs_le_of_sq_le_sq hsq ha.le)).1
    have htk : u k * t₁ = -((u k) ^ 2 / (1 + c)) := by dsimp only [t₁]; ring
    linarith

lemma smyth_core_contradiction
    (cf dg : ℕ → ℝ) (e : ℕ → ℤ)
    (hpf : ParsevalHyp cf) (hpg : ParsevalHyp dg)
    (c : ℝ) (hc0 : 0 < c) (hc_gt : 1 < c ^ 3 + c ^ 2)
    (hcf0 : cf 0 = c) (hdg0 : dg 0 = c)
    (he0 : e 0 = 1) (k : ℕ) (hk : 0 < k) (hek : 1 ≤ e k)
    (he_zero : ∀ m, 0 < m → m < k → e m = 0)
    (hconv : ∀ n : ℕ, cf n = ∑ m ∈ Finset.range (n + 1), dg m * (e (n - m) : ℝ)) :
    False := by
  have hc_le1 : c ≤ 1 := by
    have h := hpf {0} {0} (fun _ => 1)
    simp [hcf0] at h
    linarith [abs_of_pos hc0]
  have hc_lt1 : c < 1 := by
    rcases lt_or_eq_of_le hc_le1 with hlt | rfl
    · exact hlt
    · have hf2 := parseval_two_term hpf k hk 0
      have hg2 := parseval_two_term hpg k hk 0
      rw [hcf0] at hf2; rw [hdg0] at hg2
      have hfk : cf k = 0 := by nlinarith
      have hgk : dg k = 0 := by nlinarith
      have hck := hconv k
      have hsplit : ∑ m ∈ Finset.range (k + 1), dg m * (e (k - m) : ℝ) = dg 0 * (e k : ℝ) + dg k * (e 0 : ℝ) := by
        rw [Finset.sum_range_succ, Nat.sub_self]
        have hrest : ∑ m ∈ Finset.range k, dg m * (e (k - m) : ℝ) = dg 0 * (e k : ℝ) := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro m hm hm0
            have hm' : m < k := Finset.mem_range.mp hm
            rw [he_zero (k - m) (by omega) (by omega)]; simp
          · intro h0; exfalso; exact h0 (Finset.mem_range.mpr hk)
        rw [hrest]
      rw [hsplit, hdg0, he0, hfk, hgk] at hck
      have hekR : (1 : ℝ) ≤ (e k : ℝ) := by exact_mod_cast hek
      linarith
  have hc_gt_r0 : (1887 : ℝ) / 2500 < c := by
    by_contra hle
    push Not at hle
    have h1 : c ^ 3 + c ^ 2 ≤ ((1887 : ℝ) / 2500) ^ 3 + ((1887 : ℝ) / 2500) ^ 2 := by
      have hsq : c ^ 2 ≤ ((1887 : ℝ) / 2500) ^ 2 := by nlinarith
      have hcb : c ^ 3 ≤ ((1887 : ℝ) / 2500) ^ 3 := by nlinarith
      linarith
    norm_num at h1
    linarith
  -- Agree for m < k
  have hagree : ∀ m < k, cf m = dg m := by
    intro m hm
    rw [hconv m, Finset.sum_eq_single m]
    · simp [he0]
    · intro r hr hrm
      have hr' : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [he_zero (m - r) (by omega) (by omega)]; simp
    · intro hm'; exfalso; exact hm' (Finset.mem_range.mpr (Nat.lt_succ_self m))
  -- Difference at k
  have hdiff_k : cf k - dg k = (e k : ℝ) * c := by
    have hck := hconv k
    rw [Finset.sum_range_succ, Nat.sub_self, he0, Int.cast_one, mul_one] at hck
    have hrest : ∑ m ∈ Finset.range k, dg m * (e (k - m) : ℝ) = dg 0 * (e k : ℝ) := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro m hm hm0
        have hm' : m < k := Finset.mem_range.mp hm
        rw [he_zero (k - m) (by omega) (by omega)]; simp
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr hk)
    rw [hrest, hdg0] at hck
    linarith
  -- Bound |cf k|, |dg k| ≤ 1 - c^2
  have hck_abs : |cf k| ≤ 1 - c ^ 2 := by
    simpa [hcf0] using smyth_abs_ck_le hpf (by rw [hcf0]; exact hc0) (by rw [hcf0]; exact hc_lt1) k hk
  have hdk_abs : |dg k| ≤ 1 - c ^ 2 := by
    simpa [hdg0] using smyth_abs_ck_le hpg (by rw [hdg0]; exact hc0) (by rw [hdg0]; exact hc_lt1) k hk
  -- If e k ≥ 2, contradiction
  have hek_eq1 : e k = 1 := by
    by_contra hne
    have hge2 : (2 : ℝ) ≤ (e k : ℝ) := by exact_mod_cast (show 2 ≤ e k by omega)
    have h1 : 2 * c ≤ cf k - dg k := by nlinarith
    have h2 : cf k - dg k ≤ 2 * (1 - c ^ 2) := by
      linarith [(abs_le.mp hck_abs).2, (abs_le.mp hdk_abs).1]
    nlinarith
  rw [hek_eq1, Int.cast_one, one_mul] at hdiff_k
  -- Split on whether there exists l ∈ (k, 2k) with e l ≠ 0
  by_cases hex : ∃ l : ℕ, k < l ∧ l < 2 * k ∧ e l ≠ 0
  · -- Case k < l < 2k: choose least such l
    classical
    let l := Nat.find hex
    have hl_spec := Nat.find_spec hex
    have hkl : k < l := hl_spec.1
    have hl2k : l < 2 * k := hl_spec.2.1
    have hel_ne : e l ≠ 0 := hl_spec.2.2
    have hl_min : ∀ m, k < m → m < l → e m = 0 := by
      intro m hkm hml
      by_contra hne
      exact Nat.find_min hex hml ⟨hkm, by omega, hne⟩
    let j : ℕ := l - k
    have hj_pos : 0 < j := by omega
    have hjk : j < k := by omega
    have hl_eq : l = j + k := by omega
    -- Compute cf l - dg l = cf j + (e l) * c
    have hdiff_l : cf l - dg l = cf j + (e l : ℝ) * c := by
      have hcl := hconv l
      have hsum : ∑ m ∈ Finset.range (l + 1), dg m * (e (l - m) : ℝ) =
          dg 0 * (e l : ℝ) + dg j * (e k : ℝ) + dg l * (e 0 : ℝ) := by
        have hsub_fin : ({0, j, l} : Finset ℕ) ⊆ Finset.range (l + 1) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
        rw [← Finset.sum_subset hsub_fin]
        · have h0j : (0 : ℕ) ≠ j := by omega
          have h0l : (0 : ℕ) ≠ l := by omega
          have hjl : j ≠ l := by omega
          rw [Finset.sum_insert (by simp [h0j, h0l]), Finset.sum_pair hjl]
          have hlj : l - j = k := by omega
          simp [hlj, add_assoc]
        · intro m hm hnot
          have hm' : m ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have hm0 : m ≠ 0 := hnot.1
          have hmj : m ≠ j := hnot.2.1
          have hml : m ≠ l := hnot.2.2
          have hez : e (l - m) = 0 := by
            by_cases hlt : l - m < k
            · exact he_zero (l - m) (by omega) hlt
            · exact hl_min (l - m) (by omega) (by omega)
          rw [hez]; simp
      rw [hsum, hdg0, hek_eq1, he0, Int.cast_one, mul_one, mul_one, ← hagree j hjk] at hcl
      linarith
    -- Check |e l| ≥ 2 first (2-line Parseval)
    by_cases hel2 : 2 ≤ |e l|
    · have helR : (2 : ℝ) ≤ |(e l : ℝ)| := by exact_mod_cast hel2
      have hpf0 := parseval_four_term hpf hj_pos hjk hl_eq 1 0 0 0
      have hpg0 := parseval_four_term hpg hj_pos hjk hl_eq 1 0 0 0
      rw [hcf0] at hpf0; rw [hdg0, ← hagree j hjk] at hpg0
      simp only [mul_one, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)] at hpf0 hpg0
      have hsum2 : 2 * c ^ 2 + 2 * (cf j) ^ 2 + ((cf k) ^ 2 + (dg k) ^ 2) + ((cf l) ^ 2 + (dg l) ^ 2) ≤ 2 := by
        linarith
      have hsq_k : c ^ 2 / 2 ≤ (cf k) ^ 2 + (dg k) ^ 2 := by
        have h1 : (cf k - dg k) ^ 2 = c ^ 2 := congrArg (· ^ 2) hdiff_k
        nlinarith only [sq_nonneg (cf k + dg k), h1]
      have hsq_l : (cf j + (e l : ℝ) * c) ^ 2 / 2 ≤ (cf l) ^ 2 + (dg l) ^ 2 := by
        have h1 : (cf l - dg l) ^ 2 = (cf j + (e l : ℝ) * c) ^ 2 := congrArg (· ^ 2) hdiff_l
        nlinarith only [sq_nonneg (cf l + dg l), h1]
      have hquad : 2 * (cf j) ^ 2 + (cf j + (e l : ℝ) * c) ^ 2 / 2 ≥ 2 / 5 * ((e l : ℝ) * c) ^ 2 := by
        nlinarith only [sq_nonneg (cf j + (e l : ℝ) * c / 5)]
      have he2sq : 4 * c ^ 2 ≤ ((e l : ℝ) * c) ^ 2 := by
        rw [mul_pow]
        have : (4 : ℝ) ≤ (e l : ℝ) ^ 2 := by
          rw [← sq_abs]; nlinarith only [helR]
        nlinarith only [this, sq_nonneg c]
      have h41 : 41 * c ^ 2 ≤ 20 := by linarith only [hsum2, hsq_k, hsq_l, hquad, he2sq]
      nlinarith only [h41, hc_gt_r0]
    · -- Now e l = 1 or e l = -1: apply 4-term rational SOS certificate!
      have hel_pm : e l = 1 ∨ e l = -1 := by
        have hlt : |e l| < 2 := by omega
        have habs := abs_lt.mp hlt
        omega
      have hr_eq : dg (k - j) = cf (k - j) := (hagree (k - j) (by omega)).symm
      rcases hel_pm with he1 | hem1
      · have hdl : dg l = cf l - cf j - c := by rw [he1, Int.cast_one, one_mul] at hdiff_l; linarith
        have hdk : dg k = cf k - c := by linarith
        have h1 := parseval_four_term hpf hj_pos hjk hl_eq 1 (-1 / 9) (10 / 19) (3 / 14)
        have h2 := parseval_four_term hpg hj_pos hjk hl_eq 1 (-1 / 9) (-10 / 19) (-3 / 14)
        rw [hcf0] at h1
        rw [hdg0, ← hagree j hjk, hr_eq, hdk, hdl] at h2
        set b := cf j
        set r := cf (k - j)
        set ck := cf k
        set cl := cf l
        have hsos :
            ((c * 1) ^ 2 + (b * 1 + c * (-1 / 9)) ^ 2 + (ck * 1 + r * (-1 / 9) + c * (10 / 19)) ^ 2 +
              (cl * 1 + ck * (-1 / 9) + b * (10 / 19) + c * (3 / 14)) ^ 2) +
            ((c * 1) ^ 2 + (b * 1 + c * (-1 / 9)) ^ 2 + ((ck - c) * 1 + r * (-1 / 9) + c * (-10 / 19)) ^ 2 +
              ((cl - b - c) * 1 + (ck - c) * (-1 / 9) + b * (-10 / 19) + c * (-3 / 14)) ^ 2) -
            (1 ^ 2 + (-1 / 9 : ℝ) ^ 2 + (10 / 19 : ℝ) ^ 2 + (3 / 14 : ℝ) ^ 2) -
            (1 ^ 2 + (-1 / 9 : ℝ) ^ 2 + (-10 / 19 : ℝ) ^ 2 + (-3 / 14 : ℝ) ^ 2) =
            2 * (-b / 2 - 4 * c / 9 - ck / 9 + cl) ^ 2 +
            (2 / 81) * (9 * c / 2 - 9 * ck + r) ^ 2 +
            (2965 / 722) * (b + 10279 * c / 37359) ^ 2 +
            (7966892405 * c ^ 2 - 4538087273) / 1699311474 := by ring
        have hpos_rem : 0 < (7966892405 * c ^ 2 - 4538087273) / 1699311474 := by
          have hcsq : ((1887 : ℝ) / 2500) ^ 2 < c ^ 2 := by nlinarith only [hc_gt_r0]
          linarith only [hcsq]
        linarith only [h1, h2, hsos, hpos_rem,
          sq_nonneg (-b / 2 - 4 * c / 9 - ck / 9 + cl),
          sq_nonneg (9 * c / 2 - 9 * ck + r),
          sq_nonneg (b + 10279 * c / 37359)]
      · have hdl : dg l = cf l - cf j + c := by rw [hem1, Int.cast_neg, Int.cast_one] at hdiff_l; linarith
        have hdk : dg k = cf k - c := by linarith
        have h1 := parseval_four_term hpf hj_pos hjk hl_eq 1 (1 / 9) (10 / 19) (-3 / 14)
        have h2 := parseval_four_term hpg hj_pos hjk hl_eq 1 (1 / 9) (-10 / 19) (3 / 14)
        rw [hcf0] at h1
        rw [hdg0, ← hagree j hjk, hr_eq, hdk, hdl] at h2
        set b := -cf j
        set r := -cf (k - j)
        set ck := cf k
        set cl := -cf l
        have hsos :
            ((c * 1) ^ 2 + ((-b) * 1 + c * (1 / 9)) ^ 2 + (ck * 1 + (-r) * (1 / 9) + c * (10 / 19)) ^ 2 +
              ((-cl) * 1 + ck * (1 / 9) + (-b) * (10 / 19) + c * (-3 / 14)) ^ 2) +
            ((c * 1) ^ 2 + ((-b) * 1 + c * (1 / 9)) ^ 2 + ((ck - c) * 1 + (-r) * (1 / 9) + c * (-10 / 19)) ^ 2 +
              ((-cl - (-b) + c) * 1 + (ck - c) * (1 / 9) + (-b) * (-10 / 19) + c * (3 / 14)) ^ 2) -
            (1 ^ 2 + (1 / 9 : ℝ) ^ 2 + (10 / 19 : ℝ) ^ 2 + (-3 / 14 : ℝ) ^ 2) -
            (1 ^ 2 + (1 / 9 : ℝ) ^ 2 + (-10 / 19 : ℝ) ^ 2 + (3 / 14 : ℝ) ^ 2) =
            2 * (-b / 2 - 4 * c / 9 - ck / 9 + cl) ^ 2 +
            (2 / 81) * (9 * c / 2 - 9 * ck + r) ^ 2 +
            (2965 / 722) * (b + 10279 * c / 37359) ^ 2 +
            (7966892405 * c ^ 2 - 4538087273) / 1699311474 := by ring
        have hpos_rem : 0 < (7966892405 * c ^ 2 - 4538087273) / 1699311474 := by
          have hcsq : ((1887 : ℝ) / 2500) ^ 2 < c ^ 2 := by nlinarith only [hc_gt_r0]
          linarith only [hcsq]
        have h1' : (c * 1) ^ 2 + ((-b) * 1 + c * (1 / 9)) ^ 2 + (ck * 1 + (-r) * (1 / 9) + c * (10 / 19)) ^ 2 +
            ((-cl) * 1 + ck * (1 / 9) + (-b) * (10 / 19) + c * (-3 / 14)) ^ 2 ≤
            1 ^ 2 + (1 / 9 : ℝ) ^ 2 + (10 / 19 : ℝ) ^ 2 + (-3 / 14 : ℝ) ^ 2 := by
          simpa [b, r, ck, cl] using h1
        have h2' : (c * 1) ^ 2 + ((-b) * 1 + c * (1 / 9)) ^ 2 + ((ck - c) * 1 + (-r) * (1 / 9) + c * (-10 / 19)) ^ 2 +
            ((-cl - (-b) + c) * 1 + (ck - c) * (1 / 9) + (-b) * (-10 / 19) + c * (3 / 14)) ^ 2 ≤
            1 ^ 2 + (1 / 9 : ℝ) ^ 2 + (-10 / 19 : ℝ) ^ 2 + (3 / 14 : ℝ) ^ 2 := by
          simpa [b, r, ck, cl] using h2
        linarith only [h1', h2', hsos, hpos_rem,
          sq_nonneg (-b / 2 - 4 * c / 9 - ck / 9 + cl),
          sq_nonneg (9 * c / 2 - 9 * ck + r),
          sq_nonneg (b + 10279 * c / 37359)]
  · -- Case l ≥ 2k: no nonzero e m for k < m < 2k!
    have hmid_zero : ∀ m, k < m → m < 2 * k → e m = 0 := by
      intro m hkm hm2k
      by_contra hne
      exact hex ⟨m, hkm, hm2k, hne⟩
    have hdiff_2k : cf (2 * k) - dg (2 * k) = dg k + (e (2 * k) : ℝ) * c := by
      have hc2k := hconv (2 * k)
      have hsub_fin : ({0, k, 2 * k} : Finset ℕ) ⊆ Finset.range (2 * k + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub_fin] at hc2k
      · have h0k : (0 : ℕ) ≠ k := by omega
        have h02k : (0 : ℕ) ≠ 2 * k := by omega
        have hk2k : k ≠ 2 * k := by omega
        rw [Finset.sum_insert (by simp [h0k, h02k]), Finset.sum_pair hk2k] at hc2k
        have h2kk : 2 * k - k = k := by omega
        simp only [Nat.sub_zero, h2kk, Nat.sub_self, hdg0, hek_eq1, he0, Int.cast_one, mul_one] at hc2k
        linarith
      · intro m hm hnot
        have hm' : m ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hez : e (2 * k - m) = 0 := by
          by_cases hlt : 2 * k - m < k
          · exact he_zero (2 * k - m) (by omega) hlt
          · exact hmid_zero (2 * k - m) (by omega) (by omega)
        rw [hez]; simp
    have hsf := smyth_second_schur hpf (by rw [hcf0]; exact hc0) (by rw [hcf0]; exact hc_lt1) k hk
    have hsg := smyth_second_schur hpg (by rw [hdg0]; exact hc0) (by rw [hdg0]; exact hc_lt1) k hk
    rw [hcf0] at hsf; rw [hdg0] at hsg
    set a := 1 - c ^ 2
    have ha : 0 < a := by dsimp only [a]; nlinarith
    have h1m : 0 < 1 - c := by linarith
    have h1p : 0 < 1 + c := by linarith
    -- Combine bounds on cf (2k) - dg (2k) = dg k + e(2k) * c
    have hupper : cf (2 * k) - dg (2 * k) ≤ 2 * a - (cf k) ^ 2 / (1 - c) - (dg k) ^ 2 / (1 + c) := by
      linarith [hsf.1, hsg.2]
    have hlower : -(cf (2 * k) - dg (2 * k)) ≤ 2 * a - (cf k) ^ 2 / (1 + c) - (dg k) ^ 2 / (1 - c) := by
      linarith [hsf.2, hsg.1]
    set x := cf k / a
    set y := dg k / a
    have hxy : x - y = c / a := by
      dsimp only [x, y]; rw [← sub_div, hdiff_k]
    have hx_le : x ≤ 1 := (div_le_one ha).mpr (abs_le.mp hck_abs).2
    have hx_ge : -1 ≤ x := (le_div_iff₀ ha).mpr (by linarith [(abs_le.mp hck_abs).1])
    have hy_le : y ≤ 1 := (div_le_one ha).mpr (abs_le.mp hdk_abs).2
    have hy_ge : -1 ≤ y := (le_div_iff₀ ha).mpr (by linarith [(abs_le.mp hdk_abs).1])
    have hcfk_eq : cf k = a * x := by dsimp only [x]; field_simp [ha.ne']
    have hdgk_eq : dg k = a * y := by dsimp only [y]; field_simp [ha.ne']
    set s := x + y
    have hs_ge : c / a - 2 ≤ s := by dsimp only [s]; linarith
    have hs_le : s ≤ 2 - c / a := by dsimp only [s]; linarith
    have h2a_gt : 0 < 2 * a := by linarith
    -- Rewrite hupper and hlower in terms of s
    have hup_s : ((1 + c ^ 2) / 2) * s + ((e (2 * k) : ℝ) - 1 / 2) * c ≤
        2 * a - c ^ 2 / (2 * a) - (a / 2) * s ^ 2 := by
      have hid1 : 2 * a - (cf k) ^ 2 / (1 - c) - (dg k) ^ 2 / (1 + c) - (dg k + (e (2 * k) : ℝ) * c) =
          (2 * a - c ^ 2 / (2 * a) - (a / 2) * s ^ 2) - (((1 + c ^ 2) / 2) * s + ((e (2 * k) : ℝ) - 1 / 2) * c) := by
        have hx_s : x = (s + c / a) / 2 := by dsimp only [s]; linarith
        have hy_s : y = (s - c / a) / 2 := by dsimp only [s]; linarith
        have ha_ne' : 1 - c ^ 2 ≠ 0 := by dsimp only [a] at ha; exact ha.ne'
        rw [hcfk_eq, hdgk_eq, hx_s, hy_s]
        dsimp only [a]
        field_simp [h1m.ne', h1p.ne', ha_ne']
        ring
      linarith [hupper, hdiff_2k]
    have hlo_s : -(((1 + c ^ 2) / 2) * s + ((e (2 * k) : ℝ) - 1 / 2) * c) ≤
        2 * a - c ^ 2 / (2 * a) - (a / 2) * s ^ 2 := by
      have hid2 : 2 * a - (cf k) ^ 2 / (1 + c) - (dg k) ^ 2 / (1 - c) + (dg k + (e (2 * k) : ℝ) * c) =
          (2 * a - c ^ 2 / (2 * a) - (a / 2) * s ^ 2) + (((1 + c ^ 2) / 2) * s + ((e (2 * k) : ℝ) - 1 / 2) * c) := by
        have hx_s : x = (s + c / a) / 2 := by dsimp only [s]; linarith
        have hy_s : y = (s - c / a) / 2 := by dsimp only [s]; linarith
        have ha_ne' : 1 - c ^ 2 ≠ 0 := by dsimp only [a] at ha; exact ha.ne'
        rw [hcfk_eq, hdgk_eq, hx_s, hy_s]
        dsimp only [a]
        field_simp [h1m.ne', h1p.ne', ha_ne']
        ring
      linarith [hlower, hdiff_2k]
    -- Whether e (2k) ≥ 1 or e (2k) ≤ 0, we get (a/2) u^2 + ((1+c^2)/2) u + c/2 ≤ 2a - c^2/(2a) for some u ≥ c/a - 2
    have hkey : ∃ u : ℝ, c / a - 2 ≤ u ∧
        (a / 2) * u ^ 2 + ((1 + c ^ 2) / 2) * u + c / 2 ≤ 2 * a - c ^ 2 / (2 * a) := by
      by_cases he2k : 1 ≤ e (2 * k)
      · have heR : (1 : ℝ) ≤ (e (2 * k) : ℝ) := by exact_mod_cast he2k
        exact ⟨s, hs_ge, by nlinarith only [hup_s, heR, hc0]⟩
      · have heR : (e (2 * k) : ℝ) ≤ 0 := by exact_mod_cast (show e (2 * k) ≤ 0 by omega)
        exact ⟨-s, by linarith only [hs_le], by nlinarith only [hlo_s, heR, hc0]⟩
    rcases hkey with ⟨u, hu_ge, hu_ineq⟩
    -- Quadratic q(u) = (a/2) u^2 + ((1+c^2)/2) u is increasing for u ≥ c/a - 2!
    have hmono : (a / 2) * (c / a - 2) ^ 2 + ((1 + c ^ 2) / 2) * (c / a - 2) ≤
        (a / 2) * u ^ 2 + ((1 + c ^ 2) / 2) * u := by
      have hdiff : (a / 2) * u ^ 2 + ((1 + c ^ 2) / 2) * u -
          ((a / 2) * (c / a - 2) ^ 2 + ((1 + c ^ 2) / 2) * (c / a - 2)) =
          (u - (c / a - 2)) * ((a / 2) * (u + (c / a - 2)) + (1 + c ^ 2) / 2) := by ring
      have hfac2 : 0 ≤ (a / 2) * (u + (c / a - 2)) + (1 + c ^ 2) / 2 := by
        have h1 : 2 * (c / a - 2) ≤ u + (c / a - 2) := by linarith only [hu_ge]
        have h2 : a * (c / a - 2) = c - 2 * a := by field_simp [ha.ne']
        have h3 : (a / 2) * (2 * (c / a - 2)) + (1 + c ^ 2) / 2 = c - 2 * a + (1 + c ^ 2) / 2 := by
          linarith only [h2]
        have hc_34 : (3 : ℝ) / 4 < c := by
          by_contra h
          have hle : c ≤ 3 / 4 := le_of_not_gt h
          nlinarith only [hc0, hc_gt, hle, sq_nonneg (c - 3 / 4)]
        have h4 : 0 ≤ c - 2 * a + (1 + c ^ 2) / 2 := by
          dsimp only [a]
          nlinarith only [hc_34]
        have h5 : (a / 2) * (2 * (c / a - 2)) ≤ (a / 2) * (u + (c / a - 2)) := by
          nlinarith only [ha, h1]
        linarith only [h3, h4, h5]
      nlinarith only [hdiff, hu_ge, hfac2]
    have hend : (a / 2) * (c / a - 2) ^ 2 + ((1 + c ^ 2) / 2) * (c / a - 2) + c / 2 ≤ 2 * a - c ^ 2 / (2 * a) := by
      linarith only [hmono, hu_ineq]
    have hfactor : 2 * a * ((a / 2) * (c / a - 2) ^ 2 + ((1 + c ^ 2) / 2) * (c / a - 2) + c / 2 -
        (2 * a - c ^ 2 / (2 * a))) = 2 * (c + 1) * (c ^ 3 + c ^ 2 - 1) := by
      have ha_ne' : 1 - c ^ 2 ≠ 0 := by dsimp only [a] at ha; exact ha.ne'
      dsimp only [a]; field_simp [ha_ne']; ring
    have hpos : 0 < 2 * (c + 1) * (c ^ 3 + c ^ 2 - 1) := by nlinarith only [hc0, hc_gt]
    nlinarith only [ha, hend, hfactor, hpos]


end LehmerDobrowolski
