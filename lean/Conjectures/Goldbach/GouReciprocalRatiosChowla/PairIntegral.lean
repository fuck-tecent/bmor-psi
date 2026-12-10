import Mathlib
import Conjectures.Goldbach.GouReciprocalRatiosChowla.Oscillatory

open Complex Real Set Filter Topology MeasureTheory
open scoped BigOperators Classical

namespace GouChowla

noncomputable section

/-! ### Part 1: Physical-space pair localization and unsmoothing -/

private lemma integrable_finset_sum' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x => ∑ i ∈ s, f i x) volume := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ x : ℝ, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hfa : Integrable (f a) volume := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x => ∑ i ∈ s, f i x) volume :=
      integrable_finset_sum' s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add hfa hfs, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma continuousOn_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma exp_sub_one_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    Real.exp t - 1 ≤ 2 * t := by
  have h := Real.exp_bound' ht0 (by linarith : t ≤ 1) (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at h
  norm_num at h
  nlinarith

lemma abs_exp_sub_one_le_two_mul {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.exp t - 1| ≤ 2 * |t| := by
  by_cases h0 : 0 ≤ t
  · have ht1 : 1 ≤ Real.exp t := Real.one_le_exp h0
    rw [abs_of_nonneg (by linarith), abs_of_nonneg h0]
    exact exp_sub_one_le_two_mul h0 (by rwa [abs_of_nonneg h0] at ht)
  · have hneg : t ≤ 0 := le_of_not_ge h0
    have ht1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr hneg
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hneg]
    have hadd := Real.add_one_le_exp t
    linarith

/-- If `u ∈ [-1/4, 1]`, `X ≥ 24 * h`, `λ = 1 / (24 * X)`, and both `boxcarConv m (λ/m)`
factors are nonzero at `(n₁, n₂)`, then necessarily `n₂ = n₁ + h`. -/
lemma pair_support_eq_shift {m h n₁ n₂ : ℕ} {X u : ℝ}
    (hm : 1 ≤ m) (hh : 1 ≤ h) (hX : 24 * (h : ℝ) ≤ X)
    (hu : u ∈ Set.Icc (-1 / 4 : ℝ) 1) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (h1 : boxcarConv m (1 / (24 * X * (m : ℝ))) (Real.log (X * Real.exp u / (n₁ : ℝ))) ≠ 0)
    (h2 : boxcarConv m (1 / (24 * X * (m : ℝ))) (Real.log ((X * Real.exp u + (h : ℝ)) / (n₂ : ℝ))) ≠ 0) :
    n₂ = n₁ + h := by
  have hXpos : 0 < X := by
    have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let ρ : ℝ := 1 / (24 * X * (m : ℝ))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hmρ : (m : ℝ) * ρ = 1 / (24 * X) := by dsimp [ρ]; field_simp [hmpos.ne', hXpos.ne']
  have habs1 : |Real.log (X * Real.exp u / (n₁ : ℝ))| ≤ 1 / (24 * X) := by
    by_contra hgt
    exact h1 (boxcarConv_eq_zero_of_abs_gt hm hρ (by rw [hmρ]; exact lt_of_not_ge hgt))
  have habs2 : |Real.log ((X * Real.exp u + (h : ℝ)) / (n₂ : ℝ))| ≤ 1 / (24 * X) := by
    by_contra hgt
    exact h2 (boxcarConv_eq_zero_of_abs_gt hm hρ (by rw [hmρ]; exact lt_of_not_ge hgt))
  have hlam : 1 / (24 * X) ≤ 1 / 2 := by
    have hX1 : 24 ≤ X := by
      have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hXeu_le : X * Real.exp u ≤ 3 * X := by
    have he1 : Real.exp u ≤ Real.exp 1 := Real.exp_le_exp.mpr hu.2
    have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    nlinarith
  have hn₁pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast (by omega : 0 < n₁)
  have hn₂pos : (0 : ℝ) < (n₂ : ℝ) := by exact_mod_cast (by omega : 0 < n₂)
  have hd1 : |(n₁ : ℝ) - X * Real.exp u| ≤ 1 / 4 := by
    have hneg : |-Real.log (X * Real.exp u / (n₁ : ℝ))| ≤ 1 / (24 * X) := by rwa [abs_neg]
    have hexp := abs_exp_sub_one_le_two_mul (hneg.trans hlam)
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at hexp
    have hmul : |(n₁ : ℝ) - X * Real.exp u| =
        |(n₁ : ℝ) / (X * Real.exp u) - 1| * (X * Real.exp u) := by
      have hsub : (n₁ : ℝ) - X * Real.exp u = ((n₁ : ℝ) / (X * Real.exp u) - 1) * (X * Real.exp u) := by
        field_simp [(by positivity : X * Real.exp u ≠ 0)]
      rw [hsub, abs_mul, abs_of_pos (by positivity : 0 < X * Real.exp u)]
    rw [hmul]
    calc
      |(n₁ : ℝ) / (X * Real.exp u) - 1| * (X * Real.exp u)
        ≤ (2 * |-Real.log (X * Real.exp u / (n₁ : ℝ))|) * (X * Real.exp u) :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
      _ ≤ (2 * (1 / (24 * X))) * (3 * X) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hneg zero_le_two) hXeu_le (by positivity) (by positivity)
      _ = 1 / 4 := by field_simp [hXpos.ne']; ring
  have hd2 : |(n₂ : ℝ) - (X * Real.exp u + (h : ℝ))| ≤ 1 / 3 := by
    have hneg : |-Real.log ((X * Real.exp u + (h : ℝ)) / (n₂ : ℝ))| ≤ 1 / (24 * X) := by rwa [abs_neg]
    have hexp := abs_exp_sub_one_le_two_mul (hneg.trans hlam)
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at hexp
    have hpos2 : 0 < X * Real.exp u + (h : ℝ) := by positivity
    have hle2 : X * Real.exp u + (h : ℝ) ≤ 4 * X := by linarith
    have hmul : |(n₂ : ℝ) - (X * Real.exp u + (h : ℝ))| =
        |(n₂ : ℝ) / (X * Real.exp u + (h : ℝ)) - 1| * (X * Real.exp u + (h : ℝ)) := by
      have hsub : (n₂ : ℝ) - (X * Real.exp u + (h : ℝ)) =
          ((n₂ : ℝ) / (X * Real.exp u + (h : ℝ)) - 1) * (X * Real.exp u + (h : ℝ)) := by
        field_simp [hpos2.ne']
      rw [hsub, abs_mul, abs_of_pos hpos2]
    rw [hmul]
    calc
      |(n₂ : ℝ) / (X * Real.exp u + (h : ℝ)) - 1| * (X * Real.exp u + (h : ℝ))
        ≤ (2 * |-Real.log ((X * Real.exp u + (h : ℝ)) / (n₂ : ℝ))|) * (X * Real.exp u + (h : ℝ)) :=
          mul_le_mul_of_nonneg_right hexp hpos2.le
      _ ≤ (2 * (1 / (24 * X))) * (4 * X) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hneg zero_le_two) hle2 hpos2.le (by positivity)
      _ = 1 / 3 := by field_simp [hXpos.ne']; ring
  have hdiff : |(n₂ : ℝ) - ((n₁ + h : ℕ) : ℝ)| < 1 := by
    have heq : (n₂ : ℝ) - ((n₁ + h : ℕ) : ℝ) =
        ((n₂ : ℝ) - (X * Real.exp u + (h : ℝ))) - ((n₁ : ℝ) - X * Real.exp u) := by
      push_cast; ring
    rw [heq]
    have htri := abs_sub ((n₂ : ℝ) - (X * Real.exp u + (h : ℝ))) ((n₁ : ℝ) - X * Real.exp u)
    linarith
  have hlt1 : ((n₂ : ℤ) - ((n₁ + h : ℕ) : ℤ) : ℝ) < 1 := by
    have h1 := (abs_lt.mp hdiff).2
    push_cast at h1 ⊢; linarith
  have hgt1 : (-1 : ℝ) < ((n₂ : ℤ) - ((n₁ + h : ℕ) : ℤ) : ℝ) := by
    have h1 := (abs_lt.mp hdiff).1
    push_cast at h1 ⊢; linarith
  have hz1 : (n₂ : ℤ) - ((n₁ + h : ℕ) : ℤ) < 1 := by exact_mod_cast hlt1
  have hz2 : (-1 : ℤ) < (n₂ : ℤ) - ((n₁ + h : ℕ) : ℤ) := by exact_mod_cast hgt1
  omega

/-- Single-term diagonal localization: comparing the `u`-integral at `(n, n+h)` with
`W (log (n/X)) * ∫ (boxcarConv m ρ v)^2 dv`. -/
lemma diag_term_approx {r m h n : ℕ} {δ X : ℝ}
    (hr : 1 ≤ r) (hm : 2 ≤ m) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hh : 1 ≤ h) (hX : 24 * (h : ℝ) ≤ X)
    (hn : 1 ≤ n) :
    let ρ : ℝ := 1 / (24 * X * (m : ℝ))
    let W : ℝ → ℝ := smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)
    let cΦ : ℝ := ∫ v : ℝ, (boxcarConv m ρ v) ^ 2
    |(∫ u : ℝ, W u * boxcarConv m ρ (Real.log (X * Real.exp u / (n : ℝ))) *
        boxcarConv m ρ (Real.log ((X * Real.exp u + (h : ℝ)) / ((n + h : ℕ) : ℝ)))) -
      W (Real.log ((n : ℝ) / X)) * cΦ| ≤
      (if (n : ℝ) ≤ 4 * X ∧ X / 3 ≤ (n : ℝ) then
        ((m : ℝ) * ((r + 1 : ℕ) : ℝ) / (2 * δ) + 192 * (m : ℝ) ^ 2 * (h : ℝ)) else 0) := by
  intro ρ W cΦ
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hXpos : 0 < X := by linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hmρ : (m : ℝ) * ρ = 1 / (24 * X) := by dsimp [ρ]; field_simp [hmpos.ne', hXpos.ne']
  have hρW : 0 < δ / ((r + 1 : ℕ) : ℝ) := by positivity
  have hsuppW : ∀ u : ℝ, u ∉ Set.Icc (-1 / 4 : ℝ) 1 → W u = 0 := by
    intro u hu
    simp only [Set.mem_Icc, not_and_or, not_le] at hu
    have hmul : ((r + 1 : ℕ) : ℝ) * (δ / ((r + 1 : ℕ) : ℝ)) = δ := by field_simp
    rcases hu with hlt | hgt
    · exact smoothBump_eq_zero_of_lt (r + 1) hρW (by rw [hmul]; linarith)
    · have hlog2 : Real.log 2 ≤ 3 / 4 := by have := Real.log_two_lt_d9; linarith
      exact smoothBump_eq_zero_of_gt (r + 1) hρW (by rw [hmul]; linarith)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hX24 : 24 ≤ X := by linarith
  have hlam : 1 / (24 * X) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  -- Check whether n is in `[X/3, 4X]`
  by_cases hrange : (n : ℝ) ≤ 4 * X ∧ X / 3 ≤ (n : ℝ)
  · simp only [hrange]
    -- Change variables `u = v + log (n / X)`
    have hshift : ∫ u : ℝ, W u * boxcarConv m ρ (Real.log (X * Real.exp u / (n : ℝ))) *
        boxcarConv m ρ (Real.log ((X * Real.exp u + (h : ℝ)) / ((n + h : ℕ) : ℝ))) =
        ∫ v : ℝ, W (v + Real.log ((n : ℝ) / X)) * boxcarConv m ρ v *
          boxcarConv m ρ (Real.log (((n : ℝ) * Real.exp v + (h : ℝ)) / ((n + h : ℕ) : ℝ))) := by
      rw [← integral_add_right_eq_self
        (fun u : ℝ => W u * boxcarConv m ρ (Real.log (X * Real.exp u / (n : ℝ))) *
          boxcarConv m ρ (Real.log ((X * Real.exp u + (h : ℝ)) / ((n + h : ℕ) : ℝ))))
        (Real.log ((n : ℝ) / X))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      dsimp only
      have hexp : X * Real.exp (v + Real.log ((n : ℝ) / X)) = (n : ℝ) * Real.exp v := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
        field_simp [hXpos.ne']
      rw [hexp, mul_div_cancel_left₀ _ hnpos.ne', Real.log_exp]
    rw [hshift]
    have hW_lip : ∀ v : ℝ, |W (v + Real.log ((n : ℝ) / X)) - W (Real.log ((n : ℝ) / X))| ≤
        (((r + 1 : ℕ) : ℝ) / δ) * |v| := by
      intro v
      have hcd1 : ContDiff ℝ (1 : WithTop ℕ∞) W :=
        (smoothBump_contDiff r (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)).of_le (by exact_mod_cast hr)
      have hdiff : Differentiable ℝ W := hcd1.differentiable (by norm_num)
      have hderiv_bd : ∀ w : ℝ, ‖deriv W w‖ ≤ ((r + 1 : ℕ) : ℝ) / δ := by
        intro w
        rw [Real.norm_eq_abs, ← iteratedDeriv_one]
        have hb := smoothBump_iteratedDeriv_bound r hρW 0 (Real.log 2) 1 hr w
        have h1ρ : 1 / (δ / ((r + 1 : ℕ) : ℝ)) = ((r + 1 : ℕ) : ℝ) / δ := by field_simp [hδ.ne']
        simpa [W, h1ρ] using hb
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := W) (s := Set.univ)
        (fun w _ => hdiff w) (fun w _ => hderiv_bd w) convex_univ
        (Set.mem_univ (Real.log ((n : ℝ) / X))) (Set.mem_univ (v + Real.log ((n : ℝ) / X)))
      simpa [Real.norm_eq_abs] using hmvt
    let q : ℝ → ℝ := fun v => ((n : ℝ) * Real.exp v + (h : ℝ)) / ((n + h : ℕ) : ℝ)
    have hlogq : ∀ v : ℝ, |v| ≤ 1 / (24 * X) →
        |Real.log (q v) - v| ≤ (h : ℝ) / (2 * X ^ 2) := by
      intro v hv
      have hqpos : 0 < q v := by dsimp [q]; positivity
      have hdiv_eq : q v / Real.exp v =
          1 + ((h : ℝ) / ((n : ℝ) + (h : ℝ))) * (Real.exp (-v) - 1) := by
        dsimp [q]; push_cast
        have hnh : (n : ℝ) + (h : ℝ) ≠ 0 := by positivity
        have hexp : Real.exp v ≠ 0 := (Real.exp_pos v).ne'
        rw [Real.exp_neg]
        field_simp [hnh, hexp]
        ring
      have hdiff_eq : Real.log (q v) - v = Real.log (q v / Real.exp v) := by
        rw [Real.log_div hqpos.ne' (Real.exp_pos v).ne', Real.log_exp]
      rw [hdiff_eq, hdiv_eq]
      set z : ℝ := ((h : ℝ) / ((n : ℝ) + (h : ℝ))) * (Real.exp (-v) - 1)
      have hz_abs : |z| ≤ 6 * (h : ℝ) / X * |v| := by
        dsimp [z]
        rw [abs_mul, abs_of_pos (by positivity : 0 < (h : ℝ) / ((n : ℝ) + (h : ℝ)))]
        have hfrac : (h : ℝ) / ((n : ℝ) + (h : ℝ)) ≤ 3 * (h : ℝ) / X := by
          rw [div_le_div_iff₀ (by positivity) hXpos]
          nlinarith [hrange.2]
        have hexp := abs_exp_sub_one_le_two_mul (by rw [abs_neg]; exact hv.trans hlam)
        rw [abs_neg] at hexp
        calc
          (h : ℝ) / ((n : ℝ) + (h : ℝ)) * |Real.exp (-v) - 1|
            ≤ (3 * (h : ℝ) / X) * (2 * |v|) :=
              mul_le_mul hfrac hexp (abs_nonneg _) (by positivity)
          _ = 6 * (h : ℝ) / X * |v| := by ring
      have hz_half : |z| ≤ 1 / 2 := by
        have h1 : 6 * (h : ℝ) / X ≤ 1 / 4 := by
          rw [div_le_div_iff₀ hXpos (by norm_num)]; linarith
        calc
          |z| ≤ 6 * (h : ℝ) / X * |v| := hz_abs
          _ ≤ (1 / 4) * (1 / 2) := mul_le_mul h1 (hv.trans hlam) (abs_nonneg _) (by norm_num)
          _ ≤ 1 / 2 := by norm_num
      have hlog_z : |Real.log (1 + z)| ≤ 2 * |z| := by
        have h1z : 1 / 2 ≤ 1 + z := by linarith [(abs_le.mp hz_half).1]
        have hup : Real.log (1 + z) ≤ 2 * |z| := by
          have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + z)
          have h2 := le_abs_self z
          linarith [abs_nonneg z]
        have hlo : -(2 * |z|) ≤ Real.log (1 + z) := by
          have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + z)
          have h2 : 1 - (1 + z)⁻¹ = z / (1 + z) := by
            field_simp [(by linarith : 1 + z ≠ 0)]; ring
          have h3 : -(2 * |z|) ≤ z / (1 + z) := by
            rw [le_div_iff₀ (by linarith : 0 < 1 + z)]
            have h4 := neg_le_abs z
            nlinarith [abs_nonneg z]
          linarith
        exact abs_le.mpr ⟨hlo, hup⟩
      calc
        |Real.log (1 + z)| ≤ 2 * |z| := hlog_z
        _ ≤ 2 * (6 * (h : ℝ) / X * |v|) := by linarith
        _ ≤ 2 * (6 * (h : ℝ) / X * (1 / (24 * X))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by positivity)) zero_le_two
        _ = (h : ℝ) / (2 * X ^ 2) := by field_simp [hXpos.ne']; ring
    have hint1 : Integrable (fun v : ℝ =>
        W (v + Real.log ((n : ℝ) / X)) * boxcarConv m ρ v * boxcarConv m ρ (Real.log (q v))) := by
      refine ((boxcarConv_integrable (m := m) (by omega) hρ).const_mul (1 / (2 * ρ))).mono' ?_
        (Filter.Eventually.of_forall fun v => ?_)
      · have hcW : Continuous (fun v : ℝ => W (v + Real.log ((n : ℝ) / X))) :=
          (smoothBump_continuous r (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)).comp
            (continuous_id.add continuous_const)
        have hcq : Continuous (fun v : ℝ => boxcarConv m ρ (Real.log (q v))) :=
          (boxcarConv_continuous hm hρ).comp
            (((continuous_const.mul Real.continuous_exp).add continuous_const).div_const _ |>.log
              fun v => ne_of_gt (by change 0 < ((n : ℝ) * Real.exp v + (h : ℝ)) / ((n + h : ℕ) : ℝ); positivity))
        exact ((hcW.mul (boxcarConv_continuous hm hρ)).mul hcq).aestronglyMeasurable
      · have hWb : 0 ≤ W (v + Real.log ((n : ℝ) / X)) ∧ W (v + Real.log ((n : ℝ) / X)) ≤ 1 :=
          smoothBump_bounds (r + 1) hρW 0 (Real.log 2) (v + Real.log ((n : ℝ) / X))
        have hbc1 : 0 ≤ boxcarConv m ρ v := boxcarConv_nonneg (m := m) (by omega) hρ v
        have hbc2 : 0 ≤ boxcarConv m ρ (Real.log (q v)) := boxcarConv_nonneg (m := m) (by omega) hρ _
        have hnn : 0 ≤ W (v + Real.log ((n : ℝ) / X)) * boxcarConv m ρ v * boxcarConv m ρ (Real.log (q v)) :=
          mul_nonneg (mul_nonneg hWb.1 hbc1) hbc2
        rw [Real.norm_of_nonneg hnn]
        have h1 := boxcarConv_le_inv (m := m) (by omega) hρ (Real.log (q v))
        calc
          W (v + Real.log ((n : ℝ) / X)) * boxcarConv m ρ v * boxcarConv m ρ (Real.log (q v))
            ≤ 1 * boxcarConv m ρ v * (1 / (2 * ρ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hWb.2 hbc1) h1 hbc2 (by linarith)
          _ = (1 / (2 * ρ)) * boxcarConv m ρ v := by ring
    have hint2 : Integrable (fun v : ℝ => W (Real.log ((n : ℝ) / X)) * (boxcarConv m ρ v) ^ 2) := by
      refine ((boxcarConv_integrable (m := m) (by omega) hρ).const_mul (1 / (2 * ρ))).mono' ?_
        (Filter.Eventually.of_forall fun v => ?_)
      · exact (continuous_const.mul ((boxcarConv_continuous hm hρ).pow 2)).aestronglyMeasurable
      · have hWb : 0 ≤ W (Real.log ((n : ℝ) / X)) ∧ W (Real.log ((n : ℝ) / X)) ≤ 1 :=
          smoothBump_bounds (r + 1) hρW 0 (Real.log 2) (Real.log ((n : ℝ) / X))
        have hbc1 : 0 ≤ boxcarConv m ρ v := boxcarConv_nonneg (m := m) (by omega) hρ v
        rw [Real.norm_of_nonneg (mul_nonneg hWb.1 (sq_nonneg _)), sq]
        have h1 := boxcarConv_le_inv (m := m) (by omega) hρ v
        calc
          W (Real.log ((n : ℝ) / X)) * (boxcarConv m ρ v * boxcarConv m ρ v)
            ≤ 1 * ((1 / (2 * ρ)) * boxcarConv m ρ v) :=
              mul_le_mul hWb.2 (mul_le_mul_of_nonneg_right h1 hbc1) (mul_nonneg hbc1 hbc1) zero_le_one
          _ = (1 / (2 * ρ)) * boxcarConv m ρ v := one_mul _
    have hpull : W (Real.log ((n : ℝ) / X)) * cΦ =
        ∫ v : ℝ, W (Real.log ((n : ℝ) / X)) * (boxcarConv m ρ v) ^ 2 :=
      (integral_const_mul _ _).symm
    rw [hpull, ← integral_sub hint1 hint2]
    have hpt : ∀ v : ℝ,
        ‖W (v + Real.log ((n : ℝ) / X)) * boxcarConv m ρ v * boxcarConv m ρ (Real.log (q v)) -
          W (Real.log ((n : ℝ) / X)) * (boxcarConv m ρ v) ^ 2‖ ≤
        ((m : ℝ) * ((r + 1 : ℕ) : ℝ) / (2 * δ) + 192 * (m : ℝ) ^ 2 * (h : ℝ)) *
          boxcarConv m ρ v := by
      intro v
      rw [Real.norm_eq_abs]
      by_cases hv : |v| ≤ 1 / (24 * X)
      · have hsplit :
            W (v + Real.log ((n : ℝ) / X)) * boxcarConv m ρ v * boxcarConv m ρ (Real.log (q v)) -
              W (Real.log ((n : ℝ) / X)) * (boxcarConv m ρ v) ^ 2 =
            (W (v + Real.log ((n : ℝ) / X)) - W (Real.log ((n : ℝ) / X))) *
              boxcarConv m ρ (Real.log (q v)) * boxcarConv m ρ v +
            W (Real.log ((n : ℝ) / X)) * (boxcarConv m ρ (Real.log (q v)) - boxcarConv m ρ v) *
              boxcarConv m ρ v := by ring
        rw [hsplit]
        have htri := abs_add_le
          ((W (v + Real.log ((n : ℝ) / X)) - W (Real.log ((n : ℝ) / X))) *
            boxcarConv m ρ (Real.log (q v)) * boxcarConv m ρ v)
          (W (Real.log ((n : ℝ) / X)) * (boxcarConv m ρ (Real.log (q v)) - boxcarConv m ρ v) *
            boxcarConv m ρ v)
        have hbc_nn := boxcarConv_nonneg (m := m) (by omega) hρ v
        have hbcq_nn := boxcarConv_nonneg (m := m) (by omega) hρ (Real.log (q v))
        have h1 : |(W (v + Real.log ((n : ℝ) / X)) - W (Real.log ((n : ℝ) / X))) *
            boxcarConv m ρ (Real.log (q v)) * boxcarConv m ρ v| ≤
            ((m : ℝ) * ((r + 1 : ℕ) : ℝ) / (2 * δ)) * boxcarConv m ρ v := by
          rw [abs_mul, abs_mul, abs_of_nonneg hbcq_nn, abs_of_nonneg hbc_nn]
          have hWl := (hW_lip v).trans (mul_le_mul_of_nonneg_left hv (by positivity))
          have hinv := boxcarConv_le_inv (m := m) (by omega) hρ (Real.log (q v))
          have hinv_eq : 1 / (2 * ρ) = 12 * X * (m : ℝ) := by
            dsimp [ρ]; field_simp [hmpos.ne', hXpos.ne']; ring
          rw [hinv_eq] at hinv
          have hprod : ((r + 1 : ℕ) : ℝ) / δ * (1 / (24 * X)) * (12 * X * (m : ℝ)) =
              (m : ℝ) * ((r + 1 : ℕ) : ℝ) / (2 * δ) := by
            field_simp [hδ.ne', hXpos.ne']; ring
          refine mul_le_mul_of_nonneg_right ?_ hbc_nn
          calc
            |W (v + Real.log ((n : ℝ) / X)) - W (Real.log ((n : ℝ) / X))| *
                boxcarConv m ρ (Real.log (q v))
              ≤ (((r + 1 : ℕ) : ℝ) / δ * (1 / (24 * X))) * (12 * X * (m : ℝ)) :=
                mul_le_mul hWl hinv hbcq_nn (by positivity)
            _ = (m : ℝ) * ((r + 1 : ℕ) : ℝ) / (2 * δ) := hprod
        have h2 : |W (Real.log ((n : ℝ) / X)) * (boxcarConv m ρ (Real.log (q v)) - boxcarConv m ρ v) *
            boxcarConv m ρ v| ≤ (192 * (m : ℝ) ^ 2 * (h : ℝ)) * boxcarConv m ρ v := by
          rw [abs_mul, abs_mul, abs_of_nonneg hbc_nn]
          have hWb : 0 ≤ W (Real.log ((n : ℝ) / X)) ∧ W (Real.log ((n : ℝ) / X)) ≤ 1 :=
            smoothBump_bounds (r + 1) hρW 0 (Real.log 2) (Real.log ((n : ℝ) / X))
          have hW1 : |W (Real.log ((n : ℝ) / X))| ≤ 1 := by rw [abs_of_nonneg hWb.1]; exact hWb.2
          have hlip := boxcarConv_lipschitz hm hρ (Real.log (q v)) v
          have hlq := hlogq v hv
          have hcoeff : 1 / (2 * ρ ^ 2) * ((h : ℝ) / (2 * X ^ 2)) = 144 * (m : ℝ) ^ 2 * (h : ℝ) := by
            dsimp [ρ]; field_simp [hmpos.ne', hXpos.ne']; ring
          have hlip' : |boxcarConv m ρ (Real.log (q v)) - boxcarConv m ρ v| ≤
              192 * (m : ℝ) ^ 2 * (h : ℝ) := by
            calc
              |boxcarConv m ρ (Real.log (q v)) - boxcarConv m ρ v|
                ≤ (1 / (2 * ρ ^ 2)) * ((h : ℝ) / (2 * X ^ 2)) :=
                  hlip.trans (mul_le_mul_of_nonneg_left hlq (by positivity))
              _ = 144 * (m : ℝ) ^ 2 * (h : ℝ) := hcoeff
              _ ≤ 192 * (m : ℝ) ^ 2 * (h : ℝ) := by nlinarith [sq_nonneg (m : ℝ)]
          refine mul_le_mul_of_nonneg_right ?_ hbc_nn
          calc
            |W (Real.log ((n : ℝ) / X))| * |boxcarConv m ρ (Real.log (q v)) - boxcarConv m ρ v|
              ≤ 1 * (192 * (m : ℝ) ^ 2 * (h : ℝ)) :=
                mul_le_mul hW1 hlip' (abs_nonneg _) zero_le_one
            _ = 192 * (m : ℝ) ^ 2 * (h : ℝ) := one_mul _
        linarith
      · have hv0 : boxcarConv m ρ v = 0 :=
          boxcarConv_eq_zero_of_abs_gt (m := m) (by omega) hρ (by rw [hmρ]; exact lt_of_not_ge hv)
        simp [hv0]
    have hsub_int : Integrable (fun v : ℝ =>
        W (v + Real.log ((n : ℝ) / X)) * boxcarConv m ρ v * boxcarConv m ρ (Real.log (q v)) -
          W (Real.log ((n : ℝ) / X)) * (boxcarConv m ρ v) ^ 2) volume := hint1.sub hint2
    calc
      |∫ v : ℝ, (W (v + Real.log ((n : ℝ) / X)) * boxcarConv m ρ v * boxcarConv m ρ (Real.log (q v)) -
          W (Real.log ((n : ℝ) / X)) * (boxcarConv m ρ v) ^ 2)|
        ≤ ∫ v : ℝ, ‖W (v + Real.log ((n : ℝ) / X)) * boxcarConv m ρ v * boxcarConv m ρ (Real.log (q v)) -
          W (Real.log ((n : ℝ) / X)) * (boxcarConv m ρ v) ^ 2‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ v : ℝ, ((m : ℝ) * ((r + 1 : ℕ) : ℝ) / (2 * δ) + 192 * (m : ℝ) ^ 2 * (h : ℝ)) *
            boxcarConv m ρ v :=
          integral_mono hsub_int.norm ((boxcarConv_integrable (m := m) (by omega) hρ).const_mul _) hpt
      _ = (m : ℝ) * ((r + 1 : ℕ) : ℝ) / (2 * δ) + 192 * (m : ℝ) ^ 2 * (h : ℝ) := by
          rw [integral_const_mul, boxcarConv_integral_eq_one (m := m) (by omega) hρ, mul_one]
  · -- Outside `[X/3, 4X]`: both terms are 0!
    simp only [hrange, ↓reduceIte]
    have hW0 : W (Real.log ((n : ℝ) / X)) = 0 := by
      refine hsuppW _ ?_
      simp only [Set.mem_Icc, not_and_or, not_le]
      by_cases hhi : 4 * X < (n : ℝ)
      · right
        have he3 : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
        have hgt : Real.exp 1 < (n : ℝ) / X := by
          rw [lt_div_iff₀ hXpos]; nlinarith
        have hlog := Real.log_lt_log (Real.exp_pos 1) hgt
        rwa [Real.log_exp] at hlog
      · left
        have hlo : (n : ℝ) < X / 3 := by
          by_contra hle
          exact hrange ⟨le_of_not_gt hhi, le_of_not_gt hle⟩
        have hlt : (n : ℝ) / X < Real.exp (-1 / 4 : ℝ) := by
          have h1 : (n : ℝ) / X < 1 / 3 := by rw [div_lt_div_iff₀ hXpos (by norm_num)]; linarith
          have h2 : (1 / 3 : ℝ) < Real.exp (-1 / 4 : ℝ) := by
            have := Real.add_one_le_exp (-1 / 4 : ℝ)
            linarith
          linarith
        have hlog := Real.log_lt_log (by positivity) hlt
        rwa [Real.log_exp] at hlog
    have hint0 : ∀ u : ℝ, W u * boxcarConv m ρ (Real.log (X * Real.exp u / (n : ℝ))) *
        boxcarConv m ρ (Real.log ((X * Real.exp u + (h : ℝ)) / ((n + h : ℕ) : ℝ))) = 0 := by
      intro u
      by_cases hu : u ∈ Set.Icc (-1 / 4 : ℝ) 1
      · suffices boxcarConv m ρ (Real.log (X * Real.exp u / (n : ℝ))) = 0 by simp [this]
        refine boxcarConv_eq_zero_of_abs_gt (m := m) (by omega) hρ ?_
        rw [hmρ]
        have hXeu_le : X * Real.exp u ≤ 3 * X := by
          have he1 : Real.exp u ≤ Real.exp 1 := Real.exp_le_exp.mpr hu.2
          have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
          nlinarith
        have hXeu_ge : X / 2 ≤ X * Real.exp u := by
          have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 4 : ℝ) := by
            have := Real.add_one_le_exp (-1 / 4 : ℝ); linarith
          have h2 : Real.exp (-1 / 4 : ℝ) ≤ Real.exp u := Real.exp_le_exp.mpr hu.1
          nlinarith
        by_cases hhi : 4 * X < (n : ℝ)
        · have hdiv : X * Real.exp u / (n : ℝ) < 3 / 4 := by
            rw [div_lt_div_iff₀ hnpos (by norm_num)]; linarith
          have hlog : Real.log (X * Real.exp u / (n : ℝ)) < -1 / 4 := by
            have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < X * Real.exp u / (n : ℝ))
            linarith
          have habs := neg_le_abs (Real.log (X * Real.exp u / (n : ℝ)))
          have hsmall : 1 / (24 * X) < 1 / 4 := by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        · have hlo : (n : ℝ) < X / 3 := by
            by_contra hle; exact hrange ⟨le_of_not_gt hhi, le_of_not_gt hle⟩
          have hdiv : 3 / 2 < X * Real.exp u / (n : ℝ) := by
            rw [div_lt_div_iff₀ (by norm_num) hnpos]; linarith
          have hlog : 1 / 4 < Real.log (X * Real.exp u / (n : ℝ)) := by
            have h1 := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < X * Real.exp u / (n : ℝ))
            have h2 : (X * Real.exp u / (n : ℝ))⁻¹ < 2 / 3 := by
              rw [inv_lt_comm₀ (by positivity) (by norm_num)]; norm_num; linarith
            linarith
          have habs := le_abs_self (Real.log (X * Real.exp u / (n : ℝ)))
          have hsmall : 1 / (24 * X) < 1 / 4 := by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
      · simp [hsuppW u hu]
    simp_rw [hint0]
    rw [integral_zero, hW0, zero_mul, sub_zero, abs_zero]

/-- Physical-space dyadic pair approximation: expresses the `W`-weighted truncated Liouville
correlation sum in terms of `I_phys / cΦ`. -/
lemma pair_phys_approx {r m K h : ℕ} {δ X : ℝ}
    (hr : 1 ≤ r) (hm : 2 ≤ m) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hh : 1 ≤ h) (hX : 24 * (h : ℝ) ≤ X) :
    let ρ : ℝ := 1 / (24 * X * (m : ℝ))
    let W : ℝ → ℝ := smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)
    let cΦ : ℝ := ∫ v : ℝ, (boxcarConv m ρ v) ^ 2
    let I_phys : ℝ := ∫ u : ℝ, W u *
      smoothTruncLiouville K m ρ (X * Real.exp u) *
      smoothTruncLiouville K m ρ (X * Real.exp u + (h : ℝ))
    12 * X ≤ cΦ ∧
    |(∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, W (Real.log ((n : ℝ) / X)) *
        (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ)) - I_phys / cΦ| ≤
      (m : ℝ) * ((r + 1 : ℕ) : ℝ) / δ + 100 * (m : ℝ) ^ 2 * (h : ℝ) := by
  intro ρ W cΦ I_phys
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hXpos : 0 < X := by linarith
  have hX24 : 24 ≤ X := by linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hmρ : (m : ℝ) * ρ = 1 / (24 * X) := by dsimp [ρ]; field_simp [hmpos.ne', hXpos.ne']
  have hρW : 0 < δ / ((r + 1 : ℕ) : ℝ) := by positivity
  have hsuppW : ∀ u : ℝ, u ∉ Set.Icc (-1 / 4 : ℝ) 1 → W u = 0 := by
    intro u hu
    simp only [Set.mem_Icc, not_and_or, not_le] at hu
    have hmul : ((r + 1 : ℕ) : ℝ) * (δ / ((r + 1 : ℕ) : ℝ)) = δ := by field_simp
    rcases hu with hlt | hgt
    · exact smoothBump_eq_zero_of_lt (r + 1) hρW (by rw [hmul]; linarith)
    · have hlog2 : Real.log 2 ≤ 3 / 4 := by have := Real.log_two_lt_d9; linarith
      exact smoothBump_eq_zero_of_gt (r + 1) hρW (by rw [hmul]; linarith)
  have hcΦ_ge : 12 * X ≤ cΦ := by
    have h1 := boxcarConv_sq_integral_pos (by omega : 1 ≤ m) hρ
    have h2 : 1 / (2 * (m : ℝ) * ρ) = 12 * X := by
      rw [mul_assoc, hmρ]; field_simp [hXpos.ne']; ring
    linarith
  have hcΦ_pos : 0 < cΦ := by linarith
  refine ⟨hcΦ_ge, ?_⟩
  -- Rewrite I_phys as a finite double sum over `n₁, n₂ ∈ Icc 1 N_big` with `N_big := ⌊4 * X⌋₊ + h`
  let N₁ : ℕ := ⌊4 * X⌋₊
  let N₂ : ℕ := ⌊4 * X⌋₊ + h
  have hN_bound : ∀ u ∈ Set.Icc (-1 / 4 : ℝ) 1,
      ⌊X * Real.exp u * Real.exp ((m : ℝ) * ρ)⌋₊ ≤ N₁ ∧
      ⌊(X * Real.exp u + (h : ℝ)) * Real.exp ((m : ℝ) * ρ)⌋₊ ≤ N₂ := by
    intro u hu
    have he1 : Real.exp u ≤ Real.exp 1 := Real.exp_le_exp.mpr hu.2
    have he3 : Real.exp 1 ≤ 2.72 := by have := Real.exp_one_lt_d9; linarith
    have heu : Real.exp u ≤ 2.72 := he1.trans he3
    have hlam : (m : ℝ) * ρ ≤ 1 / 24 := by
      rw [hmρ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have helam : Real.exp ((m : ℝ) * ρ) ≤ 1.1 := by
      have h1 := exp_sub_one_le_two_mul (t := (m : ℝ) * ρ) (by positivity) (by linarith)
      linarith
    have hprod1 : X * Real.exp u * Real.exp ((m : ℝ) * ρ) ≤ 3.5 * X := by
      calc
        X * Real.exp u * Real.exp ((m : ℝ) * ρ)
          ≤ (X * 2.72) * 1.1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left heu hXpos.le) helam (Real.exp_pos _).le (by positivity)
        _ ≤ 3.5 * X := by linarith
    have hprod2 : (X * Real.exp u + (h : ℝ)) * Real.exp ((m : ℝ) * ρ) ≤ 4 * X + (h : ℝ) := by
      have hhh : (h : ℝ) * Real.exp ((m : ℝ) * ρ) ≤ (h : ℝ) + 0.1 * X := by
        calc
          (h : ℝ) * Real.exp ((m : ℝ) * ρ) ≤ (h : ℝ) * 1.1 :=
            mul_le_mul_of_nonneg_left helam (Nat.cast_nonneg h)
          _ ≤ (h : ℝ) + 0.1 * X := by linarith
      rw [add_mul]
      linarith
    constructor
    · exact Nat.floor_mono (by linarith)
    · have hle : ⌊4 * X + (h : ℝ)⌋₊ ≤ ⌊4 * X⌋₊ + h := by
        rw [Nat.floor_add_natCast (by linarith)]
      exact (Nat.floor_mono hprod2).trans hle
  have hexpand : ∀ u : ℝ,
      W u * smoothTruncLiouville K m ρ (X * Real.exp u) *
        smoothTruncLiouville K m ρ (X * Real.exp u + (h : ℝ)) =
      ∑ n₁ ∈ Finset.Icc 1 N₁,
        (truncLiouville K n₁ : ℝ) * (truncLiouville K (n₁ + h) : ℝ) *
          (W u * boxcarConv m ρ (Real.log (X * Real.exp u / (n₁ : ℝ))) *
            boxcarConv m ρ (Real.log ((X * Real.exp u + (h : ℝ)) / ((n₁ + h : ℕ) : ℝ)))) := by
    intro u
    by_cases hu : u ∈ Set.Icc (-1 / 4 : ℝ) 1
    · obtain ⟨hb1, hb2⟩ := hN_bound u hu
      have hF1 : smoothTruncLiouville K m ρ (X * Real.exp u) =
          ∑ n₁ ∈ Finset.Icc 1 N₁, (truncLiouville K n₁ : ℝ) *
            boxcarConv m ρ (Real.log (X * Real.exp u / (n₁ : ℝ))) := by
        rw [smoothTruncLiouville_eq_sum K m (by positivity)]
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right hb1) fun n₁ hn₁ hnot => ?_
        simp only [Finset.mem_Icc] at hn₁ hnot
        rw [boxcarConv_log_div_eq_zero_of_gt (by omega) hρ (by positivity) (by omega), mul_zero]
      have hF2 : smoothTruncLiouville K m ρ (X * Real.exp u + (h : ℝ)) =
          ∑ n₂ ∈ Finset.Icc 1 N₂, (truncLiouville K n₂ : ℝ) *
            boxcarConv m ρ (Real.log ((X * Real.exp u + (h : ℝ)) / (n₂ : ℝ))) := by
        rw [smoothTruncLiouville_eq_sum K m (by positivity)]
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right hb2) fun n₂ hn₂ hnot => ?_
        simp only [Finset.mem_Icc] at hn₂ hnot
        rw [boxcarConv_log_div_eq_zero_of_gt (by omega) hρ (by positivity) (by omega), mul_zero]
      rw [hF1, Finset.mul_sum, hF2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
      rw [Finset.mul_sum]
      have hn₁1 : 1 ≤ n₁ := (Finset.mem_Icc.mp hn₁).1
      have hn₁N : n₁ ≤ N₁ := (Finset.mem_Icc.mp hn₁).2
      have hmem2 : n₁ + h ∈ Finset.Icc 1 N₂ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_eq_single (n₁ + h)]
      · ring
      · intro n₂ hn₂ hne
        by_cases hz1 : boxcarConv m ρ (Real.log (X * Real.exp u / (n₁ : ℝ))) = 0
        · simp [hz1]
        · by_cases hz2 : boxcarConv m ρ (Real.log ((X * Real.exp u + (h : ℝ)) / (n₂ : ℝ))) = 0
          · simp [hz2]
          · exfalso
            exact hne (pair_support_eq_shift (by omega) hh hX hu hn₁1 (Finset.mem_Icc.mp hn₂).1 hz1 hz2)
      · intro hnot; exact absurd hmem2 hnot
    · simp [hsuppW u hu]
  have hint_term : ∀ n₁ ∈ Finset.Icc 1 N₁, Integrable (fun u : ℝ =>
      (truncLiouville K n₁ : ℝ) * (truncLiouville K (n₁ + h) : ℝ) *
        (W u * boxcarConv m ρ (Real.log (X * Real.exp u / (n₁ : ℝ))) *
          boxcarConv m ρ (Real.log ((X * Real.exp u + (h : ℝ)) / ((n₁ + h : ℕ) : ℝ))))) volume := by
    intro n₁ hn₁
    have hn₁pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hn₁).1; omega : 0 < n₁)
    have hcont : Continuous (fun u : ℝ =>
        (truncLiouville K n₁ : ℝ) * (truncLiouville K (n₁ + h) : ℝ) *
          (W u * boxcarConv m ρ (Real.log (X * Real.exp u / (n₁ : ℝ))) *
            boxcarConv m ρ (Real.log ((X * Real.exp u + (h : ℝ)) / ((n₁ + h : ℕ) : ℝ))))) := by
      have hcW : Continuous W := smoothBump_continuous r (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)
      have hc1 : Continuous (fun u : ℝ => boxcarConv m ρ (Real.log (X * Real.exp u / (n₁ : ℝ)))) :=
        (boxcarConv_continuous hm hρ).comp
          (((continuous_const.mul Real.continuous_exp).div_const _).log
            fun u => ne_of_gt (by change 0 < X * Real.exp u / (n₁ : ℝ); positivity))
      have hc2 : Continuous (fun u : ℝ =>
          boxcarConv m ρ (Real.log ((X * Real.exp u + (h : ℝ)) / ((n₁ + h : ℕ) : ℝ)))) :=
        (boxcarConv_continuous hm hρ).comp
          ((((continuous_const.mul Real.continuous_exp).add continuous_const).div_const _).log
            fun u => ne_of_gt (by change 0 < (X * Real.exp u + (h : ℝ)) / ((n₁ + h : ℕ) : ℝ); positivity))
      exact continuous_const.mul ((hcW.mul hc1).mul hc2)
    have heq : (fun u : ℝ =>
        (truncLiouville K n₁ : ℝ) * (truncLiouville K (n₁ + h) : ℝ) *
          (W u * boxcarConv m ρ (Real.log (X * Real.exp u / (n₁ : ℝ))) *
            boxcarConv m ρ (Real.log ((X * Real.exp u + (h : ℝ)) / ((n₁ + h : ℕ) : ℝ))))) =
        Set.indicator (Set.Icc (-1 / 4 : ℝ) 1) (fun u : ℝ =>
          (truncLiouville K n₁ : ℝ) * (truncLiouville K (n₁ + h) : ℝ) *
            (W u * boxcarConv m ρ (Real.log (X * Real.exp u / (n₁ : ℝ))) *
              boxcarConv m ρ (Real.log ((X * Real.exp u + (h : ℝ)) / ((n₁ + h : ℕ) : ℝ))))) := by
      funext u; by_cases hu : u ∈ Set.Icc (-1 / 4 : ℝ) 1
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu]; simp [hsuppW u hu]
    rw [heq]
    exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
  have hI_eq : I_phys = ∑ n₁ ∈ Finset.Icc 1 N₁,
      (truncLiouville K n₁ : ℝ) * (truncLiouville K (n₁ + h) : ℝ) *
        ∫ u : ℝ, W u * boxcarConv m ρ (Real.log (X * Real.exp u / (n₁ : ℝ))) *
          boxcarConv m ρ (Real.log ((X * Real.exp u + (h : ℝ)) / ((n₁ + h : ℕ) : ℝ))) := by
    dsimp [I_phys]
    simp_rw [hexpand]
    rw [integral_finset_sum' _ hint_term]
    refine Finset.sum_congr rfl fun n₁ _ => integral_const_mul _ _
  have hdiff_cΦ : |(∑ n ∈ Finset.Icc 1 N₁, W (Real.log ((n : ℝ) / X)) *
      (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ)) * cΦ - I_phys| ≤
      4 * X * ((m : ℝ) * ((r + 1 : ℕ) : ℝ) / (2 * δ) + 192 * (m : ℝ) ^ 2 * (h : ℝ)) := by
    rw [hI_eq, Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc
      |∑ n ∈ Finset.Icc 1 N₁,
          (W (Real.log ((n : ℝ) / X)) * (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ) * cΦ -
            (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ) *
              ∫ u : ℝ, W u * boxcarConv m ρ (Real.log (X * Real.exp u / (n : ℝ))) *
                boxcarConv m ρ (Real.log ((X * Real.exp u + (h : ℝ)) / ((n + h : ℕ) : ℝ))))|
        ≤ ∑ n ∈ Finset.Icc 1 N₁,
            |W (Real.log ((n : ℝ) / X)) * (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ) * cΦ -
              (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ) *
                ∫ u : ℝ, W u * boxcarConv m ρ (Real.log (X * Real.exp u / (n : ℝ))) *
                  boxcarConv m ρ (Real.log ((X * Real.exp u + (h : ℝ)) / ((n + h : ℕ) : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 N₁,
            ((m : ℝ) * ((r + 1 : ℕ) : ℝ) / (2 * δ) + 192 * (m : ℝ) ^ 2 * (h : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hfac :
              W (Real.log ((n : ℝ) / X)) * (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ) * cΦ -
                (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ) *
                  ∫ u : ℝ, W u * boxcarConv m ρ (Real.log (X * Real.exp u / (n : ℝ))) *
                    boxcarConv m ρ (Real.log ((X * Real.exp u + (h : ℝ)) / ((n + h : ℕ) : ℝ))) =
              -((truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ)) *
                ((∫ u : ℝ, W u * boxcarConv m ρ (Real.log (X * Real.exp u / (n : ℝ))) *
                    boxcarConv m ρ (Real.log ((X * Real.exp u + (h : ℝ)) / ((n + h : ℕ) : ℝ)))) -
                  W (Real.log ((n : ℝ) / X)) * cΦ) := by ring
          rw [hfac, abs_mul, abs_neg, abs_mul]
          have hc1 := abs_truncLiouville_le_one K (by omega : 0 < n)
          have hc2 := abs_truncLiouville_le_one K (by omega : 0 < n + h)
          have hprod1 : |(truncLiouville K n : ℝ)| * |(truncLiouville K (n + h) : ℝ)| ≤ 1 := by
            nlinarith [abs_nonneg (truncLiouville K n : ℝ), abs_nonneg (truncLiouville K (n + h) : ℝ)]
          have hd := diag_term_approx (r := r) hr hm hδ hδ4 hh hX hn1
          have hd' : |(∫ u : ℝ, W u * boxcarConv m ρ (Real.log (X * Real.exp u / (n : ℝ))) *
              boxcarConv m ρ (Real.log ((X * Real.exp u + (h : ℝ)) / ((n + h : ℕ) : ℝ)))) -
              W (Real.log ((n : ℝ) / X)) * cΦ| ≤
              (m : ℝ) * ((r + 1 : ℕ) : ℝ) / (2 * δ) + 192 * (m : ℝ) ^ 2 * (h : ℝ) := by
            refine hd.trans ?_
            split_ifs
            · exact le_rfl
            · positivity
          calc
            |(truncLiouville K n : ℝ)| * |(truncLiouville K (n + h) : ℝ)| *
                |(∫ u : ℝ, W u * boxcarConv m ρ (Real.log (X * Real.exp u / (n : ℝ))) *
                    boxcarConv m ρ (Real.log ((X * Real.exp u + (h : ℝ)) / ((n + h : ℕ) : ℝ)))) -
                  W (Real.log ((n : ℝ) / X)) * cΦ|
              ≤ 1 * ((m : ℝ) * ((r + 1 : ℕ) : ℝ) / (2 * δ) + 192 * (m : ℝ) ^ 2 * (h : ℝ)) :=
                mul_le_mul hprod1 hd' (abs_nonneg _) zero_le_one
            _ = _ := one_mul _
      _ = (N₁ : ℝ) * ((m : ℝ) * ((r + 1 : ℕ) : ℝ) / (2 * δ) + 192 * (m : ℝ) ^ 2 * (h : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ 4 * X * ((m : ℝ) * ((r + 1 : ℕ) : ℝ) / (2 * δ) + 192 * (m : ℝ) ^ 2 * (h : ℝ)) := by
          exact mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (by positivity)
  have hdiv_eq :
      |(∑ n ∈ Finset.Icc 1 N₁, W (Real.log ((n : ℝ) / X)) *
        (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ)) - I_phys / cΦ| =
      |(∑ n ∈ Finset.Icc 1 N₁, W (Real.log ((n : ℝ) / X)) *
        (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ)) * cΦ - I_phys| / cΦ := by
    have hrew : (∑ n ∈ Finset.Icc 1 N₁, W (Real.log ((n : ℝ) / X)) *
        (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ)) - I_phys / cΦ =
        ((∑ n ∈ Finset.Icc 1 N₁, W (Real.log ((n : ℝ) / X)) *
          (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ)) * cΦ - I_phys) / cΦ := by
      field_simp [hcΦ_pos.ne']
    rw [hrew, abs_div, abs_of_pos hcΦ_pos]
  rw [hdiv_eq]
  have hhalf : (m : ℝ) * ((r + 1 : ℕ) : ℝ) / (2 * δ) = ((m : ℝ) * ((r + 1 : ℕ) : ℝ) / δ) / 2 := by ring
  calc
    |(∑ n ∈ Finset.Icc 1 N₁, W (Real.log ((n : ℝ) / X)) *
        (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ)) * cΦ - I_phys| / cΦ
      ≤ (4 * X * ((m : ℝ) * ((r + 1 : ℕ) : ℝ) / (2 * δ) + 192 * (m : ℝ) ^ 2 * (h : ℝ))) / (12 * X) :=
        div_le_div₀ (by positivity) hdiff_cΦ (by positivity) hcΦ_ge
    _ = ((m : ℝ) * ((r + 1 : ℕ) : ℝ) / (2 * δ) + 192 * (m : ℝ) ^ 2 * (h : ℝ)) / 3 := by
        field_simp [hXpos.ne']; ring
    _ ≤ (m : ℝ) * ((r + 1 : ℕ) : ℝ) / δ + 100 * (m : ℝ) ^ 2 * (h : ℝ) := by
        rw [hhalf]
        have h1 : 0 ≤ (m : ℝ) * ((r + 1 : ℕ) : ℝ) / δ := by positivity
        have h2 : 0 ≤ (m : ℝ) ^ 2 * (h : ℝ) := by positivity
        linarith

/-- Unsmoothing the `W`-weighted dyadic sum to the sharp dyadic interval `(⌊X⌋, ⌊2X⌋]`. -/
lemma unsmooth_dyadic_sum {r K h : ℕ} {δ X : ℝ}
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hX : 4 ≤ X) :
    let W : ℝ → ℝ := smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)
    |(∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ)) -
      (∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, W (Real.log ((n : ℝ) / X)) *
        (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ))| ≤
      20 * δ * X + 8 := by
  intro W
  have hXpos : 0 < X := by linarith
  have hρW : 0 < δ / ((r + 1 : ℕ) : ℝ) := by positivity
  have hmul : ((r + 1 : ℕ) : ℝ) * (δ / ((r + 1 : ℕ) : ℝ)) = δ := by field_simp
  have hsub : Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ ⊆ Finset.Icc 1 ⌊4 * X⌋₊ := by
    intro n hn
    simp only [Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢
    have hfl1 : 1 ≤ ⌊X⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
    have hfl2 : ⌊2 * X⌋₊ ≤ ⌊4 * X⌋₊ := Nat.floor_mono (by linarith)
    omega
  have hrew : ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ) =
      ∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
        (if n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ then (1 : ℝ) else 0) *
          (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ) := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn => by simp [hn]
    · intro n _ hnot; simp [hnot]
  rw [hrew, ← Finset.sum_sub_distrib]
  -- Boundary shells where `(1_{(X, 2X]} - W(log(n/X))) ≠ 0`
  let B₁ := Finset.Icc ⌊X * Real.exp (-δ)⌋₊ (⌊X * Real.exp δ⌋₊ + 1)
  let B₂ := Finset.Icc ⌊2 * X * Real.exp (-δ)⌋₊ (⌊2 * X * Real.exp δ⌋₊ + 1)
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
      |(if n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ then (1 : ℝ) else 0) *
          (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ) -
        W (Real.log ((n : ℝ) / X)) * (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ)| ≤
      (if n ∈ B₁ then (1 : ℝ) else 0) + (if n ∈ B₂ then (1 : ℝ) else 0) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hfac :
        (if n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ then (1 : ℝ) else 0) *
            (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ) -
          W (Real.log ((n : ℝ) / X)) * (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ) =
        ((if n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ then (1 : ℝ) else 0) - W (Real.log ((n : ℝ) / X))) *
          ((truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ)) := by ring
    rw [hfac, abs_mul, abs_mul]
    have hc1 := abs_truncLiouville_le_one K (by omega : 0 < n)
    have hc2 := abs_truncLiouville_le_one K (by omega : 0 < n + h)
    have hprod1 : |(truncLiouville K n : ℝ)| * |(truncLiouville K (n + h) : ℝ)| ≤ 1 := by
      nlinarith [abs_nonneg (truncLiouville K n : ℝ), abs_nonneg (truncLiouville K (n + h) : ℝ)]
    have hWb := smoothBump_bounds (r + 1) hρW 0 (Real.log 2) (Real.log ((n : ℝ) / X))
    have hdiff1 : |(if n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ then (1 : ℝ) else 0) - W (Real.log ((n : ℝ) / X))| ≤ 1 := by
      split_ifs
      · rw [abs_of_nonneg (by linarith [hWb.2])]; linarith [hWb.1]
      · rw [zero_sub, abs_neg, abs_of_nonneg hWb.1]; exact hWb.2
    by_cases hb1 : n ∈ B₁
    · simp only [hb1, ↓reduceIte]
      have : 0 ≤ (if n ∈ B₂ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      nlinarith [abs_nonneg ((if n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ then (1 : ℝ) else 0) - W (Real.log ((n : ℝ) / X)))]
    · by_cases hb2 : n ∈ B₂
      · simp only [hb2, ↓reduceIte]
        have : 0 ≤ (if n ∈ B₁ then (1 : ℝ) else 0) := by simp [hb1]
        nlinarith [abs_nonneg ((if n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ then (1 : ℝ) else 0) - W (Real.log ((n : ℝ) / X)))]
      · simp only [hb1, hb2, ↓reduceIte, add_zero]
        -- Outside both boundary shells, `1_{(X, 2X]} = W (log (n/X))`!
        suffices h0 : (if n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ then (1 : ℝ) else 0) = W (Real.log ((n : ℝ) / X)) by
          rw [h0, sub_self, abs_zero, zero_mul]
        simp only [B₁, B₂, Finset.mem_Icc, not_and_or, not_le] at hb1 hb2
        have hlt_exp1 : (n : ℝ) < X * Real.exp (-δ) → ¬ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ ∧ W (Real.log ((n : ℝ) / X)) = 0 := by
          intro hlt
          have h1 : (n : ℝ) < X := by
            have : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            nlinarith
          have hnot : n ∉ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ := by
            simp only [Finset.mem_Ioc, not_and_or, not_lt]
            left; exact Nat.le_floor h1.le
          have hlog : Real.log ((n : ℝ) / X) < -δ := by
            have hd : (n : ℝ) / X < Real.exp (-δ) := (div_lt_iff₀ hXpos).mpr (by linarith)
            have := Real.log_lt_log (by positivity) hd
            rwa [Real.log_exp] at this
          refine ⟨hnot, smoothBump_eq_zero_of_lt (r + 1) hρW (by rw [hmul]; linarith)⟩
        have hgt_exp2 : 2 * X * Real.exp δ < (n : ℝ) → ¬ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ ∧ W (Real.log ((n : ℝ) / X)) = 0 := by
          intro hgt
          have h1 : 2 * X < (n : ℝ) := by
            have : 1 ≤ Real.exp δ := Real.one_le_exp hδ.le
            nlinarith
          have hnot : n ∉ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ := by
            simp only [Finset.mem_Ioc, not_and_or, not_le]
            right; exact (Nat.floor_lt (by linarith)).mpr h1
          have hlog : Real.log 2 + δ < Real.log ((n : ℝ) / X) := by
            have hd : 2 * Real.exp δ < (n : ℝ) / X := by
              rw [lt_div_iff₀ hXpos]; linarith
            have := Real.log_lt_log (by positivity) hd
            rwa [Real.log_mul (by norm_num) (Real.exp_pos δ).ne', Real.log_exp] at this
          refine ⟨hnot, smoothBump_eq_zero_of_gt (r + 1) hρW (by rw [hmul]; linarith)⟩
        rcases hb1 with hlo1 | hhi1
        · have hlt : (n : ℝ) < X * Real.exp (-δ) :=
            lt_of_lt_of_le (Nat.cast_lt.mpr hlo1) (Nat.floor_le (by positivity))
          obtain ⟨hnot, hW0⟩ := hlt_exp1 hlt
          simp [hnot, hW0]
        · rcases hb2 with hlo2 | hhi2
          · -- `X * exp δ < n < 2 * X * exp (-δ)` ⇒ inside `(⌊X⌋, ⌊2X⌋]` AND `W = 1`!
            have hge1 : X * Real.exp δ < (n : ℝ) := by
              have h1 : ⌊X * Real.exp δ⌋₊ + 1 < n := hhi1
              have h2 : X * Real.exp δ < (⌊X * Real.exp δ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
              have h3 : ((⌊X * Real.exp δ⌋₊ + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast h1
              push_cast at h3; linarith
            have hle2 : (n : ℝ) < 2 * X * Real.exp (-δ) :=
              lt_of_lt_of_le (Nat.cast_lt.mpr hlo2) (Nat.floor_le (by positivity))
            have hmem : n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ := by
              simp only [Finset.mem_Ioc]
              have h1 : X < (n : ℝ) := by
                have : 1 ≤ Real.exp δ := Real.one_le_exp hδ.le; nlinarith
              have h2 : (n : ℝ) ≤ 2 * X := by
                have : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith); nlinarith
              exact ⟨(Nat.floor_lt (by linarith)).mpr h1, Nat.le_floor h2⟩
            have hlog1 : δ ≤ Real.log ((n : ℝ) / X) := by
              have hd : Real.exp δ ≤ (n : ℝ) / X := (le_div_iff₀ hXpos).mpr (by linarith)
              have := Real.log_le_log (Real.exp_pos δ) hd
              rwa [Real.log_exp] at this
            have hlog2 : Real.log ((n : ℝ) / X) ≤ Real.log 2 - δ := by
              have hd : (n : ℝ) / X ≤ 2 * Real.exp (-δ) := (div_le_iff₀ hXpos).mpr (by linarith)
              have := Real.log_le_log (by positivity) hd
              rwa [Real.log_mul (by norm_num) (Real.exp_pos (-δ)).ne', Real.log_exp, ← sub_eq_add_neg] at this
            have hW1 : W (Real.log ((n : ℝ) / X)) = 1 :=
              smoothBump_eq_one (r + 1) hρW (by rw [hmul]; linarith) (by rw [hmul]; linarith)
            simp [hmem, hW1]
          · have hgt : 2 * X * Real.exp δ < (n : ℝ) := by
              have h2 : 2 * X * Real.exp δ < (⌊2 * X * Real.exp δ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
              have h3 : ((⌊2 * X * Real.exp δ⌋₊ + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hhi2
              push_cast at h3; linarith
            obtain ⟨hnot, hW0⟩ := hgt_exp2 hgt
            simp [hnot, hW0]
  have hB1 : (B₁.card : ℝ) ≤ 3 * δ * X + 4 := by
    dsimp [B₁]
    rw [Nat.card_Icc]
    have h1 : (⌊X * Real.exp δ⌋₊ + 1 + 1 - ⌊X * Real.exp (-δ)⌋₊ : ℕ) ≤
        ⌊X * Real.exp δ⌋₊ - ⌊X * Real.exp (-δ)⌋₊ + 2 := by omega
    have hle : ⌊X * Real.exp (-δ)⌋₊ ≤ ⌊X * Real.exp δ⌋₊ :=
      Nat.floor_mono (by have := Real.exp_le_exp.mpr (by linarith : -δ ≤ δ); nlinarith)
    have hfl_hi : (⌊X * Real.exp δ⌋₊ : ℝ) ≤ X * Real.exp δ := Nat.floor_le (by positivity)
    have hfl_lo : X * Real.exp (-δ) - 1 < (⌊X * Real.exp (-δ)⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (X * Real.exp (-δ)); linarith
    have hexp_hi : Real.exp δ ≤ 1 + 2 * δ := by
      have := exp_sub_one_le_two_mul hδ.le (by linarith); linarith
    have hexp_lo : 1 - δ ≤ Real.exp (-δ) := by
      have := Real.add_one_le_exp (-δ); linarith
    have hcast : ((⌊X * Real.exp δ⌋₊ + 1 + 1 - ⌊X * Real.exp (-δ)⌋₊ : ℕ) : ℝ) ≤
        ((⌊X * Real.exp δ⌋₊ - ⌊X * Real.exp (-δ)⌋₊ + 2 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at hcast
    rw [Nat.cast_sub hle] at hcast
    nlinarith
  have hB2 : (B₂.card : ℝ) ≤ 6 * δ * X + 4 := by
    dsimp [B₂]
    rw [Nat.card_Icc]
    have h1 : (⌊2 * X * Real.exp δ⌋₊ + 1 + 1 - ⌊2 * X * Real.exp (-δ)⌋₊ : ℕ) ≤
        ⌊2 * X * Real.exp δ⌋₊ - ⌊2 * X * Real.exp (-δ)⌋₊ + 2 := by omega
    have hle : ⌊2 * X * Real.exp (-δ)⌋₊ ≤ ⌊2 * X * Real.exp δ⌋₊ :=
      Nat.floor_mono (by have := Real.exp_le_exp.mpr (by linarith : -δ ≤ δ); nlinarith)
    have hfl_hi : (⌊2 * X * Real.exp δ⌋₊ : ℝ) ≤ 2 * X * Real.exp δ := Nat.floor_le (by positivity)
    have hfl_lo : 2 * X * Real.exp (-δ) - 1 < (⌊2 * X * Real.exp (-δ)⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (2 * X * Real.exp (-δ)); linarith
    have hexp_hi : Real.exp δ ≤ 1 + 2 * δ := by
      have := exp_sub_one_le_two_mul hδ.le (by linarith); linarith
    have hexp_lo : 1 - δ ≤ Real.exp (-δ) := by
      have := Real.add_one_le_exp (-δ); linarith
    have hcast : ((⌊2 * X * Real.exp δ⌋₊ + 1 + 1 - ⌊2 * X * Real.exp (-δ)⌋₊ : ℕ) : ℝ) ≤
        ((⌊2 * X * Real.exp δ⌋₊ - ⌊2 * X * Real.exp (-δ)⌋₊ + 2 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at hcast
    rw [Nat.cast_sub hle] at hcast
    nlinarith
  calc
    |∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
        ((if n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ then (1 : ℝ) else 0) *
            (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ) -
          W (Real.log ((n : ℝ) / X)) * (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ))|
      ≤ ∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
          |(if n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ then (1 : ℝ) else 0) *
              (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ) -
            W (Real.log ((n : ℝ) / X)) * (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
          ((if n ∈ B₁ then (1 : ℝ) else 0) + (if n ∈ B₂ then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum hterm
    _ = (∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, if n ∈ B₁ then (1 : ℝ) else 0) +
          (∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, if n ∈ B₂ then (1 : ℝ) else 0) :=
        Finset.sum_add_distrib
    _ ≤ (B₁.card : ℝ) + (B₂.card : ℝ) := by
        rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.sum_const, Finset.sum_const,
          nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
        have h1 : ((Finset.Icc 1 ⌊4 * X⌋₊ ∩ B₁).card : ℝ) ≤ (B₁.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
        have h2 : ((Finset.Icc 1 ⌊4 * X⌋₊ ∩ B₂).card : ℝ) ≤ (B₂.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
        linarith
    _ ≤ 20 * δ * X + 8 := by nlinarith

/-! ### Part 2: Spectral Fubini representation of `I_phys` -/

/-- Exact spectral double-integral representation of `I_phys` via Fubini and contour shift. -/
lemma pair_spectral_fubini {r m K h : ℕ} {η δ_z C_z E δ X : ℝ}
    (hη : 0 < η) (hηu : η ≤ 1 / 16) (hδz : 0 < δ_z)
    (hzero : ∀ z : ℂ, 1 / 2 + η - δ_z ≤ z.re → z ≠ 1 → riemannZeta z ≠ 0)
    (hC_z : 0 < C_z) (hE : 0 ≤ E)
    (hpoly : ∀ s : ℂ, 1 / 2 + η ≤ s.re → ‖invZeta s‖ ≤ C_z * (1 + |s.im|) ^ E)
    (hm : E + 2 ≤ (m : ℝ)) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hh : 1 ≤ h) (hX : 1 ≤ X) :
    let ρ : ℝ := 1 / (24 * X * (m : ℝ))
    let W : ℝ → ℝ := smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)
    let I_phys : ℝ := ∫ u : ℝ, W u *
      smoothTruncLiouville K m ρ (X * Real.exp u) *
      smoothTruncLiouville K m ρ (X * Real.exp u + (h : ℝ))
    (I_phys : ℂ) = (1 / (2 * Real.pi) : ℂ) ^ 2 *
      ∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 K,
        (((k : ℝ) ^ (-(1 + 2 * η)) * (l : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) *
        ∫ t₁ : ℝ, ∫ t₂ : ℝ,
          invZeta ((1 / 2 + η : ℂ) + (t₁ : ℂ) * Complex.I) *
          invZeta ((1 / 2 + η : ℂ) + (t₂ : ℂ) * Complex.I) *
          (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (t₁ : ℂ) * Complex.I))) ^ m *
          (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (t₂ : ℂ) * Complex.I))) ^ m *
          ((k : ℂ) ^ (-2 * Complex.I * (t₁ : ℂ))) *
          ((l : ℂ) ^ (-2 * Complex.I * (t₂ : ℂ))) *
          oscKernel W η X (h : ℝ) (-t₂) (t₁ + t₂) := by
  intro ρ W I_phys
  have hXpos : 0 < X := by linarith
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hm2 : 2 ≤ m := by
    have : (2 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρW : 0 < δ / ((r + 1 : ℕ) : ℝ) := by positivity
  have hsuppW : ∀ u : ℝ, u ∉ Set.Icc (-1 / 4 : ℝ) 1 → W u = 0 := by
    intro u hu
    simp only [Set.mem_Icc, not_and_or, not_le] at hu
    have hmul : ((r + 1 : ℕ) : ℝ) * (δ / ((r + 1 : ℕ) : ℝ)) = δ := by field_simp
    rcases hu with hlt | hgt
    · exact smoothBump_eq_zero_of_lt (r + 1) hρW (by rw [hmul]; linarith)
    · have hlog2 : Real.log 2 ≤ 3 / 4 := by have := Real.log_two_lt_d9; linarith
      exact smoothBump_eq_zero_of_gt (r + 1) hρW (by rw [hmul]; linarith)
  have hW_cont : Continuous W := smoothBump_continuous r (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)
  have hcont_iz : Continuous (fun t : ℝ => invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I)) := by
    have hdiff : DifferentiableOn ℂ invZeta {s : ℂ | 1 / 2 + η - δ_z < s.re} :=
      differentiableOn_invZeta fun z hz hne => hzero z hz.le hne
    have hopen : IsOpen {s : ℂ | 1 / 2 + η - δ_z < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    rw [continuous_iff_continuousAt]
    intro t
    have hmem : (1 / 2 + η : ℂ) + (t : ℂ) * Complex.I ∈ {s : ℂ | 1 / 2 + η - δ_z < s.re} := by
      change 1 / 2 + η - δ_z < ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I).re
      simp; linarith
    have hcat : ContinuousAt invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I) :=
      (hdiff.differentiableAt (hopen.mem_nhds hmem)).continuousAt
    exact ContinuousAt.comp (g := invZeta)
      (f := fun u : ℝ => (1 / 2 + η : ℂ) + (u : ℂ) * Complex.I) hcat
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
  -- Base vertical factor `g t := invZeta(1/2+η+it) * (sincC(ρ*(1/2+η+it)))^m` is integrable on ℝ
  let g : ℝ → ℂ := fun t =>
    invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I) *
      (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I))) ^ m
  have hg_cont : Continuous g :=
    hcont_iz.mul ((differentiable_sincC.continuous.comp
      (continuous_const.mul (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const)))).pow m)
  have hg_int : Integrable g volume := by
    have h1 := integrable_invZeta_sincC_vertical (σ := 1 / 2 + η) (y := 1) hC_z hE hρ zero_lt_one hm
      (by
        have hcast : ((1 / 2 + η : ℝ) : ℂ) = (1 / 2 + η : ℂ) := by push_cast; ring
        simpa [hcast] using hcont_iz)
      (fun t => by simpa using hpoly (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I) (by simp))
    have hcast : ((1 / 2 + η : ℝ) : ℂ) = (1 / 2 + η : ℂ) := by push_cast; ring
    refine h1.congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp [g]; rw [hcast, Complex.one_cpow, mul_one]
  -- Continuity and integrability of the physical integrand
  have hphys_int : Integrable (fun u : ℝ => W u *
      smoothTruncLiouville K m ρ (X * Real.exp u) *
      smoothTruncLiouville K m ρ (X * Real.exp u + (h : ℝ))) volume := by
    let N : ℕ := ⌊(3 * X + (h : ℝ)) * Real.exp ((m : ℝ) * ρ)⌋₊ + 1
    have hcont_F : ContinuousOn (fun y : ℝ => smoothTruncLiouville K m ρ y)
        (Set.Icc (X * Real.exp (-1 / 4 : ℝ)) (3 * X + (h : ℝ))) := by
      have heq_on : Set.EqOn (fun y : ℝ => smoothTruncLiouville K m ρ y)
          (fun y : ℝ => ∑ n ∈ Finset.Icc 1 N, (truncLiouville K n : ℝ) *
            boxcarConv m ρ (Real.log (y / (n : ℝ))))
          (Set.Icc (X * Real.exp (-1 / 4 : ℝ)) (3 * X + (h : ℝ))) := by
        intro y hy
        dsimp only
        have hlo : 0 < X * Real.exp (-1 / 4 : ℝ) := by positivity
        have hypos : 0 < y := by linarith [hy.1]
        rw [smoothTruncLiouville_eq_sum K m hypos]
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right ?_) fun n hn hnot => ?_
        · have hle : y * Real.exp ((m : ℝ) * ρ) ≤ (3 * X + (h : ℝ)) * Real.exp ((m : ℝ) * ρ) :=
            mul_le_mul_of_nonneg_right hy.2 (Real.exp_pos _).le
          exact (Nat.floor_mono hle).trans (Nat.le_succ _)
        · simp only [Finset.mem_Icc] at hn hnot
          rw [boxcarConv_log_div_eq_zero_of_gt (by omega) hρ hypos (by omega), mul_zero]
      refine ContinuousOn.congr ?_ heq_on
      refine continuousOn_finset_sum' _ fun n hn => ContinuousOn.mul continuousOn_const ?_
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hn).1; omega : 0 < n)
      refine (boxcarConv_continuous hm2 hρ).continuousOn.comp ?_ (Set.mapsTo_univ _ _)
      refine ContinuousOn.log (continuousOn_id.div_const _) fun y hy => ?_
      have hlo : 0 < X * Real.exp (-1 / 4 : ℝ) := by positivity
      have hypos : 0 < y := by linarith [hy.1]
      exact ne_of_gt (div_pos hypos hnpos)
    have hcont_on : ContinuousOn (fun u : ℝ => W u *
        smoothTruncLiouville K m ρ (X * Real.exp u) *
        smoothTruncLiouville K m ρ (X * Real.exp u + (h : ℝ))) (Set.Icc (-1 / 4 : ℝ) 1) := by
      have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
      have hc1 : ContinuousOn (fun u : ℝ => smoothTruncLiouville K m ρ (X * Real.exp u))
          (Set.Icc (-1 / 4 : ℝ) 1) :=
        hcont_F.comp (continuousOn_const.mul Real.continuous_exp.continuousOn) fun u hu => by
          refine ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu.1) hXpos.le, ?_⟩
          have : Real.exp u ≤ Real.exp 1 := Real.exp_le_exp.mpr hu.2
          nlinarith
      have hc2 : ContinuousOn (fun u : ℝ => smoothTruncLiouville K m ρ (X * Real.exp u + (h : ℝ)))
          (Set.Icc (-1 / 4 : ℝ) 1) :=
        hcont_F.comp ((continuousOn_const.mul Real.continuous_exp.continuousOn).add continuousOn_const)
          fun u hu => by
          have h1 : X * Real.exp (-1 / 4 : ℝ) ≤ X * Real.exp u :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu.1) hXpos.le
          have h2 : Real.exp u ≤ Real.exp 1 := Real.exp_le_exp.mpr hu.2
          exact ⟨by linarith, by nlinarith⟩
      exact (hW_cont.continuousOn.mul hc1).mul hc2
    have heq : (fun u : ℝ => W u * smoothTruncLiouville K m ρ (X * Real.exp u) *
          smoothTruncLiouville K m ρ (X * Real.exp u + (h : ℝ))) =
        Set.indicator (Set.Icc (-1 / 4 : ℝ) 1) (fun u : ℝ => W u *
          smoothTruncLiouville K m ρ (X * Real.exp u) *
          smoothTruncLiouville K m ρ (X * Real.exp u + (h : ℝ))) := by
      funext u; by_cases hu : u ∈ Set.Icc (-1 / 4 : ℝ) 1
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu]; simp [hsuppW u hu]
    rw [heq]
    exact (hcont_on.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
  -- Lift `I_phys` into `ℂ`
  have hcoe : (I_phys : ℂ) = ∫ u : ℝ, (W u : ℂ) *
      (smoothTruncLiouville K m ρ (X * Real.exp u) : ℂ) *
      (smoothTruncLiouville K m ρ (X * Real.exp u + (h : ℝ)) : ℂ) := by
    change Complex.ofRealCLM (∫ u : ℝ, W u *
      smoothTruncLiouville K m ρ (X * Real.exp u) *
      smoothTruncLiouville K m ρ (X * Real.exp u + (h : ℝ))) = _
    rw [← Complex.ofRealCLM.integral_comp_comm hphys_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp
  rw [hcoe]
  -- Expand each `smoothTruncLiouville` via `smoothTruncLiouville_eq_vertical_half_add_eta`
  have hexp_u : ∀ u : ℝ,
      (W u : ℂ) * (smoothTruncLiouville K m ρ (X * Real.exp u) : ℂ) *
        (smoothTruncLiouville K m ρ (X * Real.exp u + (h : ℝ)) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) ^ 2 *
        ∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 K,
          (((k : ℝ) ^ (-(1 + 2 * η)) * (l : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) *
          (∫ t₁ : ℝ, ∫ t₂ : ℝ,
            (W u : ℂ) * g t₁ * g t₂ *
            ((k : ℂ) ^ (-2 * Complex.I * (t₁ : ℂ))) * ((l : ℂ) ^ (-2 * Complex.I * (t₂ : ℂ))) *
            (((X * Real.exp u : ℝ) : ℂ) ^ ((1 / 2 + η : ℂ) + (t₁ : ℂ) * Complex.I)) *
            (((X * Real.exp u + (h : ℝ) : ℝ) : ℂ) ^ ((1 / 2 + η : ℂ) + (t₂ : ℂ) * Complex.I))) := by
    intro u
    rw [smoothTruncLiouville_eq_vertical_half_add_eta K hη hηu hδz hzero hC_z hE hpoly hρ (by positivity) hm,
      smoothTruncLiouville_eq_vertical_half_add_eta K hη hηu hδz hzero hC_z hE hpoly hρ (by positivity) hm]
    have hprod_sum :
        (W u : ℂ) *
          ((1 / (2 * Real.pi) : ℂ) *
            ∑ k ∈ Finset.Icc 1 K, (((k : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) *
              ∫ t₁ : ℝ, g t₁ * (((X * Real.exp u : ℝ) : ℂ) ^ ((1 / 2 + η : ℂ) + (t₁ : ℂ) * Complex.I)) *
                ((k : ℂ) ^ (-2 * Complex.I * (t₁ : ℂ)))) *
          ((1 / (2 * Real.pi) : ℂ) *
            ∑ l ∈ Finset.Icc 1 K, (((l : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) *
              ∫ t₂ : ℝ, g t₂ * (((X * Real.exp u + (h : ℝ) : ℝ) : ℂ) ^ ((1 / 2 + η : ℂ) + (t₂ : ℂ) * Complex.I)) *
                ((l : ℂ) ^ (-2 * Complex.I * (t₂ : ℂ)))) =
        (1 / (2 * Real.pi) : ℂ) ^ 2 *
          ∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 K,
            (((k : ℝ) ^ (-(1 + 2 * η)) * (l : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) *
            ((W u : ℂ) *
              (∫ t₁ : ℝ, g t₁ * (((X * Real.exp u : ℝ) : ℂ) ^ ((1 / 2 + η : ℂ) + (t₁ : ℂ) * Complex.I)) *
                ((k : ℂ) ^ (-2 * Complex.I * (t₁ : ℂ)))) *
              (∫ t₂ : ℝ, g t₂ * (((X * Real.exp u + (h : ℝ) : ℝ) : ℂ) ^ ((1 / 2 + η : ℂ) + (t₂ : ℂ) * Complex.I)) *
                ((l : ℂ) ^ (-2 * Complex.I * (t₂ : ℂ))))) := by
      rw [sq]
      trans ((1 / (2 * Real.pi) : ℂ) * (1 / (2 * Real.pi) : ℂ)) *
          ((W u : ℂ) *
            (∑ k ∈ Finset.Icc 1 K, (((k : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) *
              ∫ t₁ : ℝ, g t₁ * (((X * Real.exp u : ℝ) : ℂ) ^ ((1 / 2 + η : ℂ) + (t₁ : ℂ) * Complex.I)) *
                ((k : ℂ) ^ (-2 * Complex.I * (t₁ : ℂ)))) *
            (∑ l ∈ Finset.Icc 1 K, (((l : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) *
              ∫ t₂ : ℝ, g t₂ * (((X * Real.exp u + (h : ℝ) : ℝ) : ℂ) ^ ((1 / 2 + η : ℂ) + (t₂ : ℂ) * Complex.I)) *
                ((l : ℂ) ^ (-2 * Complex.I * (t₂ : ℂ)))))
      · ring
      · congr 1
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        push_cast; ring
    rw [hprod_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    congr 1
    conv_lhs => arg 1; rw [← integral_const_mul]
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t₁ => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t₂ => ?_)
    ring
  -- Swap `∫ u` with finite sums `∑ k, ∑ l` and then with `∫ t₁, ∫ t₂`
  have htriple : ∀ k ∈ Finset.Icc 1 K, ∀ l ∈ Finset.Icc 1 K,
      let H : ℝ → ℝ → ℝ → ℂ := fun u t₁ t₂ =>
        (W u : ℂ) * g t₁ * g t₂ *
        ((k : ℂ) ^ (-2 * Complex.I * (t₁ : ℂ))) * ((l : ℂ) ^ (-2 * Complex.I * (t₂ : ℂ))) *
        (((X * Real.exp u : ℝ) : ℂ) ^ ((1 / 2 + η : ℂ) + (t₁ : ℂ) * Complex.I)) *
        (((X * Real.exp u + (h : ℝ) : ℝ) : ℂ) ^ ((1 / 2 + η : ℂ) + (t₂ : ℂ) * Complex.I))
      Integrable (fun u : ℝ => ∫ t₁ : ℝ, ∫ t₂ : ℝ, H u t₁ t₂) volume ∧
      (∫ u : ℝ, ∫ t₁ : ℝ, ∫ t₂ : ℝ, H u t₁ t₂) =
        ∫ t₁ : ℝ, ∫ t₂ : ℝ,
          g t₁ * g t₂ * ((k : ℂ) ^ (-2 * Complex.I * (t₁ : ℂ))) * ((l : ℂ) ^ (-2 * Complex.I * (t₂ : ℂ))) *
            oscKernel W η X (h : ℝ) (-t₂) (t₁ + t₂) := by
    intro k hk l hl H
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hk).1; omega : 0 < k)
    have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hl).1; omega : 0 < l)
    let C_u : ℝ := (3 * X + (h : ℝ)) ^ (1 + 2 * η)
    have hnormH : ∀ u t₁ t₂ : ℝ,
        ‖H u t₁ t₂‖ ≤ Set.indicator (Set.Icc (-1 / 4 : ℝ) 1) (fun _ => C_u) u * (‖g t₁‖ * ‖g t₂‖) := by
      intro u t₁ t₂
      by_cases hu : u ∈ Set.Icc (-1 / 4 : ℝ) 1
      · rw [Set.indicator_of_mem hu]
        dsimp [H]
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
          Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast_cpow_of_pos (by have := (Finset.mem_Icc.mp hk).1; omega),
          Complex.norm_natCast_cpow_of_pos (by have := (Finset.mem_Icc.mp hl).1; omega),
          Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : 0 < X * Real.exp u),
          Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : 0 < X * Real.exp u + (h : ℝ))]
        have hre1 : (-2 * Complex.I * (t₁ : ℂ)).re = 0 := by simp
        have hre2 : (-2 * Complex.I * (t₂ : ℂ)).re = 0 := by simp
        have hre3 : ((1 / 2 + η : ℂ) + (t₁ : ℂ) * Complex.I).re = 1 / 2 + η := by simp
        have hre4 : ((1 / 2 + η : ℂ) + (t₂ : ℂ) * Complex.I).re = 1 / 2 + η := by simp
        rw [hre1, hre2, hre3, hre4, Real.rpow_zero, Real.rpow_zero, mul_one, mul_one]
        have hWb := smoothBump_bounds (r + 1) hρW 0 (Real.log 2) u
        have hW1 : |W u| ≤ 1 := by rw [abs_of_nonneg hWb.1]; exact hWb.2
        have he3 : Real.exp u ≤ 3 := by
          have := Real.exp_le_exp.mpr hu.2; have := Real.exp_one_lt_d9; linarith
        have hy1_le : (X * Real.exp u) ^ (1 / 2 + η) ≤ (3 * X + (h : ℝ)) ^ (1 / 2 + η) :=
          Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
        have hy2_le : (X * Real.exp u + (h : ℝ)) ^ (1 / 2 + η) ≤ (3 * X + (h : ℝ)) ^ (1 / 2 + η) :=
          Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
        have hprod_y : (X * Real.exp u) ^ (1 / 2 + η) * (X * Real.exp u + (h : ℝ)) ^ (1 / 2 + η) ≤ C_u := by
          calc
            _ ≤ (3 * X + (h : ℝ)) ^ (1 / 2 + η) * (3 * X + (h : ℝ)) ^ (1 / 2 + η) :=
              mul_le_mul hy1_le hy2_le (by positivity) (by positivity)
            _ = C_u := by
              rw [← Real.rpow_add (by positivity)]; dsimp [C_u]; congr 1; ring
        have hg_nn : 0 ≤ ‖g t₁‖ * ‖g t₂‖ := by positivity
        calc
          |W u| * ‖g t₁‖ * ‖g t₂‖ * (X * Real.exp u) ^ (1 / 2 + η) * (X * Real.exp u + (h : ℝ)) ^ (1 / 2 + η)
            = |W u| * ((X * Real.exp u) ^ (1 / 2 + η) * (X * Real.exp u + (h : ℝ)) ^ (1 / 2 + η)) *
                (‖g t₁‖ * ‖g t₂‖) := by ring
          _ ≤ (1 * C_u) * (‖g t₁‖ * ‖g t₂‖) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hW1 hprod_y (by positivity) zero_le_one) hg_nn
          _ = C_u * (‖g t₁‖ * ‖g t₂‖) := by ring
      · rw [Set.indicator_of_notMem hu]; simp [H, hsuppW u hu]
    have hH_cont : Continuous (fun p : ℝ × (ℝ × ℝ) => H p.1 p.2.1 p.2.2) := by
      have hcp_cont : ∀ (c : ℝ), 0 < c → Continuous (fun t : ℝ => (c : ℂ) ^ (-2 * Complex.I * (t : ℂ))) := by
        intro c hc
        have heq : (fun t : ℝ => (c : ℂ) ^ (-2 * Complex.I * (t : ℂ))) =
            fun t : ℝ => Complex.exp (Complex.log (c : ℂ) * (-2 * Complex.I * (t : ℂ))) := by
          funext t; exact Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') _
        rw [heq]
        exact Complex.continuous_exp.comp (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))
      have hcp1 : Continuous (fun p : ℝ × (ℝ × ℝ) =>
          (((X * Real.exp p.1 : ℝ) : ℂ) ^ ((1 / 2 + η : ℂ) + (p.2.1 : ℂ) * Complex.I))) := by
        have heq : (fun p : ℝ × (ℝ × ℝ) =>
            (((X * Real.exp p.1 : ℝ) : ℂ) ^ ((1 / 2 + η : ℂ) + (p.2.1 : ℂ) * Complex.I))) =
            fun p => Complex.exp (((Real.log (X * Real.exp p.1) : ℝ) : ℂ) *
              ((1 / 2 + η : ℂ) + (p.2.1 : ℂ) * Complex.I)) := by
          funext p
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity : X * Real.exp p.1 ≠ 0)),
            ← Complex.ofReal_log (by positivity : 0 ≤ X * Real.exp p.1)]
        rw [heq]
        exact Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp ((continuous_const.mul (Real.continuous_exp.comp continuous_fst)).log
            fun p => ne_of_gt (by change 0 < X * Real.exp p.1; positivity))).mul
            (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).mul continuous_const)))
      have hcp2 : Continuous (fun p : ℝ × (ℝ × ℝ) =>
          (((X * Real.exp p.1 + (h : ℝ) : ℝ) : ℂ) ^ ((1 / 2 + η : ℂ) + (p.2.2 : ℂ) * Complex.I))) := by
        have heq : (fun p : ℝ × (ℝ × ℝ) =>
            (((X * Real.exp p.1 + (h : ℝ) : ℝ) : ℂ) ^ ((1 / 2 + η : ℂ) + (p.2.2 : ℂ) * Complex.I))) =
            fun p => Complex.exp (((Real.log (X * Real.exp p.1 + (h : ℝ)) : ℝ) : ℂ) *
              ((1 / 2 + η : ℂ) + (p.2.2 : ℂ) * Complex.I)) := by
          funext p
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity : X * Real.exp p.1 + (h : ℝ) ≠ 0)),
            ← Complex.ofReal_log (by positivity : 0 ≤ X * Real.exp p.1 + (h : ℝ))]
        rw [heq]
        exact Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (((continuous_const.mul (Real.continuous_exp.comp continuous_fst)).add continuous_const).log
            fun p => ne_of_gt (by change 0 < X * Real.exp p.1 + (h : ℝ); positivity))).mul
            (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)).mul continuous_const)))
      exact ((((((Complex.continuous_ofReal.comp (hW_cont.comp continuous_fst)).mul
        (hg_cont.comp (continuous_fst.comp continuous_snd))).mul
        (hg_cont.comp (continuous_snd.comp continuous_snd))).mul
        ((hcp_cont k hkpos).comp (continuous_fst.comp continuous_snd))).mul
        ((hcp_cont l hlpos).comp (continuous_snd.comp continuous_snd))).mul hcp1).mul hcp2
    have hdom_u : Integrable (Set.indicator (Set.Icc (-1 / 4 : ℝ) 1) (fun _ => C_u)) volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hdom_t : Integrable (fun q : ℝ × ℝ => ‖g q.1‖ * ‖g q.2‖) (volume.prod volume) :=
      hg_int.norm.mul_prod hg_int.norm
    have hH_prod : Integrable (fun p : ℝ × (ℝ × ℝ) => H p.1 p.2.1 p.2.2)
        (volume.prod (volume.prod volume)) :=
      (hdom_u.mul_prod hdom_t).mono' hH_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => hnormH p.1 p.2.1 p.2.2)
    have hH_u_int : Integrable (fun u : ℝ => ∫ t₁ : ℝ, ∫ t₂ : ℝ, H u t₁ t₂) volume := by
      have h1 := hH_prod.integral_prod_left
      refine h1.congr (Filter.Eventually.of_forall fun u => ?_)
      have hsec : Integrable (fun q : ℝ × ℝ => H u q.1 q.2) (volume.prod volume) :=
        (hdom_t.const_mul (Set.indicator (Set.Icc (-1 / 4 : ℝ) 1) (fun _ => C_u) u)).mono'
          ((hH_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun q => hnormH u q.1 q.2)
      exact MeasureTheory.integral_prod (fun q : ℝ × ℝ => H u q.1 q.2) hsec
    refine ⟨hH_u_int, ?_⟩
    have hstep1 : (∫ u : ℝ, ∫ t₁ : ℝ, ∫ t₂ : ℝ, H u t₁ t₂) =
        ∫ u : ℝ, ∫ q : ℝ × ℝ, H u q.1 q.2 ∂(volume.prod volume) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      have hsec : Integrable (fun q : ℝ × ℝ => H u q.1 q.2) (volume.prod volume) :=
        (hdom_t.const_mul (Set.indicator (Set.Icc (-1 / 4 : ℝ) 1) (fun _ => C_u) u)).mono'
          ((hH_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun q => hnormH u q.1 q.2)
      exact (MeasureTheory.integral_prod (fun q : ℝ × ℝ => H u q.1 q.2) hsec).symm
    rw [hstep1, MeasureTheory.integral_integral_swap hH_prod]
    have hswap2 : Integrable (fun q : ℝ × ℝ => ∫ u : ℝ, H u q.1 q.2) (volume.prod volume) :=
      hH_prod.integral_prod_right
    rw [MeasureTheory.integral_prod (fun q : ℝ × ℝ => ∫ u : ℝ, H u q.1 q.2) hswap2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t₁ =>
      integral_congr_ae (Filter.Eventually.of_forall fun t₂ => ?_))
    dsimp only
    unfold oscKernel
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    have hosc := oscKernel_integrand_eq (η := η) (X := X) (h := (h : ℝ))
      (x := -t₂) (τ := t₁ + t₂) (u := u) hXpos hhpos
    have harg1 : -t₂ + (t₁ + t₂) = t₁ := by ring
    have harg2 : -((-t₂ : ℝ) : ℂ) * Complex.I = (t₂ : ℂ) * Complex.I := by push_cast; ring
    rw [harg1] at hosc
    have harg2' : (1 / 2 + η : ℂ) - ((-t₂ : ℝ) : ℂ) * Complex.I = (1 / 2 + η : ℂ) + (t₂ : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg2'] at hosc
    dsimp [H]
    calc
      (W u : ℂ) * g t₁ * g t₂ * (k : ℂ) ^ (-2 * Complex.I * (t₁ : ℂ)) *
          (l : ℂ) ^ (-2 * Complex.I * (t₂ : ℂ)) *
          ((X * Real.exp u : ℝ) : ℂ) ^ ((1 / 2 + η : ℂ) + (t₁ : ℂ) * Complex.I) *
          ((X * Real.exp u + (h : ℝ) : ℝ) : ℂ) ^ ((1 / 2 + η : ℂ) + (t₂ : ℂ) * Complex.I)
        = (g t₁ * g t₂ * (k : ℂ) ^ (-2 * Complex.I * (t₁ : ℂ)) * (l : ℂ) ^ (-2 * Complex.I * (t₂ : ℂ))) *
            (W u : ℂ) *
            (((X * Real.exp u : ℝ) : ℂ) ^ ((1 / 2 + η : ℂ) + (t₁ : ℂ) * Complex.I) *
              ((X * Real.exp u + (h : ℝ) : ℝ) : ℂ) ^ ((1 / 2 + η : ℂ) + (t₂ : ℂ) * Complex.I)) := by ring
      _ = (g t₁ * g t₂ * (k : ℂ) ^ (-2 * Complex.I * (t₁ : ℂ)) * (l : ℂ) ^ (-2 * Complex.I * (t₂ : ℂ))) *
            (W u : ℂ) *
            ((X : ℂ) ^ ((1 + 2 * η : ℂ) + ((t₁ + t₂ : ℝ) : ℂ) * Complex.I) *
              (Complex.exp (((1 + 2 * η : ℂ) + ((t₁ + t₂ : ℝ) : ℂ) * Complex.I) * (u : ℂ)) *
                shiftPow ((h : ℝ) / X) ((1 / 2 + η : ℂ) - ((-t₂ : ℝ) : ℂ) * Complex.I) u)) := by
          rw [harg2', ← hosc]
      _ = _ := by ring
  simp_rw [hexp_u]
  rw [integral_const_mul]
  congr 1
  rw [integral_finset_sum']
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_finset_sum']
    · refine Finset.sum_congr rfl fun l hl => ?_
      rw [integral_const_mul]
      congr 1
      have hsw := (htriple k hk l hl).2
      rw [hsw]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t₁ =>
        integral_congr_ae (Filter.Eventually.of_forall fun t₂ => ?_))
      dsimp [g]; ring
    · intro l hl
      exact (htriple k hk l hl).1.const_mul _
  · intro k hk
    exact integrable_finset_sum' _ fun l hl => (htriple k hk l hl).1.const_mul _

end

end GouChowla
