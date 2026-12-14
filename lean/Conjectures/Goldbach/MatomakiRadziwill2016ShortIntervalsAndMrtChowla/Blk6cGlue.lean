import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Base
import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Blk2Scales
import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Blk4G3
import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Blk5Parseval
import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Blk6aRamare
import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Blk6bCoreBig

namespace Mr2016
noncomputable section
open Real Finset

/-! ### Elementary tools for the Montgomery--Vaughan mean value theorem -/

/-- The coefficient sequence truncated to the support window `(Z, 3 Z]`. -/
private def blk6_cut (a : ℕ → ℂ) (Z : ℕ) : ℕ → ℂ :=
  fun n => if n ∈ Finset.Ioc Z (3 * Z) then a n else 0

private theorem blk6_rpow_aux (n : ℕ) : (n : ℝ) ^ (-2 * (1 : ℝ)) = ((n : ℝ) ^ 2)⁻¹ := by
  rw [show (-2 * (1 : ℝ)) = -(2 : ℝ) by ring, Real.rpow_neg (Nat.cast_nonneg n)]
  congr 1
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private theorem blk6_sum_inv_sq_le {Z : ℕ} (hZ : 1 ≤ Z) :
    ∑ n ∈ Finset.Ioc Z (3 * Z), ((n : ℝ) ^ 2)⁻¹ ≤ 2 / (Z : ℝ) := by
  have hZ0 : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast hZ
  have hne : (Z : ℝ) ≠ 0 := ne_of_gt hZ0
  have hcard : (Finset.Ioc Z (3 * Z)).card = 2 * Z := by rw [Nat.card_Ioc]; omega
  have hb : ∀ n ∈ Finset.Ioc Z (3 * Z), ((n : ℝ) ^ 2)⁻¹ ≤ ((Z : ℝ) ^ 2)⁻¹ := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have h1 : (Z : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1.le
    exact inv_anti₀ (by positivity) (by nlinarith)
  calc ∑ n ∈ Finset.Ioc Z (3 * Z), ((n : ℝ) ^ 2)⁻¹
      ≤ (Finset.Ioc Z (3 * Z)).card • ((Z : ℝ) ^ 2)⁻¹ := Finset.sum_le_card_nsmul _ _ _ hb
    _ = 2 / (Z : ℝ) := by
        rw [hcard, nsmul_eq_mul]
        push_cast
        field_simp

private theorem blk6_sum_inv_le {Z : ℕ} (hZ : 1 ≤ Z) :
    ∑ n ∈ Finset.Ioc Z (3 * Z), ((n : ℝ))⁻¹ ≤ 2 := by
  have hZ0 : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast hZ
  have hne : (Z : ℝ) ≠ 0 := ne_of_gt hZ0
  have hcard : (Finset.Ioc Z (3 * Z)).card = 2 * Z := by rw [Nat.card_Ioc]; omega
  have hb : ∀ n ∈ Finset.Ioc Z (3 * Z), ((n : ℝ))⁻¹ ≤ ((Z : ℝ))⁻¹ := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have h1 : (Z : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1.le
    exact inv_anti₀ hZ0 h1
  calc ∑ n ∈ Finset.Ioc Z (3 * Z), ((n : ℝ))⁻¹
      ≤ (Finset.Ioc Z (3 * Z)).card • ((Z : ℝ))⁻¹ := Finset.sum_le_card_nsmul _ _ _ hb
    _ = 2 := by
        rw [hcard, nsmul_eq_mul]
        push_cast
        field_simp

private theorem blk6_cut_subset (Z : ℕ) :
    Finset.Ioc Z (3 * Z) ⊆ Finset.Icc 1 (3 * Z) := by
  intro n hn
  rw [Finset.mem_Ioc] at hn
  rw [Finset.mem_Icc]
  omega

private theorem blk6_dpoly_eq (a : ℕ → ℂ) (Z : ℕ) (t : ℝ) :
    GoldbachMV74.dirichletPoly (blk6_cut a Z) (3 * Z) (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
      = dpoly a Z t := by
  have hzero : ∀ n ∈ Finset.Icc 1 (3 * Z), n ∉ Finset.Ioc Z (3 * Z) →
      blk6_cut a Z n * (n : ℂ) ^ (-(((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) = 0 := by
    intro n _ hn
    simp only [blk6_cut, if_neg hn, zero_mul]
  rw [GoldbachMV74.dirichletPoly, ← Finset.sum_subset (blk6_cut_subset Z) hzero]
  refine Finset.sum_congr rfl ?_
  intro n hn
  simp only [blk6_cut, if_pos hn, Complex.ofReal_one]

private theorem blk6_mvt_interval {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) {Z : ℕ} (hZ : 1 ≤ Z)
    {A B : ℝ} (hAB : A ≤ B) :
    (∫ t in A..B, ‖dpoly a Z t‖ ^ 2) ≤ (B - A) * (2 / (Z : ℝ)) + 36 := by
  have hcutle : ∀ n, ‖blk6_cut a Z n‖ ≤ 1 := by
    intro n
    simp only [blk6_cut]
    split
    · exact ha n
    · simp
  have hmv := GoldbachMV74.weighted_dirichletPoly_mean_square (blk6_cut a Z) (3 * Z) 1 A B
  simp only [blk6_dpoly_eq a Z] at hmv
  -- the two coefficient sums
  have hs1 : ∑ n ∈ Finset.Icc 1 (3 * Z), ‖blk6_cut a Z n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 : ℝ))
      ≤ 2 / (Z : ℝ) := by
    have hzero : ∀ n ∈ Finset.Icc 1 (3 * Z), n ∉ Finset.Ioc Z (3 * Z) →
        ‖blk6_cut a Z n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 : ℝ)) = 0 := by
      intro n _ hn
      simp only [blk6_cut, if_neg hn, norm_zero]
      ring
    rw [← Finset.sum_subset (blk6_cut_subset Z) hzero]
    refine le_trans (Finset.sum_le_sum ?_) (blk6_sum_inv_sq_le hZ)
    intro n hn
    rw [blk6_rpow_aux]
    have h2 : ‖blk6_cut a Z n‖ ^ 2 ≤ 1 := by
      have := hcutle n
      nlinarith [norm_nonneg (blk6_cut a Z n)]
    have h3 : (0 : ℝ) ≤ ((n : ℝ) ^ 2)⁻¹ := by positivity
    nlinarith
  have hs2 : ∑ n ∈ Finset.Icc 1 (3 * Z), (n : ℝ) * ‖blk6_cut a Z n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 : ℝ))
      ≤ 2 := by
    have hzero : ∀ n ∈ Finset.Icc 1 (3 * Z), n ∉ Finset.Ioc Z (3 * Z) →
        (n : ℝ) * ‖blk6_cut a Z n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 : ℝ)) = 0 := by
      intro n _ hn
      simp only [blk6_cut, if_neg hn, norm_zero]
      ring
    rw [← Finset.sum_subset (blk6_cut_subset Z) hzero]
    refine le_trans (Finset.sum_le_sum ?_) (blk6_sum_inv_le hZ)
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : 1 ≤ n := by omega
      exact_mod_cast this
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    rw [blk6_rpow_aux]
    have h2 : ‖blk6_cut a Z n‖ ^ 2 ≤ 1 := by
      have := hcutle n
      nlinarith [norm_nonneg (blk6_cut a Z n)]
    have hid : (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ = ((n : ℝ))⁻¹ := by field_simp
    calc (n : ℝ) * ‖blk6_cut a Z n‖ ^ 2 * ((n : ℝ) ^ 2)⁻¹
        = ‖blk6_cut a Z n‖ ^ 2 * ((n : ℝ) * ((n : ℝ) ^ 2)⁻¹) := by ring
      _ ≤ 1 * ((n : ℝ) * ((n : ℝ) ^ 2)⁻¹) := by
          refine mul_le_mul_of_nonneg_right h2 ?_
          rw [hid]; positivity
      _ = ((n : ℝ))⁻¹ := by rw [hid]; ring
  have hW : 4 * AnalyticNumberTheory.AnalyticTools.weightedHilbertConstant ≤ 18 := by
    have := AnalyticNumberTheory.AnalyticTools.weightedHilbertConstant_lt
    linarith
  have hWpos : (0 : ℝ) < AnalyticNumberTheory.AnalyticTools.weightedHilbertConstant :=
    AnalyticNumberTheory.AnalyticTools.weightedHilbertConstant_pos
  have hs2' : (0 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 (3 * Z),
      (n : ℝ) * ‖blk6_cut a Z n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 : ℝ)) := by
    refine Finset.sum_nonneg ?_
    intro n _
    have : (0 : ℝ) ≤ (n : ℝ) ^ (-2 * (1 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    positivity
  have hBA : (0 : ℝ) ≤ B - A := by linarith only [hAB]
  have habs := abs_le.mp hmv
  have hmain := habs.2
  have hb1 : (B - A) *
      (∑ n ∈ Finset.Icc 1 (3 * Z), ‖blk6_cut a Z n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 : ℝ)))
      ≤ (B - A) * (2 / (Z : ℝ)) := mul_le_mul_of_nonneg_left hs1 hBA
  have hb2 : 4 * AnalyticNumberTheory.AnalyticTools.weightedHilbertConstant *
      (∑ n ∈ Finset.Icc 1 (3 * Z),
        (n : ℝ) * ‖blk6_cut a Z n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 : ℝ))) ≤ 36 := by
    have hprod : (0 : ℝ) ≤ (18 - 4 * AnalyticNumberTheory.AnalyticTools.weightedHilbertConstant) *
        (∑ n ∈ Finset.Icc 1 (3 * Z),
          (n : ℝ) * ‖blk6_cut a Z n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 : ℝ))) :=
      mul_nonneg (by linarith only [hW]) hs2'
    linarith only [hprod, hs2]
  calc (∫ t in A..B, ‖dpoly a Z t‖ ^ 2)
      ≤ (B - A) *
          (∑ n ∈ Finset.Icc 1 (3 * Z), ‖blk6_cut a Z n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 : ℝ)))
        + 4 * AnalyticNumberTheory.AnalyticTools.weightedHilbertConstant *
          (∑ n ∈ Finset.Icc 1 (3 * Z),
            (n : ℝ) * ‖blk6_cut a Z n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 : ℝ))) := by
        linarith only [hmain]
    _ ≤ (B - A) * (2 / (Z : ℝ)) + 36 := add_le_add hb1 hb2

/-- Trivial (mean value theorem) bound for the Mellin square of a bounded sequence. -/
private theorem blk6_mvt {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) {Z : ℕ} (hZ : 1 ≤ Z)
    {T₀ T : ℝ} (hT₀ : 0 ≤ T₀) (hT : T₀ ≤ T) :
    mellinSq a Z T₀ T ≤ 4 * T / (Z : ℝ) + 72 := by
  have h1 := blk6_mvt_interval ha hZ hT
  have h2 := blk6_mvt_interval (a := a) ha hZ (show (-T : ℝ) ≤ -T₀ by linarith)
  have hZ0 : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast hZ
  have hTZ : (T - T₀) * (2 / (Z : ℝ)) ≤ T * (2 / (Z : ℝ)) := by
    have : (0 : ℝ) < 2 / (Z : ℝ) := by positivity
    nlinarith
  have hTZ2 : (-T₀ - -T) * (2 / (Z : ℝ)) ≤ T * (2 / (Z : ℝ)) := by
    have : (0 : ℝ) < 2 / (Z : ℝ) := by positivity
    nlinarith
  have : mellinSq a Z T₀ T
      = (∫ t in T₀..T, ‖dpoly a Z t‖ ^ 2) + ∫ t in (-T)..(-T₀), ‖dpoly a Z t‖ ^ 2 := rfl
  rw [this]
  have hfin : T * (2 / (Z : ℝ)) + T * (2 / (Z : ℝ)) = 4 * T / (Z : ℝ) := by
    field_simp
    ring
  linarith [h1, h2, hTZ, hTZ2]

private theorem blk6_log_ge_one {Y : ℝ} (hY : (16 : ℝ) ≤ Y) : (1 : ℝ) ≤ Real.log Y := by
  have hY0 : (0 : ℝ) < Y := by linarith only [hY]
  rw [Real.le_log_iff_exp_le hY0]
  linarith only [Real.exp_one_lt_d9, hY]

private theorem blk6_exp_one_le {P : ℝ} (hP : (10 : ℝ) ≤ P) : Real.exp 1 ≤ P := by
  linarith only [Real.exp_one_lt_d9, hP]

/-! ### The MR Proposition 1 core (short range of `T`)

The remaining mathematical content of `engine_mellin` is MR 2016, Proposition 1, restricted to
`mrT0 ≤ T ≤ Z * P₁ ^ (1/50) / Q₁`; above that range the Montgomery--Vaughan mean value theorem
alone suffices (see `blk6_mvt` and the proof of `engine_mellin`).  The set `U` of MR section 8.3
is empty by `G3Hyp`, but sections 8.1 and 8.2 are both still needed.  The core splits along the
top index `J = mrJ P₁ Q₁ Y` into two genuinely different problems; see `h_e/PROBLEM.md`. -/

/-- Case 1 of the disjunction of `engine_mellin` forces the top index to be `1`. -/
private theorem blk6_mrJ_eq_one {P₁ Q₁ Y : ℝ} (hP : 0 < P₁) (hQ : 0 < Q₁)
    (h20 : Real.log Y ^ 20 ≤ P₁) : mrJ P₁ Q₁ Y = 1 := by
  have hone : Real.log Y ^ 20 ≤ mrP P₁ Q₁ 1 := by
    rw [(mrP_mrQ_one hP hQ).1]
    exact h20
  have hex : ∃ j : ℕ, 1 ≤ j ∧ Real.log Y ^ 20 ≤ mrP P₁ Q₁ j := ⟨1, le_refl 1, hone⟩
  unfold mrJ
  rw [dif_pos hex]
  have hle : Nat.find hex ≤ 1 := Nat.find_le ⟨le_refl 1, hone⟩
  have hge : 1 ≤ Nat.find hex := (Nat.find_spec hex).1
  omega

/-- The core Matomaki--Radziwill estimate, in the range where the trivial mean value bound is
not yet enough. -/
private theorem blk6_engine_core :
    ∃ P₀ Y₀ C : ℝ, 10 ≤ P₀ ∧ 0 < C ∧ ∀ Y P₁ Q₁ : ℝ, Y₀ ≤ Y → P₀ ≤ P₁ → P₁ ≤ Q₁ →
      Real.log Q₁ ^ 800 ≤ P₁ →
      ((Real.log Y ^ 20 ≤ P₁ ∧ Q₁ ≤ Y ^ (1 / 100 : ℝ)) ∨
        Real.log Q₁ ≤ Real.log Y ^ (1 / 10 : ℝ)) →
      ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) → (∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) →
      G3Hyp f P₁ Q₁ Y →
      ∀ Z : ℕ, Y ^ (1 / 2 : ℝ) ≤ Z → (Z : ℝ) ≤ 3 * Y →
      ∀ T : ℝ, mrT0 P₁ Q₁ Y ≤ T → T ≤ (Z : ℝ) * P₁ ^ (1 / 50 : ℝ) / Q₁ →
        mellinSq (fun n => (mrInd P₁ Q₁ Y n : ℂ) * f n) Z (mrT0 P₁ Q₁ Y) T ≤
          C * P₁ ^ (-(1 / 50 : ℝ)) := by
  obtain ⟨Pa, Ya, Ca, hPa, hCa, hone⟩ := blk6_core_one
  obtain ⟨Pb, Yb, Cb, hPb, hCb, hbig⟩ := blk6_core_big
  refine ⟨max Pa Pb, max Ya Yb, max Ca Cb, le_trans hPa (le_max_left _ _),
    lt_of_lt_of_le hCa (le_max_left _ _), ?_⟩
  intro Y P₁ Q₁ hY hP hPQ hlog hcase f hf1 hfm hG3 Z hZ1 hZ2 T hT hTsmall
  have hPa' : Pa ≤ P₁ := le_trans (le_max_left _ _) hP
  have hPb' : Pb ≤ P₁ := le_trans (le_max_right _ _) hP
  have hYa : Ya ≤ Y := le_trans (le_max_left _ _) hY
  have hYb : Yb ≤ Y := le_trans (le_max_right _ _) hY
  have hP10 : (10 : ℝ) ≤ P₁ := le_trans hPa hPa'
  have hPpos : (0 : ℝ) < P₁ := by linarith only [hP10]
  have hQpos : (0 : ℝ) < Q₁ := lt_of_lt_of_le hPpos hPQ
  have hw : (0 : ℝ) < P₁ ^ (-(1 / 50 : ℝ)) := Real.rpow_pos_of_pos hPpos _
  obtain ⟨hJ1, -, -⟩ := mrJ_spec (P₁ := P₁) (Q₁ := Q₁) (Y := Y) (blk6_exp_one_le hP10) hPQ
  rcases Nat.lt_or_ge (mrJ P₁ Q₁ Y) 2 with hJ | hJ
  · have hJeq : mrJ P₁ Q₁ Y = 1 := by omega
    refine le_trans (hone Y P₁ Q₁ hYa hPa' hPQ hlog hJeq f hf1 hfm hG3 Z hZ1 hZ2 T hT hTsmall) ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hw)
  · have hc2 : Real.log Q₁ ≤ Real.log Y ^ (1 / 10 : ℝ) := by
      rcases hcase with ⟨hc, -⟩ | hc
      · exact absurd (blk6_mrJ_eq_one hPpos hQpos hc) (by omega)
      · exact hc
    refine le_trans
      (hbig Y P₁ Q₁ hYb hPb' hPQ hlog hc2 hJ f hf1 hfm hG3 Z hZ1 hZ2 T hT hTsmall) ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hw)

/-! ### Small facts about the parameters -/

private theorem blk6_mrT0_pos (P₁ Q₁ Y : ℝ) : 0 < mrT0 P₁ Q₁ Y := by
  unfold mrT0 mrQ
  exact Real.exp_pos _

private theorem blk6_mrInd_abs_le_one (P₁ Q₁ Y : ℝ) (n : ℕ) : |mrInd P₁ Q₁ Y n| ≤ 1 := by
  unfold mrInd
  split
  · norm_num
  · norm_num

private theorem blk6_abs_liouville (n : ℕ) : |(ArithmeticFunction.liouville n : ℤ)| ≤ 1 := by
  rcases eq_or_ne n 0 with h | h
  · simp [h]
  · rw [ArithmeticFunction.liouville_apply h, abs_pow, abs_neg, abs_one, one_pow]

private theorem blk6_arith_abs_le_one (σ : Bool) (n : ℕ) : |arith σ n| ≤ 1 := by
  unfold arith
  cases σ
  · simp only [Bool.false_eq_true, if_false]
    unfold muR
    have h := ArithmeticFunction.abs_moebius_le_one (n := n)
    have : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ ((1 : ℤ) : ℝ) := by
      rw [← Int.cast_abs]
      exact_mod_cast h
    simpa using this
  · simp only [if_true]
    unfold lamR
    have h := blk6_abs_liouville n
    have : |((ArithmeticFunction.liouville n : ℤ) : ℝ)| ≤ ((1 : ℤ) : ℝ) := by
      rw [← Int.cast_abs]
      exact_mod_cast h
    simpa using this

private theorem blk6_arith_prime (σ : Bool) {p : ℕ} (hp : p.Prime) : arith σ p = -1 := by
  unfold arith
  cases σ
  · simp only [Bool.false_eq_true, if_false]
    unfold muR
    rw [ArithmeticFunction.moebius_apply_prime hp]
    norm_num
  · simp only [if_true]
    unfold lamR
    rw [ArithmeticFunction.liouville_apply hp.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hp]
    norm_num

private theorem blk6_arith_mul {σ : Bool} {m n : ℕ} (h : Nat.Coprime m n) :
    arith σ (m * n) = arith σ m * arith σ n := by
  unfold arith
  cases σ
  · simp only [Bool.false_eq_true, if_false]
    unfold muR
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h]
    push_cast
    ring
  · simp only [if_true]
    unfold lamR
    rw [ArithmeticFunction.liouville_apply_mul]
    push_cast
    ring

/-! ### The engine: trivial range plus the core -/

/-- MR Proposition 1 under the GRH top-scale hypothesis `G3Hyp` (the set `U` is empty). -/
theorem engine_mellin :
    ∃ P₀ Y₀ C : ℝ, 10 ≤ P₀ ∧ 0 < C ∧ ∀ Y P₁ Q₁ : ℝ, Y₀ ≤ Y → P₀ ≤ P₁ → P₁ ≤ Q₁ →
      Real.log Q₁ ^ 800 ≤ P₁ →
      ((Real.log Y ^ 20 ≤ P₁ ∧ Q₁ ≤ Y ^ (1 / 100 : ℝ)) ∨
        Real.log Q₁ ≤ Real.log Y ^ (1 / 10 : ℝ)) →
      ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) → (∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) →
      G3Hyp f P₁ Q₁ Y →
      ∀ Z : ℕ, Y ^ (1 / 2 : ℝ) ≤ Z → (Z : ℝ) ≤ 3 * Y →
      ∀ T : ℝ, mrT0 P₁ Q₁ Y ≤ T →
        mellinSq (fun n => (mrInd P₁ Q₁ Y n : ℂ) * f n) Z (mrT0 P₁ Q₁ Y) T ≤
          C * (T * Q₁ / Z + 1) * P₁ ^ (-(1 / 50 : ℝ)) := by
  obtain ⟨P₀, Y₀, C, hP₀, hC, hcore⟩ := blk6_engine_core
  refine ⟨P₀, max Y₀ 1, C + 76, hP₀, by linarith, ?_⟩
  intro Y P₁ Q₁ hY hP hPQ hlog hcase f hf1 hfm hG3 Z hZ1 hZ2 T hT
  have hY₀ : Y₀ ≤ Y := le_trans (le_max_left _ _) hY
  have hY1 : (1 : ℝ) ≤ Y := le_trans (le_max_right _ _) hY
  have hP1 : (1 : ℝ) ≤ P₁ := by linarith
  have hP1pos : (0 : ℝ) < P₁ := by linarith
  have hQ1 : (1 : ℝ) ≤ Q₁ := le_trans hP1 hPQ
  have hQ1pos : (0 : ℝ) < Q₁ := by linarith
  -- the window length is at least one
  have hZpos : (1 : ℝ) ≤ (Z : ℝ) := by
    refine le_trans ?_ hZ1
    exact Real.one_le_rpow hY1 (by norm_num)
  have hZnat : 1 ≤ Z := by exact_mod_cast hZpos
  have hZ0 : (0 : ℝ) < (Z : ℝ) := by linarith
  have hT₀pos : 0 < mrT0 P₁ Q₁ Y := blk6_mrT0_pos P₁ Q₁ Y
  have hTpos : (0 : ℝ) < T := lt_of_lt_of_le hT₀pos hT
  -- abbreviations for the two powers of `P₁`
  have hv : (0 : ℝ) < P₁ ^ (1 / 50 : ℝ) := Real.rpow_pos_of_pos hP1pos _
  have hw : (0 : ℝ) < P₁ ^ (-(1 / 50 : ℝ)) := Real.rpow_pos_of_pos hP1pos _
  have hvw : P₁ ^ (1 / 50 : ℝ) * P₁ ^ (-(1 / 50 : ℝ)) = 1 := by
    rw [← Real.rpow_add hP1pos]
    norm_num
  have hvQ : P₁ ^ (1 / 50 : ℝ) ≤ Q₁ := by
    refine le_trans ?_ hPQ
    calc P₁ ^ (1 / 50 : ℝ) ≤ P₁ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
      _ = P₁ := Real.rpow_one P₁
  have hQw : (1 : ℝ) ≤ Q₁ * P₁ ^ (-(1 / 50 : ℝ)) := by
    have hstep := mul_le_mul_of_nonneg_right hvQ (le_of_lt hw)
    linarith only [hstep, hvw]
  by_cases hbig : (Z : ℝ) * P₁ ^ (1 / 50 : ℝ) / Q₁ ≤ T
  · -- large `T`: the Montgomery--Vaughan mean value theorem is enough
    have hcoef : ∀ n, ‖(mrInd P₁ Q₁ Y n : ℂ) * f n‖ ≤ 1 := by
      intro n
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := blk6_mrInd_abs_le_one P₁ Q₁ Y n
      have h2 := hf1 n
      nlinarith only [h1, h2, abs_nonneg (mrInd P₁ Q₁ Y n), norm_nonneg (f n)]
    have hmvt := blk6_mvt hcoef hZnat (le_of_lt hT₀pos) hT
    -- algebra: `4 T / Z + 72 ≤ (C + 76) (T Q₁ / Z + 1) P₁ ^ (-1/50)`
    have hTv : (Z : ℝ) * P₁ ^ (1 / 50 : ℝ) ≤ T * Q₁ := by
      rw [div_le_iff₀ hQ1pos] at hbig
      linarith only [hbig]
    have hs : (0 : ℝ) ≤ T / (Z : ℝ) := by positivity
    have hid : T * Q₁ / (Z : ℝ) = T / (Z : ℝ) * Q₁ := by field_simp
    have hkey1 : T / (Z : ℝ) ≤ (T * Q₁ / (Z : ℝ) + 1) * P₁ ^ (-(1 / 50 : ℝ)) := by
      rw [hid]
      have hp : 0 ≤ T / (Z : ℝ) * (Q₁ * P₁ ^ (-(1 / 50 : ℝ)) - 1) :=
        mul_nonneg hs (by linarith only [hQw])
      linarith only [hp, hw]
    have hkey2 : (1 : ℝ) ≤ (T * Q₁ / (Z : ℝ) + 1) * P₁ ^ (-(1 / 50 : ℝ)) := by
      have hge : P₁ ^ (1 / 50 : ℝ) ≤ T / (Z : ℝ) * Q₁ := by
        rw [← hid, le_div_iff₀ hZ0]
        linarith only [hTv]
      have hstep := mul_le_mul_of_nonneg_right hge (le_of_lt hw)
      rw [hid]
      linarith only [hstep, hvw, hw]
    have hEnn : (0 : ℝ) ≤ (T * Q₁ / (Z : ℝ) + 1) * P₁ ^ (-(1 / 50 : ℝ)) := by
      linarith only [hkey2]
    have hCE : 0 ≤ C * ((T * Q₁ / (Z : ℝ) + 1) * P₁ ^ (-(1 / 50 : ℝ))) :=
      mul_nonneg (le_of_lt hC) hEnn
    have hfour : 4 * T / (Z : ℝ) = 4 * (T / (Z : ℝ)) := by ring
    have hfinal : 4 * T / (Z : ℝ) + 72
        ≤ (C + 76) * (T * Q₁ / (Z : ℝ) + 1) * P₁ ^ (-(1 / 50 : ℝ)) := by
      rw [hfour]
      linarith only [hkey1, hkey2, hCE]
    linarith only [hmvt, hfinal]
  · -- small `T`: the Matomaki--Radziwill core estimate
    push_neg at hbig
    have hcore' := hcore Y P₁ Q₁ hY₀ hP hPQ hlog hcase f hf1 hfm hG3 Z hZ1 hZ2 T hT
      (le_of_lt hbig)
    have hnn : (0 : ℝ) ≤ T * Q₁ / (Z : ℝ) := by positivity
    have h1 : 0 ≤ (C + 76) * (T * Q₁ / (Z : ℝ)) * P₁ ^ (-(1 / 50 : ℝ)) :=
      mul_nonneg (mul_nonneg (by linarith only [hC]) hnn) (le_of_lt hw)
    have h2 : (0 : ℝ) ≤ 76 * P₁ ^ (-(1 / 50 : ℝ)) := by linarith only [hw]
    linarith only [hcore', h1, h2]

/-! ### The glue: short minus long for `1_S * arith * chi` -/

private theorem blk6_window_subset {Z x h₂ h : ℕ} (hx : x ∈ Finset.Icc Z (2 * Z))
    (hh : h ≤ h₂) (hh₂ : h₂ ≤ Z) :
    Finset.Ioc x (x + h) ⊆ Finset.Ioc Z (3 * Z) := by
  rw [Finset.mem_Icc] at hx
  intro n hn
  rw [Finset.mem_Ioc] at hn ⊢
  omega

private theorem blk6_shortLong_cut {a : ℕ → ℂ} {Z x h₁ h₂ : ℕ}
    (hx : x ∈ Finset.Icc Z (2 * Z)) (hh : h₁ ≤ h₂) (hh₂ : h₂ ≤ Z) :
    shortLong (blk6_cut a Z) x h₁ h₂ = shortLong a x h₁ h₂ := by
  have e1 : winSum (blk6_cut a Z) x h₁ = winSum a x h₁ := by
    refine Finset.sum_congr rfl ?_
    intro n hn
    have := blk6_window_subset hx hh hh₂ hn
    simp only [blk6_cut, if_pos this]
  have e2 : winSum (blk6_cut a Z) x h₂ = winSum a x h₂ := by
    refine Finset.sum_congr rfl ?_
    intro n hn
    have := blk6_window_subset hx (le_refl h₂) hh₂ hn
    simp only [blk6_cut, if_pos this]
  unfold shortLong
  rw [e1, e2]

private theorem blk6_dpoly_cut (a : ℕ → ℂ) (Z : ℕ) (t : ℝ) :
    dpoly (blk6_cut a Z) Z t = dpoly a Z t := by
  unfold dpoly
  refine Finset.sum_congr rfl ?_
  intro n hn
  simp only [blk6_cut, if_pos hn]

private theorem blk6_mellinSq_cut (a : ℕ → ℂ) (Z : ℕ) (T₀ T : ℝ) :
    mellinSq (blk6_cut a Z) Z T₀ T = mellinSq a Z T₀ T := by
  unfold mellinSq
  rw [funext fun t => congrArg (fun z : ℂ => ‖z‖ ^ 2) (blk6_dpoly_cut a Z t)]

private theorem blk6_shortLong_real (g : ℕ → ℝ) (x h₁ h₂ : ℕ) :
    shortLong (fun n => ((g n : ℝ) : ℂ)) x h₁ h₂ = ((shortLongR g x h₁ h₂ : ℝ) : ℂ) := by
  unfold shortLong shortLongR winSum
  push_cast
  ring

/-- Short-minus-long mean square for `1_S * arith σ * χ` under GRH (`blk4` + `blk5` + engine). -/
theorem shortLong_grh (hGRH : GRH) :
    ∃ P₀ Y₀ C : ℝ, 10 ≤ P₀ ∧ 0 < C ∧ ∀ Y P₁ Q₁ : ℝ, Y₀ ≤ Y → P₀ ≤ P₁ → P₁ ≤ Q₁ →
      Real.log Q₁ ^ 800 ≤ P₁ →
      ((Real.log Y ^ 20 ≤ P₁ ∧ Q₁ ≤ Y ^ (1 / 100 : ℝ)) ∨
        Real.log Q₁ ≤ Real.log Y ^ (1 / 10 : ℝ)) →
      ∀ (σ : Bool) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q : ℝ) ≤ Real.log Y ^ 20 →
      ∀ Z h₁ : ℕ, Y ^ (1 / 2 : ℝ) ≤ Z → (Z : ℝ) ≤ 3 * Y → Q₁ ≤ h₁ →
        h₁ ≤ ⌊(Z : ℝ) / mrT0 P₁ Q₁ Y ^ 3⌋₊ →
        (1 / (Z : ℝ)) * ∑ x ∈ Finset.Icc Z (2 * Z),
          ‖shortLong (fun n => ((mrInd P₁ Q₁ Y n * arith σ n : ℝ) : ℂ) * χ (n : ZMod q))
            x h₁ ⌊(Z : ℝ) / mrT0 P₁ Q₁ Y ^ 3⌋₊‖ ^ 2 ≤
          C * (P₁ ^ (-(1 / 50 : ℝ)) + 1 / mrT0 P₁ Q₁ Y) := by
  obtain ⟨Cp, hCp, hpars⟩ := parseval_shortLong
  obtain ⟨Pe, Ye, Ce, hPe, hCe, heng⟩ := engine_mellin
  obtain ⟨Yg, hYg0, hgp⟩ := grh_prime_poly hGRH
  obtain ⟨Yt, hYt0, hT0b⟩ := mrT0_bounds
  refine ⟨max 10 Pe, max (max Ye Yg) (max Yt 16), Cp * (Ce + 1), le_max_left _ _,
    mul_pos hCp (by linarith only [hCe]), ?_⟩
  intro Y P₁ Q₁ hY hP hPQ hlog hcase σ q hq0 χ hq Z h₁ hZ1 hZ2 hQh hh
  haveI : NeZero q := hq0
  have hYe : Ye ≤ Y := le_trans (le_trans (le_max_left Ye Yg) (le_max_left _ _)) hY
  have hYgY : Yg ≤ Y := le_trans (le_trans (le_max_right Ye Yg) (le_max_left _ _)) hY
  have hYtY : Yt ≤ Y := le_trans (le_trans (le_max_left Yt 16) (le_max_right _ _)) hY
  have hY16 : (16 : ℝ) ≤ Y := le_trans (le_trans (le_max_right Yt 16) (le_max_right _ _)) hY
  have hPe' : Pe ≤ P₁ := le_trans (le_max_right 10 Pe) hP
  have hP10 : (10 : ℝ) ≤ P₁ := le_trans (le_max_left 10 Pe) hP
  have hPexp : Real.exp 1 ≤ P₁ := blk6_exp_one_le hP10
  have hlogY : (1 : ℝ) ≤ Real.log Y := blk6_log_ge_one hY16
  have hY0 : (0 : ℝ) < Y := by linarith only [hY16]
  have hP1 : (1 : ℝ) ≤ P₁ := by linarith only [hP10]
  have hP1pos : (0 : ℝ) < P₁ := by linarith only [hP1]
  have hQ1 : (1 : ℝ) ≤ Q₁ := le_trans hP1 hPQ
  have hwpos : (0 : ℝ) < P₁ ^ (-(1 / 50 : ℝ)) := Real.rpow_pos_of_pos hP1pos _
  obtain ⟨hJ1, hJP, hJmin⟩ := mrJ_spec (P₁ := P₁) (Q₁ := Q₁) (Y := Y) hPexp hPQ
  obtain ⟨hT0low, hT0high⟩ := hT0b P₁ Q₁ Y hYtY hPexp hPQ hcase
  have hT₀pos : 0 < mrT0 P₁ Q₁ Y := blk6_mrT0_pos P₁ Q₁ Y
  have hlogpow : (1 : ℝ) ≤ Real.log Y ^ 20 := one_le_pow₀ hlogY
  have hT₀1 : (1 : ℝ) ≤ mrT0 P₁ Q₁ Y := le_trans hlogpow hT0low
  have hZpos : (1 : ℝ) ≤ (Z : ℝ) := by
    refine le_trans ?_ hZ1
    exact Real.one_le_rpow (by linarith only [hY16]) (by norm_num)
  have hZ0 : (0 : ℝ) < (Z : ℝ) := by linarith only [hZpos]
  -- the multiplicative function `arith σ * χ`
  have hf1 : ∀ n : ℕ, ‖((arith σ n : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤ 1 := by
    intro n
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := blk6_arith_abs_le_one σ n
    have h2 := DirichletCharacter.norm_le_one χ (n : ZMod q)
    nlinarith only [h1, h2, abs_nonneg (arith σ n), norm_nonneg (χ (n : ZMod q))]
  have hfm : ∀ m n : ℕ, Nat.Coprime m n →
      ((arith σ (m * n) : ℝ) : ℂ) * χ ((m * n : ℕ) : ZMod q)
        = (((arith σ m : ℝ) : ℂ) * χ (m : ZMod q)) *
          (((arith σ n : ℝ) : ℂ) * χ (n : ZMod q)) := by
    intro m n hmn
    rw [blk6_arith_mul hmn]
    push_cast
    rw [map_mul]
    ring
  have hG3 : G3Hyp (fun n => ((arith σ n : ℝ) : ℂ) * χ (n : ZMod q)) P₁ Q₁ Y := by
    intro y y' t hy1 hy2 hyy' hy'2 ht1 ht2
    have hylog : Real.log Y ^ 20 ≤ y := le_trans hJP hy1
    have hyY : y ≤ Y := by
      have hsq : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt (le_of_lt hY0)
      have h1 : Y ^ (1 / 100 : ℝ) ≤ Real.sqrt Y := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hY16]) (by norm_num)
      have h2 : (4 : ℝ) ≤ Real.sqrt Y := by
        have h4 : Real.sqrt 16 ≤ Real.sqrt Y := Real.sqrt_le_sqrt hY16
        have h5 : Real.sqrt 16 = 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
        linarith only [h4, h5]
      have h3 : 2 * Real.sqrt Y ≤ Real.sqrt Y * Real.sqrt Y := by nlinarith only [h2]
      linarith only [hy2, hT0high, h1, h3, hsq]
    have hq100 : (q : ℝ) ≤ Real.log Y ^ 100 :=
      le_trans hq (pow_le_pow_right₀ hlogY (by norm_num))
    have hbase := hgp Y hYgY q χ hq100 y y' t hylog hyY hyy' hy'2 ht1 ht2
    have hpp : primePoly (fun n => ((arith σ n : ℝ) : ℂ) * χ (n : ZMod q)) y y' t
        = -primePoly (fun n => χ (n : ZMod q)) y y' t := by
      unfold primePoly
      rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero ?_
      intro p hp
      rw [Finset.mem_filter] at hp
      show ((arith σ p : ℝ) : ℂ) * χ (p : ZMod q) * (p : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
          + χ (p : ZMod q) * (p : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) = 0
      rw [blk6_arith_prime σ hp.2]
      push_cast
      ring
    rw [hpp, norm_neg]
    exact hbase
  -- the truncated coefficient sequence
  have hfbound : ∀ n : ℕ, ‖((mrInd P₁ Q₁ Y n * arith σ n : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤ 1 := by
    intro n
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have h1 := blk6_mrInd_abs_le_one P₁ Q₁ Y n
    have h2 := blk6_arith_abs_le_one σ n
    have h3 := DirichletCharacter.norm_le_one χ (n : ZMod q)
    have hma : |mrInd P₁ Q₁ Y n| * |arith σ n| ≤ 1 := by
      nlinarith only [h1, h2, abs_nonneg (mrInd P₁ Q₁ Y n), abs_nonneg (arith σ n)]
    nlinarith only [hma, h3, norm_nonneg (χ (n : ZMod q)),
      mul_nonneg (abs_nonneg (mrInd P₁ Q₁ Y n)) (abs_nonneg (arith σ n))]
  have hcutbound : ∀ n : ℕ,
      ‖blk6_cut (fun n => ((mrInd P₁ Q₁ Y n * arith σ n : ℝ) : ℂ) * χ (n : ZMod q)) Z n‖ ≤ 1 := by
    intro n
    simp only [blk6_cut]
    split
    · exact hfbound n
    · simp
  have hcutsupp : ∀ n : ℕ, n ≤ Z ∨ 3 * Z < n →
      blk6_cut (fun n => ((mrInd P₁ Q₁ Y n * arith σ n : ℝ) : ℂ) * χ (n : ZMod q)) Z n = 0 := by
    intro n hn
    simp only [blk6_cut]
    rw [if_neg]
    intro hmem
    rw [Finset.mem_Ioc] at hmem
    omega
  have hcube : (1 : ℝ) ≤ mrT0 P₁ Q₁ Y ^ 3 := one_le_pow₀ hT₀1
  have hh₂Z : ⌊(Z : ℝ) / mrT0 P₁ Q₁ Y ^ 3⌋₊ ≤ Z := by
    have hle : (Z : ℝ) / mrT0 P₁ Q₁ Y ^ 3 ≤ (Z : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hcube, hZpos]
    calc ⌊(Z : ℝ) / mrT0 P₁ Q₁ Y ^ 3⌋₊ ≤ ⌊((Z : ℕ) : ℝ)⌋₊ := Nat.floor_mono hle
      _ = Z := Nat.floor_natCast Z
  have hh₁1 : 1 ≤ h₁ := by
    have hge : (1 : ℝ) ≤ (h₁ : ℝ) := le_trans (le_trans hP1 hPQ) hQh
    exact_mod_cast hge
  have hfl : ((⌊(Z : ℝ) / mrT0 P₁ Q₁ Y ^ 3⌋₊ : ℕ) : ℝ) * mrT0 P₁ Q₁ Y ^ 3 ≤ (Z : ℝ) := by
    rw [← le_div_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)
  have hmel : ∀ T : ℝ, mrT0 P₁ Q₁ Y ≤ T →
      mellinSq (blk6_cut (fun n => ((mrInd P₁ Q₁ Y n * arith σ n : ℝ) : ℂ) * χ (n : ZMod q)) Z)
        Z (mrT0 P₁ Q₁ Y) T ≤ Ce * P₁ ^ (-(1 / 50 : ℝ)) * (T * (h₁ : ℝ) / (Z : ℝ) + 1) := by
    intro T hT
    rw [blk6_mellinSq_cut]
    have hTpos : (0 : ℝ) < T := lt_of_lt_of_le hT₀pos hT
    have heq : (fun n : ℕ => (mrInd P₁ Q₁ Y n : ℂ) * (((arith σ n : ℝ) : ℂ) * χ (n : ZMod q)))
        = (fun n : ℕ => ((mrInd P₁ Q₁ Y n * arith σ n : ℝ) : ℂ) * χ (n : ZMod q)) := by
      funext n
      push_cast
      ring
    have hb : mellinSq (fun n : ℕ => ((mrInd P₁ Q₁ Y n * arith σ n : ℝ) : ℂ) * χ (n : ZMod q)) Z
        (mrT0 P₁ Q₁ Y) T ≤ Ce * (T * Q₁ / (Z : ℝ) + 1) * P₁ ^ (-(1 / 50 : ℝ)) := by
      rw [← heq]
      exact heng Y P₁ Q₁ hYe hPe' hPQ hlog hcase _ hf1 hfm hG3 Z hZ1 hZ2 T hT
    refine le_trans hb ?_
    have hQhle : T * Q₁ / (Z : ℝ) ≤ T * (h₁ : ℝ) / (Z : ℝ) := by
      gcongr
    have hprod : (0 : ℝ) ≤ Ce * P₁ ^ (-(1 / 50 : ℝ)) *
        (T * (h₁ : ℝ) / (Z : ℝ) - T * Q₁ / (Z : ℝ)) :=
      mul_nonneg (mul_nonneg (le_of_lt hCe) (le_of_lt hwpos)) (by linarith only [hQhle])
    linarith only [hprod]
  have hmain := hpars Z h₁ ⌊(Z : ℝ) / mrT0 P₁ Q₁ Y ^ 3⌋₊ (mrT0 P₁ Q₁ Y)
      (Ce * P₁ ^ (-(1 / 50 : ℝ)))
      (blk6_cut (fun n => ((mrInd P₁ Q₁ Y n * arith σ n : ℝ) : ℂ) * χ (n : ZMod q)) Z)
      hh₁1 hh hh₂Z hT₀1 hfl (by positivity) hcutbound hcutsupp hmel
  have hsum : ∑ x ∈ Finset.Icc Z (2 * Z),
      ‖shortLong (blk6_cut
          (fun n => ((mrInd P₁ Q₁ Y n * arith σ n : ℝ) : ℂ) * χ (n : ZMod q)) Z)
        x h₁ ⌊(Z : ℝ) / mrT0 P₁ Q₁ Y ^ 3⌋₊‖ ^ 2
      = ∑ x ∈ Finset.Icc Z (2 * Z),
      ‖shortLong (fun n => ((mrInd P₁ Q₁ Y n * arith σ n : ℝ) : ℂ) * χ (n : ZMod q))
        x h₁ ⌊(Z : ℝ) / mrT0 P₁ Q₁ Y ^ 3⌋₊‖ ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    rw [blk6_shortLong_cut hx hh hh₂Z]
  rw [hsum] at hmain
  refine le_trans hmain ?_
  have hu : (0 : ℝ) ≤ 1 / mrT0 P₁ Q₁ Y := by positivity
  have p1 : (0 : ℝ) ≤ Cp * Ce * (1 / mrT0 P₁ Q₁ Y) :=
    mul_nonneg (mul_nonneg (le_of_lt hCp) (le_of_lt hCe)) hu
  have p2 : (0 : ℝ) ≤ Cp * P₁ ^ (-(1 / 50 : ℝ)) :=
    mul_nonneg (le_of_lt hCp) (le_of_lt hwpos)
  linarith only [p1, p2]

/-- The real `mu` case of `shortLong_grh` (`σ = false`, `q = 1`), used by Part 1. -/
theorem shortLong_mu (hGRH : GRH) :
    ∃ P₀ Y₀ C : ℝ, 10 ≤ P₀ ∧ 0 < C ∧ ∀ Y P₁ Q₁ : ℝ, Y₀ ≤ Y → P₀ ≤ P₁ → P₁ ≤ Q₁ →
      Real.log Q₁ ^ 800 ≤ P₁ →
      ((Real.log Y ^ 20 ≤ P₁ ∧ Q₁ ≤ Y ^ (1 / 100 : ℝ)) ∨
        Real.log Q₁ ≤ Real.log Y ^ (1 / 10 : ℝ)) →
      ∀ Z h₁ : ℕ, Y ^ (1 / 2 : ℝ) ≤ Z → (Z : ℝ) ≤ 3 * Y → Q₁ ≤ h₁ →
        h₁ ≤ ⌊(Z : ℝ) / mrT0 P₁ Q₁ Y ^ 3⌋₊ →
        (1 / (Z : ℝ)) * ∑ x ∈ Finset.Icc Z (2 * Z),
          (shortLongR (fun n => mrInd P₁ Q₁ Y n * muR n) x h₁
            ⌊(Z : ℝ) / mrT0 P₁ Q₁ Y ^ 3⌋₊) ^ 2 ≤
          C * (P₁ ^ (-(1 / 50 : ℝ)) + 1 / mrT0 P₁ Q₁ Y) := by
  obtain ⟨P₀, Y₀, C, hP₀, hC, hmain⟩ := shortLong_grh hGRH
  refine ⟨P₀, max Y₀ 16, C, hP₀, hC, ?_⟩
  intro Y P₁ Q₁ hY hP hPQ hlog hcase Z h₁ hZ1 hZ2 hQh hh
  have hY₀ : Y₀ ≤ Y := le_trans (le_max_left _ _) hY
  have hY16 : (16 : ℝ) ≤ Y := le_trans (le_max_right _ _) hY
  have hlogY : (1 : ℝ) ≤ Real.log Y := blk6_log_ge_one hY16
  haveI : NeZero (1 : ℕ) := ⟨one_ne_zero⟩
  have hq : ((1 : ℕ) : ℝ) ≤ Real.log Y ^ 20 := by
    push_cast
    exact one_le_pow₀ hlogY
  have hkey := hmain Y P₁ Q₁ hY₀ hP hPQ hlog hcase false 1 (1 : DirichletCharacter ℂ 1) hq
    Z h₁ hZ1 hZ2 hQh hh
  have hfn : (fun n : ℕ => ((mrInd P₁ Q₁ Y n * arith false n : ℝ) : ℂ)
        * (1 : DirichletCharacter ℂ 1) (n : ZMod 1))
      = (fun n : ℕ => ((mrInd P₁ Q₁ Y n * muR n : ℝ) : ℂ)) := by
    funext n
    haveI : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.2 rfl
    rw [Subsingleton.elim ((n : ZMod 1)) (1 : ZMod 1), map_one, mul_one]
    unfold arith
    simp
  have hsum : ∑ x ∈ Finset.Icc Z (2 * Z),
      (shortLongR (fun n => mrInd P₁ Q₁ Y n * muR n) x h₁
        ⌊(Z : ℝ) / mrT0 P₁ Q₁ Y ^ 3⌋₊) ^ 2
      = ∑ x ∈ Finset.Icc Z (2 * Z),
      ‖shortLong (fun n : ℕ => ((mrInd P₁ Q₁ Y n * arith false n : ℝ) : ℂ)
          * (1 : DirichletCharacter ℂ 1) (n : ZMod 1))
        x h₁ ⌊(Z : ℝ) / mrT0 P₁ Q₁ Y ^ 3⌋₊‖ ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [hfn, blk6_shortLong_real, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hsum]
  exact hkey

end
end Mr2016
