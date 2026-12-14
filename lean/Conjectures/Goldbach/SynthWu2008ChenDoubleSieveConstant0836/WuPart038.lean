import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart032
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart033

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.ProductionDyadicConductorGeometry

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators

noncomputable section

structure ProductionConductorBlockGeometry (N Q C : ℕ) where
  index : Finset ℕ
  cell : ℕ → Finset ℕ
  lower_pos : ∀ i ∈ index, 0 < i
  levels : ∀ i ∈ index, ∀ d ∈ cell i, i ≤ d
  pairwise : (↑index : Set ℕ).PairwiseDisjoint cell
  cover : index.biUnion cell = highConductorSet N Q C
  inv_lower_sum_le : (∑ i ∈ index, (i : ℝ)⁻¹) ≤
    2 / (logConductorThreshold N C : ℝ)
  lower_sum_le : (∑ i ∈ index, (i : ℝ)) ≤ 2 * (Q : ℝ)

private def wu171_dyadicDepth (R Q : ℕ) : ℕ := Nat.log 2 (Q / R) + 1

private def wu171_dyadicLowers (R Q : ℕ) : Finset ℕ :=
  if R < Q then
    (Finset.range (wu171_dyadicDepth R Q)).image fun j => R * 2 ^ j
  else ∅

private def wu171_dyadicCell (N Q C i : ℕ) : Finset ℕ :=
  (highConductorSet N Q C).filter fun d => i < d ∧ d ≤ 2 * i

private lemma wu171_exists_dyadic_exponent_of_mem {R Q i : ℕ}
    (hi : i ∈ wu171_dyadicLowers R Q) :
    ∃ j ∈ Finset.range (wu171_dyadicDepth R Q), R * 2 ^ j = i := by
  by_cases hRQ : R < Q
  · exact Finset.mem_image.mp (by simpa [wu171_dyadicLowers, hRQ] using hi)
  · simp [wu171_dyadicLowers, hRQ] at hi

private lemma wu171_sum_two_pow (k : ℕ) :
    ∑ j ∈ Finset.range k, (2 : ℕ) ^ j = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hk : 0 < 2 ^ k := pow_pos (by omega) _
      rw [pow_succ]
      omega

private lemma wu171_sum_inv_two_pow_le_two (k : ℕ) :
    (∑ j ∈ Finset.range k, ((2 : ℝ) ^ j)⁻¹) ≤ 2 := by
  rw [show (∑ j ∈ Finset.range k, ((2 : ℝ) ^ j)⁻¹) =
      ∑ j ∈ Finset.range k, ((2 : ℝ)⁻¹) ^ j by
    apply Finset.sum_congr rfl
    intro j hj
    simp]
  rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
  have hp : 0 ≤ ((2 : ℝ)⁻¹) ^ k := by positivity
  norm_num
  linarith

private lemma wu171_dyadicLower_injective (R : ℕ) (hR : 0 < R) :
    Function.Injective (fun j => R * 2 ^ j) := by
  intro i j hij
  have : 2 ^ i = 2 ^ j := by
    exact Nat.eq_of_mul_eq_mul_left (by omega) hij
  exact (pow_right_injective₀ (by norm_num : (0 : ℕ) < 2)
    (by norm_num : (2 : ℕ) ≠ 1)) this

private lemma wu171_dyadic_cover_aux (R Q d : ℕ) (hR : 0 < R) (hRd : R < d)
    (hdQ : d ≤ Q) :
    ∃ j < wu171_dyadicDepth R Q, R * 2 ^ j < d ∧ d ≤ 2 * (R * 2 ^ j) := by
  let x := (d - 1) / R
  have hx : 0 < x := by
    dsimp [x]
    exact Nat.div_pos (by omega) hR
  let j := Nat.log 2 x
  have hlo : R * 2 ^ j < d := by
    have hp : 2 ^ j ≤ x := Nat.pow_log_le_self 2 (Nat.ne_of_gt hx)
    have hmul : R * 2 ^ j ≤ d - 1 := by
      calc
        R * 2 ^ j ≤ R * x := Nat.mul_le_mul_left R hp
        _ ≤ d - 1 := Nat.mul_div_le _ _
    omega
  have hhi : d ≤ 2 * (R * 2 ^ j) := by
    have hxlt : x < 2 ^ (j + 1) := by
      simpa [j] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
    have hdiv : d - 1 < R * 2 ^ (j + 1) := by
      have := Nat.lt_mul_of_div_lt hxlt hR
      simpa [x, mul_comm] using this
    rw [pow_succ] at hdiv
    calc
      d ≤ R * (2 ^ j * 2) := by omega
      _ = 2 * (R * 2 ^ j) := by ring
  have hj : j < wu171_dyadicDepth R Q := by
    have hxQ : x ≤ Q / R := Nat.div_le_div_right (by omega)
    have hlog := Nat.log_mono_right (b := 2) hxQ
    dsimp [wu171_dyadicDepth]
    omega
  exact ⟨j, hj, hlo, hhi⟩

private lemma wu171_dyadic_cells_pairwise (N Q C R : ℕ) (_hR : 0 < R) :
    (↑(wu171_dyadicLowers R Q) : Set ℕ).PairwiseDisjoint (wu171_dyadicCell N Q C) := by
  intro i hi j hj hij
  change Disjoint (wu171_dyadicCell N Q C i) (wu171_dyadicCell N Q C j)
  rw [Finset.disjoint_left]
  intro d hdi hdj
  simp only [wu171_dyadicCell, Finset.mem_filter] at hdi hdj
  rcases wu171_exists_dyadic_exponent_of_mem hi with ⟨a, ha, rfl⟩
  rcases wu171_exists_dyadic_exponent_of_mem hj with ⟨b, hb, hab⟩
  subst j
  have hab' : a ≠ b := by
    intro h
    subst b
    exact hij rfl
  rcases lt_or_gt_of_ne hab' with hablt | hbalt
  · have hp : 2 ^ (a + 1) ≤ 2 ^ b :=
      (pow_right_strictMono₀ (by norm_num : (1 : ℕ) < 2)).monotone (by omega)
    rw [pow_succ] at hp
    have : 2 * (R * 2 ^ a) ≤ R * 2 ^ b := by
      nlinarith
    omega
  · have hp : 2 ^ (b + 1) ≤ 2 ^ a :=
      (pow_right_strictMono₀ (by norm_num : (1 : ℕ) < 2)).monotone (by omega)
    rw [pow_succ] at hp
    have : 2 * (R * 2 ^ b) ≤ R * 2 ^ a := by
      nlinarith
    omega

noncomputable def productionConductorBlockGeometry
    (N Q C : ℕ) (hR : 0 < logConductorThreshold N C) :
    ProductionConductorBlockGeometry N Q C := by
  let R := logConductorThreshold N C
  let I := wu171_dyadicLowers R Q
  let cell := wu171_dyadicCell N Q C
  refine
    { index := I
      cell := cell
      lower_pos := ?_
      levels := ?_
      pairwise := ?_
      cover := ?_
      inv_lower_sum_le := ?_
      lower_sum_le := ?_ }
  · intro i hi
    rcases wu171_exists_dyadic_exponent_of_mem hi with ⟨j, hj, rfl⟩
    exact Nat.mul_pos hR (pow_pos (by norm_num) _)
  · intro i hi d hd
    exact (Finset.mem_filter.mp hd).2.1.le
  · exact wu171_dyadic_cells_pairwise N Q C R hR
  · ext d
    constructor
    · intro hd
      rw [Finset.mem_biUnion] at hd
      rcases hd with ⟨i, hi, hdi⟩
      exact (Finset.mem_filter.mp hdi).1
    · intro hd
      have hmem := Finset.mem_filter.mp hd
      have hRd : R < d := hmem.2
      have hdQ : d ≤ Q := (Finset.mem_Icc.mp hmem.1).2
      rcases wu171_dyadic_cover_aux R Q d hR hRd hdQ with ⟨j, hj, hlo, hhi⟩
      rw [Finset.mem_biUnion]
      refine ⟨R * 2 ^ j, ?_, ?_⟩
      · have hRQ : R < Q := hRd.trans_le hdQ
        simp only [I, wu171_dyadicLowers, ite_eq_left hRQ]
        exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
      · exact Finset.mem_filter.mpr ⟨hd, hlo, hhi⟩
  · by_cases hRQ : R < Q
    · change (∑ i ∈ wu171_dyadicLowers R Q, (i : ℝ)⁻¹) ≤ 2 / (R : ℝ)
      rw [wu171_dyadicLowers, ite_eq_left hRQ]
      rw [Finset.sum_image (f := fun i : ℕ => ((i : ℝ)⁻¹))
        (wu171_dyadicLower_injective R hR).injOn]
      rw [show (∑ j ∈ Finset.range (wu171_dyadicDepth R Q), ((R * 2 ^ j : ℕ) : ℝ)⁻¹) =
        (R : ℝ)⁻¹ * ∑ j ∈ Finset.range (wu171_dyadicDepth R Q), ((2 : ℝ) ^ j)⁻¹ by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        push_cast
        rw [mul_inv]]
      have := wu171_sum_inv_two_pow_le_two (wu171_dyadicDepth R Q)
      have hRreal : (0 : ℝ) ≤ (R : ℝ)⁻¹ := by positivity
      calc
        (R : ℝ)⁻¹ * ∑ j ∈ Finset.range (wu171_dyadicDepth R Q), ((2 : ℝ) ^ j)⁻¹ ≤
            (R : ℝ)⁻¹ * 2 := mul_le_mul_of_nonneg_left this hRreal
        _ = 2 / (R : ℝ) := by ring
    · simp [I, wu171_dyadicLowers, hRQ, div_nonneg]
  · by_cases hRQ : R < Q
    · change (∑ i ∈ wu171_dyadicLowers R Q, (i : ℝ)) ≤ 2 * (Q : ℝ)
      rw [wu171_dyadicLowers, ite_eq_left hRQ]
      rw [Finset.sum_image (f := fun i : ℕ => (i : ℝ))
        (wu171_dyadicLower_injective R hR).injOn]
      push_cast
      rw [← Finset.mul_sum]
      norm_cast
      rw [wu171_sum_two_pow]
      have hdiv : R * (Q / R) ≤ Q := Nat.mul_div_le Q R
      have hqdiv : Q / R ≠ 0 := by
        exact Nat.ne_of_gt (Nat.div_pos hRQ.le hR)
      have hp := Nat.pow_log_le_self 2 hqdiv
      have hpow : 2 ^ wu171_dyadicDepth R Q ≤ 2 * (Q / R) := by
        dsimp [wu171_dyadicDepth]
        rw [pow_succ]
        simpa [mul_comm] using Nat.mul_le_mul_left 2 hp
      have : R * (2 ^ wu171_dyadicDepth R Q - 1) ≤ 2 * Q := by
        calc
          R * (2 ^ wu171_dyadicDepth R Q - 1) ≤ R * 2 ^ wu171_dyadicDepth R Q :=
            Nat.mul_le_mul_left R (Nat.sub_le _ _)
          _ ≤ R * (2 * (Q / R)) := Nat.mul_le_mul_left R hpow
          _ = 2 * (R * (Q / R)) := by ring
          _ ≤ 2 * Q := Nat.mul_le_mul_left 2 hdiv
      exact_mod_cast this
    · simp [I, wu171_dyadicLowers, hRQ]

theorem productionConductorBlockGeometry_cell_subset_Ioc
    (N Q C : ℕ) (hR : 0 < logConductorThreshold N C) (i : ℕ) :
    (productionConductorBlockGeometry N Q C hR).cell i ⊆
      Finset.Ioc i (2 * i) := by
  intro d hd
  change d ∈ wu171_dyadicCell N Q C i at hd
  exact Finset.mem_Ioc.mpr (Finset.mem_filter.mp hd).2

theorem productionConductorBlockGeometry_index_card_le_log2
    (N Q C : ℕ) (hR : 0 < logConductorThreshold N C) (hQ : Q ≤ N) :
    (productionConductorBlockGeometry N Q C hR).index.card ≤ Nat.log2 N + 1 := by
  unfold productionConductorBlockGeometry
  dsimp only
  unfold wu171_dyadicLowers wu171_dyadicDepth
  split_ifs with hRQ
  · calc
      (Finset.image (fun j => logConductorThreshold N C * 2 ^ j)
          (Finset.range (Nat.log 2 (Q / logConductorThreshold N C) + 1))).card ≤
          (Finset.range (Nat.log 2 (Q / logConductorThreshold N C) + 1)).card :=
        Finset.card_image_le
      _ = Nat.log 2 (Q / logConductorThreshold N C) + 1 := by simp
      _ ≤ Nat.log2 N + 1 := by
        rw [Nat.log2_eq_log_two]
        gcongr
        exact (Nat.div_le_self Q _).trans hQ
  · simp

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Vaughan.ProductionVaughanTypeIElementaryPeriodCauchy

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators ArithmeticFunction ComplexConjugate

noncomputable section

private lemma wu177_moebius_complex_norm_le_one (d : ℕ) :
    ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 1 := by
  rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> simp [h]

private lemma wu177_shortRange_card_le (y u : ℕ) :
    (vaughanTypeIShortRange y u).card ≤ u := by
  calc
    (vaughanTypeIShortRange y u).card ≤ (Finset.Icc 1 u).card := by
      apply Finset.card_le_card
      intro d hd
      exact Finset.mem_Icc.mpr
        ⟨(mem_vaughanTypeIShortRange.mp hd).1,
          (mem_vaughanTypeIShortRange.mp hd).2.2⟩
    _ ≤ u := by simp [Nat.card_Icc]

private lemma wu177_log_div_succ_le_log_succ {y N d : ℕ} (hy : y ≤ N) :
    Real.log (y / d + 1 : ℕ) ≤ Real.log (N + 1 : ℕ) := by
  apply Real.strictMonoOn_log.monotoneOn
  · show (0 : ℝ) < (y / d + 1 : ℕ)
    positivity
  · show (0 : ℝ) < (N + 1 : ℕ)
    positivity
  · exact_mod_cast Nat.succ_le_succ ((Nat.div_le_self y d).trans hy)

private lemma wu177_vonMangoldt_le_log_succ {e v : ℕ} (he : 0 < e) (hev : e ≤ v) :
    ArithmeticFunction.vonMangoldt e ≤ Real.log (v + 1 : ℕ) := by
  have hmem : e ∈ e.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, he.ne'⟩
  calc
    ArithmeticFunction.vonMangoldt e ≤
        ∑ r ∈ e.divisors, ArithmeticFunction.vonMangoldt r := by
      exact Finset.single_le_sum
        (s := e.divisors) (f := fun r => ArithmeticFunction.vonMangoldt r)
        (fun r _ => ArithmeticFunction.vonMangoldt_nonneg) hmem
    _ = Real.log (e : ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ ≤ Real.log (v + 1 : ℕ) := by
      apply Real.strictMonoOn_log.monotoneOn
      · show (0 : ℝ) < (e : ℕ)
        positivity
      · show (0 : ℝ) < (v + 1 : ℕ)
        positivity
      · exact_mod_cast hev.trans (Nat.le_succ v)

theorem norm_vaughanTypeIFirstLong_le_elementaryCauchy
    {N y u q : ℕ} (hy : y ≤ N) (hq : 1 < q)
    (χ : PrimitiveCharacter q) :
    ‖vaughanTypeIFirstLong (fun _ => 1) y u q χ‖ ≤
      4 * u * q * Real.log (N + 1 : ℕ) := by
  let D := vaughanTypeIShortRange y u
  let A : ℕ → ℂ := fun d =>
    ((ArithmeticFunction.moebius d : ℤ) : ℂ) * χ.1 (d : ZMod q)
  let B : ℕ → ℂ := fun d =>
    ∑ m ∈ Finset.Icc 1 (y / d),
      (Real.log (m : ℝ) : ℂ) * χ.1 (m : ZMod q)
  have hA : (∑ d ∈ D, ‖A d‖ ^ 2) ≤ (u : ℝ) := by
    calc
      _ ≤ ∑ _d ∈ D, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        apply pow_le_one₀ (norm_nonneg _)
        simp only [A, norm_mul]
        calc
          ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ *
              ‖χ.1 (d : ZMod q)‖ ≤ 1 * 1 :=
            mul_le_mul (wu177_moebius_complex_norm_le_one d) (χ.1.norm_le_one _)
              (norm_nonneg _) (by norm_num)
          _ = 1 := by norm_num
      _ = (D.card : ℕ) := by simp
      _ ≤ (u : ℝ) := by exact_mod_cast wu177_shortRange_card_le y u
  let L := Real.log (N + 1 : ℕ)
  have hBpoint (d : ℕ) : ‖B d‖ ≤ 4 * q * L := by
    calc
      ‖B d‖ ≤ 4 * q * Real.log (y / d + 1 : ℕ) := by
        simpa [B, Nat.cast_add, Nat.cast_one] using
          (primitiveCharacter_logWeight_Icc_norm_le (M := y / d) hq χ)
      _ ≤ 4 * q * L := by
        apply mul_le_mul_of_nonneg_left (wu177_log_div_succ_le_log_succ hy)
        positivity
  have hB : (∑ d ∈ D, ‖B d‖ ^ 2) ≤ (u : ℝ) * (4 * q * L) ^ 2 := by
    calc
      _ ≤ ∑ _d ∈ D, (4 * q * L) ^ 2 := by
        apply Finset.sum_le_sum
        intro d hd
        exact pow_le_pow_left₀ (norm_nonneg _) (hBpoint d) 2
      _ = (D.card : ℕ) * (4 * q * L) ^ 2 := by simp
      _ ≤ (u : ℝ) * (4 * q * L) ^ 2 := by
        gcongr
        exact_mod_cast wu177_shortRange_card_le y u
  have hc := finiteComplexCauchy D A B
  have hid : vaughanTypeIFirstLong (fun _ => 1) y u q χ =
      ∑ d ∈ D, A d * B d := by
    unfold vaughanTypeIFirstLong
    simp only [one_mul, D, A, B]
  rw [← hid] at hc
  have hsquare : ‖vaughanTypeIFirstLong (fun _ => 1) y u q χ‖ ^ 2 ≤
      (4 * u * q * L) ^ 2 := by
    calc
      _ ≤ (∑ d ∈ D, ‖A d‖ ^ 2) * (∑ d ∈ D, ‖B d‖ ^ 2) := hc
      _ ≤ (u : ℝ) * ((u : ℝ) * (4 * q * L) ^ 2) := by gcongr
      _ = (4 * u * q * L) ^ 2 := by ring
  have ht : 0 ≤ 4 * (u : ℝ) * q * L := by
    dsimp [L]
    positivity
  exact (sq_le_sq₀ (norm_nonneg _) ht).mp hsquare

theorem norm_vaughanTypeIMiddleLong_le_elementaryCauchy
    {N y u v q : ℕ} (_hy : y ≤ N) (hq : 1 < q)
    (χ : PrimitiveCharacter q) :
    ‖vaughanTypeIMiddleLong (fun _ => 1) y u v q χ‖ ≤
      2 * u * v * q * Real.log (v + 1 : ℕ) := by
  let D := vaughanTypeIShortRange y u
  let E := vaughanTypeIShortRange y v
  let R := D ×ˢ E
  have hcard : R.card ≤ u * v := by
    rw [show R.card = D.card * E.card by simp [R]]
    exact Nat.mul_le_mul (wu177_shortRange_card_le y u) (wu177_shortRange_card_le y v)
  let A : ℕ × ℕ → ℂ := fun de =>
    ((((ArithmeticFunction.moebius de.1 : ℤ) : ℂ) *
      (ArithmeticFunction.vonMangoldt de.2 : ℂ)) *
      χ.1 (de.1 : ZMod q) * χ.1 (de.2 : ZMod q))
  let B : ℕ × ℕ → ℂ := fun de =>
    ∑ m ∈ Finset.Icc 1 (y / (de.1 * de.2)), χ.1 (m : ZMod q)
  let L := Real.log (v + 1 : ℕ)
  have hApoint (de : ℕ × ℕ) (hde : de ∈ R) : ‖A de‖ ≤ L := by
    have he := mem_vaughanTypeIShortRange.mp (Finset.mem_product.mp hde).2
    simp only [A, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hΛ0 := ArithmeticFunction.vonMangoldt_nonneg (n := de.2)
    rw [abs_of_nonneg hΛ0]
    calc
      _ ≤ 1 * L * 1 * 1 := by
        gcongr
        · exact wu177_moebius_complex_norm_le_one de.1
        · exact wu177_vonMangoldt_le_log_succ he.1 he.2.2
        · exact χ.1.norm_le_one _
        · exact χ.1.norm_le_one _
      _ = L := by ring
  have hA : (∑ de ∈ R, ‖A de‖ ^ 2) ≤
      ((u : ℝ) * v) * L ^ 2 := by
    calc
      _ ≤ ∑ _de ∈ R, L ^ 2 := by
        apply Finset.sum_le_sum
        intro de hde
        exact pow_le_pow_left₀ (norm_nonneg _) (hApoint de hde) 2
      _ = (R.card : ℕ) * L ^ 2 := by simp
      _ ≤ ((u : ℝ) * v) * L ^ 2 := by
        gcongr
        exact_mod_cast hcard
  have hBpoint (de : ℕ × ℕ) : ‖B de‖ ≤ 2 * q := by
    have hset : Finset.Ico 1 (y / (de.1 * de.2) + 1) =
        Finset.Icc 1 (y / (de.1 * de.2)) := by ext m; simp
    change ‖∑ m ∈ Finset.Icc 1 (y / (de.1 * de.2)),
      χ.1 (m : ZMod q)‖ ≤ 2 * q
    rw [← hset]
    exact primitiveCharacter_interval_norm_le_two_mul (A := 1)
      (B := y / (de.1 * de.2) + 1) hq χ
  have hB : (∑ de ∈ R, ‖B de‖ ^ 2) ≤
      ((u : ℝ) * v) * (2 * (q : ℝ)) ^ 2 := by
    calc
      _ ≤ ∑ _de ∈ R, (2 * (q : ℝ)) ^ 2 := by
        apply Finset.sum_le_sum
        intro de hde
        exact pow_le_pow_left₀ (norm_nonneg _) (hBpoint de) 2
      _ = (R.card : ℕ) * (2 * (q : ℝ)) ^ 2 := by simp
      _ ≤ ((u : ℝ) * v) * (2 * (q : ℝ)) ^ 2 := by
        gcongr
        exact_mod_cast hcard
  have hc := finiteComplexCauchy R A B
  have hid : vaughanTypeIMiddleLong (fun _ => 1) y u v q χ =
      ∑ de ∈ R, A de * B de := by
    unfold vaughanTypeIMiddleLong
    simp only [one_mul, R, D, E, A, B, Finset.sum_product]
  rw [← hid] at hc
  have hsquare : ‖vaughanTypeIMiddleLong (fun _ => 1) y u v q χ‖ ^ 2 ≤
      (2 * u * v * q * L) ^ 2 := by
    calc
      _ ≤ (∑ de ∈ R, ‖A de‖ ^ 2) * (∑ de ∈ R, ‖B de‖ ^ 2) := hc
      _ ≤ (((u : ℝ) * v) * L ^ 2) * (((u : ℝ) * v) * (2 * q) ^ 2) := by gcongr
      _ = (2 * u * v * q * L) ^ 2 := by ring
  have ht : 0 ≤ 2 * (u : ℝ) * v * q * L := by
    dsimp [L]
    positivity
  exact (sq_le_sq₀ (norm_nonneg _) ht).mp hsquare

theorem primitivePrefixAmplitude_vaughanTypeI_le_elementaryCauchy
    (N u v q : ℕ) (hq : 1 < q) (χ : PrimitiveCharacter q) :
    primitivePrefixAmplitude
        (vaughanTypeICoeff vaughanUnitIntegerCoeff u v) N q χ ≤
      4 * u * q * Real.log (N + 1 : ℕ) +
        2 * u * v * q * Real.log (v + 1 : ℕ) := by
  let K : ℝ := 4 * u * q * Real.log (N + 1 : ℕ) +
    2 * u * v * q * Real.log (v + 1 : ℕ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  change Real.sqrt (primitiveCharacterPrefixMaxSquare
    (vaughanTypeICoeff vaughanUnitIntegerCoeff u v) 0 N q χ) ≤ K
  rw [← Real.sqrt_sq hK]
  apply Real.sqrt_le_sqrt
  unfold primitiveCharacterPrefixMaxSquare
  apply Finset.max'_le
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
  have hyN : y ≤ N := by simpa [Finset.mem_range] using hy
  rw [show vaughanTypeICoeff vaughanUnitIntegerCoeff u v =
    vaughanTypeILongCoeff vaughanUnitIntegerCoeff u v by rfl]
  rw [primitiveCharacterPrefixSquare_typeI_eq_long]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  calc
    ‖vaughanTypeILongPrefix (fun n => vaughanUnitIntegerCoeff n) y u v q χ‖ ≤
        ‖vaughanTypeIFirstLong (fun _ => 1) y u q χ‖ +
          ‖vaughanTypeIMiddleLong (fun _ => 1) y u v q χ‖ := by
      exact norm_sub_le _ _
    _ ≤ K := add_le_add
      (norm_vaughanTypeIFirstLong_le_elementaryCauchy hyN hq χ)
      (norm_vaughanTypeIMiddleLong_le_elementaryCauchy hyN hq χ)

private theorem wu177_primitiveCharacter_card_le_totient_elementary
    (q : ℕ) (hq : 0 < q) :
    Fintype.card (PrimitiveCharacter q) ≤ q.totient := by
  exact primitiveCharacter_card_le_totient_basic q hq

theorem apNormalizedPrimitiveMeanOn_vaughanTypeI_le_elementaryCauchy
    (N Q u v : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 2 Q) :
    apNormalizedPrimitiveMeanOn
        (vaughanTypeICoeff vaughanUnitIntegerCoeff u v) N S ≤
      6 * (Q : ℝ) ^ 2 *
        ((u : ℝ) * Real.log (N + 1 : ℕ) +
          (u : ℝ) * v * Real.log (v + 1 : ℕ)) := by
  let X : ℝ := (u : ℝ) * Real.log (N + 1 : ℕ) +
    (u : ℝ) * v * Real.log (v + 1 : ℕ)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  unfold apNormalizedPrimitiveMeanOn
  calc
    _ ≤ ∑ _q ∈ S, 6 * (Q : ℝ) * X := by
      apply Finset.sum_le_sum
      intro q hqS
      have hqI := Finset.mem_Icc.mp (hS hqS)
      have hq0 : 0 < q := by omega
      have hφ : 0 < (q.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hq0
      have hamp (χ : PrimitiveCharacter q) :
          primitivePrefixAmplitude
              (vaughanTypeICoeff vaughanUnitIntegerCoeff u v) N q χ ≤
            6 * (q : ℝ) * X := by
        refine (primitivePrefixAmplitude_vaughanTypeI_le_elementaryCauchy
          N u v q (by omega) χ).trans ?_
        dsimp [X]
        have hfirst6 :
            4 * (u : ℝ) * q * Real.log (N + 1 : ℕ) ≤
              6 * q * ((u : ℝ) * Real.log (N + 1 : ℕ)) := by
          calc
            4 * (u : ℝ) * q * Real.log (N + 1 : ℕ) =
                4 * ((u : ℝ) * q * Real.log (N + 1 : ℕ)) := by ring
            _ ≤ 6 * ((u : ℝ) * q * Real.log (N + 1 : ℕ)) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = 6 * q * ((u : ℝ) * Real.log (N + 1 : ℕ)) := by ring
        have hmiddle6 :
            2 * (u : ℝ) * v * q * Real.log (v + 1 : ℕ) ≤
              6 * q * ((u : ℝ) * v * Real.log (v + 1 : ℕ)) := by
          calc
            2 * (u : ℝ) * v * q * Real.log (v + 1 : ℕ) =
                2 * ((u : ℝ) * v * q * Real.log (v + 1 : ℕ)) := by ring
            _ ≤ 6 * ((u : ℝ) * v * q * Real.log (v + 1 : ℕ)) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = 6 * q * ((u : ℝ) * v * Real.log (v + 1 : ℕ)) := by ring
        calc
          4 * (u : ℝ) * q * Real.log (N + 1 : ℕ) +
              2 * (u : ℝ) * v * q * Real.log (v + 1 : ℕ) ≤
            6 * q * ((u : ℝ) * Real.log (N + 1 : ℕ)) +
              6 * q * ((u : ℝ) * v * Real.log (v + 1 : ℕ)) := by
                exact add_le_add hfirst6 hmiddle6
          _ = 6 * q * ((u : ℝ) * Real.log (N + 1 : ℕ) +
              (u : ℝ) * v * Real.log (v + 1 : ℕ)) := by ring
      calc
        ((q.totient : ℝ)⁻¹) *
            ∑ χ : PrimitiveCharacter q,
              primitivePrefixAmplitude
                (vaughanTypeICoeff vaughanUnitIntegerCoeff u v) N q χ ≤
          ((q.totient : ℝ)⁻¹) *
            ∑ _χ : PrimitiveCharacter q, 6 * (q : ℝ) * X := by
              gcongr with χ
              exact hamp χ
        _ = ((q.totient : ℝ)⁻¹) *
            (Fintype.card (PrimitiveCharacter q) : ℝ) * (6 * q * X) := by simp; ring
        _ ≤ 1 * (6 * q * X) := by
          apply mul_le_mul_of_nonneg_right
          · rw [inv_mul_le_one₀ hφ]
            exact_mod_cast wu177_primitiveCharacter_card_le_totient_elementary q hq0
          · positivity
        _ ≤ 6 * Q * X := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hqI.2) (by norm_num)) hX
    _ = (S.card : ℕ) * (6 * (Q : ℝ) * X) := by simp
    _ ≤ (Q : ℝ) * (6 * (Q : ℝ) * X) := by
      gcongr
      exact_mod_cast (Finset.card_le_card hS).trans (by simp [Nat.card_Icc])
    _ = 6 * (Q : ℝ) ^ 2 *
        ((u : ℝ) * Real.log (N + 1 : ℕ) +
          (u : ℝ) * v * Real.log (v + 1 : ℕ)) := by dsimp [X]; ring

theorem highConductorVaughanTypeIMean_le_elementaryCauchy
    (N Q C u v : ℕ) :
    highConductorVaughanTypeIMean N Q C u v ≤
      6 * (Q : ℝ) ^ 2 *
        ((u : ℝ) * Real.log (N + 1 : ℕ) +
          (u : ℝ) * v * Real.log (v + 1 : ℕ)) := by
  unfold highConductorVaughanTypeIMean
  apply apNormalizedPrimitiveMeanOn_vaughanTypeI_le_elementaryCauchy
  intro q hq
  exact (Finset.mem_filter.mp hq).1

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducerPerronAssembly

noncomputable section

open Classical Complex Finset Filter MeasureTheory

open MathlibNt.SieveTheory.LiuWeight

open scoped BigOperators

namespace AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer

theorem perron_polynomial_eq (S : Finset ℕ) (A : ℕ → ℂ)
    (hS : ∀ n ∈ S, 0 < n) {q : ℕ} (χ : PrimitiveCharacter q) (s : ℂ) :
    liuPanPerronDirichletPolynomial S A χ.1 s = polynomial S A χ s := by
  unfold liuPanPerronDirichletPolynomial polynomial
  apply sum_congr rfl
  intro n hn
  have hn0 := (hS n hn).ne'
  rw [liuPanPerronZeroExtension_of_ne A hn0, liuPanPerronNatPower_of_ne hn0,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hn0)]
  have hlog : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
    simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (Nat.cast_nonneg n)).symm
  rw [hlog, show -s * (Real.log n : ℂ) = -((Real.log n : ℂ) * s) by ring,
    Complex.exp_neg, div_eq_mul_inv]

theorem full_prime_polynomial_split {q : ℕ} (m H M : ℕ)
    (hHM : H ≤ M) (χ : PrimitiveCharacter q) (s : ℂ) :
    polynomial (Icc 1 M) (panSourceD m) χ s =
      panShortF₁ m H χ s + polynomial (Ioc H M) (panSourceD m) χ s := by
  have hset : Icc 1 M = Icc 1 H ∪ Ioc H M := by
    ext n
    simp only [mem_Icc, mem_union, mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 H) (Ioc H M) := by
    apply disjoint_left.mpr
    intro n hn hm
    have := mem_Icc.mp hn
    have := mem_Ioc.mp hm
    omega
  simp only [polynomial, hset, sum_union hd, panShortF₁]

theorem longF₂_differentiable {q : ℕ} (m H : ℕ) (T : ℝ)
    (χ : PrimitiveCharacter q) : Differentiable ℂ (longF₂ m H T χ) := by
  unfold longF₂ polynomial
  apply panFinitePolynomial_differentiable
  intro n hn
  exact (Nat.zero_le H).trans_lt (mem_Ioc.mp hn).1

theorem primitive_cell_constant_le {R E : ℝ} (hR : 1 ≤ R) (hE : 0 ≤ E) :
    (∑ q ∈ conductorCell R, (q.totient : ℝ)⁻¹ *
      ∑ _χ : PrimitiveCharacter q, E) ≤ 2 * R * E := by
  have hqpos (q : ℕ) (hq : q ∈ conductorCell R) : 0 < q := by
    have := (mem_Ioc.mp hq).1
    omega
  have hcard : ((conductorCell R).card : ℝ) ≤ 2 * R := by
    have hsub : conductorCell R ⊆ Icc 1 ⌊2 * R⌋₊ := by
      intro q hq
      exact mem_Icc.mpr ⟨hqpos q hq, (mem_Ioc.mp hq).2⟩
    have h := card_le_card hsub
    have hnat : (conductorCell R).card ≤ ⌊2 * R⌋₊ := by simpa using h
    exact (by exact_mod_cast hnat : ((conductorCell R).card : ℝ) ≤ ⌊2 * R⌋₊).trans
      (Nat.floor_le (by linarith))
  calc
    _ ≤ ∑ _q ∈ conductorCell R, E := by
      apply sum_le_sum
      intro q hq
      have hφ : (0 : ℝ) < q.totient := by
        exact_mod_cast Nat.totient_pos.mpr (hqpos q hq)
      have hχ : (Fintype.card (PrimitiveCharacter q) : ℝ) ≤ q.totient := by
        exact_mod_cast card_primitiveCharacter_le_totient q (hqpos q hq)
      simp only [sum_const, card_univ, nsmul_eq_mul]
      calc
        _ ≤ (q.totient : ℝ)⁻¹ * (q.totient * E) := by gcongr
        _ = E := by field_simp
    _ = ((conductorCell R).card : ℝ) * E := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hE

theorem log_source_height_le {x : ℕ} (hx : 1 ≤ Real.log x) :
    Real.log (1 + panSourceHeight x) ≤ 3 * (Real.log x) ^ 2 := by
  have hT : 1 ≤ panSourceHeight x := by
    exact Real.one_le_exp_iff.mpr (by positivity)
  have htpos : 0 < panSourceHeight x := Real.exp_pos _
  have hlog := Real.log_le_log (by positivity : 0 < 1 + panSourceHeight x)
    (show 1 + panSourceHeight x ≤ 2 * panSourceHeight x by linarith)
  rw [Real.log_mul (by norm_num) htpos.ne', panSourceHeight, Real.log_exp] at hlog
  have htwo : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  change Real.log (1 + Real.exp (2 * (Real.log (x : ℝ)) ^ 2)) ≤ _
  nlinarith

theorem halfStep_source_power_le_linear {x y : ℕ}
    (hx : 4 ≤ Real.log x) (hy : 1 ≤ y) (hyx : y ≤ x) :
    liuPanPerronHalfStep y ^ panSourceSigma x ≤ 2 * Real.exp 2 * y := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast source_pos_of_log (by linarith : 1 ≤ Real.log x)
  have hxlog : Real.log (x : ℝ) ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hyxR : (y : ℝ) ≤ x := by exact_mod_cast hyx
  have hY : liuPanPerronHalfStep y ≤ (x : ℝ) ^ 2 := by
    unfold liuPanPerronHalfStep
    nlinarith
  have hlog := Real.log_le_log (halfStep_pos y) hY
  rw [Real.log_pow] at hlog
  have he : liuPanPerronHalfStep y ^ (1 / Real.log x) ≤ Real.exp 2 := by
    rw [Real.rpow_def_of_pos (halfStep_pos y)]
    apply Real.exp_le_exp.mpr
    rw [mul_one_div, div_le_iff₀ (by linarith : 0 < Real.log (x : ℝ))]
    simpa using hlog
  rw [panSourceSigma, Real.rpow_add (halfStep_pos y), Real.rpow_one]
  calc
    _ ≤ liuPanPerronHalfStep y * Real.exp 2 :=
      mul_le_mul_of_nonneg_left he (halfStep_pos y).le
    _ ≤ (2 * (y : ℝ)) * Real.exp 2 := by
      gcongr
      unfold liuPanPerronHalfStep
      linarith
    _ = _ := by ring

end AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer

end

end

section

-- Source: MathlibNt.Wu2004MeanValue.MovingKernel

noncomputable section

open Classical Complex Finset MeasureTheory

open MathlibNt.SieveTheory.LiuWeight

open AnalyticNumberTheory.LargeSieve

open AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer

open scoped BigOperators

namespace Wu2004MeanValue

def movingCoefficient (f : ℕ → ℂ) (v : ℕ → ℕ) (x : ℕ) (s : ℂ) (a : ℕ) : ℂ :=
  f a * ((liuPanPerronHalfStep (v a) / liuPanPerronHalfStep x : ℝ) : ℂ) ^ s

theorem movingCoefficient_norm_le (f : ℕ → ℂ) (v : ℕ → ℕ) (x : ℕ)
    (hf : ∀ a, ‖f a‖ ≤ 1) (hv : ∀ a, v a ≤ x) {s : ℂ} (hs : 0 ≤ s.re) :
    ∀ a, ‖movingCoefficient f v x s a‖ ≤ 1 := by
  intro a
  have hratio : 0 < liuPanPerronHalfStep (v a) / liuPanPerronHalfStep x :=
    div_pos (halfStep_pos _) (halfStep_pos _)
  have hratio1 : liuPanPerronHalfStep (v a) / liuPanPerronHalfStep x ≤ 1 := by
    apply (div_le_one (halfStep_pos _)).mpr
    have : (v a : ℝ) ≤ x := by exact_mod_cast hv a
    unfold liuPanPerronHalfStep
    linarith
  rw [movingCoefficient, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hratio]
  simpa only [one_mul] using
    mul_le_mul (hf a) (Real.rpow_le_one hratio.le hratio1 hs)
      (Real.rpow_nonneg hratio.le _) (zero_le_one : (0 : ℝ) ≤ 1)

theorem movingCoefficient_differentiable (f : ℕ → ℂ) (v : ℕ → ℕ) (x a : ℕ) :
    Differentiable ℂ (fun s => movingCoefficient f v x s a) := by
  have hne : ((liuPanPerronHalfStep (v a) / liuPanPerronHalfStep x : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos (halfStep_pos _) (halfStep_pos _)).ne'
  exact (differentiable_const _).mul (differentiable_id.const_cpow (Or.inl hne))

theorem movingCoefficient_power (f : ℕ → ℂ) (v : ℕ → ℕ) (x a : ℕ) (s : ℂ) :
    movingCoefficient f v x s a * (liuPanPerronHalfStep x : ℂ) ^ s =
      f a * (liuPanPerronHalfStep (v a) : ℂ) ^ s := by
  unfold movingCoefficient
  rw [mul_assoc, ← Complex.mul_cpow_ofReal_nonneg
    (div_pos (halfStep_pos _) (halfStep_pos _)).le (halfStep_pos _).le]
  rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (halfStep_pos x).ne']

def movingAmplitude {q : ℕ} (A B : ℕ → ℂ) (v : ℕ → ℕ) (L U : ℕ)
    (χ : PrimitiveCharacter q) : ℂ :=
  ∑ a ∈ Ioc L U, A a * χ.1 (a : ZMod q) *
    ∑ n ∈ Icc 1 (v a / a), B n * χ.1 (n : ZMod q)

def movingPerronIntegral {q : ℕ} (S V : Finset ℕ) (A B : ℕ → ℂ)
    (v : ℕ → ℕ) (χ : PrimitiveCharacter q) (σ T : ℝ) : ℂ :=
  ∑ a ∈ S, liuPanTruncatedPerronIntegral {a} V A B χ.1 σ T (v a)

theorem movingAmplitude_eq_hyperbolas {q : ℕ} (A B : ℕ → ℂ)
    (v : ℕ → ℕ) (L U M : ℕ) (χ : PrimitiveCharacter q)
    (hv : ∀ a ∈ Ioc L U, v a ≤ M) :
    movingAmplitude A B v L U χ =
      ∑ a ∈ Ioc L U, liuPanPerronHyperbolaSum {a} (Icc 1 M) A B χ.1 (v a) := by
  apply sum_congr rfl
  intro a ha
  have ha0 : 0 < a := (Nat.zero_le L).trans_lt (mem_Ioc.mp ha).1
  have hset : Ioc (a - 1) a = {a} := by ext n; simp; omega
  have h := source_amplitude_eq_hyperbola A B (v a) (a - 1) a M χ (hv a ha)
  simpa only [panSourceCharacterAmplitude, hset, sum_singleton] using h

theorem moving_error_le_harmonic {q x : ℕ} {T : ℝ}
    (S V : Finset ℕ) (A B : ℕ → ℂ) (v : ℕ → ℕ) (χ : PrimitiveCharacter q)
    (hS : ∀ a ∈ S, 0 < a) (hV : ∀ n ∈ V, 0 < n)
    (hA : ∀ a ∈ S, ‖A a‖ ≤ 1) (hB : ∀ n ∈ V, ‖B n‖ ≤ 1)
    (hx : 1 ≤ Real.log x) (hv : ∀ a ∈ S, 1 ≤ v a ∧ v a ≤ x) (hT : 0 < T) :
    ‖(∑ a ∈ S, liuPanPerronHyperbolaSum {a} V A B χ.1 (v a)) -
      movingPerronIntegral S V A B v χ (panSourceSigma x) T‖ ≤
      (108 * (x : ℝ) ^ 3 / T) *
        (∑ a ∈ S, (a : ℝ)⁻¹) * (∑ n ∈ V, (n : ℝ)⁻¹) := by
  unfold movingPerronIntegral
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ S, ‖liuPanTruncatedPerronError {a} V A B χ.1
        (panSourceSigma x) T (v a)‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ S, (108 * (x : ℝ) ^ 3 / T) *
        (a : ℝ)⁻¹ * (∑ n ∈ V, (n : ℝ)⁻¹) := by
      apply sum_le_sum
      intro a ha
      simpa only [sum_singleton] using hyperbola_error_le_harmonic {a} V A B χ.1
        (by intro u hu; simpa only [mem_singleton.mp hu] using hS a ha)
        hV (by intro u hu; simpa only [mem_singleton.mp hu] using hA a ha)
        hB hx (hv a ha).1 (hv a ha).2 hT
    _ = _ := by rw [← sum_mul, ← mul_sum]

theorem moving_amplitude_perron {q x : ℕ} (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (v : ℕ → ℕ) (m L U : ℕ) (χ : PrimitiveCharacter q)
    (hx : 4 ≤ Real.log x) (hv : ∀ a ∈ Ioc L U, 1 ≤ v a ∧ v a ≤ x)
    (hUx : U ≤ x) :
    ‖movingAmplitude (panSourceG f m) (panSourceD m) v L U χ -
      movingPerronIntegral (Ioc L U) (Icc 1 ⌊panSourceHeight x⌋₊)
        (panSourceG f m) (panSourceD m) v χ (panSourceSigma x) (panSourceHeight x)‖ ≤
      324 * ((x : ℝ) ^ 2)⁻¹ := by
  have hxlog : 1 ≤ Real.log (x : ℝ) := by linarith
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast source_pos_of_log hxlog
  have hx0 : (0 : ℝ) < x := by linarith
  have hT : 0 < panSourceHeight x := Real.exp_pos _
  have hS : Ioc L U ⊆ Icc 1 x := by
    intro a ha
    have := mem_Ioc.mp ha
    exact mem_Icc.mpr ⟨by omega, this.2.trans hUx⟩
  have hN : 0 < (⌊panSourceHeight x⌋₊ : ℝ) := by
    have := (source_pos_of_log hxlog).trans_le (sourceHeight_floor_ge hxlog)
    exact_mod_cast this
  have hlogx : Real.log (x : ℝ) ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
  have hEU : (∑ a ∈ Ioc L U, (a : ℝ)⁻¹) ≤ x :=
    (harmonic_energy_le_log _ x hS).trans (by linarith)
  have hEV : (∑ n ∈ Icc 1 ⌊panSourceHeight x⌋₊, (n : ℝ)⁻¹) ≤ 3 * (x : ℝ) ^ 2 := by
    have hlogT := Real.log_le_log hN (Nat.floor_le hT.le)
    rw [show Real.log (panSourceHeight x) = 2 * (Real.log x) ^ 2 by
      simp only [panSourceHeight, Real.log_exp]] at hlogT
    have hsquare : (Real.log (x : ℝ)) ^ 2 ≤ (x : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    refine (harmonic_energy_le_log _ _ (fun _ h => h)).trans ?_
    nlinarith
  rw [movingAmplitude_eq_hyperbolas _ _ _ _ _ _ χ
    (fun a ha => (hv a ha).2.trans (sourceHeight_floor_ge hxlog))]
  calc
    _ ≤ (108 * (x : ℝ) ^ 3 / panSourceHeight x) *
        (∑ a ∈ Ioc L U, (a : ℝ)⁻¹) *
        (∑ n ∈ Icc 1 ⌊panSourceHeight x⌋₊, (n : ℝ)⁻¹) :=
      moving_error_le_harmonic _ _ _ _ v χ
        (fun a ha => (mem_Icc.mp (hS ha)).1)
        (fun n hn => (mem_Icc.mp hn).1)
        (fun _ _ => panSourceG_norm_le f hf _ _)
        (fun _ _ => panSourceD_norm_le _ _) hxlog hv hT
    _ ≤ (108 * (x : ℝ) ^ 3 / panSourceHeight x) * x * (3 * (x : ℝ) ^ 2) := by
      gcongr
    _ = 324 * (x : ℝ) ^ 6 / panSourceHeight x := by ring
    _ ≤ 324 * (x : ℝ) ^ 6 / (x : ℝ) ^ 8 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (sourceHeight_ge_pow 8 hxlog (by norm_num; linarith))
    _ = _ := by field_simp

def movingG {q : ℕ} (f : ℕ → ℂ) (v : ℕ → ℕ) (x m A₁ A₂ k : ℕ)
    (χ : PrimitiveCharacter q) (s : ℂ) : ℂ :=
  panDyadicG (movingCoefficient f v x s) m A₁ A₂ k χ s

theorem movingG_differentiable {q : ℕ} (f : ℕ → ℂ) (v : ℕ → ℕ)
    (x m A₁ A₂ k : ℕ) (χ : PrimitiveCharacter q) :
    Differentiable ℂ (movingG f v x m A₁ A₂ k χ) := by
  unfold movingG panDyadicG
  apply Differentiable.fun_sum
  intro a ha
  have ha0 : (a : ℂ) ≠ 0 := by
    exact_mod_cast ((Nat.zero_le _).trans_lt (mem_Ioc.mp ha).1).ne'
  have hcoeff : Differentiable ℂ (fun s => panSourceG (movingCoefficient f v x s) m a) := by
    unfold panSourceG
    split_ifs
    · exact movingCoefficient_differentiable f v x a
    · exact differentiable_const _
  exact (hcoeff.mul_const _).div (differentiable_id.const_cpow (Or.inl ha0))
    (fun _ => Complex.cpow_ne_zero_iff.mpr (Or.inl ha0))

end Wu2004MeanValue

end

end

section

-- Source: MathlibNt.Wu2004MeanValue.MovingIntegral

noncomputable section

open Classical Complex Finset MeasureTheory

open MathlibNt.SieveTheory.LiuWeight

open AnalyticNumberTheory.LargeSieve

open AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer

open scoped BigOperators

namespace Wu2004MeanValue

private theorem wu768_polynomial_differentiable {q : ℕ} (S : Finset ℕ) (A : ℕ → ℂ)
    (χ : PrimitiveCharacter q) (hS : ∀ a ∈ S, 0 < a) :
    Differentiable ℂ (polynomial S A χ) :=
  panFinitePolynomial_differentiable S (fun a => A a * χ.1 (a : ZMod q)) hS

private theorem wu768_row_continuous {q : ℕ} (V : Finset ℕ) (A B : ℕ → ℂ)
    (v : ℕ → ℕ) (χ : PrimitiveCharacter q) (σ : ℝ) (hσ : 0 < σ)
    (hV : ∀ n ∈ V, 0 < n) (a : ℕ) (ha : 0 < a) :
    Continuous (fun t =>
      ((A a * χ.1 (a : ZMod q) / (a : ℂ) ^ liuPanPerronLine σ t) *
        polynomial V B χ (liuPanPerronLine σ t)) *
        (liuPanPerronHalfStep (v a) : ℂ) ^ liuPanPerronLine σ t /
        liuPanPerronLine σ t) := by
  have hline : Continuous (liuPanPerronLine σ) := by unfold liuPanPerronLine; fun_prop
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hY : (liuPanPerronHalfStep (v a) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (halfStep_pos _).ne'
  have hne (t : ℝ) : liuPanPerronLine σ t ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [liuPanPerronLine] at this
    linarith
  exact ((((continuous_const.div
    ((differentiable_id.const_cpow (Or.inl ha0)).continuous.comp hline)
    (fun _ => Complex.cpow_ne_zero_iff.mpr (Or.inl ha0))).mul
    ((wu768_polynomial_differentiable V B χ hV).continuous.comp hline)).mul
    ((differentiable_id.const_cpow (Or.inl hY)).continuous.comp hline)).div hline hne)

theorem movingPerronIntegral_eq_integral {q : ℕ} (S V : Finset ℕ)
    (A B : ℕ → ℂ) (v : ℕ → ℕ) (x : ℕ) (χ : PrimitiveCharacter q)
    (σ T : ℝ) (hσ : 0 < σ) (hS : ∀ a ∈ S, 0 < a) (hV : ∀ n ∈ V, 0 < n) :
    movingPerronIntegral S V A B v χ σ T =
      (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
        ∫ t in -T..T,
          polynomial S (movingCoefficient A v x (liuPanPerronLine σ t)) χ
            (liuPanPerronLine σ t) *
          polynomial V B χ (liuPanPerronLine σ t) *
          (liuPanPerronHalfStep x : ℂ) ^ liuPanPerronLine σ t /
            liuPanPerronLine σ t := by
  have hrow (a : ℕ) (ha : a ∈ S) :
      liuPanTruncatedPerronIntegral {a} V A B χ.1 σ T (v a) =
        (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
          ∫ t in -T..T,
            (A a * χ.1 (a : ZMod q) / (a : ℂ) ^ liuPanPerronLine σ t) *
              polynomial V B χ (liuPanPerronLine σ t) *
              (liuPanPerronHalfStep (v a) : ℂ) ^ liuPanPerronLine σ t /
                liuPanPerronLine σ t := by
    unfold liuPanTruncatedPerronIntegral
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [perron_polynomial_eq {a} A (by
      intro n hn
      simpa only [mem_singleton.mp hn] using hS a ha) χ (liuPanPerronLine σ t),
      perron_polynomial_eq V B hV χ (liuPanPerronLine σ t)]
    have hexp : Complex.exp (liuPanPerronLine σ t * Real.log (liuPanPerronHalfStep (v a))) =
        (liuPanPerronHalfStep (v a) : ℂ) ^ liuPanPerronLine σ t := by
      rw [Complex.cpow_def_of_ne_zero
        (Complex.ofReal_ne_zero.mpr (halfStep_pos _).ne'),
        ← Complex.ofReal_log (halfStep_pos _).le, mul_comm]
    rw [hexp]
    simp only [polynomial, sum_singleton]
    ring
  have hpoint (t : ℝ) :
      polynomial S (movingCoefficient A v x (liuPanPerronLine σ t)) χ
          (liuPanPerronLine σ t) *
        polynomial V B χ (liuPanPerronLine σ t) *
        (liuPanPerronHalfStep x : ℂ) ^ liuPanPerronLine σ t /
          liuPanPerronLine σ t =
      ∑ a ∈ S,
        (A a * χ.1 (a : ZMod q) / (a : ℂ) ^ liuPanPerronLine σ t) *
          polynomial V B χ (liuPanPerronLine σ t) *
          (liuPanPerronHalfStep (v a) : ℂ) ^ liuPanPerronLine σ t /
            liuPanPerronLine σ t := by
    simp only [polynomial, sum_mul, sum_div]
    apply sum_congr rfl
    intro a _
    have hp := movingCoefficient_power A v x a (liuPanPerronLine σ t)
    calc
      _ = (movingCoefficient A v x (liuPanPerronLine σ t) a *
          (liuPanPerronHalfStep x : ℂ) ^ liuPanPerronLine σ t) *
          (χ.1 (a : ZMod q) / (a : ℂ) ^ liuPanPerronLine σ t *
            ∑ n ∈ V, B n * χ.1 (n : ZMod q) / (n : ℂ) ^ liuPanPerronLine σ t) /
            liuPanPerronLine σ t := by ring
      _ = _ := by rw [hp]; ring
  unfold movingPerronIntegral
  rw [sum_congr rfl hrow]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum
    (fun a ha => (wu768_row_continuous V A B v χ σ hσ hV a (hS a ha)).intervalIntegrable (-T) T),
    mul_sum]

def movingShortKernel {q : ℕ} (f : ℕ → ℂ) (v : ℕ → ℕ)
    (x m H A₁ A₂ k : ℕ) (χ : PrimitiveCharacter q) (s : ℂ) : ℂ :=
  movingG f v x m A₁ A₂ k χ s * panShortF₁ m H χ s *
    (liuPanPerronHalfStep x : ℂ) ^ s / s

def movingLongKernel {q : ℕ} (f : ℕ → ℂ) (v : ℕ → ℕ)
    (x m H A₁ A₂ k : ℕ) (χ : PrimitiveCharacter q) (T : ℝ) (s : ℂ) : ℂ :=
  movingG f v x m A₁ A₂ k χ s * longF₂ m H T χ s *
    (liuPanPerronHalfStep x : ℂ) ^ s / s

def movingShortIntegral {q : ℕ} (f : ℕ → ℂ) (v : ℕ → ℕ)
    (x m H A₁ A₂ k : ℕ) (χ : PrimitiveCharacter q) (σ T : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
    ∫ t in -T..T, movingShortKernel f v x m H A₁ A₂ k χ (liuPanPerronLine σ t)

def movingLongIntegral {q : ℕ} (f : ℕ → ℂ) (v : ℕ → ℕ)
    (x m H A₁ A₂ k : ℕ) (χ : PrimitiveCharacter q) (σ T : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
    ∫ t in -T..T, movingLongKernel f v x m H A₁ A₂ k χ T (liuPanPerronLine σ t)

theorem movingShortKernel_differentiableOn {q : ℕ} (f : ℕ → ℂ) (v : ℕ → ℕ)
    (x m H A₁ A₂ k : ℕ) (χ : PrimitiveCharacter q) :
    DifferentiableOn ℂ (movingShortKernel f v x m H A₁ A₂ k χ) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hY : (liuPanPerronHalfStep x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (halfStep_pos x).ne'
  exact (((movingG_differentiable f v x m A₁ A₂ k χ s).mul
    (panShortF₁_differentiable m H χ s)).mul
    (differentiableAt_id.const_cpow (Or.inl hY))).div
    differentiableAt_id hs0 |>.differentiableWithinAt

theorem movingShortKernel_line_continuous {q : ℕ} (f : ℕ → ℂ) (v : ℕ → ℕ)
    (x m H A₁ A₂ k : ℕ) (χ : PrimitiveCharacter q) (σ : ℝ) (hσ : 0 < σ) :
    Continuous (fun t => movingShortKernel f v x m H A₁ A₂ k χ (liuPanPerronLine σ t)) := by
  apply ContinuousOn.comp_continuous
    (movingShortKernel_differentiableOn f v x m H A₁ A₂ k χ).continuousOn
    (by unfold liuPanPerronLine; fun_prop)
  intro t
  simpa [liuPanPerronLine] using hσ

theorem movingLongKernel_line_continuous {q : ℕ} (f : ℕ → ℂ) (v : ℕ → ℕ)
    (x m H A₁ A₂ k : ℕ) (χ : PrimitiveCharacter q) (T σ : ℝ) (hσ : 0 < σ) :
    Continuous (fun t => movingLongKernel f v x m H A₁ A₂ k χ T
      (liuPanPerronLine σ t)) := by
  have hline : Continuous (liuPanPerronLine σ) := by unfold liuPanPerronLine; fun_prop
  have hne (t : ℝ) : liuPanPerronLine σ t ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [liuPanPerronLine] at this
    linarith
  have hY : (liuPanPerronHalfStep x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (halfStep_pos x).ne'
  exact ((((movingG_differentiable f v x m A₁ A₂ k χ).continuous.comp hline).mul
    ((longF₂_differentiable m H T χ).continuous.comp hline)).mul
    ((differentiable_id.const_cpow (Or.inl hY)).continuous.comp hline)).div hline hne

theorem moving_perron_eq_short_add_long {q : ℕ} (f : ℕ → ℂ) (v : ℕ → ℕ)
    (x m H A₁ A₂ k : ℕ) (χ : PrimitiveCharacter q) {σ T : ℝ}
    (hσ : 0 < σ) (hH : H ≤ ⌊T⌋₊) :
    movingPerronIntegral
      (Ioc (2 ^ k * A₁) (min (2 ^ (k + 1) * A₁) A₂)) (Icc 1 ⌊T⌋₊)
      (panSourceG f m) (panSourceD m) v χ σ T =
      movingShortIntegral f v x m H A₁ A₂ k χ σ T +
        movingLongIntegral f v x m H A₁ A₂ k χ σ T := by
  rw [movingPerronIntegral_eq_integral _ _ _ _ v x χ σ T hσ
    (fun a ha => (Nat.zero_le _).trans_lt (mem_Ioc.mp ha).1)
    (fun n hn => (mem_Icc.mp hn).1)]
  have hcoeff (s : ℂ) :
      movingCoefficient (panSourceG f m) v x s = panSourceG (movingCoefficient f v x s) m := by
    funext a
    unfold movingCoefficient panSourceG
    split_ifs <;> simp
  simp_rw [hcoeff, full_prime_polynomial_split m H _ hH]
  change _ = _
  have hpoint (t : ℝ) :
      polynomial (Ioc (2 ^ k * A₁) (min (2 ^ (k + 1) * A₁) A₂))
        (panSourceG (movingCoefficient f v x (liuPanPerronLine σ t)) m) χ
        (liuPanPerronLine σ t) *
        (panShortF₁ m H χ (liuPanPerronLine σ t) +
          polynomial (Ioc H ⌊T⌋₊) (panSourceD m) χ (liuPanPerronLine σ t)) *
        (liuPanPerronHalfStep x : ℂ) ^ liuPanPerronLine σ t / liuPanPerronLine σ t =
      movingShortKernel f v x m H A₁ A₂ k χ (liuPanPerronLine σ t) +
        movingLongKernel f v x m H A₁ A₂ k χ T (liuPanPerronLine σ t) := by
    unfold movingShortKernel movingLongKernel movingG panDyadicG longF₂ polynomial
    ring
  simp_rw [hpoint]
  unfold movingShortIntegral movingLongIntegral
  rw [intervalIntegral.integral_add
    ((movingShortKernel_line_continuous f v x m H A₁ A₂ k χ σ hσ).intervalIntegrable (-T) T)
    ((movingLongKernel_line_continuous f v x m H A₁ A₂ k χ T σ hσ).intervalIntegrable (-T) T),
    mul_add]

end Wu2004MeanValue

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducerHighAggregate

noncomputable section

open Classical Complex Finset Filter

open scoped BigOperators

namespace AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer

theorem mem_active_conductorCell {x q : ℕ} {B : ℝ}
    (hx : 1 ≤ Real.log x) (hB : 0 ≤ B)
    (hq : q ∈ Ioc ⌊lowConductor x B⌋₊ ⌊upperConductor x B⌋₊) :
    ∃ j ∈ range (Nat.log 2 x + 1),
      conductorRadius x B j ≤ upperConductor x B ∧
        q ∈ conductorCell (conductorRadius x B j) := by
  have hL := lowConductor_ge_one hx hB
  have hL0 : 0 ≤ lowConductor x B := zero_le_one.trans hL
  have hD0 : 0 ≤ upperConductor x B := by
    unfold upperConductor
    positivity
  obtain ⟨hql, hqu⟩ := mem_Ioc.mp hq
  have hql' : lowConductor x B < q := (Nat.floor_lt hL0).mp hql
  have hqu' : (q : ℝ) ≤ upperConductor x B := (Nat.le_floor_iff hD0).mp hqu
  have hxpos : 0 < x := source_pos_of_log hx
  have hxone : (1 : ℝ) ≤ x := by exact_mod_cast hxpos
  have hsqrt : Real.sqrt (x : ℝ) ≤ x := by
    exact (Real.sqrt_le_iff).2 ⟨Nat.cast_nonneg x, by nlinarith only [hxone]⟩
  have hqx : (q : ℝ) ≤ x :=
    hqu'.trans ((upperConductor_le_sqrt hx hB).trans hsqrt)
  have hlast : (q : ℝ) ≤ 2 ^ (Nat.log 2 x + 1) * lowConductor x B := by
    have hp : (x : ℝ) < 2 ^ (Nat.log 2 x + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
    exact hqx.trans (hp.le.trans
      (le_mul_of_one_le_right (by positivity) hL))
  have hex : ∃ j : ℕ, (q : ℝ) ≤ 2 ^ (j + 1) * lowConductor x B :=
    ⟨Nat.log 2 x, hlast⟩
  let j := Nat.find hex
  have hj : j ≤ Nat.log 2 x := Nat.find_min' hex hlast
  have hu : (q : ℝ) ≤ 2 * conductorRadius x B j := by
    simpa [j, conductorRadius, pow_succ, mul_assoc, mul_comm, mul_left_comm]
      using Nat.find_spec hex
  have hl : conductorRadius x B j < q := by
    cases hj0 : j with
    | zero => simpa [conductorRadius, hj0] using hql'
    | succ i =>
      have hi : i < Nat.find hex := by change i < j; omega
      have hn := Nat.find_min hex hi
      simpa [conductorRadius, hj0] using lt_of_not_ge hn
  refine ⟨j, mem_range.mpr (by omega), hl.le.trans hqu', ?_⟩
  exact (mem_conductorCell_iff
    (zero_le_one.trans (conductorRadius_ge_one j hx hB)) q).mpr ⟨hl, hu⟩

theorem source_depth_le {x A₁ A₂ : ℕ} (hA : A₂ ≤ x) :
    panDyadicDepth A₁ A₂ ≤ Nat.log 2 x + 1 := by
  exact Nat.add_le_add_right
    (Nat.log_mono_right ((Nat.div_le_self A₂ A₁).trans hA)) 1

theorem log_depth_le_three_log {x : ℕ} (hx : 4 ≤ Real.log x) :
    (Nat.log 2 x + 1 : ℝ) ≤ 3 * Real.log x := by
  have hxpos : 0 < x := source_pos_of_log (by linarith)
  have hp : (2 : ℝ) ^ Nat.log 2 x ≤ x := by
    exact_mod_cast Nat.pow_log_le_self 2 hxpos.ne'
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ Nat.log 2 x) hp
  rw [Real.log_pow] at hlog
  have htwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hn : (0 : ℝ) ≤ Nat.log 2 x := Nat.cast_nonneg _
  nlinarith

end AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer

end

end

section

-- Source: MathlibNt.Wu2004MeanValue.MovingContour

noncomputable section

open Classical Complex Finset MeasureTheory

open MathlibNt.SieveTheory.LiuWeight

open AnalyticNumberTheory.LargeSieve

open AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer

open scoped BigOperators

namespace Wu2004MeanValue

private theorem wu769_moving_rectangle {q : ℕ} (f : ℕ → ℂ) (v : ℕ → ℕ)
    (x m H A₁ A₂ k : ℕ) (χ : PrimitiveCharacter q)
    {α T : ℝ} (hα : 1 / 2 ≤ α) (hT : 0 ≤ T) :
    I * (∫ t in -T..T, movingShortKernel f v x m H A₁ A₂ k χ (liuPanPerronLine α t)) -
    I * (∫ t in -T..T, movingShortKernel f v x m H A₁ A₂ k χ (liuPanPerronLine (1 / 2) t)) =
    (∫ u in (1 / 2 : ℝ)..α, movingShortKernel f v x m H A₁ A₂ k χ (u + T * I)) -
    (∫ u in (1 / 2 : ℝ)..α, movingShortKernel f v x m H A₁ A₂ k χ (u + (-T) * I)) := by
  have hf := (movingShortKernel_differentiableOn f v x m H A₁ A₂ k χ).mono
    (show {s : ℂ | 1 / 2 ≤ s.re ∧ s.re ≤ α ∧ |s.im| ≤ T} ⊆
      {s : ℂ | 0 < s.re} from fun s hs => by dsimp; linarith [hs.1])
  have hc := Eq21FiniteContour_rectangle_vertical_identity hα hT hf
  have hc' := congrArg (fun z : ℂ => I * z) hc
  rw [← mul_assoc, I_mul_I] at hc'
  simpa [mul_sub, chen1973HorizontalSection, ← perronLine_verticalSection,
    sub_eq_add_neg, add_comm, mul_add] using hc'

private theorem wu769_moving_horizontal_pointwise {q x : ℕ} (f : ℕ → ℂ) (v : ℕ → ℕ)
    (hf : ∀ a, ‖f a‖ ≤ 1) (hv : ∀ a, v a ≤ x) (m H A₁ A₂ k : ℕ)
    (χ : PrimitiveCharacter q) (hx : 1 ≤ x) {α T u t : ℝ}
    (hu : 1 / 2 ≤ u) (huα : u ≤ α) (hT : 0 < T) (ht : |t| = T) :
    ‖movingShortKernel f v x m H A₁ A₂ k χ (u + t * I)‖ ≤
      liuPanPerronHalfStep x ^ α / T * panHalfSum H * panHalfSum A₂ := by
  exact halfStepShortKernel_horizontal_pointwise (movingCoefficient f v x (u + t * I))
    (movingCoefficient_norm_le f v x hf hv (by simp; linarith))
    m H x A₁ A₂ k χ hx hu huα hT ht

theorem moving_short_finite_shift_bound {q x : ℕ} (f : ℕ → ℂ) (v : ℕ → ℕ)
    (hf : ∀ a, ‖f a‖ ≤ 1) (hv : ∀ a, v a ≤ x) (m H A₁ A₂ k : ℕ)
    (χ : PrimitiveCharacter q) (hx : 1 ≤ x)
    {α T : ℝ} (hα : 1 / 2 ≤ α) (hT : 0 < T) :
    ‖(∫ t in -T..T, movingShortKernel f v x m H A₁ A₂ k χ (liuPanPerronLine α t)) -
      (∫ t in -T..T, movingShortKernel f v x m H A₁ A₂ k χ
        (liuPanPerronLine (1 / 2) t))‖ ≤
      2 * (α - 1 / 2) * liuPanPerronHalfStep x ^ α / T *
        panHalfSum H * panHalfSum A₂ := by
  have hhorizontal (t : ℝ) (ht : |t| = T) :
      ‖∫ u in (1 / 2 : ℝ)..α, movingShortKernel f v x m H A₁ A₂ k χ (u + t * I)‖ ≤
      (liuPanPerronHalfStep x ^ α / T * panHalfSum H * panHalfSum A₂) * (α - 1 / 2) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (1 / 2 : ℝ)) (b := α)
      (f := fun u : ℝ => movingShortKernel f v x m H A₁ A₂ k χ (u + t * I))
      (C := liuPanPerronHalfStep x ^ α / T * panHalfSum H * panHalfSum A₂) (by
        intro u hu
        rw [Set.uIoc_of_le hα] at hu
        exact wu769_moving_horizontal_pointwise f v hf hv m H A₁ A₂ k χ hx
          hu.1.le hu.2 hT ht)
    simpa only [abs_of_nonneg (sub_nonneg.mpr hα)] using h
  have he := wu769_moving_rectangle f v x m H A₁ A₂ k χ hα hT.le
  have ht := hhorizontal T (abs_of_pos hT)
  have hb := hhorizontal (-T) (by simp [abs_of_pos hT])
  simp only [Complex.ofReal_neg] at hb
  have hn := congrArg norm he
  rw [← mul_sub, norm_mul, norm_I, one_mul] at hn
  rw [hn]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add ht hb
    _ = _ := by ring

private theorem wu769_moving_short_inverse_square {q x : ℕ} (f : ℕ → ℂ) (v : ℕ → ℕ)
    (hf : ∀ a, ‖f a‖ ≤ 1) (hv : ∀ a, v a ≤ x) (m H A₁ A₂ k : ℕ)
    (χ : PrimitiveCharacter q) (hx : 4 ≤ Real.log x) (hAx : A₂ ≤ x) (hHx : H ≤ x) :
    ‖movingShortIntegral f v x m H A₁ A₂ k χ (panSourceSigma x) (panSourceHeight x) -
      movingShortIntegral f v x m H A₁ A₂ k χ (1 / 2) (panSourceHeight x)‖ ≤
      64 / (x : ℝ) ^ 2 := by
  have hxlog : 1 ≤ Real.log x := by linarith
  have hxnat := source_pos_of_log hxlog
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hxnat
  have hσ := panSourceSigma_bounds hxlog
  have hT : 0 < panSourceHeight x := Real.exp_pos _
  have hHN := panHalfSum_nonneg H
  have hAN := panHalfSum_nonneg A₂
  have hsumH : panHalfSum H ≤ 2 * Real.sqrt x :=
    (panHalfSum_le H).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by exact_mod_cast hHx)) (by norm_num))
  have hsumA : panHalfSum A₂ ≤ 2 * Real.sqrt x :=
    (panHalfSum_le A₂).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by exact_mod_cast hAx)) (by norm_num))
  have hpow := halfStep_source_power_le hxlog hxnat le_rfl
  have hw : 2 * (panSourceSigma x - 1 / 2) ≤ 4 := by linarith [hσ.2]
  have hmain : 2 * (panSourceSigma x - 1 / 2) *
      liuPanPerronHalfStep x ^ panSourceSigma x ≤ 4 * (4 * (x : ℝ) ^ 2) :=
    mul_le_mul hw hpow (Real.rpow_nonneg (halfStep_pos x).le _) (by norm_num)
  have hkernel :
      ‖(∫ t in -(panSourceHeight x)..panSourceHeight x,
          movingShortKernel f v x m H A₁ A₂ k χ (liuPanPerronLine (panSourceSigma x) t)) -
        (∫ t in -(panSourceHeight x)..panSourceHeight x,
          movingShortKernel f v x m H A₁ A₂ k χ (liuPanPerronLine (1 / 2) t))‖ ≤
        64 / (x : ℝ) ^ 2 := by
    refine (moving_short_finite_shift_bound f v hf hv m H A₁ A₂ k χ hxnat hσ.1 hT).trans ?_
    calc
      _ ≤ (4 * (4 * (x : ℝ) ^ 2)) / panSourceHeight x *
          (2 * Real.sqrt x) * (2 * Real.sqrt x) := by gcongr
      _ = 64 * (x : ℝ) ^ 3 / panSourceHeight x := by
        calc
          _ = 64 * (x : ℝ) ^ 2 * (Real.sqrt x) ^ 2 / panSourceHeight x := by ring
          _ = _ := by rw [Real.sq_sqrt hx0.le]; ring
      _ ≤ 64 * (x : ℝ) ^ 3 / (x : ℝ) ^ 5 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (halfStep_source_height_ge_fifth hx)
      _ = _ := by field_simp
  have hnorm : ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹)‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    apply inv_le_one_of_one_le₀
    linarith [Real.one_le_pi_div_two]
  unfold movingShortIntegral
  rw [← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hnorm).trans hkernel

theorem moving_source_cell_perron_shift {q x : ℕ} (f : ℕ → ℂ) (v : ℕ → ℕ)
    (hf : ∀ a, ‖f a‖ ≤ 1) (hv : ∀ a, 1 ≤ v a ∧ v a ≤ x)
    (m H A₁ A₂ k : ℕ) (χ : PrimitiveCharacter q)
    (hx : 4 ≤ Real.log x) (hAx : A₂ ≤ x) (hHx : H ≤ x) :
    ‖movingAmplitude (panSourceG f m) (panSourceD m) v
        (2 ^ k * A₁) (min (2 ^ (k + 1) * A₁) A₂) χ -
      (movingShortIntegral f v x m H A₁ A₂ k χ (1 / 2) (panSourceHeight x) +
        movingLongIntegral f v x m H A₁ A₂ k χ (panSourceSigma x) (panSourceHeight x))‖ ≤
      388 / (x : ℝ) ^ 2 := by
  have hp := moving_amplitude_perron f hf v m (2 ^ k * A₁)
    (min (2 ^ (k + 1) * A₁) A₂) χ hx (fun a _ => hv a)
    ((min_le_right _ _).trans hAx)
  rw [moving_perron_eq_short_add_long f v x m H A₁ A₂ k χ
    (σ := panSourceSigma x) (T := panSourceHeight x)
    (by linarith [(panSourceSigma_bounds (x := x) (by linarith)).1])
    (hHx.trans (sourceHeight_floor_ge (x := x) (by linarith)))] at hp
  have hc := wu769_moving_short_inverse_square f v hf (fun a => (hv a).2) m H A₁ A₂ k χ hx hAx hHx
  calc
    _ ≤ ‖movingAmplitude (panSourceG f m) (panSourceD m) v
        (2 ^ k * A₁) (min (2 ^ (k + 1) * A₁) A₂) χ -
      (movingShortIntegral f v x m H A₁ A₂ k χ (panSourceSigma x) (panSourceHeight x) +
        movingLongIntegral f v x m H A₁ A₂ k χ (panSourceSigma x) (panSourceHeight x))‖ +
      ‖movingShortIntegral f v x m H A₁ A₂ k χ (panSourceSigma x) (panSourceHeight x) -
        movingShortIntegral f v x m H A₁ A₂ k χ (1 / 2) (panSourceHeight x)‖ := by
      convert norm_add_le
        (movingAmplitude (panSourceG f m) (panSourceD m) v
          (2 ^ k * A₁) (min (2 ^ (k + 1) * A₁) A₂) χ -
          (movingShortIntegral f v x m H A₁ A₂ k χ (panSourceSigma x) (panSourceHeight x) +
            movingLongIntegral f v x m H A₁ A₂ k χ (panSourceSigma x) (panSourceHeight x)))
        (movingShortIntegral f v x m H A₁ A₂ k χ (panSourceSigma x) (panSourceHeight x) -
          movingShortIntegral f v x m H A₁ A₂ k χ (1 / 2) (panSourceHeight x)) using 1
      congr 1
      ring
    _ ≤ 324 * ((x : ℝ) ^ 2)⁻¹ + 64 / (x : ℝ) ^ 2 := add_le_add hp hc
    _ = _ := by ring

end Wu2004MeanValue

end

end

section

-- Source: MathlibNt.Wu2004MeanValue.MovingCell

noncomputable section

open Classical Complex Finset Filter MeasureTheory

open MathlibNt.SieveTheory.LiuWeight

open AnalyticNumberTheory.LargeSieve

open AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer

open scoped BigOperators

namespace Wu2004MeanValue

def movingSourceCell (f : ℕ → ℂ) (v : ℕ → ℕ) (m A₁ A₂ k : ℕ) (R : ℝ) : ℝ :=
  ∑ q ∈ conductorCell R, (q.totient : ℝ)⁻¹ * ∑ χ : PrimitiveCharacter q,
    ‖movingAmplitude (panSourceG f m) (panSourceD m) v
      (2 ^ k * A₁) (min (2 ^ (k + 1) * A₁) A₂) χ‖

private theorem wu770_moving_cell_le_integral_means {x : ℕ} {R : ℝ}
    (f : ℕ → ℂ) (v : ℕ → ℕ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hv : ∀ a, 1 ≤ v a ∧ v a ≤ x) (m A₁ A₂ k : ℕ)
    (hx : 4 ≤ Real.log x) (hAx : A₂ ≤ x) (hR : 1 ≤ R) (hH : shortCutoff R ≤ x) :
    movingSourceCell f v m A₁ A₂ k R ≤
      (∑ q ∈ conductorCell R, (q.totient : ℝ)⁻¹ * ∑ χ : PrimitiveCharacter q,
        ‖movingShortIntegral f v x m (shortCutoff R) A₁ A₂ k χ
          (1 / 2) (panSourceHeight x)‖) +
      (∑ q ∈ conductorCell R, (q.totient : ℝ)⁻¹ * ∑ χ : PrimitiveCharacter q,
        ‖movingLongIntegral f v x m (shortCutoff R) A₁ A₂ k χ
          (panSourceSigma x) (panSourceHeight x)‖) +
      2 * R * (388 / (x : ℝ) ^ 2) := by
  have hpoint (q : ℕ) (χ : PrimitiveCharacter q) :
      ‖movingAmplitude (panSourceG f m) (panSourceD m) v
        (2 ^ k * A₁) (min (2 ^ (k + 1) * A₁) A₂) χ‖ ≤
      ‖movingShortIntegral f v x m (shortCutoff R) A₁ A₂ k χ
        (1 / 2) (panSourceHeight x)‖ +
      ‖movingLongIntegral f v x m (shortCutoff R) A₁ A₂ k χ
        (panSourceSigma x) (panSourceHeight x)‖ + 388 / (x : ℝ) ^ 2 := by
    have h := moving_source_cell_perron_shift f v hf hv m (shortCutoff R) A₁ A₂ k χ hx hAx hH
    have ht := norm_le_insert'
      (movingAmplitude (panSourceG f m) (panSourceD m) v
        (2 ^ k * A₁) (min (2 ^ (k + 1) * A₁) A₂) χ)
      (movingShortIntegral f v x m (shortCutoff R) A₁ A₂ k χ
        (1 / 2) (panSourceHeight x) +
       movingLongIntegral f v x m (shortCutoff R) A₁ A₂ k χ
         (panSourceSigma x) (panSourceHeight x))
    exact ht.trans (add_le_add (norm_add_le _ _) h)
  unfold movingSourceCell
  calc
    _ ≤ ∑ q ∈ conductorCell R, (q.totient : ℝ)⁻¹ * ∑ χ : PrimitiveCharacter q,
        (‖movingShortIntegral f v x m (shortCutoff R) A₁ A₂ k χ
          (1 / 2) (panSourceHeight x)‖ +
        ‖movingLongIntegral f v x m (shortCutoff R) A₁ A₂ k χ
          (panSourceSigma x) (panSourceHeight x)‖ + 388 / (x : ℝ) ^ 2) := by
      apply sum_le_sum
      intro q hq
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ => hpoint q χ) (by positivity)
    _ ≤ _ := by
      simp only [sum_add_distrib, mul_add]
      gcongr
      exact primitive_cell_constant_le hR (by positivity)

theorem chosen_source_moving_cell_log_saving :
    ∃ C : ℝ, 0 < C ∧ ∀ B ε : ℝ, 0 ≤ B → 0 < ε →
      ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
      ∀ (j m A₁ A₂ k : ℕ) (f : ℕ → ℂ) (v : ℕ → ℕ),
      (∀ a, 1 ≤ v a ∧ v a ≤ x) →
      A₂ ≤ x → conductorRadius x B j ≤ upperConductor x B →
      (A₂ : ℝ) ≤ (x : ℝ) ^ (1 - ε) → Real.log x ^ (2 * B) ≤ A₁ →
      (∀ n, ‖f n‖ ≤ 1) →
      movingSourceCell f v m A₁ A₂ k (conductorRadius x B j) ≤
        C * (x : ℝ) * Real.log x ^ (4 - B) + 776 / (x : ℝ) := by
  obtain ⟨C₁, hC₁, hs⟩ := chosen_short_mean_uniform
  obtain ⟨C₂, hC₂, hl⟩ := chosen_long_mean_uniform
  refine ⟨36 * C₁ + 36 * Real.exp 2 * C₂, by positivity, ?_⟩
  intro B ε hB hε
  obtain ⟨X₁, hX₁⟩ := hs B ε hB hε
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4 : ℝ)))
  refine ⟨max X₁ X₂, ?_⟩
  intro x hx j m A₁ A₂ k f v hv hAx hRD hApower hAlow hf
  have hxlog : 4 ≤ Real.log (x : ℝ) := hX₂ x ((le_max_right X₁ X₂).trans hx)
  have hxlog1 : 1 ≤ Real.log (x : ℝ) := by linarith
  have hxpos := source_pos_of_log hxlog1
  have hxone : (1 : ℝ) ≤ x := by exact_mod_cast hxpos
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogpos : 0 < Real.log (x : ℝ) := by linarith
  have hR := conductorRadius_ge_one j hxlog1 hB
  have hH := shortCutoff_le_x hxlog1 hB (by linarith : 0 ≤ conductorRadius x B j) hRD
  have hline (σ : ℝ) : Continuous (liuPanPerronLine σ) := by
    unfold liuPanPerronLine
    fun_prop
  have hσ : 1 ≤ panSourceSigma x := by
    unfold panSourceSigma
    linarith [one_div_pos.mpr hlogpos]
  have hshortInt := primitive_integral_mean_le (conductorCell (conductorRadius x B j))
    (fun q χ t => movingG f v x m A₁ A₂ k χ (liuPanPerronLine (1 / 2) t) *
      panShortF₁ m (shortCutoff (conductorRadius x B j)) χ (liuPanPerronLine (1 / 2) t))
    (le_refl (1 / 2 : ℝ)) (halfStep_pos x)
    (show 0 ≤ panSourceHeight x from (Real.exp_pos _).le)
    (show 0 ≤ C₁ * Real.sqrt x * Real.log x ^ (1 - B) by positivity)
    (fun q _ χ => ((movingG_differentiable f v x m A₁ A₂ k χ).continuous.comp
      (hline _)).mul ((panShortF₁_differentiable m
        (shortCutoff (conductorRadius x B j)) χ).continuous.comp (hline _)))
    (fun t _ => hX₁ x ((le_max_left X₁ X₂).trans hx) j m A₁ A₂ k
      (movingCoefficient f v x (liuPanPerronLine (1 / 2) t))
      (liuPanPerronLine (1 / 2) t) hRD hApower
      (movingCoefficient_norm_le f v x hf (fun a => (hv a).2) (by simp [liuPanPerronLine]))
      (by simp [liuPanPerronLine]))
  have hlongInt := primitive_integral_mean_le (conductorCell (conductorRadius x B j))
    (fun q χ t => movingG f v x m A₁ A₂ k χ (liuPanPerronLine (panSourceSigma x) t) *
      longF₂ m (shortCutoff (conductorRadius x B j)) (panSourceHeight x) χ
        (liuPanPerronLine (panSourceSigma x) t))
    (show 1 / 2 ≤ panSourceSigma x by linarith) (halfStep_pos x)
    (show 0 ≤ panSourceHeight x from (Real.exp_pos _).le)
    (show 0 ≤ C₂ * (Real.log x) ^ 2 / Real.log x ^ B by positivity)
    (fun q _ χ => ((movingG_differentiable f v x m A₁ A₂ k χ).continuous.comp
      (hline _)).mul ((longF₂_differentiable m
        (shortCutoff (conductorRadius x B j)) (panSourceHeight x) χ).continuous.comp (hline _)))
    (fun t _ => hl B x x j m A₁ A₂ k
      (movingCoefficient f v x (liuPanPerronLine (panSourceSigma x) t))
      (liuPanPerronLine (panSourceSigma x) t) hB hxlog1 le_rfl hAlow
      (movingCoefficient_norm_le f v x hf (fun a => (hv a).2)
        (by simp only [liuPanPerronLine, add_re, ofReal_re, mul_re, I_re, mul_zero,
          ofReal_im, I_im, zero_mul, sub_self, add_zero]; linarith))
      (by simpa [liuPanPerronLine] using hσ))
  have hmain := (wu770_moving_cell_le_integral_means f v hf hv m A₁ A₂ k hxlog hAx hR hH).trans
    (add_le_add (add_le_add hshortInt hlongInt) le_rfl)
  have hsqrt : liuPanPerronHalfStep x ^ (1 / 2 : ℝ) ≤ 2 * Real.sqrt x := by
    rw [← Real.sqrt_eq_rpow]
    have hsq := Real.sq_sqrt (halfStep_pos x).le
    have hxq := Real.sq_sqrt hx0.le
    have hp := Real.sqrt_nonneg (liuPanPerronHalfStep x)
    have hxp := Real.sqrt_nonneg (x : ℝ)
    unfold liuPanPerronHalfStep at hsq hp ⊢
    nlinarith
  have hlogT := log_source_height_le hxlog1
  have hlognonneg : 0 ≤ Real.log (1 + panSourceHeight x) :=
    Real.log_nonneg (by have : 0 < panSourceHeight x := Real.exp_pos _; linarith)
  have hshort :
      6 * liuPanPerronHalfStep x ^ (1 / 2 : ℝ) *
          (C₁ * Real.sqrt x * Real.log x ^ (1 - B)) * Real.log (1 + panSourceHeight x) ≤
        36 * C₁ * (x : ℝ) * Real.log x ^ (4 - B) := by
    calc
      _ ≤ 6 * (2 * Real.sqrt x) * (C₁ * Real.sqrt x * Real.log x ^ (1 - B)) *
          (3 * (Real.log x) ^ 2) := by gcongr
      _ = 36 * C₁ * (x : ℝ) * Real.log x ^ (3 - B) := by
        rw [show (3 - B : ℝ) = (1 - B) + 2 by ring, Real.rpow_add hlogpos,
          Real.rpow_two]
        calc
          _ = 36 * C₁ * (Real.sqrt (x : ℝ)) ^ 2 *
              (Real.log x ^ (1 - B) * (Real.log x) ^ 2) := by ring
          _ = _ := by rw [Real.sq_sqrt hx0.le]
      _ ≤ _ := by
        gcongr
        norm_num
  have hlong :
      6 * liuPanPerronHalfStep x ^ panSourceSigma x *
          (C₂ * (Real.log x) ^ 2 / Real.log x ^ B) * Real.log (1 + panSourceHeight x) ≤
        (36 * Real.exp 2 * C₂) * (x : ℝ) * Real.log x ^ (4 - B) := by
    calc
      _ ≤ 6 * (2 * Real.exp 2 * (x : ℝ)) *
          (C₂ * (Real.log x) ^ 2 / Real.log x ^ B) * (3 * (Real.log x) ^ 2) := by
        gcongr
        exact halfStep_source_power_le_linear hxlog hxpos le_rfl
      _ = _ := by
        rw [Real.rpow_sub hlogpos, Real.rpow_ofNat]
        ring
  have hRx : conductorRadius x B j ≤ (x : ℝ) := by
    refine (hRD.trans (upperConductor_le_sqrt hxlog1 hB)).trans ?_
    nlinarith [Real.sq_sqrt hx0.le, Real.sqrt_nonneg (x : ℝ)]
  have herr : 2 * conductorRadius x B j * (388 / (x : ℝ) ^ 2) ≤ 776 / (x : ℝ) := by
    calc
      _ ≤ 2 * (x : ℝ) * (388 / (x : ℝ) ^ 2) := by gcongr
      _ = _ := by field_simp; norm_num
  refine hmain.trans (add_le_add (add_le_add hshort hlong) herr |>.trans ?_)
  exact le_of_eq (by ring)

end Wu2004MeanValue

end

end

section

-- Source: MathlibNt.Wu2004MeanValue.MovingHighAggregate

noncomputable section

open Classical Complex Finset Filter

open AnalyticNumberTheory.LargeSieve

open AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer

open scoped BigOperators

namespace Wu2004MeanValue

def movingHighSource (f : ℕ → ℂ) (v : ℕ → ℕ) (m x A₁ A₂ : ℕ) (B : ℝ) : ℝ :=
  ∑ q ∈ Ioc ⌊lowConductor x B⌋₊ ⌊upperConductor x B⌋₊,
    (q.totient : ℝ)⁻¹ * ∑ χ : PrimitiveCharacter q,
      ‖movingAmplitude (panSourceG f m) (panSourceD m) v A₁ A₂ χ‖

theorem movingAmplitude_eq_sum_dyadicCells {q : ℕ} (A D : ℕ → ℂ)
    (v : ℕ → ℕ) (A₁ A₂ : ℕ) (hA₁ : 0 < A₁) (χ : PrimitiveCharacter q) :
    movingAmplitude A D v A₁ A₂ χ =
      ∑ k ∈ range (panDyadicDepth A₁ A₂),
        movingAmplitude A D v (A₁ * 2 ^ k) (min (2 * (A₁ * 2 ^ k)) A₂) χ := by
  unfold movingAmplitude
  rw [← panDyadicCells_cover A₁ A₂ hA₁,
    sum_biUnion (panDyadicCells_pairwise A₁ A₂ hA₁)]
  simp only [panDyadicCell]

theorem movingHighSource_le_sum_active_cells
    (f : ℕ → ℂ) (v : ℕ → ℕ) (m x A₁ A₂ : ℕ) (B : ℝ)
    (hx : 1 ≤ Real.log x) (hB : 0 ≤ B) (hA₁ : 0 < A₁) :
    movingHighSource f v m x A₁ A₂ B ≤
      ∑ j ∈ (range (Nat.log 2 x + 1)).filter
          (fun j => conductorRadius x B j ≤ upperConductor x B),
        ∑ k ∈ range (panDyadicDepth A₁ A₂),
          movingSourceCell f v m A₁ A₂ k (conductorRadius x B j) := by
  let s := (range (Nat.log 2 x + 1)).filter
    (fun j => conductorRadius x B j ≤ upperConductor x B)
  let w := fun q : ℕ => (q.totient : ℝ)⁻¹ *
    ∑ χ : PrimitiveCharacter q,
      ‖movingAmplitude (panSourceG f m) (panSourceD m) v A₁ A₂ χ‖
  have hw (q : ℕ) : 0 ≤ w q := by dsimp [w]; positivity
  have hcover : Ioc ⌊lowConductor x B⌋₊ ⌊upperConductor x B⌋₊ ⊆
      s.biUnion (fun j => conductorCell (conductorRadius x B j)) := by
    intro q hq
    obtain ⟨j, hj, hact, hcell⟩ := mem_active_conductorCell hx hB hq
    exact mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨hj, hact⟩, hcell⟩
  calc
    _ ≤ ∑ q ∈ s.biUnion (fun j => conductorCell (conductorRadius x B j)), w q :=
      sum_le_sum_of_subset_of_nonneg hcover (by intro q _ _; exact hw q)
    _ ≤ ∑ j ∈ s, ∑ q ∈ conductorCell (conductorRadius x B j), w q :=
      sum_biUnion_le_sum_sum_nonneg s _ w hw
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      calc
        _ ≤ ∑ q ∈ conductorCell (conductorRadius x B j), (q.totient : ℝ)⁻¹ *
            ∑ χ : PrimitiveCharacter q,
              ∑ k ∈ range (panDyadicDepth A₁ A₂),
                ‖movingAmplitude (panSourceG f m) (panSourceD m) v
                  (2 ^ k * A₁) (min (2 ^ (k + 1) * A₁) A₂) χ‖ := by
          apply sum_le_sum
          intro q hq
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply sum_le_sum
          intro χ hχ
          rw [movingAmplitude_eq_sum_dyadicCells
            (panSourceG f m) (panSourceD m) v A₁ A₂ hA₁ χ]
          convert norm_sum_le _ _ using 1
          simp [pow_succ, mul_comm, mul_left_comm]
        _ = ∑ k ∈ range (panDyadicDepth A₁ A₂),
            movingSourceCell f v m A₁ A₂ k (conductorRadius x B j) := by
          unfold movingSourceCell
          simp_rw [mul_sum]
          rw [sum_comm]
          apply sum_congr rfl
          intro q hq
          rw [sum_comm]

private theorem wu772_chosen_moving_high_depth_saving :
    ∃ C : ℝ, 0 < C ∧ ∀ B ε : ℝ, 0 ≤ B → 0 < ε →
      ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
      ∀ (m A₁ A₂ : ℕ) (f : ℕ → ℂ) (v : ℕ → ℕ),
      (∀ a, 1 ≤ v a ∧ v a ≤ x) →
      A₂ ≤ x → (A₂ : ℝ) ≤ (x : ℝ) ^ (1 - ε) →
      Real.log x ^ (2 * B) ≤ A₁ → (∀ n, ‖f n‖ ≤ 1) →
      movingHighSource f v m x A₁ A₂ B ≤
        (Nat.log 2 x + 1 : ℝ) ^ 2 *
          (C * (x : ℝ) * Real.log x ^ (4 - B) + 776 / (x : ℝ)) := by
  obtain ⟨C, hC, hcell⟩ := chosen_source_moving_cell_log_saving
  refine ⟨C, hC, ?_⟩
  intro B ε hB hε
  obtain ⟨X₁, hX₁⟩ := hcell B ε hB hε
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4 : ℝ)))
  refine ⟨max X₁ X₂, ?_⟩
  intro x hx m A₁ A₂ f v hv hAx hApower hAlow hf
  have hxlog : 4 ≤ Real.log (x : ℝ) := hX₂ x ((le_max_right X₁ X₂).trans hx)
  have hxlog1 : 1 ≤ Real.log (x : ℝ) := by linarith
  have hA₁ : 0 < A₁ := by
    have hp : (0 : ℝ) < Real.log x ^ (2 * B) :=
      Real.rpow_pos_of_pos (by linarith) _
    have : (0 : ℝ) < A₁ := hp.trans_le hAlow
    exact_mod_cast this
  let M := C * (x : ℝ) * Real.log x ^ (4 - B) + 776 / (x : ℝ)
  have hM : 0 ≤ M := by
    dsimp [M]
    have : 0 ≤ Real.log (x : ℝ) := by linarith
    positivity
  let s := (range (Nat.log 2 x + 1)).filter
    (fun j => conductorRadius x B j ≤ upperConductor x B)
  have hs : s.card ≤ Nat.log 2 x + 1 :=
    (card_filter_le _ _).trans_eq (card_range _)
  calc
    _ ≤ ∑ j ∈ s, ∑ k ∈ range (panDyadicDepth A₁ A₂),
        movingSourceCell f v m A₁ A₂ k (conductorRadius x B j) :=
      movingHighSource_le_sum_active_cells f v m x A₁ A₂ B hxlog1 hB hA₁
    _ ≤ ∑ j ∈ s, ∑ _k ∈ range (panDyadicDepth A₁ A₂), M := by
      apply sum_le_sum
      intro j hj
      apply sum_le_sum
      intro k hk
      exact hX₁ x ((le_max_left X₁ X₂).trans hx) j m A₁ A₂ k f v hv hAx
        (mem_filter.mp hj).2 hApower hAlow hf
    _ = (s.card : ℝ) * (panDyadicDepth A₁ A₂ : ℝ) * M := by simp; ring
    _ ≤ (Nat.log 2 x + 1 : ℝ) * (Nat.log 2 x + 1 : ℝ) * M := by
      gcongr
      · exact_mod_cast hs
      · exact_mod_cast source_depth_le (A₁ := A₁) hAx
    _ = _ := by rw [pow_two]

theorem chosen_high_source_common_moving_profile_log_saving :
    ∃ C : ℝ, 0 < C ∧ ∀ B ε : ℝ, 0 ≤ B → 0 < ε →
      ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
      ∀ (m A₁ A₂ : ℕ) (f : ℕ → ℂ) (v : ℕ → ℕ),
      (∀ a ∈ Ioc A₁ A₂, v a ≤ x) →
      A₂ ≤ x → (A₂ : ℝ) ≤ (x : ℝ) ^ (1 - ε) →
      Real.log x ^ (2 * B) ≤ A₁ → (∀ n, ‖f n‖ ≤ 1) →
      movingHighSource f v m x A₁ A₂ B ≤
        C * (x : ℝ) * Real.log x ^ (6 - B) +
          6984 * (Real.log x) ^ 2 / (x : ℝ) := by
  obtain ⟨C, hC, hdepth⟩ := wu772_chosen_moving_high_depth_saving
  refine ⟨9 * C, by positivity, ?_⟩
  intro B ε hB hε
  obtain ⟨X₁, hX₁⟩ := hdepth B ε hB hε
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4 : ℝ)))
  refine ⟨max X₁ X₂, ?_⟩
  intro x hx m A₁ A₂ f v hv hAx hApower hAlow hf
  have hxlog : 4 ≤ Real.log (x : ℝ) := hX₂ x ((le_max_right X₁ X₂).trans hx)
  have hlogpos : 0 < Real.log (x : ℝ) := by linarith
  have hxpos : 1 ≤ x := source_pos_of_log (by linarith)
  let f' : ℕ → ℂ := fun a => if v a = 0 then 0 else f a
  let v' : ℕ → ℕ := fun a => if a ∈ Ioc A₁ A₂ then max 1 (v a) else 1
  have hf' : ∀ a, ‖f' a‖ ≤ 1 := by
    intro a
    dsimp [f']
    split_ifs <;> simp [hf]
  have hv' : ∀ a, 1 ≤ v' a ∧ v' a ≤ x := by
    intro a
    dsimp [v']
    split_ifs with ha
    · exact ⟨le_max_left _ _, max_le hxpos (hv a ha)⟩
    · exact ⟨le_rfl, hxpos⟩
  have heq : movingHighSource f v m x A₁ A₂ B = movingHighSource f' v' m x A₁ A₂ B := by
    unfold movingHighSource
    apply sum_congr rfl
    intro q hq
    congr 1
    apply sum_congr rfl
    intro χ hχ
    congr 1
    unfold movingAmplitude
    apply sum_congr rfl
    intro a ha
    by_cases hz : v a = 0
    · simp [f', hz, panSourceG]
    · have hpos : 1 ≤ v a := by omega
      have hva : v' a = v a := by simp only [v', ite_eq_left ha, max_eq_right hpos]
      rw [hva]
      simp only [panSourceG, f', ite_eq_right hz]
  rw [heq]
  calc
    _ ≤ (Nat.log 2 x + 1 : ℝ) ^ 2 *
        (C * (x : ℝ) * Real.log x ^ (4 - B) + 776 / (x : ℝ)) :=
      hX₁ x ((le_max_left X₁ X₂).trans hx) m A₁ A₂ f' v' hv' hAx hApower hAlow hf'
    _ ≤ (3 * Real.log x) ^ 2 *
        (C * (x : ℝ) * Real.log x ^ (4 - B) + 776 / (x : ℝ)) := by
      gcongr
      exact log_depth_le_three_log hxlog
    _ = _ := by
      rw [show (6 - B : ℝ) = 2 + (4 - B) by ring, Real.rpow_add hlogpos,
        Real.rpow_two]
      ring

end Wu2004MeanValue

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryExtractedPhase

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def wReciprocalPhase (v : WGCDData) (a : ℤ) : UnitAddCircle :=
  (((a : ℝ) * ((v.d₁ : ℝ) * v.n₁ - v.n₂) *
    wPhaseInverse (v.D' * v.n₂ * v.k₁) (v.n₁ * v.k₂) /
    ((v.n₁ : ℝ) * v.k₂) : ℝ) : UnitAddCircle)

def wAnalyticWeight (D D' : ℕ) (a : ℤ) (u h k n r s : ℝ) : ℂ :=
  (((D : ℝ) * k * r * s)⁻¹ : ℂ) *
    (Real.fourierChar
      (h * (-u / ((D : ℝ) * k * r * s) +
        (a : ℝ) / (n * k * r * s * D'))) : ℂ)

theorem fourier_real_eq_fourierChar (h : ℤ) (v : ℝ) :
    fourier h (v : UnitAddCircle) = (Real.fourierChar ((h : ℝ) * v) : ℂ) := by
  rw [fourier_coe_apply, Real.fourierChar_apply]
  push_cast
  congr 1
  ring

private theorem wu1526_fourier_add_phase (h : ℤ) (v w : UnitAddCircle) :
    fourier h (v + w) = fourier h v * fourier h w := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem wFourierExponential_eq_analyticWeight
    {v : WGCDData} {q r N₁ N₂ : ℕ}
    (hv : v.Valid q r N₁ N₂) (hc : WCompatible q r N₁ N₂)
    (a h : ℤ) (u : ℝ) :
    wFourierExponential a q r N₁ N₂ h u =
      wAnalyticWeight v.D v.D' a u h v.k₁ v.n₁ v.k₂ 1 *
        fourier h (wSmallRootPhase v.d v.d₁ v.δ v.δ₁ v.δ₂
          v.k₁ v.k₂ v.n₁ v.n₂ a) *
        fourier h (wReciprocalPhase v a) := by
  unfold wFourierExponential
  rw [productCRTResidue_phase_smallRoot hv hc a, wu1526_fourier_add_phase, wu1526_fourier_add_phase,
    fourier_real_eq_fourierChar]
  unfold wAnalyticWeight wReciprocalPhase
  rw [hv.lcm_eq]
  push_cast
  simp only [mul_one]
  rw [mul_add, AddChar.map_add_eq_mul, Circle.coe_mul]
  have he : - (u * ((h : ℝ) / ((v.D : ℝ) * v.k₁ * v.k₂))) =
      (h : ℝ) * (-u / ((v.D : ℝ) * v.k₁ * v.k₂)) := by ring
  rw [he]
  ring

theorem wExtractedOriginal_valid {N Q : Finset ℕ} {a : ℤ}
    {P : WOriginalTuple → Prop} {R S ξ : ℝ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {z : WExtractedTuple} (hz : z ∈ wFactorExtractionTuples N Q a P R S ξ) :
    (wGCDTuple (wExtractedOriginal z)).Valid
      (wExtractedOriginal z).1.1 (wExtractedOriginal z).1.2
      (wExtractedOriginal z).2.1 (wExtractedOriginal z).2.2 ∧
    WCompatible (wExtractedOriginal z).1.1 (wExtractedOriginal z).1.2
      (wExtractedOriginal z).2.1 (wExtractedOriginal z).2.2 := by
  obtain ⟨_, _, _, _, _, _, hq, hn₁, hn₂, hr, hc, _⟩ :=
    mem_wFactorExtractionTuples_iff.mp hz
  exact ⟨wGCDData_valid (hQ _ (mem_filter.mp hq).1)
    (hQ _ (mem_filter.mp hr).1) (hN _ hn₁) (hN _ hn₂), hc⟩

theorem wExtracted_k₂_eq {N Q : Finset ℕ} {a : ℤ}
    {P : WOriginalTuple → Prop} {R S ξ : ℝ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {z : WExtractedTuple} (hz : z ∈ wFactorExtractionTuples N Q a P R S ξ) :
    (wGCDTuple (wExtractedOriginal z)).k₂ = z.1.2.1 * z.1.2.2 := by
  obtain ⟨hv, _⟩ := wExtractedOriginal_valid hN hQ hz
  obtain ⟨_, _, he, _⟩ := wExtracted_extraction_spec hz
  apply Nat.mul_left_cancel (Nat.mul_pos hv.δ_pos hv.δ₂_pos)
  rw [← hv.r_eq, ← he]
  dsimp [wExtractedOriginal]
  ring

def wExtractedArithmeticPhase (a h : ℤ) (z : WExtractedTuple) : ℂ :=
  let v := wGCDTuple (wExtractedOriginal z)
  fourier h (wSmallRootPhase v.d v.d₁ v.δ v.δ₁ v.δ₂
    v.k₁ v.k₂ v.n₁ v.n₂ a) * fourier h (wReciprocalPhase v a)

theorem wExtractedKeyExponential_eq_analyticWeight
    {N Q : Finset ℕ} (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    (H : ℕ → ℕ → ℕ) (β c₁ γ ζ : ℕ → ℝ) (a : ℤ)
    (P : WOriginalTuple → Prop) (R S ξ : ℝ) (b : ℕ) (K : WExtractedKey) (u : ℝ) :
    wExtractedKeyExponential H N Q β c₁ γ ζ a P R S ξ b K u =
      ∑ t ∈ wExtractedKeyFiber H N Q a P R S ξ b K,
        let v := wGCDTuple (wExtractedOriginal t.1)
        (wExtractedCoefficient β c₁ γ ζ t.1 : ℂ) *
          wExtractedArithmeticPhase a t.2 t.1 *
          wAnalyticWeight v.D v.D' a u t.2 v.k₁ v.n₁ t.1.1.2.1 t.1.1.2.2 := by
  unfold wExtractedKeyExponential wFourierExponentialSum
  apply sum_congr rfl
  intro t ht
  have hz := (mem_wExtractedFrequencies_iff.mp
    (mem_filter.mp (mem_wExtractedKeyFiber_iff.mp ht).1).1).1
  obtain ⟨hv, hc⟩ := wExtractedOriginal_valid hN hQ hz
  rw [wFourierExponential_eq_analyticWeight hv hc]
  dsimp only
  unfold wExtractedArithmeticPhase
  have he := wExtracted_k₂_eq hN hQ hz
  have hw : wAnalyticWeight (wGCDTuple (wExtractedOriginal t.1)).D
      (wGCDTuple (wExtractedOriginal t.1)).D' a u t.2
      (wGCDTuple (wExtractedOriginal t.1)).k₁
      (wGCDTuple (wExtractedOriginal t.1)).n₁
      (wGCDTuple (wExtractedOriginal t.1)).k₂ 1 =
    wAnalyticWeight (wGCDTuple (wExtractedOriginal t.1)).D
      (wGCDTuple (wExtractedOriginal t.1)).D' a u t.2
      (wGCDTuple (wExtractedOriginal t.1)).k₁
      (wGCDTuple (wExtractedOriginal t.1)).n₁ t.1.1.2.1 t.1.1.2.2 := by
    rw [he]
    simp only [wAnalyticWeight, Nat.cast_mul, Complex.ofReal_mul,
      Complex.ofReal_one, mul_one, mul_assoc]
  rw [hw]
  ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryExtractedScale

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def WExtractedKey.D (K : WExtractedKey) : ℕ :=
  K.1.2.2.1 * K.1.2.2.2.1 * K.1.2.2.2.2

def WExtractedKey.D' (K : WExtractedKey) : ℕ :=
  K.1.1 * K.1.2.1 * K.D

theorem wExtractedKeyFiber_moduli {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    {a : ℤ} {P : WOriginalTuple → Prop} {R S ξ : ℝ} {b : ℕ}
    {K : WExtractedKey} {t : WExtractedTuple × ℤ}
    (ht : t ∈ wExtractedKeyFiber H N Q a P R S ξ b K) :
    (wGCDTuple (wExtractedOriginal t.1)).D = K.D ∧
      (wGCDTuple (wExtractedOriginal t.1)).D' = K.D' := by
  have hk := (wExtractedKeyFiber_spec ht).1
  constructor
  · exact congrArg (fun v : ℕ × ℕ × ℕ × ℕ × ℕ =>
      v.2.2.1 * v.2.2.2.1 * v.2.2.2.2) hk
  · exact congrArg (fun v : ℕ × ℕ × ℕ × ℕ × ℕ =>
      v.1 * v.2.1 * (v.2.2.1 * v.2.2.2.1 * v.2.2.2.2)) hk

theorem wExtractedKeyFiber_positive {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {P : WOriginalTuple → Prop} {R S ξ : ℝ} {b : ℕ}
    {K : WExtractedKey} {t : WExtractedTuple × ℤ}
    (ht : t ∈ wExtractedKeyFiber H N Q a P R S ξ b K) :
    0 < K.D ∧ 0 < K.D' ∧ 0 < K.2 ∧ 0 < t.1.1.1.2 ∧
      0 < (wGCDTuple (wExtractedOriginal t.1)).k₁ ∧
      0 < (wGCDTuple (wExtractedOriginal t.1)).n₁ ∧
      0 < t.1.1.2.1 ∧ 0 < t.1.1.2.2 ∧ t.2 ≠ 0 := by
  have hb := (mem_wExtractedKeyFiber_iff.mp ht).1
  have hz := (mem_wExtractedFrequencies_iff.mp (mem_filter.mp hb).1).1
  have hv := (wExtractedOriginal_valid hN hQ hz).1
  have he := wExtractedKeyFiber_moduli ht
  have hs := wExtractedKeyFiber_spec ht
  have hmem := mem_wFactorExtractionTuples_iff.mp hz
  exact ⟨he.1 ▸ hv.D_pos, he.2 ▸ hv.D'_pos, hs.2.2.1, hs.2.2.2.1,
    hv.k₁_pos, hv.n₁_pos, (mem_Ioc.mp hmem.2.2.1).1,
    (mem_Ioc.mp hmem.2.2.2.1).1, (mem_filter.mp hb).2.1⟩

theorem wExtractedKeyExponential_eq_fixedWeight
    {N Q : Finset ℕ} (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    (H : ℕ → ℕ → ℕ) (β c₁ γ ζ : ℕ → ℝ) (a : ℤ)
    (P : WOriginalTuple → Prop) (R S ξ : ℝ) (b : ℕ) (K : WExtractedKey) (u : ℝ) :
    wExtractedKeyExponential H N Q β c₁ γ ζ a P R S ξ b K u =
      ∑ t ∈ wExtractedKeyFiber H N Q a P R S ξ b K,
        let v := wGCDTuple (wExtractedOriginal t.1)
        (wExtractedCoefficient β c₁ γ ζ t.1 : ℂ) *
          wExtractedArithmeticPhase a t.2 t.1 *
          wAnalyticWeight K.D K.D' a u t.2 v.k₁ v.n₁ t.1.1.2.1 t.1.1.2.2 := by
  rw [wExtractedKeyExponential_eq_analyticWeight hN hQ]
  apply sum_congr rfl
  intro t ht
  dsimp only
  rw [(wExtractedKeyFiber_moduli ht).1, (wExtractedKeyFiber_moduli ht).2]

theorem WGCDData.Valid.slow_denominator {v : WGCDData} {q r N₁ N₂ : ℕ}
    (hv : v.Valid q r N₁ N₂) :
    v.n₁ * v.k₁ * v.k₂ * v.D' = N₁ * q.lcm r := by
  rw [hv.N₁_eq, hv.lcm_eq]
  unfold WGCDData.D'
  ring

theorem wAnalytic_reference_budget
    {D D' h k n r s H K N R S : ℝ}
    (hD : 0 < D) (hD' : 0 < D') (hk : 0 < k) (hn : 0 < n)
    (hr : 0 < r) (hs : 0 < s) (hK : 0 < K) (hN : 0 < N)
    (hR : 0 < R) (hS : 0 < S)
    (hH : 0 ≤ H) (hHh : H ≤ |h|)
    (hkK : k ≤ 2 * K) (hnN : n ≤ 2 * N)
    (hrR : r ≤ 2 * R) (hsS : s ≤ 2 * S) (u a : ℝ) :
    H * (|u| / (D * K * R * S) + |a| / (N * K * R * S * D')) ≤
      16 * (|h| * (|u| / (D * k * r * s) + |a| / (n * k * r * s * D'))) := by
  have hprod : D * k * r * s ≤ 16 * (D * K * R * S) := by
    calc
      _ ≤ D * (2 * K) * (2 * R) * (2 * S) := by gcongr
      _ ≤ _ := by nlinarith [show 0 ≤ D * K * R * S by positivity]
  have hprod' : n * k * r * s * D' ≤ 16 * (N * K * R * S * D') := by
    calc
      _ ≤ (2 * N) * (2 * K) * (2 * R) * (2 * S) * D' := by gcongr
      _ = _ := by ring
  have hu : |u| / (D * K * R * S) ≤ 16 * (|u| / (D * k * r * s)) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hprod (abs_nonneg u)]
  have ha : |a| / (N * K * R * S * D') ≤ 16 * (|a| / (n * k * r * s * D')) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hprod' (abs_nonneg a)]
  calc
    _ ≤ H * (16 * (|u| / (D * k * r * s)) +
      16 * (|a| / (n * k * r * s * D'))) :=
      mul_le_mul_of_nonneg_left (add_le_add hu ha) hH
    _ ≤ |h| * (16 * (|u| / (D * k * r * s)) +
      16 * (|a| / (n * k * r * s * D'))) :=
      mul_le_mul_of_nonneg_right hHh (by positivity)
    _ = _ := by ring

theorem wAnalyticWeight_normalize (D D' : ℕ) (a : ℤ)
    (u H K N R S : ℝ) (v : Fin 5 → ℝ) :
    wAnalyticWeight D D' a u (H * v 0) (K * v 1) (N * v 2)
        (R * v 3) (S * v 4) =
      (((D : ℝ) * K * R * S)⁻¹ : ℂ) *
        (((v 1 * v 3 * v 4)⁻¹ : ℝ) : ℂ) *
        (Real.fourierChar
          ((-H * u / ((D : ℝ) * K * R * S)) * v 0 / (v 1 * v 3 * v 4) +
            (H * (a : ℝ) / (N * K * R * S * D')) *
              v 0 / (v 1 * v 2 * v 3 * v 4)) : ℂ) := by
  unfold wAnalyticWeight
  have he : (D : ℝ) * (K * v 1) * (R * v 3) * (S * v 4) =
      ((D : ℝ) * K * R * S) * (v 1 * v 3 * v 4) := by ring
  have he' : (N * v 2) * (K * v 1) * (R * v 3) * (S * v 4) * D' =
      (N * K * R * S * D') * (v 1 * v 2 * v 3 * v 4) := by ring
  simp only [he, he', mul_inv_rev, Complex.ofReal_mul, Complex.ofReal_inv,
    div_eq_mul_inv]
  congr 1
  · ring
  · congr 2
    ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDyadicCoordinates

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def wAnalyticCoordinates (t : WExtractedTuple × ℤ) : Fin 5 → ℕ :=
  ![t.2.natAbs, (wGCDTuple (wExtractedOriginal t.1)).k₁,
    (wGCDTuple (wExtractedOriginal t.1)).n₁, t.1.1.2.1, t.1.1.2.2]

theorem wAnalyticCoordinates_pos {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {P : WOriginalTuple → Prop} {R S ξ : ℝ} {b : ℕ}
    {K : WExtractedKey} {t : WExtractedTuple × ℤ}
    (ht : t ∈ wExtractedKeyFiber H N Q a P R S ξ b K) (i : Fin 5) :
    0 < wAnalyticCoordinates t i := by
  obtain ⟨_, _, _, _, hk, hn, hr, hs, hh⟩ := wExtractedKeyFiber_positive hN hQ ht
  have hh' : 0 < t.2.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hh)
  revert i
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
    wAnalyticCoordinates, Matrix.cons_val_zero, Matrix.cons_val_succ]
  exact ⟨hh', hk, hn, hr, hs⟩

def wDyadicScale (n : ℕ) : ℝ := (2 : ℝ) ^ Nat.log 2 n

theorem wDyadicScale_bounds {n : ℕ} (hn : 0 < n) :
    wDyadicScale n ≤ (n : ℝ) ∧ (n : ℝ) < 2 * wDyadicScale n := by
  unfold wDyadicScale
  constructor
  · exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  · have hb := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
    rw [pow_succ, mul_comm] at hb
    exact_mod_cast hb

def wAnalyticDyadicKey (t : WExtractedTuple × ℤ) : Fin 5 → ℕ :=
  fun i => Nat.log 2 (wAnalyticCoordinates t i)

def wAnalyticPrefix (T : Finset (WExtractedTuple × ℤ)) (v : Fin 5 → ℕ) :
    Finset (WExtractedTuple × ℤ) :=
  T.filter (fun t => ∀ i, wAnalyticCoordinates t i ≤ v i)

def wAnalyticPrefixSum (T : Finset (WExtractedTuple × ℤ))
    (β c₁ γ ζ : ℕ → ℝ) (a : ℤ) (v : Fin 5 → ℕ) : ℂ :=
  ∑ t ∈ wAnalyticPrefix T v,
    (wExtractedCoefficient β c₁ γ ζ t.1 : ℂ) * wExtractedArithmeticPhase a t.2 t.1

def wAnalyticDyadicBlock (T : Finset (WExtractedTuple × ℤ))
    (j : Fin 5 → ℕ) (positive : Bool) : Finset (WExtractedTuple × ℤ) :=
  T.filter (fun t => wAnalyticDyadicKey t = j ∧ decide (0 < t.2) = positive)

theorem wAnalyticDyadicBlock_bounds {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {P : WOriginalTuple → Prop} {R S ξ : ℝ} {b : ℕ}
    {K : WExtractedKey} {j : Fin 5 → ℕ} {positive : Bool}
    {t : WExtractedTuple × ℤ}
    (ht : t ∈ wAnalyticDyadicBlock
      (wExtractedKeyFiber H N Q a P R S ξ b K) j positive) (i : Fin 5) :
    (2 : ℝ) ^ j i ≤ (wAnalyticCoordinates t i : ℝ) ∧
      (wAnalyticCoordinates t i : ℝ) < 2 * (2 : ℝ) ^ j i := by
  obtain ⟨ht, hj, _⟩ := mem_filter.mp ht
  have he : Nat.log 2 (wAnalyticCoordinates t i) = j i := congrFun hj i
  simpa only [wDyadicScale, he] using
    wDyadicScale_bounds (wAnalyticCoordinates_pos hN hQ ht i)

theorem wAnalyticDyadicBlock_frequency {T : Finset (WExtractedTuple × ℤ)}
    {j : Fin 5 → ℕ} {positive : Bool} {t : WExtractedTuple × ℤ}
    (ht : t ∈ wAnalyticDyadicBlock T j positive) :
    (t.2 : ℝ) = (if positive then 1 else -1) * (wAnalyticCoordinates t 0 : ℝ) := by
  have hs := (mem_filter.mp ht).2.2
  simp only [wAnalyticCoordinates, Matrix.cons_val_zero]
  cases positive
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul]
    have hn : t.2 ≤ 0 := by simpa using hs
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonpos (by exact_mod_cast hn), neg_neg]
  · simp only [↓reduceIte, one_mul]
    have hn : 0 < t.2 := by simpa using hs
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hn)]

def wAnalyticUnitCoordinates (j : Fin 5 → ℕ) (t : WExtractedTuple × ℤ) : Fin 5 → ℝ :=
  fun i => (wAnalyticCoordinates t i : ℝ) / (2 : ℝ) ^ j i

theorem sum_wAnalyticDyadicBlocks {A : Type*} [AddCommMonoid A]
    (T : Finset (WExtractedTuple × ℤ)) (F : WExtractedTuple × ℤ → A) :
    ∑ t ∈ T, F t =
      ∑ j ∈ T.image wAnalyticDyadicKey,
        ((∑ t ∈ wAnalyticDyadicBlock T j true, F t) +
          ∑ t ∈ wAnalyticDyadicBlock T j false, F t) := by
  have he := sum_fiberwise_of_maps_to
    (s := T) (t := T.image wAnalyticDyadicKey) (g := wAnalyticDyadicKey)
    (fun t ht => mem_image.mpr ⟨t, ht, rfl⟩) F
  rw [← he]
  apply sum_congr rfl
  intro j _
  have hf : (T.filter (fun t => wAnalyticDyadicKey t = j)).filter
      (fun t => 0 < t.2) = wAnalyticDyadicBlock T j true := by
    ext t
    simp [wAnalyticDyadicBlock, and_assoc]
  have hf' : (T.filter (fun t => wAnalyticDyadicKey t = j)).filter
      (fun t => ¬0 < t.2) = wAnalyticDyadicBlock T j false := by
    ext t
    simp [wAnalyticDyadicBlock, and_assoc]
  rw [← hf, ← hf', sum_filter_add_sum_filter_not]

def wAnalyticCoordinateBound (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ)
    (a : ℤ) (P : WOriginalTuple → Prop) (R S ξ : ℝ) : ℕ :=
  max (wExtractedMaxFrequency H N Q a P R S ξ) (max (Q.sup id) (N.sup id))

theorem wAnalyticCoordinates_le_bound {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    {a : ℤ} {P : WOriginalTuple → Prop} {R S ξ : ℝ} {b : ℕ}
    {K : WExtractedKey} {t : WExtractedTuple × ℤ}
    (ht : t ∈ wExtractedKeyFiber H N Q a P R S ξ b K) (i : Fin 5) :
    wAnalyticCoordinates t i ≤ wAnalyticCoordinateBound H N Q a P R S ξ := by
  have hfreq := (mem_filter.mp (mem_wExtractedKeyFiber_iff.mp ht).1).1
  have hz := (mem_wExtractedFrequencies_iff.mp hfreq).1
  have hv := (wExtractedOriginal_valid hN hQ hz).1
  have hm := mem_wFactorExtractionTuples_iff.mp hz
  obtain ⟨hq, hr⟩ := wExtractedOriginal_reducedModuli hz
  have hq' := (mem_filter.mp hq).1
  have hr' := (mem_filter.mp hr).1
  have hcoord₀ : t.2.natAbs ≤ wExtractedMaxFrequency H N Q a P R S ξ :=
    wExtractedFrequencies_natAbs_le hfreq
  have hcoord₁ : (wGCDTuple (wExtractedOriginal t.1)).k₁ ≤ Q.sup id :=
    (Nat.le_of_dvd (hQ _ hq') hv.k₁_dvd).trans (le_sup (f := id) hq')
  have hcoord₂ : (wGCDTuple (wExtractedOriginal t.1)).n₁ ≤ N.sup id := by
    have hnmem : (wExtractedOriginal t.1).2.1 ∈ N := hm.2.2.2.2.2.2.2.1
    have hd : (wGCDTuple (wExtractedOriginal t.1)).n₁ ∣
        (wExtractedOriginal t.1).2.1 := by
      rw [hv.N₁_eq]
      exact dvd_mul_left _ _
    exact (Nat.le_of_dvd (hN _ hnmem) hd).trans (le_sup (f := id) hnmem)
  have hcoord₃ : t.1.1.2.1 ≤ Q.sup id := by
    apply (Nat.le_of_dvd (hQ _ hr') ?_).trans (le_sup (f := id) hr')
    exact ⟨t.1.1.1.1 * t.1.1.1.2 * t.1.1.2.2, by dsimp [wExtractedOriginal]; ring⟩
  have hcoord₄ : t.1.1.2.2 ≤ Q.sup id := by
    apply (Nat.le_of_dvd (hQ _ hr') ?_).trans (le_sup (f := id) hr')
    exact ⟨t.1.1.1.1 * t.1.1.2.1 * t.1.1.1.2, by dsimp [wExtractedOriginal]; ring⟩
  unfold wAnalyticCoordinateBound
  revert i
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
    wAnalyticCoordinates, Matrix.cons_val_zero, Matrix.cons_val_succ]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem wAnalyticDyadicKey_image_card_le
    (T : Finset (WExtractedTuple × ℤ)) (B : ℕ)
    (hB : ∀ t ∈ T, ∀ i, wAnalyticCoordinates t i ≤ B) :
    (T.image wAnalyticDyadicKey).card ≤ (Nat.log 2 B + 1) ^ 5 := by
  have hsub : T.image wAnalyticDyadicKey ⊆
      Fintype.piFinset (fun _ : Fin 5 => range (Nat.log 2 B + 1)) := by
    intro j hj
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hj
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hB t ht i)))
  have hc := card_le_card hsub
  simpa only [Fintype.card_piFinset, card_range, prod_const, card_univ,
    Fintype.card_fin] using hc

theorem wExtractedKeyFiber_dyadic_card_le {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    (hN : ∀ n ∈ N, 0 < n) (hQ : ∀ q ∈ Q, 0 < q)
    (a : ℤ) (P : WOriginalTuple → Prop) (R S ξ : ℝ) (b : ℕ) (K : WExtractedKey) :
    ((wExtractedKeyFiber H N Q a P R S ξ b K).image wAnalyticDyadicKey).card ≤
      (Nat.log 2 (wAnalyticCoordinateBound H N Q a P R S ξ) + 1) ^ 5 :=
  wAnalyticDyadicKey_image_card_le _ _
    (fun _ ht i => wAnalyticCoordinates_le_bound hN hQ ht i)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryEffectiveAnalytic

noncomputable section

open Classical Finset Filter

open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wExtractedMaxFrequency_le_of_cutoff_le {M Z L : ℝ}
    (hM : 0 < M) (hZ : 0 ≤ Z) (hL : 0 ≤ L)
    (H : ℕ → ℕ → ℕ)
    (hH : ∀ q ∈ Ioc 0 ⌊L⌋₊, ∀ r ∈ Ioc 0 ⌊L⌋₊,
      H q r ≤ wUniformCutoff M Z q r)
    (N : Finset ℕ) (a : ℤ) (P : WOriginalTuple → Prop) (R S ξ : ℝ) :
    wExtractedMaxFrequency H N (Ioc 0 ⌊L⌋₊) a P R S ξ ≤
      ⌈L ^ 2 / M * Z⌉₊ := by
  unfold wExtractedMaxFrequency
  apply Finset.sup_le
  intro z hz
  obtain ⟨hq, hr⟩ := wExtractedOriginal_reducedModuli hz
  exact (hH _ (mem_filter.mp hq).1 _ (mem_filter.mp hr).1).trans
    (wUniformCutoff_le_fullLevel hM hZ hL
      (mem_filter.mp hq).1 (mem_filter.mp hr).1)

theorem wMaskedFactorExtractedTruncated_key_bound_of_cutoff_le
    {M Z L : ℝ} (hM : 0 < M) (hZ : 0 ≤ Z) (hL : 0 ≤ L)
    (H : ℕ → ℕ → ℕ)
    (hH : ∀ q ∈ Ioc 0 ⌊L⌋₊, ∀ r ∈ Ioc 0 ⌊L⌋₊,
      H q r ≤ wUniformCutoff M Z q r)
    (N : Finset ℕ) (β c₁ γ ζ : ℕ → ℝ) (a : ℤ)
    (x η R S ξ : ℝ) (hY : 1 ≤ x ^ η) :
    ∃ b ≤ Nat.log 2 ⌈L ^ 2 / M * Z⌉₊, ∃ y ∈ Set.Icc (1 / 2 : ℝ) 3,
      ∃ K ∈ wExtractedKeyBox (x ^ η),
        |wMaskedFactorExtractedTruncated M H N (Ioc 0 ⌊L⌋₊)
          β c₁ γ ζ a (c2FiveSmallMask x η) R S ξ| ≤
          384 * M * (Nat.log 2 ⌈L ^ 2 / M * Z⌉₊ + 1 : ℕ) * (x ^ η) ^ 7 *
            ‖wExtractedKeyExponential H N (Ioc 0 ⌊L⌋₊)
              β c₁ γ ζ a (c2FiveSmallMask x η) R S ξ b K (M * y)‖ := by
  obtain ⟨b, hb, hw⟩ := wMaskedFactorExtractedTruncated_dyadic_bound
    M H N (Ioc 0 ⌊L⌋₊) β c₁ γ ζ a (c2FiveSmallMask x η) R S ξ
  have hlog := Nat.log_mono_right (b := 2)
    (wExtractedMaxFrequency_le_of_cutoff_le hM hZ hL H hH N a
      (c2FiveSmallMask x η) R S ξ)
  obtain ⟨y, hy, _, hyb⟩ := wExtractedFrequencyBlock_le_max
    hM H N (Ioc 0 ⌊L⌋₊) β c₁ γ ζ a (c2FiveSmallMask x η) R S ξ b
  obtain ⟨K, hK, hKb⟩ := wExtractedBlockExponential_le_keyMax_power
    H N (Ioc 0 ⌊L⌋₊) β c₁ γ ζ a x η R S ξ b (M * y) hY
  refine ⟨b, hb.trans hlog, y, hy, K, hK, hw.trans ?_⟩
  calc
    _ ≤ (Nat.log 2 ⌈L ^ 2 / M * Z⌉₊ + 1 : ℕ) *
        (3 * M * ‖wExtractedBlockExponential H N (Ioc 0 ⌊L⌋₊)
          β c₁ γ ζ a (c2FiveSmallMask x η) R S ξ b (M * y)‖) := by
      apply mul_le_mul _ hyb (norm_nonneg _) (Nat.cast_nonneg _)
      exact_mod_cast Nat.add_le_add_right hlog 1
    _ ≤ (Nat.log 2 ⌈L ^ 2 / M * Z⌉₊ + 1 : ℕ) *
        (3 * M * (128 * (x ^ η) ^ 7 *
          ‖wExtractedKeyExponential H N (Ioc 0 ⌊L⌋₊)
            β c₁ γ ζ a (c2FiveSmallMask x η) R S ξ b K (M * y)‖)) := by
      gcongr
    _ = _ := by ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryReciprocalCorrelation

noncomputable section

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def iv3ReciprocalCircle (q u : ℕ) (A : ℤ) : UnitAddCircle :=
  (((A * wPhaseInverse u q : ℤ) : ℝ) / q : ℝ)

def iv3ReciprocalPhase (D d₁ n n₂ k r s : ℕ) (a : ℤ) : UnitAddCircle :=
  iv3ReciprocalCircle (n * r * s) (D * n₂ * k) (a * (d₁ * n - n₂))

def iv3CorrelationNumerator (d₁ n n₂ n₂' s s' : ℕ) (a h h' : ℤ) : ℤ :=
  a * (h * n₂' * s' * (d₁ * n - n₂) - h' * n₂ * s * (d₁ * n - n₂'))

theorem wReciprocalPhase_eq_iv3 {v : WGCDData} {r s : ℕ}
    (hfactor : v.k₂ = r * s) (a : ℤ) :
    wReciprocalPhase v a =
      iv3ReciprocalPhase v.D' v.d₁ v.n₁ v.n₂ v.k₁ r s a := by
  unfold wReciprocalPhase iv3ReciprocalPhase iv3ReciprocalCircle
  rw [hfactor]
  simp only [Nat.cast_mul, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
  congr 1
  ring_nf

theorem iv3ReciprocalCircle_fourier (q u : ℕ) (A h : ℤ) :
    fourier h (iv3ReciprocalCircle q u A) =
      fourier 1 (iv3ReciprocalCircle q u (h * A)) := by
  unfold iv3ReciprocalCircle
  rw [fourier_real_eq_fourierChar, fourier_real_eq_fourierChar]
  push_cast
  congr 2
  ring

theorem iv3_inverse_transport {m j u v : ℕ}
    (hc : (u * v).Coprime (m * j)) :
    Int.ModEq m (wPhaseInverse u m) (v * wPhaseInverse (u * v) (m * j)) := by
  have hu : u.Coprime m :=
    (hc.of_dvd_left (dvd_mul_right u v)).of_dvd_right (dvd_mul_right m j)
  have hsmall : Int.ModEq m (wPhaseInverse u m * u) 1 := by
    simpa only [mul_comm] using wPhaseInverse_spec hu
  have hlarge := (wPhaseInverse_spec hc).of_dvd
    (show (m : ℤ) ∣ (m * j : ℕ) by exact_mod_cast dvd_mul_right m j)
  apply ((product_modEq_iff_of_coprime hu hsmall).mp ?_).symm
  simpa only [Nat.cast_mul, mul_assoc, mul_comm, mul_left_comm] using hlarge

theorem iv3ReciprocalCircle_common_denominator {m j u v : ℕ}
    (hm : 0 < m) (hj : 0 < j) (hc : (u * v).Coprime (m * j)) (A : ℤ) :
    iv3ReciprocalCircle m u A =
      iv3ReciprocalCircle (m * j) (u * v) (A * v * j) := by
  unfold iv3ReciprocalCircle
  rw [wPhase_circle_eq_of_modEq hm ((iv3_inverse_transport hc).mul_left A)]
  congr 1
  have hj' : (j : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem iv3ReciprocalCircle_sub (q u : ℕ) (A B : ℤ) :
    iv3ReciprocalCircle q u A - iv3ReciprocalCircle q u B =
      iv3ReciprocalCircle q u (A - B) := by
  unfold iv3ReciprocalCircle
  rw [← AddCircle.coe_sub]
  congr 1
  push_cast
  ring

private theorem wu1575_iv3_fourier_sub (x y : UnitAddCircle) :
    fourier 1 (x - y) = fourier 1 x * star (fourier 1 y) := by
  rw [fourier_one, sub_eq_add_neg, AddCircle.toCircle_add, Circle.coe_mul]
  exact congrArg₂ (· * ·) fourier_one.symm
    (by simpa only [one_zsmul, RCLike.star_def] using (fourier_neg' (n := 1) (x := y)))

theorem iv3_reciprocal_correlation
    {D d₁ n n₂ n₂' k r s s' : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hs : 0 < s) (hs' : 0 < s')
    (hc : (D * n₂ * n₂' * k).Coprime (n * r * s * s')) (a h h' : ℤ) :
    fourier h (iv3ReciprocalPhase D d₁ n n₂ k r s a) *
        star (fourier h' (iv3ReciprocalPhase D d₁ n n₂' k r s' a)) =
      fourier 1 (iv3ReciprocalCircle (n * r * s * s') (D * n₂ * n₂' * k)
        (iv3CorrelationNumerator d₁ n n₂ n₂' s s' a h h')) := by
  have hc₁ : ((D * n₂ * k) * n₂').Coprime ((n * r * s) * s') := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hc
  have hc₂ : ((D * n₂' * k) * n₂).Coprime ((n * r * s') * s) := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hc
  unfold iv3ReciprocalPhase
  rw [iv3ReciprocalCircle_fourier _ _ _ h, iv3ReciprocalCircle_fourier _ _ _ h',
    iv3ReciprocalCircle_common_denominator (by positivity) hs' hc₁,
    iv3ReciprocalCircle_common_denominator (by positivity) hs hc₂]
  have hden : n * r * s' * s = n * r * s * s' := by ring
  have hinv₁ : D * n₂ * k * n₂' = D * n₂ * n₂' * k := by ring
  have hinv₂ : D * n₂' * k * n₂ = D * n₂ * n₂' * k := by ring
  rw [hden, hinv₁, hinv₂, ← wu1575_iv3_fourier_sub, iv3ReciprocalCircle_sub]
  congr 2
  unfold iv3CorrelationNumerator
  ring

theorem iv3_wPhaseInverse_zmod {q u : ℕ} (hc : u.Coprime q) :
    (wPhaseInverse u q : ZMod q) = (u : ZMod q)⁻¹ := by
  symm
  apply ZMod.inv_eq_of_mul_eq_one
  have he := (ZMod.intCast_eq_intCast_iff
    ((u : ℤ) * wPhaseInverse u q) 1 q).mpr (wPhaseInverse_spec hc)
  simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_one] using he

theorem iv3ReciprocalCircle_stdAddChar {q u : ℕ} [NeZero q]
    (hc : u.Coprime q) (A : ℤ) :
    fourier 1 (iv3ReciprocalCircle q u A) =
      ZMod.stdAddChar ((A : ZMod q) * (u : ZMod q)⁻¹) := by
  unfold iv3ReciprocalCircle
  rw [← ZMod.toAddCircle_intCast, fourier_one]
  change ZMod.stdAddChar ((A * wPhaseInverse u q : ℤ) : ZMod q) = _
  rw [Int.cast_mul, iv3_wPhaseInverse_zmod hc]

theorem iv3_gcd_inverse_twist {q u : ℕ} (hc : u.Coprime q) (A : ℤ) :
    q.gcd (A * wPhaseInverse u q).natAbs = q.gcd A.natAbs := by
  have hb : IsCoprime (wPhaseInverse u q) (q : ℤ) := by
    refine ⟨u, u.gcdB q, ?_⟩
    have he := Nat.gcd_eq_gcd_ab u q
    rw [hc.gcd_eq_one, Nat.cast_one] at he
    simpa only [wPhaseInverse, mul_comm] using he.symm
  have hi : (wPhaseInverse u q).natAbs.Coprime q := by
    have he := Int.isCoprime_iff_gcd_eq_one.mp hb
    exact he
  rw [Int.natAbs_mul]
  exact hi.gcd_mul_right_cancel_right _

theorem iv3ReciprocalCircle_eq_reciprocalPhase {q B k : ℕ} [NeZero q]
    (hB : B.Coprime q) (hk : k.Coprime q) (A : ℤ) :
    fourier 1 (iv3ReciprocalCircle q (B * k) A) =
      reciprocalPhase q (A * wPhaseInverse B q) (k : ZMod q) := by
  have hunit : IsUnit (k : ZMod q) := by
    exact ⟨⟨k, (k : ZMod q)⁻¹, ZMod.coe_mul_inv_eq_one k hk,
      by simpa only [mul_comm] using ZMod.coe_mul_inv_eq_one k hk⟩, rfl⟩
  rw [iv3ReciprocalCircle_stdAddChar (hB.mul_left hk),
    reciprocalPhase, ite_eq_left hunit, Int.cast_mul, iv3_wPhaseInverse_zmod hB]
  have hi : ((B * k : ℕ) : ZMod q)⁻¹ =
      (B : ZMod q)⁻¹ * (k : ZMod q)⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    push_cast
    calc
      (B : ZMod q) * k * ((B : ZMod q)⁻¹ * (k : ZMod q)⁻¹) =
          ((B : ZMod q) * (B : ZMod q)⁻¹) *
            ((k : ZMod q) * (k : ZMod q)⁻¹) := by ring
      _ = 1 := by rw [ZMod.coe_mul_inv_eq_one B hB, ZMod.coe_mul_inv_eq_one k hk,
        one_mul]
  rw [hi, mul_assoc]

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryAnalyticBox

open LiLiuPrereqFouvry


noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry



theorem normalizedWeight_eq_fourierChar (A B : ℝ) (v : Fin 5 → ℝ) :
    SlowFactor.normalizedWeight A B v =
      (((v 1 * v 3 * v 4)⁻¹ : ℝ) : ℂ) *
        (Real.fourierChar (A * v 0 / (v 1 * v 3 * v 4) +
          B * v 0 / (v 1 * v 2 * v 3 * v 4)) : ℂ) := by
  unfold SlowFactor.normalizedWeight
  rw [Real.fourierChar_apply]
  congr 2
  push_cast
  ring

def wBlockAmplitude (K : WExtractedKey) (j : Fin 5 → ℕ) : ℝ :=
  ((K.D : ℝ) * (2 : ℝ) ^ j 1 * (2 : ℝ) ^ j 3 * (2 : ℝ) ^ j 4)⁻¹

def wBlockPhaseA (K : WExtractedKey) (j : Fin 5 → ℕ) (positive : Bool) (u : ℝ) : ℝ :=
  -(if positive then 1 else -1) * (2 : ℝ) ^ j 0 * u /
    ((K.D : ℝ) * (2 : ℝ) ^ j 1 * (2 : ℝ) ^ j 3 * (2 : ℝ) ^ j 4)

def wBlockPhaseB (K : WExtractedKey) (j : Fin 5 → ℕ) (positive : Bool) (a : ℤ) : ℝ :=
  (if positive then 1 else -1) * (2 : ℝ) ^ j 0 * (a : ℝ) /
    ((2 : ℝ) ^ j 2 * (2 : ℝ) ^ j 1 * (2 : ℝ) ^ j 3 * (2 : ℝ) ^ j 4 * K.D')

theorem wAnalyticWeight_eq_normalized_block
    {U : Finset (WExtractedTuple × ℤ)} {j : Fin 5 → ℕ} {positive : Bool}
    {t : WExtractedTuple × ℤ} (ht : t ∈ wAnalyticDyadicBlock U j positive)
    (K : WExtractedKey) (a : ℤ) (u : ℝ) :
    let v := wGCDTuple (wExtractedOriginal t.1)
    wAnalyticWeight K.D K.D' a u t.2 v.k₁ v.n₁ t.1.1.2.1 t.1.1.2.2 =
      (wBlockAmplitude K j : ℂ) *
        SlowFactor.normalizedWeight (wBlockPhaseA K j positive u)
          (wBlockPhaseB K j positive a) (wAnalyticUnitCoordinates j t) := by
  have hc (i : Fin 5) :
      (2 : ℝ) ^ j i * wAnalyticUnitCoordinates j t i = (wAnalyticCoordinates t i : ℝ) := by
    unfold wAnalyticUnitCoordinates
    field_simp
  have hf : ((if positive then 1 else -1) * (2 : ℝ) ^ j 0) *
      wAnalyticUnitCoordinates j t 0 = (t.2 : ℝ) := by
    rw [mul_assoc, hc, wAnalyticDyadicBlock_frequency ht]
  have he := wAnalyticWeight_normalize K.D K.D' a u
    ((if positive then 1 else -1) * (2 : ℝ) ^ j 0)
    ((2 : ℝ) ^ j 1) ((2 : ℝ) ^ j 2) ((2 : ℝ) ^ j 3) ((2 : ℝ) ^ j 4)
    (wAnalyticUnitCoordinates j t)
  rw [hf, hc 1, hc 2, hc 3, hc 4] at he
  change wAnalyticWeight K.D K.D' a u t.2
    (wGCDTuple (wExtractedOriginal t.1)).k₁ (wGCDTuple (wExtractedOriginal t.1)).n₁
    t.1.1.2.1 t.1.1.2.2 = _ at he
  rw [normalizedWeight_eq_fourierChar]
  dsimp only
  rw [he]
  simp only [wBlockAmplitude, wBlockPhaseA, wBlockPhaseB, neg_mul, mul_assoc,
    Complex.ofReal_inv, Complex.ofReal_mul]

theorem wBlockPhase_abs (K : WExtractedKey) (j : Fin 5 → ℕ) (positive : Bool)
    (hD : 0 < K.D) (hD' : 0 < K.D') (u : ℝ) (a : ℤ) :
    |wBlockPhaseA K j positive u| + |wBlockPhaseB K j positive a| =
      (2 : ℝ) ^ j 0 *
        (|u| / ((K.D : ℝ) * (2 : ℝ) ^ j 1 * (2 : ℝ) ^ j 3 * (2 : ℝ) ^ j 4) +
          |(a : ℝ)| /
            ((2 : ℝ) ^ j 2 * (2 : ℝ) ^ j 1 * (2 : ℝ) ^ j 3 * (2 : ℝ) ^ j 4 * K.D')) := by
  have hDr : (0 : ℝ) < K.D := by exact_mod_cast hD
  have hD'r : (0 : ℝ) < K.D' := by exact_mod_cast hD'
  cases positive <;>
    simp only [wBlockPhaseA, wBlockPhaseB, Bool.false_eq_true, ↓reduceIte,
      neg_neg, one_mul, neg_mul, abs_neg, abs_mul, abs_div,
      abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _),
      abs_of_pos hDr, abs_of_pos hD'r] <;> ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKPhase

noncomputable section

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wAnalytic_phase_budget_kscale
    {v : WGCDData} {q r N₁ N₂ : ℕ} (hv : v.Valid q r N₁ N₂)
    {Cscale M T x u : ℝ} (hC : 1 ≤ Cscale) (hM : 0 ≤ M) (hT : 0 < T)
    (hNT : T ≤ (N₁ : ℝ)) (hx : x = 4 * M * T) {a : ℤ}
    (ha : |(a : ℝ)| ≤ Cscale*x) (hu : |u| ≤ 3 * M) (h : ℤ) :
    |(h : ℝ)| * (|u| / (v.D * v.k₁ * v.k₂ : ℕ) +
      |(a : ℝ)| / (v.n₁ * v.k₁ * v.k₂ * v.D' : ℕ)) ≤
        (3+4*Cscale) * M * |(h : ℝ)| / (q.lcm r : ℝ) := by
  have hN₁ : (0 : ℝ) < N₁ := hT.trans_le hNT
  have hl : (0 : ℝ) < q.lcm r := by
    rw [hv.lcm_eq]
    exact_mod_cast Nat.mul_pos (Nat.mul_pos hv.D_pos hv.k₁_pos) hv.k₂_pos
  have ha' : |(a : ℝ)| ≤ 4 * Cscale * M * (N₁ : ℝ) :=
    by
    calc
      _ ≤ Cscale*x := ha
      _ = 4*Cscale*M*T := by rw [hx]; ring
      _ ≤ 4*Cscale*M*(N₁ : ℝ) := mul_le_mul_of_nonneg_left hNT (by positivity)
  rw [hv.slow_denominator, ← hv.lcm_eq, Nat.cast_mul]
  have hb : |(a : ℝ)| / ((N₁ : ℝ) * (q.lcm r : ℝ)) ≤
      4 * Cscale * M / (q.lcm r : ℝ) := by
    apply (div_le_div_iff₀ (mul_pos hN₁ hl) hl).mpr
    nlinarith [mul_le_mul_of_nonneg_right ha' hl.le]
  have hb' := add_le_add (div_le_div_of_nonneg_right hu hl.le) hb
  calc
    _ ≤ |(h : ℝ)| * (3 * M / (q.lcm r : ℝ) + 4 * Cscale * M / (q.lcm r : ℝ)) :=
      mul_le_mul_of_nonneg_left hb' (abs_nonneg _)
    _ = _ := by ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end
