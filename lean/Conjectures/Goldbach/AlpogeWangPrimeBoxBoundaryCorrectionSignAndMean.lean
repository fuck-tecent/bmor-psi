import Mathlib

open MeasureTheory

open Classical in
private lemma tagWeight_ge_one {α β : Type} (A : Set α) (B : Set β) (x : α × β)
    (h : x.1 ∈ A ∨ x.2 ∈ B) :
    (1 : ℝ) ≤ (if x.1 ∈ A then 1 else 0) + (if x.2 ∈ B then 1 else 0) := by
  classical
  rcases h with hA | hB
  · rw [ite_eq_left hA]
    by_cases hB' : x.2 ∈ B
    · rw [ite_eq_left hB']
      norm_num
    · rw [ite_eq_right hB']
      norm_num
  · rw [ite_eq_left hB]
    by_cases hA' : x.1 ∈ A
    · rw [ite_eq_left hA']
      norm_num
    · rw [ite_eq_right hA']
      norm_num

open Classical in
private lemma tagWeight_nonneg {α β : Type} (A : Set α) (B : Set β) (x : α × β) :
    (0 : ℝ) ≤ (if x.1 ∈ A then 1 else 0) + (if x.2 ∈ B then 1 else 0) := by
  classical
  have h1 : (0 : ℝ) ≤ if x.1 ∈ A then 1 else 0 := by
    split_ifs <;> norm_num
  have h2 : (0 : ℝ) ≤ if x.2 ∈ B then 1 else 0 := by
    split_ifs <;> norm_num
  exact add_nonneg h1 h2

open Classical in
private lemma tagWeight_le_two {α β : Type} (A : Set α) (B : Set β) (x : α × β) :
    (if x.1 ∈ A then (1 : ℝ) else 0) + (if x.2 ∈ B then 1 else 0) ≤ 2 := by
  classical
  have h1 : (if x.1 ∈ A then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  have h2 : (if x.2 ∈ B then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  linarith

theorem Conjectures.Goldbach.AlpogeWangPrimeBoxBoundaryCorrectionSignAndMean : (by
  classical
  exact
    ∀ (α β : Type) [MeasurableSpace α] [MeasurableSpace β]
        (μ : MeasureTheory.Measure α) (ν : MeasureTheory.Measure β)
        [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
        (A : Set α) (B : Set β) (E : Set (α × β)) (P Q : α × β → ℝ) (M C : ℝ),
      MeasurableSet A → MeasurableSet B → Measurable P → Measurable Q →
      0 ≤ M → M ≤ C →
      (∀ x, |P x| ≤ M ∧ |Q x| ≤ M) →
      (∀ x, x.1 ∉ A → x.2 ∉ B → Q x = P x) →
      (∀ x, x ∉ E → P x ≤ 0) →
      let H := fun x : α × β => Q x-C*((if x.1 ∈ A then 1 else 0)+(if x.2 ∈ B then 1 else 0))
      let loss := (2*M+C)*((μ A).toReal+(ν B).toReal)
      (∀ x, x ∉ E → H x ≤ 0) ∧
      (∫ x, P x ∂(μ.prod ν)) - (∫ x, H x ∂(μ.prod ν)) ≤ loss ∧
      (loss < (∫ x, P x ∂(μ.prod ν)) → 0 < (∫ x, H x ∂(μ.prod ν)))) := by
  classical
  intro α β _ _ μ ν _ _ A B E P Q M C hA hB hP hQ hM hMC hbd hagree hneg
  dsimp only
  set w : α × β → ℝ :=
    fun x => (if x.1 ∈ A then (1 : ℝ) else 0) + (if x.2 ∈ B then 1 else 0)
  set Hfun : α × β → ℝ := fun x => Q x - C * w x
  have hC0 : 0 ≤ C := le_trans hM hMC
  have hsign :
      ∀ x, x ∉ E →
        Q x - C * ((if x.1 ∈ A then 1 else 0) + (if x.2 ∈ B then 1 else 0)) ≤ 0 := by
    intro x hx
    have hPle : P x ≤ 0 := hneg x hx
    have hQle : Q x ≤ M := (abs_le.mp (hbd x).2).2
    by_cases hA' : x.1 ∈ A
    · have hw : (1 : ℝ) ≤
          (if x.1 ∈ A then 1 else 0) + (if x.2 ∈ B then 1 else 0) :=
        tagWeight_ge_one A B x (Or.inl hA')
      have hmul :
          C ≤ C * ((if x.1 ∈ A then 1 else 0) + (if x.2 ∈ B then 1 else 0)) := by
        have := mul_le_mul_of_nonneg_left hw hC0
        simpa using this
      linarith
    · by_cases hB' : x.2 ∈ B
      · have hw : (1 : ℝ) ≤
            (if x.1 ∈ A then 1 else 0) + (if x.2 ∈ B then 1 else 0) :=
          tagWeight_ge_one A B x (Or.inr hB')
        have hmul :
            C ≤ C * ((if x.1 ∈ A then 1 else 0) + (if x.2 ∈ B then 1 else 0)) := by
          have := mul_le_mul_of_nonneg_left hw hC0
          simpa using this
        linarith
      · have hQeq : Q x = P x := hagree x hA' hB'
        simp [hQeq, ite_eq_right hA', ite_eq_right hB', hPle]
  have hwmeas : Measurable w := by
    have hIA : Measurable fun x : α × β => if x.1 ∈ A then (1 : ℝ) else 0 :=
      Measurable.ite (hA.preimage measurable_fst) measurable_const measurable_const
    have hIB : Measurable fun x : α × β => if x.2 ∈ B then (1 : ℝ) else 0 :=
      Measurable.ite (hB.preimage measurable_snd) measurable_const measurable_const
    exact hIA.add hIB
  have hHmeas : Measurable Hfun := hQ.sub (measurable_const.mul hwmeas)
  have hPint : Integrable P (μ.prod ν) := by
    refine Integrable.of_bound hP.aestronglyMeasurable M ?_
    exact ae_of_all _ fun x => by
      simpa [Real.norm_eq_abs] using (hbd x).1
  have hHint : Integrable Hfun (μ.prod ν) := by
    refine Integrable.of_bound hHmeas.aestronglyMeasurable (M + C * 2) ?_
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs]
    have hQabs : |Q x| ≤ M := (hbd x).2
    have hw0 : 0 ≤ w x := tagWeight_nonneg A B x
    have hw2 : w x ≤ 2 := tagWeight_le_two A B x
    have habs : |Hfun x| ≤ |Q x| + |C * w x| := abs_sub _ _
    have hCw : |C * w x| = C * w x := abs_of_nonneg (mul_nonneg hC0 hw0)
    have hmul : C * w x ≤ C * 2 := mul_le_mul_of_nonneg_left hw2 hC0
    linarith
  have hfAmeas : Measurable fun x : α × β => if x.1 ∈ A then (1 : ℝ) else 0 :=
    Measurable.ite (hA.preimage measurable_fst) measurable_const measurable_const
  have hfBmeas : Measurable fun x : α × β => if x.2 ∈ B then (1 : ℝ) else 0 :=
    Measurable.ite (hB.preimage measurable_snd) measurable_const measurable_const
  have hfAint : Integrable (fun x : α × β => if x.1 ∈ A then (1 : ℝ) else 0) (μ.prod ν) := by
    refine Integrable.of_bound hfAmeas.aestronglyMeasurable 1 ?_
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hfBint : Integrable (fun x : α × β => if x.2 ∈ B then (1 : ℝ) else 0) (μ.prod ν) := by
    refine Integrable.of_bound hfBmeas.aestronglyMeasurable 1 ?_
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hwint : Integrable w (μ.prod ν) := hfAint.add hfBint
  have hdiff :
      ∀ x, P x - Hfun x ≤ (2 * M + C) * w x := by
    intro x
    by_cases htag : x.1 ∈ A ∨ x.2 ∈ B
    · have hw1 : (1 : ℝ) ≤ w x := tagWeight_ge_one A B x htag
      have hPle : P x ≤ M := (abs_le.mp (hbd x).1).2
      have hQge : -M ≤ Q x := (abs_le.mp (hbd x).2).1
      have hPQ : P x - Q x ≤ 2 * M := by linarith
      have h2M : 0 ≤ 2 * M := mul_nonneg (by norm_num) hM
      have hscale : 2 * M ≤ 2 * M * w x := by
        have := mul_le_mul_of_nonneg_left hw1 h2M
        simpa using this
      have hident : P x - Hfun x = P x - Q x + C * w x := by
        simp [Hfun]
        ring
      have hsum : P x - Q x + C * w x ≤ 2 * M * w x + C * w x := by
        exact add_le_add (hPQ.trans hscale) le_rfl
      have hfactor : 2 * M * w x + C * w x = (2 * M + C) * w x := by ring
      linarith
    · have hnot : ¬ (x.1 ∈ A ∨ x.2 ∈ B) := htag
      have hA' : x.1 ∉ A := fun h => hnot (Or.inl h)
      have hB' : x.2 ∉ B := fun h => hnot (Or.inr h)
      have hQeq : Q x = P x := hagree x hA' hB'
      simp [Hfun, w, hQeq, ite_eq_right hA', ite_eq_right hB']
  have hmean :
      (∫ x, P x ∂(μ.prod ν)) -
          (∫ x, Q x - C * ((if x.1 ∈ A then 1 else 0) + (if x.2 ∈ B then 1 else 0))
            ∂(μ.prod ν)) ≤
        (2 * M + C) * ((μ A).toReal + (ν B).toReal) := by
    have hHsame :
        (fun x : α × β =>
          Q x - C * ((if x.1 ∈ A then 1 else 0) + (if x.2 ∈ B then 1 else 0))) = Hfun := by
      funext x
      simp [Hfun, w]
    rw [hHsame]
    have hsubeq :
        (∫ x, P x ∂(μ.prod ν)) - ∫ x, Hfun x ∂(μ.prod ν) =
          ∫ x, P x - Hfun x ∂(μ.prod ν) :=
      (integral_sub hPint hHint).symm
    rw [hsubeq]
    have hmaj :
        ∫ x, P x - Hfun x ∂(μ.prod ν) ≤
          ∫ x, (2 * M + C) * w x ∂(μ.prod ν) :=
      integral_mono (hPint.sub hHint) (hwint.const_mul (2 * M + C)) hdiff
    have hconst :
        ∫ x, (2 * M + C) * w x ∂(μ.prod ν) =
          (2 * M + C) * ∫ x, w x ∂(μ.prod ν) :=
      integral_const_mul (2 * M + C) w
    have hwsum :
        ∫ x, w x ∂(μ.prod ν) =
          (∫ x, (if x.1 ∈ A then (1 : ℝ) else 0) ∂(μ.prod ν)) +
            ∫ x, (if x.2 ∈ B then (1 : ℝ) else 0) ∂(μ.prod ν) :=
      integral_add hfAint hfBint
    have hIA :
        (∫ x : α × β, (if x.1 ∈ A then (1 : ℝ) else 0) ∂(μ.prod ν)) = (μ A).toReal := by
      have hfun :
          (fun x : α × β => if x.1 ∈ A then (1 : ℝ) else 0) =
            Set.indicator (Prod.fst ⁻¹' A) (fun _ => (1 : ℝ)) := by
        funext x
        by_cases hx : x.1 ∈ A
        · simp [Set.indicator, Set.mem_preimage, hx]
        · simp [Set.indicator, Set.mem_preimage, hx]
      rw [hfun, integral_indicator_const (1 : ℝ) (hA.preimage measurable_fst)]
      rw [smul_eq_mul, mul_one, Measure.real]
      congr 1
      rw [← Measure.fst_apply (ρ := μ.prod ν) hA, Measure.fst_prod]
    have hIB :
        (∫ x : α × β, (if x.2 ∈ B then (1 : ℝ) else 0) ∂(μ.prod ν)) = (ν B).toReal := by
      have hfun :
          (fun x : α × β => if x.2 ∈ B then (1 : ℝ) else 0) =
            Set.indicator (Prod.snd ⁻¹' B) (fun _ => (1 : ℝ)) := by
        funext x
        by_cases hx : x.2 ∈ B
        · simp [Set.indicator, Set.mem_preimage, hx]
        · simp [Set.indicator, Set.mem_preimage, hx]
      rw [hfun, integral_indicator_const (1 : ℝ) (hB.preimage measurable_snd)]
      rw [smul_eq_mul, mul_one, Measure.real]
      congr 1
      rw [← Measure.snd_apply (ρ := μ.prod ν) hB, Measure.snd_prod]
    have hcoeff : 0 ≤ 2 * M + C := by linarith
    calc
      ∫ x, P x - Hfun x ∂(μ.prod ν)
          ≤ ∫ x, (2 * M + C) * w x ∂(μ.prod ν) := hmaj
      _ = (2 * M + C) * ∫ x, w x ∂(μ.prod ν) := hconst
      _ = (2 * M + C) *
            ((∫ x, (if x.1 ∈ A then (1 : ℝ) else 0) ∂(μ.prod ν)) +
              ∫ x, (if x.2 ∈ B then (1 : ℝ) else 0) ∂(μ.prod ν)) := by
            rw [hwsum]
      _ = (2 * M + C) * ((μ A).toReal + (ν B).toReal) := by
            rw [hIA, hIB]
  refine ⟨hsign, hmean, ?_⟩
  intro hlt
  linarith
