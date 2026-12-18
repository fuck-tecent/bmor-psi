import Mathlib
import Conjectures.Goldbach.OaiDec12B19Schanuel

-- Project theorem submitted by Aeterrno-Amora (7a03c78a1244b2c4a23bedeb6b1f28a1b44e9165).
-- Port of OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).

/- Passing from an algebra to its fraction field does not change transcendence
   degree. This step uses the approach of the project's port of OpenAI/math,
   OaiDec12B19Schanuel.Part032Specialization, trdeg_fractions and trdeg_adjoin_field
   (Apache-2.0, upstream 0a7d702ba75db81ba09de7600adeefcd637588c1). -/
set_option synthInstance.maxHeartbeats 100000 in
open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem bee_trdeg_adjoin (s : Set ℂ) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ s) =
    Algebra.trdeg ℚ (Algebra.adjoin ℚ s) := by
  let A := Algebra.adjoin ℚ s
  let L := IntermediateField.adjoin ℚ s
  have : Algebra.IsAlgebraic A L :=
    IsLocalization.isAlgebraic L (nonZeroDivisors A)
  have : FaithfulSMul ℚ A :=
    (faithfulSMul_iff_algebraMap_injective ℚ A).mpr (algebraMap ℚ A).injective
  have : FaithfulSMul A L :=
    (faithfulSMul_iff_algebraMap_injective A L).mpr (IsFractionRing.injective A L)
  exact (trdeg_add_eq ℚ A (A := L)).symm.trans (by rw [trdeg_eq_zero (R := A), add_zero])

/- If every member of a set of transcendence degree at least n is polynomial
   in n given generators, those generators are algebraically independent. -/
set_option synthInstance.maxHeartbeats 100000 in
private theorem bee_generators {n : ℕ} (u : Fin n → ℂ) (s : Set ℂ)
    (hs : s ⊆ Algebra.adjoin ℚ (Set.range u))
    (hd : (n : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ s)) :
    AlgebraicIndependent ℚ u := by
  rw [bee_trdeg_adjoin] at hd
  let A := Algebra.adjoin ℚ (Set.range u)
  let v : Fin n → A := fun i => ⟨u i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  have htop : Algebra.adjoin ℚ (Set.range v) = ⊤ := by
    have he : Set.range v = ((↑) : A → ℂ) ⁻¹' Set.range u := by
      ext a
      exact ⟨fun ⟨i, hi⟩ => ⟨i, congrArg Subtype.val hi⟩,
        fun ⟨i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩
    rw [he]
    exact Algebra.adjoin_adjoin_coe_preimage
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range v)) A := by
    constructor
    intro a
    have ha : a ∈ Algebra.adjoin ℚ (Set.range v) := by rw [htop]; exact Algebra.mem_top
    exact isAlgebraic_algebraMap (A := A) (⟨a, ha⟩ : Algebra.adjoin ℚ (Set.range v))
  have hle : Cardinal.mk (Fin n) ≤ Algebra.trdeg ℚ A := by
    rw [Cardinal.mk_fin]
    exact hd.trans (trdeg_le_of_injective (Subalgebra.inclusion (Algebra.adjoin_le hs))
      (Subalgebra.inclusion_injective _))
  have : FaithfulSMul ℚ A :=
    (faithfulSMul_iff_algebraMap_injective ℚ A).mpr (algebraMap ℚ A).injective
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ v hle
  exact hb.1.map' (f := A.val) Subtype.val_injective

open Complex in
private theorem bee_dimension_obstruction {n : ℕ} (u : Fin n → ℂ) (i : Fin n)
    (hu : u i = I) (z : Fin n → ℂ)
    (hd : (n : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))))
    (hs : ∀ j, z j ∈ IntermediateField.adjoin ℚ (Set.range u))
    (he : ∀ j, exp (z j) ∈ IntermediateField.adjoin ℚ (Set.range u)) : False := by
  have hsub : IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (exp ∘ z)) ≤
      IntermediateField.adjoin ℚ (Set.range u) := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact hs j
    · exact he j
  have ht := hd.trans (trdeg_le_of_injective (IntermediateField.inclusion hsub)
    (IntermediateField.inclusion_injective hsub))
  have hai := bee_generators u (Set.range u) Algebra.subset_adjoin ht
  have hi := hai.transcendental i
  rw [hu] at hi
  exact hi (Complex.isIntegral_I ℚ).isAlgebraic

private theorem bee_span_mem {n : ℕ} (A : IntermediateField ℚ ℂ) (v : Fin n → ℂ)
    (h : ∀ i, v i ∈ A) {w : ℂ} (hw : w ∈ Submodule.span ℚ (Set.range v)) : w ∈ A := by
  have hs : Submodule.span ℚ (Set.range v) ≤ A.toSubalgebra.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact h i
  exact hs hw

open Complex in
private theorem bee_pi_e_from_schanuel
    (schanuel : (by
  classical
  exact
    ∀ (n : ℕ) (z : Fin n → ℂ) (hz : LinearIndependent ℚ z), (n : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
          (Set.range z ∪ Set.range (Complex.exp ∘ z))))) : (by
  classical
  exact
    Irrational (Real.pi ^ Real.exp 1)) := by
  let P : ℂ := Real.pi
  let L : ℂ := Real.log Real.pi
  let E : ℂ := Real.exp 1
  have hI : exp (P * I) = -1 := exp_pi_mul_I
  have hL : exp L = P := by
    rw [show L = (Real.log Real.pi : ℂ) from rfl, ← ofReal_exp, Real.exp_log Real.pi_pos]
  have hE : exp 1 = E := by simp [E]
  have hLn : L ≠ 0 :=
    ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one Real.pi_pos irrational_pi.ne_one)
  -- An imaginary period and the nonzero real logarithm are independent.
  have h2 : LinearIndependent ℚ ![P * I, L] := by
    rw [linearIndependent_fin2]
    refine ⟨hLn, ?_⟩
    intro a ha
    change a • L = P * I at ha
    rw [Rat.smul_def] at ha
    exact Real.pi_ne_zero (by simpa [P, L] using (congrArg Complex.im ha).symm)
  -- If L were spanned by 1 and the period then both arguments of h2
  -- and both exponentials would lie in the field generated by I and P.
  have h3 : LinearIndependent ℚ ![L, (1 : ℂ), P * I] := by
    rw [linearIndependent_finSucc]
    constructor
    · change LinearIndependent ℚ ![(1 : ℂ), P * I]
      rw [linearIndependent_fin2]
      refine ⟨mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero, ?_⟩
      intro a ha
      change a • (P * I) = 1 at ha
      rw [Rat.smul_def] at ha
      simpa [P] using congrArg Complex.re ha
    · change L ∉ Submodule.span ℚ (Set.range ![(1 : ℂ), P * I])
      intro hmem
      let u : Fin 2 → ℂ := ![I, P]
      let A := IntermediateField.adjoin ℚ (Set.range u)
      have hi : I ∈ A := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
      have hp : P ∈ A := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
      have hl : L ∈ A := bee_span_mem A _ (by
        intro j
        fin_cases j
        · exact A.one_mem
        · exact A.mul_mem hp hi) hmem
      refine bee_dimension_obstruction u 0 rfl _ (schanuel _ _ h2) ?_ ?_
      · intro j
        fin_cases j
        · exact A.mul_mem hp hi
        · exact hl
      · intro j
        fin_cases j
        · change exp (P * I) ∈ A
          rw [hI]
          exact A.neg_mem A.one_mem
        · change exp L ∈ A
          rw [hL]
          exact hp
  -- A linear expression for L*E would recover E by division by L.
  have h4 : LinearIndependent ℚ ![L * E, L, (1 : ℂ), P * I] := by
    rw [linearIndependent_finSucc]
    refine ⟨h3, ?_⟩
    change L * E ∉ Submodule.span ℚ (Set.range ![L, (1 : ℂ), P * I])
    intro hmem
    let u : Fin 3 → ℂ := ![I, P, L]
    let A := IntermediateField.adjoin ℚ (Set.range u)
    have hi : I ∈ A := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
    have hp : P ∈ A := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
    have hl : L ∈ A := IntermediateField.subset_adjoin ℚ _ ⟨2, rfl⟩
    have hs : ∀ j, (![L, (1 : ℂ), P * I] : Fin 3 → ℂ) j ∈ A := by
      intro j
      fin_cases j
      · exact hl
      · exact A.one_mem
      · exact A.mul_mem hp hi
    have he : E ∈ A := by
      have hm := A.div_mem (bee_span_mem A _ hs hmem) hl
      rwa [mul_comm L E, mul_div_cancel_right₀ _ hLn] at hm
    refine bee_dimension_obstruction u 0 rfl _ (schanuel _ _ h3) hs ?_
    intro j
    fin_cases j
    · change exp L ∈ A
      rw [hL]
      exact hp
    · change exp 1 ∈ A
      rw [hE]
      exact he
    · change exp (P * I) ∈ A
      rw [hI]
      exact A.neg_mem A.one_mem
  -- Rationality of pi^e would put all four exponentials in the same field.
  rintro ⟨r, hr⟩
  let u : Fin 4 → ℂ := ![I, P, L, E]
  let A := IntermediateField.adjoin ℚ (Set.range u)
  have hi : I ∈ A := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hp : P ∈ A := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
  have hl : L ∈ A := IntermediateField.subset_adjoin ℚ _ ⟨2, rfl⟩
  have he : E ∈ A := IntermediateField.subset_adjoin ℚ _ ⟨3, rfl⟩
  refine bee_dimension_obstruction u 0 rfl _ (schanuel _ _ h4) ?_ ?_
  · intro j
    fin_cases j
    · exact A.mul_mem hl he
    · exact hl
    · exact A.one_mem
    · exact A.mul_mem hp hi
  · intro j
    fin_cases j
    · change exp ((Real.log Real.pi : ℂ) * (Real.exp 1 : ℂ)) ∈ A
      rw [← ofReal_mul, ← ofReal_exp, ← Real.rpow_def_of_pos Real.pi_pos,
        ← hr, ofReal_ratCast]
      simpa using A.toSubalgebra.algebraMap_mem r
    · change exp L ∈ A
      rw [hL]
      exact hp
    · change exp 1 ∈ A
      rw [hE]
      exact he
    · change exp (P * I) ∈ A
      rw [hI]
      exact A.neg_mem A.one_mem

theorem Conjectures.MathEncyclopedia.IrrationalPiPowerE : (by
  classical
  exact
    Irrational (Real.pi ^ Real.exp 1)) := by
  exact bee_pi_e_from_schanuel Conjectures.Goldbach.OaiDec12B19Schanuel
