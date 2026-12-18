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
private theorem bee_pi_independent :
    LinearIndependent ℚ ![(Real.pi : ℂ) * I,
      (Real.pi : ℂ) * (Real.log Real.pi : ℂ), (Real.log Real.pi : ℂ)] := by
  let z : Fin 2 → ℂ := ![(Real.pi : ℂ) * (Real.log Real.pi : ℂ), (Real.log Real.pi : ℂ)]
  have hn : (Real.log Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one Real.pi_pos irrational_pi.ne_one)
  rw [linearIndependent_finSucc]
  constructor
  · change LinearIndependent ℚ z
    rw [linearIndependent_fin2]
    refine ⟨hn, ?_⟩
    intro a ha
    change a • (Real.log Real.pi : ℂ) = (Real.pi : ℂ) * (Real.log Real.pi : ℂ) at ha
    rw [Rat.smul_def] at ha
    have e := mul_right_cancel₀ hn ha
    exact irrational_pi ⟨a, by simpa using congrArg Complex.re e⟩
  · have hreal : ∀ w ∈ Submodule.span ℚ (Set.range z), w.im = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨i, rfl⟩ := hw
        fin_cases i <;> simp [z]
      | zero => rfl
      | add x y _ _ hx hy => simp [hx, hy]
      | smul a x _ hx => simp [Rat.smul_def, hx]
    change (Real.pi : ℂ) * I ∉ Submodule.span ℚ (Set.range z)
    intro hm
    exact Real.pi_ne_zero (by simpa using hreal _ hm)

open Complex in
private theorem bee_pi_pi_from_schanuel
    (schanuel : (by
  classical
  exact
    ∀ (n : ℕ) (z : Fin n → ℂ) (hz : LinearIndependent ℚ z), (n : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
          (Set.range z ∪ Set.range (Complex.exp ∘ z))))) : (by
  classical
  exact
    Irrational (Real.pi ^ Real.pi)) := by
  rintro ⟨r, hr⟩
  let u : Fin 3 → ℂ := ![I, (Real.pi : ℂ), (Real.log Real.pi : ℂ)]
  let A := Algebra.adjoin ℚ (Set.range u)
  have hi : I ∈ A := Algebra.subset_adjoin ⟨0, rfl⟩
  have hp : (Real.pi : ℂ) ∈ A := Algebra.subset_adjoin ⟨1, rfl⟩
  have hl : (Real.log Real.pi : ℂ) ∈ A := Algebra.subset_adjoin ⟨2, rfl⟩
  have hd := schanuel _ _ bee_pi_independent
  have hai : AlgebraicIndependent ℚ u := by
    refine bee_generators u _ ?_ hd
    rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · fin_cases j
      · exact A.mul_mem hp hi
      · exact A.mul_mem hp hl
      · exact hl
    · fin_cases j
      · change exp ((Real.pi : ℂ) * I) ∈ A
        rw [exp_pi_mul_I]
        exact A.neg_mem A.one_mem
      · change exp ((Real.pi : ℂ) * (Real.log Real.pi : ℂ)) ∈ A
        rw [mul_comm, ← ofReal_mul, ← ofReal_exp, ← Real.rpow_def_of_pos Real.pi_pos,
          ← hr, ofReal_ratCast]
        simpa using A.algebraMap_mem r
      · change exp (Real.log Real.pi : ℂ) ∈ A
        rw [← ofReal_exp, Real.exp_log Real.pi_pos]
        exact hp
  exact hai.transcendental 0 (Complex.isIntegral_I ℚ).isAlgebraic

theorem Conjectures.MathEncyclopedia.IrrationalPiPowerPi : (by
  classical
  exact
    Irrational (Real.pi ^ Real.pi)) := by
  exact bee_pi_pi_from_schanuel Conjectures.Goldbach.OaiDec12B19Schanuel
