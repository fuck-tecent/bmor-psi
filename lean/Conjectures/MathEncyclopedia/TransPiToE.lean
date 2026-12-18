import Mathlib
import Conjectures.Goldbach.OaiDec12B19Schanuel

-- Project theorem submitted by Aeterrno-Amora (7a03c78a1244b2c4a23bedeb6b1f28a1b44e9165).
-- Port of OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
-- Adapted from Conjectures.MathEncyclopedia.IrrationalPiPowerE.

set_option synthInstance.maxHeartbeats 100000 in
open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem trdeg_adjoin (s : Set ℂ) :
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

set_option synthInstance.maxHeartbeats 100000 in
private theorem generators_indep {n : ℕ} (u : Fin n → ℂ) (s : Set ℂ)
    (hs : s ⊆ Algebra.adjoin ℚ (Set.range u))
    (hd : (n : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ s)) :
    AlgebraicIndependent ℚ u := by
  rw [trdeg_adjoin] at hd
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
private theorem dimension_obstruction {n : ℕ} (u : Fin n → ℂ) (i : Fin n)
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
  have hai := generators_indep u (Set.range u) Algebra.subset_adjoin ht
  have hi := hai.transcendental i
  rw [hu] at hi
  exact hi (Complex.isIntegral_I ℚ).isAlgebraic

set_option synthInstance.maxHeartbeats 100000 in
open Complex in
private theorem dimension_obstruction_alg {n : ℕ} (u : Fin n → ℂ) (i : Fin n)
    (hu : u i = I) (x : ℂ) (hx : IsAlgebraic ℚ x) (z : Fin n → ℂ)
    (hd : (n : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))))
    (hs : ∀ j, z j ∈ IntermediateField.adjoin ℚ (insert x (Set.range u)))
    (he : ∀ j, exp (z j) ∈ IntermediateField.adjoin ℚ (insert x (Set.range u))) : False := by
  let K := IntermediateField.adjoin ℚ (Set.range u)
  let L := IntermediateField.adjoin ℚ (insert x (Set.range u))
  have hsub : IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (exp ∘ z)) ≤ L := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact hs j
    · exact he j
  have hKL : K ≤ L := IntermediateField.adjoin.mono ℚ _ _ (Set.subset_insert x _)
  let : Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  have hIsScalar : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hAlg : Algebra.IsAlgebraic K L := by
    let S : IntermediateField ℚ ℂ :=
      { carrier := {w : ℂ | IsAlgebraic K w}
        mul_mem' := fun ha hb => ha.mul hb
        one_mem' := isAlgebraic_one, add_mem' := fun ha hb => ha.add hb
        zero_mem' := isAlgebraic_zero
        inv_mem' := fun _ ha => ha.inv
        algebraMap_mem' := fun q => (isAlgebraic_algebraMap (A := ℂ) q).tower_top K }
    have hLS : L ≤ S := by
      apply IntermediateField.adjoin_le_iff.mpr
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hwu
      · exact hx.tower_top K
      · exact isAlgebraic_algebraMap (A := ℂ) (⟨w, IntermediateField.subset_adjoin ℚ _ hwu⟩ : K)
    constructor
    rintro ⟨a, ha⟩
    obtain ⟨p, hp0, hpe⟩ := hLS ha
    refine ⟨p, hp0, ?_⟩
    apply Subtype.ext
    have hmap : L.val (Polynomial.aeval (⟨a, ha⟩ : L) p) = Polynomial.aeval a p :=
      (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K L ℂ) (⟨a, ha⟩ : L) p).symm
    change L.val (Polynomial.aeval (⟨a, ha⟩ : L) p) = 0
    rw [hmap, hpe]
  have htrdeg : Algebra.trdeg ℚ L = Algebra.trdeg ℚ K := by
    have : FaithfulSMul ℚ K :=
      (faithfulSMul_iff_algebraMap_injective ℚ K).mpr (algebraMap ℚ K).injective
    have : FaithfulSMul K L :=
      (faithfulSMul_iff_algebraMap_injective K L).mpr (algebraMap K L).injective
    exact (trdeg_add_eq ℚ K (A := L)).symm.trans (by rw [trdeg_eq_zero (R := K), add_zero])
  have ht : (n : Cardinal) ≤ Algebra.trdeg ℚ K := by
    rw [← htrdeg]
    exact hd.trans (trdeg_le_of_injective (IntermediateField.inclusion hsub)
      (IntermediateField.inclusion_injective hsub))
  have hai := generators_indep u (Set.range u) Algebra.subset_adjoin ht
  have hi := hai.transcendental i
  rw [hu] at hi
  exact hi (Complex.isIntegral_I ℚ).isAlgebraic

private theorem span_mem {n : ℕ} (A : IntermediateField ℚ ℂ) (v : Fin n → ℂ)
    (h : ∀ i, v i ∈ A) {w : ℂ} (hw : w ∈ Submodule.span ℚ (Set.range v)) : w ∈ A := by
  have hs : Submodule.span ℚ (Set.range v) ≤ A.toSubalgebra.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact h i
  exact hs hw

open Complex in
private theorem trans_pi_e_from_schanuel
    (schanuel : (by
  classical
  exact
    ∀ (n : ℕ) (z : Fin n → ℂ) (hz : LinearIndependent ℚ z), (n : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
          (Set.range z ∪ Set.range (Complex.exp ∘ z))))) : (by
  classical
  exact
    Transcendental ℚ (Real.pi ^ (Real.exp 1))) := by
  let P : ℂ := Real.pi
  let L : ℂ := Real.log Real.pi
  let E : ℂ := Real.exp 1
  have hI : exp (P * I) = -1 := exp_pi_mul_I
  have hL : exp L = P := by
    rw [show L = (Real.log Real.pi : ℂ) from rfl, ← ofReal_exp, Real.exp_log Real.pi_pos]
  have hE : exp 1 = E := by simp [E]
  have hLn : L ≠ 0 :=
    ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one Real.pi_pos irrational_pi.ne_one)
  have h2 : LinearIndependent ℚ ![P * I, L] := by
    rw [linearIndependent_fin2]
    refine ⟨hLn, ?_⟩
    intro a ha
    change a • L = P * I at ha
    rw [Rat.smul_def] at ha
    exact Real.pi_ne_zero (by simpa [P, L] using (congrArg Complex.im ha).symm)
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
      have hl : L ∈ A := span_mem A _ (by
        intro j
        fin_cases j
        · exact A.one_mem
        · exact A.mul_mem hp hi) hmem
      refine dimension_obstruction u 0 rfl _ (schanuel _ _ h2) ?_ ?_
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
      have hm := A.div_mem (span_mem A _ hs hmem) hl
      rwa [mul_comm L E, mul_div_cancel_right₀ _ hLn] at hm
    refine dimension_obstruction u 0 rfl _ (schanuel _ _ h3) hs ?_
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
  intro halg
  let x : ℂ := ((Real.pi ^ Real.exp 1 : ℝ) : ℂ)
  have hx : IsAlgebraic ℚ x := by
    obtain ⟨p, hp0, hpe⟩ := halg
    refine ⟨p, hp0, ?_⟩
    rw [show x = (IsScalarTower.toAlgHom ℚ ℝ ℂ) (Real.pi ^ Real.exp 1) from rfl,
      Polynomial.aeval_algHom_apply, hpe, map_zero]
  let u : Fin 4 → ℂ := ![I, P, L, E]
  let A := IntermediateField.adjoin ℚ (insert x (Set.range u))
  have hxA : x ∈ A := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert x _)
  have hi : I ∈ A := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem x ⟨0, rfl⟩)
  have hp : P ∈ A := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem x ⟨1, rfl⟩)
  have hl : L ∈ A := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem x ⟨2, rfl⟩)
  have he : E ∈ A := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem x ⟨3, rfl⟩)
  refine dimension_obstruction_alg u 0 rfl x hx _ (schanuel _ _ h4) ?_ ?_
  · intro j
    fin_cases j
    · exact A.mul_mem hl he
    · exact hl
    · exact A.one_mem
    · exact A.mul_mem hp hi
  · intro j
    fin_cases j
    · change exp ((Real.log Real.pi : ℂ) * (Real.exp 1 : ℂ)) ∈ A
      rw [← ofReal_mul, ← ofReal_exp, ← Real.rpow_def_of_pos Real.pi_pos]
      exact hxA
    · change exp L ∈ A
      rw [hL]
      exact hp
    · change exp 1 ∈ A
      rw [hE]
      exact he
    · change exp (P * I) ∈ A
      rw [hI]
      exact A.neg_mem A.one_mem

theorem Conjectures.MathEncyclopedia.TransPiToE : (by
  classical
  exact
    Transcendental ℚ (Real.pi ^ (Real.exp 1))) := by
  exact trans_pi_e_from_schanuel Conjectures.Goldbach.OaiDec12B19Schanuel
