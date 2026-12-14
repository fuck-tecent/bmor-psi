import Conjectures.Erdos.P1017.Part030
import Mathlib.MeasureTheory.Measure.Sub

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- PhysicalRootReplacement
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace Erdos1017.PhysicalRootReplacement
open PhysicalPrimal
variable {Ω C : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def rootLaw (μ : Measure Ω) [IsProbabilityMeasure μ] (I : Set Ω) (hI0 : μ I ≠ 0) :
    ProbabilityMeasure Ω :=
  ⟨PhysicalCliqueRepresentative.cellLaw μ I,
    PhysicalCliqueRepresentative.cellLaw_probability μ I hI0⟩
def rootedLaw {n : ℕ} (ρ : Measure (Fin n → Ω)) (I : Set Ω) (i : Fin n) :
    Measure (Fin n → Ω) := ρ.restrict {v | v i ∈ I}
instance rootedLaw_finite {n : ℕ} (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ]
    (I : Set Ω) (i : Fin n) : IsFiniteMeasure (rootedLaw ρ I i) := by
  unfold rootedLaw
  infer_instance
def coupling {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (I : Set Ω)
    (hI0 : μ I ≠ 0) (ρ : Measure (Fin n → Ω)) (i : Fin n) : Measure (Ω × (Fin n → Ω)) :=
  (rootLaw μ I hI0 : Measure Ω).prod (rootedLaw ρ I i)
instance coupling_finite {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (I : Set Ω) (hI0 : μ I ≠ 0) (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ] (i : Fin n) :
    IsFiniteMeasure (coupling μ I hI0 ρ i) := by
  unfold coupling
  infer_instance
def replaceTuple {n : ℕ} (i : Fin n) (p : Ω × (Fin n → Ω)) : Fin n → Ω :=
  Function.update p.2 i p.1
theorem measurable_replaceTuple {n : ℕ} (i : Fin n) : Measurable (replaceTuple (Ω := Ω) i) := by
  classical
  apply measurable_pi_iff.mpr
  intro j
  by_cases h : j = i
  · subst j
    simpa only [replaceTuple, Function.update_self] using
      (measurable_fst : Measurable (Prod.fst : Ω × (Fin n → Ω) → Ω))
  · have heq : (fun p : Ω × (Fin n → Ω) => replaceTuple i p j) = fun p => p.2 j := by
      funext p
      exact Function.update_of_ne h _ _
    rw [heq]
    exact (measurable_pi_apply j).comp measurable_snd
def replacedLaw {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (I : Set Ω)
    (hI0 : μ I ≠ 0) (ρ : Measure (Fin n → Ω)) (i : Fin n) : Measure (Fin n → Ω) :=
  (coupling μ I hI0 ρ i).map (replaceTuple i)
instance replacedLaw_finite {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (I : Set Ω) (hI0 : μ I ≠ 0) (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ] (i : Fin n) :
    IsFiniteMeasure (replacedLaw μ I hI0 ρ i) := by
  unfold replacedLaw
  infer_instance
theorem replacedLaw_mass {n : ℕ} (I : Set Ω) (hI0 : μ I ≠ 0)
    (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ] (i : Fin n) :
    replacedLaw μ I hI0 ρ i univ = ρ {v | v i ∈ I} := by
  rw [replacedLaw, Measure.map_apply (measurable_replaceTuple i) MeasurableSet.univ]
  simp only [preimage_univ, coupling]
  rw [← univ_prod_univ, Measure.prod_prod]
  simp only [measure_univ, one_mul, rootedLaw, Measure.restrict_apply_univ]
def HomogeneousRows (μ : Measure Ω) (I : Set Ω) (R : Ω × Ω → C) (row : Ω → C) : Prop :=
  ∀ᵐ p ∂(μ.restrict I).prod μ, R (p.1, p.2) = row p.2 ∧ R (p.2, p.1) = row p.2
theorem homogeneousRows_of_row (I : Set Ω) (R : Ω × Ω → C) (row : Ω → C)
    (hrow : ∀ᵐ p ∂(μ.restrict I).prod μ, R (p.1, p.2) = row p.2)
    (hsym : ∀ᵐ p ∂μ.prod μ, R (p.1, p.2) = R (p.2, p.1)) :
    HomogeneousRows μ I R row := by
  have hac : (μ.restrict I).prod μ ≪ μ.prod μ :=
    Measure.absolutelyContinuous_restrict.prod Measure.AbsolutelyContinuous.rfl
  filter_upwards [hrow, hac.ae_le hsym] with p hp hsym
  exact ⟨hp, hsym.symm.trans hp⟩
private theorem homogeneous_rows_imp (I : Set Ω) (hI : MeasurableSet I)
    (R : Ω × Ω → C) (row : Ω → C) (hrow : HomogeneousRows μ I R row) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → R (p.1, p.2) = row p.2 ∧ R (p.2, p.1) = row p.2 := by
  have hrestrict : ∀ᵐ p ∂(μ.prod μ).restrict (I ×ˢ univ),
      R (p.1, p.2) = row p.2 ∧ R (p.2, p.1) = row p.2 := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    exact hrow
  have h := (ae_restrict_iff' (hI.prod MeasurableSet.univ)).mp hrestrict
  filter_upwards [h] with p hp hi
  exact hp ⟨hi, mem_univ _⟩
private theorem original_rows_ae {n : ℕ} (I : Set Ω) (hI : MeasurableSet I)
    (ρ : Measure (Fin n → Ω))
    (hpair : ∀ i j, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ)
    (i j : Fin n) (hij : i ≠ j) (R : Ω × Ω → C) (row : Ω → C)
    (hrow : HomogeneousRows μ I R row) :
    ∀ᵐ v ∂rootedLaw ρ I i, R (v i, v j) = row (v j) ∧ R (v j, v i) = row (v j) := by
  have hr := (hpair i j hij).ae_le (homogeneous_rows_imp I hI R row hrow)
  have hp := ae_of_ae_map
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable hr
  filter_upwards [ae_restrict_of_ae hp, ae_restrict_mem ((measurable_pi_apply i) hI)] with v hv hi
  exact hv hi
private theorem rooted_coordinate_absolutelyContinuous {n : ℕ} (hn : 2 ≤ n)
    (I : Set Ω) (ρ : Measure (Fin n → Ω))
    (hpair : ∀ i j, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ) (i j : Fin n) :
    (rootedLaw ρ I i).map (fun v => v j) ≪ μ := by
  exact ((Measure.absolutelyContinuous_restrict (μ := ρ) (s := {v | v i ∈ I})).map
    (measurable_pi_apply j)).trans
      (PhysicalCliqueRepresentative.coordinate_absolutelyContinuous_of_pairs μ hn ρ hpair j)
private theorem fresh_rows_ae {n : ℕ} (hn : 2 ≤ n) (I : Set Ω) (hI0 : μ I ≠ 0)
    (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ]
    (hpair : ∀ i j, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ)
    (i j : Fin n) (R : Ω × Ω → C) (row : Ω → C) (hrow : HomogeneousRows μ I R row) :
    ∀ᵐ p ∂coupling μ I hI0 ρ i,
      R (p.1, p.2 j) = row (p.2 j) ∧ R (p.2 j, p.1) = row (p.2 j) := by
  have hroot : (rootLaw μ I hI0 : Measure Ω) ≪ μ.restrict I :=
    (Measure.AbsolutelyContinuous.rfl).smul_left ((μ I)⁻¹)
  have hcoord := rooted_coordinate_absolutelyContinuous hn I ρ hpair i j
  have hmap : (coupling μ I hI0 ρ i).map (fun p => (p.1, p.2 j)) =
      (rootLaw μ I hI0 : Measure Ω).prod ((rootedLaw ρ I i).map (fun v => v j)) := by
    have h := Measure.map_prod_map (rootLaw μ I hI0 : Measure Ω) (rootedLaw ρ I i)
      measurable_id (measurable_pi_apply j)
    have heq : Prod.map (id : Ω → Ω) (fun v : Fin n → Ω => v j) =
        (fun p : Ω × (Fin n → Ω) => (p.1, p.2 j)) := by
      funext p
      rfl
    rw [Measure.map_id, heq] at h
    exact h.symm
  have hpair' : (coupling μ I hI0 ρ i).map (fun p => (p.1, p.2 j)) ≪ (μ.restrict I).prod μ := by
    rw [hmap]
    exact hroot.prod hcoord
  exact ae_of_ae_map (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)).aemeasurable
    (hpair'.ae_le hrow)
theorem ae_pairs_preserved {n : ℕ} (hn : 2 ≤ n) (I : Set Ω) (hI : MeasurableSet I)
    (hI0 : μ I ≠ 0) (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ]
    (hpair : ∀ i j, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ)
    (i : Fin n) (R : Ω × Ω → C) (row : Ω → C) (hrow : HomogeneousRows μ I R row) :
    ∀ᵐ p ∂coupling μ I hI0 ρ i, ∀ a b, a ≠ b →
      R (replaceTuple i p a, replaceTuple i p b) = R (p.2 a, p.2 b) := by
  have hold : ∀ j : Fin n, ∀ᵐ p ∂coupling μ I hI0 ρ i,
      i ≠ j → R (p.2 i, p.2 j) = row (p.2 j) ∧ R (p.2 j, p.2 i) = row (p.2 j) := by
    intro j
    have hr : ∀ᵐ v ∂rootedLaw ρ I i,
        i ≠ j → R (v i, v j) = row (v j) ∧ R (v j, v i) = row (v j) := by
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall (fun _ h => (h hij).elim)
      · exact (original_rows_ae I hI ρ hpair i j hij R row hrow).mono (fun _ h _ => h)
    exact (measurePreserving_snd (μ := (rootLaw μ I hI0 : Measure Ω))
      (ν := rootedLaw ρ I i)).quasiMeasurePreserving.ae hr
  have hnew : ∀ j : Fin n, ∀ᵐ p ∂coupling μ I hI0 ρ i,
      R (p.1, p.2 j) = row (p.2 j) ∧ R (p.2 j, p.1) = row (p.2 j) :=
    fun j => fresh_rows_ae hn I hI0 ρ hpair i j R row hrow
  filter_upwards [ae_all_iff.mpr hold, ae_all_iff.mpr hnew] with p hold hnew
  intro a b hab
  by_cases ha : a = i
  · subst a
    have hb : b ≠ i := Ne.symm hab
    simp only [replaceTuple, Function.update_self, Function.update_of_ne hb]
    exact (hnew b).1.trans (hold b hab).1.symm
  · by_cases hb : b = i
    · subst b
      simp only [replaceTuple, Function.update_self, Function.update_of_ne ha]
      exact (hnew a).2.trans (hold a (Ne.symm hab)).2.symm
    · simp only [replaceTuple, Function.update_of_ne ha, Function.update_of_ne hb]
theorem ae_pairs_preserved_of_balance {n : ℕ} (hn : 2 ≤ n)
    (η : Laws Ω) [∀ k, IsFiniteMeasure (η k)] (E : Set (Ω × Ω))
    (hbalance : occupation η = graphDemand μ E)
    (J : Set Ω) (hJ : MeasurableSet J) (hJ0 : μ J ≠ 0)
    (i : Fin n) (R : Ω × Ω → C) (row : Ω → C) (hrow : HomogeneousRows μ J R row) :
    ∀ᵐ p ∂coupling μ J hJ0 (η n) i, ∀ a b, a ≠ b →
      R (replaceTuple i p a, replaceTuple i p b) = R (p.2 a, p.2 b) := by
  apply ae_pairs_preserved hn J hJ hJ0 (η n) _ i R row hrow
  intro a b hab
  exact (pair_marginal_absolutelyContinuous_of_balance η _ hbalance n ⟨(a, b), hab⟩).trans
    Measure.absolutelyContinuous_restrict
private theorem measurableSet_clique (A : Ω × Ω → Bool) (hA : Measurable A) (n : ℕ) :
    MeasurableSet {v : Fin n → Ω | PhysicalCliqueRepresentative.Clique A v} := by
  simp only [PhysicalCliqueRepresentative.Clique, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro _hij
  exact (hA.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j)))
    (measurableSet_singleton true)
private theorem measurable_charge (Y : Ω × Ω → ℝ) (hY : Measurable Y) (n : ℕ) :
    Measurable (PhysicalPrimal.charge Y (n := n)) := by
  unfold PhysicalPrimal.charge
  exact (Finset.measurable_sum _ (fun ij _ =>
    hY.comp ((measurable_pi_apply ij.val.1).prodMk (measurable_pi_apply ij.val.2)))).div_const 2
theorem replacedLaw_clique {n : ℕ} (hn : 2 ≤ n) (I : Set Ω) (hI : MeasurableSet I)
    (hI0 : μ I ≠ 0) (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ]
    (hpair : ∀ i j, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ)
    (i : Fin n) (A : Ω × Ω → Bool) (hA : Measurable A) (row : Ω → Bool)
    (hrow : HomogeneousRows μ I A row)
    (hclique : ∀ᵐ v ∂ρ, PhysicalCliqueRepresentative.Clique A v) :
    ∀ᵐ v ∂replacedLaw μ I hI0 ρ i, PhysicalCliqueRepresentative.Clique A v := by
  apply (ae_map_iff (measurable_replaceTuple i).aemeasurable (measurableSet_clique A hA n)).mpr
  have hold : ∀ᵐ p ∂coupling μ I hI0 ρ i, PhysicalCliqueRepresentative.Clique A p.2 :=
    (measurePreserving_snd (μ := (rootLaw μ I hI0 : Measure Ω))
      (ν := rootedLaw ρ I i)).quasiMeasurePreserving.ae (ae_restrict_of_ae hclique)
  filter_upwards [hold, ae_pairs_preserved hn I hI hI0 ρ hpair i A row hrow] with p hp hpair'
  intro a b hab
  exact (hpair' a b hab).trans (hp a b hab)
theorem ae_charge_preserved {n : ℕ} (hn : 2 ≤ n) (I : Set Ω) (hI : MeasurableSet I)
    (hI0 : μ I ≠ 0) (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ]
    (hpair : ∀ i j, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ)
    (i : Fin n) (Y : Ω × Ω → ℝ) (row : Ω → ℝ) (hrow : HomogeneousRows μ I Y row) :
    ∀ᵐ p ∂coupling μ I hI0 ρ i,
      PhysicalPrimal.charge Y (replaceTuple i p) = PhysicalPrimal.charge Y p.2 := by
  filter_upwards [ae_pairs_preserved hn I hI hI0 ρ hpair i Y row hrow] with p hp
  unfold PhysicalPrimal.charge
  congr 1
  apply Finset.sum_congr rfl
  intro ij _
  exact hp ij.val.1 ij.val.2 ij.property
theorem replacedLaw_charge_map {n : ℕ} (hn : 2 ≤ n) (I : Set Ω) (hI : MeasurableSet I)
    (hI0 : μ I ≠ 0) (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ]
    (hpair : ∀ i j, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ)
    (i : Fin n) (Y : Ω × Ω → ℝ) (hY : Measurable Y) (row : Ω → ℝ)
    (hrow : HomogeneousRows μ I Y row) :
    (replacedLaw μ I hI0 ρ i).map (PhysicalPrimal.charge Y) =
      (rootedLaw ρ I i).map (PhysicalPrimal.charge Y) := by
  rw [replacedLaw, Measure.map_map (measurable_charge Y hY n) (measurable_replaceTuple i)]
  have heq : (coupling μ I hI0 ρ i).map (fun p => PhysicalPrimal.charge Y (replaceTuple i p)) =
      (coupling μ I hI0 ρ i).map (fun p => PhysicalPrimal.charge Y p.2) :=
    Measure.map_congr (ae_charge_preserved hn I hI hI0 ρ hpair i Y row hrow)
  change (coupling μ I hI0 ρ i).map (fun p => PhysicalPrimal.charge Y (replaceTuple i p)) = _
  rw [heq]
  change (coupling μ I hI0 ρ i).map ((PhysicalPrimal.charge Y) ∘ Prod.snd) = _
  rw [← Measure.map_map (measurable_charge Y hY n) measurable_snd, coupling,
    (measurePreserving_snd (μ := (rootLaw μ I hI0 : Measure Ω))
      (ν := rootedLaw ρ I i)).map_eq]
theorem replacedLaw_tight {n : ℕ} (hn : 2 ≤ n) (I : Set Ω) (hI : MeasurableSet I)
    (hI0 : μ I ≠ 0) (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ]
    (hpair : ∀ i j, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ)
    (i : Fin n) (Y : Ω × Ω → ℝ) (hY : Measurable Y) (row : Ω → ℝ)
    (hrow : HomogeneousRows μ I Y row)
    (htight : ∀ᵐ v ∂ρ, PhysicalPrimal.charge Y v = 1) :
    ∀ᵐ v ∂replacedLaw μ I hI0 ρ i, PhysicalPrimal.charge Y v = 1 := by
  apply (ae_map_iff (measurable_replaceTuple i).aemeasurable
    ((measurable_charge Y hY n) (measurableSet_singleton 1))).mpr
  have hold : ∀ᵐ p ∂coupling μ I hI0 ρ i, PhysicalPrimal.charge Y p.2 = 1 :=
    (measurePreserving_snd (μ := (rootLaw μ I hI0 : Measure Ω))
      (ν := rootedLaw ρ I i)).quasiMeasurePreserving.ae (ae_restrict_of_ae htight)
  filter_upwards [hold, ae_charge_preserved hn I hI hI0 ρ hpair i Y row hrow] with p hp hcharge
  exact hcharge.trans hp
def noRootLaw {n : ℕ} (ρ : Measure (Fin n → Ω)) (I : Set Ω) : Measure (Fin n → Ω) :=
  ρ.restrict {v | ∀ i, v i ∉ I}
instance noRootLaw_finite {n : ℕ} (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ]
    (I : Set Ω) : IsFiniteMeasure (noRootLaw ρ I) := by
  unfold noRootLaw
  infer_instance
def replacedAllLaw {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (I : Set Ω)
    (hI0 : μ I ≠ 0) (ρ : Measure (Fin n → Ω)) : Measure (Fin n → Ω) :=
  noRootLaw ρ I + ∑ i : Fin n, replacedLaw μ I hI0 ρ i
instance replacedAllLaw_finite {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (I : Set Ω) (hI0 : μ I ≠ 0) (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ] :
    IsFiniteMeasure (replacedAllLaw μ I hI0 ρ) := by
  unfold replacedAllLaw
  infer_instance
theorem rootedLaw_decomposition {n : ℕ} (I : Set Ω) (hI : MeasurableSet I)
    (ρ : Measure (Fin n → Ω))
    (hunique : ∀ᵐ v ∂ρ, ∀ i j, v i ∈ I → v j ∈ I → i = j) :
    noRootLaw ρ I + ∑ i : Fin n, rootedLaw ρ I i = ρ := by
  let S : Fin n → Set (Fin n → Ω) := fun i => {v | v i ∈ I}
  have hS (i : Fin n) : MeasurableSet (S i) := (measurable_pi_apply i) hI
  have hd : Pairwise (fun i j => AEDisjoint ρ (S i) (S j)) := by
    intro i j hij
    have hnot : ∀ᵐ v ∂ρ, ¬(v i ∈ I ∧ v j ∈ I) := by
      filter_upwards [hunique] with v hv h
      exact hij (hv i j h.1 h.2)
    change ρ {v | v i ∈ I ∧ v j ∈ I} = 0
    simpa only [ae_iff, not_not] using hnot
  have hcomp : (⋃ i, S i)ᶜ = {v | ∀ i, v i ∉ I} := by
    ext v
    simp only [mem_compl_iff, mem_iUnion, not_exists, S, mem_ofPred_eq]
  have h := Measure.restrict_compl_add_restrict (μ := ρ) (MeasurableSet.iUnion hS)
  rw [hcomp, Measure.restrict_iUnion_ae hd (fun i => (hS i).nullMeasurableSet),
    Measure.sum_fintype] at h
  exact h
theorem replacedAllLaw_mass {n : ℕ} (I : Set Ω) (hI : MeasurableSet I) (hI0 : μ I ≠ 0)
    (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ]
    (hunique : ∀ᵐ v ∂ρ, ∀ i j, v i ∈ I → v j ∈ I → i = j) :
    replacedAllLaw μ I hI0 ρ univ = ρ univ := by
  have h := congrArg (fun ν : Measure (Fin n → Ω) => ν univ)
    (rootedLaw_decomposition I hI ρ hunique)
  simp only [replacedAllLaw, Measure.add_apply, Measure.finsetSum_apply] at h ⊢
  simp only [replacedLaw_mass, rootedLaw, Measure.restrict_apply_univ] at h ⊢
  exact h
def replacedLaws (μ : Measure Ω) [IsProbabilityMeasure μ] (I : Set Ω) (hI0 : μ I ≠ 0)
    (η : Laws Ω) : Laws Ω := fun n => replacedAllLaw μ I hI0 (η n)
instance replacedLaws_finite (μ : Measure Ω) [IsProbabilityMeasure μ] (I : Set Ω)
    (hI0 : μ I ≠ 0) (η : Laws Ω) [∀ n, IsFiniteMeasure (η n)] (n : ℕ) :
    IsFiniteMeasure (replacedLaws μ I hI0 η n) := by
  unfold replacedLaws
  infer_instance
theorem replacedLaws_cost (I : Set Ω) (hI : MeasurableSet I) (hI0 : μ I ≠ 0)
    (η : Laws Ω) [∀ n, IsFiniteMeasure (η n)]
    (hunique : ∀ n, ∀ᵐ v ∂η n, ∀ i j, v i ∈ I → v j ∈ I → i = j) :
    cost (replacedLaws μ I hI0 η) = cost η := by
  unfold cost
  apply tsum_congr
  intro n
  simp only [replacedLaws, measureReal_def, replacedAllLaw_mass I hI hI0 (η n) (hunique n)]
theorem replacedAllLaw_zero {n : ℕ} (I : Set Ω) (hI0 : μ I ≠ 0) :
    replacedAllLaw μ I hI0 (0 : Measure (Fin n → Ω)) = 0 := by
  simp only [replacedAllLaw, noRootLaw, rootedLaw, Measure.restrict_zero,
    replacedLaw, coupling, Measure.prod_zero, Measure.map_zero, Finset.sum_const_zero, add_zero]
theorem replacedLaws_zero_of_order (I : Set Ω) (hI0 : μ I ≠ 0) (η : Laws Ω)
    (n : ℕ) (hn : η n = 0) : replacedLaws μ I hI0 η n = 0 := by
  rw [replacedLaws, hn]
  exact replacedAllLaw_zero I hI0
theorem replacedAllLaw_clique {n : ℕ} (hn : 2 ≤ n) (I : Set Ω) (hI : MeasurableSet I)
    (hI0 : μ I ≠ 0) (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ]
    (hpair : ∀ i j, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ)
    (A : Ω × Ω → Bool) (hA : Measurable A) (row : Ω → Bool)
    (hrow : HomogeneousRows μ I A row)
    (hclique : ∀ᵐ v ∂ρ, PhysicalCliqueRepresentative.Clique A v) :
    ∀ᵐ v ∂replacedAllLaw μ I hI0 ρ, PhysicalCliqueRepresentative.Clique A v := by
  rw [replacedAllLaw, ae_add_measure_iff, ← Measure.sum_fintype, Measure.ae_sum_iff]
  exact ⟨ae_restrict_of_ae hclique, fun i => replacedLaw_clique hn I hI hI0 ρ hpair i A hA row hrow hclique⟩
theorem replacedAllLaw_tight {n : ℕ} (hn : 2 ≤ n) (I : Set Ω) (hI : MeasurableSet I)
    (hI0 : μ I ≠ 0) (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ]
    (hpair : ∀ i j, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ)
    (Y : Ω × Ω → ℝ) (hY : Measurable Y) (row : Ω → ℝ)
    (hrow : HomogeneousRows μ I Y row)
    (htight : ∀ᵐ v ∂ρ, PhysicalPrimal.charge Y v = 1) :
    ∀ᵐ v ∂replacedAllLaw μ I hI0 ρ, PhysicalPrimal.charge Y v = 1 := by
  rw [replacedAllLaw, ae_add_measure_iff, ← Measure.sum_fintype, Measure.ae_sum_iff]
  exact ⟨ae_restrict_of_ae htight, fun i => replacedLaw_tight hn I hI hI0 ρ hpair i Y hY row hrow htight⟩
theorem replacedLaws_cost_of_balance (I : Set Ω) (hI : MeasurableSet I) (hI0 : μ I ≠ 0)
    (η : Laws Ω) [∀ n, IsFiniteMeasure (η n)] (E : Set (Ω × Ω))
    (hbalance : occupation η = graphDemand μ E)
    (hindependent : (μ.prod μ) (E ∩ (I ×ˢ I)) = 0) :
    cost (replacedLaws μ I hI0 η) = cost η := by
  apply replacedLaws_cost I hI hI0 η
  exact ae_at_most_one_root_graphDemand η μ E hbalance I hI hindependent
theorem replacedLaws_clique_of_balance (I : Set Ω) (hI : MeasurableSet I) (hI0 : μ I ≠ 0)
    (η : Laws Ω) [∀ n, IsFiniteMeasure (η n)] (E : Set (Ω × Ω))
    (hbalance : occupation η = graphDemand μ E) (hzero : η 0 = 0) (hone : η 1 = 0)
    (A : Ω × Ω → Bool) (hA : Measurable A) (row : Ω → Bool)
    (hrow : HomogeneousRows μ I A row)
    (hclique : ∀ n, ∀ᵐ v ∂η n, PhysicalCliqueRepresentative.Clique A v) :
    ∀ n, ∀ᵐ v ∂replacedLaws μ I hI0 η n, PhysicalCliqueRepresentative.Clique A v := by
  intro n
  by_cases hn : 2 ≤ n
  · apply replacedAllLaw_clique hn I hI hI0 (η n) _ A hA row hrow (hclique n)
    intro i j hij
    exact (pair_marginal_absolutelyContinuous_of_balance η _ hbalance n ⟨(i, j), hij⟩).trans
      Measure.absolutelyContinuous_restrict
  · have hη : η n = 0 := by interval_cases n <;> assumption
    rw [replacedLaws_zero_of_order I hI0 η n hη]
    simp
theorem replacedLaws_tight_of_balance (I : Set Ω) (hI : MeasurableSet I) (hI0 : μ I ≠ 0)
    (η : Laws Ω) [∀ n, IsFiniteMeasure (η n)] (E : Set (Ω × Ω))
    (hbalance : occupation η = graphDemand μ E) (hzero : η 0 = 0) (hone : η 1 = 0)
    (Y : Ω × Ω → ℝ) (hY : Measurable Y) (row : Ω → ℝ) (hrow : HomogeneousRows μ I Y row)
    (htight : ∀ n, ∀ᵐ v ∂η n, PhysicalPrimal.charge Y v = 1) :
    ∀ n, ∀ᵐ v ∂replacedLaws μ I hI0 η n, PhysicalPrimal.charge Y v = 1 := by
  intro n
  by_cases hn : 2 ≤ n
  · apply replacedAllLaw_tight hn I hI hI0 (η n) _ Y hY row hrow (htight n)
    intro i j hij
    exact (pair_marginal_absolutelyContinuous_of_balance η _ hbalance n ⟨(i, j), hij⟩).trans
      Measure.absolutelyContinuous_restrict
  · have hη : η n = 0 := by interval_cases n <;> assumption
    rw [replacedLaws_zero_of_order I hI0 η n hη]
    simp
end Erdos1017.PhysicalRootReplacement
end
end
-- PhysicalPositiveCover
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
namespace Erdos1017.PhysicalPrimal
variable {Ω : Type*} [MeasurableSpace Ω]
def bodyPositiveEnergy (μ : Measure Ω) (Y : Ω × Ω → ℝ) (I : Set Ω) : ℝ :=
  ∫ p in Iᶜ ×ˢ Iᶜ, (max (Y p) 0) ^ 2 ∂μ.prod μ
theorem ae_nonpositive_of_bodyPositiveEnergy_zero (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : Ω × Ω → ℝ) (hY : Measurable Y) (B : ℝ) (hB : ∀ p, |Y p| ≤ B)
    (I : Set Ω) (hI : MeasurableSet I) (hzero : bodyPositiveEnergy μ Y I = 0) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∉ I → p.2 ∉ I → Y p ≤ 0 := by
  have hi : Integrable (fun p => (max (Y p) 0) ^ 2) ((μ.prod μ).restrict (Iᶜ ×ˢ Iᶜ)) := by
    apply Integrable.of_bound ((hY.max measurable_const).pow_const 2).aestronglyMeasurable (B ^ 2)
    exact Eventually.of_forall (fun p => by
      have hlo : 0 ≤ max (Y p) 0 := le_max_right _ _
      have hhi : max (Y p) 0 ≤ B := (max_le (le_abs_self _) (abs_nonneg _)).trans (hB p)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith)
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun p => sq_nonneg (max (Y p) 0))) hi).mp hzero
  have hraw := (ae_restrict_iff' (hI.compl.prod hI.compl)).mp hae
  filter_upwards [hraw] with p hp hx hy
  have hz := hp ⟨hx, hy⟩
  have hm : max (Y p) 0 = 0 := sq_eq_zero_iff.mp hz
  exact (le_max_left _ _).trans hm.le
theorem ae_parent_meets_positive_cover (η : Laws Ω) (demand : Measure (Ω × Ω))
    (hbalance : occupation η = demand) (Y : Ω × Ω → ℝ) (I : Set Ω)
    (hcover : ∀ᵐ p ∂demand, p.1 ∉ I → p.2 ∉ I → Y p ≤ 0)
    (htight : ∀ n, ∀ᵐ v ∂η n, charge Y v = 1) (n : ℕ) :
    ∀ᵐ v ∂η n, ∃ i, v i ∈ I := by
  classical
  have hp := ae_all_pairs_of_balance η demand hbalance _ hcover n
  filter_upwards [hp, htight n] with v hp ht
  by_contra hn
  push Not at hn
  have hsum : (∑ ij : PairIndex n, Y (v ij.val.1, v ij.val.2)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro ij _
    exact hp _ _ ij.property (hn _) (hn _)
  unfold charge at ht
  linarith
theorem noRootLaw_eq_zero_of_positive_cover (η : Laws Ω) (demand : Measure (Ω × Ω))
    (hbalance : occupation η = demand) (Y : Ω × Ω → ℝ) (I : Set Ω)
    (hcover : ∀ᵐ p ∂demand, p.1 ∉ I → p.2 ∉ I → Y p ≤ 0)
    (htight : ∀ n, ∀ᵐ v ∂η n, charge Y v = 1) (n : ℕ) :
    PhysicalRootReplacement.noRootLaw (η n) I = 0 := by
  apply Measure.restrict_eq_zero.mpr
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ae_parent_meets_positive_cover η demand hbalance Y I hcover htight n]
    with v hv hn
  obtain ⟨i, hi⟩ := hv
  exact hn i hi
theorem ae_pair_of_all_parents (η : Laws Ω) (demand : Measure (Ω × Ω))
    (hbalance : occupation η = demand) (P : Ω × Ω → Prop)
    (hP : MeasurableSet {p | P p})
    (hparents : ∀ n, ∀ᵐ v ∂η n, ∀ i j, i ≠ j → P (v i, v j)) :
    ∀ᵐ p ∂demand, P p := by
  classical
  rw [← hbalance, occupation, Measure.ae_sum_iff]
  intro n
  rw [orderOccupation, ae_finsetSum_measure_iff]
  intro ij _
  apply (ae_map_iff ((measurable_pi_apply _).prodMk
    (measurable_pi_apply _)).aemeasurable hP).mpr
  exact (hparents n).mono (fun _ hv => hv _ _ ij.property)
end Erdos1017.PhysicalPrimal
end
end
-- IndependentAtomCopy
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.IndependentAtomCopy
def adjacency {Ω : Type*} (A : Ω → Ω → Bool) (x y : Ω) : Option Ω → Option Ω → Bool
  | none, none => false
  | none, some z => A x z && A y z
  | some z, none => A x z && A y z
  | some z, some w => A z w
def charge {Ω : Type*} (Y : Ω → Ω → ℝ) (I : Set Ω) (x y : Ω) : Option Ω → Option Ω → ℝ
  | none, none => 0
  | none, some z => Y x z + Y y z + Y x y * I.indicator (fun _ => 1) z
  | some z, none => Y x z + Y y z + Y x y * I.indicator (fun _ => 1) z
  | some z, some w => Y z w
theorem tupleCharge_copy_root {Ω : Type*} {n : ℕ} (Y : Ω → Ω → ℝ)
    (I : Set Ω) (x y : Ω) (v : Fin n → Ω) :
    FiniteArity.tupleCharge (charge Y I x y) (Fin.cons none (fun i => some (v i))) =
      FiniteArity.tupleCharge Y v + ∑ i,
        (Y x (v i) + Y y (v i) + Y x y * I.indicator (fun _ => 1) (v i)) := by
  rw [FiniteArity.tupleCharge_cons (charge Y I x y) none (fun i => some (v i))
    (fun _ => rfl)]
  change (∑ i, (Y x (v i) + Y y (v i) + Y x y * I.indicator (fun _ => 1) (v i))) +
    FiniteArity.tupleCharge Y v = _
  ring
theorem indicator_sum_le_one {Ω : Type*} {n : ℕ} (I : Set Ω) (v : Fin n → Ω)
    (hindependent : ∀ i j, i ≠ j → ¬(v i ∈ I ∧ v j ∈ I)) :
    (∑ i, I.indicator (fun _ => (1 : ℝ)) (v i)) ≤ 1 := by
  have hc : ((Finset.univ : Finset (Fin n)).filter (fun i => v i ∈ I)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hne
    exact hindependent i j hne ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩
  have he : (∑ i, I.indicator (fun _ => (1 : ℝ)) (v i)) =
      (((Finset.univ : Finset (Fin n)).filter (fun i => v i ∈ I)).card : ℝ) := by
    simp only [indicator, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [he]
  exact_mod_cast hc
theorem tupleCharge_copy_le_expansion {Ω : Type*} {n : ℕ} (Y : Ω → Ω → ℝ)
    (I : Set Ω) (x y : Ω) (v : Fin n → Ω)
    (hxy : Y y x = Y x y) (hx : ∀ i, Y (v i) x = Y x (v i))
    (hy : ∀ i, Y (v i) y = Y y (v i)) (hq : 0 ≤ Y x y)
    (hindependent : ∀ i j, i ≠ j → ¬(v i ∈ I ∧ v j ∈ I)) :
    FiniteArity.tupleCharge (charge Y I x y) (Fin.cons none (fun i => some (v i))) ≤
      FiniteArity.tupleCharge Y (Fin.cons x (Fin.cons y v)) := by
  rw [tupleCharge_copy_root, FiniteArity.tupleCharge_cons _ x _
    (fun i => Fin.cases hxy hx i), FiniteArity.tupleCharge_cons _ y _ hy]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  have hb := mul_le_mul_of_nonneg_left (indicator_sum_le_one I v hindependent) hq
  nlinarith only [hb]
theorem tupleCharge_copy_le_one {Ω : Type*} {n : ℕ} (Y : Ω → Ω → ℝ)
    (I : Set Ω) (x y : Ω) (v : Fin n → Ω)
    (hxy : Y y x = Y x y) (hx : ∀ i, Y (v i) x = Y x (v i))
    (hy : ∀ i, Y (v i) y = Y y (v i)) (hq : 0 ≤ Y x y)
    (hindependent : ∀ i j, i ≠ j → ¬(v i ∈ I ∧ v j ∈ I))
    (hfull : FiniteArity.tupleCharge Y (Fin.cons x (Fin.cons y v)) ≤ 1) :
    FiniteArity.tupleCharge (charge Y I x y) (Fin.cons none (fun i => some (v i))) ≤ 1 :=
  (tupleCharge_copy_le_expansion Y I x y v hxy hx hy hq hindependent).trans hfull
end Erdos1017.IndependentAtomCopy
end
end
-- IndependentAtomCopySections
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.IndependentAtomCopy
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem measurePreserving_cons (n : ℕ) :
    MeasurePreserving (fun p : Ω × (Fin n → Ω) => Fin.cons p.1 p.2)
      (μ.prod (Measure.pi (fun _ : Fin n => μ)))
      (Measure.pi (fun _ : Fin (n + 1) => μ)) := by
  have hmp := MeasurePreserving.symm
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) 0)
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0)
  simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_zero', MeasurableEquiv.coe_mk, Equiv.coe_fn_mk] using hmp
theorem measurePreserving_pairCons (n : ℕ) :
    MeasurePreserving
      (fun p : (Ω × Ω) × (Fin n → Ω) => Fin.cons p.1.1 (Fin.cons p.1.2 p.2))
      ((μ.prod μ).prod (Measure.pi (fun _ : Fin n => μ)))
      (Measure.pi (fun _ : Fin (n + 2) => μ)) := by
  exact (measurePreserving_cons (μ := μ) (n + 1)).comp
    (((MeasurePreserving.id μ).prod (measurePreserving_cons (μ := μ) n)).comp
      (measurePreserving_prodAssoc μ μ (Measure.pi (fun _ : Fin n => μ))))
theorem ae_all_pair_sections (P : ∀ n : ℕ, (Fin (n + 2) → Ω) → Prop)
    (hP : ∀ n, ∀ᵐ v ∂Measure.pi (fun _ : Fin (n + 2) => μ), P n v) :
    ∀ᵐ p ∂μ.prod μ, ∀ n, ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ),
      P n (Fin.cons p.1 (Fin.cons p.2 v)) := by
  rw [ae_all_iff]
  intro n
  exact Measure.ae_ae_of_ae_prod
    ((measurePreserving_pairCons (μ := μ) n).quasiMeasurePreserving.ae (hP n))
theorem ae_all_copy_root_tests
    (A : Ω → Ω → Bool) (hsym : ∀ x y, A x y = A y x)
    (Y : Ω → Ω → ℝ) (I : Set Ω)
    (hYsym : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = Y p.2 p.1)
    (hI : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ I → A p.1 p.2 = false)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n) :
    ∀ᵐ p ∂μ.prod μ, ∀ n, ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ),
      A p.1 p.2 = true → 0 ≤ Y p.1 p.2 →
      FiniteArity.TupleClique A v →
      (∀ i, A p.1 (v i) = true ∧ A p.2 (v i) = true) →
      FiniteArity.tupleCharge (charge Y I p.1 p.2)
        (Fin.cons none (fun i => some (v i))) ≤ 1 := by
  have hpair : ∀ᵐ p ∂μ.prod μ,
      Y p.1 p.2 = Y p.2 p.1 ∧ (p.1 ∈ I → p.2 ∈ I → A p.1 p.2 = false) := by
    filter_upwards [hYsym, hI] with p hy hi
    exact ⟨hy, hi⟩
  have hsections := ae_all_pair_sections
    (fun n v => (FiniteArity.TupleClique A v → FiniteArity.tupleCharge Y v ≤ 1) ∧
      (∀ i j, i ≠ j → Y (v i) (v j) = Y (v j) (v i) ∧
        (v i ∈ I → v j ∈ I → A (v i) (v j) = false)))
    (fun n => by
      filter_upwards [hfull (n + 2), FiniteArity.ae_all_pairs μ (n + 2) _ hpair]
        with v hv hp
      exact ⟨hv, hp⟩)
  filter_upwards [hsections] with p hp n
  filter_upwards [hp n] with v hv hxy hq hc hn
  have hclique : FiniteArity.TupleClique A (Fin.cons p.1 (Fin.cons p.2 v)) := by
    apply FiniteArity.TupleClique.cons p.1
    · exact hc.cons p.2 (fun i => (hn i).2) (fun i => (hsym _ _).trans (hn i).2)
    · intro i
      exact Fin.cases hxy (fun j => (hn j).1) i
    · intro i
      exact Fin.cases ((hsym _ _).trans hxy) (fun j => (hsym _ _).trans (hn j).1) i
  apply tupleCharge_copy_le_one Y I p.1 p.2 v
  · exact (hv.2 0 (0 : Fin (n + 1)).succ (Fin.succ_ne_zero _).symm).1.symm
  · intro i
    exact (hv.2 i.succ.succ 0 (by simp)).1
  · intro i
    exact (hv.2 i.succ.succ (0 : Fin (n + 1)).succ
      (fun he => Fin.succ_ne_zero i (Fin.succ_inj.mp he))).1
  · exact hq
  · intro i j hij
    rintro ⟨hi, hj⟩
    have hz := (hv.2 i.succ.succ j.succ.succ (by simpa using hij)).2 hi hj
    change A (v i) (v j) = false at hz
    rw [hc i j hij] at hz
    exact Bool.noConfusion hz
  · exact hv.1 hclique
end Erdos1017.IndependentAtomCopy
end
end
-- IndependentAtomCopyRealization
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.IndependentAtomCopy
def markedPoint {Ω : Type*} (z : Ω × Bool) : Option Ω :=
  if z.2 = true then none else some z.1
def markedAdjacency {Ω : Type*} (A : Ω → Ω → Bool) (x y : Ω)
    (z w : Ω × Bool) : Bool := adjacency A x y (markedPoint z) (markedPoint w)
def markedCharge {Ω : Type*} (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (I : Set Ω) (x y : Ω) (z w : Ω × Bool) : ℝ :=
  if markedAdjacency A x y z w = true
  then charge Y I x y (markedPoint z) (markedPoint w) else 0
theorem tupleCharge_comp_equiv {Ω : Type*} {n : ℕ} (Y : Ω → Ω → ℝ)
    (v : Fin n → Ω) (e : Fin n ≃ Fin n) :
    FiniteArity.tupleCharge Y (fun i => v (e i)) = FiniteArity.tupleCharge Y v := by
  unfold FiniteArity.tupleCharge FiniteArity.pairCharge FiniteArity.crossSum
  congr 1
  apply Fintype.sum_equiv e
  intro i
  apply Fintype.sum_equiv e
  intro j
  simp only [e.injective.eq_iff]
theorem tupleCharge_marked_eq_raw {Ω : Type*} {n : ℕ}
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (I : Set Ω) (x y : Ω)
    (v : Fin n → Ω × Bool) (hv : FiniteArity.TupleClique (markedAdjacency A x y) v) :
    FiniteArity.tupleCharge (markedCharge A Y I x y) v =
      FiniteArity.tupleCharge (charge Y I x y) (fun i => markedPoint (v i)) := by
  unfold FiniteArity.tupleCharge FiniteArity.pairCharge FiniteArity.crossSum
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · simp only [hij, ite_true]
  · simp only [hij, ite_false, markedCharge, hv i j hij, ite_true]
theorem unique_fresh_coordinate {Ω : Type*} {n : ℕ} (A : Ω → Ω → Bool) (x y : Ω)
    (v : Fin n → Ω × Bool) (hv : FiniteArity.TupleClique (markedAdjacency A x y) v)
    (r : Fin n) (hr : (v r).2 = true) : ∀ i, (v i).2 = true → i = r := by
  intro i hi
  by_contra hir
  have h := hv i r hir
  simp only [markedAdjacency, markedPoint, hi, hr, ite_true, adjacency] at h
  exact Bool.noConfusion h
theorem marked_tuple_test {Ω : Type*} {n : ℕ}
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (I : Set Ω) (x y : Ω)
    (v : Fin n → Ω × Bool)
    (hold : FiniteArity.TupleClique A (fun i => (v i).1) →
      FiniteArity.tupleCharge Y (fun i => (v i).1) ≤ 1)
    (hcopy : ∀ k, ∀ e : Fin k ↪ Fin n,
      FiniteArity.TupleClique A (fun i => (v (e i)).1) →
      (∀ i, A x (v (e i)).1 = true ∧ A y (v (e i)).1 = true) →
      FiniteArity.tupleCharge (charge Y I x y)
        (Fin.cons none (fun i => some (v (e i)).1)) ≤ 1) :
    FiniteArity.TupleClique (markedAdjacency A x y) v →
      FiniteArity.tupleCharge (markedCharge A Y I x y) v ≤ 1 := by
  intro hv
  rw [tupleCharge_marked_eq_raw A Y I x y v hv]
  by_cases hfresh : ∃ i, (v i).2 = true
  · obtain ⟨r, hr⟩ := hfresh
    cases n with
    | zero => exact r.elim0
    | succ n =>
      let e : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap 0 r
      let f : Fin n ↪ Fin (n + 1) :=
        ⟨fun i => e i.succ, fun _ _ h => Fin.succ_inj.mp (e.injective h)⟩
      have he0 : e 0 = r := Equiv.swap_apply_left _ _
      have hf : ∀ i, (v (f i)).2 ≠ true := by
        intro i hi
        have he := unique_fresh_coordinate A x y v hv r hr (f i) hi
        have h := e.injective (he.trans he0.symm)
        exact Fin.succ_ne_zero i h
      have hpoint : (fun i => markedPoint (v (e i))) =
          Fin.cons none (fun i => some (v (f i)).1) := by
        funext i
        cases i using Fin.cases with
        | zero => simp only [he0, markedPoint, hr, ite_true, Fin.cons_zero]
        | succ i =>
          change markedPoint (v (f i)) = some (v (f i)).1
          exact ite_eq_right (hf i)
      rw [← tupleCharge_comp_equiv (charge Y I x y) (fun i => markedPoint (v i)) e,
        hpoint]
      apply hcopy n f
      · intro i j hij
        have he := hv (f i) (f j) (fun he => hij (f.injective he))
        simpa [markedAdjacency, markedPoint, hf i, hf j, adjacency] using he
      · intro i
        have hne : r ≠ f i := fun he => Fin.succ_ne_zero i
          (e.injective ((show e i.succ = f i from rfl).trans (he.symm.trans he0.symm)))
        have he := hv r (f i) hne
        simpa [markedAdjacency, markedPoint, hr, hf i, adjacency] using he
  · have hn : ∀ i, (v i).2 ≠ true := fun i hi => hfresh ⟨i, hi⟩
    have he : (fun i => markedPoint (v i)) = fun i => some (v i).1 := by
      funext i
      exact ite_eq_right (hn i)
    rw [he]
    change FiniteArity.tupleCharge Y (fun i => (v i).1) ≤ 1
    apply hold
    intro i j hij
    simpa [markedAdjacency, markedPoint, hn i, hn j, adjacency]
      using hv i j hij
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem ae_all_marked_feasibleOrder
    (A : Ω → Ω → Bool) (hsym : ∀ x y, A x y = A y x)
    (Y : Ω → Ω → ℝ) (I : Set Ω)
    (hYsym : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = Y p.2 p.1)
    (hI : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ I → A p.1 p.2 = false)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n) :
    ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = true → 0 ≤ Y p.1 p.2 →
      ∀ t : unitInterval, ∀ n,
        FiniteArity.FeasibleOrder (CappedModel.universalMeasure μ t)
          (markedAdjacency A p.1 p.2) (markedCharge A Y I p.1 p.2) n := by
  filter_upwards [ae_all_copy_root_tests A hsym Y I hYsym hI hfull] with p hp hxy hq t n
  have hsub := FiniteArity.ae_all_subtuples μ n n
    (fun _ v => FiniteArity.TupleClique A v →
      (∀ i, A p.1 (v i) = true ∧ A p.2 (v i) = true) →
      FiniteArity.tupleCharge (charge Y I p.1 p.2)
        (Fin.cons none (fun i => some (v i))) ≤ 1)
    (fun k _ => (hp k).mono (fun v hv => hv hxy hq))
  have hmp := measurePreserving_pi (fun _ : Fin n => CappedModel.universalMeasure μ t)
    (fun _ => μ) (fun _ => CappedModel.universal_fst_measurePreserving (μ := μ) t)
  filter_upwards [hmp.quasiMeasurePreserving.ae (hfull n),
    hmp.quasiMeasurePreserving.ae hsub] with v hv hs
  apply marked_tuple_test A Y I p.1 p.2 v hv
  intro k e
  have hk : k ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective
  exact hs k hk e
end Erdos1017.IndependentAtomCopy
end
end
-- FullScalarSamplingComparison
section
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace Erdos1017.FiniteCappedSamplingCost
open CappedModel PhysicalPrimalSampling
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
private theorem ae_tupleCharge_le_fractionalValue (A : Ω → Ω → Bool)
    (hsym : ∀ x y, A x y = A y x) (Y : Ω → Ω → ℝ)
    (hYsym : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = Y p.2 p.1)
    (hzero : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = false → Y p.1 p.2 = 0)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n) (n : ℕ) :
    ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ),
      FiniteArity.tupleCharge Y v ≤ FractionalGraph.value (sampleGraph A hsym v) := by
  filter_upwards [ae_sampled_capped_dual A hsym Y hYsym hzero n n
    (fun k _ _ => hfull k)] with v hv
  have hdual : WeightedGraph.DualFeasible (sampleGraph A hsym v)
      (fun i j => if i = j then 0 else Y (v i) (v j)) := by
    refine ⟨hv.1, hv.2.1, ?_⟩
    intro S hS
    exact hv.2.2 S (by simpa using Finset.card_le_card (Finset.subset_univ S)) hS
  have h := WeightedGraph.dual_objective_le_value (sampleGraph A hsym v) _ hdual
  simpa only [WeightedGraph.objective, one_mul, mul_one, FiniteArity.tupleCharge,
    FiniteArity.pairCharge, FiniteArity.crossSum] using h
theorem physicalObjective_le_densityLimit_of_full_scalar_tests (A : Ω → Ω → Bool)
    (hsym : ∀ x y, A x y = A y x) (hA : Measurable (Function.uncurry A))
    (Y : Ω → Ω → ℝ) (hY : Integrable (Function.uncurry Y) (μ.prod μ))
    (hYsym : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = Y p.2 p.1)
    (hzero : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = false → Y p.1 p.2 = 0)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n) :
    physicalObjective μ Y ≤ FractionalGraph.densityLimit (physicalDensity μ A) := by
  let d := physicalDensity μ A
  have hbound (n : ℕ) (hn : 2 ≤ n) :
      (1 - 1 / (n : ℝ)) * physicalObjective μ Y ≤
        FractionalGraph.densityLimit d +
          3 * ∫ v : Fin n → Ω, |sampleGraphDensity A hsym v - d|
            ∂Measure.pi (fun _ : Fin n => μ) := by
    have hn0 : 0 < n := by omega
    have hnreal : (0 : ℝ) < n := by exact_mod_cast hn0
    have herror := integrable_graph_observable (μ := μ) A hsym hA
      (fun G : SimpleGraph (Fin n) =>
        |(G.edgeSet.ncard : ℝ) / (n : ℝ) ^ 2 - d|)
    have hcharge : Integrable (fun v : Fin n → Ω => FiniteArity.tupleCharge Y v)
        (Measure.pi (fun _ : Fin n => μ)) := by
      have hpairs (e : CliquePair n) : Integrable
          (fun v : Fin n → Ω => Y (v e.val.1) (v e.val.2))
          (Measure.pi (fun _ : Fin n => μ)) := by
        have hp := FiniteArity.measurePreserving_pair μ e.val.1 e.val.2 (ne_of_lt e.property)
        exact hp.integrable_comp_of_integrable hY
      have hupper : (fun v : Fin n → Ω => FiniteArity.tupleCharge Y v) =ᵐ[
          Measure.pi (fun _ : Fin n => μ)]
          fun v => ∑ e : CliquePair n, Y (v e.val.1) (v e.val.2) := by
        filter_upwards [FiniteArity.ae_all_pairs μ n _ hYsym] with v hv
        exact tupleCharge_eq_upper Y v hv
      exact (integrable_finsetSum _ (fun e _ => hpairs e)).congr hupper.symm
    have hpoint : ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ),
        FiniteArity.tupleCharge Y v / (n : ℝ) ^ 2 ≤
          FractionalGraph.densityLimit d + 3 * |sampleGraphDensity A hsym v - d| := by
      filter_upwards [ae_tupleCharge_le_fractionalValue A hsym Y hYsym hzero hfull n]
        with v hv
      have hf := FractionalGraph.finite_graph_le_densityLimit
        (sampleGraph A hsym v) hn0 d
      have hdiv : FiniteArity.tupleCharge Y v / (n : ℝ) ^ 2 ≤
          FractionalGraph.value (sampleGraph A hsym v) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hv (sq_nonneg _)
      exact hdiv.trans (by simpa only [sampleGraphDensity] using (sub_le_iff_le_add.mp hf))
    have hi := integral_mono_ae (hcharge.div_const ((n : ℝ) ^ 2))
      ((integrable_const (FractionalGraph.densityLimit d)).add (herror.const_mul 3)) hpoint
    simp only [Pi.add_apply] at hi
    rw [integral_div, integral_add (integrable_const _) (herror.const_mul 3),
      integral_const, integral_const_mul, integral_tupleCharge Y hY hYsym n] at hi
    simp only [probReal_univ, one_smul] at hi
    have hchoose : (n.choose 2 : ℝ) * 2 / (n : ℝ) ^ 2 = 1 - 1 / (n : ℝ) := by
      rw [Nat.cast_choose_two]
      field_simp
    have hleft_eq : (n.choose 2 : ℝ) * (2 * physicalObjective μ Y) / (n : ℝ) ^ 2 =
        (1 - 1 / (n : ℝ)) * physicalObjective μ Y := by
      calc
        _ = ((n.choose 2 : ℝ) * 2 / (n : ℝ) ^ 2) * physicalObjective μ Y := by ring
        _ = _ := by rw [hchoose]
    simpa only [hleft_eq, sampleGraphDensity] using hi
  have hbias : Tendsto (fun n : ℕ => 1 - 1 / (n : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds.sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hleft : Tendsto (fun n : ℕ =>
      (1 - 1 / (n : ℝ)) * physicalObjective μ Y) atTop (𝓝 (physicalObjective μ Y)) := by
    simpa using hbias.mul_const (physicalObjective μ Y)
  have hright : Tendsto (fun n : ℕ => FractionalGraph.densityLimit d +
      3 * ∫ v : Fin n → Ω, |sampleGraphDensity A hsym v - d|
        ∂Measure.pi (fun _ : Fin n => μ)) atTop (𝓝 (FractionalGraph.densityLimit d)) := by
    simpa [d] using (tendsto_const_nhds.add
      ((sampleGraphDensity_abs_error_tendsto A hsym hA).const_mul 3))
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact hbound n hn
theorem physicalObjective_le_densityLimit_of_bounded_full_scalar_tests
    (A : Ω → Ω → Bool) (hsym : ∀ x y, A x y = A y x)
    (hA : Measurable (Function.uncurry A))
    (Y : Ω → Ω → ℝ) (hY : Measurable (Function.uncurry Y))
    (B : ℝ) (hB : ∀ p : Ω × Ω, ‖Y p.1 p.2‖ ≤ B)
    (hYsym : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = Y p.2 p.1)
    (hzero : ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = false → Y p.1 p.2 = 0)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n) :
    physicalObjective μ Y ≤ FractionalGraph.densityLimit (physicalDensity μ A) := by
  have hi : Integrable (Function.uncurry Y) (μ.prod μ) :=
    Integrable.of_bound hY.aestronglyMeasurable B (Eventually.of_forall hB)
  exact physicalObjective_le_densityLimit_of_full_scalar_tests A hsym hA Y hi hYsym hzero hfull
end Erdos1017.FiniteCappedSamplingCost
end
end
-- IndependentAtomCopyMeasurable
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.IndependentAtomCopy
variable {Ω : Type*}
private theorem markedAdjacency_eq (A : Ω → Ω → Bool) (x y : Ω) (z w : Ω × Bool) :
    markedAdjacency A x y z w =
      if z.2 = true then (if w.2 = true then false else A x w.1 && A y w.1)
      else (if w.2 = true then A x z.1 && A y z.1 else A z.1 w.1) := by
  cases hz : z.2 <;> cases hw : w.2 <;> simp [markedAdjacency, markedPoint, adjacency, hz, hw]
private theorem rawMarkedCharge_eq (Y : Ω → Ω → ℝ) (I : Set Ω) (x y : Ω)
    (z w : Ω × Bool) :
    charge Y I x y (markedPoint z) (markedPoint w) =
      if z.2 = true then (if w.2 = true then 0
        else Y x w.1 + Y y w.1 + Y x y * I.indicator (fun _ => 1) w.1)
      else (if w.2 = true then Y x z.1 + Y y z.1 + Y x y * I.indicator (fun _ => 1) z.1
        else Y z.1 w.1) := by
  cases hz : z.2 <;> cases hw : w.2 <;> simp [markedPoint, charge, hz, hw]
theorem markedAdjacency_symm (A : Ω → Ω → Bool) (hsym : ∀ x y, A x y = A y x)
    (x y : Ω) (z w : Ω × Bool) :
    markedAdjacency A x y z w = markedAdjacency A x y w z := by
  rw [markedAdjacency_eq, markedAdjacency_eq]
  cases z.2 <;> cases w.2 <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  exact hsym _ _
theorem markedCharge_symm (A : Ω → Ω → Bool) (hA : ∀ x y, A x y = A y x)
    (Y : Ω → Ω → ℝ) (hY : ∀ x y, Y x y = Y y x) (I : Set Ω) (x y : Ω)
    (z w : Ω × Bool) : markedCharge A Y I x y z w = markedCharge A Y I x y w z := by
  unfold markedCharge
  rw [markedAdjacency_symm A hA x y z w]
  congr 1
  rw [rawMarkedCharge_eq, rawMarkedCharge_eq]
  cases z.2 <;> cases w.2 <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  exact hY _ _
variable [MeasurableSpace Ω]
theorem measurable_markedAdjacency (A : Ω → Ω → Bool)
    (hA : Measurable (Function.uncurry A)) (x y : Ω) :
    Measurable (Function.uncurry (markedAdjacency A x y)) := by
  have hl : MeasurableSet {p : (Ω × Bool) × (Ω × Bool) | p.1.2 = true} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_const
  have hr : MeasurableSet {p : (Ω × Bool) × (Ω × Bool) | p.2.2 = true} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const
  have hboth (f : ((Ω × Bool) × (Ω × Bool)) → Ω) (hf : Measurable f) :
      Measurable (fun p => A x (f p) && A y (f p)) :=
    (measurable_of_finite (fun b : Bool × Bool => b.1 && b.2)).comp
      ((hA.comp (measurable_const.prodMk hf)).prodMk
        (hA.comp (measurable_const.prodMk hf)))
  have he : Function.uncurry (markedAdjacency A x y) =
      fun p : (Ω × Bool) × (Ω × Bool) =>
        if p.1.2 = true then (if p.2.2 = true then false else A x p.2.1 && A y p.2.1)
        else (if p.2.2 = true then A x p.1.1 && A y p.1.1 else A p.1.1 p.2.1) := by
    funext p
    exact markedAdjacency_eq A x y p.1 p.2
  rw [he]
  exact Measurable.ite hl
    (Measurable.ite hr measurable_const (hboth _ (measurable_fst.comp measurable_snd)))
    (Measurable.ite hr (hboth _ (measurable_fst.comp measurable_fst))
      (hA.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))))
theorem measurable_markedCharge (A : Ω → Ω → Bool)
    (hA : Measurable (Function.uncurry A)) (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (I : Set Ω) (hI : MeasurableSet I) (x y : Ω) :
    Measurable (Function.uncurry (markedCharge A Y I x y)) := by
  have hrow : Measurable (fun z => Y x z + Y y z + Y x y * I.indicator (fun _ => 1) z) :=
    ((hY.comp (measurable_const.prodMk measurable_id)).add
      (hY.comp (measurable_const.prodMk measurable_id))).add
        (measurable_const.mul (measurable_const.indicator hI))
  have hl : MeasurableSet {p : (Ω × Bool) × (Ω × Bool) | p.1.2 = true} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_const
  have hr : MeasurableSet {p : (Ω × Bool) × (Ω × Bool) | p.2.2 = true} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const
  have hraw : Measurable (fun p : (Ω × Bool) × (Ω × Bool) =>
      charge Y I x y (markedPoint p.1) (markedPoint p.2)) := by
    have he : (fun p : (Ω × Bool) × (Ω × Bool) =>
        charge Y I x y (markedPoint p.1) (markedPoint p.2)) =
        fun p => if p.1.2 = true then (if p.2.2 = true then 0
          else Y x p.2.1 + Y y p.2.1 + Y x y * I.indicator (fun _ => 1) p.2.1)
        else (if p.2.2 = true then Y x p.1.1 + Y y p.1.1 +
          Y x y * I.indicator (fun _ => 1) p.1.1 else Y p.1.1 p.2.1) := by
      funext p
      exact rawMarkedCharge_eq Y I x y p.1 p.2
    rw [he]
    exact Measurable.ite hl
      (Measurable.ite hr measurable_const (hrow.comp (measurable_fst.comp measurable_snd)))
      (Measurable.ite hr (hrow.comp (measurable_fst.comp measurable_fst))
        (hY.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_fst.comp measurable_snd))))
  exact Measurable.ite
    (measurableSet_eq_fun (measurable_markedAdjacency A hA x y) measurable_const)
    hraw measurable_const
omit [MeasurableSpace Ω] in
theorem markedCharge_bound (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (I : Set Ω)
    (B : ℝ) (hB : 0 ≤ B) (hY : ∀ x y, ‖Y x y‖ ≤ B) (x y : Ω) (z w : Ω × Bool) :
    ‖markedCharge A Y I x y z w‖ ≤ 3 * B := by
  have hrow (a : Ω) : ‖Y x a + Y y a + Y x y * I.indicator (fun _ => 1) a‖ ≤ 3 * B := by
    have hi : ‖Y x y * I.indicator (fun _ => (1 : ℝ)) a‖ ≤ B := by
      by_cases ha : a ∈ I
      · simpa only [indicator_of_mem ha, mul_one] using hY x y
      · simpa only [indicator_of_notMem ha, mul_zero, norm_zero] using hB
    exact (norm_add_le _ _).trans (by linarith [norm_add_le (Y x a) (Y y a), hY x a, hY y a])
  unfold markedCharge
  split_ifs
  · rw [rawMarkedCharge_eq]
    split_ifs
    · simpa only [norm_zero] using (show 0 ≤ 3 * B by positivity)
    · exact hrow _
    · exact hrow _
    · exact (hY _ _).trans (by linarith)
  · simpa only [norm_zero] using (show 0 ≤ 3 * B by positivity)
omit [MeasurableSpace Ω] in
theorem markedCharge_zero_of_nonedge (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (I : Set Ω) (x y : Ω) (z w : Ω × Bool) (h : markedAdjacency A x y z w = false) :
    markedCharge A Y I x y z w = 0 := by
  simp only [markedCharge, h, Bool.false_eq_true, ite_false]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem ae_copy_objective_le_densityLimit
    (A : Ω → Ω → Bool) (hsym : ∀ x y, A x y = A y x)
    (hA : Measurable (Function.uncurry A)) (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (hYsym : ∀ x y, Y x y = Y y x)
    (I : Set Ω) (hI : MeasurableSet I) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ x y, ‖Y x y‖ ≤ B)
    (hindependent : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ I → A p.1 p.2 = false)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n) :
    ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = true → 0 ≤ Y p.1 p.2 → ∀ t : unitInterval,
      FiniteCappedSamplingCost.physicalObjective (CappedModel.universalMeasure μ t)
          (markedCharge A Y I p.1 p.2) ≤
        FractionalGraph.densityLimit (FiniteCappedSamplingCost.physicalDensity
          (CappedModel.universalMeasure μ t) (markedAdjacency A p.1 p.2)) := by
  filter_upwards [ae_all_marked_feasibleOrder A hsym Y I
    (Eventually.of_forall (fun p => hYsym p.1 p.2)) hindependent hfull] with p hp hxy hq t
  exact FiniteCappedSamplingCost.physicalObjective_le_densityLimit_of_bounded_full_scalar_tests
    _ (markedAdjacency_symm A hsym p.1 p.2) (measurable_markedAdjacency A hA p.1 p.2)
    _ (measurable_markedCharge A hA Y hY I hI p.1 p.2) (3 * B)
    (fun z => markedCharge_bound A Y I B hB hbound p.1 p.2 z.1 z.2)
    (Eventually.of_forall (fun z => markedCharge_symm A hsym Y hYsym I p.1 p.2 z.1 z.2))
    (Eventually.of_forall (fun z => markedCharge_zero_of_nonedge A Y I p.1 p.2 z.1 z.2))
    (hp hxy hq t)
end Erdos1017.IndependentAtomCopy
end
end
-- IndependentAtomCopyReweight
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.IndependentAtomCopy
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem ae_all_marked_feasibleOrder_ac
    (A : Ω → Ω → Bool) (hsym : ∀ x y, A x y = A y x)
    (Y : Ω → Ω → ℝ) (I : Set Ω)
    (hYsym : ∀ᵐ p ∂μ.prod μ, Y p.1 p.2 = Y p.2 p.1)
    (hI : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ I → A p.1 p.2 = false)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n) :
    ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = true → 0 ≤ Y p.1 p.2 →
      ∀ (ν : Measure Ω) [IsProbabilityMeasure ν], ν ≪ μ → ∀ t : unitInterval, ∀ n,
        FiniteArity.FeasibleOrder (CappedModel.universalMeasure ν t)
          (markedAdjacency A p.1 p.2) (markedCharge A Y I p.1 p.2) n := by
  filter_upwards [ae_all_copy_root_tests A hsym Y I hYsym hI hfull] with p hp hxy hq
  intro ν _ hν t n
  have hsub := FiniteArity.ae_all_subtuples μ n n
    (fun _ v => FiniteArity.TupleClique A v →
      (∀ i, A p.1 (v i) = true ∧ A p.2 (v i) = true) →
      FiniteArity.tupleCharge (charge Y I p.1 p.2)
        (Fin.cons none (fun i => some (v i))) ≤ 1)
    (fun k _ => (hp k).mono (fun v hv => hv hxy hq))
  have hac := DecoratedKernel.pi_absolutelyContinuous hν n
  have hmp := measurePreserving_pi (fun _ : Fin n => CappedModel.universalMeasure ν t)
    (fun _ => ν) (fun _ => CappedModel.universal_fst_measurePreserving (μ := ν) t)
  filter_upwards [hmp.quasiMeasurePreserving.ae (hac.ae_le (hfull n)),
    hmp.quasiMeasurePreserving.ae (hac.ae_le hsub)] with v hv hs
  apply marked_tuple_test A Y I p.1 p.2 v hv
  intro k e
  have hk : k ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective
  exact hs k hk e
theorem ae_copy_objective_le_densityLimit_ac
    (A : Ω → Ω → Bool) (hsym : ∀ x y, A x y = A y x)
    (hA : Measurable (Function.uncurry A)) (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (hYsym : ∀ x y, Y x y = Y y x)
    (I : Set Ω) (hI : MeasurableSet I) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ x y, ‖Y x y‖ ≤ B)
    (hindependent : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ I → A p.1 p.2 = false)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n) :
    ∀ᵐ p ∂μ.prod μ, A p.1 p.2 = true → 0 ≤ Y p.1 p.2 →
      ∀ (ν : Measure Ω) [IsProbabilityMeasure ν], ν ≪ μ → ∀ t : unitInterval,
        FiniteCappedSamplingCost.physicalObjective (CappedModel.universalMeasure ν t)
            (markedCharge A Y I p.1 p.2) ≤
          FractionalGraph.densityLimit (FiniteCappedSamplingCost.physicalDensity
            (CappedModel.universalMeasure ν t) (markedAdjacency A p.1 p.2)) := by
  filter_upwards [ae_all_marked_feasibleOrder_ac A hsym Y I
    (Eventually.of_forall (fun p => hYsym p.1 p.2)) hindependent hfull] with p hp hxy hq
  intro ν _ hν t
  exact FiniteCappedSamplingCost.physicalObjective_le_densityLimit_of_bounded_full_scalar_tests
    _ (markedAdjacency_symm A hsym p.1 p.2) (measurable_markedAdjacency A hA p.1 p.2)
    _ (measurable_markedCharge A hA Y hY I hI p.1 p.2) (3 * B)
    (fun z => markedCharge_bound A Y I B hB hbound p.1 p.2 z.1 z.2)
    (Eventually.of_forall (fun z => markedCharge_symm A hsym Y hYsym I p.1 p.2 z.1 z.2))
    (Eventually.of_forall (fun z => markedCharge_zero_of_nonedge A Y I p.1 p.2 z.1 z.2))
    (hp hxy hq ν hν t)
end Erdos1017.IndependentAtomCopy
end
end
-- SelectedRootRows
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
def rootNeighborhood (S : SelectedHighLowStructure W m) (r : S.I) : Set Ω :=
  {x | S.ρ x ≠ r.val ∧ 0 < r.val x}
def rootChargeRow (S : SelectedHighLowStructure W m) (r : S.I) (y : Ω) : ℝ :=
  ∫ x, PhysicalRepresentative.charge W m x y
    ∂ProbabilityTheory.cond μ {x | S.ρ x = r.val}
theorem measurableSet_rootNeighborhood (S : SelectedHighLowStructure W m) (r : S.I) :
    MeasurableSet (S.rootNeighborhood r) :=
  (S.hfibers r.val r.property).1.compl.inter
    (measurableSet_lt (measurable_const (a := (0 : ℝ))) (Lp.stronglyMeasurable r.val).measurable)
theorem rootNeighborhood_disjoint (S : SelectedHighLowStructure W m) (r : S.I) :
    Disjoint {x | S.ρ x = r.val} (S.rootNeighborhood r) :=
  Set.disjoint_left.mpr (fun _ hx hy => hy.1 hx)
private theorem ae_pair_of_restricted_rows (I : Set Ω) (hI : MeasurableSet I)
    (F : Ω → Ω → ℝ) (hF : Measurable (Function.uncurry F))
    (f : Ω → ℝ) (hf : Measurable f)
    (hrows : ∀ᵐ x ∂μ.restrict I, F x =ᵐ[μ] f) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → F p.1 p.2 = f p.2 := by
  have hset : MeasurableSet {p : Ω × Ω | p.1 ∈ I → F p.1 p.2 = f p.2} := by
    have hs := (hI.preimage measurable_fst).compl.union
      (measurableSet_eq_fun hF (hf.comp measurable_snd))
    convert hs using 1
    ext p
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]
    tauto
  apply (Measure.ae_prod_iff_ae_ae hset).mpr
  filter_upwards [(ae_restrict_iff' hI).mp hrows] with x hx
  by_cases hi : x ∈ I
  · exact (hx hi).mono (fun _ hy _ => hy)
  · exact Eventually.of_forall (fun _ h => False.elim (hi h))
theorem measurable_rootChargeRow (S : SelectedHighLowStructure W m) (r : S.I) :
    Measurable (S.rootChargeRow r) :=
  (PhysicalRepresentative.measurable_charge W m).stronglyMeasurable.integral_prod_left'.measurable
theorem rootChargeRow_mem_Icc (S : SelectedHighLowStructure W m) (r : S.I) (y : Ω) :
    S.rootChargeRow r y ∈ Icc (-3 : ℝ) 1 := by
  have hpos := (S.hfibers r.val r.property).2.1
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ {x | S.ρ x = r.val}) :=
    ProbabilityTheory.cond_isProbabilityMeasure hpos.ne'
  have hi : Integrable (fun x => PhysicalRepresentative.charge W m x y)
      (ProbabilityTheory.cond μ {x | S.ρ x = r.val}) :=
    Integrable.of_bound
      ((PhysicalRepresentative.measurable_charge W m).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable 3
      (Eventually.of_forall (fun x => by
        simpa only [Real.norm_eq_abs] using PhysicalRepresentative.charge_bound W m x y))
  constructor
  · simpa [rootChargeRow] using integral_mono_ae (integrable_const (-3 : ℝ)) hi
      (Eventually.of_forall (fun x => (PhysicalRepresentative.charge_mem_Icc W m x y).1))
  · simpa [rootChargeRow] using integral_mono_ae hi (integrable_const (1 : ℝ))
      (Eventually.of_forall (fun x => (PhysicalRepresentative.charge_mem_Icc W m x y).2))
theorem root_row_zero_on_fiber (S : SelectedHighLowStructure W m) (r : S.I) :
    (r.val : Ω → ℝ) =ᵐ[μ.restrict {x | S.ρ x = r.val}] fun _ => 0 := by
  obtain ⟨q, _, hrq, _, hzero, _⟩ := (S.hfibers r.val r.property).2.2.2.internal
  have hq : q = 0 := hzero.mp (S.hfibers r.val r.property).2.2.1
  simpa only [hq] using hrq
theorem ae_rootNeighborhood_iff (S : SelectedHighLowStructure W m) (r : S.I) :
    ∀ᵐ x ∂μ, x ∈ S.rootNeighborhood r ↔ 0 < r.val x := by
  filter_upwards [(ae_restrict_iff' (S.hfibers r.val r.property).1).mp
    (S.root_row_zero_on_fiber r)] with x hx
  by_cases hxr : S.ρ x = r.val
  · simp [rootNeighborhood, hxr, hx hxr]
  · simp [rootNeighborhood, hxr]
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem ae_root_adjacency (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      (PhysicalRepresentative.adjacency W m p.1 p.2 = true ↔ p.2 ∈ S.rootNeighborhood r) := by
  let a : Ω → ℝ := fun x => if 0 < r.val x then 1 else 0
  have ha : Measurable a := Measurable.ite
    (measurableSet_lt measurable_const (Lp.stronglyMeasurable r.val).measurable)
    measurable_const measurable_const
  have hrows : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, adjacencyKernel W x =ᵐ[μ] a :=
    (S.hfibers r.val r.property).2.2.2.rows.mono (fun _ hx => hx.2.1)
  have hmeas : Measurable (Function.uncurry (adjacencyKernel W)) :=
    (W.stronglyMeasurable_moment
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable).measurable
  have hp := ae_pair_of_restricted_rows _ (S.hfibers r.val r.property).1
    (adjacencyKernel W) hmeas a ha hrows
  have hs := hW.strict_gap_structure hd hgap
  filter_upwards [hp, PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support,
    Measure.quasiMeasurePreserving_snd.ae (S.ae_rootNeighborhood_iff r)] with p hp hg hn hi
  have heq := (hg.symm.trans (hp hi))
  change (if PhysicalRepresentative.adjacency W m p.1 p.2 = true then (1 : ℝ) else 0) =
    (if 0 < r.val p.2 then 1 else 0) at heq
  have hb : PhysicalRepresentative.adjacency W m p.1 p.2 = true ↔ 0 < r.val p.2 := by
    cases hA : PhysicalRepresentative.adjacency W m p.1 p.2 <;>
      by_cases hr : 0 < r.val p.2 <;> simp_all
  exact hb.trans hn.symm
theorem ae_root_charge (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      PhysicalRepresentative.charge W m p.1 p.2 = S.rootChargeRow r p.2 := by
  let I := {x | S.ρ x = r.val}
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  let a : Ω → ℝ := fun x => if 0 < r.val x then 1 else 0
  let f : Ω → ℝ := fun x => r.val x + m * a x
  have ha : Measurable a := Measurable.ite
    (measurableSet_lt measurable_const (Lp.stronglyMeasurable r.val).measurable)
    measurable_const measurable_const
  have hf : Measurable f := (Lp.stronglyMeasurable r.val).measurable.add
    (measurable_const.mul ha)
  have hrows : ∀ᵐ x ∂μ.restrict I, chargeKernel W x =ᵐ[μ] f :=
    (S.hfibers r.val r.property).2.2.2.rows.mono (fun _ hx => hx.2.2)
  have hmeas : Measurable (Function.uncurry (chargeKernel W)) :=
    (W.stronglyMeasurable_moment
      CappedColor.continuous_charge.measurable.stronglyMeasurable).measurable
  have hp := ae_pair_of_restricted_rows I hI (chargeKernel W) hmeas f hf hrows
  have hs := hW.strict_gap_structure hd hgap
  have hphysical : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I →
      PhysicalRepresentative.charge W m p.1 p.2 = f p.2 := by
    filter_upwards [hp, PhysicalRepresentative.charge_ae_eq W m hs.strict_support] with p hp hy hi
    exact hy.trans (hp hi)
  have hrestricted : ∀ᵐ p ∂(μ.restrict I).prod μ,
      PhysicalRepresentative.charge W m p.1 p.2 = f p.2 := by
    filter_upwards [(ae_mono (Measure.prod_mono Measure.restrict_le_self le_rfl)) hphysical,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hI)] with p hp hi
    exact hp hi
  let σ := ProbabilityTheory.cond μ I
  have : IsProbabilityMeasure σ :=
    ProbabilityTheory.cond_isProbabilityMeasure (S.hfibers r.val r.property).2.1.ne'
  have hσ : σ ≪ μ.restrict I := Measure.smul_absolutelyContinuous
  have hconditioned : ∀ᵐ p ∂σ.prod μ,
      PhysicalRepresentative.charge W m p.1 p.2 = f p.2 :=
    (hσ.prod Measure.AbsolutelyContinuous.rfl).ae_le hrestricted
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := σ)).quasiMeasurePreserving.ae
    hconditioned
  have hmean : ∀ᵐ y ∂μ, S.rootChargeRow r y = f y := by
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with y hy
    change ∀ᵐ x ∂σ, PhysicalRepresentative.charge W m x y = f y at hy
    change (∫ x, PhysicalRepresentative.charge W m x y ∂σ) = f y
    rw [integral_congr_ae hy]
    simp
  filter_upwards [hphysical, Measure.quasiMeasurePreserving_snd.ae hmean] with p hp hy hi
  exact (hp hi).trans hy.symm
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedAtomCopy
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem ae_root_fiber_physical_independent (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 = r.val →
      PhysicalRepresentative.adjacency W m p.1 p.2 = false := by
  filter_upwards [S.ae_root_adjacency r hW hd hgap] with p hp hx hy
  apply Bool.eq_false_iff.mpr
  intro htrue
  exact ((hp hx).mp htrue).1 hy
theorem ae_atom_copy_full_tests (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ p ∂μ.prod μ,
      PhysicalRepresentative.adjacency W m p.1 p.2 = true →
      0 ≤ PhysicalRepresentative.charge W m p.1 p.2 →
      ∀ t : unitInterval, ∀ n,
        FiniteArity.FeasibleOrder (universalMeasure μ t)
          (IndependentAtomCopy.markedAdjacency (PhysicalRepresentative.adjacency W m) p.1 p.2)
          (IndependentAtomCopy.markedCharge (PhysicalRepresentative.adjacency W m)
            (PhysicalRepresentative.charge W m) {x | S.ρ x = r.val} p.1 p.2) n := by
  exact IndependentAtomCopy.ae_all_marked_feasibleOrder
    (PhysicalRepresentative.adjacency W m) (PhysicalRepresentative.adjacency_symm W m)
    (PhysicalRepresentative.charge W m) {x | S.ρ x = r.val}
    (Eventually.of_forall (fun p => PhysicalRepresentative.charge_symm W m p.1 p.2))
    (S.ae_root_fiber_physical_independent r hW hd hgap)
    (PhysicalRepresentative.full_feasible W hW.full m
      (hW.strict_gap_structure hd hgap).strict_support hW.deterministic)
theorem ae_atom_copy_objective_le_densityLimit (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ p ∂μ.prod μ,
      PhysicalRepresentative.adjacency W m p.1 p.2 = true →
      0 ≤ PhysicalRepresentative.charge W m p.1 p.2 → ∀ t : unitInterval,
      FiniteCappedSamplingCost.physicalObjective (universalMeasure μ t)
          (IndependentAtomCopy.markedCharge (PhysicalRepresentative.adjacency W m)
            (PhysicalRepresentative.charge W m) {x | S.ρ x = r.val} p.1 p.2) ≤
        FractionalGraph.densityLimit (FiniteCappedSamplingCost.physicalDensity
          (universalMeasure μ t)
          (IndependentAtomCopy.markedAdjacency
            (PhysicalRepresentative.adjacency W m) p.1 p.2)) := by
  exact IndependentAtomCopy.ae_copy_objective_le_densityLimit
    (PhysicalRepresentative.adjacency W m) (PhysicalRepresentative.adjacency_symm W m)
    (PhysicalRepresentative.measurable_adjacency W m) (PhysicalRepresentative.charge W m)
    (PhysicalRepresentative.measurable_charge W m) (PhysicalRepresentative.charge_symm W m)
    {x | S.ρ x = r.val} (S.hfibers r.val r.property).1 3 (by norm_num)
    (PhysicalRepresentative.charge_bound W m)
    (S.ae_root_fiber_physical_independent r hW hd hgap)
    (PhysicalRepresentative.full_feasible W hW.full m
      (hW.strict_gap_structure hd hgap).strict_support hW.deterministic)
theorem ae_atom_copy_objective_le_densityLimit_ac (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ p ∂μ.prod μ,
      PhysicalRepresentative.adjacency W m p.1 p.2 = true →
      0 ≤ PhysicalRepresentative.charge W m p.1 p.2 →
      ∀ (ν : Measure Ω) [IsProbabilityMeasure ν], ν ≪ μ → ∀ t : unitInterval,
        FiniteCappedSamplingCost.physicalObjective (universalMeasure ν t)
            (IndependentAtomCopy.markedCharge (PhysicalRepresentative.adjacency W m)
              (PhysicalRepresentative.charge W m) {x | S.ρ x = r.val} p.1 p.2) ≤
          FractionalGraph.densityLimit (FiniteCappedSamplingCost.physicalDensity
            (universalMeasure ν t)
            (IndependentAtomCopy.markedAdjacency
              (PhysicalRepresentative.adjacency W m) p.1 p.2)) := by
  exact IndependentAtomCopy.ae_copy_objective_le_densityLimit_ac
    (PhysicalRepresentative.adjacency W m) (PhysicalRepresentative.adjacency_symm W m)
    (PhysicalRepresentative.measurable_adjacency W m) (PhysicalRepresentative.charge W m)
    (PhysicalRepresentative.measurable_charge W m) (PhysicalRepresentative.charge_symm W m)
    {x | S.ρ x = r.val} (S.hfibers r.val r.property).1 3 (by norm_num)
    (PhysicalRepresentative.charge_bound W m)
    (S.ae_root_fiber_physical_independent r hW hd hgap)
    (PhysicalRepresentative.full_feasible W hW.full m
      (hW.strict_gap_structure hd hgap).strict_support hW.deterministic)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- IndependentAtomCopyValues
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
namespace Erdos1017.IndependentAtomCopy
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def extension (K : Ω × Ω → ℝ) (f : Ω → ℝ) (z w : Ω × Bool) : ℝ :=
  if z.2 = true then (if w.2 = true then 0 else f w.1)
  else (if w.2 = true then f z.1 else K (z.1, w.1))
theorem integral_extension_coins (t : unitInterval) (a b k : ℝ) :
    (∫ c : Bool × Bool,
      if c.1 = true then (if c.2 = true then 0 else b)
      else (if c.2 = true then a else k)
      ∂(bernoulliMeasure true false t).prod (bernoulliMeasure true false t)) =
      (t : ℝ) * (1 - (t : ℝ)) * (a + b) + (1 - (t : ℝ)) ^ 2 * k := by
  rw [integral_prod _ Integrable.of_finite]
  simp only [integral_bernoulliMeasure, Bool.false_eq_true, ite_false, ite_true, smul_eq_mul]
  ring
theorem integral_extension (t : unitInterval) (K : Ω × Ω → ℝ) (f : Ω → ℝ)
    (hK : StronglyMeasurable K) (hf : StronglyMeasurable f)
    (B F : ℝ) (hB : ∀ p, ‖K p‖ ≤ B) (hF : ∀ x, ‖f x‖ ≤ F) :
    (∫ p, extension K f p.1 p.2
      ∂(CappedModel.universalMeasure μ t).prod (CappedModel.universalMeasure μ t)) =
      (1 - (t : ℝ)) ^ 2 * (∫ p, K p ∂μ.prod μ) +
        2 * (t : ℝ) * (1 - (t : ℝ)) * ∫ x, f x ∂μ := by
  let J : (Ω × Ω) × (Bool × Bool) → ℝ := fun p =>
    if p.2.1 = true then (if p.2.2 = true then 0 else f p.1.2)
    else (if p.2.2 = true then f p.1.1 else K p.1)
  have hl : MeasurableSet {p : (Ω × Ω) × (Bool × Bool) | p.2.1 = true} :=
    measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const
  have hr : MeasurableSet {p : (Ω × Ω) × (Bool × Bool) | p.2.2 = true} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const
  have hJ : StronglyMeasurable J := (Measurable.ite hl
    (Measurable.ite hr measurable_const (hf.measurable.comp (measurable_snd.comp measurable_fst)))
    (Measurable.ite hr (hf.measurable.comp (measurable_fst.comp measurable_fst))
      (hK.measurable.comp measurable_fst))).stronglyMeasurable
  have hi : Integrable J
      ((μ.prod μ).prod ((bernoulliMeasure true false t).prod (bernoulliMeasure true false t))) := by
    apply Integrable.of_bound hJ.aestronglyMeasurable (max 0 (max B F))
    filter_upwards with p
    dsimp only [J]
    split_ifs
    · simpa only [norm_zero] using le_max_left 0 (max B F)
    · exact (hF _).trans ((le_max_right B F).trans (le_max_right 0 _))
    · exact (hF _).trans ((le_max_right B F).trans (le_max_right 0 _))
    · exact (hB _).trans ((le_max_left B F).trans (le_max_right 0 _))
  have hmap := integral_map_of_stronglyMeasurable
    (μ := (CappedModel.universalMeasure μ t).prod (CappedModel.universalMeasure μ t))
    (CappedModel.universal_pair_shuffle (μ := μ) t).measurable hJ
  rw [(CappedModel.universal_pair_shuffle (μ := μ) t).map_eq] at hmap
  change (∫ p, J ((p.1.1, p.2.1), (p.1.2, p.2.2))
    ∂(CappedModel.universalMeasure μ t).prod (CappedModel.universalMeasure μ t)) = _
  rw [← hmap, integral_prod _ hi]
  change (∫ p : Ω × Ω, ∫ c : Bool × Bool,
    if c.1 = true then (if c.2 = true then 0 else f p.2)
    else (if c.2 = true then f p.1 else K p)
      ∂(bernoulliMeasure true false t).prod (bernoulliMeasure true false t) ∂μ.prod μ) = _
  simp_rw [integral_extension_coins]
  have hKi : Integrable K (μ.prod μ) := Integrable.of_bound hK.aestronglyMeasurable B
    (Eventually.of_forall hB)
  have hfi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable F
    (Eventually.of_forall hF)
  have hfst : Integrable (fun p : Ω × Ω => f p.1) (μ.prod μ) := hfi.comp_fst μ
  have hsnd : Integrable (fun p : Ω × Ω => f p.2) (μ.prod μ) := hfi.comp_snd μ
  have hsum : Integrable (fun p : Ω × Ω => f p.1 + f p.2) (μ.prod μ) := hfst.add hsnd
  rw [integral_add (hsum.const_mul _) (hKi.const_mul _),
    integral_const_mul, integral_const_mul, integral_add hfst hsnd,
    integral_fun_fst, integral_fun_snd]
  simp only [probReal_univ, one_smul]
  ring
def rowCharge (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (I : Set Ω) (x y z : Ω) : ℝ :=
  if (A x z && A y z) = true then Y x z + Y y z + Y x y * I.indicator (fun _ => 1) z else 0
def rowAdjacency (A : Ω → Ω → Bool) (x y z : Ω) : ℝ :=
  if (A x z && A y z) = true then 1 else 0
omit [MeasurableSpace Ω] in
theorem markedCharge_eq_extension (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (I : Set Ω) (x y : Ω) (hzero : ∀ z w, A z w = false → Y z w = 0)
    (z w : Ω × Bool) :
    markedCharge A Y I x y z w = extension (Function.uncurry Y) (rowCharge A Y I x y) z w := by
  cases hz : z.2 <;> cases hw : w.2 <;>
    simp only [markedCharge, markedAdjacency, markedPoint, hz, hw,
      Bool.false_eq_true, ite_false, ite_true, charge, adjacency, extension, rowCharge]
  cases ha : A z.1 w.1
  · simp only [Bool.false_eq_true, ite_false, hzero _ _ ha, Function.uncurry_apply_pair]
  · simp only [ite_true, Function.uncurry_apply_pair]
omit [MeasurableSpace Ω] in
theorem markedAdjacency_eq_extension (A : Ω → Ω → Bool) (x y : Ω) (z w : Ω × Bool) :
    (if markedAdjacency A x y z w = true then (1 : ℝ) else 0) =
      extension (fun p => if A p.1 p.2 = true then 1 else 0) (rowAdjacency A x y) z w := by
  cases hz : z.2 <;> cases hw : w.2 <;>
    simp only [markedAdjacency, markedPoint, hz, hw, Bool.false_eq_true, ite_false, ite_true,
      adjacency, extension, rowAdjacency]
theorem measurable_rowCharge (A : Ω → Ω → Bool) (hA : Measurable (Function.uncurry A))
    (Y : Ω → Ω → ℝ) (hY : Measurable (Function.uncurry Y))
    (I : Set Ω) (hI : MeasurableSet I) (x y : Ω) : Measurable (rowCharge A Y I x y) := by
  have he : Measurable (fun z : Ω => ((x, true), (z, false))) :=
    measurable_const.prodMk (measurable_id.prodMk measurable_const)
  have hm := (measurable_markedCharge A hA Y hY I hI x y).comp he
  change Measurable (fun z => markedCharge A Y I x y (x, true) (z, false)) at hm
  change Measurable (fun z =>
    if (A x z && A y z) = true then Y x z + Y y z + Y x y * I.indicator (fun _ => 1) z else 0)
  simpa only [Function.uncurry_apply_pair, markedCharge, markedAdjacency, markedPoint,
    Bool.false_eq_true,
    ite_true, ite_false, adjacency, charge, rowCharge] using hm
theorem measurable_rowAdjacency (A : Ω → Ω → Bool) (hA : Measurable (Function.uncurry A))
    (x y : Ω) : Measurable (rowAdjacency A x y) := by
  have he : Measurable (fun z : Ω => ((x, true), (z, false))) :=
    measurable_const.prodMk (measurable_id.prodMk measurable_const)
  have hm := (measurable_markedAdjacency A hA x y).comp he
  change Measurable (fun z => markedAdjacency A x y (x, true) (z, false)) at hm
  have h : Measurable (fun z : Ω =>
      if markedAdjacency A x y (x, true) (z, false) = true then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_eq_fun hm measurable_const)
    (measurable_const (a := (1 : ℝ))) (measurable_const (a := (0 : ℝ)))
  change Measurable (fun z => if (A x z && A y z) = true then (1 : ℝ) else 0)
  simpa only [markedAdjacency, markedPoint, Bool.false_eq_true,
    ite_true, ite_false, adjacency, rowAdjacency] using h
omit [MeasurableSpace Ω] in
theorem rowCharge_bound (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ) (I : Set Ω)
    (B : ℝ) (hB : 0 ≤ B) (hY : ∀ x y, ‖Y x y‖ ≤ B) (x y z : Ω) :
    ‖rowCharge A Y I x y z‖ ≤ 3 * B := by
  simpa only [markedCharge, markedAdjacency, markedPoint, Bool.false_eq_true,
    ite_true, ite_false, adjacency, charge, rowCharge] using
    markedCharge_bound A Y I B hB hY x y (x, true) (z, false)
theorem density_marked (A : Ω → Ω → Bool) (hA : Measurable (Function.uncurry A))
    (x y : Ω) (t : unitInterval) :
    FiniteCappedSamplingCost.physicalDensity (CappedModel.universalMeasure μ t)
        (markedAdjacency A x y) =
      (1 - (t : ℝ)) ^ 2 * FiniteCappedSamplingCost.physicalDensity μ A +
        (t : ℝ) * (1 - (t : ℝ)) * ∫ z, rowAdjacency A x y z ∂μ := by
  unfold FiniteCappedSamplingCost.physicalDensity
  simp_rw [markedAdjacency_eq_extension]
  have hK : StronglyMeasurable (fun p : Ω × Ω => if A p.1 p.2 = true then (1 : ℝ) else 0) :=
    (Measurable.ite (measurableSet_eq_fun hA measurable_const)
      measurable_const measurable_const).stronglyMeasurable
  rw [integral_extension (μ := μ) t _ _ hK
    (measurable_rowAdjacency A hA x y).stronglyMeasurable 1 1
    (fun p => by split_ifs <;> norm_num) (fun z => by
      unfold rowAdjacency
      split_ifs <;> norm_num)]
  ring
theorem objective_marked (A : Ω → Ω → Bool) (hA : Measurable (Function.uncurry A))
    (Y : Ω → Ω → ℝ) (hY : Measurable (Function.uncurry Y))
    (I : Set Ω) (hI : MeasurableSet I) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ x y, ‖Y x y‖ ≤ B) (x y : Ω)
    (hzero : ∀ z w, A z w = false → Y z w = 0) (t : unitInterval) :
    FiniteCappedSamplingCost.physicalObjective (CappedModel.universalMeasure μ t)
        (markedCharge A Y I x y) =
      (1 - (t : ℝ)) ^ 2 * FiniteCappedSamplingCost.physicalObjective μ Y +
        (t : ℝ) * (1 - (t : ℝ)) * ∫ z, rowCharge A Y I x y z ∂μ := by
  unfold FiniteCappedSamplingCost.physicalObjective
  simp_rw [markedCharge_eq_extension A Y I x y hzero]
  rw [integral_extension t _ _ hY.stronglyMeasurable
    (measurable_rowCharge A hA Y hY I hI x y).stronglyMeasurable B (3 * B)
    (fun p => hbound p.1 p.2) (rowCharge_bound A Y I B hB hbound x y)]
  dsimp only [Function.uncurry]
  ring
theorem density_marked_mass (A : Ω → Ω → Bool) (hA : Measurable (Function.uncurry A))
    (x y : Ω) (τ : ℝ) (hτ : 0 ≤ τ) :
    FiniteCappedSamplingCost.physicalDensity
        (CappedModel.universalMeasure μ (CappedModel.universalFraction τ hτ))
        (markedAdjacency A x y) =
      (FiniteCappedSamplingCost.physicalDensity μ A + τ * ∫ z, rowAdjacency A x y z ∂μ) /
        (1 + τ) ^ 2 := by
  rw [density_marked A hA]
  simp only [CappedModel.universalFraction]
  field_simp [show 1 + τ ≠ 0 by linarith]
  ring
theorem objective_marked_mass (A : Ω → Ω → Bool) (hA : Measurable (Function.uncurry A))
    (Y : Ω → Ω → ℝ) (hY : Measurable (Function.uncurry Y))
    (I : Set Ω) (hI : MeasurableSet I) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ x y, ‖Y x y‖ ≤ B) (x y : Ω)
    (hzero : ∀ z w, A z w = false → Y z w = 0) (τ : ℝ) (hτ : 0 ≤ τ) :
    FiniteCappedSamplingCost.physicalObjective
        (CappedModel.universalMeasure μ (CappedModel.universalFraction τ hτ))
        (markedCharge A Y I x y) =
      (FiniteCappedSamplingCost.physicalObjective μ Y + τ * ∫ z, rowCharge A Y I x y z ∂μ) /
        (1 + τ) ^ 2 := by
  rw [objective_marked A hA Y hY I hI B hB hbound x y hzero]
  simp only [CappedModel.universalFraction]
  field_simp [show 1 + τ ≠ 0 by linarith]
  ring
end Erdos1017.IndependentAtomCopy
end
end
-- CopyWeightExpansion
section
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem vertexWeight_curve_ae (u : Variation.WeightDirections μ) (s : ℝ) :
    Variation.vertexWeight (s • u) =ᵐ[μ]
      fun x => 1 + s * Variation.directionToL2 u x := by
  change (Lp.const 2 μ (1 : ℝ) + Variation.directionToL2 (s • u) : Lp ℝ 2 μ) =ᵐ[μ] _
  rw [map_smul]
  filter_upwards [Lp.coeFn_add (Lp.const 2 μ (1 : ℝ)) (s • Variation.directionToL2 u),
    Lp.coeFn_const 2 μ (1 : ℝ), Lp.coeFn_smul s (Variation.directionToL2 u)]
    with x ha hc hs
  rw [ha]
  change (Lp.const 2 μ (1 : ℝ)) x + (s • Variation.directionToL2 u) x = _
  rw [hc, hs]
  rfl
theorem integral_vertexWeight_curve (u : Variation.WeightDirections μ) (s : ℝ)
    (hs : ‖s • u‖ < 1) (f : Ω → ℝ) (hf : StronglyMeasurable f)
    (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) :
    (∫ x, f x ∂weightedMeasure (μ := μ) (Variation.vertexWeight (s • u))) =
      (∫ x, f x ∂μ) + s * ∫ x, f x * Variation.directionToL2 u x ∂μ := by
  rw [integral_weightedMeasure_real _ (Lp.aestronglyMeasurable _).aemeasurable
    (Variation.vertexWeight_nonnegative _ hs)]
  have hi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall hB)
  have hu : Integrable (fun x => f x * Variation.directionToL2 u x) μ :=
    ((Lp.memLp (Variation.directionToL2 u)).integrable (by norm_num)).bdd_mul
      hf.aestronglyMeasurable (Eventually.of_forall hB)
  have he : (fun x => Variation.vertexWeight (s • u) x * f x) =ᵐ[μ]
      fun x => f x + s * (f x * Variation.directionToL2 u x) := by
    filter_upwards [vertexWeight_curve_ae u s] with x hx
    rw [hx]
    ring
  rw [integral_congr_ae he, integral_add hi (hu.const_mul _), integral_const_mul]
theorem physicalDensity_vertexWeight_curve (W : Model Ω μ) (m : ℝ)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0)
    (u : Variation.WeightDirections μ) (s : ℝ) (hs : ‖s • u‖ < 1) :
    FiniteCappedSamplingCost.physicalDensity
        (weightedMeasure (μ := μ) (Variation.vertexWeight (s • u)))
        (PhysicalRepresentative.adjacency W m) = density W +
      (Variation.weightFirstVariation (adjacencyOperator W) u * s +
        Variation.weightSecondVariation (adjacencyOperator W) u u * s ^ 2) / 2 := by
  let ν := weightedMeasure (μ := μ) (Variation.vertexWeight (s • u))
  have : IsProbabilityMeasure ν := weightedMeasure_probability
    ((Lp.memLp (Variation.vertexWeight (s • u))).integrable (by norm_num))
    (Variation.vertexWeight_nonnegative _ hs) (Variation.vertexWeight_integral _)
  have hac : ν.prod ν ≪ μ.prod μ :=
    (withDensity_absolutelyContinuous _ _).prod (withDensity_absolutelyContinuous _ _)
  have he : FiniteCappedSamplingCost.physicalDensity ν (PhysicalRepresentative.adjacency W m) =
      density (reweight W (s • u) hs) := by
    unfold FiniteCappedSamplingCost.physicalDensity density
    congr 1
    apply integral_congr_ae
    filter_upwards [hac.ae_le (PhysicalRepresentative.adjacency_moment_ae_eq W m hsupport)]
      with p hp
    exact hp.symm
  rw [he, density_reweight]
  change Variation.weightedPairIntegral (adjacencyKernel W)
    (Variation.vertexWeight (s • u)) / 2 = _
  rw [weighted_adjacency_eq,
    Variation.weight_curve_expansion _ (adjacencyOperator_symmetric W), adjacency_constant_inner]
  unfold density
  ring
theorem physicalObjective_vertexWeight_curve (W : Model Ω μ) (m : ℝ)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if 0 < shiftedMoment W m p then 1 else 0)
    (u : Variation.WeightDirections μ) (s : ℝ) (hs : ‖s • u‖ < 1) :
    FiniteCappedSamplingCost.physicalObjective
        (weightedMeasure (μ := μ) (Variation.vertexWeight (s • u)))
        (PhysicalRepresentative.charge W m) = objective W +
      (Variation.weightFirstVariation (chargeOperator W) u * s +
        Variation.weightSecondVariation (chargeOperator W) u u * s ^ 2) / 2 := by
  let ν := weightedMeasure (μ := μ) (Variation.vertexWeight (s • u))
  have : IsProbabilityMeasure ν := weightedMeasure_probability
    ((Lp.memLp (Variation.vertexWeight (s • u))).integrable (by norm_num))
    (Variation.vertexWeight_nonnegative _ hs) (Variation.vertexWeight_integral _)
  have hac : ν.prod ν ≪ μ.prod μ :=
    (withDensity_absolutelyContinuous _ _).prod (withDensity_absolutelyContinuous _ _)
  have he : FiniteCappedSamplingCost.physicalObjective ν (PhysicalRepresentative.charge W m) =
      objective (reweight W (s • u) hs) := by
    unfold FiniteCappedSamplingCost.physicalObjective objective
    congr 1
    apply integral_congr_ae
    filter_upwards [hac.ae_le (PhysicalRepresentative.charge_ae_eq W m hsupport)] with p hp
    exact hp
  rw [he, objective_reweight]
  change Variation.weightedPairIntegral (chargeKernel W)
    (Variation.vertexWeight (s • u)) / 2 = _
  rw [weighted_charge_eq,
    Variation.weight_curve_expansion _ (chargeOperator_symmetric W), charge_constant_inner]
  unfold objective
  ring
end Erdos1017.CappedModel
end
end
-- CopyMassCorrection
section
noncomputable section
open Filter
open scoped Topology
namespace Erdos1017.Variation
def copyMassCorrectionFactor (a a₂ b c d t : ℝ) : ℝ :=
  correctionFactor (a + a₂ * t ^ 2) (b + c * t ^ 2) 0 d t
set_option maxHeartbeats 1600000 in
theorem copyMassCorrectionFactor_continuousAt_zero (a a₂ b c d : ℝ) (hb : 0 < b) :
    ContinuousAt (copyMassCorrectionFactor a a₂ b c d) 0 := by
  let z := fun t : ℝ => b+c*t^2+2*0*t +
    Real.sqrt ((b+c*t^2+2*0*t)^2-4*d*(a+a₂*t^2)*t^2)
  have hc : ContinuousAt z 0 := by unfold z; fun_prop
  have hn : z 0 ≠ 0 := by
    simp only [z,mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, Real.sqrt_sq hb.le]
    linarith
  have ht : ContinuousAt (fun t : ℝ => -2*(a+a₂*t^2)) 0 := by fun_prop
  exact ht.div hc hn
theorem copyMassCorrectionFactor_solves_eventually (a a₂ b c d : ℝ) (hb : 0 < b) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      a * t ^ 2 + a₂ * t ^ 4 +
        (b + c * t ^ 2) * (t ^ 2 * copyMassCorrectionFactor a a₂ b c d t) +
        d * (t ^ 2 * copyMassCorrectionFactor a a₂ b c d t) ^ 2 = 0 := by
  have hdisc : Continuous (fun t : ℝ =>
      (b + c * t ^ 2) ^ 2 - 4 * d * (a + a₂ * t ^ 2) * t ^ 2) := by fun_prop
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ),
      0 < (b + c * t ^ 2) ^ 2 - 4 * d * (a + a₂ * t ^ 2) * t ^ 2 :=
    hdisc.continuousAt.eventually (lt_mem_nhds (by simpa using sq_pos_of_pos hb))
  have hden : Continuous (fun t : ℝ => b + c * t ^ 2 +
      Real.sqrt ((b + c * t ^ 2) ^ 2 - 4 * d * (a + a₂ * t ^ 2) * t ^ 2)) := by fun_prop
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), b + c * t ^ 2 +
      Real.sqrt ((b + c * t ^ 2) ^ 2 - 4 * d * (a + a₂ * t ^ 2) * t ^ 2) ≠ 0 := by
    apply hden.continuousAt.eventually_ne
    simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0),
      sub_zero, Real.sqrt_sq hb.le]
    linarith
  filter_upwards [hd, hn] with t ht hne
  have hs := Real.sq_sqrt ht.le
  have he : a * t ^ 2 + a₂ * t ^ 4 = (a + a₂ * t ^ 2) * t ^ 2 := by ring
  rw [he]
  dsimp only [copyMassCorrectionFactor, correctionFactor]
  simp only [mul_zero, zero_mul, add_zero]
  generalize hr : Real.sqrt ((b + c * t ^ 2) ^ 2 - 4 * d * (a + a₂ * t ^ 2) * t ^ 2) = r
    at hs hne ⊢
  generalize hq : b + c * t ^ 2 = q at hs hne ⊢
  generalize hv : a + a₂ * t ^ 2 = v at hs hne ⊢
  field_simp [hne]
  linear_combination v * t ^ 2 * hs
theorem copy_mass_sign_of_local_max
    (a a₂ b c d A A₂ B C D m : ℝ) (hb : 0 < b) (hB : B = m * b)
    (ε : ℝ) (hε : 0 < ε)
    (hmax : ∀ τ s : ℝ, 0 ≤ τ → τ < ε → |s| < ε →
      a * τ + a₂ * τ ^ 2 + (b + c * τ) * s + d * s ^ 2 = 0 →
      A * τ + A₂ * τ ^ 2 + (B + C * τ) * s + D * s ^ 2 ≤ 0) : A - m * a ≤ 0 := by
  let k := copyMassCorrectionFactor a a₂ b c d
  have hk : ContinuousAt k 0 := copyMassCorrectionFactor_continuousAt_zero a a₂ b c d hb
  have hτ : ContinuousAt (fun t : ℝ => t ^ 2) 0 := by fun_prop
  have hs : ContinuousAt (fun t : ℝ => t ^ 2 * k t) 0 := by fun_prop
  have hsmallτ : ∀ᶠ t in 𝓝 (0 : ℝ), t ^ 2 < ε :=
    hτ.eventually (gt_mem_nhds (by simpa using hε))
  have hsmalls : ∀ᶠ t in 𝓝 (0 : ℝ), |t ^ 2 * k t| < ε :=
    hs.abs.eventually (gt_mem_nhds (by simpa using hε))
  let H : ℝ → ℝ := fun t => (A - m * a) + (A₂ - m * a₂) * t ^ 2 +
    (C - m * c) * t ^ 2 * k t + (D - m * d) * t ^ 2 * (k t) ^ 2
  have hH : ContinuousAt H 0 := by dsimp only [H]; fun_prop
  have hlim : Tendsto H (𝓝[>] 0) (𝓝 (A - m * a)) := by
    simpa [H] using hH.tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,
    hsmallτ.filter_mono nhdsWithin_le_nhds, hsmalls.filter_mono nhdsWithin_le_nhds,
    (copyMassCorrectionFactor_solves_eventually a a₂ b c d hb).filter_mono nhdsWithin_le_nhds]
    with t ht hsmallτ hsmalls hroot
  have hcost := hmax (t ^ 2) (t ^ 2 * k t) (sq_nonneg t) hsmallτ hsmalls
    (by convert hroot using 1; ring)
  have hmul : t ^ 2 * H t ≤ 0 := by
    dsimp only [H]
    rw [hB] at hcost
    linear_combination hcost - m * hroot
  exact nonpos_of_mul_nonpos_right hmul (sq_pos_of_pos ht)
end Erdos1017.Variation
end
end
-- SelectedAtomCopyVariation
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical RealInnerProductSpace
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem ae_atom_copy_shifted_row_le_stationary (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ p ∂μ.prod μ,
      PhysicalRepresentative.adjacency W m p.1 p.2 = true →
      0 ≤ PhysicalRepresentative.charge W m p.1 p.2 →
      (∫ z, IndependentAtomCopy.rowCharge (PhysicalRepresentative.adjacency W m)
        (PhysicalRepresentative.charge W m) {x | S.ρ x = r.val} p.1 p.2 z ∂μ) -
        m * (∫ z, IndependentAtomCopy.rowAdjacency
          (PhysicalRepresentative.adjacency W m) p.1 p.2 z ∂μ) ≤ 2 * (c - m * d) := by
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let I := {x | S.ρ x = r.val}
  have hA := PhysicalRepresentative.measurable_adjacency W m
  have hY := PhysicalRepresentative.measurable_charge W m
  have hI := (S.hfibers r.val r.property).1
  have hbound := PhysicalRepresentative.charge_bound W m
  have hzero := PhysicalRepresentative.charge_zero_of_nonedge W m
  have hstructure := hW.strict_gap_structure hd hgap
  obtain ⟨u, hu⟩ : ∃ u : Variation.WeightDirections μ,
      0 < Variation.weightFirstVariation (adjacencyOperator W) u := by
    have hex : ∃ u, Variation.weightFirstVariation (adjacencyOperator W) u ≠ 0 := by
      by_contra h
      push Not at h
      exact hstructure.regular (LinearMap.ext h)
    obtain ⟨u, hu⟩ := hex
    rcases lt_or_gt_of_ne hu with hu | hu
    · exact ⟨-u, by simpa using neg_pos.mpr hu⟩
    · exact ⟨u, hu⟩
  have hm := firstVariation_identity_of_shifted_zero W m
    (shiftedFirstVariation_zero_of_stationary W m (2 * (c - m * d)) hW.stationary)
  have hmfirst := LinearMap.congr_fun hm u
  simp only [LinearMap.smul_apply, smul_eq_mul] at hmfirst
  let ε := 1 / (‖u‖ + 1)
  have hε : 0 < ε := div_pos (by norm_num) (by positivity)
  have hεeq : ε * (‖u‖ + 1) = 1 := div_mul_cancel₀ _ (by positivity)
  filter_upwards [S.ae_atom_copy_objective_le_densityLimit_ac r hW hd hgap]
    with p hp hxy hq
  let arow := IndependentAtomCopy.rowAdjacency A p.1 p.2
  let yrow := IndependentAtomCopy.rowCharge A Y I p.1 p.2
  have ha : StronglyMeasurable arow :=
    (IndependentAtomCopy.measurable_rowAdjacency A hA p.1 p.2).stronglyMeasurable
  have hy : StronglyMeasurable yrow :=
    (IndependentAtomCopy.measurable_rowCharge A hA Y hY I hI p.1 p.2).stronglyMeasurable
  have habound : ∀ z, ‖arow z‖ ≤ 1 := by
    intro z
    dsimp only [arow, IndependentAtomCopy.rowAdjacency]
    split_ifs <;> norm_num
  have hybound : ∀ z, ‖yrow z‖ ≤ 9 := by
    intro z
    simpa only [show (3 : ℝ) * 3 = 9 by norm_num] using
      IndependentAtomCopy.rowCharge_bound A Y I 3 (by norm_num) hbound p.1 p.2 z
  let a := (∫ z, arow z ∂μ) - 2 * d
  let b := Variation.weightFirstVariation (adjacencyOperator W) u / 2
  let b₂ := Variation.weightSecondVariation (adjacencyOperator W) u u / 2
  let a₁ := ∫ z, arow z * Variation.directionToL2 u z ∂μ
  let C := (∫ z, yrow z ∂μ) - 2 * c
  let B := Variation.weightFirstVariation (chargeOperator W) u / 2
  let B₂ := Variation.weightSecondVariation (chargeOperator W) u u / 2
  let C₁ := ∫ z, yrow z * Variation.directionToL2 u z ∂μ
  have hsign : C - m * a ≤ 0 := by
    apply Variation.copy_mass_sign_of_local_max a (-d) b a₁ b₂ C (-c) B C₁ B₂ m
      (by dsimp only [b]; linarith) (by dsimp only [B, b]; linarith) ε hε
    intro τ s hτ hτε hs hroot
    have hnorm : ‖s • u‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hmul := mul_le_mul_of_nonneg_right hs.le (norm_nonneg u)
      nlinarith [norm_nonneg u]
    let ν := weightedMeasure (μ := μ) (Variation.vertexWeight (s • u))
    let : IsProbabilityMeasure ν := weightedMeasure_probability
      ((Lp.memLp (Variation.vertexWeight (s • u))).integrable (by norm_num))
      (Variation.vertexWeight_nonnegative _ hnorm) (Variation.vertexWeight_integral _)
    have hac : ν ≪ μ := withDensity_absolutelyContinuous _ _
    have hden := IndependentAtomCopy.density_marked_mass (μ := ν) A hA p.1 p.2 τ hτ
    have hcost := IndependentAtomCopy.objective_marked_mass (μ := ν)
      A hA Y hY I hI 3 (by norm_num) hbound p.1 p.2 hzero τ hτ
    have hdold := physicalDensity_vertexWeight_curve W m hstructure.strict_support u s hnorm
    have hcold := physicalObjective_vertexWeight_curve W m hstructure.strict_support u s hnorm
    have harow := integral_vertexWeight_curve u s hnorm arow ha 1 habound
    have hyrow := integral_vertexWeight_curve u s hnorm yrow hy 9 hybound
    rw [hW.density_eq] at hdold
    rw [hW.objective_eq] at hcold
    change FiniteCappedSamplingCost.physicalDensity ν A = _ at hdold
    change FiniteCappedSamplingCost.physicalObjective ν Y = _ at hcold
    change (∫ z, arow z ∂ν) = _ at harow
    change (∫ z, yrow z ∂ν) = _ at hyrow
    change FiniteCappedSamplingCost.physicalDensity _ _ =
      (FiniteCappedSamplingCost.physicalDensity ν A + τ * ∫ z, arow z ∂ν) / (1 + τ) ^ 2 at hden
    change FiniteCappedSamplingCost.physicalObjective _ _ =
      (FiniteCappedSamplingCost.physicalObjective ν Y + τ * ∫ z, yrow z ∂ν) / (1 + τ) ^ 2 at hcost
    rw [hdold, harow] at hden
    rw [hcold, hyrow] at hcost
    have hdeneq : FiniteCappedSamplingCost.physicalDensity
        (universalMeasure ν (universalFraction τ hτ))
        (IndependentAtomCopy.markedAdjacency A p.1 p.2) = d := by
      rw [hden]
      apply (div_eq_iff (by positivity : (1 + τ) ^ 2 ≠ 0)).mpr
      dsimp only [a, b, b₂, a₁] at hroot
      nlinarith only [hroot]
    have hmax := hp hxy hq ν hac (universalFraction τ hτ)
    change FiniteCappedSamplingCost.physicalObjective _
      (IndependentAtomCopy.markedCharge A Y I p.1 p.2) ≤ _ at hmax
    rw [hdeneq, ← hW.optimal, hcost] at hmax
    have hmul := (div_le_iff₀ (by positivity : 0 < (1 + τ) ^ 2)).mp hmax
    dsimp only [C, B, B₂, C₁]
    nlinarith only [hmul]
  change (∫ z, yrow z ∂μ) - m * (∫ z, arow z ∂μ) ≤ _
  dsimp only [C, a] at hsign
  linarith
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- TwoCenterPhysicalSlack
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators ENNReal
namespace Erdos1017.TwoCenterPhysicalSlack
open PhysicalPrimal PhysicalCliqueRepresentative
variable {Ω : Type*} [MeasurableSpace Ω]
theorem graphDemand_fst_le_of_mass_le_one (η : Measure Ω) [IsFiniteMeasure η]
    (hη : η univ ≤ 1) (E : Set (Ω × Ω)) : (graphDemand η E).fst ≤ η := by
  calc
    (graphDemand η E).fst ≤ (η.prod η).fst := Measure.fst_mono Measure.restrict_le_self
    _ = η univ • η := Measure.map_fst_prod
    _ ≤ η := by
      intro A
      change η univ * η A ≤ η A
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hη (show (0 : ℝ≥0∞) ≤ η A from zero_le)
def singletonResidual (η : Measure Ω) (E : Set (Ω × Ω)) : Measure Ω :=
  η - (graphDemand η E).fst
theorem singletonResidual_add_fst (η : Measure Ω) [IsFiniteMeasure η]
    (hη : η univ ≤ 1) (E : Set (Ω × Ω)) :
    singletonResidual η E + (graphDemand η E).fst = η := by
  have : IsFiniteMeasure (graphDemand η E) := inferInstanceAs (IsFiniteMeasure ((η.prod η).restrict E))
  have : IsFiniteMeasure (graphDemand η E).fst :=
    inferInstanceAs (IsFiniteMeasure ((graphDemand η E).map Prod.fst))
  exact Measure.sub_add_cancel_of_le (graphDemand_fst_le_of_mass_le_one η hη E)
instance singletonResidual_finite (η : Measure Ω) [IsFiniteMeasure η] (E : Set (Ω × Ω)) :
    IsFiniteMeasure (singletonResidual η E) := inferInstanceAs (IsFiniteMeasure (η - _))
theorem singletonResidual_absolutelyContinuous (η : Measure Ω) (E : Set (Ω × Ω)) :
    singletonResidual η E ≪ η := Measure.absolutelyContinuous_of_le Measure.sub_le
def bareProbability (η : Measure Ω) (E : Set (Ω × Ω)) : ℝ :=
  1 - η.real univ + (graphDemand η E).real univ / 2
theorem bareProbability_lower_bound (η : Measure Ω) (E : Set (Ω × Ω)) :
    1 - η.real univ ≤ bareProbability η E := by
  dsimp only [bareProbability]
  linarith [measureReal_nonneg (μ := graphDemand η E) (s := univ)]
theorem bareProbability_nonnegative (η : Measure Ω) [IsFiniteMeasure η]
    (hη : η univ ≤ 1) (E : Set (Ω × Ω)) : 0 ≤ bareProbability η E := by
  have hr : η.real univ ≤ 1 := by
    exact (ENNReal.toReal_le_toReal (measure_ne_top η _) (by norm_num)).mpr hη
  exact (sub_nonneg.mpr hr).trans (bareProbability_lower_bound η E)
theorem freshLaw_mass {n : ℕ} (ν : Measure Ω) [IsProbabilityMeasure ν]
    (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ] : (freshLaw ν ρ).real univ = ρ.real univ := by
  simp only [freshLaw, measureReal_def, Measure.map_apply measurable_cons MeasurableSet.univ, preimage_univ]
  rw [← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul]
theorem freshLaw_coordinate_zero {n : ℕ} (ν : Measure Ω)
    (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ] :
    (freshLaw ν ρ).map (fun v => v 0) = ρ univ • ν := by
  rw [freshLaw, Measure.map_map (measurable_pi_apply (0 : Fin (n + 1))) measurable_cons]
  change (ν.prod ρ).map Prod.fst = _
  exact Measure.map_fst_prod
theorem freshLaw_coordinate_succ {n : ℕ} (ν : Measure Ω) [IsProbabilityMeasure ν]
    (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ] (i : Fin n) :
    (freshLaw ν ρ).map (fun v => v i.succ) = ρ.map (fun v => v i) := by
  rw [freshLaw, Measure.map_map (measurable_pi_apply i.succ) measurable_cons]
  change (ν.prod ρ).map ((fun v : Fin n → Ω => v i) ∘ Prod.snd) = _
  rw [← Measure.map_map (measurable_pi_apply i) measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul]
theorem firstOccupation_freshLaw {n : ℕ} (ν : Measure Ω) [IsProbabilityMeasure ν]
    (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ] :
    orderFirstOccupation (n + 1) (freshLaw ν ρ) = ρ univ • ν + orderFirstOccupation n ρ := by
  rw [orderFirstOccupation, Fin.sum_univ_succ, freshLaw_coordinate_zero]
  simp_rw [freshLaw_coordinate_succ]
  rfl
private theorem prod_finsetSum {ι : Type*} [Fintype ι]
    (ν : Measure Ω) [SFinite ν] (η : ι → Measure Ω) [∀ i, SFinite (η i)] :
    ν.prod (∑ i, η i) = ∑ i, ν.prod (η i) := by
  rw [← Measure.sum_fintype, Measure.prod_sum_right, Measure.sum_fintype]
theorem occupation_freshLaw {n : ℕ} (ν : Measure Ω) [IsProbabilityMeasure ν]
    (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ] :
    orderOccupation (n + 1) (freshLaw ν ρ) = orderOccupation n ρ +
      ν.prod (orderFirstOccupation n ρ) + (ν.prod (orderFirstOccupation n ρ)).map Prod.swap := by
  have hreverse (j : Fin n) :
      (freshLaw ν ρ).map (fun v => (v j.succ, v 0)) =
        (ν.prod (ρ.map (fun v => v j))).map Prod.swap := by
    rw [← freshLaw_pair_zero_succ ν ρ j]
    exact (Measure.map_map measurable_swap
      ((measurable_pi_apply (0 : Fin (n + 1))).prodMk (measurable_pi_apply j.succ))).symm
  have hz (j : Fin n) : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
  rw [orderOccupation_eq_sum]
  simp only [Fin.sum_univ_succ, ne_eq, not_true_eq_false, ite_false,
    hz, Fin.succ_ne_zero, not_false_eq_true, ite_true, zero_add,
    Fin.succ_inj, freshLaw_pair_succ_succ, freshLaw_pair_zero_succ, hreverse,
    Finset.sum_add_distrib]
  rw [← prod_finsetSum ν (fun j => ρ.map (fun v => v j))]
  rw [← Measure.map_finset_sum measurable_swap.aemeasurable,
    ← prod_finsetSum ν (fun j => ρ.map (fun v => v j))]
  rw [orderOccupation_eq_sum, orderFirstOccupation]
  ac_rfl
instance graphDemand_finite (η : Measure Ω) [IsFiniteMeasure η] (E : Set (Ω × Ω)) :
    IsFiniteMeasure (graphDemand η E) := inferInstanceAs (IsFiniteMeasure ((η.prod η).restrict E))
instance graphDemand_fst_finite (η : Measure Ω) [IsFiniteMeasure η] (E : Set (Ω × Ω)) :
    IsFiniteMeasure (graphDemand η E).fst :=
  inferInstanceAs (IsFiniteMeasure ((graphDemand η E).map Prod.fst))
theorem graphDemand_swap (η : Measure Ω) [IsFiniteMeasure η] (E : Set (Ω × Ω))
    (hE : MeasurableSet E) (hsym : Prod.swap ⁻¹' E = E) :
    (graphDemand η E).map Prod.swap = graphDemand η E := by
  unfold graphDemand
  rw [← hsym, ← Measure.restrict_map measurable_swap hE, Measure.prod_swap]
  rw [hsym]
def singletonLaw (η : Measure Ω) : Measure (Fin 1 → Ω) :=
  η.map (fun x _ => x)
private theorem measurable_singletonTuple : Measurable (fun x : Ω => (fun _ : Fin 1 => x)) :=
  Measurable.of_eval (fun _ => measurable_id')
instance singletonLaw_finite (η : Measure Ω) [IsFiniteMeasure η] : IsFiniteMeasure (singletonLaw η) :=
  Measure.isFiniteMeasure_map _ _
theorem singletonLaw_mass (η : Measure Ω) : (singletonLaw η).real univ = η.real univ := by
  simp only [singletonLaw, measureReal_def, Measure.map_apply measurable_singletonTuple MeasurableSet.univ,
    preimage_univ]
theorem singletonLaw_firstOccupation (η : Measure Ω) :
    orderFirstOccupation 1 (singletonLaw η) = η := by
  rw [orderFirstOccupation, Fin.sum_univ_one, singletonLaw,
    Measure.map_map (measurable_pi_apply (0 : Fin 1)) measurable_singletonTuple]
  exact Measure.map_id
theorem singletonLaw_occupation (η : Measure Ω) : orderOccupation 1 (singletonLaw η) = 0 := by
  simp only [orderOccupation_eq_sum, Fin.sum_univ_one, ne_eq, not_true_eq_false, ite_false]
def pairLaw (η : Measure Ω) (E : Set (Ω × Ω)) : Measure (Fin 2 → Ω) :=
  edgeLaw ((2 : ℝ≥0∞)⁻¹ • graphDemand η E)
instance pairLaw_finite (η : Measure Ω) [IsFiniteMeasure η] (E : Set (Ω × Ω)) :
    IsFiniteMeasure (pairLaw η E) := by
  have : IsFiniteMeasure ((2 : ℝ≥0∞)⁻¹ • graphDemand η E) := Measure.smul_finite _ (by norm_num)
  exact Measure.isFiniteMeasure_map _ _
theorem pairLaw_occupation (η : Measure Ω) [IsFiniteMeasure η] (E : Set (Ω × Ω))
    (hE : MeasurableSet E) (hsym : Prod.swap ⁻¹' E = E) :
    orderOccupation 2 (pairLaw η E) = graphDemand η E := by
  rw [pairLaw, edgeLaw_occupation, Measure.map_smul _ measurable_swap.aemeasurable,
    graphDemand_swap η E hE hsym, ← add_smul]
  have hhalf : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  rw [hhalf, one_smul]
theorem pairLaw_firstOccupation (η : Measure Ω) [IsFiniteMeasure η] (E : Set (Ω × Ω))
    (hE : MeasurableSet E) (hsym : Prod.swap ⁻¹' E = E) :
    orderFirstOccupation 2 (pairLaw η E) = (graphDemand η E).fst := by
  have h := fst_orderOccupation 2 (pairLaw η E)
  rw [pairLaw_occupation η E hE hsym] at h
  simpa only [Nat.reduceSub, one_nsmul] using h.symm
theorem pairLaw_mass (η : Measure Ω) [IsFiniteMeasure η] (E : Set (Ω × Ω)) :
    (pairLaw η E).real univ = (graphDemand η E).real univ / 2 := by
  rw [pairLaw, edgeLaw_mass]
  simp only [measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring
theorem singletonResidual_mass (η : Measure Ω) [IsFiniteMeasure η] (hη : η univ ≤ 1)
    (E : Set (Ω × Ω)) :
    (singletonResidual η E).real univ = η.real univ - (graphDemand η E).real univ := by
  have h := congrArg (fun ν : Measure Ω => ν.real univ) (singletonResidual_add_fst η hη E)
  rw [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _)] at h
  have hfst : (graphDemand η E).fst.real univ = (graphDemand η E).real univ := by
    simp only [Measure.fst, measureReal_def, Measure.map_apply measurable_fst MeasurableSet.univ,
      preimage_univ]
  rw [hfst] at h
  linarith
def emptyLaw (η : Measure Ω) (E : Set (Ω × Ω)) : Measure (Fin 0 → Ω) :=
  ENNReal.ofReal (bareProbability η E) • Measure.dirac (fun i => Fin.elim0 i)
instance emptyLaw_finite (η : Measure Ω) (E : Set (Ω × Ω)) : IsFiniteMeasure (emptyLaw η E) :=
  Measure.smul_finite _ ENNReal.ofReal_ne_top
theorem emptyLaw_mass (η : Measure Ω) [IsFiniteMeasure η] (hη : η univ ≤ 1)
    (E : Set (Ω × Ω)) : (emptyLaw η E).real univ = bareProbability η E := by
  simp only [emptyLaw, measureReal_def, Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul, mul_one, ENNReal.toReal_ofReal (bareProbability_nonnegative η hη E)]
theorem emptyLaw_firstOccupation (η : Measure Ω) (E : Set (Ω × Ω)) :
    orderFirstOccupation 0 (emptyLaw η E) = 0 := by simp [orderFirstOccupation]
theorem emptyLaw_occupation (η : Measure Ω) (E : Set (Ω × Ω)) :
    orderOccupation 0 (emptyLaw η E) = 0 := by simp [orderOccupation_eq_sum]
def bodyLaw (η : Measure Ω) (E : Set (Ω × Ω)) : (j : Fin 3) → Measure (Fin j.val → Ω) :=
  Fin.cases (emptyLaw η E) (Fin.cases (singletonLaw (singletonResidual η E))
    (Fin.cases (pairLaw η E) (fun i => Fin.elim0 i)))
instance bodyLaw_finite (η : Measure Ω) [IsFiniteMeasure η] (E : Set (Ω × Ω)) (j : Fin 3) :
    IsFiniteMeasure (bodyLaw η E j) := by
  fin_cases j
  · exact inferInstanceAs (IsFiniteMeasure (emptyLaw η E))
  · exact inferInstanceAs (IsFiniteMeasure (singletonLaw (singletonResidual η E)))
  · exact inferInstanceAs (IsFiniteMeasure (pairLaw η E))
theorem bodyLaw_mass (η : Measure Ω) [IsFiniteMeasure η] (hη : η univ ≤ 1) (E : Set (Ω × Ω)) :
    (∑ j : Fin 3, (bodyLaw η E j).real univ) = 1 := by
  rw [Fin.sum_univ_three]
  change (emptyLaw η E).real univ + (singletonLaw (singletonResidual η E)).real univ +
    (pairLaw η E).real univ = 1
  rw [emptyLaw_mass η hη E, singletonLaw_mass, singletonResidual_mass η hη E, pairLaw_mass]
  dsimp only [bareProbability]
  ring
theorem bodyLaw_firstOccupation (η : Measure Ω) [IsFiniteMeasure η] (hη : η univ ≤ 1)
    (E : Set (Ω × Ω)) (hE : MeasurableSet E) (hsym : Prod.swap ⁻¹' E = E) :
    (∑ j : Fin 3, orderFirstOccupation j.val (bodyLaw η E j)) = η := by
  rw [Fin.sum_univ_three]
  change orderFirstOccupation 0 (emptyLaw η E) +
    orderFirstOccupation 1 (singletonLaw (singletonResidual η E)) + orderFirstOccupation 2 (pairLaw η E) = η
  rw [emptyLaw_firstOccupation, singletonLaw_firstOccupation, pairLaw_firstOccupation η E hE hsym,
    zero_add, singletonResidual_add_fst η hη E]
theorem bodyLaw_occupation (η : Measure Ω) [IsFiniteMeasure η]
    (E : Set (Ω × Ω)) (hE : MeasurableSet E) (hsym : Prod.swap ⁻¹' E = E) :
    (∑ j : Fin 3, orderOccupation j.val (bodyLaw η E j)) = graphDemand η E := by
  rw [Fin.sum_univ_three]
  change orderOccupation 0 (emptyLaw η E) +
    orderOccupation 1 (singletonLaw (singletonResidual η E)) + orderOccupation 2 (pairLaw η E) = _
  rw [emptyLaw_occupation, singletonLaw_occupation, pairLaw_occupation η E hE hsym, zero_add, zero_add]
theorem bodyLaw_mass_ennreal (η : Measure Ω) [IsFiniteMeasure η] (hη : η univ ≤ 1)
    (E : Set (Ω × Ω)) : (∑ j : Fin 3, bodyLaw η E j univ) = 1 := by
  have hfinite : (∑ j : Fin 3, bodyLaw η E j univ) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr (fun j _ => measure_ne_top (bodyLaw η E j) univ)
  apply (ENNReal.toReal_eq_toReal_iff' hfinite (by norm_num)).mp
  rw [ENNReal.toReal_sum (fun j _ => measure_ne_top (bodyLaw η E j) _), ENNReal.toReal_one]
  exact bodyLaw_mass η hη E
theorem firstOccupation_fresh_family {ι : Type*} [Fintype ι]
    (k : ι → ℕ) (ρ : ∀ j, Measure (Fin (k j) → Ω)) [∀ j, IsFiniteMeasure (ρ j)]
    (ν : Measure Ω) [IsProbabilityMeasure ν] :
    (∑ j, orderFirstOccupation (k j + 1) (freshLaw ν (ρ j))) =
      (∑ j, ρ j univ) • ν + ∑ j, orderFirstOccupation (k j) (ρ j) := by
  simp only [firstOccupation_freshLaw, Finset.sum_add_distrib, ← Finset.sum_smul]
instance orderFirstOccupation_finite {n : ℕ} (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ] :
    IsFiniteMeasure (orderFirstOccupation n ρ) := by
  unfold orderFirstOccupation
  infer_instance
theorem occupation_fresh_family {ι : Type*} [Fintype ι]
    (k : ι → ℕ) (ρ : ∀ j, Measure (Fin (k j) → Ω)) [∀ j, IsFiniteMeasure (ρ j)]
    (ν : Measure Ω) [IsProbabilityMeasure ν] :
    (∑ j, orderOccupation (k j + 1) (freshLaw ν (ρ j))) =
      (∑ j, orderOccupation (k j) (ρ j)) + ν.prod (∑ j, orderFirstOccupation (k j) (ρ j)) +
        (ν.prod (∑ j, orderFirstOccupation (k j) (ρ j))).map Prod.swap := by
  simp only [occupation_freshLaw, Finset.sum_add_distrib]
  rw [← prod_finsetSum ν (fun j => orderFirstOccupation (k j) (ρ j)),
    ← Measure.map_finset_sum measurable_swap.aemeasurable,
    ← prod_finsetSum ν (fun j => orderFirstOccupation (k j) (ρ j))]
def headParent (σ₁ σ₂ η : Measure Ω) (E : Set (Ω × Ω)) (j : Fin 3) :
    Measure (Fin (j.val + 2) → Ω) := freshLaw σ₁ (freshLaw σ₂ (bodyLaw η E j))
instance headParent_finite (σ₁ σ₂ η : Measure Ω) [IsFiniteMeasure σ₁] [IsFiniteMeasure σ₂]
    [IsFiniteMeasure η] (E : Set (Ω × Ω)) (j : Fin 3) : IsFiniteMeasure (headParent σ₁ σ₂ η E j) :=
  inferInstanceAs (IsFiniteMeasure (freshLaw σ₁ (freshLaw σ₂ (bodyLaw η E j))))
def laws (σ₁ σ₂ η : Measure Ω) (E : Set (Ω × Ω)) : Laws Ω :=
  assemble (fun j : Fin 3 => j.val + 2) (headParent σ₁ σ₂ η E)
instance laws_finite (σ₁ σ₂ η : Measure Ω) [IsFiniteMeasure σ₁] [IsFiniteMeasure σ₂]
    [IsFiniteMeasure η] (E : Set (Ω × Ω)) (n : ℕ) : IsFiniteMeasure (laws σ₁ σ₂ η E n) :=
  assemble_finite _ _ n
theorem headParent_mass (σ₁ σ₂ η : Measure Ω) [IsProbabilityMeasure σ₁]
    [IsProbabilityMeasure σ₂] [IsFiniteMeasure η] (E : Set (Ω × Ω)) (j : Fin 3) :
    (headParent σ₁ σ₂ η E j).real univ = (bodyLaw η E j).real univ := by
  rw [headParent, freshLaw_mass, freshLaw_mass]
theorem laws_cost (σ₁ σ₂ η : Measure Ω) [IsProbabilityMeasure σ₁] [IsProbabilityMeasure σ₂]
    [IsFiniteMeasure η] (hη : η univ ≤ 1) (E : Set (Ω × Ω)) : cost (laws σ₁ σ₂ η E) = 1 := by
  rw [laws, cost_assemble]
  simp_rw [headParent_mass]
  exact bodyLaw_mass η hη E
theorem laws_zero (σ₁ σ₂ η : Measure Ω) (E : Set (Ω × Ω)) : laws σ₁ σ₂ η E 0 = 0 := by
  unfold laws assemble
  apply Finset.sum_eq_zero
  intro j _
  exact singleOrder_ne (j.val + 2) 0 _ (by omega)
theorem laws_one (σ₁ σ₂ η : Measure Ω) (E : Set (Ω × Ω)) : laws σ₁ σ₂ η E 1 = 0 := by
  unfold laws assemble
  apply Finset.sum_eq_zero
  intro j _
  exact singleOrder_ne (j.val + 2) 1 _ (by omega)
def demand (σ₁ σ₂ η : Measure Ω) (E : Set (Ω × Ω)) : Measure (Ω × Ω) :=
  graphDemand η E + σ₁.prod σ₂ + σ₂.prod σ₁ + σ₁.prod η + η.prod σ₁ + σ₂.prod η + η.prod σ₂
theorem laws_occupation (σ₁ σ₂ η : Measure Ω) [IsProbabilityMeasure σ₁]
    [IsProbabilityMeasure σ₂] [IsFiniteMeasure η] (hη : η univ ≤ 1)
    (E : Set (Ω × Ω)) (hE : MeasurableSet E) (hsym : Prod.swap ⁻¹' E = E) :
    occupation (laws σ₁ σ₂ η E) = demand σ₁ σ₂ η E := by
  have hf : (∑ j : Fin 3, orderFirstOccupation (j.val + 1) (freshLaw σ₂ (bodyLaw η E j))) =
      σ₂ + η := by
    rw [firstOccupation_fresh_family (fun j : Fin 3 => j.val) (bodyLaw η E) σ₂,
      bodyLaw_mass_ennreal η hη E, one_smul, bodyLaw_firstOccupation η hη E hE hsym]
  have ho : (∑ j : Fin 3, orderOccupation (j.val + 1) (freshLaw σ₂ (bodyLaw η E j))) =
      graphDemand η E + σ₂.prod η + (σ₂.prod η).map Prod.swap := by
    rw [occupation_fresh_family (fun j : Fin 3 => j.val) (bodyLaw η E) σ₂,
      bodyLaw_occupation η E hE hsym, bodyLaw_firstOccupation η hη E hE hsym]
  rw [laws, occupation_assemble]
  change (∑ j : Fin 3, orderOccupation (j.val + 1 + 1)
    (freshLaw σ₁ (freshLaw σ₂ (bodyLaw η E j)))) = _
  rw [occupation_fresh_family (fun j : Fin 3 => j.val + 1)
    (fun j => freshLaw σ₂ (bodyLaw η E j)) σ₁, ho, hf,
    Measure.prod_add, Measure.map_add _ _ measurable_swap, Measure.prod_swap, Measure.prod_swap,
    Measure.prod_swap]
  unfold demand
  ac_rfl
theorem bareParent_le (σ₁ σ₂ η : Measure Ω) (E : Set (Ω × Ω)) :
    headParent σ₁ σ₂ η E 0 ≤ laws σ₁ σ₂ η E 2 := by
  change headParent σ₁ σ₂ η E 0 ≤ ∑ j : Fin 3,
    singleOrder (j.val + 2) (headParent σ₁ σ₂ η E j) 2
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun j : Fin 3 => singleOrder (j.val + 2) (headParent σ₁ σ₂ η E j) 2)
    (fun _ _ => by intro A; exact zero_le) (Finset.mem_univ (0 : Fin 3))
  simpa only [Fin.val_zero, Nat.zero_add, singleOrder_self] using h
theorem bareParent_occupation (σ₁ σ₂ η : Measure Ω) [IsProbabilityMeasure σ₁]
    [IsProbabilityMeasure σ₂] [IsFiniteMeasure η] (E : Set (Ω × Ω)) :
    orderOccupation 2 (headParent σ₁ σ₂ η E 0) =
      ENNReal.ofReal (bareProbability η E) • (σ₁.prod σ₂ + σ₂.prod σ₁) := by
  change orderOccupation (0 + 1 + 1) (freshLaw σ₁ (freshLaw σ₂ (emptyLaw η E))) = _
  rw [occupation_freshLaw, occupation_freshLaw, firstOccupation_freshLaw,
    emptyLaw_firstOccupation, emptyLaw_occupation]
  simp only [Measure.prod_zero, Measure.map_zero, add_zero, zero_add]
  have he : emptyLaw η E univ = ENNReal.ofReal (bareProbability η E) := by simp [emptyLaw]
  rw [he, Measure.prod_smul_right, Measure.map_smul _ measurable_swap.aemeasurable,
    Measure.prod_swap, smul_add]
theorem bareParent_mass (σ₁ σ₂ η : Measure Ω) [IsProbabilityMeasure σ₁]
    [IsProbabilityMeasure σ₂] [IsFiniteMeasure η] (hη : η univ ≤ 1) (E : Set (Ω × Ω)) :
    (headParent σ₁ σ₂ η E 0).real univ = bareProbability η E := by
  rw [headParent_mass]
  exact emptyLaw_mass η hη E
private theorem restrict_prod_reverse {σ τ : Measure Ω} [SFinite σ] [SFinite τ]
    {E : Set (Ω × Ω)} (hsym : Prod.swap ⁻¹' E = E) (h : ∀ᵐ p ∂σ.prod τ, p ∈ E) :
    ∀ᵐ p ∂τ.prod σ, p ∈ E := by
  have hswap := (Measure.measurePreserving_swap (μ := τ) (ν := σ)).quasiMeasurePreserving.ae h
  simpa only [← mem_preimage, hsym] using hswap
theorem graphDemand_two_heads (σ₁ σ₂ η : Measure Ω) [IsProbabilityMeasure σ₁]
    [IsProbabilityMeasure σ₂] [IsFiniteMeasure η] (E : Set (Ω × Ω))
    (hsym : Prod.swap ⁻¹' E = E)
    (h₁₁ : ∀ᵐ p ∂σ₁.prod σ₁, p ∉ E) (h₂₂ : ∀ᵐ p ∂σ₂.prod σ₂, p ∉ E)
    (h₁₂ : ∀ᵐ p ∂σ₁.prod σ₂, p ∈ E) (h₁R : ∀ᵐ p ∂σ₁.prod η, p ∈ E)
    (h₂R : ∀ᵐ p ∂σ₂.prod η, p ∈ E) :
    graphDemand (σ₁ + σ₂ + η) E = demand σ₁ σ₂ η E := by
  have hzero₁ : (σ₁.prod σ₁).restrict E = 0 :=
    Measure.restrict_eq_zero.mpr (compl_mem_ae_iff.mp h₁₁)
  have hzero₂ : (σ₂.prod σ₂).restrict E = 0 :=
    Measure.restrict_eq_zero.mpr (compl_mem_ae_iff.mp h₂₂)
  have h₂₁ := restrict_prod_reverse hsym h₁₂
  have hR₁ := restrict_prod_reverse hsym h₁R
  have hR₂ := restrict_prod_reverse hsym h₂R
  unfold graphDemand
  simp only [Measure.add_prod, Measure.prod_add, Measure.restrict_add]
  rw [hzero₁, hzero₂, Measure.restrict_eq_self_of_ae_mem h₁₂,
    Measure.restrict_eq_self_of_ae_mem h₂₁, Measure.restrict_eq_self_of_ae_mem h₁R,
    Measure.restrict_eq_self_of_ae_mem h₂R, Measure.restrict_eq_self_of_ae_mem hR₁,
    Measure.restrict_eq_self_of_ae_mem hR₂]
  unfold demand graphDemand
  ac_rfl
theorem laws_feasible (σ₁ σ₂ η : Measure Ω) [IsProbabilityMeasure σ₁]
    [IsProbabilityMeasure σ₂] [IsFiniteMeasure η] (hη : η univ ≤ 1)
    (E : Set (Ω × Ω)) (hE : MeasurableSet E) (hsym : Prod.swap ⁻¹' E = E)
    (h₁₁ : ∀ᵐ p ∂σ₁.prod σ₁, p ∉ E) (h₂₂ : ∀ᵐ p ∂σ₂.prod σ₂, p ∉ E)
    (h₁₂ : ∀ᵐ p ∂σ₁.prod σ₂, p ∈ E) (h₁R : ∀ᵐ p ∂σ₁.prod η, p ∈ E)
    (h₂R : ∀ᵐ p ∂σ₂.prod η, p ∈ E) :
    Feasible (fun x y => (x, y) ∈ E) (graphDemand (σ₁ + σ₂ + η) E) (laws σ₁ σ₂ η E) := by
  have hb : occupation (laws σ₁ σ₂ η E) = graphDemand (σ₁ + σ₂ + η) E := by
    rw [laws_occupation σ₁ σ₂ η hη E hE hsym,
      graphDemand_two_heads σ₁ σ₂ η E hsym h₁₁ h₂₂ h₁₂ h₁R h₂R]
  exact ⟨laws_zero σ₁ σ₂ η E, laws_one σ₁ σ₂ η E,
    fun n => ae_all_pairs_of_balance _ _ hb (fun p => p ∈ E) (ae_restrict_mem hE) n, hb⟩
def headPairMean (σ₁ σ₂ : Measure Ω) (Y : Ω × Ω → ℝ) : ℝ :=
  ((∫ p, Y p ∂σ₁.prod σ₂) + ∫ p, Y p ∂σ₂.prod σ₁) / 2
theorem objective_le_bare_slack (σ₁ σ₂ η : Measure Ω) [IsProbabilityMeasure σ₁]
    [IsProbabilityMeasure σ₂] [IsFiniteMeasure η] (hη : η univ ≤ 1)
    (E : Set (Ω × Ω)) (hE : MeasurableSet E) (hsym : Prod.swap ⁻¹' E = E)
    (Y : Ω × Ω → ℝ) (hY : Integrable Y (demand σ₁ σ₂ η E))
    (hY₁₂ : Integrable Y (σ₁.prod σ₂)) (hY₂₁ : Integrable Y (σ₂.prod σ₁))
    (htest : ∀ n, ∀ᵐ v ∂laws σ₁ σ₂ η E n, charge Y v ≤ 1) :
    (∫ p, Y p ∂demand σ₁ σ₂ η E) / 2 ≤
      1 - bareProbability η E * (1 - headPairMean σ₁ σ₂ Y) := by
  let ρ := laws σ₁ σ₂ η E
  let β : Measure (Fin 2 → Ω) := headParent σ₁ σ₂ η E 0
  have hb := laws_occupation σ₁ σ₂ η hη E hE hsym
  have : IsFiniteMeasure (demand σ₁ σ₂ η E) := by unfold demand; infer_instance
  have htotal : Integrable Y (occupation ρ) := by rw [hb]; exact hY
  have hi₂ := htotal.mono_measure (Measure.le_sum (fun n => orderOccupation n (ρ n)) 2)
  have hcharge₂ := integral_charge 2 (ρ 2) Y hi₂
  have hiβ : Integrable Y (orderOccupation 2 β) := by
    rw [bareParent_occupation σ₁ σ₂ η E]
    exact (hY₁₂.add_measure hY₂₁).smul_measure ENNReal.ofReal_ne_top
  have hchargeβ := integral_charge 2 β Y hiβ
  have hbare : (∫ v, 1 - charge Y v ∂β) =
      bareProbability η E * (1 - headPairMean σ₁ σ₂ Y) := by
    rw [integral_sub (integrable_const 1) hchargeβ.1, integral_const, smul_eq_mul, mul_one,
      hchargeβ.2, bareParent_mass σ₁ σ₂ η hη E, bareParent_occupation σ₁ σ₂ η E,
      integral_smul_measure, integral_add_measure hY₁₂ hY₂₁,
      ENNReal.toReal_ofReal (bareProbability_nonnegative η hη E)]
    dsimp only [headPairMean]
    ring
  have hnonneg : ∀ᵐ v ∂ρ 2, 0 ≤ 1 - charge Y v := (htest 2).mono (fun _ hv => sub_nonneg.mpr hv)
  have hle : β ≤ ρ 2 := bareParent_le σ₁ σ₂ η E
  have hmono := integral_mono_measure hle hnonneg
    ((integrable_const 1).sub hcharge₂.1)
  have hgap := integral_slack_le_gap ρ (demand σ₁ σ₂ η E) Y
    (laws_zero σ₁ σ₂ η E) (laws_one σ₁ σ₂ η E) hb hY htest 2
  have horder : (∫ v, 1 - charge Y v ∂ρ 2) =
      (ρ 2).real univ - (∫ p, Y p ∂orderOccupation 2 (ρ 2)) / 2 := by
    rw [integral_sub (integrable_const 1) hcharge₂.1, integral_const, smul_eq_mul, mul_one, hcharge₂.2]
  rw [hbare, horder] at hmono
  rw [laws_cost σ₁ σ₂ η hη E] at hgap
  linarith
end Erdos1017.TwoCenterPhysicalSlack
end
end
-- TwoCenterHeadPrice
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.TwoCenterHeadPrice
def bareProbability {m : ℕ} (p : Fin m → ℝ) : ℝ :=
  Selector.bernoulliWeight p (fun _ => false)
theorem bernoulli_quadratic_expectation {m : ℕ} (p : Fin m → ℝ) (D : Selector.Dual m)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    (∑ X : Selector.Selection m, Selector.bernoulliWeight p X * Selector.quadratic D X) =
      Selector.objective p D := by
  rw [← Selector.primal_dual_identity p (Selector.selectorWeight p)
    (Selector.bernoulli_selector_feasible p hp) D]
  apply Finset.sum_congr rfl
  intro X _
  by_cases hx : X = (fun _ => false)
  · simp only [hx, Selector.quadratic_empty, mul_zero]
  · simp only [Selector.selectorWeight, hx, ite_false]
theorem one_sub_sum_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) :
    1 - ∑ i ∈ s, p i ≤ ∏ i ∈ s, (1 - p i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hpi := hp i (Finset.mem_insert_self i s)
    have hps : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1 := fun j hj => hp j (Finset.mem_insert_of_mem hj)
    have hmul := mul_le_mul_of_nonneg_left (ih hps) (sub_nonneg.mpr hpi.2)
    have hsum := Finset.sum_nonneg (fun j hj => (hps j hj).1)
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    nlinarith [mul_nonneg hpi.1 hsum]
theorem bareProbability_lower_bound {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) : 1 - ∑ i, p i ≤ bareProbability p := by
  simpa only [bareProbability, Selector.bernoulliWeight, Bool.false_eq_true, ite_false] using
    one_sub_sum_le_prod Finset.univ p (fun i _ => hp i)
theorem quadratic_le_bare_slack {m : ℕ} (p : Fin m → ℝ) (D : Selector.Dual m)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (T : ℝ)
    (htest : ∀ X : Selector.Selection m, T + Selector.quadratic D X ≤ 1) :
    T + Selector.objective p D ≤ 1 - bareProbability p * (1 - T) := by
  have hpoint (X : Selector.Selection m) : T + Selector.quadratic D X ≤
      1 - (if X = (fun _ => false) then 1 - T else 0) := by
    by_cases hx : X = (fun _ => false)
    · simp only [hx, Selector.quadratic_empty, add_zero, ite_true]
      linarith
    · simpa only [hx, ite_false, sub_zero] using htest X
  have havg := Finset.sum_le_sum (fun X (_ : X ∈ (Finset.univ : Finset (Selector.Selection m))) =>
    mul_le_mul_of_nonneg_left (hpoint X) (Selector.bernoulliWeight_nonneg p hp X))
  have hl : (∑ X : Selector.Selection m,
      Selector.bernoulliWeight p X * (T + Selector.quadratic D X)) = T + Selector.objective p D := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, Selector.bernoulli_total, one_mul, bernoulli_quadratic_expectation p D hp]
  have hr : (∑ X : Selector.Selection m, Selector.bernoulliWeight p X *
      (1 - (if X = (fun _ => false) then 1 - T else 0))) =
      1 - bareProbability p * (1 - T) := by
    simp only [mul_sub, mul_one, mul_ite, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Selector.bernoulli_total, bareProbability]
  rwa [hl, hr] at havg
theorem quadratic_le_union_slack {m : ℕ} (p : Fin m → ℝ) (D : Selector.Dual m)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (T : ℝ)
    (htest : ∀ X : Selector.Selection m, T + Selector.quadratic D X ≤ 1) :
    T + Selector.objective p D ≤ 1 - (1 - ∑ i, p i) * (1 - T) := by
  have hT : T ≤ 1 := by simpa only [Selector.quadratic_empty, add_zero] using htest (fun _ => false)
  have hprod := mul_le_mul_of_nonneg_right (bareProbability_lower_bound p hp) (sub_nonneg.mpr hT)
  exact (quadratic_le_bare_slack p D hp T htest).trans (by linarith)
theorem one_third_lt_of_intercept {t δ γ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ)
    (hintercept : δ / 4 < γ) (hbudget : γ ≤ 2 * δ * t ^ 2) : 1 / 3 < t := by
  by_contra hn
  have ht3 : t ≤ 1 / 3 := le_of_not_gt hn
  have hsq : t ^ 2 ≤ 1 / 9 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsq hδ.le
  nlinarith
theorem head_price_lower_bound {t ell γ T : ℝ} (ht : 1 / 3 < t) (htop : t ≤ 1 / 2)
    (hell : ell < 1) (hT : T ≤ 1) (hintercept : (1 - ell) / 4 < γ)
    (hbudget : γ ≤ 2 * (1 - ell) * t ^ 2 - 2 * t * (3 * t - 1) * (1 - T)) :
    ell + 2 * γ ≤ T := by
  let δ := 1 - ell
  let e := 1 - T
  have hδ : 0 < δ := sub_pos.mpr hell
  have he : 0 ≤ e := sub_nonneg.mpr hT
  have htpos : 0 < t := by linarith
  have hfactor : 0 < t * (3 * t - 1) := mul_pos htpos (by linarith)
  have hsmall : e < δ / 2 := by
    by_contra hn
    have heδ : δ / 2 ≤ e := le_of_not_gt hn
    have hmul := mul_le_mul_of_nonneg_left heδ hfactor.le
    have hquad : t - t ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hδquad := mul_le_mul_of_nonneg_left hquad hδ.le
    change (δ / 4 < γ) at hintercept
    change γ ≤ 2 * δ * t ^ 2 - 2 * t * (3 * t - 1) * e at hbudget
    nlinarith
  have hcoef : 0 < 2 * (δ - 3 * e) * (1 / 2 + t) + 2 * e := by
    by_cases hc : 0 ≤ δ - 3 * e
    · have hm := mul_nonneg hc (show 0 ≤ 1 / 2 + t by linarith)
      nlinarith
    · have hc : δ - 3 * e < 0 := lt_of_not_ge hc
      have hm := mul_nonneg (neg_pos.mpr hc).le (show 0 ≤ 1 / 2 - t by linarith)
      nlinarith
  have hmul := mul_nonneg (show 0 ≤ 1 / 2 - t by linarith) hcoef.le
  change γ ≤ 2 * δ * t ^ 2 - 2 * t * (3 * t - 1) * e at hbudget
  dsimp only [δ, e] at *
  nlinarith
end Erdos1017.TwoCenterHeadPrice
end
end
