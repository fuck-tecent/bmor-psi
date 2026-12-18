import Conjectures.Erdos.P82.Part021

section MartonFile30
open Real MeasureTheory
open scoped ENNReal NNReal Topology ProbabilityTheory
namespace ProbabilityTheory.Kernel
variable {T T' T'' G : Type} [MeasurableSpace T] [MeasurableSpace T'] [MeasurableSpace T'']
  [MeasurableSpace G] [AddCommGroup G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable
def rdistm (μ ν : Measure G) : ℝ := (ProbabilityTheory.measureEntropy ((μ.prod ν).map (fun x ↦ x.1 - x.2))) - (ProbabilityTheory.measureEntropy μ)/2 - (ProbabilityTheory.measureEntropy ν)/2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable
def rdist (κ : Kernel T G) (η : Kernel T' G) (μ : Measure T) (ν : Measure T') : ℝ :=
  (μ.prod ν)[fun p ↦ rdistm (κ p.1) (η p.2)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rdist_zero_right (κ : Kernel T G) (η : Kernel T' G) (μ : Measure T) :
    (ProbabilityTheory.Kernel.rdist κ η μ 0) = 0 := by
  have _inst0 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  simp [rdist]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rdist_zero_left (κ : Kernel T G) (η : Kernel T' G) (ν' : Measure T') :
    (ProbabilityTheory.Kernel.rdist κ η 0 ν') = 0 := by
  have _inst0 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  simp [rdist]
section
variable [Countable T] [MeasurableSingletonClass T] [Countable T'] [MeasurableSingletonClass T']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rdist_eq {κ : Kernel T G} {η : Kernel T' G} {μ : Measure T} {ν : Measure T'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [FiniteSupport μ] [FiniteSupport ν] :
    (ProbabilityTheory.Kernel.rdist κ η μ ν) = (μ.prod ν)[fun p ↦ (ProbabilityTheory.measureEntropy (((κ p.1).prod (η p.2)).map (fun x ↦ x.1 - x.2)))]
      - (ProbabilityTheory.Kernel.entropy κ μ)/2 - (ProbabilityTheory.Kernel.entropy η ν)/2 := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst3 := @pfr_prob0_prod.{0,0}
  rw [rdist]
  simp_rw [rdistm]
  rw [integral_sub, integral_sub]
  · simp_rw [div_eq_mul_inv, integral_mul_const, integral_prod _ (integrable_of_finiteSupport _)]
    simp [entropy]
  all_goals { exact integrable_of_finiteSupport _ }
variable [MeasurableSingletonClass G] [Countable G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rdist_eq'
    {κ : Kernel T G} {η : Kernel T' G} [IsFiniteKernel κ] [IsFiniteKernel η]
    {μ : Measure T} {ν : Measure T'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [FiniteSupport μ] [FiniteSupport ν] :
    (ProbabilityTheory.Kernel.rdist κ η μ ν) =
      (ProbabilityTheory.Kernel.entropy (map ((prodMkRight T' κ) ×ₖ (prodMkLeft T η)) (fun x ↦ x.1 - x.2)) (μ.prod ν))
      - (ProbabilityTheory.Kernel.entropy κ μ)/2 - (ProbabilityTheory.Kernel.entropy η ν)/2 := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst3 := @pfr_prob0_prod.{0,0}
  rw [rdist_eq]
  congr with p
  simp only
  rw [map_apply _ (by fun_prop), prod_apply, prodMkLeft_apply, prodMkRight_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rdist_symm {κ : Kernel T G} {η : Kernel T' G} [IsFiniteKernel κ] [IsFiniteKernel η]
    {μ : Measure T} {ν : Measure T'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [FiniteSupport μ] [FiniteSupport ν] :
    (ProbabilityTheory.Kernel.rdist κ η μ ν) = (ProbabilityTheory.Kernel.rdist η κ ν μ) := by
  have _inst0 := @FiniteRange.sub.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst3 := @pfr_prob0_prod.{0,0}
  rw [rdist_eq', rdist_eq', sub_sub, sub_sub, add_comm]
  congr 1
  rw [← entropy_comap_swap, comap_map_comm _ _ (by fun_prop), entropy_sub_comm, Measure.comap_swap,
    Measure.prod_swap, comap_prod_swap, map_map _ (by fun_prop) (by fun_prop)]
  congr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rdist_zero_kernel_right {κ : Kernel T G} [IsFiniteKernel κ]
    {μ : Measure T} {ν : Measure T'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [FiniteSupport μ] [FiniteSupport ν] :
    (ProbabilityTheory.Kernel.rdist κ 0 μ ν) = - (ProbabilityTheory.Kernel.entropy κ μ) / 2 := by
  have _inst0 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst2 := @pfr_prob0_prod.{0,0}
  rw [rdist_eq']
  simp only [prodMkLeft_zero, entropy_zero_kernel, zero_div, sub_zero]
  rw [sub_eq_iff_eq_add]
  ring_nf
  have : map (prodMkRight T' κ ×ₖ (0 : Kernel (T × T') G)) (fun x ↦ x.1 - x.2)
      = 0 := by
    ext1 x
    rw [map_apply _ (by fun_prop), prod_apply]
    simp
  rw [this, entropy_zero_kernel]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rdist_zero_kernel_left {η : Kernel T' G} [IsFiniteKernel η]
    {μ : Measure T} {ν : Measure T'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [FiniteSupport μ] [FiniteSupport ν] :
    (ProbabilityTheory.Kernel.rdist 0 η μ ν) = - (ProbabilityTheory.Kernel.entropy η ν) / 2 := by
  have _inst0 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst2 := @pfr_prob0_prod.{0,0}
  rw [rdist_symm, rdist_zero_kernel_right]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rdist_dirac_zero_right {κ : Kernel T G} [IsFiniteKernel κ]
    {μ : Measure T} {ν : Measure T'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [FiniteSupport μ] [FiniteSupport ν] :
    (ProbabilityTheory.Kernel.rdist κ (const T' (Measure.dirac 0)) μ ν) = (ProbabilityTheory.Kernel.entropy κ μ) / 2 := by
  have _inst0 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst2 := @pfr_prob0_prod.{0,0}
  rw [rdist_eq']
  simp only [entropy_const, measure_univ, ENNReal.toReal_one, measureEntropy_dirac, mul_zero,
    zero_div, sub_zero]
  rw [sub_eq_iff_eq_add]
  ring_nf
  have : map (prodMkRight T' κ ×ₖ prodMkLeft T (const T' (Measure.dirac 0)))
        (fun x ↦ x.1 - x.2)
      = prodMkRight T' κ := by
    ext x s hs
    rw [prodMkRight_apply, map_apply _ (by fun_prop), prod_apply, prodMkLeft_apply, const_apply,
      prodMkRight_apply, Measure.map_apply measurable_sub hs,
      Measure.prod_apply (measurable_sub hs)]
    have (x : G) : Prod.mk x ⁻¹' ((fun p : G × G ↦ p.1 - p.2) ⁻¹' s) = {y | x - y ∈ s} := by
      ext; simp
    simp_rw [this]
    have (x : G) : Set.indicator {y | x - y ∈ s} (1 : G → ℝ≥0∞) 0 = s.indicator (fun _ ↦ 1) x := by
      by_cases hx : x ∈ s <;> simp [hx]
    simp only [Measure.dirac_apply, this]
    rw [lintegral_indicator_const hs, one_mul]
  rw [this, entropy_prodMkRight']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rdist_dirac_zero_left {η : Kernel T' G} [IsFiniteKernel η]
    {μ : Measure T} {ν : Measure T'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [FiniteSupport μ] [FiniteSupport ν] :
    (ProbabilityTheory.Kernel.rdist (const T (Measure.dirac 0)) η μ ν) = (ProbabilityTheory.Kernel.entropy η ν) / 2 := by
  have _inst0 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst2 := @pfr_prob0_prod.{0,0}
  rw [rdist_symm, rdist_dirac_zero_right]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ruzsa_triangle_aux {T : Type} [MeasurableSpace T] (κ : Kernel T (G × G)) (η : Kernel T G)
    [IsMarkovKernel κ] [IsMarkovKernel η] :
    map (κ ×ₖ η) (fun p ↦ p.2 - p.1.2)
      = map (η ×ₖ snd κ) (fun p ↦ p.1 - p.2) := by
  have _inst0 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have : (fun p : G × G ↦ p.1 - p.2) = (fun p ↦ p.2 - p.1) ∘ Prod.swap := by ext1 p; simp
  rw [this, ← map_map _ measurable_swap .of_discrete, map_prod_swap]
  ext x s hs
  rw [map_apply' _ (by fun_prop) _ hs, map_apply' _ (by fun_prop) _ hs,
    prod_apply' _ _ _ .of_discrete, prod_apply' _ _ _ .of_discrete, lintegral_snd _ _ .of_discrete]
  congr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abs_sub_entropy_le_rdist {κ : Kernel T G} {η : Kernel T' G}
    [IsMarkovKernel κ] [IsMarkovKernel η]
    {μ : Measure T} {ν : Measure T'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [FiniteSupport μ] [FiniteSupport ν]
    (hκ : AEFiniteKernelSupport κ μ) (hη : AEFiniteKernelSupport η ν) :
    |(ProbabilityTheory.Kernel.entropy κ μ) - (ProbabilityTheory.Kernel.entropy η ν)| ≤ 2 * (ProbabilityTheory.Kernel.rdist κ η μ ν) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.sub.{0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst4 := @pfr_prob0_prod.{0,0}
  have h := max_entropy_le_entropy_sub_prod (prodMkRight T' κ) (prodMkLeft T η) (μ.prod ν)
    (hκ.prodMkRight ν) (hη.prodMkLeft μ)
  rw [entropy_prodMkRight', entropy_prodMkLeft] at h
  rw [rdist_eq', abs_le]
  constructor
  · linarith [le_max_right ((ProbabilityTheory.Kernel.entropy κ μ)) ((ProbabilityTheory.Kernel.entropy η ν))]
  · linarith [le_max_left ((ProbabilityTheory.Kernel.entropy κ μ)) ((ProbabilityTheory.Kernel.entropy η ν))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rdist_nonneg {κ : Kernel T G} {η : Kernel T' G}
    [IsMarkovKernel κ] [IsMarkovKernel η]
    {μ : Measure T} {ν : Measure T'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [FiniteSupport μ] [FiniteSupport ν]
    (hκ : AEFiniteKernelSupport κ μ) (hη : AEFiniteKernelSupport η ν) :
    0 ≤ (ProbabilityTheory.Kernel.rdist κ η μ ν) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.sub.{0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst4 := @pfr_prob0_prod.{0,0}
  suffices 0 ≤ 2 * (ProbabilityTheory.Kernel.rdist κ η μ ν) by linarith
  calc 0 ≤ |(ProbabilityTheory.Kernel.entropy κ μ) - (ProbabilityTheory.Kernel.entropy η ν)| := abs_nonneg _
  _ ≤ 2 * (ProbabilityTheory.Kernel.rdist κ η μ ν) := abs_sub_entropy_le_rdist hκ hη
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ent_of_diff_le (κ : Kernel T (G × G)) (η : Kernel T G) [IsMarkovKernel κ] [IsMarkovKernel η]
    (μ : Measure T) [IsProbabilityMeasure μ] [FiniteSupport μ]
    (hκ : FiniteKernelSupport κ) (hη : FiniteKernelSupport η) :
    (ProbabilityTheory.Kernel.entropy (map κ (fun p : G × G ↦ p.1 - p.2)) μ)
      ≤ (ProbabilityTheory.Kernel.entropy (map ((fst κ) ×ₖ η) (fun p : G × G ↦ p.1 - p.2)) μ)
        + (ProbabilityTheory.Kernel.entropy (map (η ×ₖ (snd κ)) (fun p : G × G ↦ p.1 - p.2)) μ)
        - (ProbabilityTheory.Kernel.entropy η μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst3 := @FiniteRange.neg.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst5 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst6 := @pfr_prob0_prod.{0,0}
  have hκη := hκ.prod hη
  have h1 : (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ (p.1.1 - p.2, (p.1.2, p.1.1 - p.1.2)))) μ)
        + (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.1 - p.2)) μ)
      ≤ (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ (p.1.1 - p.2, p.1.1 - p.1.2))) μ)
        + (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ (p.2, p.1 - p.2))) μ) := by
    have h := entropy_triple_add_entropy_le
      (map (κ ×ₖ η) (fun p ↦ (p.1.1 - p.2, (p.1.2, p.1.1 - p.1.2)))) μ
    simp only [snd_map_prod _ .of_discrete] at h
    rw [deleteMiddle_map_prod _ .of_discrete] at h
    have : map (κ ×ₖ η) (fun x ↦ x.1.1 - x.1.2)
        = map κ (fun p ↦ p.1 - p.2) := by
      have : (fun x : (G × G) × G ↦ x.1.1 - x.1.2)
        = (fun x ↦ x.1 - x.2) ∘ Prod.fst := by ext1 y; simp
      rw [this, ← map_map _ (by fun_prop) (by fun_prop), ← Kernel.fst_eq, fst_prod]
    rw [this] at h
    refine (h ?_).trans_eq ?_
    · apply FiniteKernelSupport.aefiniteKernelSupport
      apply FiniteKernelSupport.map
      exact hκ.prod hη
    congr 2
    have : (fun x : (G × G) × G ↦ (x.1.2, x.1.1 - x.1.2))
      = (fun x ↦ (x.2, x.1 - x.2)) ∘ Prod.fst := by ext1 y; simp
    rw [this, ← map_map _ (by fun_prop) (by fun_prop), ← Kernel.fst_eq, fst_prod]
  have h2 : (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ (p.1.1 - p.2, p.1.1 - p.1.2))) μ)
      ≤ (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ p.1.1 - p.2)) μ)
        + (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ p.1.2 - p.2)) μ) := by
    calc (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ (p.1.1 - p.2, p.1.1 - p.1.2))) μ)
      ≤ (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ (p.1.1 - p.2, p.1.2 - p.2))) μ) := by
          have : (fun p : (G × G) × G ↦ (p.1.1 - p.2, p.1.1 - p.1.2))
            = (fun p ↦ (p.1, p.1 - p.2)) ∘ (fun p ↦ (p.1.1 - p.2, p.1.2 - p.2)) := by ext1; simp
          rw [this, ← map_map _ (by fun_prop) (by fun_prop)]
          apply entropy_map_le _ _
          apply FiniteKernelSupport.aefiniteKernelSupport
          apply hκη.map
    _ ≤ (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ p.1.1 - p.2)) μ)
        + (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ p.1.2 - p.2)) μ) := by
          have h : 0 ≤ (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ p.1.1 - p.2)) μ)
              + (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ p.1.2 - p.2)) μ)
              - (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ (p.1.1 - p.2, p.1.2 - p.2))) μ) := by
            have h' := mutualInfo_nonneg (κ := map (κ ×ₖ η)
              (fun p ↦ (p.1.1 - p.2, p.1.2 - p.2))) (μ := μ) ?_
            · rwa [mutualInfo, fst_map_prod _ .of_discrete, snd_map_prod _ .of_discrete] at h'
            apply FiniteKernelSupport.aefiniteKernelSupport
            apply hκη.map
          linarith
  have h3 : (ProbabilityTheory.Kernel.entropy (map κ (fun p : G × G ↦ (p.2, p.1 - p.2))) μ)
      ≤ (ProbabilityTheory.Kernel.entropy κ μ) := by
    exact entropy_map_le _ (hκ.aefiniteKernelSupport _)
  have h4 : (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ (p.1.1 - p.2, (p.1.2, p.1.1 - p.1.2)))) μ)
      = (ProbabilityTheory.Kernel.entropy (κ ×ₖ η) μ) := by
    refine entropy_of_map_eq_of_map
      (fun p : G × G × G ↦ ((p.2.2 + p.2.1, p.2.1), -p.1 + p.2.2 + p.2.1))
      (fun p : (G × G) × G ↦ (p.1.1 - p.2, (p.1.2, p.1.1 - p.1.2))) ?_ ?_ ?_
        (hκη.aefiniteKernelSupport _)
    · rw [map_map _ (by fun_prop) (by fun_prop)]
      suffices ((fun p : G × G × G ↦ ((p.2.2 + p.2.1, p.2.1), -p.1 + p.2.2 + p.2.1))
          ∘ fun p ↦ (p.1.1 - p.2, p.1.2, p.1.1 - p.1.2)) = id by
        simp_rw [this, map_id]
      ext1 p
      simp
    · rfl
    apply FiniteKernelSupport.aefiniteKernelSupport
    apply hκη.map
  have h5 : (ProbabilityTheory.Kernel.entropy (κ ×ₖ η) μ) = (ProbabilityTheory.Kernel.entropy κ μ) + (ProbabilityTheory.Kernel.entropy η μ) := by
    rw [entropy_prod (hκ.aefiniteKernelSupport _) (hη.aefiniteKernelSupport _)]
  rw [h4, h5] at h1
  calc (ProbabilityTheory.Kernel.entropy (map κ (fun p : G × G ↦ p.1 - p.2)) μ)
    ≤ (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ p.1.1 - p.2)) μ)
      + (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ p.1.2 - p.2)) μ) - (ProbabilityTheory.Kernel.entropy η μ) := by
        linarith
  _ = (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ p.1.1 - p.2)) μ)
      + (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ p.2 - p.1.2)) μ) - (ProbabilityTheory.Kernel.entropy η μ) := by
        congr 2
        rw [← entropy_neg, map_map _ (by fun_prop) (by fun_prop)]
        congr with p
        simp
  _ = (ProbabilityTheory.Kernel.entropy (map ((fst κ) ×ₖ η) (fun p : G × G ↦ p.1 - p.2)) μ)
      + (ProbabilityTheory.Kernel.entropy (map (η ×ₖ (snd κ)) (fun p : G × G ↦ p.1 - p.2)) μ)
      - (ProbabilityTheory.Kernel.entropy η μ) := by
        congr 3
        · ext x s hs
          rw [map_apply' _ (by fun_prop) _ hs, map_apply' _ (by fun_prop) _ hs,
            prod_apply', prod_apply', lintegral_fst]
          · congr with x
          · exact .of_discrete
          · exact measurable_sub hs
          · exact .of_discrete
        · exact ruzsa_triangle_aux κ η
end
variable [MeasurableSingletonClass T] [MeasurableSingletonClass T'] [MeasurableSingletonClass T'']
variable [MeasurableSingletonClass G] [Countable G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rdist_triangle_aux1 (κ : Kernel T G) (η : Kernel T' G)
    [IsMarkovKernel κ] [IsMarkovKernel η]
    (μ : Measure T) (μ' : Measure T') (μ'' : Measure T'')
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']
    [FiniteSupport μ] [FiniteSupport μ'] [FiniteSupport μ''] :
    (ProbabilityTheory.Kernel.entropy (map (prodMkRight T' (prodMkRight T'' κ) ×ₖ prodMkLeft (T × T'') η)
          (fun p ↦ p.1 - p.2)) ((μ.prod μ'').prod μ'))
      = (ProbabilityTheory.Kernel.entropy (map (prodMkRight T' κ ×ₖ prodMkLeft T η) (fun x ↦ x.1 - x.2)) (μ.prod μ')) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst3 := @pfr_prob0_prod.{0,0}
  have hAB : ∀ᵐ x ∂(μ.prod μ'), x ∈ ((μ.pfrSupport ×ˢ μ'.pfrSupport : Finset (T × T')) : Set (T × T')) :=
    Measure.prod_of_full_measure_finset (measure_compl_support μ) (measure_compl_support μ')
  have hAC : (μ.prod μ'') ((μ.pfrSupport ×ˢ μ''.pfrSupport : Finset (T × T'')) : Set (T × T''))ᶜ = 0 :=
    Measure.prod_of_full_measure_finset (measure_compl_support μ) (measure_compl_support μ'')
  have hACB : ∀ᵐ x ∂(μ.prod μ'').prod μ', x ∈
      (((μ.pfrSupport ×ˢ μ''.pfrSupport) ×ˢ μ'.pfrSupport : Finset ((T × T'') × T')) : Set ((T × T'') × T'))
        := Measure.prod_of_full_measure_finset hAC (measure_compl_support μ')
  simp_rw [entropy, integral_eq_setIntegral hAB, integral_eq_setIntegral hACB,
    setIntegral_finset _ .finset, smul_eq_mul, Measure.prod_real_singleton, Finset.sum_product,
    mul_assoc, ← Finset.mul_sum]
  congr with x
  have : ∀ z y, map (prodMkRight T' (prodMkRight T'' κ) ×ₖ prodMkLeft (T × T'') η)
        (fun p ↦ p.1 - p.2) ((x, z), y)
      = map (prodMkRight T' κ ×ₖ prodMkLeft T η) (fun p ↦ p.1 - p.2) (x, y) := by
    intro z y
    ext s hs
    rw [map_apply' _ (by fun_prop) _ hs, map_apply' _ (by fun_prop) _ hs, prod_apply, prod_apply]
    simp
  simp_rw [this, ← Finset.sum_mul, sum_measureReal_singleton, Measure.real,
    measure_of_measure_compl_eq_zero (measure_compl_support μ'')]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rdist_triangle_aux2 (η : Kernel T' G) (ξ : Kernel T'' G)
    [IsMarkovKernel η] [IsMarkovKernel ξ]
    (μ : Measure T) (μ' : Measure T') (μ'' : Measure T'')
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']
    [FiniteSupport μ] [FiniteSupport μ'] [FiniteSupport μ''] :
    (ProbabilityTheory.Kernel.entropy (map (prodMkLeft (T × T'') η ×ₖ prodMkRight T' (prodMkLeft T ξ))
      (fun p ↦ p.1 - p.2)) ((μ.prod μ'').prod μ'))
    = (ProbabilityTheory.Kernel.entropy (map (prodMkRight T'' η ×ₖ prodMkLeft T' ξ) (fun x ↦ x.1 - x.2)) (μ'.prod μ'')) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst3 := @pfr_prob0_prod.{0,0}
  have hBC :
      ∀ᵐ x ∂(μ'.prod μ''), x ∈ ((μ'.pfrSupport ×ˢ μ''.pfrSupport : Finset (T' × T'')):Set (T' × T'')) :=
    Measure.prod_of_full_measure_finset (measure_compl_support μ') (measure_compl_support μ'')
  have hAC: (μ.prod μ'') ((μ.pfrSupport ×ˢ μ''.pfrSupport : Finset (T × T'')):Set (T × T''))ᶜ = 0 :=
    Measure.prod_of_full_measure_finset (measure_compl_support μ) (measure_compl_support μ'')
  have hACB : ∀ᵐ x ∂(μ.prod μ'').prod μ', x ∈
      (((μ.pfrSupport ×ˢ μ''.pfrSupport) ×ˢ μ'.pfrSupport : Finset ((T × T'') × T')) : Set ((T × T'') × T'))
    := Measure.prod_of_full_measure_finset hAC (measure_compl_support μ')
  simp_rw [entropy, integral_eq_setIntegral hACB, integral_eq_setIntegral hBC,
    setIntegral_finset _ .finset, smul_eq_mul, Measure.prod_real_singleton]
  conv_rhs => rw [Finset.sum_product_right]
  conv_lhs => rw [Finset.sum_product, Finset.sum_product_right]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr with z
  have : ∀ x y, map (prodMkLeft (T × T'') η ×ₖ prodMkRight T' (prodMkLeft T ξ))
        (fun p ↦ p.1 - p.2) ((x, z), y)
      = map (prodMkLeft T'' η ×ₖ prodMkRight T' ξ) (fun p ↦ p.1 - p.2) (z, y) := by
    intro x y
    ext s hs
    rw [map_apply' _ (by fun_prop) _ hs, map_apply' _ (by fun_prop) _ hs, prod_apply, prod_apply]
    simp
  simp_rw [this, ← Finset.sum_mul, sum_measureReal_singleton, Measure.real,
    measure_of_measure_compl_eq_zero (measure_compl_support μ),
    measure_univ, ENNReal.toReal_one, one_mul, ← mul_assoc, mul_comm _ (μ'' {z}).toReal, mul_assoc,
    ← Finset.mul_sum]
  congr with y
  congr 2 with s _hs
  rw [map_apply _ (by fun_prop), map_apply _ (by fun_prop), prod_apply, prod_apply]
  simp
variable [Countable T] [Countable T'] [Countable T'']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rdist_triangle (κ : Kernel T G) (η : Kernel T' G) (ξ : Kernel T'' G)
    [IsMarkovKernel κ] [IsMarkovKernel η] [IsMarkovKernel ξ]
    (μ : Measure T) (μ' : Measure T') (μ'' : Measure T'')
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']
    [FiniteSupport μ] [FiniteSupport μ'] [FiniteSupport μ'']
    (hκ : FiniteKernelSupport κ) (hη : FiniteKernelSupport η) (hξ : FiniteKernelSupport ξ) :
    (ProbabilityTheory.Kernel.rdist κ ξ μ μ'') ≤ (ProbabilityTheory.Kernel.rdist κ η μ μ') + (ProbabilityTheory.Kernel.rdist η ξ μ' μ'') := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst3 := @pfr_prob0_prod.{0,0}
  rw [rdist_eq', rdist_eq', rdist_eq']
  have h := ent_of_diff_le (prodMkRight T' (prodMkRight T'' κ ×ₖ prodMkLeft T ξ))
    (prodMkLeft (T × T'') η) ((μ.prod μ'').prod μ') ?_ ?_
  rotate_left
  · apply FiniteKernelSupport.prodMkRight
    apply hκ.prodMkRight.prod hξ.prodMkLeft
  · apply Kernel.FiniteKernelSupport.prodMkLeft hη
  have h1 : (ProbabilityTheory.Kernel.entropy (map (prodMkRight T' (prodMkRight T'' κ ×ₖ prodMkLeft T ξ)) (fun p ↦ p.1 - p.2)) ((μ.prod μ'').prod μ'))
      = (ProbabilityTheory.Kernel.entropy (map (prodMkRight T'' κ ×ₖ prodMkLeft T ξ) (fun x ↦ x.1 - x.2)) (μ.prod μ'')) := by
    rw [map_prodMkRight, entropy_prodMkRight']
  have h2 :
      (ProbabilityTheory.Kernel.entropy (map (fst (prodMkRight T' (prodMkRight T'' κ ×ₖ prodMkLeft T ξ)) ×ₖ prodMkLeft (T × T'') η)
          (fun p ↦ p.1 - p.2)) ((μ.prod μ'').prod μ'))
      = (ProbabilityTheory.Kernel.entropy (map (prodMkRight T' κ ×ₖ prodMkLeft T η) (fun x ↦ x.1 - x.2)) (μ.prod μ')) := by
    rw [fst_prodMkRight, fst_prod]
    exact rdist_triangle_aux1 _ _ _ _ _
  have h3 :
      (ProbabilityTheory.Kernel.entropy (map (prodMkLeft (T × T'') η ×ₖ snd (prodMkRight T' (prodMkRight T'' κ ×ₖ prodMkLeft T ξ)))
        (fun p ↦ p.1 - p.2)) ((μ.prod μ'').prod μ'))
      = (ProbabilityTheory.Kernel.entropy (map (prodMkRight T'' η ×ₖ prodMkLeft T' ξ) (fun x ↦ x.1 - x.2)) (μ'.prod μ'')) := by
    rw [snd_prodMkRight, snd_prod]
    exact rdist_triangle_aux2 _ _ _ _ _
  have h4 : (ProbabilityTheory.Kernel.entropy (prodMkLeft (T × T'') η) ((μ.prod μ'').prod μ')) = (ProbabilityTheory.Kernel.entropy η μ') := entropy_prodMkLeft
  rw [h1, h2, h3, h4] at h
  calc (ProbabilityTheory.Kernel.entropy (map (prodMkRight T'' κ ×ₖ prodMkLeft T ξ) (fun x ↦ x.1 - x.2)) (μ.prod μ''))
      - (ProbabilityTheory.Kernel.entropy κ μ) / 2 - (ProbabilityTheory.Kernel.entropy ξ μ'') / 2
    ≤ (ProbabilityTheory.Kernel.entropy (map (prodMkRight T' κ ×ₖ prodMkLeft T η) (fun x ↦ x.1 - x.2)) (μ.prod μ'))
      + (ProbabilityTheory.Kernel.entropy (map (prodMkRight T'' η ×ₖ prodMkLeft T' ξ) (fun x ↦ x.1 - x.2)) (μ'.prod μ''))
      - (ProbabilityTheory.Kernel.entropy η μ') - (ProbabilityTheory.Kernel.entropy κ μ) / 2 - (ProbabilityTheory.Kernel.entropy ξ μ'') / 2 := by gcongr
  _ = (ProbabilityTheory.Kernel.entropy (map (prodMkRight T' κ ×ₖ prodMkLeft T η) (fun x ↦ x.1 - x.2)) (μ.prod μ'))
      - (ProbabilityTheory.Kernel.entropy κ μ) / 2 - (ProbabilityTheory.Kernel.entropy η μ') / 2
      + ((ProbabilityTheory.Kernel.entropy (map (prodMkRight T'' η ×ₖ prodMkLeft T' ξ) (fun x ↦ x.1 - x.2)) (μ'.prod μ''))
      - (ProbabilityTheory.Kernel.entropy η μ') / 2 - (ProbabilityTheory.Kernel.entropy ξ μ'') / 2) := by ring
end ProbabilityTheory.Kernel
end MartonFile30
section MartonFile31
noncomputable section
open MeasureTheory Measure Filter Set
open scoped Topology MeasureTheory ENNReal NNReal
namespace ProbabilityTheory
section IdentDistrib
variable {Ω Ω' α ι β β' T : Type} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure Ω} {ν : Measure Ω'} {f g : Ω → β}
  {f' g' : Ω' → β}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma identDistrib_of_finiteRange {Ω Ω₀ S : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ω₀] [MeasurableSpace S] [MeasurableSingletonClass S]
    [hS : Nonempty S] {μ : Measure Ω} {μ₀ : Measure Ω₀} {X₀ : Ω₀ → S} [FiniteRange X₀] {X : Ω → S}
    (hX : Measurable X) (hi : IdentDistrib X₀ X μ₀ μ) :
    ∃ X' : Ω → S, Measurable X' ∧ FiniteRange X' ∧ X' =ᵐ[μ] X := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  set A := FiniteRange.toFinset X₀
  classical
  let X' (ω : Ω) : S := if (X ω ∈ A) then X ω else hS.some
  refine ⟨X', ?_, ?_, ?_⟩
  · exact .ite (.preimage (Finset.measurableSet A) hX) hX measurable_const
  · apply finiteRange_of_finset X' (A ∪ {hS.some})
    intro ω
    simp [X']
    split <;> simp [*]
  apply Filter.eventuallyEq_of_mem (s := X ⁻¹' A)
  · rw [mem_ae_iff, ← Set.preimage_compl, ← IdentDistrib.measure_preimage_eq hi]
    · convert measure_empty (μ := μ₀)
      ext ω
      simp [A, FiniteRange.mem]
    measurability
  intro ω
  simp only [mem_preimage, Finset.mem_coe, ite_eq_left_iff, X']
  tauto
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma independent_copies_finiteRange {X : Ω → α} {Y : Ω' → β}
    (hX : Measurable X) (hY : Measurable Y) [FiniteRange X] [FiniteRange Y]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ : Measure Ω) (μ' : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] :
    ∃ ν : Measure (α × β), ∃ X' : α × β → α, ∃
    Y' : α × β → β, IsProbabilityMeasure ν
      ∧ Measurable X' ∧ Measurable Y' ∧ IndepFun X' Y' ν
      ∧ IdentDistrib X' X ν μ ∧ IdentDistrib Y' Y ν μ' ∧ FiniteRange X' ∧ FiniteRange Y' := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have : Nonempty α := μ.nonempty_of_neZero.map X
  have : Nonempty β := μ'.nonempty_of_neZero.map Y
  obtain ⟨ν, X', Y', hν, hX', hY', hind, hIdX, hIdY⟩ := independent_copies hX hY μ μ'
  rcases identDistrib_of_finiteRange hX' hIdX.symm with ⟨X'', hX'', hX''_finite, hX''_eq⟩
  rcases identDistrib_of_finiteRange hY' hIdY.symm with ⟨Y'', hY'', hY''_finite, hY''_eq⟩
  use ν, X'', Y''
  refine ⟨hν, hX'', hY'', ?_, ?_, ?_, hX''_finite, hY''_finite⟩
  · exact hind.congr hX''_eq.symm hY''_eq.symm
  · convert IdentDistrib.trans _ hIdX
    exact IdentDistrib.of_ae_eq (Measurable.aemeasurable hX'') hX''_eq
  · convert IdentDistrib.trans _ hIdY
    exact IdentDistrib.of_ae_eq (Measurable.aemeasurable hY'') hY''_eq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma independent_copies3_nondep_finiteRange {α : Type}
    [mS : MeasurableSpace α] [MeasurableSingletonClass α]
    {Ω₁ : Type} {Ω₂ : Type} {Ω₃ : Type}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]
    {X₁ : Ω₁ → α} {X₂ : Ω₂ → α} {X₃ : Ω₃ → α}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hX₃ : Measurable X₃)
    [FiniteRange X₁] [FiniteRange X₂] [FiniteRange X₃]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) (μ₃ : Measure Ω₃)
    [hμ₁ : IsProbabilityMeasure μ₁] [hμ₂ : IsProbabilityMeasure μ₂]
    [hμ₃ : IsProbabilityMeasure μ₃] :
    ∃ (A : Type) (_ : MeasurableSpace A) (μA : Measure A)
      (X₁' X₂' X₃' : A → α),
    IsProbabilityMeasure μA ∧
    iIndepFun ![X₁', X₂', X₃'] μA ∧
      Measurable X₁' ∧ Measurable X₂' ∧ Measurable X₃' ∧
      IdentDistrib X₁' X₁ μA μ₁ ∧ IdentDistrib X₂' X₂ μA μ₂ ∧ IdentDistrib X₃' X₃ μA μ₃ ∧
      FiniteRange X₁' ∧ FiniteRange X₂' ∧ FiniteRange X₃' := by
    have : Nonempty α := μ₁.nonempty_of_neZero.map X₁
    obtain ⟨A, mA, μA, X₁', X₂', X₃', hμA, hind, hX₁, hX₂, hX₃, hId₁, hId₂, hId₃⟩ :=
      independent_copies3_nondep hX₁ hX₂ hX₃ μ₁ μ₂ μ₃
    rcases identDistrib_of_finiteRange hX₁ hId₁.symm with ⟨X₁'', hX₁'', hX₁''_finite, hX₁''_eq⟩
    rcases identDistrib_of_finiteRange hX₂ hId₂.symm with ⟨X₂'', hX₂'', hX₂''_finite, hX₂''_eq⟩
    rcases identDistrib_of_finiteRange hX₃ hId₃.symm with ⟨X₃'', hX₃'', hX₃''_finite, hX₃''_eq⟩
    use A, mA, μA, X₁'', X₂'', X₃''
    refine ⟨hμA, ?_, hX₁'', hX₂'', hX₃'', ?_, ?_, ?_, hX₁''_finite, hX₂''_finite, hX₃''_finite⟩
    · apply iIndepFun.ae_eq hind
      intro i; fin_cases i
      all_goals simp [hX₁''_eq.symm, hX₂''_eq.symm, hX₃''_eq.symm]
    · convert IdentDistrib.trans _ hId₁
      exact IdentDistrib.of_ae_eq (Measurable.aemeasurable hX₁'') hX₁''_eq
    · convert IdentDistrib.trans _ hId₂
      exact IdentDistrib.of_ae_eq (Measurable.aemeasurable hX₂'') hX₂''_eq
    convert IdentDistrib.trans _ hId₃
    exact IdentDistrib.of_ae_eq (Measurable.aemeasurable hX₃'') hX₃''_eq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma independent_copies4_nondep_finiteRange {α : Type}
    [mS : MeasurableSpace α] [MeasurableSingletonClass α]
    {Ω₁ : Type} {Ω₂ : Type} {Ω₃ : Type} {Ω₄ : Type}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃] [MeasurableSpace Ω₄]
    {X₁ : Ω₁ → α} {X₂ : Ω₂ → α} {X₃ : Ω₃ → α} {X₄ : Ω₄ → α}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hX₃ : Measurable X₃) (hX₄ : Measurable X₄)
    [FiniteRange X₁] [FiniteRange X₂] [FiniteRange X₃] [FiniteRange X₄]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) (μ₃ : Measure Ω₃) (μ₄ : Measure Ω₄)
    [hμ₁ : IsProbabilityMeasure μ₁] [hμ₂ : IsProbabilityMeasure μ₂] [hμ₃ : IsProbabilityMeasure μ₃]
    [hμ₄ : IsProbabilityMeasure μ₄] :
    ∃ (A : Type) (_ : MeasurableSpace A) (μA : Measure A)
      (X₁' X₂' X₃' X₄' : A → α),
    IsProbabilityMeasure μA ∧
    iIndepFun ![X₁', X₂', X₃', X₄'] μA ∧
      Measurable X₁' ∧ Measurable X₂' ∧ Measurable X₃' ∧ Measurable X₄'
      ∧ IdentDistrib X₁' X₁ μA μ₁ ∧ IdentDistrib X₂' X₂ μA μ₂ ∧ IdentDistrib X₃' X₃ μA μ₃
      ∧ IdentDistrib X₄' X₄ μA μ₄ ∧ FiniteRange X₁' ∧ FiniteRange X₂'
      ∧ FiniteRange X₃' ∧ FiniteRange X₄' := by
    have : Nonempty α := μ₁.nonempty_of_neZero.map X₁
    obtain ⟨A, mA, μA, X₁', X₂', X₃', X₄', hμA, hind, hX₁, hX₂, hX₃, hX₄, hId₁, hId₂, hId₃, hId₄⟩ :=
      independent_copies4_nondep hX₁ hX₂ hX₃ hX₄ μ₁ μ₂ μ₃ μ₄
    rcases identDistrib_of_finiteRange hX₁ hId₁.symm with ⟨X₁'', hX₁'', hX₁''_finite, hX₁''_eq⟩
    rcases identDistrib_of_finiteRange hX₂ hId₂.symm with ⟨X₂'', hX₂'', hX₂''_finite, hX₂''_eq⟩
    rcases identDistrib_of_finiteRange hX₃ hId₃.symm with ⟨X₃'', hX₃'', hX₃''_finite, hX₃''_eq⟩
    rcases identDistrib_of_finiteRange hX₄ hId₄.symm with ⟨X₄'', hX₄'', hX₄''_finite, hX₄''_eq⟩
    use A, mA, μA, X₁'', X₂'', X₃'', X₄''
    refine ⟨hμA, ?_, hX₁'', hX₂'', hX₃'', hX₄'', ?_, ?_, ?_, ?_, hX₁''_finite, hX₂''_finite,
        hX₃''_finite, hX₄''_finite⟩
    · apply hind.ae_eq
      intro i; fin_cases i
      all_goals simp [hX₁''_eq.symm, hX₂''_eq.symm, hX₃''_eq.symm, hX₄''_eq.symm]
    · convert IdentDistrib.trans _ hId₁
      exact IdentDistrib.of_ae_eq (Measurable.aemeasurable hX₁'') hX₁''_eq
    · convert IdentDistrib.trans _ hId₂
      exact IdentDistrib.of_ae_eq (Measurable.aemeasurable hX₂'') hX₂''_eq
    · convert IdentDistrib.trans _ hId₃
      exact IdentDistrib.of_ae_eq (Measurable.aemeasurable hX₃'') hX₃''_eq
    · convert IdentDistrib.trans _ hId₄
      exact IdentDistrib.of_ae_eq (Measurable.aemeasurable hX₄'') hX₄''_eq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma independent_copies'_finiteRange {I : Type} [Finite I] {α : I → Type}
    [mS : ∀ i : I, MeasurableSpace (α i)] [mS' : ∀ i, MeasurableSingletonClass (α i)]
    [mnon: ∀ i, Nonempty (α i)] {Ω : I → Type}
    [mΩ : ∀ i : I, MeasurableSpace (Ω i)] (X : ∀ i : I, Ω i → α i) (hX : ∀ i : I, Measurable (X i))
    (μ : ∀ i : I, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, FiniteRange (X i)] :
    ∃ (A : Type) (_ : MeasurableSpace A) (μA : Measure A) (X' : ∀ i, A → α i),
    IsProbabilityMeasure μA ∧ iIndepFun X' μA ∧
    ∀ i : I, Measurable (X' i) ∧ IdentDistrib (X' i) (X i) μA (μ i) ∧ FiniteRange (X' i) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  cases nonempty_fintype I
  obtain ⟨A, mA, μA, X', ⟨hμA, hindep, hident⟩⟩ := independent_copies' X hX μ
  set h := fun i ↦ (identDistrib_of_finiteRange ((hident i).1) (hident i).2.symm)
  choose X'' hX'' using h
  refine ⟨A, mA, μA, X'', hμA, ?_, ?_⟩
  · apply hindep.ae_eq
    intro i
    exact (hX'' i).2.2.symm
  intro i
  refine ⟨(hX'' i).1, ?_, (hX'' i).2.1⟩
  exact .trans (.of_ae_eq (hX'' i).1.aemeasurable (hX'' i).2.2) (hident i).2
end IdentDistrib
end ProbabilityTheory
end
end MartonFile31
section MartonFile32
open MeasureTheory ProbabilityMeasure Topology Metric Filter Set ENNReal NNReal
open scoped BoundedContinuousFunction Topology ENNReal NNReal
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pfrProbCanLift {Y : Type} [MeasurableSpace Y] :
    CanLift (Measure Y) (ProbabilityMeasure Y) (↑) IsProbabilityMeasure where
  prf μ h := ⟨⟨μ, h⟩, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pfrFiniteCanLift {Y : Type} [MeasurableSpace Y] :
    CanLift (Measure Y) (FiniteMeasure Y) (↑) IsFiniteMeasure where
  prf μ h := ⟨⟨μ, h⟩, rfl⟩
variable {ι X : Type} [MeasurableSpace X] [TopologicalSpace X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_finiteMeasure_apply_of_isClopen [OpensMeasurableSpace X]
    {s : Set X} (s_clopen : IsClopen s) :
    Continuous fun μ : FiniteMeasure X ↦ (μ : Measure X).real s := by
  convert FiniteMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.indicator s s_clopen)
  have s_mble : MeasurableSet s := s_clopen.isOpen.measurableSet
  simp [integral_indicator, s_mble, Measure.real]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_probabilityMeasure_apply_of_isClopen [OpensMeasurableSpace X]
    {s : Set X} (s_clopen : IsClopen s) :
    Continuous fun μ : ProbabilityMeasure X ↦ (μ : Measure X).real s := by
  convert ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.indicator s s_clopen)
  have s_mble : MeasurableSet s := s_clopen.isOpen.measurableSet
  simp [integral_indicator, s_mble, Measure.real]
variable [DiscreteTopology X] [BorelSpace X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_pmf_apply' (i : X) :
    Continuous fun μ : ProbabilityMeasure X ↦ (μ : Measure X).real {i} :=
  continuous_probabilityMeasure_apply_of_isClopen (s := {i}) <| isClopen_discrete _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_pmf_apply (i : X) : Continuous fun μ : ProbabilityMeasure X ↦ μ {i} := by
  convert continuous_real_toNNReal.comp (continuous_pmf_apply' i)
  ext
  simp [Measure.real, Function.comp_apply]
  rfl
open Filter in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma tendsto_lintegral_of_forall_of_finite [Finite X] {L : Filter ι} (μs : ι → Measure X)
    (μ : Measure X) (f : X →ᵇ ℝ≥0) (h : ∀ x, Tendsto (fun i ↦ μs i {x}) L (𝓝 (μ {x}))) :
    Tendsto (fun i ↦ ∫⁻ x, f x ∂(μs i)) L (𝓝 (∫⁻ x, f x ∂μ)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  cases nonempty_fintype X
  simp only [lintegral_fintype]
  refine tendsto_finsetSum Finset.univ ?_
  exact fun x _ ↦ ENNReal.Tendsto.const_mul (h x) (Or.inr ENNReal.coe_ne_top)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ProbabilityMeasure.tendsto_iff_forall_apply_tendsto {L : Filter ι} [Finite X]
    (μs : ι → ProbabilityMeasure X) (μ : ProbabilityMeasure X) :
    Tendsto μs L (𝓝 μ) ↔ ∀ a, Tendsto (μs · {a}) L (𝓝 (μ {a})) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  constructor <;> intro h
  · exact fun a ↦ ((continuous_pmf_apply a).continuousAt (x := μ)).tendsto.comp h
  · apply ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
    intro f
    apply tendsto_lintegral_of_forall_of_finite
    intro a
    convert ENNReal.continuous_coe.continuousAt.tendsto.comp (h a)
    · simp [Function.comp_apply, ennreal_coeFn_eq_coeFn_toMeasure]
    · simp [ennreal_coeFn_eq_coeFn_toMeasure]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ProbabilityMeasure.tendsto_iff_forall_apply_tendsto_ennreal {L : Filter ι} [Finite X]
    (μs : ι → ProbabilityMeasure X) (μ : ProbabilityMeasure X) :
    Tendsto μs L (𝓝 μ) ↔ ∀ a, Tendsto (fun n ↦ (μs n : Measure X) {a}) L
      (𝓝 ((μ : Measure X) {a})) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  rw [ProbabilityMeasure.tendsto_iff_forall_apply_tendsto]
  simp [← ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.tendsto_coe]
end MartonFile32
