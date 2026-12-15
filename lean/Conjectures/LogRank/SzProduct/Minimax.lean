import Mathlib

namespace SZC.Minimax

variable {I α : Type} [Fintype I]

/-- A compact convex test set. Only normalized rank-one elements are needed
to detect positive semidefiniteness, so we can impose a coordinate bound. -/
def tests (I : Type) [Fintype I] : Set (Matrix I I ℝ) :=
  {Q | Q.PosSemidef ∧ Q.trace = 1 ∧ ∀ i j, Q i j ∈ Set.Icc (-1 : ℝ) 1}

lemma tests_compact : IsCompact (tests I) := by
  have hb : IsCompact ((Set.Icc (-1 : ℝ) 1).matrix : Set (Matrix I I ℝ)) :=
    isCompact_Icc.matrix
  have ht : IsClosed {Q : Matrix I I ℝ | Q.trace = 1} :=
    isClosed_eq continuous_id.matrix_trace continuous_const
  exact (hb.inter_left ht).inter_left isClosed_setOfPred_posSemidef

lemma tests_convex : Convex ℝ (tests I) := by
  rintro Q ⟨hQ,htQ,hbQ⟩ R ⟨hR,htR,hbR⟩ a b ha hb hab
  refine ⟨(hQ.smul ha).add (hR.smul hb), ?_, ?_⟩
  · simp only [Matrix.trace_add, Matrix.trace_smul, htQ, htR, smul_eq_mul, mul_one, hab]
  · intro i j
    exact convex_Icc (-1 : ℝ) 1 (hbQ i j) (hbR i j) ha hb hab

noncomputable def projector (x : I → ℝ) : Matrix I I ℝ :=
  (dotProduct x x)⁻¹ • Matrix.vecMulVec x x

lemma dot_pos {x : I → ℝ} (hx : x ≠ 0) : 0 < dotProduct x x := by
  refine lt_of_le_of_ne ?_ (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

lemma projector_mem {x : I → ℝ} (hx : x ≠ 0) : projector x ∈ tests I := by
  have hd := dot_pos hx
  have hxx : (Matrix.vecMulVec x x).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star x
  refine ⟨hxx.smul (inv_nonneg.mpr hd.le), ?_, ?_⟩
  · rw [projector, Matrix.trace_smul, Matrix.trace_vecMulVec, smul_eq_mul,
      inv_mul_cancel₀ hd.ne']
  · intro i j
    have hle (i : I) : x i * x i ≤ dotProduct x x :=
      Finset.single_le_sum (f := fun t => x t * x t) (fun t _ => mul_self_nonneg (x t))
        (Finset.mem_univ i)
    change (dotProduct x x)⁻¹ * (x i * x j) ∈ Set.Icc (-1 : ℝ) 1
    rw [← div_eq_inv_mul, Set.mem_Icc, le_div_iff₀ hd, div_le_iff₀ hd]
    constructor
    · nlinarith only [hle i, hle j, sq_nonneg (x i + x j)]
    · nlinarith only [hle i, hle j, sq_nonneg (x i - x j)]

lemma tests_nonempty [Nonempty I] : (tests I).Nonempty := by
  exact ⟨_, projector_mem (x := fun _ : I => (1 : ℝ)) one_ne_zero⟩

lemma test_bound [DecidableEq I] (A : Matrix I I ℝ) (c : ℝ)
    (ha : A.IsSymm) (h : ∀ Q ∈ tests I, (Q * A).trace < c) :
    (c • (1 : Matrix I I ℝ) - A).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.isHermitian_iff_isSymm.mpr
    exact (Matrix.isSymm_one.smul c).sub ha
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hd := dot_pos hx
  have hq := h (projector x) (projector_mem hx)
  rw [projector, smul_mul_assoc, Matrix.trace_smul, Matrix.trace_mul_comm,
    Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm (A.mulVec x) x, smul_eq_mul,
    ← div_eq_inv_mul, div_lt_iff₀ hd] at hq
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  exact sub_nonneg.mpr hq.le

/-- Sion on a finite subcover yields one mixture that passes every trace test. -/
lemma common_test [Nonempty I] (K : α → Matrix I I ℝ) (c : ℝ)
    (h : ∀ Q ∈ tests I, ∃ a, (Q * K a).trace < c) :
    ∃ A ∈ convexHull ℝ (Set.range K), ∀ Q ∈ tests I, (Q * A).trace < c := by
  let X := tests I
  let Y := convexHull ℝ (Set.range K)
  let f := fun Q A : Matrix I I ℝ => -(Q * A).trace
  have kX : IsCompact X := tests_compact
  have cX : Convex ℝ X := tests_convex
  have cY : Convex ℝ Y := convex_convexHull ℝ _
  have fy (A : Matrix I I ℝ) : Continuous (fun Q => f Q A) :=
    (continuous_id.mul continuous_const).matrix_trace.neg
  have fx (Q : Matrix I I ℝ) : Continuous (f Q) :=
    (continuous_const.mul continuous_id).matrix_trace.neg
  have qy : ∀ A ∈ Y, QuasiconvexOn ℝ X (fun Q => f Q A) := by
    intro A _
    refine ConvexOn.quasiconvexOn ⟨cX, ?_⟩
    intro Q _ R _ a b _ _ _
    simp only [f, add_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, mul_neg, neg_add]
    exact le_rfl
  have qx : ∀ Q ∈ X, QuasiconcaveOn ℝ Y (f Q) := by
    intro Q _
    refine ConcaveOn.quasiconcaveOn ⟨cY, ?_⟩
    intro A _ B _ a b _ _ _
    simp only [f, mul_add, mul_smul_comm, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, mul_neg, neg_add]
    exact le_rfl
  obtain ⟨s,hs⟩ := kX.elim_finite_subcover (fun a => {Q | -c < f Q (K a)})
    (fun a => isOpen_lt continuous_const (fy (K a))) (by
      intro Q hQ
      obtain ⟨a,ha⟩ := h Q hQ
      exact Set.mem_iUnion.mpr ⟨a, neg_lt_neg ha⟩)
  have hfinite : ∀ Q ∈ X, ∃ A ∈ K '' (s : Set α), -c < f Q A := by
    intro Q hQ
    obtain ⟨a,ha,hlt⟩ := Set.mem_iUnion₂.mp (hs hQ)
    exact ⟨K a, ⟨a,ha,rfl⟩, hlt⟩
  have hsub : K '' (s : Set α) ⊆ Y :=
    (Set.image_subset_range _ _).trans (subset_convexHull ℝ _)
  obtain ⟨A,hA,ha⟩ := Sion.exists_lt_iInf_of_lt_iInf_of_finite
    (X := X) (Y := Y) (f := f) tests_nonempty kX
    (fun A _ => (fy A).continuousOn.lowerSemicontinuousOn) qy cY
    (fun Q _ => (fx Q).continuousOn.upperSemicontinuousOn) qx cX
    (s.finite_toSet.image K) hsub hfinite
  exact ⟨A, hA, fun Q hQ => neg_lt_neg_iff.mp (ha Q hQ)⟩

theorem mix [DecidableEq I] [Nonempty I] (K : α → Matrix I I ℝ) (c : ℝ)
    (hK : ∀ a, (K a).IsSymm)
    (h : ∀ Q : Matrix I I ℝ, Q.PosSemidef → Q.trace = 1 → ∃ a, (Q * K a).trace < c) :
    ∃ (s : Finset α) (w : α → ℝ), (∀ a ∈ s, 0 ≤ w a) ∧ (∑ a ∈ s, w a) = 1 ∧
      (c • (1 : Matrix I I ℝ) - ∑ a ∈ s, w a • K a).PosSemidef := by
  obtain ⟨A,hA,ha⟩ := common_test K c fun Q hQ => h Q hQ.1 hQ.2.1
  rw [convexHull_range_eq_exists_affineCombination] at hA
  obtain ⟨s,w,hw,hw1,hwa⟩ := hA
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hwa
  subst A
  refine ⟨s, w, hw, hw1, test_bound _ _ ?_ ha⟩
  unfold Matrix.IsSymm
  rw [Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun a _ => (hK a).smul (w a)

end SZC.Minimax
