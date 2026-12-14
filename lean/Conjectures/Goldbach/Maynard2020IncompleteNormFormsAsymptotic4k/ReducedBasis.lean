import Mathlib

namespace MaynardProjection

open Submodule
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def proj (v : E) : E →ₗ[ℝ] E :=
  ((ℝ ∙ v)ᗮ).starProjection.toLinearMap

noncomputable def projected (Λ : Submodule ℤ E) (v : Λ) : Submodule ℤ E :=
  Λ.map ((proj (v:E)).restrictScalars ℤ)

theorem proj_self (x : E) : proj x x = 0 :=
  Submodule.starProjection_orthogonalComplement_singleton_eq_zero x

theorem inner_proj (x y : E) : ⟪x, proj x y⟫_ℝ = 0 :=
  ((ℝ ∙ x).mem_orthogonal _).mp (((ℝ ∙ x)ᗮ).starProjection_apply_mem y) x
    (Submodule.mem_span_singleton_self x)

theorem sub_proj (x y : E) : ∃ a : ℝ, y = a • x + proj x y := by
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp ((ℝ ∙ x).starProjection_apply_mem y)
  refine ⟨a,?_⟩
  rw [ha]
  exact (Submodule.starProjection_add_starProjection_orthogonal (K:=ℝ ∙ x) y).symm

theorem exists_shortest [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ] (hΛ : Λ ≠ ⊥) :
    ∃ v : Λ, (v:E) ≠ 0 ∧ ∀ w : Λ, (w:E) ≠ 0 → ‖(v:E)‖ ≤ ‖(w:E)‖ := by
  classical
  obtain ⟨x,hx,hx0⟩ := Λ.ne_bot_iff.mp hΛ
  let S := (Metric.closedBall (0:E) ‖x‖ ∩ (Λ : Set E)) \ {0}
  have hs : S.Finite := by
    have hΛ' : DiscreteTopology Λ.toAddSubgroup := inferInstanceAs (DiscreteTopology Λ)
    have hfin : (Metric.closedBall (0:E) ‖x‖ ∩ (Λ.toAddSubgroup : Set E)).Finite :=
      Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
        Metric.isBounded_closedBall AddSubgroup.isClosed_of_discreteTopology
    exact hfin.sdiff
  have hxS : x ∈ S := ⟨⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]),hx⟩,hx0⟩
  obtain ⟨v,hv,hmin⟩ := hs.toFinset.exists_min_image (fun y => ‖y‖)
    ⟨x,hs.mem_toFinset.mpr hxS⟩
  have hvS := hs.mem_toFinset.mp hv
  refine ⟨⟨v,hvS.1.2⟩,hvS.2,fun w hw => ?_⟩
  by_cases h : ‖(w:E)‖ ≤ ‖x‖
  · exact hmin w (hs.mem_toFinset.mpr ⟨⟨Metric.mem_closedBall.mpr (by rwa [dist_zero_right]),w.property⟩,hw⟩)
  · exact (hmin x (hs.mem_toFinset.mpr hxS)).trans (le_of_not_ge h)

private theorem integer_adjustment (Λ : Submodule ℤ E) (v : Λ)
    (hmin : ∀ w : Λ, (w:E) ≠ 0 → ‖(v:E)‖ ≤ ‖(w:E)‖) (w : Λ) :
    ∃ z : ℤ, ‖(w:E)-z • (v:E)‖ ≤ 2*‖proj (v:E) (w:E)‖ := by
  obtain ⟨a,ha⟩ := sub_proj (v:E) (w:E)
  let z := round a
  have he : (w:E)-z • (v:E) = (a-(z:ℝ)) • (v:E) + proj (v:E) (w:E) := by
    rw [sub_smul,Int.cast_smul_eq_zsmul]
    calc
      _ = (a • (v:E) + proj (v:E) (w:E)) - z • (v:E) := congrArg (· - z • (v:E)) ha
      _ = _ := by abel
  refine ⟨z,?_⟩
  by_cases hz : (w:E)-z • (v:E) = 0
  · rw [hz,norm_zero]; positivity
  have hm : ‖(v:E)‖ ≤ ‖(w:E)-z • (v:E)‖ := hmin (w-z • v) hz
  have hbound : ‖(w:E)-z • (v:E)‖ ≤ 1/2 * ‖(v:E)‖ + ‖proj (v:E) (w:E)‖ := by
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (abs_sub_round a) (norm_nonneg _)) _
  linarith only [hm,hbound]

theorem short_lift (Λ : Submodule ℤ E) (v : Λ)
    (hmin : ∀ w : Λ, (w:E) ≠ 0 → ‖(v:E)‖ ≤ ‖(w:E)‖) (y : projected Λ v) :
    ∃ w : Λ, proj (v:E) (w:E) = (y:E) ∧ ‖(w:E)‖ ≤ 2*‖(y:E)‖ := by
  obtain ⟨x,hx,hxy⟩ := y.property
  change proj (v:E) x = (y:E) at hxy
  let u : Λ := ⟨x,hx⟩
  obtain ⟨z,hz⟩ := integer_adjustment Λ v hmin u
  refine ⟨u-z • v, ?_, ?_⟩
  · change proj (v:E) (x-z • (v:E)) = (y:E)
    rw [map_sub,map_zsmul,proj_self,smul_zero,sub_zero,hxy]
  · rw [← hxy]
    exact hz

theorem projection_zero_iff (Λ : Submodule ℤ E) (v : Λ)
    (hmin : ∀ w : Λ, (w:E) ≠ 0 → ‖(v:E)‖ ≤ ‖(w:E)‖) (w : Λ) :
    proj (v:E) (w:E) = 0 ↔ ∃ z : ℤ, z • (v:E) = (w:E) := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := integer_adjustment Λ v hmin w
    rw [h,norm_zero,mul_zero] at hz
    exact ⟨z,(sub_eq_zero.mp (norm_le_zero_iff.mp hz)).symm⟩
  · rintro ⟨z,hz⟩
    rw [←hz,map_zsmul,proj_self,smul_zero]

theorem short_projection (Λ : Submodule ℤ E) (v : Λ) (hv : (v:E) ≠ 0)
    (hmin : ∀ w : Λ, (w:E) ≠ 0 → ‖(v:E)‖ ≤ ‖(w:E)‖) :
    DiscreteTopology (projected Λ v) ∧
      (∀ y : projected Λ v, ∃ w : Λ, proj (v:E) (w:E) = (y:E) ∧ ‖(w:E)‖ ≤ 2*‖(y:E)‖) ∧
      (∀ w : Λ, proj (v:E) (w:E) = 0 → ∃ z : ℤ, z • (v:E) = (w:E)) := by
  have hlift := short_lift Λ v hmin
  refine ⟨?_,hlift,fun w => (projection_zero_iff Λ v hmin w).mp⟩
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  apply Metric.isOpen_singleton_iff.mpr
  refine ⟨‖(v:E)‖/2,half_pos (norm_pos_iff.mpr hv),fun y hy => ?_⟩
  rw [dist_zero_right] at hy
  change ‖(y:E)‖ < ‖(v:E)‖/2 at hy
  obtain ⟨w,he,hw⟩ := hlift y
  have hw0 : (w:E) = 0 := by
    by_contra h
    linarith only [hy,hw,hmin w h]
  rw [hw0,map_zero] at he
  exact Subtype.ext he.symm

end MaynardProjection

namespace MaynardGramProjection

open Matrix
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

theorem gram_orthogonal_shear (v : E) (b p : Fin m → E) (u : Fin m → ℝ)
    (hb : ∀ i, b i = u i • v + p i) (hp : ∀ i, ⟪v,p i⟫ = 0) :
    (Matrix.gram ℝ (Fin.cons v b : Fin (m+1) → E)).det =
      ‖v‖^2 * (Matrix.gram ℝ p).det := by
  let e : Fin m ⊕ Unit ≃ Fin (m+1) :=
    (Equiv.optionEquivSumPUnit.{0} (Fin m)).symm.trans (finSuccEquiv m).symm
  let A := Matrix.gram ℝ b
  let B : Matrix (Fin m) Unit ℝ := Matrix.of fun i _ => ⟪b i,v⟫
  let C : Matrix Unit (Fin m) ℝ := Matrix.of fun _ j => ⟪v,b j⟫
  let D : Matrix Unit Unit ℝ := Matrix.of fun _ _ => ‖v‖^2
  let U : Matrix (Fin m) Unit ℝ := Matrix.of fun i _ => -(u i)
  have hG : (Matrix.gram ℝ (Fin.cons v b : Fin (m+1) → E)).submatrix e e =
      Matrix.fromBlocks A B C D := by
    ext i j
    cases i <;> cases j <;>
      simp [Matrix.gram_apply,e,A,B,C,D]
  have ho (i : Fin m) : ⟪p i,v⟫ = 0 := (real_inner_comm _ _).trans (hp i)
  have hA : A + U*C = Matrix.gram ℝ p := by
    ext i j
    simp only [A,U,C, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_unique,
      Matrix.gram_apply]
    have hpi : ⟪b i,b j⟫ = u i * ⟪v,b j⟫ + ⟪p i,b j⟫ := by
      rw [hb i,inner_add_left,real_inner_smul_left]
    have hpj : ⟪p i,b j⟫ = ⟪p i,p j⟫ := by
      rw [hb j,inner_add_right,real_inner_smul_right,ho,mul_zero,zero_add]
    rw [hpi,hpj]
    ring
  have hB : B + U*D = 0 := by
    ext i j
    simp only [B,U,D, Matrix.add_apply, Matrix.mul_apply,Matrix.of_apply, Fintype.sum_unique,
      Matrix.zero_apply,hb,inner_add_left,real_inner_smul_left,ho,real_inner_self_eq_norm_sq]
    ring
  let S := Matrix.fromBlocks (1:Matrix (Fin m) (Fin m) ℝ) U 0 (1:Matrix Unit Unit ℝ)
  have hS : S.det = 1 := by simp only [S,det_fromBlocks_zero₂₁,det_one,one_mul]
  have hm : S * Matrix.fromBlocks A B C D = Matrix.fromBlocks (Matrix.gram ℝ p) 0 C D := by
    simp only [S,fromBlocks_multiply,Matrix.one_mul, Matrix.zero_mul,zero_add,hA,hB]
  rw [← Matrix.det_submatrix_equiv_self e, hG, ← one_mul (Matrix.fromBlocks A B C D).det,
    ← hS, ← Matrix.det_mul, hm, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique D, mul_comm]
  rfl

theorem det_gram_cons (v : E) (b : Fin m → E) :
    (Matrix.gram ℝ (Fin.cons v b : Fin (m+1) → E)).det =
      ‖v‖^2 * (Matrix.gram ℝ (fun i => MaynardProjection.proj v (b i))).det := by
  choose u hu using fun i => MaynardProjection.sub_proj v (b i)
  exact gram_orthogonal_shear v b _ u hu (fun i => MaynardProjection.inner_proj v (b i))

theorem sqrt_gram_cons (v : E) (b : Fin m → E) :
    Real.sqrt (Matrix.gram ℝ (Fin.cons v b : Fin (m+1) → E)).det =
      ‖v‖ * Real.sqrt (Matrix.gram ℝ (fun i => MaynardProjection.proj v (b i))).det := by
  rw [det_gram_cons,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]

end MaynardGramProjection

namespace MaynardGramCoordinates

open Module Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

theorem gram_volume (e : OrthonormalBasis (Fin m) ℝ E) (v : Fin m → E) :
    Real.sqrt (Matrix.gram ℝ v).det = |e.toBasis.det v| := by
  have hmat : e.toBasis.toMatrix v = Matrix.of (fun i j => e.repr (v j) i) := by
    ext i j
    simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, Matrix.of_apply]
  rw [Basis.det_apply,hmat,Matrix.gram_eq_conjTranspose_mul e,Matrix.det_mul,Matrix.det_conjTranspose,
    star_trivial,← sq,Real.sqrt_sq_eq_abs]

theorem gram_volume_span (v : Fin m → E) (hv : LinearIndependent ℝ v) :
    Real.sqrt (Matrix.gram ℝ v).det =
      Real.sqrt (Matrix.gram ℝ (Basis.span hv)).det := by
  congr 2
  ext i j
  simp only [Matrix.gram_apply,Submodule.coe_inner,Basis.coe_span_apply]

private noncomputable def spanOrthonormalBasis {v : Fin m → E} (hv : LinearIndependent ℝ v) :
    OrthonormalBasis (Fin m) ℝ (Submodule.span ℝ (Set.range v)) := by
  let := Module.Finite.of_basis (Basis.span hv)
  exact (stdOrthonormalBasis ℝ (Submodule.span ℝ (Set.range v))).reindex
    (finCongr ((finrank_eq_card_basis (Basis.span hv)).trans (Fintype.card_fin _)))

theorem gram_hadamard (v : Fin m → E) :
    Real.sqrt (Matrix.gram ℝ v).det ≤ ∏ i, ‖v i‖ := by
  by_cases hv : LinearIndependent ℝ v
  · let b := Basis.span hv
    let e := spanOrthonormalBasis hv
    let : Fact (finrank ℝ (Submodule.span ℝ (Set.range v)) = m) :=
      ⟨(finrank_eq_card_basis b).trans (Fintype.card_fin _)⟩
    have h := e.toBasis.orientation.abs_volumeForm_apply_le b
    rw [e.toBasis.orientation.volumeForm_robust e rfl] at h
    rw [gram_volume_span v hv,gram_volume e]
    simpa only [b,← Submodule.norm_coe,Basis.coe_span_apply] using h
  · have hz : (Matrix.gram ℝ v).det = 0 :=
      not_ne_iff.mp (fun h => hv (Matrix.linearIndependent_of_det_gram_ne_zero h))
    rw [hz,Real.sqrt_zero]
    exact prod_nonneg fun i _ => norm_nonneg _

private theorem update_det (b : Basis (Fin m) ℝ E) (v : Fin m → E) (a : Fin m → ℝ) (i : Fin m) :
    b.det (Function.update v i (∑ j, a j • v j)) = a i * b.det v := by
  rw [AlternatingMap.map_update_sum, sum_eq_single i]
  · rw [AlternatingMap.map_update_smul, Function.update_eq_self, smul_eq_mul]
  · intro j _ hji
    rw [AlternatingMap.map_update_smul,AlternatingMap.map_update_self _ _ hji.symm,smul_zero]
  · simp

theorem gram_volume_update (v : Fin m → E) (hv : LinearIndependent ℝ v)
    (a : Fin m → ℝ) (i : Fin m) :
    Real.sqrt (Matrix.gram ℝ (Function.update v i (∑ j, a j • v j))).det =
      |a i| * Real.sqrt (Matrix.gram ℝ v).det := by
  let b := Basis.span hv
  let e := spanOrthonormalBasis hv
  let w := Function.update (b : Fin m → _) i (∑ j, a j • b j)
  have hw : (fun j => (w j:E)) = Function.update v i (∑ j, a j • v j) := by
    funext j
    by_cases h : j=i
    · subst j
      simp only [w,Function.update_self, Submodule.coe_sum, Submodule.coe_smul_of_tower,
        b, Basis.coe_span_apply]
    · simp only [w,Function.update_of_ne h,b,Basis.coe_span_apply]
  have hgram : Matrix.gram ℝ (fun j => (w j:E)) = Matrix.gram ℝ w := by
    ext j k
    simp only [Matrix.gram_apply,Submodule.coe_inner]
  rw [←hw,hgram,gram_volume e,gram_volume_span v hv,gram_volume e]
  unfold w
  rw [update_det,abs_mul]

theorem gram_det_update (v : Fin m → E) (hv : LinearIndependent ℝ v)
    (a : Fin m → ℝ) (i : Fin m) :
    (Matrix.gram ℝ (Function.update v i (∑ j, a j • v j))).det =
      (a i)^2 * (Matrix.gram ℝ v).det := by
  have he := congrArg (fun t : ℝ => t^2) (gram_volume_update v hv a i)
  simpa only [mul_pow,sq_abs,Real.sq_sqrt (Matrix.posSemidef_gram ℝ _).det_nonneg] using he

theorem real_bound (v : Fin m → E) (hv : LinearIndependent ℝ v) {C : ℝ}
    (hC : (∏ i, ‖v i‖) ≤ C * Real.sqrt (Matrix.gram ℝ v).det) (a : Fin m → ℝ) (i : Fin m) :
    |a i| * ‖v i‖ ≤ C * ‖∑ j, a j • v j‖ := by
  let x := ∑ j, a j • v j
  have hp := Real.sqrt_pos.mpr ((Matrix.posDef_gram_iff_linearIndependent.mpr hv).det_pos)
  have h := gram_hadamard (Function.update v i x)
  rw [gram_volume_update v hv a i] at h
  have hprod : (∏ j, ‖Function.update v i x j‖) * ‖v i‖ = ‖x‖ * ∏ j, ‖v j‖ := by
    have hu := univ.mul_prod_erase (fun j => ‖Function.update v i x j‖) (mem_univ i)
    have he : ∏ j ∈ univ.erase i, ‖Function.update v i x j‖ = ∏ j ∈ univ.erase i, ‖v j‖ :=
      prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [←hu,he,Function.update_self,mul_assoc,prod_erase_mul _ _ (mem_univ i)]
  apply (mul_le_mul_iff_left₀ hp).mp
  calc
    _ = (|a i| * Real.sqrt (Matrix.gram ℝ v).det) * ‖v i‖ := by ring
    _ ≤ (∏ j, ‖Function.update v i x j‖) * ‖v i‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = ‖x‖ * ∏ j, ‖v j‖ := hprod
    _ ≤ ‖x‖ * (C * Real.sqrt (Matrix.gram ℝ v).det) := mul_le_mul_of_nonneg_left hC (norm_nonneg _)
    _ = _ := by unfold x; ring

theorem integer_bound (v : Fin m → E) (hv : LinearIndependent ℝ v) {C : ℝ}
    (hC : (∏ i, ‖v i‖) ≤ C * Real.sqrt (Matrix.gram ℝ v).det) (a : Fin m → ℤ) (i : Fin m) :
    |(a i:ℝ)| * ‖v i‖ ≤ C * ‖∑ j, a j • v j‖ := by
  simpa only [Int.cast_smul_eq_zsmul] using real_bound v hv hC (fun j => (a j:ℝ)) i

theorem basis_bound {Λ : Submodule ℤ E} (b : Basis (Fin m) ℤ Λ) {C : ℝ}
    (hC : (∏ i, ‖(b i:E)‖) ≤ C * Real.sqrt (Matrix.gram ℝ (fun i => (b i:E))).det)
    (x : Λ) (i : Fin m) :
    |((b.repr x i:ℤ):ℝ)| * ‖(b i:E)‖ ≤ C * ‖(x:E)‖ := by
  let v := fun i => (b i:E)
  have hv : LinearIndependent ℝ v := by
    apply Matrix.linearIndependent_of_det_gram_ne_zero
    intro he
    have hp : 0 < ∏ i, ‖(b i:E)‖ := prod_pos fun j _ =>
      norm_pos_iff.mpr (fun h => b.ne_zero j (Subtype.ext h))
    rw [show (Matrix.gram ℝ (fun i => (b i:E))).det = 0 from he,Real.sqrt_zero,mul_zero] at hC
    exact hp.not_ge hC
  have hsum : ∑ j, b.repr x j • v j = (x:E) := by
    have h := congrArg Subtype.val (b.sum_repr x)
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower] using h
  have h := integer_bound v hv hC (fun j => b.repr x j) i
  rwa [hsum] at h

end MaynardGramCoordinates

namespace MaynardReducedBasis

open Module Finset MaynardProjection
open scoped Classical

noncomputable section

def reductionConstant (m : ℕ) : ℝ := 2^(m.choose 2)

theorem reductionConstant_ge_one (m : ℕ) : 1 ≤ reductionConstant m :=
  one_le_pow₀ (by norm_num : (1:ℝ)≤2)

theorem reductionConstant_succ (m : ℕ) :
    reductionConstant (m+1) = 2^m * reductionConstant m := by
  unfold reductionConstant
  rw [show (m+1).choose 2 = m.choose 1 + m.choose 2 from Nat.choose_succ_succ m 1,
    Nat.choose_one_right,pow_add]

private theorem basis_from_lifts {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {m : ℕ} (v : M) (hv : ∀ a : ℤ, a • v = 0 → a = 0) (T : M →ₗ[ℤ] N) (hvT : T v = 0)
    (hker : ∀ y : M, T y = 0 → ∃ a : ℤ, a • v = y)
    (b : Basis (Fin m) ℤ N) (w : Fin m → M) (hw : ∀ i, T (w i) = b i) :
    ∃ B : Basis (Fin (m+1)) ℤ M, B 0 = v ∧ ∀ i : Fin m, B i.succ = w i := by
  let W : Fin (m+1) → M := Fin.cons v w
  have hi : LinearIndependent ℤ W := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    simp only [W,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ] at hc
    have hT := congrArg T hc
    simp only [map_add,map_zsmul,hvT,smul_zero,zero_add,map_sum,hw,map_zero] at hT
    have htail : ∀ i : Fin m, c i.succ = 0 :=
      (Fintype.linearIndependent_iff.mp b.linearIndependent) (fun i => c i.succ) hT
    simp only [htail,zero_smul,sum_const_zero,add_zero] at hc
    have hhead : c 0 = 0 := hv _ hc
    exact Fin.cases hhead htail
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range W) := by
    intro x _
    let u := ∑ i : Fin m, b.repr (T x) i • w i
    have hu : T u = T x := by
      unfold u
      simp only [map_sum,map_zsmul,hw,Basis.sum_repr]
    have hz : T (x-u) = 0 := by rw [map_sub,hu,sub_self]
    obtain ⟨a,ha⟩ := hker (x-u) hz
    apply (Submodule.mem_span_range_iff_exists_fun ℤ).mpr
    refine ⟨(Fin.cons a (fun i => b.repr (T x) i) : Fin (m+1) → ℤ),?_⟩
    simp only [W,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    exact (congrArg (fun z => z+u) ha).trans (sub_add_cancel x u)
  refine ⟨Basis.mk hi hsp,?_,?_⟩
  · rw [Basis.coe_mk]
    rfl
  · intro i
    rw [Basis.coe_mk]
    exact Fin.cons_succ ..

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

private def projectedMap (Λ : Submodule ℤ E) (π : E →ₗ[ℝ] E) :
    Λ →ₗ[ℤ] Λ.map (π.restrictScalars ℤ) :=
  ((π.restrictScalars ℤ).comp Λ.subtype).codRestrict _ fun w => ⟨w.val,w.property,rfl⟩

private theorem lift_basis (Λ : Submodule ℤ E) (v : Λ) (hv : (v:E) ≠ 0) (π : E →ₗ[ℝ] E)
    (hπ : π (v:E) = 0)
    (hlift : ∀ y : Λ.map (π.restrictScalars ℤ), ∃ w : Λ,
      π (w:E) = (y:E) ∧ ‖(w:E)‖ ≤ 2*‖(y:E)‖)
    (hker : ∀ w : Λ, π (w:E) = 0 → ∃ a : ℤ, a • (v:E) = (w:E))
    (b : Basis (Fin m) ℤ (Λ.map (π.restrictScalars ℤ))) :
    ∃ B : Basis (Fin (m+1)) ℤ Λ, B 0 = v ∧
      (∀ i : Fin m, π (B i.succ:E) = (b i:E)) ∧
      (∀ i : Fin m, ‖(B i.succ:E)‖ ≤ 2 * ‖(b i:E)‖) := by
  let T := projectedMap Λ π
  have hv' (a : ℤ) (ha : a • v = 0) : a = 0 := by
    have hz : (a:ℝ) • (v:E) = 0 := by
      rw [Int.cast_smul_eq_zsmul]
      exact congrArg Subtype.val ha
    exact_mod_cast (smul_eq_zero.mp hz).resolve_right hv
  have ht : T v = 0 := Subtype.ext hπ
  have hk (y : Λ) (hy : T y = 0) : ∃ a : ℤ, a • v = y := by
    obtain ⟨a,ha⟩ := hker y (congrArg Subtype.val hy)
    exact ⟨a,Subtype.ext ha⟩
  choose w hw hw' using fun i => hlift (b i)
  have hwT (i) : T (w i) = b i := Subtype.ext (hw i)
  obtain ⟨B,hzero,hsucc⟩ := basis_from_lifts v hv' T ht hk b w hwT
  refine ⟨B,hzero,fun i => ?_,fun i => ?_⟩
  · rw [hsucc]
    exact hw i
  · rw [hsucc]
    exact hw' i


private theorem product_step {Λ : Submodule ℤ E} (v : Λ) (b : Basis (Fin m) ℤ (projected Λ v))
    (B : Basis (Fin (m+1)) ℤ Λ) (hzero : B 0 = v)
    (hproj : ∀ i : Fin m, proj (v:E) (B i.succ:E) = (b i:E))
    (hlen : ∀ i : Fin m, ‖(B i.succ:E)‖ ≤ 2 * ‖(b i:E)‖)
    (hprod : (∏ i, ‖(b i:E)‖) ≤
      reductionConstant m * Real.sqrt (Matrix.gram ℝ (fun i => (b i:E))).det) :
    (∏ i, ‖(B i:E)‖) ≤
      reductionConstant (m+1) * Real.sqrt (Matrix.gram ℝ (fun i => (B i:E))).det := by
  let tails := fun i : Fin m => (B i.succ:E)
  have hB : (fun i => (B i:E)) = (Fin.cons (v:E) tails : Fin (m+1) → E) := by
    funext i
    cases i using Fin.cases with
    | zero => rw [hzero,Fin.cons_zero]
    | succ i => rw [Fin.cons_succ]
  have he : (fun i => proj (v:E) (tails i)) = fun i => (b i:E) := funext hproj
  rw [Fin.prod_univ_succ,hzero,hB,MaynardGramProjection.sqrt_gram_cons,he,reductionConstant_succ]
  calc
    _ ≤ ‖(v:E)‖ * ∏ i : Fin m, (2 * ‖(b i:E)‖) :=
      mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hlen i))
        (norm_nonneg _)
    _ = ‖(v:E)‖ * (2^m * ∏ i, ‖(b i:E)‖) := by
      rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    _ ≤ ‖(v:E)‖ * (2^m * (reductionConstant m *
          Real.sqrt (Matrix.gram ℝ (fun i => (b i:E))).det)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (by positivity)) (norm_nonneg _)
    _ = _ := by ring

variable [FiniteDimensional ℝ E]

theorem projection_rank (Λ : Submodule ℤ E) (v : Λ) (hv : (v:E) ≠ 0)
    (hmin : ∀ w : Λ, (w:E) ≠ 0 → ‖(v:E)‖ ≤ ‖(w:E)‖) :
    finrank ℤ Λ = finrank ℤ (projected Λ v) + 1 := by
  obtain ⟨hdisc,hlift,hker⟩ := short_projection Λ v hv hmin
  obtain ⟨B,_,_⟩ := lift_basis Λ v hv (proj (v:E)) (proj_self _) hlift hker
    (finBasis ℤ (projected Λ v))
  rw [finrank_eq_card_basis B,Fintype.card_fin]

private theorem exists_short_product (Λ : Submodule ℤ E) [DiscreteTopology Λ] (hm : finrank ℤ Λ = m) :
    ∃ b : Basis (Fin m) ℤ Λ, (∏ i, ‖(b i:E)‖) ≤
      reductionConstant m * Real.sqrt (Matrix.gram ℝ (fun i => (b i:E))).det ∧
      ∀ i : Fin m, i.val = 0 → ∀ y : Λ, (y:E) ≠ 0 → ‖(b i:E)‖ ≤ ‖(y:E)‖ := by
  induction m generalizing Λ with
  | zero =>
    refine ⟨finBasisOfFinrankEq ℤ Λ hm, ?_, fun i => Fin.elim0 i⟩
    rw [Matrix.det_isEmpty,Real.sqrt_one,mul_one,Fintype.prod_empty]
    exact reductionConstant_ge_one 0
  | succ m ih =>
    have hΛ : Λ ≠ ⊥ := by
      intro h
      have hz : finrank ℤ Λ = 0 := by rw [h]; simp
      omega
    obtain ⟨v,hv,hmin⟩ := exists_shortest Λ hΛ
    obtain ⟨hdisc,hlift,hker⟩ := short_projection Λ v hv hmin
    have hrank : finrank ℤ (projected Λ v) = m :=
      Nat.add_right_cancel ((projection_rank Λ v hv hmin).symm.trans hm)
    obtain ⟨b,hb,_⟩ := ih (projected Λ v) hrank
    obtain ⟨B,hzero,hproj,hlen⟩ := lift_basis Λ v hv (proj (v:E)) (proj_self _) hlift hker b
    refine ⟨B,product_step v b B hzero hproj hlen hb,fun i hi => ?_⟩
    rw [show i = 0 from Fin.ext hi,hzero]
    exact hmin


theorem exists_sorted_reduced_basis (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (hm : finrank ℤ Λ = m) :
    ∃ b : Basis (Fin m) ℤ Λ, Monotone (fun i => ‖(b i:E)‖) ∧
      (∀ i : Fin m, i.val = 0 → ∀ y : Λ, (y:E) ≠ 0 → ‖(b i:E)‖ ≤ ‖(y:E)‖) ∧
      (∏ i, ‖(b i:E)‖) ≤ reductionConstant m * Real.sqrt (Matrix.gram ℝ (fun i => (b i:E))).det ∧
      ∀ x : Λ, ∀ i, |((b.repr x i:ℤ):ℝ)| * ‖(b i:E)‖ ≤ reductionConstant m * ‖(x:E)‖ := by
  obtain ⟨b,hb,hfirst⟩ := exists_short_product Λ hm
  let v := fun i => (b i:E)
  let σ := Tuple.sort (fun i => ‖v i‖)
  let B := b.reindex σ.symm
  have hB (i : Fin m) : (B i:E) = v (σ i) := by
    rw [show B = b.reindex σ.symm from rfl,Basis.reindex_apply]
    rfl
  have hmono : Monotone (fun i => ‖(B i:E)‖) := by
    simp_rw [hB]
    exact Tuple.monotone_sort (fun i => ‖v i‖)
  have hprod : (∏ i, ‖(B i:E)‖) ≤
      reductionConstant m * Real.sqrt (Matrix.gram ℝ (fun i => (B i:E))).det := by
    simp_rw [hB]
    have heq : (Matrix.gram ℝ (fun i => v (σ i))).det = (Matrix.gram ℝ v).det :=
      Matrix.det_submatrix_equiv_self σ (Matrix.gram ℝ v)
    rw [heq,Equiv.prod_comp σ (fun i => ‖v i‖)]
    exact hb
  refine ⟨B,hmono,?_,hprod,MaynardGramCoordinates.basis_bound B hprod⟩
  intro i hi y hy
  have hle : i ≤ σ.symm i := Fin.le_def.mpr (by omega)
  apply (hmono hle).trans
  change ‖(B (σ.symm i):E)‖ ≤ _
  rw [hB,Equiv.apply_symm_apply]
  exact hfirst i hi y hy

theorem exists_reduced_basis (Λ : Submodule ℤ E) [DiscreteTopology Λ] (hm : finrank ℤ Λ = m) :
    ∃ b : Basis (Fin m) ℤ Λ, (∏ i, ‖(b i:E)‖) ≤
      reductionConstant m * Real.sqrt (Matrix.gram ℝ (fun i => (b i:E))).det ∧
      ∀ x : Λ, ∀ i, |((b.repr x i:ℤ):ℝ)| * ‖(b i:E)‖ ≤ reductionConstant m * ‖(x:E)‖ := by
  obtain ⟨b,_,_,hb,hc⟩ := exists_sorted_reduced_basis Λ hm
  exact ⟨b,hb,hc⟩

end
end MaynardReducedBasis
