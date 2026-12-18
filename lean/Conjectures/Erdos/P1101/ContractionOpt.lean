import Mathlib
import Conjectures.Erdos.P1101.TensorRecords

noncomputable section

open scoped Classical InnerProductSpace
open Module Finset Filter

namespace Conjectures.Erdos.P1101

variable {V I : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {p q m D₀ P₀ : ℕ} {σ h : ℝ} {T : V →ₗ[ℝ] V}

def volFrame (u : Fin p → V) : ℝ := Real.sqrt (frameSq u)

def weightTerm (m D₀ : ℕ) (u : Fin p → V) (T : V →ₗ[ℝ] V) : ℝ :=
  (max (1 : ℝ) ((m : ℝ) * volFrame (fun col => T (u col)))) ^ (-(1 : ℝ) / (D₀ : ℝ))

def Z_sum [Fintype I] (m D₀ : ℕ) (u : I → Fin p → V) (T : V →ₗ[ℝ] V) : ℝ :=
  ∑ idx : I, weightTerm m D₀ (u idx) T

def varObj [Fintype I] (m D₀ P₀ : ℕ) (u : I → Fin p → V) (T : V →ₗ[ℝ] V) : ℝ :=
  |LinearMap.det T| ^ P₀ * (Z_sum m D₀ u T) ^ m

def frameWeight [Fintype I] (m D₀ : ℕ) (u : I → Fin p → V) (T : V →ₗ[ℝ] V) (idx : I) : ℝ :=
  weightTerm m D₀ (u idx) T / Z_sum m D₀ u T

def imagePlane (u : Fin p → V) (T : V →ₗ[ℝ] V) : Submodule ℝ V :=
  Submodule.span ℝ (Set.range (fun col => T (u col)))

def bigFrames [Fintype I] (u : I → Fin p → V) (T : V →ₗ[ℝ] V) : Finset I :=
  univ.filter (fun idx => 1 ≤ frameSq (fun col => T (u idx col)))

def optA (A₀ D₀ P₀ : ℕ) := max (1 : ℝ) (max (A₀ : ℝ) (8 * (D₀ : ℝ) * (P₀ : ℝ)))

def optAlpha (D₀ P₀ : ℕ) := 1 / (2 * (D₀ : ℝ) * (P₀ : ℝ))

theorem optimizer_parameters (p : ℕ) (hσ : 0 < σ) (hh : 0 < h) :
    ∃ D₀ P₀ : ℕ, 1 ≤ D₀ ∧ 1 ≤ P₀ ∧ ((p : ℝ) + 1) / D₀ ≤ σ / 4 ∧
      ((p : ℝ) + 1) / ((D₀ : ℝ) * P₀) ≤ h := by
  let den := ⌈((p : ℝ) + 1) / (σ / 4)⌉₊
  have hd : 0 < den := Nat.ceil_pos.mpr (by positivity)
  have hdr : 0 < (den : ℝ) := by exact_mod_cast hd
  let power := ⌈((p : ℝ) + 1) / (h * den)⌉₊
  have hp : 0 < power := Nat.ceil_pos.mpr (by positivity)
  refine ⟨den, power, hd, hp, ?_, ?_⟩
  · rw [div_le_iff₀ hdr, mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < σ / 4)).mp (Nat.le_ceil _)
  · rw [div_le_iff₀ (by positivity), ← mul_assoc, mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < h * den)).mp (Nat.le_ceil _)

theorem weightTerm_pos (m D₀ : ℕ) (vec : Fin p → V) (T : V →ₗ[ℝ] V) :
    0 < weightTerm m D₀ vec T :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _

theorem weightTerm_le_one (m D₀ : ℕ) (vec : Fin p → V) (T : V →ₗ[ℝ] V) :
    weightTerm m D₀ vec T ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (le_max_left _ _)
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))

variable [FiniteDimensional ℝ V]

theorem weightTerm_mono (m D₀ : ℕ) (vec : Fin p → V) (T : V →ₗ[ℝ] V)
    {post : V →ₗ[ℝ] V} (hs : smallMap post 1) :
    weightTerm m D₀ vec T ≤ weightTerm m D₀ vec (post.comp T) := by
  have hvol := grid_frame_bound post hs (T ∘ vec)
  rw [one_pow, one_mul] at hvol
  exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (max_le_max le_rfl (mul_le_mul_of_nonneg_left hvol (Nat.cast_nonneg m)))
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))

set_option maxHeartbeats 600000 in
theorem volFrame_le {bound : ℝ} (hb : 0 ≤ bound) (vec : Fin p → V)
    (hn : ∀ col, ‖vec col‖ ≤ bound) : volFrame vec ≤ bound ^ p := by
  by_cases hi : LinearIndependent ℝ vec
  · let plane := Submodule.span ℝ (Set.range vec)
    let cols : Fin p → plane := fun col => ⟨vec col, Submodule.subset_span (Set.mem_range_self col)⟩
    have hdim : finrank ℝ plane = Fintype.card (Fin p) := finrank_span_eq_card hi
    let basis := InnerProductSpace.gramSchmidtOrthonormalBasis hdim cols
    have hdet : basis.toBasis.det cols = ∏ col, inner ℝ (basis col) (cols col) :=
      InnerProductSpace.gramSchmidtOrthonormalBasis_det hdim cols
    have hmat : Matrix.gram ℝ vec = (basis.toBasis.toMatrix cols).conjTranspose *
        basis.toBasis.toMatrix cols := by
      change Matrix.gram ℝ cols = _
      rw [Matrix.gram_eq_conjTranspose_mul basis]
      have heq : (Matrix.of fun left right => basis.repr (cols right) left) =
          basis.toBasis.toMatrix cols := by
        ext left right
        simp only [Matrix.of_apply, Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
      rw [heq]
    rw [volFrame, frameSq, hmat, Matrix.det_mul, Matrix.det_conjTranspose, star_trivial,
      ← sq, Real.sqrt_sq_eq_abs, ← Basis.det_apply, hdet, Finset.abs_prod]
    calc
      _ ≤ ∏ _col : Fin p, bound := by
        apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
        intro col _
        apply (abs_real_inner_le_norm _ _).trans
        rw [basis.orthonormal.1 col, one_mul]
        exact hn col
      _ = _ := by simp
  · have hz : (Matrix.gram ℝ vec).det = 0 := by
      by_contra hne
      exact hi (Matrix.linearIndependent_of_det_gram_ne_zero hne)
    rw [volFrame, frameSq, hz, Real.sqrt_zero]
    exact pow_nonneg hb _

theorem smallMap_compact : IsCompact {trans : V →L[ℝ] V | smallMap trans.toLinearMap 1} := by
  have heq : {trans : V →L[ℝ] V | smallMap trans.toLinearMap 1} =
      Metric.closedBall (0 : V →L[ℝ] V) 1 := by
    ext trans
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun hs => trans.opNorm_le_bound zero_le_one hs, fun hs point =>
      (trans.le_opNorm point).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))⟩
  rw [heq]
  exact isCompact_closedBall _ _

theorem injective_of_det_ne {trans : V →ₗ[ℝ] V} (hd : trans.det ≠ 0) : Function.Injective trans :=
  LinearMap.ker_eq_bot.mp (by_contra fun hne => hd (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hne))

section Variational

variable [Fintype I] {u : I → Fin p → V}

omit [FiniteDimensional ℝ V] in
theorem Z_sum_pos (m D₀ : ℕ) (u : I → Fin p → V) (T : V →ₗ[ℝ] V)
    (hi : 0 < Fintype.card I) : 0 < Z_sum m D₀ u T := by
  have := Fintype.card_pos_iff.mp hi
  exact sum_pos (fun _ _ => weightTerm_pos _ _ _ _) univ_nonempty

omit [FiniteDimensional ℝ V] in
theorem Z_sum_le_card (m D₀ : ℕ) (u : I → Fin p → V) (T : V →ₗ[ℝ] V) :
    Z_sum m D₀ u T ≤ (Fintype.card I : ℝ) := by
  calc
    _ ≤ ∑ _idx : I, (1 : ℝ) := sum_le_sum fun _ _ => weightTerm_le_one _ _ _ _
    _ = _ := by simp

omit [FiniteDimensional ℝ V] in
theorem frameWeight_nonneg (m D₀ : ℕ) (u : I → Fin p → V) (T : V →ₗ[ℝ] V) (idx : I) :
    0 ≤ frameWeight m D₀ u T idx := div_nonneg (weightTerm_pos _ _ _ _).le
  (sum_nonneg fun _ _ => (weightTerm_pos _ _ _ _).le)

omit [FiniteDimensional ℝ V] in
theorem varObj_continuous (m D₀ P₀ : ℕ) (u : I → Fin p → V) :
    Continuous fun trans : V →L[ℝ] V => varObj m D₀ P₀ u trans.toLinearMap := by
  have hd : Continuous fun trans : V →L[ℝ] V => LinearMap.det trans.toLinearMap :=
    ContinuousLinearMap.continuous_det
  apply (hd.abs.pow P₀).mul
  apply Continuous.pow
  apply continuous_finsetSum
  intro idx _
  unfold weightTerm volFrame frameSq
  apply Continuous.rpow_const _ (fun _ => Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one
    (le_max_left _ _))))
  apply continuous_const.max
  apply continuous_const.mul
  apply Continuous.sqrt
  apply Continuous.matrix_det
  apply continuous_matrix
  intro left right
  simp only [Matrix.gram_apply, ContinuousLinearMap.coe_coe]
  fun_prop

theorem exists_varObj_maximizer (m D₀ P₀ : ℕ) (u : I → Fin p → V) :
    ∃ trans : V →ₗ[ℝ] V, smallMap trans 1 ∧
      ∀ post, smallMap post 1 → varObj m D₀ P₀ u post ≤ varObj m D₀ P₀ u trans := by
  obtain ⟨trans, hs, hmax⟩ := (smallMap_compact (V := V)).exists_isMaxOn
    ⟨ContinuousLinearMap.id ℝ V, fun point => by simp⟩ (varObj_continuous m D₀ P₀ u).continuousOn
  exact ⟨trans.toLinearMap, hs, fun post hp => hmax (a := post.toContinuousLinearMap) hp⟩

theorem Z_sum_identity_lower (D₀ : ℕ) (hm : 1 ≤ (m : ℝ))
    (hn : ∀ idx col, ‖u idx col‖ ≤ (m : ℝ)) :
    (Fintype.card I : ℝ) * (m : ℝ) ^ (-(((p : ℝ) + 1) / D₀)) ≤ Z_sum m D₀ u LinearMap.id := by
  have hpow : (m : ℝ) ^ (-(((p : ℝ) + 1) / D₀)) =
      ((m : ℝ) ^ (p + 1)) ^ (-(1 : ℝ) / D₀) := by
    rw [← Real.rpow_natCast_mul (by positivity)]
    push_cast
    congr 1
    ring
  rw [hpow, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro idx _
  apply Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  refine max_le (one_le_pow₀ hm) ?_
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left (volFrame_le (by positivity) _ (hn idx)) (by positivity)

set_option maxHeartbeats 500000 in
theorem maximizer_bounds (hm : 1 ≤ (m : ℝ)) (hp : 1 ≤ P₀) (hd : 1 ≤ D₀)
    (hi : 0 < Fintype.card I) (hn : ∀ idx col, ‖u idx col‖ ≤ (m : ℝ))
    (hh : ((p : ℝ) + 1) / ((D₀ : ℝ) * P₀) ≤ h) (hs : smallMap T 1)
    (hmax : ∀ post, smallMap post 1 → varObj m D₀ P₀ u post ≤ varObj m D₀ P₀ u T) :
    T.det ≠ 0 ∧ Z_sum m D₀ u LinearMap.id ≤ Z_sum m D₀ u T ∧
      (m : ℝ) ^ (-(h * (m : ℝ))) ≤ |T.det| ∧
      (Fintype.card I : ℝ) * (m : ℝ) ^ (-(((p : ℝ) + 1) / D₀)) ≤ Z_sum m D₀ u T := by
  have hm0 : 0 < (m : ℝ) := zero_lt_one.trans_le hm
  have hp0 : 0 < (P₀ : ℝ) := by positivity
  have hd0 : 0 < (D₀ : ℝ) := by positivity
  have hdet := grid_normDet_le T hs
  rw [LinearMap.normDet_eq_abs_det, one_pow] at hdet
  have hcmp := hmax LinearMap.id (fun point => by simp)
  rw [varObj, varObj, LinearMap.det_id, abs_one, one_pow, one_mul] at hcmp
  have hz := Z_sum_pos m D₀ u T hi
  have hzle : Z_sum m D₀ u LinearMap.id ≤ Z_sum m D₀ u T := by
    apply le_of_pow_le_pow_left₀ (n := m) (by exact_mod_cast hm0.ne') hz.le
    exact hcmp.trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) hdet))
  have hlow := Z_sum_identity_lower D₀ hm hn
  have hbound : (m : ℝ) ^ (-(h * (m : ℝ))) ≤ |T.det| := by
    apply le_of_pow_le_pow_left₀ (n := P₀) (by omega) (abs_nonneg _)
    apply le_of_mul_le_mul_right _ (pow_pos hz m)
    apply le_trans _ hcmp
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hlow m)
    rw [mul_pow, mul_comm ((Fintype.card I : ℝ) ^ m)]
    refine mul_le_mul ?_ (pow_le_pow_left₀ hz.le (Z_sum_le_card _ _ _ _) m)
      (by positivity) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul_natCast (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le hm
    rw [← div_div] at hh
    have hh' := (div_le_iff₀ hp0).mp hh
    nlinarith [mul_le_mul_of_nonneg_right hh' hm0.le]
  exact ⟨abs_pos.mp ((Real.rpow_pos_of_pos hm0 _).trans_le hbound), hzle, hbound, hlow.trans hzle⟩

omit [FiniteDimensional ℝ V] in
theorem collapsed_or_heavy (hm : 1 ≤ (m : ℝ)) (hlarge : 8 ≤ (m : ℝ) ^ (σ / 4))
    (hden : ((p : ℝ) + 1) / D₀ ≤ σ / 4)
    (hcard : (m : ℝ) ^ (1 + σ) ≤ (Fintype.card I : ℝ))
    (hlow : (Fintype.card I : ℝ) * (m : ℝ) ^ (-(((p : ℝ) + 1) / D₀)) ≤ Z_sum m D₀ u T) :
    (m : ℝ) ^ (1 + σ / 2) ≤
        ((univ.filter (fun idx => frameSq (fun col => T (u idx col)) < 1)).card : ℝ) ∨
      (7 : ℝ) / 8 ≤ ∑ idx ∈ bigFrames u T, frameWeight m D₀ u T idx := by
  have hm0 := zero_lt_one.trans_le hm
  have hz : 8 * (m : ℝ) ^ (1 + σ / 2) ≤ Z_sum m D₀ u T := by
    calc
      _ ≤ (m : ℝ) ^ (σ / 4) * (m : ℝ) ^ (1 + σ / 2) := by gcongr
      _ ≤ (m : ℝ) ^ (1 + σ) * (m : ℝ) ^ (-(((p : ℝ) + 1) / D₀)) := by
        rw [← Real.rpow_add hm0, ← Real.rpow_add hm0]
        exact Real.rpow_le_rpow_of_exponent_le hm (by linarith)
      _ ≤ _ := (mul_le_mul_of_nonneg_right hcard (by positivity)).trans hlow
  have hz0 : 0 < Z_sum m D₀ u T := lt_of_lt_of_le (by positivity) hz
  refine or_iff_not_imp_left.mpr fun hsmall => ?_
  let bad := univ.filter (fun idx => frameSq (fun col => T (u idx col)) < 1)
  have hbad : ∑ idx ∈ bad, weightTerm m D₀ (u idx) T ≤ (bad.card : ℝ) := by
    simpa using sum_le_sum (s := bad) (fun idx _ => weightTerm_le_one m D₀ (u idx) T)
  have heq : (∑ idx ∈ bigFrames u T, weightTerm m D₀ (u idx) T) +
      (∑ idx ∈ bad, weightTerm m D₀ (u idx) T) = Z_sum m D₀ u T := by
    simpa only [bigFrames, bad, not_le, Z_sum] using sum_filter_add_sum_filter_not univ
      (fun idx => 1 ≤ frameSq (fun col => T (u idx col))) (fun idx => weightTerm m D₀ (u idx) T)
  unfold frameWeight
  rw [← sum_div, le_div_iff₀ hz0]
  have hlt : (bad.card : ℝ) < (m : ℝ) ^ (1 + σ / 2) := not_le.mp hsmall
  linarith

def supplyMap (T : V →ₗ[ℝ] V) : (V →ₗ[ℝ] V) →ₗ[ℝ] (V →ₗ[ℝ] V) where
  toFun op := T.comp (op.comp T.adjoint)
  map_add' left right := by ext point; simp
  map_smul' scalar op := by ext point; simp

omit [Fintype I] in
theorem transform_supply {A₀ : ℕ} (hd : T.det ≠ 0) (space : Submodule ℝ (V →ₗ[ℝ] V))
    (hdim : finrank ℝ space ≤ A₀ * m)
    (hsup : ∀ idx, ∃ op ∈ space, op ≠ 0 ∧ op.IsSymmetric ∧
      ∀ point, op point ∈ Submodule.span ℝ (Set.range (u idx))) :
    finrank ℝ (space.map (supplyMap T)) ≤ A₀ * m ∧
      ∀ idx, ∃ op ∈ space.map (supplyMap T), op ≠ 0 ∧ op.IsSymmetric ∧
        ∀ point, op point ∈ imagePlane (u idx) T := by
  have hinj := injective_of_det_ne hd
  have hsur : Function.Surjective T.adjoint := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_adjoint, LinearMap.finrank_range_of_inj hinj]
  refine ⟨(Submodule.finrank_map_le _ _).trans hdim, fun idx => ?_⟩
  obtain ⟨op, hm, hne, hsym, hmem⟩ := hsup idx
  refine ⟨supplyMap T op, ⟨op, hm, rfl⟩, ?_, hsym.conj_adjoint T,
    fun point => map_frame_span T (hmem (T.adjoint point))⟩
  intro hz
  apply hne
  ext point
  obtain ⟨pre, rfl⟩ := hsur point
  apply hinj
  rw [LinearMap.zero_apply, map_zero]
  exact LinearMap.congr_fun hz pre

end Variational

omit [FiniteDimensional ℝ V] in
private theorem halveAlong_inner {dir : V} (hu : ‖dir‖ = 1) (left right : V) :
    inner ℝ (halveAlong dir left) (halveAlong dir right) =
      inner ℝ left right - 3 / 4 * inner ℝ left dir * inner ℝ dir right := by
  simp only [halveAlong, LinearMap.add_apply, LinearMap.id_apply, outerOp_apply, smul_smul,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hu]
  rw [real_inner_comm dir left]
  ring

set_option maxHeartbeats 650000 in
theorem halveAlong_frameSq (vec : Fin p → V) {dir : V} (hu : ‖dir‖ = 1) :
    frameSq (halveAlong dir ∘ vec) =
      (1 - 3 / 4 * ‖(Submodule.span ℝ (Set.range vec)).starProjection dir‖ ^ 2) * frameSq vec := by
  let plane := Submodule.span ℝ (Set.range vec)
  let proj := plane.starProjection dir
  have hmem : proj ∈ plane := (plane.orthogonalProjectionOnto dir).property
  obtain ⟨coeff, heq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  let col : Fin p → ℝ := fun idx => -(3 / 4 : ℝ) * coeff idx
  let row : Fin p → ℝ := fun idx => inner ℝ dir (vec idx)
  have hcol : Matrix.gram ℝ vec * Matrix.replicateCol Unit col =
      Matrix.replicateCol Unit (fun idx => -(3 / 4 : ℝ) * inner ℝ (vec idx) dir) := by
    ext idx slot
    have horth := plane.starProjection_inner_eq_zero dir (vec idx)
      (Submodule.subset_span (Set.mem_range_self idx))
    rw [inner_sub_left, real_inner_comm (vec idx) dir,
      real_inner_comm (vec idx) (plane.starProjection dir)] at horth
    have hproj : inner ℝ (vec idx) dir = inner ℝ (vec idx) proj := sub_eq_zero.mp horth
    rw [Matrix.mul_apply, Matrix.replicateCol_apply, hproj, ← heq, inner_sum, mul_sum]
    apply sum_congr rfl
    intro other _
    rw [Matrix.gram_apply, Matrix.replicateCol_apply, real_inner_smul_right]
    unfold col
    ring
  have hgram : Matrix.gram ℝ (halveAlong dir ∘ vec) =
      Matrix.gram ℝ vec * (1 + Matrix.replicateCol Unit col * Matrix.replicateRow Unit row) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hcol]
    ext left right
    simp only [Matrix.gram_apply, Function.comp_apply, halveAlong_inner hu, Matrix.add_apply,
      Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply, Fintype.sum_unique, row]
    ring
  have hdot : row ⬝ᵥ col = -(3 / 4 : ℝ) * ‖proj‖ ^ 2 := by
    have horth := plane.starProjection_inner_eq_zero dir proj hmem
    rw [inner_sub_left] at horth
    have hproj : inner ℝ dir proj = ‖proj‖ ^ 2 :=
      (sub_eq_zero.mp horth).trans (real_inner_self_eq_norm_sq proj)
    rw [← hproj, ← heq, inner_sum, mul_sum]
    unfold dotProduct
    apply sum_congr rfl
    intro idx _
    rw [real_inner_smul_right]
    unfold row col
    ring
  rw [frameSq, hgram, Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow, hdot]
  change frameSq vec * (1 + -(3 / 4 : ℝ) * ‖proj‖ ^ 2) = (1 - 3 / 4 * ‖proj‖ ^ 2) * frameSq vec
  ring

omit [FiniteDimensional ℝ V] in
private theorem weight_gain (D₀ : ℕ) (vec : Fin p → V) (T post : V →ₗ[ℝ] V)
    {ratio : ℝ} (hr : 0 < ratio) (hm : 1 ≤ (m : ℝ) * ratio)
    (hbig : 1 ≤ frameSq (T ∘ vec))
    (hvol : volFrame (post ∘ T ∘ vec) ≤ ratio * volFrame (T ∘ vec)) :
    ratio ^ (-(1 : ℝ) / D₀) * weightTerm m D₀ vec T ≤ weightTerm m D₀ vec (post.comp T) := by
  have hv : 1 ≤ volFrame (T ∘ vec) := Real.one_le_sqrt.mpr hbig
  have hcap : 1 ≤ ratio * max 1 ((m : ℝ) * volFrame (T ∘ vec)) := by
    apply hm.trans
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_right (by positivity) hv).trans
      (le_max_right _ _)) hr.le
  unfold weightTerm
  rw [← Real.mul_rpow hr.le (le_trans zero_le_one (le_max_left _ _))]
  apply Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  refine max_le hcap ?_
  apply (mul_le_mul_of_nonneg_left hvol (Nat.cast_nonneg m)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le

private theorem sqrt_gain {mass : ℝ} (hl : 0 ≤ mass) (hu : mass ≤ 1) (hd : 1 ≤ D₀) :
    1 + 3 / (8 * (D₀ : ℝ)) * mass ≤ (Real.sqrt (1 - 3 / 4 * mass)) ^ (-(1 : ℝ) / D₀) := by
  have hdr : 1 ≤ (D₀ : ℝ) := by exact_mod_cast hd
  have hbase : 0 < 1 - 3 / 4 * mass := by linarith
  have hbern := rpow_one_add_le_one_add_mul_self (s := -(3 / 4 * mass)) (by linarith)
    (p := 1 / (2 * (D₀ : ℝ))) (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
  rw [← sub_eq_add_neg] at hbern
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hbase.le,
    show (1 / 2 : ℝ) * (-1 / D₀) = -(1 / (2 * (D₀ : ℝ))) by ring,
    Real.rpow_neg hbase.le, ← one_div, le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left hbern (by positivity : 0 ≤ 1 + 3 / (8 * (D₀ : ℝ)) * mass)).trans
  rw [show 1 / (2 * (D₀ : ℝ)) * -(3 / 4 * mass) = -(3 / (8 * (D₀ : ℝ)) * mass) by ring]
  nlinarith [sq_nonneg (3 / (8 * (D₀ : ℝ)) * mass)]

private theorem halve_gain (vec : Fin p → V) (T : V →ₗ[ℝ] V) {dir : V} (hu : ‖dir‖ = 1)
    (hm : 2 ≤ (m : ℝ)) (hd : 1 ≤ D₀) (hbig : 1 ≤ frameSq (T ∘ vec)) :
    3 / (8 * (D₀ : ℝ)) * (weightTerm m D₀ vec T * ‖(imagePlane vec T).starProjection dir‖ ^ 2) ≤
      weightTerm m D₀ vec ((halveAlong dir).comp T) - weightTerm m D₀ vec T := by
  let mass := ‖(imagePlane vec T).starProjection dir‖ ^ 2
  have hl : 0 ≤ mass := sq_nonneg _
  have hnorm := (imagePlane vec T).norm_starProjection_apply_le dir
  rw [hu] at hnorm
  have hub : mass ≤ 1 := pow_le_one₀ (norm_nonneg _) hnorm
  let ratio := Real.sqrt (1 - 3 / 4 * mass)
  have hr : 1 / 2 ≤ ratio := Real.le_sqrt_of_sq_le (by linarith)
  have hvol : volFrame (halveAlong dir ∘ T ∘ vec) ≤ ratio * volFrame (T ∘ vec) := by
    rw [volFrame, halveAlong_frameSq _ hu, Real.sqrt_mul]
    · exact le_rfl
    · change 0 ≤ 1 - 3 / 4 * mass
      linarith
  have hgain := weight_gain D₀ vec T (halveAlong dir) (show 0 < ratio by linarith)
    (show 1 ≤ (m : ℝ) * ratio by nlinarith) hbig hvol
  have hle := (mul_le_mul_of_nonneg_right (sqrt_gain hl hub hd)
    (weightTerm_pos m D₀ vec T).le).trans hgain
  change 3 / (8 * (D₀ : ℝ)) * (weightTerm m D₀ vec T * mass) ≤ _
  linarith

theorem optimizer_power_bound (hm : 0 < (m : ℝ)) (hp : P₀ ≤ m) :
    (2 : ℝ) ^ ((P₀ : ℝ) / m) ≤ 1 + 2 * (P₀ : ℝ) / m := by
  have hle : (P₀ : ℝ) / m ≤ 1 := (div_le_one hm).mpr (by exact_mod_cast hp)
  have hh := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) (by positivity) hle
  rw [one_add_one_eq_two, mul_one] at hh
  rw [mul_div_assoc]
  linarith [show 0 ≤ (P₀ : ℝ) / m by positivity]

section Comparison

variable [Fintype I] {u : I → Fin p → V}

omit [FiniteDimensional ℝ V] in
private theorem maximizer_compare (hs : smallMap T 1) (hne : T.det ≠ 0)
    (hmax : ∀ post, smallMap post 1 → varObj m D₀ P₀ u post ≤ varObj m D₀ P₀ u T)
    {post : V →ₗ[ℝ] V} (hpost : smallMap post 1) :
    |post.det| ^ P₀ * Z_sum m D₀ u (post.comp T) ^ m ≤ Z_sum m D₀ u T ^ m := by
  have hcmp := hmax (post.comp T) (fun point => (hpost _).trans (by rw [one_mul]; exact hs point))
  rw [varObj, varObj, LinearMap.det_comp, abs_mul, mul_pow, mul_comm (|post.det| ^ P₀),
    mul_assoc] at hcmp
  exact le_of_mul_le_mul_left hcmp (pow_pos (abs_pos.mpr hne) _)

private theorem halve_sum_le (hm : 2 ≤ (m : ℝ)) (hs : smallMap T 1) (hne : T.det ≠ 0)
    (hmax : ∀ post, smallMap post 1 → varObj m D₀ P₀ u post ≤ varObj m D₀ P₀ u T)
    (hz : 0 < Z_sum m D₀ u T) {dir : V} (hu : ‖dir‖ = 1) :
    Z_sum m D₀ u ((halveAlong dir).comp T) ≤ (2 : ℝ) ^ ((P₀ : ℝ) / m) * Z_sum m D₀ u T := by
  have hcmp := maximizer_compare hs hne hmax (halveAlong_small hu)
  rw [halveAlong_det hu, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, inv_pow,
    inv_mul_le_iff₀ (by positivity)] at hcmp
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  apply le_of_pow_le_pow_left₀ (n := m) (by exact_mod_cast hm0) (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ hm0, Real.rpow_natCast]
  exact hcmp

set_option maxHeartbeats 600000 in
private theorem maximizer_unit_bound (A₀ : ℕ) (hm : 2 ≤ (m : ℝ)) (hd : 1 ≤ D₀)
    (hs : smallMap T 1) (hne : T.det ≠ 0)
    (hmax : ∀ post, smallMap post 1 → varObj m D₀ P₀ u post ≤ varObj m D₀ P₀ u T)
    (hz : 0 < Z_sum m D₀ u T) (hp : (2 : ℝ) ^ ((P₀ : ℝ) / m) ≤ 1 + 2 * (P₀ : ℝ) / m)
    {dir : V} (hu : ‖dir‖ = 1) :
    ∑ idx ∈ bigFrames u T, frameWeight m D₀ u T idx * ‖(imagePlane (u idx) T).starProjection dir‖ ^ 2 ≤
      optA A₀ D₀ P₀ / m := by
  let mass := fun idx => ‖(imagePlane (u idx) T).starProjection dir‖ ^ 2
  let diff := fun idx => weightTerm m D₀ (u idx) ((halveAlong dir).comp T) - weightTerm m D₀ (u idx) T
  have hbound : 3 / (8 * (D₀ : ℝ)) * (∑ idx ∈ bigFrames u T, weightTerm m D₀ (u idx) T * mass idx) ≤
      2 * (P₀ : ℝ) / m * Z_sum m D₀ u T := by
    calc
      _ ≤ ∑ idx ∈ bigFrames u T, diff idx := by
        rw [mul_sum]
        exact sum_le_sum fun idx hidx => halve_gain _ _ hu hm hd (mem_filter.mp hidx).2
      _ ≤ ∑ idx, diff idx := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun idx _ _ => sub_nonneg.mpr (weightTerm_mono _ _ _ _ (halveAlong_small hu)))
      _ ≤ _ := by
        unfold diff
        rw [sum_sub_distrib]
        have hzle := (halve_sum_le hm hs hne hmax hz hu).trans (mul_le_mul_of_nonneg_right hp hz.le)
        unfold Z_sum at hzle ⊢
        linarith
  have hm0 : 0 < (m : ℝ) := by linarith
  have ha : 8 * (D₀ : ℝ) * P₀ ≤ optA A₀ D₀ P₀ := (le_max_right _ _).trans (le_max_right _ _)
  unfold frameWeight
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div, div_le_iff₀ hz]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 3 / (8 * (D₀ : ℝ)))
  apply hbound.trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hz.le
  field_simp
  nlinarith

theorem maximizer_frame_bound (A₀ : ℕ) (hm : 2 ≤ (m : ℝ)) (hd : 1 ≤ D₀)
    (hs : smallMap T 1) (hne : T.det ≠ 0)
    (hmax : ∀ post, smallMap post 1 → varObj m D₀ P₀ u post ≤ varObj m D₀ P₀ u T)
    (hz : 0 < Z_sum m D₀ u T) (hp : (2 : ℝ) ^ ((P₀ : ℝ) / m) ≤ 1 + 2 * (P₀ : ℝ) / m) :
    ∀ point : V, ∑ idx ∈ bigFrames u T, frameWeight m D₀ u T idx *
      ‖(imagePlane (u idx) T).starProjection point‖ ^ 2 ≤ optA A₀ D₀ P₀ / m * ‖point‖ ^ 2 := by
  intro point
  by_cases hpt : point = 0
  · simp [hpt]
  let dir := ‖point‖⁻¹ • point
  have hu : ‖dir‖ = 1 := by simp [dir, norm_smul, hpt]
  have hrepr : ‖point‖ • dir = point := smul_inv_smul₀ (norm_ne_zero_iff.mpr hpt) point
  apply le_trans _ (mul_le_mul_of_nonneg_right (maximizer_unit_bound A₀ hm hd hs hne hmax hz hp hu)
    (sq_nonneg ‖point‖))
  rw [sum_mul]
  apply sum_le_sum
  intro idx _
  have heq : (imagePlane (u idx) T).starProjection point =
      ‖point‖ • (imagePlane (u idx) T).starProjection dir := by rw [← map_smul, hrepr]
  rw [heq, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
  exact le_of_eq (by ring)

end Comparison

def shrinkPlane (plane : Submodule ℝ V) (scale : ℝ) : V →ₗ[ℝ] V :=
  LinearMap.id + plane.subtype.comp ((scale - 1) • plane.orthogonalProjectionOnto.toLinearMap)

theorem shrinkPlane_apply (plane : Submodule ℝ V) (scale : ℝ) (point : V) :
    shrinkPlane plane scale point = scale • point + (1 - scale) • planeᗮ.starProjection point := by
  change point + (scale - 1) • plane.starProjection point = _
  rw [Submodule.starProjection_orthogonal_val]
  module

private theorem shrinkPlane_norm (plane : Submodule ℝ V) {scale : ℝ} (hl : 0 ≤ scale)
    (hu : scale ≤ 1) (point : V) : ‖shrinkPlane plane scale point‖ ≤
      scale * ‖point‖ + (1 - scale) * ‖planeᗮ.starProjection point‖ := by
  rw [shrinkPlane_apply]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hl, Real.norm_of_nonneg (sub_nonneg.mpr hu)]

theorem shrinkPlane_small (plane : Submodule ℝ V) {scale : ℝ} (hl : 0 ≤ scale)
    (hu : scale ≤ 1) : smallMap (shrinkPlane plane scale) 1 := by
  intro point
  apply (shrinkPlane_norm plane hl hu point).trans
  nlinarith [mul_le_mul_of_nonneg_left (planeᗮ.norm_starProjection_apply_le point) (sub_nonneg.mpr hu)]

theorem shrinkPlane_det (plane : Submodule ℝ V) (scale : ℝ) :
    (shrinkPlane plane scale).det = scale ^ finrank ℝ plane := by
  let base := Module.finBasis ℝ V
  let innerBase := Module.finBasis ℝ plane
  let back := (scale - 1) • plane.orthogonalProjectionOnto.toLinearMap
  have heq : (LinearMap.id : plane →ₗ[ℝ] plane) + back.comp plane.subtype = scale • LinearMap.id := by
    apply LinearMap.ext
    intro point
    change point + (scale - 1) • plane.orthogonalProjectionOnto point = scale • point
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    module
  change LinearMap.det (LinearMap.id + plane.subtype.comp back) = _
  rw [← LinearMap.det_toMatrix base, map_add, LinearMap.toMatrix_id,
    LinearMap.toMatrix_comp base innerBase base, Matrix.det_one_add_mul_comm,
    ← LinearMap.toMatrix_comp innerBase base innerBase, ← LinearMap.toMatrix_id innerBase,
    ← map_add, LinearMap.det_toMatrix, heq, LinearMap.det_smul, LinearMap.det_id, mul_one]

theorem volFrame_post (vec : Fin p → V) (post : V →ₗ[ℝ] V) :
    volFrame (post ∘ vec) = (post.domRestrict (Submodule.span ℝ (Set.range vec))).normDet *
      volFrame vec := by
  let ortho := EuclideanSpace.basisFun (Fin p) ℝ
  let synth := ortho.toBasis.constr ℝ vec
  have evalVec (idx : Fin p) : synth (ortho idx) = vec idx := ortho.toBasis.constr_basis ℝ vec idx
  have src : synth.normDet ^ 2 = (Matrix.gram ℝ fun idx => synth (ortho idx)).det :=
    synth.normDet_sq_eq_det_gram ortho
  have dst : (post.comp synth).normDet ^ 2 =
      (Matrix.gram ℝ fun idx => post.comp synth (ortho idx)).det :=
    (post.comp synth).normDet_sq_eq_det_gram ortho
  rw [funext evalVec] at src
  simp only [LinearMap.comp_apply, evalVec] at dst
  have hrange : synth.range = Submodule.span ℝ (Set.range vec) := Basis.constr_range _ _
  rw [volFrame, volFrame, frameSq, frameSq, Function.comp_def, ← dst, ← src,
    Real.sqrt_sq (post.comp synth).normDet_nonneg, Real.sqrt_sq synth.normDet_nonneg,
    LinearMap.normDet_comp]
  have hrest := congrArg (fun space : Submodule ℝ V => (post.domRestrict space).normDet) hrange
  exact congrArg (· * synth.normDet) hrest

theorem shrinkPlane_vol (vec : Fin p → V) (plane : Submodule ℝ V) {scale : ℝ}
    (hl : 0 ≤ scale) (hu : scale ≤ 1) {point : V}
    (hmem : point ∈ Submodule.span ℝ (Set.range vec)) (hn : ‖point‖ = 1)
    (hd : ‖planeᗮ.starProjection point‖ ≤ scale) :
    volFrame (shrinkPlane plane scale ∘ vec) ≤ 2 * scale * volFrame vec := by
  let space := Submodule.span ℝ (Set.range vec)
  let post := shrinkPlane plane scale
  have hs := shrinkPlane_small plane hl hu
  have hnorm : ‖post point‖ ≤ 2 * scale := by
    apply (shrinkPlane_norm plane hl hu point).trans
    rw [hn]
    nlinarith [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hu)]
  have hlow := grid_normDet_lower (post.domRestrict space) (fun vec => hs vec) ⟨point, hmem⟩
  change (post.domRestrict space).normDet * ‖point‖ ≤ ‖post point‖ at hlow
  rw [hn, mul_one] at hlow
  rw [volFrame_post]
  exact mul_le_mul_of_nonneg_right (hlow.trans hnorm) (Real.sqrt_nonneg _)

private theorem cluster_power_gain {param : ℝ} (ht : 0 < param) (hd : 1 ≤ D₀) :
    1 / (2 * param ^ 2) ≤ (2 * param ^ (2 * D₀)) ^ (-(1 : ℝ) / D₀) := by
  have hdr : 1 ≤ (D₀ : ℝ) := by exact_mod_cast hd
  have hle : (-1 : ℝ) ≤ -1 / D₀ := by rw [le_div_iff₀ (by positivity)]; linarith
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul ht.le]
  have heq : ((↑(2 * D₀) : ℝ) * (-1 / D₀)) = -((2 : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [heq, Real.rpow_neg ht.le, Real.rpow_natCast, one_div, mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle

private theorem cluster_det_bound (plane : Submodule ℝ V) {param : ℝ} (ht : 0 < param)
    (ht1 : param ≤ 1) (hd : 1 ≤ D₀) (hp : 1 ≤ P₀)
    (hr : (finrank ℝ plane : ℝ) ≤ optAlpha D₀ P₀ * m) :
    param ^ m ≤ |(shrinkPlane plane (param ^ (2 * D₀))).det| ^ P₀ := by
  rw [shrinkPlane_det, abs_of_pos (by positivity), ← pow_mul, ← pow_mul]
  apply pow_le_pow_of_le_one ht.le ht1
  have hdim : (((2 * D₀) * (finrank ℝ plane * P₀) : ℕ) : ℝ) ≤ (m : ℝ) := by
    push_cast
    unfold optAlpha at hr
    field_simp at hr
    nlinarith
  exact_mod_cast hdim

section Cluster

variable [Fintype I] {u : I → Fin p → V}

private theorem cluster_sum_gain (plane : Submodule ℝ V) {param : ℝ} (ht : 0 < param)
    (ht1 : param ≤ 1) (hd : 1 ≤ D₀) (hm : 1 ≤ (m : ℝ) * param ^ (2 * D₀))
    (hz : 0 < Z_sum m D₀ u T)
    (hcl : 8 * param ≤ ∑ idx ∈ (bigFrames u T).filter (fun idx =>
      ∃ point ∈ imagePlane (u idx) T, ‖point‖ = 1 ∧ ‖planeᗮ.starProjection point‖ ≤ param ^ (2 * D₀)),
        frameWeight m D₀ u T idx) :
    4 / param * Z_sum m D₀ u T ≤ Z_sum m D₀ u ((shrinkPlane plane (param ^ (2 * D₀))).comp T) := by
  let scale := param ^ (2 * D₀)
  let post := shrinkPlane plane scale
  let chosen := (bigFrames u T).filter (fun idx => ∃ point ∈ imagePlane (u idx) T,
    ‖point‖ = 1 ∧ ‖planeᗮ.starProjection point‖ ≤ scale)
  have hscale : 0 < scale := by unfold scale; positivity
  have hs1 : scale ≤ 1 := pow_le_one₀ ht.le ht1
  have hcap : 1 ≤ (m : ℝ) * (2 * scale) := by change 1 ≤ (m : ℝ) * scale at hm; linarith
  have hsum : 8 * param * Z_sum m D₀ u T ≤ ∑ idx ∈ chosen, weightTerm m D₀ (u idx) T := by
    unfold frameWeight at hcl
    rw [← sum_div, le_div_iff₀ hz] at hcl
    exact hcl
  calc
    _ = 1 / (2 * param ^ 2) * (8 * param * Z_sum m D₀ u T) := by field_simp; ring
    _ ≤ 1 / (2 * param ^ 2) * ∑ idx ∈ chosen, weightTerm m D₀ (u idx) T := by gcongr
    _ ≤ ∑ idx ∈ chosen, weightTerm m D₀ (u idx) (post.comp T) := by
      rw [mul_sum]
      apply sum_le_sum
      intro idx hidx
      obtain ⟨hbig, point, hmem, hn, hnear⟩ := mem_filter.mp hidx
      apply (mul_le_mul_of_nonneg_right (cluster_power_gain ht hd) (weightTerm_pos _ _ _ _).le).trans
      exact weight_gain D₀ (u idx) T post (by positivity : 0 < 2 * scale) hcap (mem_filter.mp hbig).2
        (shrinkPlane_vol (T ∘ u idx) plane hscale.le hs1 hmem hn hnear)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (weightTerm_pos _ _ _ _).le

theorem maximizer_no_cluster (hm : 1 ≤ m) (hd : 1 ≤ D₀) (hp : 1 ≤ P₀)
    (hs : smallMap T 1) (hne : T.det ≠ 0)
    (hmax : ∀ post, smallMap post 1 → varObj m D₀ P₀ u post ≤ varObj m D₀ P₀ u T)
    (hz : 0 < Z_sum m D₀ u T) :
    ¬ (∃ param : ℝ, 0 < param ∧ param ≤ 1 ∧ 1 ≤ (m : ℝ) * param ^ (2 * D₀) ∧
      ∃ plane : Submodule ℝ V, (finrank ℝ plane : ℝ) ≤ optAlpha D₀ P₀ * m ∧
        8 * param ≤ ∑ idx ∈ (bigFrames u T).filter (fun idx => ∃ point ∈ imagePlane (u idx) T,
          ‖point‖ = 1 ∧ ‖planeᗮ.starProjection point‖ ≤ param ^ (2 * D₀)), frameWeight m D₀ u T idx) := by
  rintro ⟨param, ht, ht1, hcap, plane, hr, hcl⟩
  have hgain := cluster_sum_gain plane ht ht1 hd hcap hz hcl
  have hdet := cluster_det_bound plane ht ht1 hd hp hr
  have hcmp := maximizer_compare hs hne hmax (shrinkPlane_small plane
    (pow_nonneg ht.le (2 * D₀)) (pow_le_one₀ ht.le ht1))
  have hle := (mul_le_mul hdet (pow_le_pow_left₀ (by positivity) hgain m)
    (by positivity) (by positivity)).trans hcmp
  rw [← mul_pow, ← mul_assoc, mul_div_cancel₀ _ ht.ne'] at hle
  exact (pow_lt_pow_left₀ (by linarith : Z_sum m D₀ u T < 4 * Z_sum m D₀ u T) hz.le (by omega : m ≠ 0)).not_ge hle

end Cluster

def ContractManyFrames : Prop :=
  ∀ (p A : ℕ), 1 ≤ p → 1 ≤ A → ∀ (σ h : ℝ), 0 < σ → 0 < h →
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    ∀ {V I : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [FiniteDimensional ℝ V] [Fintype I] (u : I → Fin p → V)
      (S : Submodule ℝ (V →ₗ[ℝ] V)),
    (m : ℝ) ^ (1 + σ) ≤ (Fintype.card I : ℝ) →
    Module.finrank ℝ S ≤ A * m →
    (∀ i j, ‖u i j‖ ≤ (m : ℝ)) →
    (∀ i, ∃ T ∈ S, T ≠ 0 ∧ T.IsSymmetric ∧
      ∀ x, T x ∈ Submodule.span ℝ (Set.range (u i))) →
    ∃ T : V →ₗ[ℝ] V, smallMap T 1 ∧
      (m : ℝ) ^ (-(h * (m : ℝ))) ≤ |LinearMap.det T| ∧
      (m : ℝ) ^ (1 + σ / 2) ≤
        ((Finset.univ.filter (fun i => frameSq (fun j => T (u i j)) < 1)).card : ℝ)

private theorem eventual_power_floor {ex : ℝ} (hex : 0 < ex) (bound : ℝ) :
    ∀ᶠ m : ℕ in atTop, bound ≤ (m : ℝ) ^ ex :=
  ((tendsto_rpow_atTop hex).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop bound)

def ClusterPrinciple : Prop :=
  ∀ {p D₀ : ℕ} {A₁ α₀ : ℝ}, 1 ≤ p → 1 ≤ A₁ → 1 ≤ D₀ → 0 < α₀ →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [FiniteDimensional ℝ V] {I : Type} (weight : I → ℝ) (chosen : Finset I)
      (planes : I → Submodule ℝ V) (space : Submodule ℝ (V →ₗ[ℝ] V)),
      (∀ idx ∈ chosen, 0 ≤ weight idx) → 7 / 8 ≤ ∑ idx ∈ chosen, weight idx →
      (∀ idx ∈ chosen, finrank ℝ (planes idx) ≤ p) →
      (finrank ℝ space : ℝ) ≤ A₁ * (m : ℝ) →
      (∀ point : V, ∑ idx ∈ chosen, weight idx * ‖(planes idx).starProjection point‖ ^ 2 ≤
        A₁ / m * ‖point‖ ^ 2) →
      (∀ idx ∈ chosen, ∃ op ∈ space, op ≠ 0 ∧ op.IsSymmetric ∧ ∀ point, op point ∈ planes idx) →
      ∃ param : ℝ, 0 < param ∧ param ≤ 1 ∧ 1 ≤ (m : ℝ) * param ^ (2 * D₀) ∧
        ∃ plane : Submodule ℝ V, (finrank ℝ plane : ℝ) ≤ α₀ * m ∧
          8 * param ≤ ∑ idx ∈ chosen.filter (fun idx => ∃ point ∈ planes idx,
            ‖point‖ = 1 ∧ ‖planeᗮ.starProjection point‖ ≤ param ^ (2 * D₀)), weight idx

set_option maxHeartbeats 600000 in
theorem contract_many_frames_of_cluster (hcluster : ClusterPrinciple) : ContractManyFrames := by
  intro p A hp _ σ h hσ hh
  obtain ⟨den, power, hd, hpow, hden, hcost⟩ := optimizer_parameters p hσ hh
  have hα : 0 < optAlpha den power := by unfold optAlpha; positivity
  have ha : 1 ≤ optA A den power := le_max_left _ _
  obtain ⟨start, hstart⟩ := hcluster hp ha hd hα
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop start, eventually_ge_atTop power, eventually_ge_atTop 2,
    eventual_power_floor (by positivity : 0 < σ / 4) 8] with m hstart' hpow' hm hlarge
  intro V I instNorm instInner instFin instCard vec space hcard hdim hn hsup
  have hmr : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hi : 0 < Fintype.card I := by exact_mod_cast ((Real.rpow_pos_of_pos hm0 _).trans_le hcard)
  obtain ⟨trans, hs, hmax⟩ := exists_varObj_maximizer m den power vec
  obtain ⟨hne, _, hdet, hlow⟩ := maximizer_bounds (by linarith : 1 ≤ (m : ℝ)) hpow hd hi hn hcost hs hmax
  refine ⟨trans, hs, hdet, ?_⟩
  refine (collapsed_or_heavy (by linarith : 1 ≤ (m : ℝ)) hlarge hden hcard hlow).resolve_right ?_
  intro hheavy
  have hz := Z_sum_pos m den vec trans hi
  have hframe := maximizer_frame_bound A hmr hd hs hne hmax hz (optimizer_power_bound hm0 hpow')
  obtain ⟨hdim', hsup'⟩ := transform_supply hne space hdim hsup
  apply maximizer_no_cluster (by omega : 1 ≤ m) hd hpow hs hne hmax hz
  apply hstart m hstart' (frameWeight m den vec trans) (bigFrames vec trans)
    (fun idx => imagePlane (vec idx) trans) (space.map (supplyMap trans))
    (fun _ _ => frameWeight_nonneg _ _ _ _ _) hheavy _ _ hframe (fun idx _ => hsup' idx)
  · intro idx _
    exact (finrank_range_le_card (R := ℝ) (fun col => trans (vec idx col))).trans (Fintype.card_fin p).le
  · have hA : (A : ℝ) ≤ optA A den power := (le_max_left _ _).trans (le_max_right _ _)
    apply le_trans _ (mul_le_mul_of_nonneg_right hA hm0.le)
    exact_mod_cast hdim'

omit [FiniteDimensional ℝ V] in
private theorem delete_dependent_column {vec : Fin (p + 1) → V} (hdep : ¬ LinearIndependent ℝ vec) :
    ∃ skip : Fin (p + 1), Submodule.span ℝ (Set.range vec) ≤
      Submodule.span ℝ (Set.range (vec ∘ skip.succAbove)) := by
  rw [linearIndependent_iff_notMem_span] at hdep
  push Not at hdep
  obtain ⟨skip, hskip⟩ := hdep
  refine ⟨skip, Submodule.span_le.mpr ?_⟩
  rw [Set.range_comp, Fin.range_succAbove]
  rintro _ ⟨col, rfl⟩
  by_cases he : col = skip
  · subst col
    rw [Set.sdiff_eq, Set.univ_inter] at hskip
    exact hskip
  exact Submodule.subset_span ⟨col, he, rfl⟩

omit [FiniteDimensional ℝ V] in
private theorem energy_delete [Fintype I] {vec : I → Fin (p + 1) → V} {energy : ℝ}
    (he : energyBound vec energy) (skip : I → Fin (p + 1)) :
    energyBound (fun idx => vec idx ∘ (skip idx).succAbove) energy := by
  intro point
  apply le_trans _ (he point)
  unfold frameEnergy
  apply sum_le_sum
  intro idx _
  rw [Fin.sum_univ_succAbove (fun col => inner ℝ (vec idx col) point ^ 2) (skip idx)]
  exact le_add_of_nonneg_left (sq_nonneg _)

private theorem dependent_after_clean {L : Grid V}
    (hL : locallyFiniteGrid (cleanGrid (gridImage T L))) (hst : isStable (cleanGrid (gridImage T L)))
    {vec : Fin p → V} (hv : ∀ col, cleanedMap L T (vec col) ∈ cleanGrid (gridImage T L))
    (hsmall : frameSq (T ∘ vec) < 1) : ¬ LinearIndependent ℝ (cleanedMap L T ∘ vec) := by
  intro hind
  have hbig := stable_frame_sq (vec := cleanedMap L T ∘ vec) hL hst hv hind
  have hle := grid_frame_bound _ (grid_clean_small (gridImage T L)) (T ∘ vec)
  rw [one_pow, one_mul] at hle
  exact hsmall.not_ge (Real.one_le_sqrt.mp ((Real.one_le_sqrt.mpr hbig).trans hle))

omit [FiniteDimensional ℝ V] in
private theorem cost_half {L : Grid V} {axis : V} {cost : ℝ} (hm : 0 < (m : ℝ))
    (hc : throughCost L axis (|T.det| * (m : ℝ) ^ (cost * (m : ℝ))))
    (hd : (m : ℝ) ^ (-(cost / 2 * (m : ℝ))) ≤ |T.det|) :
    throughCost L axis ((m : ℝ) ^ (cost / 2 * (m : ℝ))) := by
  intro sub hsub hmem
  apply le_trans _ (hc sub hsub hmem)
  apply le_trans _ (mul_le_mul_of_nonneg_right hd (by positivity))
  rw [← Real.rpow_add hm, show -(cost / 2 * (m : ℝ)) + cost * m = cost / 2 * m by ring]

private def PreparedBound (q B p m : ℕ) (cost nu : ℝ) : Prop :=
  ∀ {V I : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Fintype I]
    (L : Grid V) (axis : V) (vec : I → Fin p → V) (moduli : I → ℕ) (lift : I → V)
    (a b : ℕ) (energy : ℝ), locallyFiniteGrid L → isStable L → axis ∈ L →
    throughCost L axis ((m : ℝ) ^ (cost * (m : ℝ))) →
    (∀ idx col, vec idx col ∈ L) → (∀ idx col, ‖vec idx col‖ ≤ (m : ℝ)) →
    (∀ idx, lift idx ∈ L) →
    (∀ idx, axis + (moduli idx : ℝ) • lift idx ∈ Submodule.span ℝ (Set.range (vec idx))) →
    Pairwise (fun left right => Nat.Coprime (moduli left) (moduli right)) →
    energyBound vec energy → 0 ≤ energy → 0 < a → 0 < b →
    (∀ idx, a * b ^ (q ^ 2) ≤ moduli idx) → 4 * ‖axis‖ ^ 2 ≤ (a : ℝ) ^ (B * m) →
    8 * (q : ℝ) * energy ≤ b → (Fintype.card I : ℝ) < (m : ℝ) ^ (1 + nu)

set_option maxHeartbeats 650000 in
private theorem prepared_collapse [Fintype I] {B a b : ℕ} {cost nu energy : ℝ}
    (ih : PreparedBound q B p m (cost / 2) nu) (hm : 0 < (m : ℝ))
    {L : Grid V} {axis : V} (hL : locallyFiniteGrid L) (hf : axis ∈ L)
    (hc : throughCost L axis ((m : ℝ) ^ (cost * (m : ℝ))))
    (vec : I → Fin (p + 1) → V) (moduli : I → ℕ) (lift : I → V)
    (hv : ∀ idx col, vec idx col ∈ L) (hn : ∀ idx col, ‖vec idx col‖ ≤ (m : ℝ))
    (hl : ∀ idx, lift idx ∈ L)
    (hspan : ∀ idx, axis + (moduli idx : ℝ) • lift idx ∈ Submodule.span ℝ (Set.range (vec idx)))
    (hcop : Pairwise (fun left right => Nat.Coprime (moduli left) (moduli right)))
    (he : energyBound vec energy) (hen : 0 ≤ energy) (ha : 0 < a) (hb : 0 < b)
    (hmod : ∀ idx, a * b ^ (q ^ 2) ≤ moduli idx) (hheight : 4 * ‖axis‖ ^ 2 ≤ (a : ℝ) ^ (B * m))
    (hsize : 8 * (q : ℝ) * energy ≤ b) (hs : smallMap T 1)
    (hd : (m : ℝ) ^ (-(cost / 2 * (m : ℝ))) ≤ |T.det|)
    (hsmall : ∀ idx, frameSq (T ∘ vec idx) < 1) :
    (Fintype.card I : ℝ) < (m : ℝ) ^ (1 + nu) := by
  have hi := injective_of_det_ne (abs_pos.mp ((Real.rpow_pos_of_pos hm _).trans_le hd))
  obtain ⟨hfin, hst, hmem, hnorm, hcost, _, hvec, hlift, hsp, henergy⟩ :=
    clean_contraction hL hf hc hi hs vec moduli lift hv hl hspan hen (energy_contraction he hen hs)
  let trans := cleanedMap L T
  have hdep (idx : I) : ¬ LinearIndependent ℝ (trans ∘ vec idx) :=
    dependent_after_clean hfin hst (hvec idx) (hsmall idx)
  choose skip hskip using fun idx => delete_dependent_column (hdep idx)
  let next := fun idx => (trans ∘ vec idx) ∘ (skip idx).succAbove
  have hnext (idx col) : ‖next idx col‖ ≤ (m : ℝ) := by
    apply (cleanedMap_small L hs (vec idx ((skip idx).succAbove col))).trans
    rw [one_mul]
    exact hn _ _
  exact ih _ (trans axis) next moduli (trans ∘ lift) a b energy hfin hst hmem (cost_half hm hcost hd)
    (fun idx col => hvec idx ((skip idx).succAbove col)) hnext hlift (fun idx => hskip idx (hsp idx))
    hcop (energy_delete henergy skip) hen ha hb hmod
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by norm_num)).trans hheight)
    hsize

private theorem eventual_removal (B : ℕ) {nu : ℝ} (hnu : 0 < nu) :
    ∀ᶠ m : ℕ in atTop, (↑(B * m) : ℝ) + (m : ℝ) ^ (1 + nu / 2) < (m : ℝ) ^ (1 + nu) := by
  filter_upwards [eventually_ge_atTop 1, eventual_power_floor (half_pos hnu) (B + 2)] with m hm hlarge
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 := zero_lt_one.trans_le hm1
  have hbase : (m : ℝ) ≤ (m : ℝ) ^ (1 + nu / 2) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hm1
      (show (1 : ℝ) ≤ 1 + nu / 2 by linarith)
  rw [Nat.cast_mul]
  calc
    _ < ((B : ℝ) + 2) * (m : ℝ) ^ (1 + nu / 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg B)]
    _ ≤ (m : ℝ) ^ (nu / 2) * (m : ℝ) ^ (1 + nu / 2) := by gcongr
    _ = _ := by rw [← Real.rpow_add hm0]; congr 1; ring

private theorem prepared_zero (q B : ℕ) {cost nu : ℝ} (hc : 0 < cost) (hnu : 0 < nu) :
    ∀ᶠ m : ℕ in atTop, PreparedBound q B 0 m cost nu := by
  filter_upwards [eventually_gt_atTop 1, eventual_removal B hnu] with m hm hroom
  intro V I instNorm instInner instFin instCard L axis vec moduli lift a b energy hL hst hf hcost
    _ _ hl hspan hcop _ _ ha hb hmod hheight _
  have hm1 : 1 < (m : ℝ) := by exact_mod_cast hm
  have hne := throughCost_nonzero hcost (Real.one_lt_rpow hm1 (by positivity))
  have hmod' (idx) : a ≤ moduli idx :=
    (Nat.le_mul_of_pos_right a (pow_pos hb (q ^ 2))).trans (hmod idx)
  have hcard := excluded_card_zero hL hst hf hne hl hspan hcop ha hmod' hheight
  apply lt_of_le_of_lt (show (Fintype.card I : ℝ) ≤ ↑(B * m) by exact_mod_cast hcard)
  exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hroom

private theorem complement_large [Fintype I] {B : ℕ} {nu : ℝ} (marked : Finset I)
    (hmark : marked.card ≤ B * m)
    (hroom : (↑(B * m) : ℝ) + (m : ℝ) ^ (1 + nu / 2) < (m : ℝ) ^ (1 + nu))
    (hcard : (m : ℝ) ^ (1 + nu) ≤ (Fintype.card I : ℝ)) :
    (m : ℝ) ^ (1 + nu / 2) ≤ (Fintype.card ↥(markedᶜ) : ℝ) := by
  rw [Fintype.card_coe]
  have heq : (marked.card : ℝ) + (markedᶜ.card : ℝ) = Fintype.card I := by
    exact_mod_cast card_add_card_compl marked
  linarith [show (marked.card : ℝ) ≤ ↑(B * m) by exact_mod_cast hmark]

set_option maxHeartbeats 1100000 in
private theorem prepared_succ (hcontract : ContractManyFrames) {B : ℕ} {cost nu : ℝ}
    (hpq : p + 1 ≤ q) (hc : 0 < cost) (hnu : 0 < nu)
    (ih : ∀ᶠ m : ℕ in atTop, PreparedBound q B p m (cost / 2) (nu / 4)) :
    ∀ᶠ m : ℕ in atTop, PreparedBound q B (p + 1) m cost nu := by
  obtain ⟨start, hstart⟩ := hcontract (p + 1) (1 + B * q ^ 2) (by omega) (by omega)
    (nu / 2) (cost / 2) (half_pos hnu) (half_pos hc)
  filter_upwards [eventually_ge_atTop start, eventually_gt_atTop 1, eventual_removal B hnu, ih]
    with m hmstart hm hroom hind
  intro V I instNorm instInner instFin instCard L axis vec moduli lift a b energy hL hst hf hcost
    hv hn hl hspan hcop he hen ha hb hmod hheight hsize
  have hm1 : 1 < (m : ℝ) := by exact_mod_cast hm
  have hne := throughCost_nonzero hcost (Real.one_lt_rpow hm1 (by positivity))
  have hmod' (idx) : a * b ^ ((p + 1) ^ 2) ≤ moduli idx := by
    apply le_trans _ (hmod idx)
    gcongr
  have hsize' : 8 * ((p + 1 : ℕ) : ℝ) * energy ≤ b := by
    apply le_trans _ hsize
    gcongr
  obtain ⟨marked, hmark, space, hdim, hsup⟩ := exists_tensor_supply hL hst hf hne hv hl hspan
    hcop he ha hb hmod' hheight hsize'
  have hdim' : finrank ℝ space ≤ (1 + B * q ^ 2) * m := by
    apply hdim.trans
    rw [add_mul, one_mul, mul_right_comm B m]
    exact Nat.add_le_add (by omega) (by gcongr)
  by_contra! hcard
  let keep := markedᶜ
  let kept := fun idx : ↥keep => vec idx
  obtain ⟨trans, hs, hd, hmany⟩ := hstart m hmstart kept space (complement_large marked hmark hroom hcard)
    hdim' (fun idx => hn idx) (fun idx => hsup idx (mem_compl.mp idx.property))
  let chosen := univ.filter (fun idx : ↥keep => frameSq (fun col => trans (kept idx col)) < 1)
  let orig := fun idx : ↥chosen => idx.val.val
  have hpairs : Pairwise (fun left right => Nat.Coprime (moduli (orig left)) (moduli (orig right))) :=
    fun _ _ hdiff => hcop (fun heq => hdiff (Subtype.ext (Subtype.ext heq)))
  have hlt := prepared_collapse hind (zero_lt_one.trans hm1) hL hf hcost (fun idx => vec (orig idx))
    (moduli ∘ orig) (lift ∘ orig) (fun idx => hv (orig idx)) (fun idx => hn (orig idx))
    (fun idx => hl (orig idx)) (fun idx => hspan (orig idx)) hpairs
    (energy_subfamily (energy_subfamily he keep) chosen) hen ha hb (fun idx => hmod (orig idx))
    hheight hsize hs hd (fun idx => (mem_filter.mp idx.property).2)
  rw [Fintype.card_coe] at hlt
  rw [show nu / 2 / 2 = nu / 4 by ring] at hmany
  exact hlt.not_ge hmany

private theorem prepared_bound (hcontract : ContractManyFrames) (q B p : ℕ) (hpq : p ≤ q)
    (cost nu : ℝ) (hc : 0 < cost) (hnu : 0 < nu) :
    ∀ᶠ m : ℕ in atTop, PreparedBound q B p m cost nu := by
  induction p generalizing cost nu with
  | zero => exact prepared_zero q B hc hnu
  | succ p ih =>
    exact prepared_succ hcontract hpq hc hnu (ih (by omega) _ _ (half_pos hc) (by positivity))

private theorem rate_estimates (q : ℕ) : 0 < exclusionRate q ∧ 2 * exclusionRate q ≤ 1 ∧
    1 / 3 + exclusionRate q * 8 * (↑(q ^ 2) : ℝ) ≤ 1 / 2 := by
  unfold exclusionRate
  push_cast
  refine ⟨by positivity, ?_, ?_⟩ <;> field_simp <;> nlinarith [Nat.cast_nonneg (α := ℝ) q]

private theorem radius_sq_le (q : ℕ) (hm : 1 ≤ (m : ℝ)) :
    ((m : ℝ) ^ exclusionRate q) ^ 2 ≤ (m : ℝ) := by
  rw [← Real.rpow_mul_natCast (by positivity)]
  have hh := Real.rpow_le_rpow_of_exponent_le hm (rate_estimates q).2.1
  simpa only [Real.rpow_one, Nat.cast_ofNat, mul_comm] using hh

private theorem ceil_quarter_bound (hm : 1 ≤ (m : ℝ)) (hlarge : 2 ≤ (m : ℝ) ^ (1 / 12 : ℝ)) :
    (⌈(m : ℝ) ^ (1 / 4 : ℝ)⌉₊ : ℝ) ≤ (m : ℝ) ^ (1 / 3 : ℝ) := by
  have hroot := Real.one_le_rpow hm (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ (m : ℝ) ^ (1 / 4 : ℝ))
  rw [show (1 / 3 : ℝ) = 1 / 4 + 1 / 12 by norm_num, Real.rpow_add (zero_lt_one.trans_le hm)]
  nlinarith [mul_le_mul_of_nonneg_left hlarge (by positivity : 0 ≤ (m : ℝ) ^ (1 / 4 : ℝ))]

private theorem ceil_seventh_bound {radius : ℝ} (hx : 2 ≤ radius) :
    (⌈radius ^ 7⌉₊ : ℝ) ≤ radius ^ 8 := by
  have hx0 : 0 ≤ radius := by linarith
  have hpow := one_le_pow₀ (by linarith : 1 ≤ radius) (n := 7)
  have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ radius ^ 7)
  rw [pow_succ radius 7]
  nlinarith [mul_le_mul_of_nonneg_left hx (pow_nonneg hx0 7)]

private theorem prepared_modulus {modulus : ℕ} (hm : 1 ≤ (m : ℝ))
    (hlarge : 2 ≤ (m : ℝ) ^ (1 / 12 : ℝ)) (hx : 2 ≤ (m : ℝ) ^ exclusionRate q)
    (hl : (m : ℝ) ^ (1 / 2 : ℝ) ≤ (modulus : ℝ)) :
    ⌈(m : ℝ) ^ (1 / 4 : ℝ)⌉₊ * ⌈((m : ℝ) ^ exclusionRate q) ^ 7⌉₊ ^ (q ^ 2) ≤ modulus := by
  have hh := mul_le_mul (ceil_quarter_bound hm hlarge)
    (pow_le_pow_left₀ (by positivity) (ceil_seventh_bound hx) (q ^ 2)) (by positivity) (by positivity)
  have hpow : (m : ℝ) ^ (1 / 3 : ℝ) * (((m : ℝ) ^ exclusionRate q) ^ 8) ^ (q ^ 2) ≤
      (m : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg m) (exclusionRate q) 8,
      ← Real.rpow_mul_natCast (Nat.cast_nonneg m), ← Real.rpow_add (zero_lt_one.trans_le hm)]
    apply Real.rpow_le_rpow_of_exponent_le hm
    push_cast
    simpa only [Nat.cast_pow] using (rate_estimates q).2.2
  exact_mod_cast hh.trans (hpow.trans hl)

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
private theorem prepared_height {axis : V} {A : ℕ} (hm : 2 ≤ (m : ℝ))
    (hn : ‖axis‖ ≤ (m : ℝ) ^ (A * m)) :
    4 * ‖axis‖ ^ 2 ≤ (⌈(m : ℝ) ^ (1 / 4 : ℝ)⌉₊ : ℝ) ^ ((8 * A + 8) * m) := by
  have hm0 : 0 < (m : ℝ) := by linarith
  have hpow : (4 : ℝ) ≤ (m : ℝ) ^ (2 * m) := by
    have hm1 : 1 ≤ m := by exact_mod_cast (show 1 ≤ (m : ℝ) by linarith)
    apply le_trans (by nlinarith : (4 : ℝ) ≤ (m : ℝ) ^ 2)
    exact pow_le_pow_right₀ (by linarith) (by omega)
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (Nat.le_ceil ((m : ℝ) ^ (1 / 4 : ℝ))) _)
  rw [← Real.rpow_mul_natCast hm0.le,
    show (1 / 4 : ℝ) * (↑((8 * A + 8) * m) : ℝ) = ↑(2 * m) + (↑((A * m) * 2) : ℝ) by push_cast; ring,
    Real.rpow_add hm0, Real.rpow_natCast, Real.rpow_natCast, pow_mul (m : ℝ) (A * m)]
  exact mul_le_mul hpow (pow_le_pow_left₀ (norm_nonneg _) hn 2) (by positivity) (by positivity)

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
private theorem initial_mass_bound [Fintype I] {radius : ℝ}
    (hcard : (Fintype.card I : ℝ) ≤ 2 * m * radius) (vec : I → Fin q → V)
    (hn : ∀ idx col, ‖vec idx col‖ ≤ radius ^ 2) :
    frameMass vec ≤ 2 * (q : ℝ) * m * radius ^ 5 := by
  calc
    _ ≤ ∑ _idx : I, ∑ _col : Fin q, (radius ^ 2) ^ 2 :=
      sum_le_sum fun idx _ => sum_le_sum fun col _ => pow_le_pow_left₀ (norm_nonneg _) (hn idx col) _
    _ = (Fintype.card I : ℝ) * (q * (radius ^ 2) ^ 2) := by simp
    _ ≤ 2 * m * radius * (q * (radius ^ 2) ^ 2) := by gcongr
    _ = _ := by ring

omit [FiniteDimensional ℝ V] in
private theorem balance_det_bound [Fintype I] {radius cost : ℝ} {steps : ℕ}
    (hm : 0 < (m : ℝ)) (hx : 8 * ((q : ℝ) + 1) ≤ radius) (hc : 2 ≤ (m : ℝ) ^ (cost / 2))
    (hcard : (Fintype.card I : ℝ) ≤ 2 * m * radius) (vec : I → Fin q → V)
    (hn : ∀ idx col, ‖vec idx col‖ ≤ radius ^ 2) (hsteps : 3 * radius ^ 6 * steps ≤ 4 * frameMass vec)
    (hd : T.det = (2 : ℝ) ^ (-(steps : ℤ))) : (m : ℝ) ^ (-(cost / 2 * m)) ≤ |T.det| := by
  have hx0 : 0 < radius := by linarith [Nat.cast_nonneg (α := ℝ) q]
  have hmass := initial_mass_bound hcard vec hn
  have hle : steps ≤ m := by
    have hreal : (steps : ℝ) ≤ m := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 3 * radius ^ 6)
      apply hsteps.trans
      apply (mul_le_mul_of_nonneg_left hmass (by norm_num : (0 : ℝ) ≤ 4)).trans
      have hh : 8 * (q : ℝ) ≤ 3 * radius := by linarith
      linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (m : ℝ) * radius ^ 5)]
    exact_mod_cast hreal
  rw [hd, zpow_neg, zpow_natCast, abs_of_pos (by positivity), Real.rpow_neg hm.le,
    Real.rpow_mul_natCast hm.le]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle).trans (pow_le_pow_left₀ (by norm_num) hc _))

set_option maxHeartbeats 650000 in
private theorem prepared_initial [Fintype I] {A : ℕ} {cost nu : ℝ}
    (hind : PreparedBound q (8 * A + 8) q m (cost / 2) nu)
    (hm : 2 ≤ (m : ℝ)) (hlarge : 2 ≤ (m : ℝ) ^ (1 / 12 : ℝ))
    (hx : 8 * ((q : ℝ) + 1) ≤ (m : ℝ) ^ exclusionRate q)
    (hbnd : frameBound q ≤ (m : ℝ) ^ exclusionRate q) (hpower : 2 ≤ (m : ℝ) ^ (cost / 2))
    (hcard : (Fintype.card I : ℝ) ≤ 2 * m * (m : ℝ) ^ exclusionRate q)
    {L : Grid V} {axis : V} (moduli : I → ℕ) (hL : locallyFiniteGrid L) (hst : isStable L)
    (hf : axis ∈ L) (hcost : throughCost L axis ((m : ℝ) ^ (cost * (m : ℝ))))
    (haxis : ‖axis‖ ≤ (m : ℝ) ^ (A * m))
    (hcop : Pairwise (fun left right => Nat.Coprime (moduli left) (moduli right)))
    (hmod : ∀ idx, (m : ℝ) ^ (1 / 2 : ℝ) ≤ (moduli idx : ℝ))
    (hres : ∀ idx, residuePlane L axis q ((m : ℝ) ^ exclusionRate q) (moduli idx)) :
    (Fintype.card I : ℝ) < (m : ℝ) ^ (1 + nu) := by
  let radius := (m : ℝ) ^ exclusionRate q
  let a := ⌈(m : ℝ) ^ (1 / 4 : ℝ)⌉₊
  let b := ⌈radius ^ 7⌉₊
  have hm0 : 0 < (m : ℝ) := by linarith
  have hm1 : 1 ≤ (m : ℝ) := by linarith
  have hx2 : 2 ≤ radius := by unfold radius; linarith [Nat.cast_nonneg (α := ℝ) q]
  have hx0 : 0 < radius := by linarith
  have hx1 : 1 ≤ radius := by linarith
  choose vec hv hbound hex using fun idx => residue_frame hL hst (hres idx) hx1
  choose lift hl hspan using hex
  have hn (idx col) : ‖vec idx col‖ ≤ radius ^ 2 := by
    rw [sq]
    exact (hbound idx col).trans (mul_le_mul_of_nonneg_right hbnd hx0.le)
  obtain ⟨trans, hi, hs, ⟨steps, hsteps, hdet⟩, he⟩ := balance_frames vec (by positivity : 0 < radius ^ 6)
  have hd := balance_det_bound hm0 hx hpower hcard vec hn hsteps hdet
  obtain ⟨hfin, hstable, hmem, hnorm, hc, _, hvec, hlift, hsp, henergy⟩ :=
    clean_contraction hL hf hcost hi hs vec moduli lift hv hl hspan (by positivity) he
  have hsmall (idx col) : ‖cleanedMap L trans (vec idx col)‖ ≤ (m : ℝ) := by
    apply (cleanedMap_small L hs _).trans
    rw [one_mul]
    exact (hn idx col).trans (radius_sq_le q hm1)
  have hsize : 8 * (q : ℝ) * radius ^ 6 ≤ (b : ℝ) := by
    apply le_trans _ (Nat.le_ceil (radius ^ 7))
    rw [pow_succ' radius 6]
    exact mul_le_mul_of_nonneg_right (by change 8 * (q : ℝ) ≤ (m : ℝ) ^ exclusionRate q; linarith)
      (by positivity)
  exact hind _ (cleanedMap L trans axis) (fun idx col => cleanedMap L trans (vec idx col)) moduli
    (cleanedMap L trans ∘ lift) a b (radius ^ 6) hfin hstable hmem (cost_half hm0 hc hd) hvec hsmall
    hlift hsp hcop henergy (by positivity) (Nat.ceil_pos.mpr (by positivity))
    (Nat.ceil_pos.mpr (by positivity)) (fun idx => prepared_modulus hm1 hlarge hx2 (hmod idx))
    (prepared_height hm (hnorm.trans haxis)) hsize

private theorem select_residues (B : Finset ℕ) {nu : ℝ} (hm : 1 ≤ (m : ℝ))
    (hnu : nu ≤ σ) (hr : nu ≤ exclusionRate q) (hcard : (m : ℝ) ^ (1 + σ) ≤ (B.card : ℝ)) :
    ∃ chosen ⊆ B, (m : ℝ) ^ (1 + nu) ≤ (chosen.card : ℝ) ∧
      (chosen.card : ℝ) ≤ 2 * m * (m : ℝ) ^ exclusionRate q := by
  have hle : (m : ℝ) ^ (1 + nu) ≤ (B.card : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hm (by linarith : 1 + nu ≤ 1 + σ)).trans hcard
  obtain ⟨chosen, hsub, heq⟩ := Finset.exists_subset_card_eq (Nat.ceil_le.mpr hle)
  refine ⟨chosen, hsub, ?_, ?_⟩
  · rw [heq]
    exact Nat.le_ceil _
  have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ (m : ℝ) ^ (1 + nu))
  have hupper := Real.rpow_le_rpow_of_exponent_le hm (show 1 + nu ≤ 1 + exclusionRate q by linarith)
  have hlow := Real.one_le_rpow hm (show 0 ≤ 1 + exclusionRate q by linarith [(rate_estimates q).1])
  rw [heq]
  rw [Real.rpow_add (zero_lt_one.trans_le hm) 1 (exclusionRate q), Real.rpow_one] at hupper hlow
  linarith

set_option maxHeartbeats 600000 in
theorem sparse_residue_planes_of_contract (hcontract : ContractManyFrames)
    (A r : ℕ) (c σ : ℝ) (hc : 0 < c) (hσ : 0 < σ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [FiniteDimensional ℝ V] (L : Grid V) (f : V) (B : Finset ℕ),
    locallyFiniteGrid L → isStable L → f ∈ L →
    throughCost L f ((m : ℝ) ^ (c * (m : ℝ))) →
    ‖f‖ ≤ (m : ℝ) ^ (A * m) →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → Nat.Coprime a b) →
    (∀ b ∈ B, (m : ℝ) ^ ((1 : ℝ) / 2) ≤ (b : ℝ)) →
    (∀ b ∈ B, residuePlane L f r ((m : ℝ) ^ exclusionRate r) b) →
    (B.card : ℝ) < (m : ℝ) ^ (1 + σ) := by
  let nu := min σ (exclusionRate r) / 2
  have hr := (rate_estimates r).1
  have hnu : 0 < nu := half_pos (lt_min hσ hr)
  have hnuσ : nu ≤ σ := (half_le_self (lt_min hσ hr).le).trans (min_le_left _ _)
  have hnur : nu ≤ exclusionRate r := (half_le_self (lt_min hσ hr).le).trans (min_le_right _ _)
  have hind := prepared_bound hcontract r (8 * A + 8) r le_rfl (c / 2) nu (half_pos hc) hnu
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 2, eventual_power_floor (by norm_num : (0 : ℝ) < 1 / 12) 2,
    eventual_power_floor hr (8 * ((r : ℝ) + 1)), eventual_power_floor hr (frameBound r),
    eventual_power_floor (half_pos hc) 2, hind] with m hm hlarge hx hbnd hpower hprepared
  intro V instNorm instInner instFin L axis B hL hst hf hcost haxis hcop hmod hres
  by_contra! hcard
  have hmr : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  obtain ⟨chosen, hsub, hlo, hhi⟩ := select_residues B (by linarith : 1 ≤ (m : ℝ)) hnuσ hnur hcard
  have hpairs : Pairwise (fun left right : ↥chosen => Nat.Coprime left.val right.val) :=
    fun left right hne => hcop left (hsub left.property) right (hsub right.property)
      (fun heq => hne (Subtype.ext heq))
  rw [← Fintype.card_coe] at hlo hhi
  have hlt := prepared_initial hprepared hmr hlarge hx hbnd hpower hhi
    (fun idx : ↥chosen => idx.val) hL hst hf hcost haxis hpairs
    (fun idx => hmod idx (hsub idx.property)) (fun idx => hres idx (hsub idx.property))
  exact hlt.not_ge hlo

end Conjectures.Erdos.P1101
