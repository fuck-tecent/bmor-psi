import Mathlib

namespace DNUN

noncomputable section

variable {F L : Type} [Field F] [Field L] [Algebra F L]

theorem alg_eq_C {K : Type} [Field K] (c : K) :
    algebraMap K (LaurentSeries K) c = HahnSeries.C c := by
  simp [HahnSeries.algebraMap_apply']

theorem coeff_C_mul {K : Type} [Field K] (c : K) (x : LaurentSeries K) (n : ℤ) :
    (HahnSeries.C c * x).coeff n = c * x.coeff n := by
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

variable (F L) in
/-- 逐系数作用 algebraMap 的环同态。 -/
def ιm : LaurentSeries F →+* LaurentSeries L where
  toFun x := x.map (algebraMap F L)
  map_one' := by
    ext n
    show algebraMap F L ((1 : LaurentSeries F).coeff n) = (1 : LaurentSeries L).coeff n
    rw [HahnSeries.coeff_one, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' x y := HahnSeries.map_mul (algebraMap F L).toNonUnitalRingHom
  map_zero' := by
    ext n
    show algebraMap F L ((0 : LaurentSeries F).coeff n) = (0 : LaurentSeries L).coeff n
    simp
  map_add' x y := HahnSeries.map_add (algebraMap F L).toAddMonoidHom

theorem coeff_ιm (x : LaurentSeries F) (n : ℤ) :
    (ιm F L x).coeff n = algebraMap F L (x.coeff n) := rfl

theorem ιm_C (c : F) : ιm F L (HahnSeries.C c) = HahnSeries.C (algebraMap F L c) := by
  exact HahnSeries.map_C c (algebraMap F L)

variable {d : ℕ} (ℓ : Module.Basis (Fin d) F L)

/-- 第 i 个坐标（逐系数）。 -/
def π (i : Fin d) (y : LaurentSeries L) : LaurentSeries F := y.map (ℓ.coord i)

theorem coeff_π (i : Fin d) (y : LaurentSeries L) (n : ℤ) :
    (π ℓ i y).coeff n = ℓ.coord i (y.coeff n) := rfl

theorem decomp (y : LaurentSeries L) :
    y = ∑ j, HahnSeries.C (ℓ j) * ιm F L (π ℓ j y) := by
  ext n
  rw [HahnSeries.coeff_sum]
  simp only [coeff_C_mul, coeff_ιm, coeff_π]
  conv_lhs => rw [← ℓ.sum_repr (y.coeff n)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, mul_comm, Module.Basis.coord_apply]

theorem π_sum (c : Fin d → LaurentSeries F) (i : Fin d) :
    π ℓ i (∑ j, HahnSeries.C (ℓ j) * ιm F L (c j)) = c i := by
  ext n
  rw [coeff_π, HahnSeries.coeff_sum]
  simp only [coeff_C_mul, coeff_ιm]
  have : ∑ j, ℓ j * algebraMap F L ((c j).coeff n) = ∑ j, (c j).coeff n • ℓ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_comm]
  rw [this, map_sum]
  simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem π_add (i : Fin d) (x y : LaurentSeries L) : π ℓ i (x + y) = π ℓ i x + π ℓ i y := by
  ext n; simp [coeff_π]

theorem π_C_mul_ιm (i : Fin d) (m : L) (c : LaurentSeries F) :
    π ℓ i (HahnSeries.C m * ιm F L c) = HahnSeries.C (ℓ.coord i m) * c := by
  ext n
  rw [coeff_π, coeff_C_mul, coeff_C_mul, coeff_ιm, mul_comm, ← Algebra.smul_def, map_smul,
    smul_eq_mul, mul_comm]

theorem π_finset_sum {α : Type*} (i : Fin d) (s : Finset α) (f : α → LaurentSeries L) :
    π ℓ i (∑ a ∈ s, f a) = ∑ a ∈ s, π ℓ i (f a) := by
  ext n
  rw [coeff_π, HahnSeries.coeff_sum, map_sum, HahnSeries.coeff_sum]
  rfl

theorem π_ιm_mul (i : Fin d) (k : LaurentSeries F) (y : LaurentSeries L) :
    π ℓ i (ιm F L k * y) = k * π ℓ i y := by
  conv_lhs => rw [decomp ℓ y]
  have : ιm F L k * ∑ j, HahnSeries.C (ℓ j) * ιm F L (π ℓ j y) =
      ∑ j, HahnSeries.C (ℓ j) * ιm F L (k * π ℓ j y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]; ring
  rw [this, π_sum]

end

end DNUN

namespace DLNorm

noncomputable section

open scoped TensorProduct

instance instTowerLS' {F E : Type} [Field F] [Field E] [Algebra F E] :
    @IsScalarTower F E (LaurentSeries E) _ (Algebra.toSMul) (Algebra.toSMul) := by
  refine IsScalarTower.of_algebraMap_eq (fun x => ?_)
  rw [HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
    PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

theorem tensor_normal {F L : Type} [Field F] [Field L] [Algebra F L] [CharZero F]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (U : Subalgebra F (LaurentSeries F))
    (hU : ∀ z : LaurentSeries F, (∃ a ∈ U, ∃ b ∈ U, b ≠ 0 ∧ z * b = a) → IsIntegral U z → z ∈ U)
    (κ : U →ₐ[F] LaurentSeries L)
    (hκ : ∀ (u : U) (m : ℤ), (κ u).coeff m = algebraMap F L (u.1.coeff m)) :
    let κL : L ⊗[F] U →ₐ[L] LaurentSeries L :=
      Algebra.TensorProduct.lift (Algebra.ofId L (LaurentSeries L)) κ (fun _ _ => Commute.all _ _)
    let W : Subalgebra L (LaurentSeries L) := κL.range
    ∀ z : LaurentSeries L, (∃ a ∈ W, ∃ b ∈ W, b ≠ 0 ∧ z * b = a) → IsIntegral W z → z ∈ W := by
  classical
  intro κL W z hfrac hzint
  let ℓ : Module.Basis (Fin (Module.finrank F L)) F L := Module.finBasis F L
  have hκι : ∀ u : U, κ u = DNUN.ιm F L u.1 := fun u => by
    ext m; rw [hκ, DNUN.coeff_ιm]
  have hκL : ∀ (m : L) (u : U), κL (m ⊗ₜ u) = HahnSeries.C m * DNUN.ιm F L u.1 := by
    intro m u
    simp only [κL, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, hκι, DNUN.alg_eq_C]
  have hWπ : ∀ w ∈ W, ∀ i, DNUN.π ℓ i w ∈ U := by
    intro w hw i
    obtain ⟨x, rfl⟩ := (AlgHom.mem_range κL).1 hw
    clear hw
    induction x using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      have : DNUN.π ℓ i 0 = 0 := by ext n; simp [DNUN.coeff_π]
      rw [this]; exact U.zero_mem
    | tmul m u =>
      rw [hκL, DNUN.π_C_mul_ιm]
      refine U.mul_mem ?_ u.2
      rw [← DNUN.alg_eq_C]; exact U.algebraMap_mem _
    | add x y hx hy =>
      rw [map_add, DNUN.π_add]; exact U.add_mem hx hy
  have hWmem : ∀ c : Fin (Module.finrank F L) → LaurentSeries F, (∀ i, c i ∈ U) →
      ∑ j, HahnSeries.C (ℓ j) * DNUN.ιm F L (c j) ∈ W := by
    intro c hc
    refine Subalgebra.sum_mem _ fun j _ => ?_
    exact (AlgHom.mem_range κL).2 ⟨ℓ j ⊗ₜ ⟨c j, hc j⟩, hκL _ _⟩
  have hWι : ∀ u ∈ U, DNUN.ιm F L u ∈ W := by
    intro u hu
    refine (AlgHom.mem_range κL).2 ⟨(1 : L) ⊗ₜ ⟨u, hu⟩, ?_⟩
    rw [hκL, map_one, one_mul]
  have hWC : ∀ m : L, HahnSeries.C m ∈ W := by
    intro m
    refine (AlgHom.mem_range κL).2 ⟨m ⊗ₜ (1 : U), ?_⟩
    rw [hκL]; simp
  let _ : Algebra (LaurentSeries F) (LaurentSeries L) := (DNUN.ιm F L).toAlgebra
  have halgU : ∀ u : U, algebraMap U (LaurentSeries L) u = DNUN.ιm F L u.1 := fun u => rfl
  -- 常数的整性
  have hCint : ∀ m : L, IsIntegral U (HahnSeries.C m : LaurentSeries L) := by
    intro m
    have hmi : IsIntegral F m := Algebra.IsIntegral.isIntegral m
    refine ⟨(minpoly F m).map (algebraMap F U), (minpoly.monic hmi).map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap U (LaurentSeries L)).comp (algebraMap F U) =
        (HahnSeries.C : L →+* LaurentSeries L).comp (algebraMap F L) := by
      refine RingHom.ext fun c => ?_
      rw [RingHom.comp_apply, halgU]
      show DNUN.ιm F L (algebraMap F (LaurentSeries F) c) = _
      rw [DNUN.alg_eq_C, DNUN.ιm_C]
      rfl
    rw [hcomp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  have hintW : ∀ w ∈ W, w ∈ integralClosure U (LaurentSeries L) := by
    intro w hw
    rw [DNUN.decomp ℓ w]
    refine Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (hCint _) ?_
    have := isIntegral_algebraMap (R := U) (A := LaurentSeries L) (x := ⟨_, hWπ w hw j⟩)
    rwa [halgU] at this
  -- z 在 U 上整
  have hzU : IsIntegral U z := by
    obtain ⟨p, hpm, hp⟩ := hzint
    let φ : W →+* integralClosure U (LaurentSeries L) :=
      { toFun := fun w => ⟨w.1, hintW w.1 w.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hz' : IsIntegral (integralClosure U (LaurentSeries L)) z := by
      refine ⟨p.map φ, hpm.map φ, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hp
    have htow : IsScalarTower U (integralClosure U (LaurentSeries L)) (LaurentSeries L) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    exact isIntegral_trans (R := U) (A := integralClosure U (LaurentSeries L)) z hz'
  -- K-基：坐标同构
  have hsmul : ∀ (k : LaurentSeries F) (y : LaurentSeries L), k • y = DNUN.ιm F L k * y :=
    fun k y => Algebra.smul_def k y
  let e : LaurentSeries L ≃ₗ[LaurentSeries F] (Fin (Module.finrank F L) → LaurentSeries F) :=
    { toFun := fun y i => DNUN.π ℓ i y
      invFun := fun c => ∑ j, HahnSeries.C (ℓ j) * DNUN.ιm F L (c j)
      map_add' := fun x y => funext fun i => DNUN.π_add ℓ i x y
      map_smul' := fun k y => funext fun i => by
        simp only [hsmul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        exact DNUN.π_ιm_mul ℓ i k y
      left_inv := fun y => (DNUN.decomp ℓ y).symm
      right_inv := fun c => funext fun i => DNUN.π_sum ℓ c i }
  let b := Module.Basis.ofEquivFun e
  have hb_repr : ∀ y i, b.repr y i = DNUN.π ℓ i y := fun y i => by
    simp [b, e]
  have hb_apply : ∀ i, b i = HahnSeries.C (ℓ i) := by
    intro i
    simp only [b, Module.Basis.coe_ofEquivFun, e, LinearEquiv.coe_symm_mk]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  have : FiniteDimensional (LaurentSeries F) (LaurentSeries L) := Module.Finite.of_basis b
  -- 迹公式
  let ℓ' := ℓ.traceDual
  have htrF : ∀ x : L, Algebra.trace F L x = ∑ i, ℓ.coord i (x * ℓ i) := by
    intro x
    rw [Algebra.trace_eq_matrix_trace ℓ, Matrix.trace]
    simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, Module.Basis.coord_apply]
  have htr : ∀ j y, Algebra.trace (LaurentSeries F) (LaurentSeries L)
      (HahnSeries.C (ℓ' j) * y) = DNUN.π ℓ j y := by
    intro j y
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
    simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, hb_repr, hb_apply]
    have hy := DNUN.decomp ℓ y
    set c := fun k => DNUN.π ℓ k y with hc
    have h1 : ∀ i, HahnSeries.C (ℓ' j) * y * HahnSeries.C (ℓ i) =
        ∑ k, HahnSeries.C (ℓ' j * ℓ k * ℓ i) * DNUN.ιm F L (c k) := by
      intro i
      conv_lhs => rw [hy]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [map_mul]
      ring
    simp only [h1, DNUN.π_finset_sum, DNUN.π_C_mul_ιm]
    rw [Finset.sum_comm]
    have h2 : ∀ k, ∑ i, HahnSeries.C (ℓ.coord i (ℓ' j * ℓ k * ℓ i)) * c k =
        HahnSeries.C (if k = j then (1 : F) else 0) * c k := by
      intro k
      rw [← Finset.sum_mul, ← map_sum, ← htrF, Module.Basis.trace_traceDual_mul]
    simp only [h2]
    rw [Finset.sum_eq_single j]
    · simp [hc]
    · intro k _ hk; simp [hk]
    · simp
  -- W 中元素的 U-多项式值仍在 W
  have haevalW : ∀ (q : Polynomial U) (x : LaurentSeries L), x ∈ W → Polynomial.aeval x q ∈ W := by
    intro q x hx
    rw [Polynomial.aeval_eq_sum_range]
    refine Subalgebra.sum_mem _ fun k _ => ?_
    rw [Algebra.smul_def, halgU]
    exact W.mul_mem (hWι _ (q.coeff k).2) (W.pow_mem hx _)
  -- 分母
  obtain ⟨a, ha, bb, hbb, hbb0, hzab⟩ := hfrac
  obtain ⟨p, hpm, hp⟩ := hintW bb hbb
  have hp0 : p ≠ 0 := hpm.ne_zero
  obtain ⟨q, hpq, hXq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  simp only [map_zero, sub_zero] at hpq hXq
  have hq0 : q.coeff 0 ≠ 0 := fun h => hXq (Polynomial.X_dvd_iff.2 h)
  have hqb : Polynomial.aeval bb q = 0 := by
    have : Polynomial.aeval bb p = 0 := hp
    rw [hpq, map_mul, map_pow, Polynomial.aeval_X] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hbb0)
  have hdecq := Polynomial.X_mul_divX_add q
  have hN : DNUN.ιm F L (q.coeff 0).1 = -(bb * Polynomial.aeval bb q.divX) := by
    have := congrArg (Polynomial.aeval bb) hdecq
    rw [hqb, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, halgU] at this
    linear_combination this
  have hzN : z * DNUN.ιm F L (q.coeff 0).1 ∈ W := by
    rw [hN, mul_neg, ← mul_assoc, hzab]
    exact W.neg_mem (W.mul_mem ha (haevalW _ _ hbb))
  -- 坐标都在 U 中
  have hcoord : ∀ j, DNUN.π ℓ j z ∈ U := by
    intro j
    apply hU
    · refine ⟨DNUN.π ℓ j (z * DNUN.ιm F L (q.coeff 0).1), hWπ _ hzN j, (q.coeff 0).1,
        (q.coeff 0).2, fun h => hq0 (Subtype.ext h), ?_⟩
      rw [mul_comm z, DNUN.π_ιm_mul, mul_comm]
    · rw [← htr]
      exact Algebra.isIntegral_trace ((hCint _).mul hzU)
  rw [DNUN.decomp ℓ z]
  exact hWmem _ hcoord

end

end DLNorm
