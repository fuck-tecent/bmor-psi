import Mathlib
import Conjectures.JoshiAbc.AlpogeParshinGlobalStableModel.Basic
import Conjectures.JoshiAbc.AlpogeParshinGlobalStableModel.QuotGrading

namespace GS

noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial NumberField

abbrev R : Type := MvPolynomial (Fin 3) ℤ ⧸ Ideal.span {Fh}

def 𝒜 (n : ℕ) : Submodule ℤ R :=
  (weightedHomogeneousSubmodule ℤ wt n).map (Ideal.Quotient.mkₐ ℤ (Ideal.span {Fh})).toLinearMap

instance wtGraded : GradedAlgebra (weightedHomogeneousSubmodule ℤ wt) :=
  weightedGradedAlgebra ℤ wt

theorem X_hom (i : Fin 3) : IsWeightedHomogeneous wt (X i : MvPolynomial (Fin 3) ℤ) (wt i) :=
  isWeightedHomogeneous_X ℤ wt i

theorem Fh_hom : IsWeightedHomogeneous wt Fh 6 := by
  have h0 := X_hom 0
  have h1 := X_hom 1
  have h2 := X_hom 2
  simp only [wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  unfold Fh
  refine IsWeightedHomogeneous.sub (IsWeightedHomogeneous.sub (IsWeightedHomogeneous.add
    (h1.pow 2) ((((h0.pow 3).add (h2.pow 3))).mul h1)) ((h0.pow 2).mul (h2.pow 4)))
    (h0.mul (h2.pow 5))

theorem span_Fh_homogeneous :
    (Ideal.span {Fh}).IsHomogeneous (weightedHomogeneousSubmodule ℤ wt) := by
  apply Ideal.homogeneous_span
  rintro x rfl
  exact ⟨6, Fh_hom⟩

instance gradedAlgebra : GradedAlgebra 𝒜 :=
  GS1.qGradedAlgebra (weightedHomogeneousSubmodule ℤ wt) (Ideal.span {Fh}) span_Fh_homogeneous

def Xg : R := Ideal.Quotient.mk _ (X 0)
def Yg : R := Ideal.Quotient.mk _ (X 1)
def Zg : R := Ideal.Quotient.mk _ (X 2)

theorem Xg_mem : Xg ∈ 𝒜 1 := GS1.mk_mem_qgr _ _ (X_hom 0)
theorem Yg_mem : Yg ∈ 𝒜 3 := GS1.mk_mem_qgr _ _ (X_hom 1)
theorem Zg_mem : Zg ∈ 𝒜 1 := GS1.mk_mem_qgr _ _ (X_hom 2)

abbrev 𝒳 : Scheme.{0} := Proj 𝒜

/-- 赋值 (X,Y,Z) ↦ (0,0,1)，曲线上的整点。 -/
def evR : R →+* ℤ :=
  Ideal.Quotient.lift _ (MvPolynomial.eval ![0, 0, 1]) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp [Fh])

theorem mem_𝒜_zero (r : R) (hr : r ∈ 𝒜 0) : ∃ n : ℤ, r = (n : R) := by
  obtain ⟨P, hP, rfl⟩ := hr
  have hP' : IsWeightedHomogeneous wt P 0 := hP
  have hw : ∀ i : Fin 3, wt i ≠ 0 := by decide
  have : P = C (P.coeff 0) := by
    rw [← weightedHomogeneousComponent_zero P hw, weightedHomogeneousComponent_eq_self hP']
  refine ⟨P.coeff 0, ?_⟩
  nth_rewrite 1 [this]
  exact eq_intCast ((Ideal.Quotient.mk (Ideal.span {Fh})).comp C) (P.coeff 0)

def baseHom : 𝓞 ℚ →+* 𝒜 0 :=
  (Int.castRingHom (𝒜 0)).comp Rat.ringOfIntegersEquiv.toRingHom

theorem intCast_bijective : Function.Bijective (Int.castRingHom (𝒜 0)) := by
  constructor
  · intro a b h
    have h' : ((a : 𝒜 0) : R) = ((b : 𝒜 0) : R) := by simpa using congrArg Subtype.val h
    have := congrArg evR h'
    rwa [SetLike.GradeZero.coe_intCast, SetLike.GradeZero.coe_intCast, map_intCast,
      map_intCast] at this
  · rintro ⟨r, hr⟩
    obtain ⟨n, rfl⟩ := mem_𝒜_zero r hr
    exact ⟨n, Subtype.ext (by simp [SetLike.GradeZero.coe_intCast])⟩

theorem baseHom_bijective : Function.Bijective baseHom :=
  intCast_bijective.comp Rat.ringOfIntegersEquiv.bijective

def f : 𝒳 ⟶ Spec (.of (𝓞 ℚ)) := Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom baseHom)

theorem adjoin_int_top : Algebra.adjoin ℤ (Set.range ![Xg, Yg, Zg]) = ⊤ := by
  have h : (Algebra.adjoin ℤ (Set.range (X : Fin 3 → MvPolynomial (Fin 3) ℤ))).map
      (Ideal.Quotient.mkₐ ℤ (Ideal.span {Fh})) = ⊤ := by
    rw [MvPolynomial.adjoin_range_X, Algebra.map_top, AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective ℤ _
  rw [AlgHom.map_adjoin, ← Set.range_comp] at h
  convert h using 3
  ext i
  fin_cases i <;> rfl

instance towerZ : IsScalarTower ℤ (𝒜 0) R :=
  ⟨fun n a b => by
    change ((n • a : 𝒜 0) : R) * b = n • ((a : R) * b)
    rw [SetLike.val_smul, smul_mul_assoc]⟩

theorem adjoin_top : Algebra.adjoin (𝒜 0) (Set.range ![Xg, Yg, Zg]) = ⊤ := by
  rw [eq_top_iff]
  intro r _
  have hr : r ∈ Algebra.adjoin ℤ (Set.range ![Xg, Yg, Zg]) := by rw [adjoin_int_top]; trivial
  have : Algebra.adjoin ℤ (Set.range ![Xg, Yg, Zg]) ≤
      (Algebra.adjoin (𝒜 0) (Set.range ![Xg, Yg, Zg])).restrictScalars ℤ :=
    Algebra.adjoin_le Algebra.subset_adjoin
  exact this hr

instance finiteType : Algebra.FiniteType (𝒜 0) R :=
  Algebra.FiniteType.of_restrictScalars_finiteType ℤ (𝒜 0) R

theorem f_isProper : IsProper f := by
  have : IsIso (CommRingCat.ofHom baseHom) :=
    (RingEquiv.ofBijective baseHom baseHom_bijective).toCommRingCatIso.isIso_hom
  unfold f
  infer_instance

def UZ : 𝒳.Opens := Proj.basicOpen 𝒜 Zg
def UX : 𝒳.Opens := Proj.basicOpen 𝒜 Xg

theorem Fh_rel : Yg ^ 2 = -(Xg ^ 3 + Zg ^ 3) * Yg + Xg ^ 2 * Zg ^ 4 + Xg * Zg ^ 5 := by
  have : Ideal.Quotient.mk (Ideal.span {Fh}) (X 1 ^ 2 + (X 0 ^ 3 + X 2 ^ 3) * X 1 -
      X 0 ^ 2 * X 2 ^ 4 - X 0 * X 2 ^ 5) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  simp only [map_sub, map_add, map_mul, map_pow] at this
  simp only [Xg, Yg, Zg]
  linear_combination this

theorem cover : UZ ⊔ UX = ⊤ := by
  have h := Proj.iSup_basicOpen_eq_top' 𝒜 ![Xg, Yg, Zg]
    (fun i => by fin_cases i; exacts [⟨1, Xg_mem⟩, ⟨3, Yg_mem⟩, ⟨1, Zg_mem⟩]) adjoin_top
  rw [eq_top_iff, ← h, iSup_le_iff]
  intro i
  fin_cases i
  · exact le_sup_right
  · intro x hx
    by_contra hc
    simp only [TopologicalSpace.Opens.mem_sup, not_or, UZ, UX, Proj.mem_basicOpen,
      not_not] at hc
    have hY : Yg ∉ x.asHomogeneousIdeal := hx
    have hZ : Zg ∈ x.asHomogeneousIdeal.toIdeal := hc.1
    have hX : Xg ∈ x.asHomogeneousIdeal.toIdeal := hc.2
    apply hY
    have hp := x.isPrime
    apply hp.mem_of_pow_mem 2
    rw [Fh_rel]
    refine add_mem (add_mem ?_ ?_) ?_
    · exact Ideal.mul_mem_right _ _ (neg_mem (add_mem
        (Ideal.pow_mem_of_mem _ hX _ (by norm_num)) (Ideal.pow_mem_of_mem _ hZ _ (by norm_num))))
    · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hX _ (by norm_num))
    · exact Ideal.mul_mem_right _ _ hX
  · exact le_sup_left

theorem UZ_affine : IsAffineOpen UZ := Proj.isAffineOpen_basicOpen 𝒜 Zg Zg_mem one_pos
theorem UX_affine : IsAffineOpen UX := Proj.isAffineOpen_basicOpen 𝒜 Xg Xg_mem one_pos

/-! ### 仿射卡 D₊(Z) -/

section ChartZ

open HomogeneousLocalization

theorem mk_eq_alg_mul (s x : R) (n : ℕ) (h : s ^ n ∈ Submonoid.powers s) :
    (Localization.mk x ⟨s ^ n, h⟩ : Localization.Away s) =
      algebraMap R _ x * (Localization.mk 1 ⟨s, Submonoid.mem_powers s⟩) ^ n := by
  rw [Localization.mk_pow, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
  congr 1
  · ring
  · ext; simp

theorem alg_mul_inv (s : R) :
    algebraMap R (Localization.Away s) s * Localization.mk 1 ⟨s, Submonoid.mem_powers s⟩ = 1 := by
  rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul]
  exact Localization.mk_self ⟨s, Submonoid.mem_powers s⟩

def aZ : Away 𝒜 Zg := Away.mk 𝒜 Zg_mem 1 Xg (by simpa using Xg_mem)
def bZ : Away 𝒜 Zg := Away.mk 𝒜 Zg_mem 3 Yg (by simpa using Yg_mem)

set_option synthInstance.maxHeartbeats 200000 in
theorem Fh_rel_loc (s : R) :
    (algebraMap R (Localization.Away s) Yg) ^ 2 +
      ((algebraMap R (Localization.Away s) Xg) ^ 3 + (algebraMap R (Localization.Away s) Zg) ^ 3) *
        (algebraMap R (Localization.Away s) Yg) -
      (algebraMap R (Localization.Away s) Xg) ^ 2 * (algebraMap R (Localization.Away s) Zg) ^ 4 -
      (algebraMap R (Localization.Away s) Xg) * (algebraMap R (Localization.Away s) Zg) ^ 5 = 0 := by
  have h0 : Yg ^ 2 + (Xg ^ 3 + Zg ^ 3) * Yg - Xg ^ 2 * Zg ^ 4 - Xg * Zg ^ 5 = 0 := by
    linear_combination Fh_rel
  have := congrArg (algebraMap R (Localization.Away s)) h0
  simp only [map_sub, map_add, map_mul, map_pow, map_zero] at this
  exact this

theorem F_aZ_bZ : MvPolynomial.aeval ![aZ, bZ] F = 0 := by
  apply val_injective
  have hz := alg_mul_inv Zg
  have hF := Fh_rel_loc Zg
  set zi : Localization.Away Zg := Localization.mk 1 ⟨Zg, Submonoid.mem_powers Zg⟩
  set A := algebraMap R (Localization.Away Zg)
  have ha : aZ.val = A Xg * zi := by
    simp only [aZ, Away.val_mk]; rw [mk_eq_alg_mul, pow_one]
  have hb : bZ.val = A Yg * zi ^ 3 := by
    simp only [bZ, Away.val_mk]; rw [mk_eq_alg_mul]
  simp only [F, map_add, map_sub, map_mul, map_pow, map_one, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, val_add, val_sub, val_mul,
    val_pow, val_one, val_zero, ha, hb]
  set t := A Zg * zi
  linear_combination zi ^ 6 * hF - (A Yg * zi ^ 3 * (1 + t + t ^ 2) -
    A Xg ^ 2 * zi ^ 2 * (1 + t + t ^ 2 + t ^ 3) - A Xg * zi * (1 + t + t ^ 2 + t ^ 3 + t ^ 4)) * hz

def ψZ : BZ →+* Away 𝒜 Zg :=
  Ideal.Quotient.lift _ (MvPolynomial.aeval ![aZ, bZ]).toRingHom (by
    intro p hp
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    simp [F_aZ_bZ])

theorem ψZ_xZ : ψZ xZ = aZ := by simp [ψZ, xZ]
theorem ψZ_yZ : ψZ yZ = bZ := by simp [ψZ, yZ]

def θZ : R →+* BZ :=
  Ideal.Quotient.lift _ (MvPolynomial.aeval ![xZ, yZ, 1]).toRingHom (by
    intro p hp
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    have hF : yZ ^ 2 + (xZ ^ 3 + 1) * yZ - xZ ^ 2 - xZ = 0 := by
      have : Ideal.Quotient.mk (Ideal.span {F}) (X 1 ^ 2 + (X 0 ^ 3 + 1) * X 1 - X 0 ^ 2 - X 0) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      simp only [map_sub, map_add, map_mul, map_pow, map_one] at this
      exact this
    simp only [Fh, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_sub, map_add, map_pow,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (MvPolynomial.aeval ![xZ, yZ, 1] c) * hF)

theorem θZ_Zg : θZ Zg = 1 := by simp [θZ, Zg]
theorem θZ_Xg : θZ Xg = xZ := by simp [θZ, Xg]
theorem θZ_Yg : θZ Yg = yZ := by simp [θZ, Yg]

def θZl : Localization.Away Zg →+* BZ :=
  IsLocalization.Away.lift Zg (g := θZ) (by rw [θZ_Zg]; exact isUnit_one)

theorem θZl_alg (r : R) : θZl (algebraMap R _ r) = θZ r := IsLocalization.Away.lift_eq _ _ _

theorem θZl_zi : θZl (Localization.mk 1 ⟨Zg, Submonoid.mem_powers Zg⟩) = 1 := by
  have := congrArg θZl (alg_mul_inv Zg)
  rwa [map_mul, map_one, θZl_alg, θZ_Zg, one_mul] at this

def χZ : Away 𝒜 Zg →+* BZ := θZl.comp (algebraMap (Away 𝒜 Zg) (Localization.Away Zg))

theorem χZ_ψZ (b : BZ) : χZ (ψZ b) = b := by
  have : χZ.comp ψZ = RingHom.id BZ := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro n; simp
    · intro i
      fin_cases i
      · change χZ (ψZ xZ) = xZ
        rw [ψZ_xZ]
        simp only [χZ, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, aZ,
          Away.val_mk]
        rw [mk_eq_alg_mul, map_mul, map_pow, θZl_alg, θZl_zi, θZ_Xg]; simp
      · change χZ (ψZ yZ) = yZ
        rw [ψZ_yZ]
        simp only [χZ, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, bZ,
          Away.val_mk]
        rw [mk_eq_alg_mul, map_mul, map_pow, θZl_alg, θZl_zi, θZ_Yg]; simp
  exact DFunLike.congr_fun this b

theorem ψZ_injective : Function.Injective ψZ :=
  Function.LeftInverse.injective χZ_ψZ

theorem v_deg : ∀ i, ![Xg, Yg, Zg] i ∈ 𝒜 (![1, 3, 1] i) := by
  intro i; fin_cases i; exacts [Xg_mem, Yg_mem, Zg_mem]

theorem ψZ_surjective : Function.Surjective ψZ := by
  intro y
  have hy : y ∈ (⊤ : Subalgebra (𝒜 0) (Away 𝒜 Zg)) := trivial
  rw [← Away.adjoin_mk_prod_pow_eq_top Zg_mem (Fin 3) ![Xg, Yg, Zg] adjoin_top ![1, 3, 1]
    v_deg] at hy
  suffices y ∈ ψZ.range from this
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ai, hai, -, rfl⟩ := hx
    refine ⟨xZ ^ ai 0 * yZ ^ ai 1, ?_⟩
    apply val_injective
    have hz := alg_mul_inv Zg
    set zi : Localization.Away Zg := Localization.mk 1 ⟨Zg, Submonoid.mem_powers Zg⟩
    simp only [map_mul, map_pow, ψZ_xZ, ψZ_yZ, val_mul, val_pow, aZ, bZ, Away.val_mk]
    rw [mk_eq_alg_mul, mk_eq_alg_mul, mk_eq_alg_mul, Fin.prod_univ_three]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul, mul_one] at hai ⊢
    rw [← hai]
    simp only [map_mul, map_pow]
    simp only [pow_one]
    set A := algebraMap R (Localization.Away Zg)
    have : A Zg ^ ai 2 * zi ^ ai 2 = 1 := by rw [← mul_pow, hz, one_pow]
    calc (A Xg * zi) ^ ai 0 * (A Yg * zi ^ 3) ^ ai 1
        = (A Xg * zi) ^ ai 0 * (A Yg * zi ^ 3) ^ ai 1 * (A Zg ^ ai 2 * zi ^ ai 2) := by
          rw [this, mul_one]
      _ = _ := by ring
  | algebraMap r =>
    obtain ⟨n, hn⟩ := mem_𝒜_zero r.1 r.2
    have : r = (n : 𝒜 0) := Subtype.ext (by rw [hn, SetLike.GradeZero.coe_intCast])
    exact ⟨n, by rw [this, map_intCast, map_intCast]⟩
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

def awayEquivZ : Away 𝒜 Zg ≃+* BZ :=
  (RingEquiv.ofBijective ψZ ⟨ψZ_injective, ψZ_surjective⟩).symm

end ChartZ

/-! ### 仿射卡 D₊(X) -/

section ChartX

open HomogeneousLocalization

def aX : Away 𝒜 Xg := Away.mk 𝒜 Xg_mem 1 Zg (by simpa using Zg_mem)
def bX : Away 𝒜 Xg := Away.mk 𝒜 Xg_mem 3 Yg (by simpa using Yg_mem)

set_option synthInstance.maxHeartbeats 200000 in
theorem G_aX_bX : MvPolynomial.aeval ![aX, bX] G = 0 := by
  apply val_injective
  have hz := alg_mul_inv Xg
  have hF := Fh_rel_loc Xg
  set zi : Localization.Away Xg := Localization.mk 1 ⟨Xg, Submonoid.mem_powers Xg⟩
  set A := algebraMap R (Localization.Away Xg)
  have ha : aX.val = A Zg * zi := by
    simp only [aX, Away.val_mk]; rw [mk_eq_alg_mul, pow_one]
  have hb : bX.val = A Yg * zi ^ 3 := by
    simp only [bX, Away.val_mk]; rw [mk_eq_alg_mul]
  simp only [G, map_add, map_sub, map_mul, map_pow, map_one, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, val_add, val_sub, val_mul,
    val_pow, val_one, val_zero, ha, hb]
  set t := A Xg * zi
  linear_combination zi ^ 6 * hF - (A Yg * zi ^ 3 * (1 + t + t ^ 2) -
    A Zg ^ 4 * zi ^ 4 * (1 + t) - A Zg ^ 5 * zi ^ 5) * hz

def ψX : BX →+* Away 𝒜 Xg :=
  Ideal.Quotient.lift _ (MvPolynomial.aeval ![aX, bX]).toRingHom (by
    intro p hp
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    simp [G_aX_bX])

theorem ψX_uX : ψX uX = aX := by simp [ψX, uX]
theorem ψX_vX : ψX vX = bX := by simp [ψX, vX]

def θX : R →+* BX :=
  Ideal.Quotient.lift _ (MvPolynomial.aeval ![1, vX, uX]).toRingHom (by
    intro p hp
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    have hF : vX ^ 2 + (1 + uX ^ 3) * vX - uX ^ 4 - uX ^ 5 = 0 := by
      have : Ideal.Quotient.mk (Ideal.span {G}) (X 1 ^ 2 + (1 + X 0 ^ 3) * X 1 - X 0 ^ 4 - X 0 ^ 5) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      simp only [map_sub, map_add, map_mul, map_pow, map_one] at this
      exact this
    simp only [Fh, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_sub, map_add, map_pow,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (MvPolynomial.aeval ![1, vX, uX] c) * hF)

theorem θX_Xg : θX Xg = 1 := by simp [θX, Xg]
theorem θX_Zg : θX Zg = uX := by simp [θX, Zg]
theorem θX_Yg : θX Yg = vX := by simp [θX, Yg]

def θXl : Localization.Away Xg →+* BX :=
  IsLocalization.Away.lift Xg (g := θX) (by rw [θX_Xg]; exact isUnit_one)

theorem θXl_alg (r : R) : θXl (algebraMap R _ r) = θX r := IsLocalization.Away.lift_eq _ _ _

theorem θXl_zi : θXl (Localization.mk 1 ⟨Xg, Submonoid.mem_powers Xg⟩) = 1 := by
  have := congrArg θXl (alg_mul_inv Xg)
  rwa [map_mul, map_one, θXl_alg, θX_Xg, one_mul] at this

def χX : Away 𝒜 Xg →+* BX := θXl.comp (algebraMap (Away 𝒜 Xg) (Localization.Away Xg))

theorem χX_ψX (b : BX) : χX (ψX b) = b := by
  have : χX.comp ψX = RingHom.id BX := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro n; simp
    · intro i
      fin_cases i
      · change χX (ψX uX) = uX
        rw [ψX_uX]
        simp only [χX, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, aX,
          Away.val_mk]
        rw [mk_eq_alg_mul, map_mul, map_pow, θXl_alg, θXl_zi, θX_Zg]; simp
      · change χX (ψX vX) = vX
        rw [ψX_vX]
        simp only [χX, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, bX,
          Away.val_mk]
        rw [mk_eq_alg_mul, map_mul, map_pow, θXl_alg, θXl_zi, θX_Yg]; simp
  exact DFunLike.congr_fun this b

theorem ψX_injective : Function.Injective ψX :=
  Function.LeftInverse.injective χX_ψX

theorem ψX_surjective : Function.Surjective ψX := by
  intro y
  have hy : y ∈ (⊤ : Subalgebra (𝒜 0) (Away 𝒜 Xg)) := trivial
  rw [← Away.adjoin_mk_prod_pow_eq_top Xg_mem (Fin 3) ![Xg, Yg, Zg] adjoin_top ![1, 3, 1]
    v_deg] at hy
  suffices y ∈ ψX.range from this
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ai, hai, -, rfl⟩ := hx
    refine ⟨uX ^ ai 2 * vX ^ ai 1, ?_⟩
    apply val_injective
    have hz := alg_mul_inv Xg
    set zi : Localization.Away Xg := Localization.mk 1 ⟨Xg, Submonoid.mem_powers Xg⟩
    simp only [map_mul, map_pow, ψX_uX, ψX_vX, val_mul, val_pow, aX, bX, Away.val_mk]
    rw [mk_eq_alg_mul, mk_eq_alg_mul, mk_eq_alg_mul, Fin.prod_univ_three]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul, mul_one] at hai ⊢
    rw [← hai]
    simp only [map_mul, map_pow]
    simp only [pow_one]
    set A := algebraMap R (Localization.Away Xg)
    have : A Xg ^ ai 0 * zi ^ ai 0 = 1 := by rw [← mul_pow, hz, one_pow]
    calc (A Zg * zi) ^ ai 2 * (A Yg * zi ^ 3) ^ ai 1
        = (A Zg * zi) ^ ai 2 * (A Yg * zi ^ 3) ^ ai 1 * (A Xg ^ ai 0 * zi ^ ai 0) := by
          rw [this, mul_one]
      _ = _ := by ring
  | algebraMap r =>
    obtain ⟨n, hn⟩ := mem_𝒜_zero r.1 r.2
    have : r = (n : 𝒜 0) := Subtype.ext (by rw [hn, SetLike.GradeZero.coe_intCast])
    exact ⟨n, by rw [this, map_intCast, map_intCast]⟩
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

def awayEquivX : Away 𝒜 Xg ≃+* BX :=
  (RingEquiv.ofBijective ψX ⟨ψX_injective, ψX_surjective⟩).symm

end ChartX

def eZ : Γ(𝒳, UZ) ≃+* BZ :=
  (Proj.basicOpenIsoAway 𝒜 Zg Zg_mem one_pos).symm.commRingCatIsoToRingEquiv.trans awayEquivZ
def eX : Γ(𝒳, UX) ≃+* BX :=
  (Proj.basicOpenIsoAway 𝒜 Xg Xg_mem one_pos).symm.commRingCatIsoToRingEquiv.trans awayEquivX

theorem ringHom_eq_of_equiv_int {S T : Type*} [Ring S] [Ring T] (e : S ≃+* ℤ) (φ ψ : S →+* T) :
    φ = ψ := by
  have h : φ.comp e.symm.toRingHom = ψ.comp e.symm.toRingHom := RingHom.ext_int _ _
  ext s
  have := DFunLike.congr_fun h (e s)
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply] at this
  exact this

def ΓbaseEquiv : Γ(Spec (.of (𝓞 ℚ)), ⊤) ≃+* ℤ :=
  (Scheme.ΓSpecIso (.of (𝓞 ℚ))).commRingCatIsoToRingEquiv.trans Rat.ringOfIntegersEquiv

theorem eZ_base (r : Γ(Spec (.of (𝓞 ℚ)), ⊤)) :
    eZ (f.appLE ⊤ UZ le_top r) =
      algebraMap ℤ BZ (Rat.ringOfIntegersEquiv ((Scheme.ΓSpecIso (.of (𝓞 ℚ))).hom r)) :=
  DFunLike.congr_fun (ringHom_eq_of_equiv_int ΓbaseEquiv
    (eZ.toRingHom.comp (f.appLE ⊤ UZ le_top).hom)
    ((algebraMap ℤ BZ).comp (Rat.ringOfIntegersEquiv.toRingHom.comp
      (Scheme.ΓSpecIso (.of (𝓞 ℚ))).hom.hom))) r

theorem eX_base (r : Γ(Spec (.of (𝓞 ℚ)), ⊤)) :
    eX (f.appLE ⊤ UX le_top r) =
      algebraMap ℤ BX (Rat.ringOfIntegersEquiv ((Scheme.ΓSpecIso (.of (𝓞 ℚ))).hom r)) :=
  DFunLike.congr_fun (ringHom_eq_of_equiv_int ΓbaseEquiv
    (eX.toRingHom.comp (f.appLE ⊤ UX le_top).hom)
    ((algebraMap ℤ BX).comp (Rat.ringOfIntegersEquiv.toRingHom.comp
      (Scheme.ΓSpecIso (.of (𝓞 ℚ))).hom.hom))) r

/-! ### 交集上的粘合关系 -/

def rZ : Γ(𝒳, UZ) ⟶ Γ(𝒳, UZ ⊓ UX) := 𝒳.presheaf.map (homOfLE inf_le_left).op
def rX : Γ(𝒳, UX) ⟶ Γ(𝒳, UZ ⊓ UX) := 𝒳.presheaf.map (homOfLE inf_le_right).op

open HomogeneousLocalization in
theorem eZ_symm (b : BZ) : eZ.symm b = (Proj.awayToSection 𝒜 Zg).hom (ψZ b) := rfl

open HomogeneousLocalization in
theorem eX_symm (b : BX) : eX.symm b = (Proj.awayToSection 𝒜 Xg).hom (ψX b) := rfl

theorem inter_eq : UZ ⊓ UX = Proj.basicOpen 𝒜 (Zg * Xg) := (Proj.basicOpen_mul 𝒜 Zg Xg).symm

open HomogeneousLocalization in
theorem resZ (h : Proj.basicOpen 𝒜 (Zg * Xg) ≤ UZ) (a : Away 𝒜 Zg) :
    𝒳.presheaf.map (homOfLE h).op ((Proj.awayToSection 𝒜 Zg).hom a) =
      (Proj.awayToSection 𝒜 (Zg * Xg)).hom (awayMap 𝒜 Xg_mem rfl a) := by
  have := Proj.awayMap_awayToSection 𝒜 (f := Zg) (g_deg := Xg_mem) (x := Zg * Xg) (hx := rfl)
  exact (congrArg (fun φ => φ.hom a) this).symm

open HomogeneousLocalization in
theorem resX (h : Proj.basicOpen 𝒜 (Zg * Xg) ≤ UX) (a : Away 𝒜 Xg) :
    𝒳.presheaf.map (homOfLE h).op ((Proj.awayToSection 𝒜 Xg).hom a) =
      (Proj.awayToSection 𝒜 (Zg * Xg)).hom (awayMap 𝒜 Zg_mem (mul_comm Zg Xg) a) := by
  have := Proj.awayMap_awayToSection 𝒜 (f := Xg) (g_deg := Zg_mem) (x := Zg * Xg)
    (hx := mul_comm Zg Xg)
  exact (congrArg (fun φ => φ.hom a) this).symm

open HomogeneousLocalization in
theorem overlap_xu_gen (W : 𝒳.Opens) (hW : W = Proj.basicOpen 𝒜 (Zg * Xg)) (h1 : W ≤ UZ)
    (h2 : W ≤ UX) :
    𝒳.presheaf.map (homOfLE h1).op (eZ.symm xZ) * 𝒳.presheaf.map (homOfLE h2).op (eX.symm uX)
      = 1 := by
  subst hW
  rw [eZ_symm, eX_symm, resZ, resX, ← map_mul, ψZ_xZ, ψX_uX]
  convert map_one (Proj.awayToSection 𝒜 (Zg * Xg)).hom
  apply val_injective
  simp only [aZ, aX, awayMap_mk, val_mul, Away.val_mk, val_one, Localization.mk_mul]
  rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

open HomogeneousLocalization in
theorem overlap_v_gen (W : 𝒳.Opens) (hW : W = Proj.basicOpen 𝒜 (Zg * Xg)) (h1 : W ≤ UZ)
    (h2 : W ≤ UX) :
    𝒳.presheaf.map (homOfLE h2).op (eX.symm vX) =
      𝒳.presheaf.map (homOfLE h1).op (eZ.symm yZ) *
        𝒳.presheaf.map (homOfLE h2).op (eX.symm uX) ^ 3 := by
  subst hW
  rw [eZ_symm, eX_symm, eX_symm, resZ, resX, resX, ← map_pow, ← map_mul, ψZ_yZ, ψX_uX, ψX_vX]
  congr 1
  apply val_injective
  simp only [aX, bX, bZ, awayMap_mk, val_mul, val_pow, Away.val_mk, Localization.mk_mul,
    Localization.mk_pow]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

theorem overlap_xu : rZ (eZ.symm xZ) * rX (eX.symm uX) = 1 :=
  overlap_xu_gen _ inter_eq _ _

theorem overlap_v : rX (eX.symm vX) = rZ (eZ.symm yZ) * rX (eX.symm uX) ^ 3 :=
  overlap_v_gen _ inter_eq _ _

/-! ### 交集是基本开集 -/

theorem opens_eq_of_preimage (U V₁ V₂ : 𝒳.Opens) (h₁ : V₁ ≤ U) (h₂ : V₂ ≤ U)
    (h : U.ι ⁻¹ᵁ V₁ = U.ι ⁻¹ᵁ V₂) : V₁ = V₂ := by
  ext x
  constructor
  · intro hx
    have : (⟨x, h₁ hx⟩ : U) ∈ U.ι ⁻¹ᵁ V₁ := hx
    rw [h] at this
    exact this
  · intro hx
    have : (⟨x, h₂ hx⟩ : U) ∈ U.ι ⁻¹ᵁ V₂ := hx
    rw [← h] at this
    exact this

open HomogeneousLocalization in
theorem preimZ : UZ.ι ⁻¹ᵁ UX = UZ.ι ⁻¹ᵁ 𝒳.basicOpen (eZ.symm xZ) := by
  have h1 := Proj.awayι_preimage_basicOpen 𝒜 Zg_mem one_pos Xg_mem one_pos
  have h2 : Away.isLocalizationElem Zg_mem Xg_mem = aZ := by
    apply val_injective; simp [aZ]
  have h3 := Scheme.Opens.toSpecΓ_preimage_basicOpen UZ (eZ.symm xZ)
  have hι : UZ.ι = (Proj.basicOpenIsoSpec 𝒜 Zg Zg_mem one_pos).hom ≫
      Proj.awayι 𝒜 Zg Zg_mem one_pos := by
    rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]; rfl
  rw [← h3, eZ_symm, ψZ_xZ, ← h2]
  rw [hι]
  change (Proj.basicOpenIsoSpec 𝒜 Zg Zg_mem one_pos).hom ⁻¹ᵁ
    (Proj.awayι 𝒜 Zg Zg_mem one_pos ⁻¹ᵁ Proj.basicOpen 𝒜 Xg) = _
  rw [h1, Proj.basicOpenIsoSpec_hom]
  rfl

open HomogeneousLocalization in
theorem preimX : UX.ι ⁻¹ᵁ UZ = UX.ι ⁻¹ᵁ 𝒳.basicOpen (eX.symm uX) := by
  have h1 := Proj.awayι_preimage_basicOpen 𝒜 Xg_mem one_pos Zg_mem one_pos
  have h2 : Away.isLocalizationElem Xg_mem Zg_mem = aX := by
    apply val_injective; simp [aX]
  have h3 := Scheme.Opens.toSpecΓ_preimage_basicOpen UX (eX.symm uX)
  have hι : UX.ι = (Proj.basicOpenIsoSpec 𝒜 Xg Xg_mem one_pos).hom ≫
      Proj.awayι 𝒜 Xg Xg_mem one_pos := by
    rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]; rfl
  rw [← h3, eX_symm, ψX_uX, ← h2]
  rw [hι]
  change (Proj.basicOpenIsoSpec 𝒜 Xg Xg_mem one_pos).hom ⁻¹ᵁ
    (Proj.awayι 𝒜 Xg Xg_mem one_pos ⁻¹ᵁ Proj.basicOpen 𝒜 Zg) = _
  rw [h1, Proj.basicOpenIsoSpec_hom]
  rfl

theorem inter_eq_basicOpen_x : UZ ⊓ UX = 𝒳.basicOpen (eZ.symm xZ) := by
  apply opens_eq_of_preimage UZ _ _ inf_le_left (𝒳.basicOpen_le _)
  rw [← preimZ]
  ext x
  exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩

theorem inter_eq_basicOpen_u : UZ ⊓ UX = 𝒳.basicOpen (eX.symm uX) := by
  apply opens_eq_of_preimage UX _ _ inf_le_right (𝒳.basicOpen_le _)
  rw [← preimX]
  ext x
  exact ⟨fun h => h.1, fun h => ⟨h, x.2⟩⟩


section B2Sch


open CategoryTheory AlgebraicGeometry

/-! ## B2 概形层：平坦 -/

theorem appLE_UZ_flat : (f.appLE ⊤ UZ le_top).hom.Flat := by
  have h1 : (eZ.toRingHom.comp (f.appLE ⊤ UZ le_top).hom) =
      (algebraMap ℤ BZ).comp ((Rat.ringOfIntegersEquiv.toRingHom).comp
        (Scheme.ΓSpecIso (.of (NumberField.RingOfIntegers ℚ))).hom.hom) := by
    ext r; exact eZ_base r
  have h2 : (algebraMap ℤ BZ).Flat := by
    rw [RingHom.flat_algebraMap_iff]; exact BZ_flat
  rw [← RingHom.Flat.comp_iff_of_bijective_left (g := eZ.toRingHom) eZ.bijective, h1]
  refine RingHom.Flat.comp (RingHom.Flat.of_bijective ?_) h2
  exact Rat.ringOfIntegersEquiv.bijective.comp
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (NumberField.RingOfIntegers ℚ))).hom)

theorem appLE_UX_flat : (f.appLE ⊤ UX le_top).hom.Flat := by
  have h1 : (eX.toRingHom.comp (f.appLE ⊤ UX le_top).hom) =
      (algebraMap ℤ BX).comp ((Rat.ringOfIntegersEquiv.toRingHom).comp
        (Scheme.ΓSpecIso (.of (NumberField.RingOfIntegers ℚ))).hom.hom) := by
    ext r; exact eX_base r
  have h2 : (algebraMap ℤ BX).Flat := by
    rw [RingHom.flat_algebraMap_iff]; exact BX_flat
  rw [← RingHom.Flat.comp_iff_of_bijective_left (g := eX.toRingHom) eX.bijective, h1]
  refine RingHom.Flat.comp (RingHom.Flat.of_bijective ?_) h2
  exact Rat.ringOfIntegersEquiv.bijective.comp
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (NumberField.RingOfIntegers ℚ))).hom)

/-- 两卡作为仿射开集族。 -/
def charts : Bool → 𝒳.affineOpens := fun b => if b then ⟨UZ, UZ_affine⟩ else ⟨UX, UX_affine⟩

theorem charts_iSup : ⨆ b, (charts b : 𝒳.Opens) = ⊤ := by
  rw [← cover]; apply le_antisymm
  · exact iSup_le fun b => by cases b <;> simp [charts]
  · exact sup_le (le_iSup_of_le true (by simp [charts])) (le_iSup_of_le false (by simp [charts]))

theorem f_flat : Flat f := by
  refine HasRingHomProperty.of_iSup_eq_top (P := @Flat) charts charts_iSup ?_
  intro b; cases b
  · exact appLE_UX_flat
  · exact appLE_UZ_flat


end B2Sch

section B2Red

open CategoryTheory AlgebraicGeometry Limits TensorProduct

/-- 推出环同构于张量积：推出顶点既约。 -/
theorem reduced_of_pushout {A B L P : CommRingCat.{0}} (K : Type) [Field K] {φ : A ⟶ B}
    {ψ : A ⟶ L} {inl : B ⟶ P} {inr : L ⟶ P} (h : IsPushout φ ψ inl inr)
    (eL : L ≅ CommRingCat.of K)
    (hred : ∀ [Algebra A B] [Algebra A K], IsReduced (B ⊗[A] K)) : IsReduced P := by
  letI : Algebra A B := φ.hom.toAlgebra
  letI : Algebra A K := (ψ ≫ eL.hom).hom.toAlgebra
  have hTen : IsPushout φ (ψ ≫ eL.hom)
      (CommRingCat.ofHom (S := B ⊗[A] K) Algebra.TensorProduct.includeLeftRingHom)
      (CommRingCat.ofHom (S := B ⊗[A] K) Algebra.TensorProduct.includeRight.toRingHom) :=
    CommRingCat.isPushout_tensorProduct A B K
  have h' : IsPushout φ (ψ ≫ eL.hom) inl (eL.inv ≫ inr) :=
    h.of_iso (Iso.refl _) (Iso.refl _) eL (Iso.refl _)
      (by rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id])
      (by rw [Iso.refl_hom, Category.id_comp])
      (by rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id])
      (by rw [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc])
  let φ' := h'.isoIsPushout _ _ hTen
  haveI := hred
  exact isReduced_of_injective φ'.hom.hom φ'.commRingCatIsoToRingEquiv.injective

/-- 每张仿射卡在任意域基变换后的原像既约。 -/
theorem piece_reduced (K : Type) [Field K] [Algebra (𝓞 ℚ) K] (U : 𝒳.Opens) (hU : IsAffineOpen U)
    {T : Type} [CommRing T] (e : Γ(𝒳, U) ≃+* T) [IsReduced (K ⊗[ℤ] T)] :
    IsReduced ((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 ℚ) K)))) ⁻¹ᵁ U :
      Scheme.{0}) := by
  set g := Spec.map (CommRingCat.ofHom (algebraMap (𝓞 ℚ) K))
  have H : IsPullback (pullback.fst f g) (pullback.snd f g) f g := IsPullback.of_hasPullback f g
  have hUY : (pullback.fst f g) ⁻¹ᵁ U =
      (pullback.fst f g) ⁻¹ᵁ U ⊓ (pullback.snd f g) ⁻¹ᵁ ⊤ := by simp
  have hST : (⊤ : (Spec (.of K)).Opens) ≤ g ⁻¹ᵁ ⊤ := le_top
  have hSX : U ≤ f ⁻¹ᵁ ⊤ := le_top
  have hS : IsAffineOpen (⊤ : (Spec (.of (𝓞 ℚ))).Opens) := isAffineOpen_top _
  have hT : IsAffineOpen (⊤ : (Spec (.of K)).Opens) := isAffineOpen_top _
  have hiso := isIso_pushoutSection_of_isAffineOpen H hST hSX hUY hS hT hU
  have hP := (isIso_pushoutSection_iff H hST hSX hUY).mp hiso
  have hAff : IsAffineOpen ((pullback.fst f g) ⁻¹ᵁ U) := by
    have : IsAffine _ := hS
    have : IsAffine _ := hT
    have : IsAffine _ := hU
    exact .of_isIso (Scheme.Hom.isPullback_resLE H hST hSX hUY).isoPullback.hom
  haveI : IsReduced Γ(pullback f g, (pullback.fst f g) ⁻¹ᵁ U) :=
    reduced_of_pushout K hP (Scheme.ΓSpecIso (.of K)) (reduced_tensor_of_int ΓbaseEquiv e)
  exact isReduced_of_isOpenImmersion hAff.isoSpec.hom

theorem f_geomReduced : GeometricallyReduced f := by
  rw [geometricallyReduced_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  let fst := pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 ℚ) K)))
  have hcov : TopologicalSpace.IsOpenCover (fun b : Bool => fst ⁻¹ᵁ (cond b UZ UX)) := by
    show ⨆ b, _ = ⊤
    rw [eq_top_iff]
    intro z _
    have hz : fst z ∈ UZ ⊔ UX := by rw [cover]; trivial
    rw [TopologicalSpace.Opens.mem_iSup]
    rcases hz with hz | hz
    · exact ⟨true, hz⟩
    · exact ⟨false, hz⟩
  have : ∀ b, IsReduced ((Scheme.openCoverOfIsOpenCover _ _ hcov).X b) := by
    intro b; cases b
    · haveI := tensor_BX_reduced K
      exact piece_reduced K UX UX_affine eX
    · haveI := tensor_BZ_reduced K
      exact piece_reduced K UZ UZ_affine eZ
  exact IsReduced.of_openCover _ (Scheme.openCoverOfIsOpenCover _ _ hcov)

end B2Red

end

end GS
