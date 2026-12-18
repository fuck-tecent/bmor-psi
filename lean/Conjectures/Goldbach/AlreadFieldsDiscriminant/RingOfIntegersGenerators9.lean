import Conjectures.Goldbach.AlreadFieldsDiscriminant.FiltrationHeights
import Conjectures.Goldbach.AlreadFieldsDiscriminant.RingOfIntegersGenerators
import Conjectures.Goldbach.AlreadFieldsDiscriminant.RingOfIntegersGenerators2

/-!
数域 abc 不等式，判别式项与次数项的分离。
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
移植至 4.36.0，沿用有理数证明中的公共结构，改写记号和实例，并补充中文说明。
原文件位于 Arithmetic/project-13/src 下，各节前的编号对应原路径。
-/

/- P.M39454 -/
/- 构造带有素数处作用的算术高斯几何。 -/
section
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF
section Tower
variable {K K' W : Type} [Field K] [Field K'] [Algebra K K'] [AddCommGroup W] [Module K' W]
  [Module K W]
  [IsScalarTower K K' W] {ι κ : Type}
/-- 逐点验证arAct恒等式。 -/
theorem arithActionEqAlgebraMap [Fintype ι] (t : Matrix κ ι K) (x : ι → W) :
    arAct W (t.map (algebraMap K K')) x = arAct W t x := by
  funext k
  simp only [arEqSum, Matrix.map_apply, algebraMap_smul]
/-- 用外延性验证B.map恒等式。 -/
theorem arithActionEqRestrictScalars [Fintype ι] (t : Matrix κ ι K) (B : Submodule K' (ι → W)) :
    (B.map (arAct W (t.map (algebraMap K K')))).restrictScalars K =
        (B.restrictScalars K).map (arAct W t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_map, arithActionEqAlgebraMap]
/-- 用外延性验证B.comap恒等式。 -/
theorem comapEqRestrictScalars_2 [Fintype ι] (t : Matrix κ ι K) (B : Submodule K' (κ → W)) :
    (B.comap (arAct W (t.map (algebraMap K K')))).restrictScalars K =
        (B.restrictScalars K).comap (arAct W t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, arithActionEqAlgebraMap]
/-- 用外延性验证B.comap恒等式。 -/
theorem comapEqRestrictScalars (f : κ → ι) (B : Submodule K' (κ → W)) :
    (B.comap (LinearMap.funLeft K' W f)).restrictScalars K =
      (B.restrictScalars K).comap (LinearMap.funLeft K W f) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap]
  exact Iff.rfl
end Tower
/-- 用外延性验证matZ恒等式。 -/
theorem algebraMapEq_161 {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type}
    (t : Matrix κ ι ℤ) :
    (matZ K t).map (algebraMap K K') = matZ K' t := by
  ext k i
  simp
section Restrict
variable (K : Type) {K' : Type} [Field K] [Field K'] [Algebra K K'] (M : FMS.{0} K')
/-- 给出Module的实例。 -/
local instance (priority := 10) compHomAlgebraMap : Module K M.W := Module.compHom M.W (algebraMap K K')
/-- 给出IsScalarTower的实例。 -/
local instance ofAlgebraMapSmul : IsScalarTower K K' M.W := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
/-- 由M.D构造submAux_465。 -/
def submAux_465 (ι : Type) : Set (Submodule K (ι → M.W)) := {A | ∃ B ∈ M.D ι, B.restrictScalars K = A}
/-- 化简后证明SmBotInfBotMem。 -/
theorem submAux_491 : SmBotInfBotMem K M.W (submAux_465 K M) where
  bot_mem ι _ := ⟨⊥, M.bot_mem ι, by simp⟩
  inf_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ⊓ B, M.inf_mem hA hB, Submodule.restrictScalars_inf K A B⟩
  sup_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ⊔ B, M.sup_mem hA hB, Submodule.restrictScalars_sup K A B⟩
  map_mem t := by
    rintro A ⟨B, hB, rfl⟩
    exact ⟨_, M.map_mem (t.map (algebraMap K K')) hB, arithActionEqRestrictScalars t B⟩
  aMemComap t := by
    rintro B ⟨C, hC, rfl⟩
    exact ⟨_, M.comap_mem (t.map (algebraMap K K')) hC, comapEqRestrictScalars_2 t C⟩
/-- 由SMS.srMap构造submSystem_22。 -/
def submSystem_22 : SMS.{0} K := SMS.srMap M.W (submAux_465 K M) (submAux_491 K M)
/-- 验证所需的B存在。 -/
theorem restrictScalarsEqA {ι : Type} {A : Submodule K (ι → M.W)} (h : A ∈ (submSystem_22 K M).D ι) :
    ∃ B ∈ M.D ι, B.restrictScalars K = A := h
/-- 组合各分量定义subSubmSystem_3。 -/
def subSubmSystem_3 (ι : Type) [Fintype ι] : M.Sub ι ≃o (submSystem_22 K M).Sub ι where
  toFun B := ⟨B.1.restrictScalars K, B.1, B.2, rfl⟩
  invFun A := ⟨(restrictScalarsEqA K M A.2).choose, (restrictScalarsEqA K M A.2).choose_spec.1⟩
  left_inv B := Subtype.ext <| Submodule.restrictScalars_injective K _ _
    (show ∃ C ∈ M.D ι, C.restrictScalars K =
        B.1.restrictScalars K from ⟨B.1, B.2, rfl⟩).choose_spec.2
  right_inv A := Subtype.ext (restrictScalarsEqA K M A.2).choose_spec.2
  map_rel_iff' := Iff.rfl
variable {K M} {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 用外延性验证subSubmSystem_3恒等式。 -/
theorem algebraMapEq_220 (t : Matrix κ ι K) (B : M.Sub ι) :
    subSubmSystem_3 K M κ (B.map (t.map (algebraMap K K'))) = (subSubmSystem_3 K M ι B).map t :=
  Subtype.ext (arithActionEqRestrictScalars t B.1)
/-- 用外延性验证subSubmSystem_3恒等式。 -/
theorem comapSubmEq_68 (t : Matrix κ ι K) (B : M.Sub κ) :
    subSubmSystem_3 K M ι (B.comap (t.map (algebraMap K K'))) = (subSubmSystem_3 K M κ B).comap t :=
  Subtype.ext (comapEqRestrictScalars_2 t B.1)
/-- 改写后证明subSubmSystem_3恒等式。 -/
theorem algebraMapEq_236 (t : Matrix κ ι K) (A : (submSystem_22 K M).Sub ι) :
    (subSubmSystem_3 K M κ).symm (A.map t) =
        ((subSubmSystem_3 K M ι).symm A).map (t.map (algebraMap K K')) := by
  rw [OrderIso.symm_apply_eq, algebraMapEq_220, OrderIso.apply_symm_apply]
/-- 改写后证明subSubmSystem_3恒等式。 -/
theorem comapSubmEq_76 (t : Matrix κ ι K) (A : (submSystem_22 K M).Sub κ) :
    (subSubmSystem_3 K M ι).symm (A.comap t) =
        ((subSubmSystem_3 K M κ).symm A).comap (t.map (algebraMap K K')) := by
  rw [OrderIso.symm_apply_eq, comapSubmEq_68, OrderIso.apply_symm_apply]
/-- 用外延性验证subSubmSystem_3恒等式。 -/
theorem directSumSubmsEq_13 (B : M.Sub ι) (C : M.Sub κ) :
    subSubmSystem_3 K M (ι ⊕ κ) (B.directSum C) = (subSubmSystem_3 K M ι B).directSum (subSubmSystem_3 K M κ C) :=
  Subtype.ext <| by
    show (APF.directSum B.1 C.1).restrictScalars K =
        APF.directSum (B.1.restrictScalars K) (C.1.restrictScalars K)
    simp only [APF.directSum, Submodule.restrictScalars_inf, comapEqRestrictScalars]
/-- 用外延性验证subSubmSystem_3恒等式。 -/
theorem submSystemEq_39 {J : Type} [Fintype J] (B : J → M.Sub ι) :
    subSubmSystem_3 K M (ι × J) (SMS.Sub.pi B) = SMS.Sub.pi fun j => subSubmSystem_3 K M ι (B j) :=
  Subtype.ext <| by
    show (⨅ j, (B j).1.comap (LinearMap.funLeft K' M.W fun i => (i, j))).restrictScalars K =
      ⨅ j, ((B j).1.restrictScalars K).comap (LinearMap.funLeft K M.W fun i => (i, j))
    simp only [Submodule.restrictScalars_iInf, comapEqRestrictScalars]
variable (K M) in
/-- 由M.rel构造relAux_12。 -/
abbrev relAux_12 {ι : Type} [Fintype ι] (A B : (submSystem_22 K M).Sub ι) : ℝ≥0∞ :=
  M.rel ((subSubmSystem_3 K M ι).symm A) ((subSubmSystem_3 K M ι).symm B)
variable (K M) in
/-- 化简后证明SMSMap2。 -/
theorem submSystemRel_5 : SMSMap2 (submSystem_22 K M) (relAux_12 K M) where
  relEqZero h := M.rel_eq_zero_of_le ((subSubmSystem_3 K M _).symm.monotone h)
  hRelE A B := by simp only [relAux_12, map_inf, M.rel_inf]
  rel_add h h' := M.rel_add ((subSubmSystem_3 K M _).symm.monotone h)
      ((subSubmSystem_3 K M _).symm.monotone h')
  rel_map t A B := by
    simp only [relAux_12, map_sup, algebraMapEq_236, comapSubmEq_76]
    exact M.rel_map _ _ _
variable (K M) in
/-- 化简后证明StrictMap2。 -/
theorem submSystemRel_3 : StrictMap2 (MSys.srMap (submSystem_22 K M) (relAux_12 K M)
    (submSystemRel_5 K M)) where
  strict h := (subSubmSystem_3 K M _).symm.le_iff_le.1 (M.strict h)
  complete :=
    ⟨fun A hA h => by
      obtain ⟨B, le, lim⟩ := M.complete.up (fun n => (subSubmSystem_3 K M _).symm (A n))
        ((subSubmSystem_3 K M _).symm.monotone.comp hA) h
      exact ⟨subSubmSystem_3 K M _ B, fun n => by simpa [relAux_12] using le n, by
          simpa [relAux_12] using lim⟩,
    fun A hA h => by
      obtain ⟨B, le, lim⟩ := M.complete.down (fun n => (subSubmSystem_3 K M _).symm (A n))
        ((subSubmSystem_3 K M _).symm.monotone.comp_antitone hA) h
      exact ⟨subSubmSystem_3 K M _ B, fun n => by simpa [relAux_12] using le n, by
          simpa [relAux_12] using lim⟩⟩
  fin := by simpa [relAux_12] using M.fin
variable (K M) in
/-- 由FMS.srMap构造submSystemRel_2。 -/
def submSystemRel_2 : FMS.{0} K :=
  FMS.srMap (MSys.srMap (submSystem_22 K M) (relAux_12 K M) (submSystemRel_5 K M))
      (submSystemRel_3 K M)
variable (K M) in
/-- 取subAux_143为subSubmSystem_3 K M ι。 -/
def subAux_143 (ι : Type) [Fintype ι] : M.Sub ι ≃o (submSystemRel_2 K M).Sub ι := subSubmSystem_3 K M ι
/-- 验证subAux_143恒等式。 -/
theorem algebraMapEq_288 (t : Matrix κ ι K) (B : M.Sub ι) :
    subAux_143 K M κ (B.map (t.map (algebraMap K K'))) = (subAux_143 K M ι B).map t :=
  algebraMapEq_220 t B
/-- 由comapSubmEq_68推出subAux_143恒等式。 -/
theorem comapSubmEq_56 (t : Matrix κ ι K) (B : M.Sub κ) :
    subAux_143 K M ι (B.comap (t.map (algebraMap K K'))) = (subAux_143 K M κ B).comap t :=
  comapSubmEq_68 t B
/-- 验证subAux_143恒等式。 -/
theorem algebraMapEq_223 (t : Matrix κ ι K) (A : (submSystemRel_2 K M).Sub ι) :
    (subAux_143 K M κ).symm (A.map t) =
        ((subAux_143 K M ι).symm A).map (t.map (algebraMap K K')) :=
  algebraMapEq_236 t A
/-- 由comapSubmEq_76推出subAux_143恒等式。 -/
theorem comapSubmEq_77 (t : Matrix κ ι K) (A : (submSystemRel_2 K M).Sub κ) :
    (subAux_143 K M ι).symm (A.comap t) =
        ((subAux_143 K M κ).symm A).comap (t.map (algebraMap K K')) :=
  comapSubmEq_76 t A
/-- 验证subAux_143恒等式。 -/
theorem directSumSubmsEq_15 (B : M.Sub ι) (C : M.Sub κ) :
    subAux_143 K M (ι ⊕ κ) (B.directSum C) = (subAux_143 K M ι B).directSum (subAux_143 K M κ C) :=
  directSumSubmsEq_13 B C
/-- 由submSystemEq_39推出subAux_143恒等式。 -/
theorem submSystemEq_49 {J : Type} [Fintype J] (B : J → M.Sub ι) :
    subAux_143 K M (ι × J) (SMS.Sub.pi B) = SMS.Sub.pi fun j => subAux_143 K M ι (B j) :=
  submSystemEq_39 B
/-- 改写后证明秩恒等式。 -/
theorem relToReal_3 (A : (submSystemRel_2 K M).Sub ι) :
    FMS.rank (M := submSystemRel_2 K M) A = FMS.rank ((subAux_143 K M ι).symm A) := by
  show (M.rel ((subSubmSystem_3 K M ι).symm A) ((subSubmSystem_3 K M ι).symm ⊥)).toReal = _
  rw [map_bot]
  rfl
/-- 改写后证明秩恒等式。 -/
theorem orderIsoSymmApplyApply (B : M.Sub ι) : FMS.rank (M := submSystemRel_2 K M) (subAux_143 K M ι B) =
    FMS.rank B := by
  rw [relToReal_3, OrderIso.symm_apply_apply]
/-- 改写后证明上确界恒等式。 -/
theorem submSystemEq_46 {ρ : Type} [Fintype ρ] (v : Matrix ρ κ K) (U : κ → M.Sub Unit) :
    (⨆ i, SMS.Sub.colImage (fun r => v r i) (subAux_143 K M Unit (U i)) : (submSystemRel_2 K M).Sub ρ) =
      subAux_143 K M ρ (⨆ i, SMS.Sub.colImage (fun r => v.map (algebraMap K K') r i) (U i)) := by
  rw [FMS.sms2 (M := submSystemRel_2 K M) v fun i => subAux_143 K M Unit (U i),
    FMS.sms2 (M := M) (v.map (algebraMap K K')) U, ← submSystemEq_49, ← algebraMapEq_288]
  rfl
/-- 由app构造appToFun_2。 -/
def appToFun_2 {G : Type} [Group G] (a : FMS.AppD G M) : FMS.AppD G (submSystemRel_2 K M) where
  hom g :=
    { app ι _ :=
        { toFun A := subAux_143 K M ι ((a.hom g).app ι ((subAux_143 K M ι).symm A))
          map_sup' A B := by simp only [map_sup]
          map_inf' A B := by simp only [map_inf]
          map_top' := by simp only [map_top]
          map_bot' := by simp only [map_bot] }
      app_map t A := by
        show subAux_143 K M _ ((a.hom g).app _ ((subAux_143 K M _).symm (A.map t))) =
          (subAux_143 K M _ ((a.hom g).app _ ((subAux_143 K M _).symm A))).map t
        rw [algebraMapEq_223, (a.hom g).app_map, algebraMapEq_288]
      app_comap t A := by
        show subAux_143 K M _ ((a.hom g).app _ ((subAux_143 K M _).symm (A.comap t))) =
          (subAux_143 K M _ ((a.hom g).app _ ((subAux_143 K M _).symm A))).comap t
        rw [comapSubmEq_77, (a.hom g).app_comap, comapSubmEq_56] }
  one ι _ A := by
    show subAux_143 K M ι ((a.hom 1).app ι ((subAux_143 K M ι).symm A)) = A
    rw [a.one, OrderIso.apply_symm_apply]
  mul g h ι _ A := by
    show subAux_143 K M ι ((a.hom (g * h)).app ι ((subAux_143 K M ι).symm A)) =
      subAux_143 K M ι ((a.hom g).app ι ((subAux_143 K M ι).symm
        (subAux_143 K M ι ((a.hom h).app ι ((subAux_143 K M ι).symm A)))))
    rw [a.mul, OrderIso.symm_apply_apply]
  logAbs g ι _ A := by
    show FMS.rank (M := submSystemRel_2 K M)
        (subAux_143 K M ι ((a.hom g).app ι ((subAux_143 K M ι).symm A))) = _
    rw [orderIsoSymmApplyApply, a.logAbs, relToReal_3]
end Restrict
section Reduction
variable (K : Type) {K' : Type} [Field K] [Field K'] [Algebra K K'] {A : GsGeo ℚ} {T : CSys}
  {b : ClPure A.M T}
/-- 改写后证明r.res.SubTopPair。 -/
theorem resMonotone (r : NumRk A b K') :
    r.res.SubTopPair (submSystemRel_2 K r.res.M)
        ⟨subAux_143 K r.res.M Unit, (subAux_143 K r.res.M Unit).monotone⟩
      (appToFun_2 (⟨r.res.act, r.res.rank_act⟩ : FMS.AppD (renamingGroup MAI) r.res.M)) where
  logAbs := orderIsoSymmApplyApply
  top := (subAux_143 K r.res.M Unit).map_top
  act g S := by
    show subAux_143 K _ Unit ((r.res.act.hom g).app Unit
        ((subAux_143 K _ Unit).symm (subAux_143 K _ Unit S))) = _
    rw [OrderIso.symm_apply_apply]
    rfl
  pair _ _ _ _ a a' := by
    show FMS.rank (subAux_143 K _ Unit _ ⊓ subAux_143 K _ Unit _) = FMS.rank _
    rw [← map_inf, orderIsoSymmApplyApply]
  power c _ _ _ _ v x a hx := by
    show FMS.rank (M := submSystemRel_2 K r.res.M)
        (⨆ i, SMS.Sub.colImage (fun k => v k i) (subAux_143 K _ Unit _)) =
      FMS.rank (M := submSystemRel_2 K r.res.M)
          (⨆ i, SMS.Sub.colImage (fun k => v k i) (subAux_143 K _ Unit _))
    rw [submSystemEq_46, submSystemEq_46, orderIsoSymmApplyApply, orderIsoSymmApplyApply]
    exact r.res.power c (v.map (algebraMap K K')) x a hx
/-- 逐点定义resResMonotone。 -/
def resResMonotone (r : NumRk A b K') : NumRk A b K where
  res := (resMonotone K r).cardE
  red {ι} _ := ⟨fun S => subAux_143 K r.res.M ι (r.red S), fun _ _ h =>
      (subAux_143 K r.res.M ι).monotone (r.red.monotone h)⟩
  finrankBoundPolynomialIdentity S := (orderIsoSymmApplyApply _).trans (r.finrankBoundPolynomialIdentity S)
  polynomialIdentityMemResidueField x a hx := congrArg (subAux_143 K r.res.M Unit) (r.polynomialIdentityMemResidueField x a hx)
  polynomialIdentityEqFinrankBound g ι _ S := by
    show subAux_143 K _ ι (r.red _) = subAux_143 K _ ι ((r.res.act.hom g).app ι
      ((subAux_143 K _ ι).symm (subAux_143 K _ ι (r.red S))))
    rw [OrderIso.symm_apply_apply, r.polynomialIdentityEqFinrankBound]
  poly3 S S' := by
    show subAux_143 K _ _ (r.red (S.directSum S')) =
        (subAux_143 K _ _ (r.red S)).directSum (subAux_143 K _ _ (r.red S'))
    rw [r.poly3, directSumSubmsEq_15]
  polyIdBd t S := by
    obtain ⟨le, rel⟩ := r.polyIdBd t S
    have e : (subAux_143 K r.res.M _ (r.red S)).map (matZ K t) =
        subAux_143 K r.res.M _ ((r.red S).map (matZ K' t)) := by
      rw [← algebraMapEq_288, algebraMapEq_161]
    refine ⟨?_, ?_⟩
    · show (subAux_143 K r.res.M _ (r.red S)).map (matZ K t) ≤
          subAux_143 K r.res.M _ (r.red _)
      rw [e]
      exact (subAux_143 K r.res.M _).monotone le
    · show (submSystemRel_2 K r.res.M).rel (subAux_143 K r.res.M _ (r.red _))
        ((subAux_143 K r.res.M _ (r.red S)).map (matZ K t)) ≤ _
      rw [e]
      show r.res.M.rel ((subAux_143 K r.res.M _).symm (subAux_143 K r.res.M _ _))
        ((subAux_143 K r.res.M _).symm (subAux_143 K r.res.M _ _)) ≤ _
      rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
      exact rel
end Reduction
/-- 由A.res构造resRed_3。 -/
def resRed_3 (A : AGG) (P : Nat.Primes) : NumRk A.toGsGeo (A.grpPrimes2 P) (AlgClosZMod P) where
  res := A.res P
  red := A.red P
  finrankBoundPolynomialIdentity := A.rank_red P
  polynomialIdentityMemResidueField := A.red_step_F P
  polynomialIdentityEqFinrankBound := A.red_act P
  poly3 := A.red_directSum P
  polyIdBd := A.map_red_le_and_rel_le P
end Arithmetic.AllDegreesForm
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF
/-- 用外延性验证leftMulMatrix恒等式。 -/
theorem leftMulMatrixEq_3 {K F n : Type} [Field K] [Field F] [Algebra K F] [Fintype n]
    [DecidableEq n]
    (b : Module.Basis n K F) (φ : F ≃ₐ[K] F) (x : F) :
    Algebra.leftMulMatrix (b.map φ.toLinearEquiv) (φ x) = Algebra.leftMulMatrix b x := by
  ext i j
  simp [Algebra.leftMulMatrix_eq_repr_mul, ← map_mul]
variable {K K' : Type} [Field K] [Field K'] [Algebra K K']
/-- 组合各分量定义baseChangeHomCore。 -/
def baseChangeHomCore {M : FMS.{0} K} {N : FMS.{0} K'} (B : FMS.BaseChange M N) (ι : Type)
    [Fintype ι] :
    M.Sub ι →o N.Sub ι :=
  ⟨B.app ι, OrderHomClass.mono _⟩
/-- 化简后证明N.rel恒等式。 -/
theorem relEq_63 {M : FMS.{0} K} {N : FMS.{0} K'} (B : FMS.BaseChange M N) {ι : Type}
    [Fintype ι]
    (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [FMS.relEqReal2, RLat.rel, FMS.subCardEq, ← InfHomClass.map_inf, B.hSubGt]
variable [Algebra.IsAlgebraic K K']
/-- 由B.hSubGt推出A.SubTopPair。 -/
theorem val51 (A : GsGeo K) {N : FMS.{0} K'} (B : FMS.BaseChange A.M N)
    {b : FMS.AppD (renamingGroup MAI) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.SubTopPair N (baseChangeHomCore B Unit) b where
  logAbs := B.hSubGt Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.hSubGt Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (PathP.listSum (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id
/-- 用外延性验证基数恒等式。 -/
theorem appCard [Fintype K] {M : FMS.{0} K} {N : FMS.{0} K'}
    (B : FMS.BaseChange M N)
    {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K') (S : M.Sub ι) :
    FMS.rank (M := N) ((B.app ι S).map (t.map fun x => x ^ Fintype.card K)) =
        FMS.rank (M := N) ((B.app ι S).map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := BasisProd.algEqZero2 t (⊥ : IntermediateField K K')
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic K F
  let b := Module.finBasis K F
  have hs : (s.map F.val).map (fun x => x ^ Fintype.card K) = (s.map φ).map F.val := by
    ext k i
    simp [φ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  rw [hs]
  refine mul_left_cancel₀ (BasisProd.cardPos b).ne' ?_
  rw [B.reg F (b.map φ.toLinearEquiv) (s.map φ) S, B.reg F b s S]
  congr 2
  ext k i
  simp only [Matrix.of_apply, Matrix.map_apply]
  rw [leftMulMatrixEq_3]
/-- 改写后证明所需的r'存在。 -/
theorem existsMatrixSub_2 [Fintype K] {A : GsGeo ℚ} {T : CSys} {b : ClPure A.M T}
    (r : NumRk A b K) :
    ∃ r' : NumRk A b K', ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K')
        (S : A.M.Sub ι),
      FMS.rank (M := r'.res.M) ((r'.red S).map (t.map fun x => x ^ Fintype.card K)) =
        FMS.rank (M := r'.res.M) ((r'.red S).map t) := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.exBaseChange (K' := K')
  obtain ⟨a, ha⟩ := B.subEqApp ⟨r.res.act, r.res.rank_act⟩
  refine ⟨{ res := (val51 r.res B fun g => ha g Unit).cardE
            red := (baseChangeHomCore B _).comp r.red
            finrankBoundPolynomialIdentity := fun S => (B.hSubGt _ _).trans (r.finrankBoundPolynomialIdentity S)
            polynomialIdentityMemResidueField := fun x c hx => congrArg (B.app Unit) (r.polynomialIdentityMemResidueField x c hx)
            polynomialIdentityEqFinrankBound := fun g ι _ S => (congrArg (B.app ι) (r.polynomialIdentityEqFinrankBound g ι S)).trans (ha g ι _).symm
            poly3 := fun S S' => (congrArg (B.app _) (r.poly3 S S')).trans (B.app9 _ _)
            polyIdBd := fun t S => ?_ }, fun t S => appCard B t (r.red S)⟩
  obtain ⟨le, rel⟩ := r.polyIdBd t S
  have e := B.kroneckerMapApplyOneApplyEq (matZ K t) (r.red S)
  rw [algebraMapEq_161] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((relEq_63 B _ _).trans_le rel)⟩
end Arithmetic.AllDegreesForm
end
end
end

/- P.M02773 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial
/-- 要求属于给定集合。 -/
private def SuccH {R : Type} [CommRing R] (m : Ideal R) (d : ℕ) (x y : R) : Prop :=
  y ∈ m ^ d ∧ x - y ∈ m ^ (d + 1)
/-- 由整数约束推出SuccH。 -/
private theorem SuccH.mul {R : Type} [CommRing R] {m : Ideal R} {d e : ℕ} {x y x' y' : R}
    (h : SuccH m d x y) (h' : SuccH m e x' y') : SuccH m (d + e) (x * x') (y * y') := by
  refine ⟨by rw [pow_add]; exact Ideal.mul_mem_mul h.1 h'.1, ?_⟩
  have hx : x ∈ m ^ d := by
    have := Ideal.add_mem _ h.1 (Ideal.pow_le_pow_right (Nat.le_succ d) h.2)
    rwa [add_sub_cancel] at this
  have e1 : x * x' - y * y' = x * (x' - y') + (x - y) * y' := by ring
  rw [e1]
  refine Ideal.add_mem _ ?_ ?_
  · have := Ideal.mul_mem_mul hx h'.2
    rwa [← pow_add, show d + (e + 1) = d + e + 1 by omega] at this
  · have := Ideal.mul_mem_mul h.2 h'.1
    rwa [← pow_add, show d + 1 + e = d + e + 1 by omega] at this
/-- 化简后证明SuccH。 -/
private theorem SuccH.ackMem {R : Type} [CommRing R] (m : Ideal R) : SuccH m 0 (1 : R) 1 :=
  ⟨by simp, by simp⟩
/-- 用归纳法证明SuccH。 -/
private theorem SuccH.pow {R : Type} [CommRing R] {m : Ideal R} {d : ℕ} {x y : R}
    (h : SuccH m d x y) (k : ℕ) : SuccH m (d * k) (x ^ k) (y ^ k) := by
  induction k with
  | zero => simpa using SuccH.ackMem m
  | succ k ih => rw [Nat.mul_succ, pow_succ, pow_succ]; exact ih.mul h
/-- 用归纳法证明SuccH。 -/
private theorem SuccH.inlMemInr {R ι : Type} [CommRing R] {m : Ideal R} (u : Finset ι) (d : ι → ℕ)
    (x y : ι → R) (h : ∀ i ∈ u, SuccH m (d i) (x i) (y i)) :
    SuccH m (∑ i ∈ u, d i) (∏ i ∈ u, x i) (∏ i ∈ u, y i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using SuccH.ackMem m
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a u)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 用反证法证明Finsupp.single恒等式。 -/
private theorem xEqFinsupp {r : ℕ} (x : Fin r →₀ ℕ) (hx : x.degree < 2) :
    x = 0 ∨ ∃ k, x = Finsupp.single k 1 := by
  by_cases h0 : x = 0
  · exact Or.inl h0
  right
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 h0
  refine ⟨k, ?_⟩
  have hkx : x k ≤ x.degree := Finsupp.le_degree k x
  have hk1Aux : x k = 1 := by simp at hk; omega
  ext j
  by_cases hj : j = k
  · subst hj; simp [hk1Aux]
  · rw [Finsupp.single_apply, ite_eq_right_iff.2 (fun h => absurd h.symm hj)]
    by_contra hNeA
    have : x j + x k ≤ x.degree := by
      rw [Finsupp.degree_eq_sum]
      have := Finset.add_le_sum (f := fun i => x i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j) (Finset.mem_univ k) hj
      exact this
    omega
/-- 改写后证明系数恒等式。 -/
private theorem coeffEq_117 {r : ℕ} {R : Type} [CommRing R] (k : Fin r)
    (p q : MvPolynomial (Fin r) R) :
    (p * q).coeff (Finsupp.single k 1) =
      p.coeff 0 * q.coeff (Finsupp.single k 1) + p.coeff (Finsupp.single k 1) * q.coeff 0 := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ]
/-- 用归纳法证明求值恒等式。 -/
private theorem mvP7 {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (k : A →+* B) (v : ι → A)
    (P : MvPolynomial ι ℤ) : k (aeval v P) = aeval (k ∘ v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]
section Expansion
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F)
/-- 逐点定义mvPolyAux_461。 -/
private def mvPolyAux_461 : MvPolynomial (Fin r) ℤ →+* MvPolynomial (Fin r) F :=
  (aeval fun i => C ((s i : 𝓞 F) : F) + X i : MvPolynomial (Fin r) ℤ →ₐ[ℤ] _).toRingHom
/-- 逐点定义mvPolyAux_480。 -/
private def mvPolyAux_480 : MvPolynomial (Fin r) ℤ →+* F :=
  (aeval fun i => ((s i : 𝓞 F) : F) : MvPolynomial (Fin r) ℤ →ₐ[ℤ] F).toRingHom
/-- 以求和定义mvPolyAux_485。 -/
private def mvPolyAux_485 (g : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) F :=
  ∑ k, C ((mvPolyAux_461 s g).coeff (Finsupp.single k 1)) * X k
omit [NumberField F] in
/-- 改写后证明mvPolyAux_461恒等式。 -/
private theorem mvPolyEqAlgebraMap_14 (P : MvPolynomial (Fin r) ℤ) :
    mvPolyAux_461 s P = map (algebraMap (𝓞 F) F) (mvPolyAux_25 s P) := by
  rw [mvPolyAux_25, mvP7 (map (algebraMap (𝓞 F) F)) (fun i => C (s i) + X i) P]
  simp [mvPolyAux_461, Function.comp_def]
omit [NumberField F] in
/-- 改写后证明系数恒等式。 -/
private theorem mvPolyEq_237 (P : MvPolynomial (Fin r) ℤ) :
    (mvPolyAux_461 s P).coeff 0 = mvPolyAux_480 s P := by
  rw [← constantCoeff_eq]
  simp only [mvPolyAux_461, mvPolyAux_480, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [show (constantCoeff : MvPolynomial (Fin r) F →+* F)
      (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) P)
    = _ from mvP7 _ _ P]
  simp [Function.comp_def]
/-- 改写后证明属于evalEqZero_4。 -/
private theorem mvPolyIff_15 (P : MvPolynomial (Fin r) ℤ) :
    P ∈ evalEqZero_4 s ↔ mvPolyAux_480 s P = 0 := by
  rw [evalEqZero_4, RingHom.mem_ker]
  simp only [mvPolyAux_480, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [show (aeval fun i => ((s i : 𝓞 F) : F)) P = algebraMap (𝓞 F) F (aeval s P) from
    (mvP7 (algebraMap (𝓞 F) F) s P).symm]
  exact ⟨fun h => by rw [h, map_zero], fun h => IsFractionRing.injective (𝓞 F) F (by simpa using h)⟩
omit [NumberField F] in
/-- 改写后证明属于idealOfVars。 -/
private theorem mvPolyMemIdealOfVars {a : ℕ} {P : MvPolynomial (Fin r) ℤ}
    (hP : DegreeCoeffCond a (mvPolyAux_25 s P) 0) : mvPolyAux_461 s P ∈ idealOfVars (Fin r) F ^ a := by
  rw [mem_pow_idealOfVars_iff']
  intro x hx
  rw [mvPolyEqAlgebraMap_14, coeff_map, hP x hx]
  simp
/-- 改写后证明属于idealOfVars。 -/
private theorem mvPolyMemIdealOfVars_2 {k : ℕ} {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ evalEqZero_4 s ^ k) :
    mvPolyAux_461 s P ∈ idealOfVars (Fin r) F ^ k := by
  have hle : Ideal.map (mvPolyAux_461 s) (evalEqZero_4 s) ≤ idealOfVars (Fin r) F := by
    rw [Ideal.map_le_iff_le_comap]
    intro Q hQ
    rw [Ideal.mem_comap, ← pow_one (idealOfVars (Fin r) F), mem_pow_idealOfVars_iff']
    intro x hx
    have hx0 : x = 0 := by simpa [Finsupp.degree_eq_zero_iff] using Nat.lt_one_iff.1 hx
    rw [hx0, mvPolyEq_237, ← mvPolyIff_15]
    exact hQ
  have := Ideal.mem_map_of_mem (mvPolyAux_461 s) hP
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono hle k this
/-- 改写后证明SuccH。 -/
private theorem idealOfVarsMvPoly {g : MvPolynomial (Fin r) ℤ} (hg : g ∈ evalEqZero_4 s) :
    SuccH (idealOfVars (Fin r) F) 1 (mvPolyAux_461 s g) (mvPolyAux_485 s g) := by
  classical
  constructor
  · rw [pow_one]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · rw [mem_pow_idealOfVars_iff']
    intro x hx
    rcases xEqFinsupp x hx with rfl | ⟨k, rfl⟩
    · rw [coeff_sub, mvPolyEq_237, (mvPolyIff_15 s g).1 hg]
      simp [mvPolyAux_485, coeff_C_mul, coeff_X]
    · simp [mvPolyAux_485, coeff_C_mul, coeff_X, Finsupp.single_left_inj]
omit [NumberField F] in
/-- 改写后证明SuccH。 -/
private theorem idealOfVarsMvPoly_2 (c : MvPolynomial (Fin r) ℤ) :
    SuccH (idealOfVars (Fin r) F) 0 (mvPolyAux_461 s c) (C (mvPolyAux_480 s c)) := by
  refine ⟨by simp, ?_⟩
  rw [zero_add, mem_pow_idealOfVars_iff']
  intro x hx
  have hx0 : x = 0 := by simpa [Finsupp.degree_eq_zero_iff] using Nat.lt_one_iff.1 hx
  rw [hx0, coeff_sub, mvPolyEq_237, coeff_zero_C, sub_self]
/-- 分情形证明所需的σ存在。 -/
private theorem idealOfVarsEq {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, DegreeCoeffCond 2 (mvPolyAux_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ evalEqZero_4 s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ evalEqZero_4 s)
    (htf : ∀ P ∈ evalEqZero_4 s, t * P ∈ Ideal.span (Set.range f)) :
    ∃ σ : MvPolynomial (Fin r) F →ₐ[F] MvPolynomial (Fin r) F,
      (∀ i, σ (X i) ∈ idealOfVars (Fin r) F) ∧ ∀ j, σ (mvPolyAux_485 s (f j)) = X j := by
  classical
  set c : F := mvPolyAux_480 s t * ((δ : 𝓞 F) : F) with submAux_696
  have hc : c ≠ 0 := mul_ne_zero (fun h => ht ((mvPolyIff_15 s t).2 h)) (by simpa using hδ)
  have mulLeAdd : ∀ i, ∃ g : Fin r → MvPolynomial (Fin r) ℤ, ∀ k,
      ∑ j, mvPolyAux_480 s (g j) * (mvPolyAux_461 s (f j)).coeff (Finsupp.single k 1) =
        if i = k then c else 0 := by
    intro i
    obtain ⟨P, hP⟩ := hdiff i
    have hcoeff : ∀ μ : Fin r →₀ ℕ, μ.degree < 2 →
        (mvPolyAux_461 s P).coeff μ = (C ((δ : 𝓞 F) : F) * X i : MvPolynomial (Fin r) F).coeff μ := by
      intro μ hμ
      rw [mvPolyEqAlgebraMap_14, coeff_map, hP μ hμ, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X]
      split_ifs <;> simp
    have qParam5 : P ∈ evalEqZero_4 s := by
      rw [mvPolyIff_15, ← mvPolyEq_237, hcoeff 0 (by simp)]
      simp [coeff_C_mul, coeff_X]
    obtain ⟨g, hg⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (htf P qParam5)
    refine ⟨g, fun k => ?_⟩
    have h1 := congrArg (fun Q => (mvPolyAux_461 s Q).coeff (Finsupp.single k 1)) hg
    simp only [map_sum, map_mul, coeff_sum, coeffEq_117, mvPolyEq_237,
      (mvPolyIff_15 s _).1 (hf _), (mvPolyIff_15 s P).1 qParam5, mul_zero, add_zero] at h1
    rw [h1, hcoeff _ (by simp), coeff_C_mul, coeff_X]
    by_cases hik : i = k
    · subst hik; simp [submAux_696, mul_comm]
    · have hNeA : Finsupp.single i 1 ≠ Finsupp.single k 1 :=
        fun h => hik (Finsupp.single_left_inj one_ne_zero |>.1 h)
      simp [hik, hNeA]
  choose g hg using mulLeAdd
  let B : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun j k => (mvPolyAux_461 s (f j)).coeff (Finsupp.single k 1)
  let H : Matrix (Fin r) (Fin r) F := Matrix.of fun i j => c⁻¹ * mvPolyAux_480 s (g i j)
  have independentAux_2 : H * B = 1 := by
    ext i k
    simp only [Matrix.mul_apply, H, B, Matrix.of_apply, mul_assoc, ← Finset.mul_sum, hg,
      Matrix.one_apply]
    split_ifs <;> simp [hc]
  have hCoeffBound : B * H = 1 := mul_eq_one_comm.1 independentAux_2
  refine ⟨aeval fun i => ∑ k, C (H i k) * X k, fun i => ?_, fun j => ?_⟩
  · rw [aeval_X]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · have hSumEq_32 : ∀ k, ∑ i, B j i * H i k = if j = k then 1 else 0 := fun k => by
      have := congrFun (congrFun hCoeffBound j) k
      rwa [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [mvPolyAux_485, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    calc ∑ i, C (B j i) * ∑ k, C (H i k) * X k = ∑ k, C (∑ i, B j i * H i k) * X k := by
          simp only [Finset.mul_sum, map_sum, Finset.sum_mul, map_mul, mul_assoc]
          rw [Finset.sum_comm]
      _ = X j := by simp [hSumEq_32]
/-- 分情形证明属于evalEqZero_4。 -/
private theorem aevalMemPow_2 {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, DegreeCoeffCond 2 (mvPolyAux_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ evalEqZero_4 s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ evalEqZero_4 s)
    (htf : ∀ P ∈ evalEqZero_4 s, t * P ∈ Ideal.span (Set.range f)) (n : ℕ)
    (W : MvPolynomial (Fin r) (MvPolynomial (Fin r) ℤ)) (hW : ∀ d, W.coeff d ≠ 0 → d.degree = n)
    (hWt : mvPolyAux_461 s (aeval f W) ∈ idealOfVars (Fin r) F ^ (n + 1)) :
    aeval f W ∈ evalEqZero_4 s ^ (n + 1) := by
  classical
  obtain ⟨σ, locAux_67, hMatrixZModEqAdd⟩ := idealOfVarsEq s hδ hdiff hf ht htf
  set V : MvPolynomial (Fin r) F := map (mvPolyAux_480 s) W with aevalAppend
  have valuationAlgebraMap_5 : mvPolyAux_461 s (aeval f W) - aeval (mvPolyAux_485 s ∘ f) V ∈
      idealOfVars (Fin r) F ^ (n + 1) := by
    have e1 : mvPolyAux_461 s (aeval f W) =
        ∑ d ∈ W.support, mvPolyAux_461 s (W.coeff d) * ∏ i, mvPolyAux_461 s (f i) ^ d i := by
      rw [aeval_def, eval₂_comp_left, eval₂_eq']
      simp
    have e2 : aeval (mvPolyAux_485 s ∘ f) V =
        ∑ d ∈ W.support, C (mvPolyAux_480 s (W.coeff d)) * ∏ i, mvPolyAux_485 s (f i) ^ d i := by
      rw [aevalAppend, aeval_def, eval₂_map, eval₂_eq']
      simp
    rw [e1, e2, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun d hd => ?_
    have hdegAux := hW d (mem_support_iff.1 hd)
    have h := (idealOfVarsMvPoly_2 s (W.coeff d)).mul (SuccH.inlMemInr Finset.univ d
      (fun i => mvPolyAux_461 s (f i) ^ d i) (fun i => mvPolyAux_485 s (f i) ^ d i)
      fun i _ => by simpa using (idealOfVarsMvPoly s (hf i)).pow (d i))
    rw [zero_add, ← Finsupp.degree_eq_sum, hdegAux] at h
    exact h.2
  have hV : aeval (mvPolyAux_485 s ∘ f) V ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have := Ideal.sub_mem _ hWt valuationAlgebraMap_5
    rwa [sub_sub_cancel] at this
  have hTEq : σ (aeval (mvPolyAux_485 s ∘ f) V) = V := by
    rw [← AlgHom.comp_apply, comp_aeval]
    simp only [Function.comp_apply, hMatrixZModEqAdd]
    exact aeval_X_left_apply V
  have hPowEqOne_2 : Ideal.map σ (idealOfVars (Fin r) F) ≤ idealOfVars (Fin r) F := by
    rw [Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact locAux_67 i
  have hMonotoneEqMono : V ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have := Ideal.mem_map_of_mem σ hV
    rw [Ideal.map_pow, hTEq] at this
    exact Ideal.pow_right_mono hPowEqOne_2 _ this
  have hcoeff : ∀ d, W.coeff d ∈ evalEqZero_4 s := by
    intro d
    by_cases h0 : W.coeff d = 0
    · rw [h0]; exact Ideal.zero_mem _
    rw [mvPolyIff_15]
    have := (mem_pow_idealOfVars_iff' _ _).1 hMonotoneEqMono d (by rw [hW d h0]; omega)
    rwa [aevalAppend, coeff_map] at this
  rw [aeval_def, eval₂_eq']
  refine Ideal.sum_mem _ fun d hd => ?_
  rw [pow_succ', Algebra.algebraMap_self, RingHom.id_apply]
  refine Ideal.mul_mem_mul (hcoeff d) ?_
  rw [← hW d (mem_support_iff.1 hd), Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hf i) _
/-- 用反证法证明属于evalEqZero_4。 -/
private theorem powMembership_29 {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, DegreeCoeffCond 2 (mvPolyAux_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ evalEqZero_4 s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ evalEqZero_4 s)
    (htf : ∀ P ∈ evalEqZero_4 s, t * P ∈ Ideal.span (Set.range f)) (n : ℕ)
    {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ evalEqZero_4 s ^ n)
    (hEvalGtElim : mvPolyAux_461 s P ∈ idealOfVars (Fin r) F ^ (n + 1)) :
    t ^ n * P ∈ evalEqZero_4 s ^ (n + 1) := by
  classical
  let ψ : MvPolynomial (Fin r) (MvPolynomial (Fin r) ℤ) →ₐ[MvPolynomial (Fin r) ℤ]
    MvPolynomial (Fin r) ℤ := aeval f
  have hK : Ideal.map ψ (idealOfVars (Fin r) (MvPolynomial (Fin r) ℤ)) =
      Ideal.span (Set.range f) := by
    rw [idealOfVars, Ideal.map_span, ← Set.range_comp]
    congr 2
    funext i
    simp [ψ]
  have hKI : Ideal.span (Set.range f) ≤ evalEqZero_4 s := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hf i
  have subIff_4 : t ^ n * P ∈ Ideal.span (Set.range f) ^ n := by
    have h1 : Ideal.span {t} * evalEqZero_4 s ≤ Ideal.span (Set.range f) :=
      Ideal.span_singleton_mul_le_iff.2 htf
    have h2 : t ^ n * P ∈ Ideal.span {t} ^ n * evalEqZero_4 s ^ n :=
      Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) n) hP
    rw [← mul_pow] at h2
    exact Ideal.pow_right_mono h1 n h2
  rw [← hK, ← Ideal.map_pow] at subIff_4
  have hsurj : Function.Surjective ψ := fun a => ⟨C a, by simp [ψ]⟩
  obtain ⟨W, hW, hWP⟩ := (Ideal.mem_map_iff_of_surjective ψ hsurj).1 subIff_4
  set W' := homogeneousComponent n W with homogeneousComponentAux
  have hrestA : W - W' ∈ idealOfVars (Fin r) (MvPolynomial (Fin r) ℤ) ^ (n + 1) := by
    rw [mem_pow_idealOfVars_iff']
    intro x hx
    rw [coeff_sub, homogeneousComponentAux, coeff_homogeneousComponent]
    split_ifs with h
    · exact sub_self _
    · rw [(mem_pow_idealOfVars_iff' _ _).1 hW x (by omega), sub_zero]
  have hPowEqBy_315 : ψ (W - W') ∈ evalEqZero_4 s ^ (n + 1) := by
    have := Ideal.mem_map_of_mem ψ hrestA
    rw [Ideal.map_pow, hK] at this
    exact Ideal.pow_right_mono hKI _ this
  have hNatDegreeEqPoly_2 : ∀ d, W'.coeff d ≠ 0 → d.degree = n := by
    intro d hd
    rw [homogeneousComponentAux, coeff_homogeneousComponent] at hd
    by_contra h
    exact hd (by simp [h])
  have hsplit : ψ W = ψ W' + ψ (W - W') := by rw [← map_add, add_sub_cancel]
  have hDifferentiableAtEq_6 : mvPolyAux_461 s (ψ W') ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have e : ψ W' = t ^ n * P - ψ (W - W') := by rw [← hWP, hsplit, add_sub_cancel_right]
    rw [e, map_sub, map_mul]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hEvalGtElim) (mvPolyMemIdealOfVars_2 s hPowEqBy_315)
  rw [← hWP, hsplit]
  exact Ideal.add_mem _ (aevalMemPow_2 s hδ hdiff hf ht htf n W' hNatDegreeEqPoly_2 hDifferentiableAtEq_6) hPowEqBy_315
end Expansion
/-- 用归纳法证明该结论。 -/
theorem hsurjHdiff : ArithAllDegreesFormCond_27 := by
  intro monicAux_37 F _ _ r a s δ hδ hsurj hdiff P hP
  induction a generalizing P with
  | zero => simp
  | succ n ih =>
    have hSumMemRange : P ∈ evalEqZero_4 s ^ n := ih P fun μ hμ => hP μ (by omega)
    have hEvalGtElim := mvPolyMemIdealOfVars s hP
    by_contra hnot
    have hJA : (evalEqZero_4 s ^ (n + 1)).colon {P} ≠ ⊤ := by
      intro h
      have h1 : (1 : MvPolynomial (Fin r) ℤ) ∈ (evalEqZero_4 s ^ (n + 1)).colon {P} :=
        h ▸ Submodule.mem_top
      rw [Submodule.mem_colon_singleton, one_smul] at h1
      exact hnot h1
    obtain ⟨M, hM, argumentAux_8⟩ := Ideal.exists_le_maximal _ hJA
    by_cases hIM : evalEqZero_4 s ≤ M
    · obtain ⟨f, hf, t, htMCore, htf⟩ := monicAux_37 F r s M hsurj hM hIM
      have hmem := powMembership_29 s hδ hdiff hf (fun h => htMCore (hIM h)) htf n hSumMemRange hEvalGtElim
      have : t ^ n ∈ M := argumentAux_8 (Submodule.mem_colon_singleton.2 (by rwa [smul_eq_mul]))
      exact htMCore (hM.isPrime.mem_of_pow_mem n this)
    · obtain ⟨u, hu, huM⟩ := Set.not_subset.1 hIM
      have : u ^ (n + 1) ∈ (evalEqZero_4 s ^ (n + 1)).colon {P} :=
        Submodule.mem_colon_singleton.2
          (by rw [smul_eq_mul]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hu _))
      exact huM (hM.isPrime.mem_of_pow_mem _ (argumentAux_8 this))
end Arithmetic.AllDegreesForm
end
end

/- P.M66383 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial
variable {F : Type} [Field F] {r : ℕ}
/-- 以求和定义finsuppSingle_29。 -/
private def finsuppSingle_29 (J : Finset (Fin r)) : Fin r →₀ ℕ := ∑ i ∈ J, Finsupp.single i 1
/-- 由monomial构造mvPolyAux_646。 -/
private def mvPolyAux_646 (J : Finset (Fin r)) : MvPolynomial (Fin r) ℤ := monomial (finsuppSingle_29 J) 1
/-- 由linearCombination构造mvPolyAux_618。 -/
private def mvPolyAux_618 : (Finset (Fin r) → ℤ) →ₗ[ℤ] MvPolynomial (Fin r) ℤ :=
  Fintype.linearCombination ℤ mvPolyAux_646
/-- 化简后证明finsuppSingle_29恒等式。 -/
private theorem finsuppSingleEq_4 (J : Finset (Fin r)) (i : Fin r) :
    finsuppSingle_29 J i = if i ∈ J then 1 else 0 := by
  simp [finsuppSingle_29, Finsupp.finsetSum_apply, Finsupp.single_apply]
/-- 分情形证明Function.Injective。 -/
private theorem injectiveFinsuppSingle : Function.Injective (finsuppSingle_29 (r := r)) := by
  intro J J' h
  ext i
  have := congrArg (· i) h
  simp only [finsuppSingleEq_4] at this
  by_cases hi : i ∈ J <;> by_cases hi' : i ∈ J' <;> simp_all
/-- 化简后证明finsuppSingle_29恒等式。 -/
private theorem finsuppSingleEqCard (J : Finset (Fin r)) : (finsuppSingle_29 J).degree = J.card := by
  simp [finsuppSingle_29, map_sum, Finsupp.degree_single]
/-- 化简后证明mvPolyAux_646恒等式。 -/
private theorem mvPolyEq_308 (i : Fin r) : mvPolyAux_646 {i} = X i := by
  simp [mvPolyAux_646, finsuppSingle_29, X]
/-- 改写后证明求值恒等式。 -/
private theorem aevalEqProd_4 (s : Fin r → 𝓞 F) (J : Finset (Fin r)) :
    aeval s (mvPolyAux_646 J) = ∏ i ∈ J, s i := by
  rw [mvPolyAux_646, finsuppSingle_29, monomial_sum_one, map_prod]
  simp [aeval_monomial]
/-- 化简后证明求值恒等式。 -/
private theorem aevalEqSum_9 (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    aeval s (mvPolyAux_618 c) = ∑ J, c J • ∏ i ∈ J, s i := by
  simp [mvPolyAux_618, Fintype.linearCombination_apply, map_sum, aevalEqProd_4]
/-- 化简后证明valueAux恒等式。 -/
private theorem intgEqExp (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    valueAux s c = ∑ J, c J • ∏ i ∈ J, s i := by
  simp [valueAux, phaseAux, zsmul_eq_mul]
/-- 改写后证明系数恒等式。 -/
private theorem monomialEqZero (c : Finset (Fin r) → ℤ) (J : Finset (Fin r)) :
    (mvPolyAux_618 c).coeff (finsuppSingle_29 J) = c J := by
  rw [mvPolyAux_618, Fintype.linearCombination_apply, coeff_sum]
  simp only [mvPolyAux_646, coeff_smul, coeff_monomial, smul_eq_mul, injectiveFinsuppSingle.eq_iff,
    mul_ite, mul_one, mul_zero]
  simp
/-- 改写后证明系数为零。 -/
private theorem mvPolyEqZero_40 (c : Finset (Fin r) → ℤ) (μ : Fin r →₀ ℕ)
    (hμ : ∀ J, finsuppSingle_29 J ≠ μ) : (mvPolyAux_618 c).coeff μ = 0 := by
  rw [mvPolyAux_618, Fintype.linearCombination_apply, coeff_sum]
  refine Finset.sum_eq_zero fun J _ => ?_
  simp only [mvPolyAux_646, coeff_smul, coeff_monomial, smul_eq_mul, hμ J, ↓reduceIte, mul_zero]
/-- 分情形证明指数的上界。 -/
private theorem mvPolyCoeff_10 {ℓ B : ℝ} {c : Finset (Fin r) → ℤ} (hc : ExpCard ℓ c B)
    (hB : 0 ≤ B) (μ : Fin r →₀ ℕ) :
    |(((mvPolyAux_618 c).coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B := by
  by_cases h : ∃ J, finsuppSingle_29 J = μ
  · obtain ⟨J, rfl⟩ := h
    rw [monomialEqZero, finsuppSingleEqCard]
    exact hc J
  · push Not at h
    simp [mvPolyEqZero_40 c μ h, hB]
/-- 以乘积定义fieldEqRange。 -/
private def fieldEqRange (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (p : Finset (Fin r) × Finset (Fin r)) : MvPolynomial (Fin r) ℤ :=
  mvPolyAux_646 p.1 * mvPolyAux_646 p.2 - mvPolyAux_618 (σ ((∏ i ∈ p.1, s i) * ∏ i ∈ p.2, s i))
/-- 改写后证明属于Ideal.span。 -/
private theorem idealMembership_13 (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (n : ℤ) (p : Finset (Fin r) × Finset (Fin r)) :
    n • fieldEqRange s σ p ∈ Ideal.span (Set.range (fieldEqRange s σ)) := by
  rw [zsmul_eq_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self p))
/-- 改写后证明属于evalEqZero_4。 -/
private theorem ringHomMemKerMem [NumberField F] (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (hσ : ∀ x, aeval s (mvPolyAux_618 (σ x)) = x) (p : Finset (Fin r) × Finset (Fin r)) :
    fieldEqRange s σ p ∈ evalEqZero_4 s := by
  rw [evalEqZero_4, RingHom.mem_ker]
  simp [fieldEqRange, hσ, aevalEqProd_4]
/-- 用归纳法证明所需的c存在。 -/
private theorem mvPolyMemIdeal_9 (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (P : MvPolynomial (Fin r) ℤ) :
    ∃ c, P - mvPolyAux_618 c ∈ Ideal.span (Set.range (fieldEqRange s σ)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Pi.single ∅ a, ?_⟩
    have : mvPolyAux_618 (r := r) (Pi.single ∅ a) = C a := by
      simp [mvPolyAux_618, Fintype.linearCombination_apply_single, mvPolyAux_646, finsuppSingle_29,
        smul_eq_C_mul]
    rw [this, sub_self]
    exact zero_mem _
  | add P Q hP hQ =>
    obtain ⟨c, hc⟩ := hP
    obtain ⟨c', hc'⟩ := hQ
    refine ⟨c + c', ?_⟩
    rw [map_add]
    convert add_mem hc hc' using 1
    ring
  | mul_X P i hP =>
    obtain ⟨c, hc⟩ := hP
    refine ⟨σ (∑ J, c J • ((∏ k ∈ J, s k) * ∏ k ∈ ({i} : Finset (Fin r)), s k)), ?_⟩
    have key : mvPolyAux_618 c * X i -
        mvPolyAux_618 (σ (∑ J, c J • ((∏ k ∈ J, s k) * ∏ k ∈ ({i} : Finset (Fin r)), s k))) =
        ∑ J, c J • fieldEqRange s σ (J, {i}) := by
      simp only [fieldEqRange, smul_sub, Finset.sum_sub_distrib, map_sum, map_zsmul,
        ← mvPolyEq_308, mvPolyAux_618, Fintype.linearCombination_apply, Finset.sum_mul,
        smul_mul_assoc]
    have : P * X i - mvPolyAux_618 (σ (∑ J, c J • ((∏ k ∈ J, s k) *
        ∏ k ∈ ({i} : Finset (Fin r)), s k))) =
        (P - mvPolyAux_618 c) * X i + ∑ J, c J • fieldEqRange s σ (J, {i}) := by
      rw [← key]; ring
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ hc)
      (Ideal.sum_mem _ fun J _ => idealMembership_13 s σ _ _)
/-- 改写后证明属于Ideal.span。 -/
private theorem mvPolyMemIdeal_3 (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (c : Finset (Fin r) → ℤ) (hc : aeval s (mvPolyAux_618 c) = 0) :
    mvPolyAux_618 c ∈ Ideal.span (Set.range (fieldEqRange s σ)) := by
  have key : mvPolyAux_618 c = ∑ J, c J • fieldEqRange s σ (∅, J) := by
    have h0 : σ (∑ J, c J • ∏ i ∈ J, s i) = 0 := by
      rw [← aevalEqSum_9, hc, map_zero]
    have h1 : ∑ J, c J • mvPolyAux_618 (σ (∏ i ∈ J, s i)) =
        mvPolyAux_618 (σ (∑ J, c J • ∏ i ∈ J, s i)) := by
      simp only [map_sum, map_zsmul]
    have h2 : mvPolyAux_646 (r := r) ∅ = 1 := by simp [mvPolyAux_646, finsuppSingle_29]
    simp only [fieldEqRange, smul_sub, Finset.sum_sub_distrib, Finset.prod_empty, one_mul]
    rw [h1, h0, map_zero, sub_zero]
    simp only [h2, one_mul, mvPolyAux_618, Fintype.linearCombination_apply]
  rw [key]
  exact Ideal.sum_mem _ fun J _ => idealMembership_13 s σ _ _
/-- 改写后证明Ideal.span恒等式。 -/
private theorem idealEq_39 [NumberField F] (s : Fin r → 𝓞 F)
    (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (hσ : ∀ x, aeval s (mvPolyAux_618 (σ x)) = x) :
    Ideal.span (Set.range (fieldEqRange s σ)) = evalEqZero_4 s := by
  refine le_antisymm (Ideal.span_le.2 ?_) fun P hP => ?_
  · rintro _ ⟨p, rfl⟩
    exact ringHomMemKerMem s σ hσ p
  · obtain ⟨c, hc⟩ := mvPolyMemIdeal_9 s σ P
    have hrel : ∀ Q ∈ Ideal.span (Set.range (fieldEqRange s σ)), aeval s Q = 0 := fun Q hQ => by
      have := Ideal.span_le.2 (by rintro _ ⟨p, rfl⟩; exact ringHomMemKerMem s σ hσ p) hQ
      rwa [evalEqZero_4, RingHom.mem_ker] at this
    have hP' : aeval s P = 0 := by rwa [evalEqZero_4, RingHom.mem_ker] at hP
    have hmcCore : aeval s (mvPolyAux_618 c) = 0 := by
      have := hrel _ hc
      rw [map_sub, hP', zero_sub, neg_eq_zero] at this
      exact this
    have := add_mem hc (mvPolyMemIdeal_3 s σ c hmcCore)
    rwa [sub_add_cancel] at this
/-- 分情形证明DegreeOfCoeffCond。 -/
private theorem mvPolyExp {ℓ B : ℝ} (hℓ : 0 ≤ ℓ) (hB : 0 ≤ B) (J J' : Finset (Fin r))
    {c : Finset (Fin r) → ℤ} (hc : ExpCard ℓ c B) :
    DegreeOfCoeffCond ℓ 2 (mvPolyAux_646 J * mvPolyAux_646 J' - mvPolyAux_618 c) (Real.exp (2 * ℓ * r) + B) := by
  have hprodA : mvPolyAux_646 J * mvPolyAux_646 J' = monomial (finsuppSingle_29 J + finsuppSingle_29 J') 1 := by
    simp [mvPolyAux_646]
  refine ⟨fun i => ?_, fun μ => ?_⟩
  · rw [degreeOf_le_iff]
    intro μ hμ
    rw [MvPolynomial.mem_support_iff, coeff_sub, hprodA, coeff_monomial] at hμ
    by_cases h : finsuppSingle_29 J + finsuppSingle_29 J' = μ
    · subst h
      simp only [Finsupp.add_apply, finsuppSingleEq_4]
      split_ifs <;> omega
    · simp only [h, ↓reduceIte, zero_sub, neg_ne_zero] at hμ
      by_cases h' : ∃ K, finsuppSingle_29 K = μ
      · obtain ⟨K, rfl⟩ := h'
        rw [finsuppSingleEq_4]
        split_ifs <;> omega
      · push Not at h'
        exact absurd (mvPolyEqZero_40 c μ h') hμ
  · have hcard : ∀ K : Finset (Fin r), (K.card : ℝ) ≤ r := fun K => by
      exact_mod_cast K.card_le_univ.trans_eq (Fintype.card_fin r)
    have h1 : |(((monomial (finsuppSingle_29 J + finsuppSingle_29 J') (1 : ℤ)).coeff μ : ℤ) : ℝ)| *
        Real.exp (ℓ * μ.degree) ≤ Real.exp (2 * ℓ * r) := by
      rw [coeff_monomial]
      split_ifs with h
      · subst h
        rw [map_add, finsuppSingleEqCard, finsuppSingleEqCard]
        simp only [Int.cast_one, abs_one, one_mul, Real.exp_le_exp]
        push_cast
        nlinarith [hcard J, hcard J']
      · simp [Real.exp_pos, le_of_lt]
    rw [coeff_sub, hprodA, Int.cast_sub]
    calc _ ≤ (|(((monomial (finsuppSingle_29 J + finsuppSingle_29 J') (1 : ℤ)).coeff μ : ℤ) : ℝ)| +
          |(((mvPolyAux_618 c).coeff μ : ℤ) : ℝ)|) * Real.exp (ℓ * μ.degree) := by
          gcongr
          exact abs_sub _ _
      _ = _ := add_mul _ _ _
      _ ≤ _ := add_le_add h1 (mvPolyCoeff_10 hc hB μ)
/-- 借助单调性证明ExpCard。 -/
private theorem sumApply {ℓ A B : ℝ} {d : ℕ} (a : Fin d → ℤ) (L : Fin d → Finset (Fin r) → ℤ)
    (ha : ∀ i, |(a i : ℝ)| ≤ A) (hL : ∀ i, ExpCard ℓ (L i) B) (hA : 0 ≤ A) :
    ExpCard ℓ (∑ i, a i • L i) (d * (A * B)) := by
  intro J
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  calc _ ≤ (∑ i, |(a i : ℝ)| * |(L i J : ℝ)|) * Real.exp (ℓ * J.card) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul])
    _ = ∑ i, |(a i : ℝ)| * (|(L i J : ℝ)| * Real.exp (ℓ * J.card)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ _i : Fin d, A * B :=
        Finset.sum_le_sum fun i _ => mul_le_mul (ha i) (hL i J) (by positivity) hA
    _ = _ := by simp
/-- 用归纳法证明共轭绝对值的上界。 -/
private theorem houseLeExp_5 [NumberField F] {ℓ : ℝ} (s : Fin r → 𝓞 F)
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ)
    (J : Finset (Fin r)) : house (((∏ i ∈ J, s i : 𝓞 F)) : F) ≤ Real.exp (ℓ * J.card) := by
  induction J using Finset.induction_on with
  | empty => simpa using (house_intCast (K := F) 1).le
  | insert a J ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    push_cast
    calc _ ≤ house ((s a : 𝓞 F) : F) * house (((∏ i ∈ J, s i : 𝓞 F)) : F) := by
          push_cast
          exact house_mul_le _ _
      _ ≤ Real.exp ℓ * Real.exp (ℓ * J.card) :=
          mul_le_mul (hs a) ih (house_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf
/-- 改写后证明logRootDiscriminant非负。 -/
private theorem valueNonneg_48 [NumberField F] : 0 ≤ logRootDiscriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)
/-- 由多项式不等式推出幂的上界。 -/
private theorem sqrtBound_3 {d S R E H X : ℝ} (hd : 1 ≤ d) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (hE : 6 * d ^ 2 * R ^ 2 * S ≤ E) (hH : H ≤ E ^ 2) (hClosedBallMembership : 0 ≤ X) (hX : X ≤ E ^ 2) :
    H + d * (S * X) * (8 * d ^ 2 * (S * R) + E ^ 2) ≤ E ^ 8 := by
  have hd2Core : d ≤ d ^ 2 := by nlinarith
  have hR2Core : R ≤ R ^ 2 := by nlinarith
  have hdSCore : 0 ≤ d * S := by positivity
  have hM : 1 ≤ d ^ 2 * R ^ 2 * S := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith)) hS
  have hModularFormEqBy : 6 ≤ E := by nlinarith
  have h1 : d * S ≤ E / 6 := by
    have : d * S ≤ d ^ 2 * R ^ 2 * S := by
      have : d ≤ d ^ 2 * R ^ 2 := by nlinarith
      nlinarith
    linarith
  have h2 : 8 * d ^ 2 * (S * R) ≤ 2 * E := by
    have : d ^ 2 * S * R ≤ d ^ 2 * R ^ 2 * S := by
      have : 0 ≤ d ^ 2 * S := by positivity
      nlinarith
    nlinarith
  have h3 : d * (S * X) * (8 * d ^ 2 * (S * R) + E ^ 2) ≤ E / 6 * E ^ 2 * (2 * E + E ^ 2) := by
    rw [← mul_assoc]
    gcongr
  have hE1 : 1 ≤ E := by linarith
  have memComplSingletonIff_5 : E ^ 2 ≤ E ^ 5 := pow_le_pow_right₀ hE1 (by norm_num)
  have hPowEqPowLePowRight_2 : E ^ 4 ≤ E ^ 5 := pow_le_pow_right₀ hE1 (by norm_num)
  have hPowEqPowLePowRight_12 : 2 * E ^ 5 ≤ E ^ 8 := by
    have : (2 : ℝ) ≤ E ^ 3 := by nlinarith
    calc 2 * E ^ 5 ≤ E ^ 3 * E ^ 5 := by gcongr
      _ = E ^ 8 := by ring
  nlinarith
/-- 逐点验证该结论。 -/
theorem liftFinsuppAux_2 : ArithAllDegreesFormCond_25 := by
  intro _ lift F _ _ r s ℓ Λ hP
  obtain ⟨ω, hω⟩ := finrankFinrankPos_4 F
  choose L basisAux_18 primeFactorsAux_7 using fun i => lift F r s ℓ Λ hP (ω i)
  let σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ) := Finsupp.linearCombination ℤ L ∘ₗ ω.repr.toLinearMap
  have hσ : ∀ x, aeval s (mvPolyAux_618 (σ x)) = x := by
    intro x
    have h1 : ∀ i, aeval s (mvPolyAux_618 (L i)) = ω i := fun i => by
      rw [aevalEqSum_9, ← intgEqExp, basisAux_18]
    calc aeval s (mvPolyAux_618 (σ x)) = ((aeval s).toLinearMap ∘ₗ mvPolyAux_618)
          (Finsupp.linearCombination ℤ L (ω.repr x)) := rfl
      _ = Finsupp.linearCombination ℤ (((aeval s).toLinearMap ∘ₗ mvPolyAux_618) ∘ L) (ω.repr x) :=
          Finsupp.apply_linearCombination _ _ _ _
      _ = Finsupp.linearCombination ℤ ω (ω.repr x) := by
          congr 2
          funext i
          exact h1 i
      _ = x := ω.linearCombination_repr x
  have hcard : Fintype.card (Finset (Fin r) × Finset (Fin r)) = 4 ^ r := by
    simp [Fintype.card_prod, Fintype.card_finset, ← mul_pow]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨fieldEqRange s σ ∘ e.symm, ?_, fun j => ?_⟩
  · rw [e.symm.surjective.range_comp]
    exact idealEq_39 s σ hσ
  obtain ⟨hℓ, hMulBound_27, hsize⟩ := hP.size
  set d : ℝ := (finrank ℚ F : ℝ)
  set S := expLog F
  set R := Real.exp (logRootDiscriminant F)
  set E := Real.exp Λ
  have hd : 1 ≤ d := Nat.one_le_cast.2 Module.finrank_pos
  have hS : 1 ≤ S := Real.one_le_exp (by positivity)
  have hR : 1 ≤ R := Real.one_le_exp valueNonneg_48
  have hE2Core : Real.exp (2 * Λ) = E ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hPowEq_16 : Real.exp (8 * Λ) = E ^ 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hE : 6 * d ^ 2 * R ^ 2 * S ≤ E := by
    have h3 : Real.exp (logAux_4 F) = 6 * d ^ 2 * R ^ 2 := by
      rw [logAux_4, Real.exp_add, Real.exp_log (by unfold finrankExp; positivity),
        finrankExp]
      ring
    have := Real.exp_le_exp.2 hsize
    rw [Real.exp_add, Real.exp_add, h3, Real.exp_log (by positivity)] at this
    have hr : 1 ≤ Real.exp (r : ℝ) := Real.one_le_exp (by positivity)
    have : 0 ≤ 6 * d ^ 2 * R ^ 2 * S := by positivity
    nlinarith
  change DegreeOfCoeffCond ℓ 2 (fieldEqRange s σ (e.symm j)) _
  generalize e.symm j = p
  obtain ⟨J, J'⟩ := p
  set x : 𝓞 F := (∏ i ∈ J, s i) * ∏ i ∈ J', s i
  have hx : house ((x : 𝓞 F) : F) ≤ E ^ 2 := by
    have hcardCore : ∀ K : Finset (Fin r), ℓ * K.card ≤ Λ := fun K => by
      have : (K.card : ℝ) ≤ r := by exact_mod_cast K.card_le_univ.trans_eq (Fintype.card_fin r)
      nlinarith
    calc house ((x : 𝓞 F) : F) ≤ house (((∏ i ∈ J, s i : 𝓞 F)) : F) *
          house (((∏ i ∈ J', s i : 𝓞 F)) : F) := by
          simp only [x]
          push_cast
          exact house_mul_le _ _
      _ ≤ E * E := mul_le_mul ((houseLeExp_5 s hP.normLeHeight J).trans (Real.exp_le_exp.2 (hcardCore J)))
          ((houseLeExp_5 s hP.normLeHeight J').trans (Real.exp_le_exp.2 (hcardCore J')))
          (house_nonneg _) (Real.exp_pos _).le
      _ = E ^ 2 := by ring
  have hOneLeAlgebraMap : σ x = ∑ i, ω.repr x i • L i := by
    simp [σ, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  have hw : ExpCard ℓ (σ x) (d *
      ((S * house ((x : 𝓞 F) : F)) * (8 * d ^ 2 * (S * R) + E ^ 2))) := by
    rw [hOneLeAlgebraMap]
    refine sumApply _ _ (fun i => hω.hReprLeExpLog x i) (fun i K => (primeFactorsAux_7 i K).trans ?_)
      (mul_nonneg (by linarith) (house_nonneg _))
    rw [hE2Core]
    gcongr
    exact hω.normLeHeight i
  have hB0 : 0 ≤ 8 * d ^ 2 * (S * R) + E ^ 2 :=
    (add_nonneg) (mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))) (sq_nonneg _)
  have aevalEqEvalEval := mvPolyExp hℓ (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (mul_nonneg (by linarith) (house_nonneg _)) hB0)) J J' hw
  change DegreeOfCoeffCond ℓ 2 (mvPolyAux_646 J * mvPolyAux_646 J' - mvPolyAux_618 (σ x)) _
  refine ⟨aevalEqEvalEval.1, fun μ => (aevalEqEvalEval.2 μ).trans ?_⟩
  rw [hPowEq_16]
  have hH : Real.exp (2 * ℓ * r) ≤ E ^ 2 := by
    rw [← hE2Core, Real.exp_le_exp]
    linarith
  have := sqrtBound_3 hd hS hR hE hH (house_nonneg _) hx
  simpa [mul_assoc] using this
/-- 验证该结论。 -/
theorem liftFinsuppAux : ArithAllDegreesFormCond_25 := liftFinsuppAux_2
end Arithmetic.AllDegreesForm
end
end

/- P.M49471 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial
section ExpSr
variable {R : Type} [CommRing R] {r : ℕ}
/-- 用外延性验证Finsupp.single恒等式。 -/
private lemma finsuppEq_53 {μ : Fin r →₀ ℕ} (h : μ.degree < 2) :
    μ = 0 ∨ ∃ j, μ = Finsupp.single j 1 := by
  rcases eq_or_ne μ 0 with h0 | h0
  · exact Or.inl h0
  right
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 h0
  rw [Finsupp.degree_eq_sum] at h
  refine ⟨j, Finsupp.ext fun i => ?_⟩
  have hj1 : μ j ≤ ∑ k, μ k :=
    Finset.single_le_sum (f := fun k => μ k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  rcases eq_or_ne i j with rfl | hij
  · simp only [Finsupp.single_eq_same]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
    omega
  · have := Finset.add_le_sum (f := fun k => μ k) (s := Finset.univ) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i) (Finset.mem_univ j) hij
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
    rw [Finsupp.single_eq_of_ne hij]
    omega
/-- 由定义得DegreeCoeffCond。 -/
private lemma finsuppEq_88 {A B : MvPolynomial (Fin r) R} (h0 : A.coeff 0 = B.coeff 0)
    (h1 : ∀ j, A.coeff (Finsupp.single j 1) = B.coeff (Finsupp.single j 1)) : DegreeCoeffCond 2 A B := by
  intro μ hμ
  rcases finsuppEq_53 hμ with rfl | ⟨j, rfl⟩
  · exact h0
  · exact h1 j
/-- 化简后证明系数恒等式。 -/
private lemma DegreeCoeffCond.hahnEqPS {A B : MvPolynomial (Fin r) R} (h : DegreeCoeffCond 2 A B) :
    A.coeff 0 = B.coeff 0 :=
  h 0 (by simp)
/-- 化简后证明系数恒等式。 -/
private lemma DegreeCoeffCond.coeffEq_118 {A B : MvPolynomial (Fin r) R} (h : DegreeCoeffCond 2 A B) (j : Fin r) :
    A.coeff (Finsupp.single j 1) = B.coeff (Finsupp.single j 1) :=
  h _ (by simp [Finsupp.degree_single])
/-- 改写后证明系数恒等式。 -/
private lemma mvPolyCoeff_7 (i j : Fin r) :
    (X i : MvPolynomial (Fin r) R).coeff (Finsupp.single j 1) = (Pi.single i 1 : Fin r → R) j := by
  rw [coeff_X]
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h, Finsupp.single_left_inj one_ne_zero, Ne.symm h]
end ExpSr
section Taylor
variable {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)
/-- 用归纳法证明系数恒等式。 -/
private lemma coeffEqAeval_4 (P : MvPolynomial (Fin r) ℤ) :
    (mvPolyAux_25 s P).coeff 0 = aeval s P := by
  change constantCoeff (mvPolyAux_25 s P) = _
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvPolyAux_25]
  | add p q hp hq => simp only [mvPolyAux_25, map_add] at *; rw [hp, hq]
  | mul_X p i hp => simp only [mvPolyAux_25, map_mul, aeval_X] at *; rw [hp]; simp
/-- 用归纳法证明pderiv恒等式。 -/
private lemma pderivEq_19 (j : Fin r) (P : MvPolynomial (Fin r) ℤ) :
    pderiv j (mvPolyAux_25 s P) = mvPolyAux_25 s (pderiv j P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvPolyAux_25]
  | add p q hp hq => simp only [mvPolyAux_25, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [mvPolyAux_25, map_mul, aeval_X, Derivation.leibniz, map_add, smul_eq_mul] at *
    rw [hp]
    rcases eq_or_ne j i with rfl | h
    · simp [pderiv_X]
    · simp [pderiv_X, Ne.symm h]
/-- 改写后证明系数恒等式。 -/
private lemma coeffEqAeval_7 (j : Fin r) (P : MvPolynomial (Fin r) ℤ) :
    (mvPolyAux_25 s P).coeff (Finsupp.single j 1) = aeval s (pderiv j P) := by
  have h := coeff_pderiv (i := j) (mvPolyAux_25 s P) 0
  rw [pderivEq_19, coeffEqAeval_4] at h
  simpa using h.symm
/-- 化简后证明Function.Surjective。 -/
private lemma surjectiveGtMvPoly (hs : Function.Surjective (valueAux s)) :
    Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F) := by
  intro x
  obtain ⟨c, rfl⟩ := hs x
  refine ⟨∑ J, C (c J) * ∏ i ∈ J, X i, ?_⟩
  simp [valueAux, phaseAux]
/-- 逐点定义evalLeUniv。 -/
private def evalLeUniv (P : MvPolynomial (Fin r) ℤ) : Fin r → 𝓞 F := fun j => aeval s (pderiv j P)
/-- 由定义得evalLeUniv恒等式。 -/
private lemma aevalEq_286 (P : MvPolynomial (Fin r) ℤ) (j : Fin r) :
    evalLeUniv s P j = aeval s (pderiv j P) := rfl
/-- 用外延性验证和式恒等式。 -/
private lemma addEq_285 (P Q : MvPolynomial (Fin r) ℤ) : evalLeUniv s (P + Q) = evalLeUniv s P + evalLeUniv s Q := by
  ext j; simp [evalLeUniv]
/-- 用外延性验证差恒等式。 -/
private lemma subEq_100 (P Q : MvPolynomial (Fin r) ℤ) : evalLeUniv s (P - Q) = evalLeUniv s P - evalLeUniv s Q := by
  ext j; simp [evalLeUniv]
/-- 用外延性验证乘积恒等式。 -/
private lemma mulEqAeval_5 (P Q : MvPolynomial (Fin r) ℤ) :
    evalLeUniv s (P * Q) = aeval s P • evalLeUniv s Q + aeval s Q • evalLeUniv s P := by
  ext j; simp [evalLeUniv, Derivation.leibniz]
/-- 用外延性验证幂恒等式。 -/
private lemma powEqAeval_7 (P : MvPolynomial (Fin r) ℤ) (n : ℕ) :
    evalLeUniv s (P ^ n) = ((n : 𝓞 F) * aeval s P ^ (n - 1)) • evalLeUniv s P := by
  ext j; simp [evalLeUniv]; ring
/-- 用外延性验证evalLeUniv恒等式。 -/
private lemma singleEq_67 (i : Fin r) : evalLeUniv s (X i) = Pi.single i 1 := by
  classical
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp [evalLeUniv, pderiv_X]
  · simp [evalLeUniv, pderiv_X, h, Ne.symm h]
/-- 用外延性验证差恒等式。 -/
private lemma subEqSingle (i : Fin r) (v : ℤ) : evalLeUniv s (X i - C v) = Pi.single i 1 := by
  rw [subEq_100, ← singleEq_67 s i]
  ext j; simp [evalLeUniv]
/-- 由Submodule.span构造submAux_202。 -/
private def submAux_202 : Submodule (𝓞 F) (Fin r → 𝓞 F) :=
  Submodule.span (𝓞 F) {g | ∃ P, aeval s P = 0 ∧ evalLeUniv s P = g}
/-- 用归纳法证明所需的P存在。 -/
private lemma aevalEq_299
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F))
    {g : Fin r → 𝓞 F} (hg : g ∈ submAux_202 s) : ∃ P, aeval s P = 0 ∧ evalLeUniv s P = g := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, by simp, by ext; simp [evalLeUniv]⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, by simp [hP, hQ], addEq_285 s P Q⟩
  | smul a x _ hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hs a
    exact ⟨Q * P, by simp [hP], by rw [mulEqAeval_5, hP, zero_smul, add_zero]⟩
end Taylor
section Modules
variable {A : Type} [CommRing A]
/-- 用外延性验证和式恒等式。 -/
private lemma wEqCoeff {r : ℕ} (x : Fin r → A) : x = ∑ i, x i • Pi.single i 1 := by
  classical
  ext j
  simp [Finset.sum_apply, Pi.single_apply]
/-- 改写后证明大小关系。 -/
private lemma topLeL {r : ℕ} {L : Submodule A (Fin r → A)} (h : ∀ i, Pi.single i 1 ∈ L) :
    ⊤ ≤ L := by
  intro x _
  rw [wEqCoeff x]
  exact L.sum_mem fun i _ => L.smul_mem _ (h i)
/-- 逐步推得并的上界。 -/
private lemma topBound_15 {M : Type} [AddCommGroup M] [Module A M] {K : Submodule A M}
    {I J : Ideal A} (hI : ⊤ ≤ K ⊔ I • ⊤) (hJA : ⊤ ≤ K ⊔ J • ⊤) : ⊤ ≤ K ⊔ (I * J) • ⊤ :=
  calc ⊤ ≤ K ⊔ I • ⊤ := hI
    _ ≤ K ⊔ I • (K ⊔ J • ⊤) := sup_le_sup_left (Submodule.smul_mono le_rfl hJA) _
    _ = K ⊔ (I • K ⊔ (I * J) • ⊤) := by rw [Submodule.smul_sup, Submodule.mul_smul]
    _ ≤ K ⊔ (I * J) • ⊤ :=
      sup_le le_sup_left (sup_le (Submodule.smul_le_right.trans le_sup_left) le_sup_right)
end Modules
section Local
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明并的上界。 -/
private lemma pLeIdeal {P : Ideal (𝓞 F)} [hSubringGtMvPoly : P.IsMaximal] (hP : P ≠ ⊥) {θ : 𝓞 F}
    (hPMembership_2 : θ ∈ P) (hIsNonarchimedeanBound : θ ∉ P ^ 2) : P ≤ Ideal.span {θ} ⊔ P ^ 2 := by
  have hprime : Prime P := Ideal.prime_of_isPrime hP hSubringGtMvPoly.isPrime
  have hdvd : Ideal.span {θ} ⊔ P ^ 2 ∣ P ^ 2 := Ideal.dvd_iff_le.2 le_sup_right
  obtain ⟨i, hi, hassoc⟩ := (dvd_prime_pow hprime 2).1 hdvd
  rw [associated_iff_eq] at hassoc
  have hmem : θ ∈ Ideal.span {θ} ⊔ P ^ 2 := Ideal.mem_sup_left (Ideal.mem_span_singleton_self θ)
  interval_cases i
  · exfalso
    have hle : Ideal.span {θ} ⊔ P ^ 2 ≤ P :=
      sup_le ((Ideal.span_singleton_le_iff_mem _).2 hPMembership_2) (Ideal.pow_le_self two_ne_zero)
    rw [hassoc, pow_zero, Ideal.one_eq_top, top_le_iff] at hle
    exact hSubringGtMvPoly.ne_top hle
  · rw [hassoc, pow_one]
  · rw [hassoc] at hmem
    exact absurd hmem hIsNonarchimedeanBound
variable {r : ℕ} (s : Fin r → 𝓞 F)
/-- 改写后证明并的上界。 -/
private lemma singleSubm_3
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F)) {i₁ : Fin r} {θ : 𝓞 F}
    {v : ℤ} (hθ : s i₁ = θ + v) {P : Ideal (𝓞 F)} [hSubringGtMvPoly : P.IsMaximal] (hP : P ≠ ⊥) (hPMembership_2 : θ ∈ P)
    (hIsNonarchimedeanBound : θ ∉ P ^ 2) :
    ⊤ ≤ ((𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ submAux_202 s) ⊔ P • ⊤ := by
  set K' := ((𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ submAux_202 s) ⊔ P • ⊤ with hK'
  have hsmulA : ∀ a ∈ P, ∀ g : Fin r → 𝓞 F, a • g ∈ K' := fun a ha g =>
    Submodule.mem_sup_right (Submodule.smul_mem_smul ha Submodule.mem_top)
  have inv : ∀ Q Q', aeval s Q = aeval s Q' → evalLeUniv s Q' ∈ K' → evalLeUniv s Q ∈ K' := by
    intro Q Q' h h'
    have hd : evalLeUniv s Q - evalLeUniv s Q' ∈ K' := by
      rw [← subEq_100]
      exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.subset_span ⟨Q - Q', by simp [h], rfl⟩))
    simpa using K'.add_mem hd h'
  have hsq : ∀ y ∈ P ^ 2, ∀ Q, aeval s Q = y → evalLeUniv s Q ∈ K' := by
    intro y hy
    rw [pow_two] at hy
    refine Submodule.mul_induction_on (C := fun y => ∀ Q, aeval s Q = y → evalLeUniv s Q ∈ K') hy
      ?_ ?_
    · intro a ha b hb Q hQ
      obtain ⟨A, rfl⟩ := hs a
      obtain ⟨B, rfl⟩ := hs b
      refine inv Q (A * B) (by rw [hQ, map_mul]) ?_
      rw [mulEqAeval_5]
      exact K'.add_mem (hsmulA _ ha _) (hsmulA _ hb _)
    · intro x y hx hy Q hQ
      obtain ⟨A, rfl⟩ := hs x
      obtain ⟨B, rfl⟩ := hs y
      refine inv Q (A + B) (by rw [hQ, map_add]) ?_
      rw [addEq_285]
      exact K'.add_mem (hx A rfl) (hy B rfl)
  have algebraMapAux_168 : aeval s (X i₁ - C v) = θ := by simp [hθ]
  have hP1 : ∀ y ∈ P, ∀ Q, aeval s Q = y → evalLeUniv s Q ∈ K' := by
    intro y hy Q hQ
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (pLeIdeal hP hPMembership_2 hIsNonarchimedeanBound hy)
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    obtain ⟨Z, rfl⟩ := hs z
    obtain ⟨B, rfl⟩ := hs b
    refine inv Q (Z * (X i₁ - C v) + B) (by rw [hQ, ← hab, map_add, map_mul, algebraMapAux_168]) ?_
    rw [addEq_285, mulEqAeval_5, subEqSingle, algebraMapAux_168]
    refine K'.add_mem (K'.add_mem ?_ (hsmulA _ hPMembership_2 _)) (hsq _ hb B rfl)
    exact Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  have := Ring.HasFiniteQuotients.finiteQuotient hP
  let := Fintype.ofFinite (𝓞 F ⧸ P)
  let : Field (𝓞 F ⧸ P) := Ideal.Quotient.field P
  have hq : ((Fintype.card (𝓞 F ⧸ P) : ℕ) : 𝓞 F) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact FiniteField.cast_card_eq_zero _
  have hpowA : ∀ x : 𝓞 F, x - x ^ Fintype.card (𝓞 F ⧸ P) ∈ P := by
    intro x
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, FiniteField.pow_card, sub_self]
  have hallAux : ∀ Q, evalLeUniv s Q ∈ K' := by
    intro Q
    have hsplit : evalLeUniv s Q =
        evalLeUniv s (Q - Q ^ Fintype.card (𝓞 F ⧸ P)) + evalLeUniv s (Q ^ Fintype.card (𝓞 F ⧸ P)) := by
      rw [subEq_100, sub_add_cancel]
    rw [hsplit, powEqAeval_7]
    exact K'.add_mem (hP1 _ (hpowA (aeval s Q)) _ (by simp)) (hsmulA _ (P.mul_mem_right _ hq) _)
  exact topLeL fun i => singleEq_67 s i ▸ hallAux (X i)
/-- 改写后证明并的上界。 -/
private lemma singleSubm_2
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F)) {i₁ : Fin r} {θ δ : 𝓞 F}
    {v : ℤ} (hθ : s i₁ = θ + v) (hValueNonneg : δ ≠ 0)
    (idealAux_70 : ∀ P : Ideal (𝓞 F), P.IsMaximal → δ ∈ P → θ ∈ P ∧ θ ∉ P ^ 2)
    (hδ : ∀ i, δ • (Pi.single i 1 : Fin r → 𝓞 F) ∈ submAux_202 s) :
    ⊤ ≤ (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ submAux_202 s := by
  set K := (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ submAux_202 s with hK
  have key : ∀ I : Ideal (𝓞 F), Ideal.span {δ} ≤ I → ⊤ ≤ K ⊔ I • ⊤ := by
    intro I
    refine UniqueFactorizationMonoid.induction_on_prime I ?_ ?_ ?_
    · intro h
      exfalso
      have : δ ∈ (0 : Ideal (𝓞 F)) := h (Ideal.mem_span_singleton_self δ)
      exact hValueNonneg (by simpa using this)
    · intro x hx _
      rw [Ideal.isUnit_iff.1 hx, Submodule.top_smul]
      exact le_sup_right
    · intro a p _ hp ih h
      have hpb : p ≠ ⊥ := hp.ne_zero
      have : p.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hpb
      have integerAux_21 : δ ∈ p := (h.trans Ideal.mul_le_left) (Ideal.mem_span_singleton_self δ)
      obtain ⟨h1, h2⟩ := idealAux_70 p inferInstance integerAux_21
      exact topBound_15 (singleSubm_3 s hs hθ hpb h1 h2) (ih (h.trans Ideal.mul_le_right))
  have hTrdegEqBy : Ideal.span {δ} • (⊤ : Submodule (𝓞 F) (Fin r → 𝓞 F)) ≤ K := by
    refine Submodule.smul_le.2 fun c hc x _ => ?_
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hc
    refine Submodule.mem_sup_right ?_
    rw [mul_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [wEqCoeff x, Finset.smul_sum]
    exact Submodule.sum_mem _ fun i _ => by rw [smul_comm]; exact Submodule.smul_mem _ _ (hδ i)
  exact (key _ le_rfl).trans (sup_le le_rfl hTrdegEqBy)
/-- 改写后证明共轭绝对值的上界。 -/
private lemma houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]
  exact norm_embedding_le_house _ _
/-- 改写后证明共轭绝对值的上界。 -/
private lemma houseLeB_4 (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hB : 0 ≤ B := (apply_nonneg w x).trans (h w)
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)
/-- 整理多项式得所需的θ存在。 -/
private lemma powMembership_32 (δ : 𝓞 F) (hδ : δ ≠ 0) :
    ∃ θ : 𝓞 F, house (θ : F) ≤ finrankExp F * house (δ : F) ^ 2 ∧
      ∀ P : Ideal (𝓞 F), P.IsMaximal → δ ∈ P → θ ∈ P ∧ θ ∉ P ^ 2 := by
  classical
  have hspanA : Ideal.span {δ} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hδ
  set S := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {δ})).toFinset with hS
  have hmem : ∀ P : Ideal (𝓞 F), P ∈ S ↔ P.IsPrime ∧ Ideal.span {δ} ≤ P := fun P => by
    rw [hS, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hspanA]
  have hNeA : ∀ P ∈ S, P ≠ ⊥ := fun P hP h => hspanA (le_bot_iff.1 (h ▸ ((hmem P).1 hP).2))
  have hx : ∀ P : S, ∃ t, t ∈ (P : Ideal (𝓞 F)) ∧ t ∉ (P : Ideal (𝓞 F)) ^ 2 := by
    intro ⟨P, hP⟩
    have := ((hmem P).1 hP).1
    have hlt := Ideal.pow_succ_lt_pow (hNeA P hP) 1
    rw [pow_one] at hlt
    exact SetLike.exists_of_lt hlt
  choose x hxP hx2 using hx
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) id (fun _ => 2)
    (fun P hP => Ideal.prime_of_isPrime (hNeA P hP) ((hmem P).1 hP).1) (fun _ _ _ _ h => h) x
  obtain ⟨c, hc⟩ := huFractionalIdeal F y (δ ^ 2) (pow_ne_zero 2 hδ)
  refine ⟨y - c * δ ^ 2, ?_, fun P hSubringGtMvPoly hInvAntiEq => ?_⟩
  · have hμ : 0 ≤ finrankExp F := by unfold finrankExp; positivity
    have h := houseLeB_4 ((y          - c * δ ^ 2 : 𝓞 F) : F) fun w =>
      (hc w).trans (mul_le_mul_of_nonneg_left (houseBound w _) hμ)
    simpa [house_pow] using h
  · have err14 : P ∈ S := (hmem P).2 ⟨hSubringGtMvPoly.isPrime, (Ideal.span_singleton_le_iff_mem _).2 hInvAntiEq⟩
    have h1 : y - x ⟨P, err14⟩ ∈ P ^ 2 := hy P err14
    have hd2Core : c * δ ^ 2 ∈ P ^ 2 := Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hInvAntiEq 2)
    have hdiff : (y - c * δ ^ 2) - x ⟨P, err14⟩ ∈ P ^ 2 := by
      have := Ideal.sub_mem _ h1 hd2Core
      convert this using 1
      ring
    constructor
    · have := P.add_mem (Ideal.pow_le_self two_ne_zero hdiff) (hxP ⟨P, err14⟩)
      simpa using this
    · intro hθ
      exact hx2 ⟨P, err14⟩ (by simpa using Ideal.sub_mem _ hθ hdiff)
end Local
/-- 用外延性验证该结论。 -/
theorem powMembershipHsurj : NumberFieldHouseCond_3 := by
  intro F _ _ δ hδ
  obtain ⟨θ, logHeightAux_14, hθ⟩ := powMembership_32 δ hδ
  refine ⟨θ, logHeightAux_14, fun r s i₁ v hs hsurj matrixAux_954 i => ?_⟩
  have hMvPolyEqBy_5 := surjectiveGtMvPoly s hsurj
  have hN : ∀ i, δ • (Pi.single i 1 : Fin r → 𝓞 F) ∈ submAux_202 s := by
    intro i
    obtain ⟨P, hP⟩ := matrixAux_954 i
    refine Submodule.subset_span ⟨P, ?_, ?_⟩
    · have h := hP.hahnEqPS
      rw [coeffEqAeval_4] at h
      simpa using h
    · ext j
      have h := hP.coeffEq_118 j
      rw [coeffEqAeval_7] at h
      rw [aevalEq_286, h, coeff_C_mul, mvPolyCoeff_7]
      simp
  have hi : (Pi.single i 1 : Fin r → 𝓞 F) ∈ (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ submAux_202 s :=
    singleSubm_2 s hMvPolyEqBy_5 hs hδ hθ hN Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hi
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  obtain ⟨P, hP0, rfl⟩ := aevalEq_299 s hMvPolyEqBy_5 hz
  refine ⟨a, P, finsuppEq_88 ?_ fun j => ?_⟩
  · rw [coeffEqAeval_4, hP0]
    simp
  · rw [coeffEqAeval_7, coeff_sub, coeff_C_mul, mvPolyCoeff_7, mvPolyCoeff_7,
      ← aevalEq_286]
    have h := congrFun hyz j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    linear_combination h
/-- 验证该结论。 -/
theorem arithAllDegreesForm_39 : NumberFieldHouseCond_3 := powMembershipHsurj
end Arithmetic.AllDegreesForm
end
end

/- P.M41342 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
open scoped nonZeroDivisors
section PairComm
variable (F : Type) [Field F] [NumberField F]
/-- 改写后证明共轭绝对值的上界。 -/
private lemma houseLeR {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _
/-- 改写后证明判别式的上界。 -/
private lemma discrBound : (1 : ℝ) ≤ |(discr F : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)
/-- 由div_nonneg推出logRootDiscriminant非负。 -/
private lemma valueNonneg_11 : 0 ≤ logRootDiscriminant F :=
  div_nonneg (Real.log_nonneg (discrBound F)) (Nat.cast_nonneg _)
/-- 整理多项式得指数恒等式。 -/
private lemma expEqFinrank :
    Real.exp (logAux_4 F) = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * logRootDiscriminant F) := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  unfold logAux_4 finrankExp
  rw [Real.exp_add, Real.exp_log (by positivity),
    show 2 * logRootDiscriminant F = logRootDiscriminant F + logRootDiscriminant F by ring, Real.exp_add]
  ring
/-- 用反证法证明logAux_4至少为一。 -/
private lemma oneBound_57 : 1 ≤ logAux_4 F := by
  have hd : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 :=
    one_le_pow₀ (Nat.one_le_cast.mpr finrank_pos)
  have he : 1 ≤ Real.exp (2 * logRootDiscriminant F) :=
    Real.one_le_exp (by linarith [valueNonneg_11 F])
  have h6Aux : (6 : ℝ) ≤ Real.exp (logAux_4 F) := by
    rw [expEqFinrank]
    nlinarith
  by_contra h
  have := Real.exp_lt_exp.mpr (lt_of_not_ge h)
  linarith [Real.exp_one_lt_d9]
/-- 由多项式不等式推出维数的上界。 -/
private lemma expBound_143 : finrankExp F ≤ Real.exp (logAux_4 F) := by
  rw [expEqFinrank]
  unfold finrankExp
  have h1 : Real.exp (logRootDiscriminant F) ≤ Real.exp (2 * logRootDiscriminant F) :=
    Real.exp_le_exp.mpr (by linarith [valueNonneg_11 F])
  have h2 : (0 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := by positivity
  nlinarith [Real.exp_pos (logRootDiscriminant F)]
/-- 清分母后证明所需的δ存在。 -/
private lemma differentIdealNeHouse : ∃ δ : 𝓞 F, δ ≠ 0 ∧ δ ∈ differentIdeal ℤ (𝓞 F) ∧
    house (δ : F) ≤ Real.exp (logAux_4 F) := by
  classical
  have hNeA : (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr differentIdeal_ne_bot
  set I : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 _ hNeA with hI
  set d := finrank ℚ F with hSubEqD
  have hd : 0 < d := finrank_pos
  set D : ℝ := |(discr F : ℝ)| with discrAux_5
  have hD : 1 ≤ D := discrBound F
  set t : ℝ := 3 * Real.exp (2 * logRootDiscriminant F) with adicAbvAddLeMax_2
  have ht0Aux : 0 ≤ t := by positivity
  have htd : t ^ d = 3 ^ d * D ^ 2 := by
    have hd0Aux : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have h2 : (d : ℝ) * (2 * logRootDiscriminant F) = Real.log (D ^ 2) := by
      rw [Real.log_pow]
      unfold logRootDiscriminant
      rw [← hSubEqD, ← discrAux_5]
      field_simp
      push_cast
      ring
    rw [adicAbvAddLeMax_2, mul_pow, ← Real.exp_nat_mul, h2, Real.exp_log (by positivity)]
  have hN : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) = D := by
    rw [hI, Units.val_mk0, FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F]
    simp [discrAux_5, Nat.cast_natAbs]
  have hmkCore : mixedEmbedding.minkowskiBound F I ≤ ENNReal.ofReal (D * D * 2 ^ d) := by
    rw [mixedEmbedding.minkowskiBound,
      mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
      mixedEmbedding.volume_fundamentalDomain_latticeBasis, NumberField.mixedEmbedding.finrank,
      hN, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ← hSubEqD]
    gcongr
    calc _ ≤ (1 : ENNReal) * ((NNReal.sqrt ‖discr F‖₊ : NNReal) : ENNReal) := by
          gcongr
          exact pow_le_one₀ (by positivity) (ENNReal.inv_le_one.mpr (by norm_num))
      _ ≤ ENNReal.ofReal D := by
          rw [one_mul, ← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
          exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  set matrixGt_3 : NNReal := ⟨t, ht0Aux⟩ with hNormEqLtOfLeOfLt
  have hvol : ENNReal.ofReal (t ^ d) ≤
      MeasureTheory.volume (mixedEmbedding.convexBodyLT F fun _ => matrixGt_3) := by
    rw [mixedEmbedding.convexBodyLT_volume, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      ← hSubEqD]
    calc ENNReal.ofReal (t ^ d) = ((matrixGt_3 : ENNReal) ^ d) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg _)]
          rfl
      _ ≤ _ := le_mul_of_one_le_left (by positivity)
          (by exact_mod_cast mixedEmbedding.one_le_convexBodyLTFactor F)
  have hlt : mixedEmbedding.minkowskiBound F I <
      MeasureTheory.volume (mixedEmbedding.convexBodyLT F fun _ => matrixGt_3) := by
    refine lt_of_le_of_lt hmkCore (lt_of_lt_of_le ?_ hvol)
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), htd]
    have h23 : (2 : ℝ) ^ d < 3 ^ d := pow_lt_pow_left₀ (by norm_num) (by norm_num) hd.ne'
    have hD2Core : 0 < D * D := by positivity
    nlinarith
  obtain ⟨a, ha, ha0, hlt'⟩ := mixedEmbedding.exists_ne_zero_mem_ideal_lt F I hlt
  rw [hI, Units.val_mk0, FractionalIdeal.mem_coeIdeal] at ha
  obtain ⟨δ, hδ, rfl⟩ := ha
  refine ⟨δ, ?_, hδ, ?_⟩
  · rintro rfl
    simp at ha0
  · have h1 : house (algebraMap (𝓞 F) F δ) ≤ t := houseLeR F fun w => (hlt' w).le
    refine h1.trans ?_
    rw [expEqFinrank, adicAbvAddLeMax_2]
    have hd2Core : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr hd)
    nlinarith [Real.exp_pos (2 * logRootDiscriminant F)]
/-- 由整数约束推出维数的上界。 -/
private lemma finrankLeIndicatorEq_2 : finrank ℚ F ≤ 2 ^ indicator2 F :=
  (Nat.le_pow_clog one_lt_two _).trans
    (Nat.pow_le_pow_right (by norm_num) (by unfold indicator2; omega))
/-- 由整数约束推出indicator2的上界。 -/
private lemma indicatorEqBound : 2 ≤ indicator2 F := by
  unfold indicator2; omega
end PairComm
section Bounds
/-- 由整数约束推出幂的上界。 -/
private lemma powBoundAux_919 {m n r g : ℕ} (hm : m ≤ n) (hn : 1 ≤ n) (hr : r ≤ 9 * g) (hg : 2 ≤ g) :
    40 * m ^ 4 * (r + g) * (r + 1) ^ m ≤ (100 * n * g) ^ (n + 3) := by
  have h1 : (r + 1) ^ m ≤ (10 * g) ^ n :=
    (Nat.pow_le_pow_left (by omega) m).trans (Nat.pow_le_pow_right (by omega) hm)
  have h2 : m ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hm 4
  have h3 : n ≤ (10 * n) ^ n := (by omega : n ≤ 10 * n).trans (Nat.le_self_pow (by omega) _)
  have h4 : (100 * n * g) ^ (n + 3) = (10 * g) ^ n * (10 * n) ^ n * (100 * n * g) ^ 3 := by
    rw [pow_add, show 100 * n * g = 10 * g * (10 * n) by ring, mul_pow]
  have h5 : g ≤ g ^ 3 := Nat.le_self_pow (by norm_num) g
  have h6Aux : 400 * n ^ 4 * g ≤ n * (100 * n * g) ^ 3 := by
    calc 400 * n ^ 4 * g ≤ 1000000 * (n ^ 4 * g ^ 3) := by
          rw [← mul_assoc]; exact Nat.mul_le_mul (by omega) h5
      _ = n * (100 * n * g) ^ 3 := by ring
  rw [h4]
  calc 40 * m ^ 4 * (r + g) * (r + 1) ^ m ≤ 40 * n ^ 4 * (10 * g) * (10 * g) ^ n := by
        gcongr; omega
    _ = (10 * g) ^ n * (400 * n ^ 4 * g) := by ring
    _ ≤ (10 * g) ^ n * (n * (100 * n * g) ^ 3) := Nat.mul_le_mul_left _ h6Aux
    _ ≤ (10 * g) ^ n * ((10 * n) ^ n * (100 * n * g) ^ 3) := by gcongr
    _ = _ := by ring
/-- 由多项式不等式推出乘积的上界。 -/
private lemma addLePow_103 {n g : ℕ} (hn : 1 ≤ n) (hg : 2 ≤ g) :
    2 * g + 3 ≤ (100 * n * g) ^ (n + 3) := by
  have h : 100 * g ≤ 100 * n * g := by nlinarith
  exact (by omega : 2 * g + 3 ≤ 100 * g).trans (h.trans (Nat.le_self_pow (by omega) _))
/-- 由多项式不等式推出幂的上界。 -/
private lemma powBoundAux_529 {m n : ℕ} {g X Λ : ℝ} (hm : m ≤ n) (hn : 1 ≤ n) (hg : 2 ≤ g)
    (hX : 1 ≤ X) (hΛ : Λ = 2 * 10 ^ 6 * g ^ 2 * X) :
    500 * ((m : ℝ) + 1) ^ 5 * (Λ + g) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * g ^ 2 * X := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (m : ℝ) + 1 ≤ 2 * n := by
    have : (m : ℝ) ≤ n := by exact_mod_cast hm
    linarith
  have h1 : ((m : ℝ) + 1) ^ 5 ≤ 32 * (n : ℝ) ^ 5 := by
    calc ((m : ℝ) + 1) ^ 5 ≤ (2 * (n : ℝ)) ^ 5 := pow_le_pow_left₀ (by positivity) hm' 5
      _ = 32 * (n : ℝ) ^ 5 := by ring
  have hY : g ≤ g ^ 2 * X := by nlinarith
  have h2 : Λ + g ≤ (2 * 10 ^ 6 + 1) * (g ^ 2 * X) := by rw [hΛ]; nlinarith
  have h3 : (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ hn' (by norm_num)
  have hY0Aux : 0 ≤ g ^ 2 * X := by positivity
  calc 500 * ((m : ℝ) + 1) ^ 5 * (Λ + g)
      ≤ 500 * (32 * (n : ℝ) ^ 5) * ((2 * 10 ^ 6 + 1) * (g ^ 2 * X)) := by
        gcongr
        rw [hΛ]; positivity
    _ ≤ 10 ^ 12 * (n : ℝ) ^ 6 * (g ^ 2 * X) := by
        nlinarith [mul_le_mul_of_nonneg_right h3 hY0Aux,
          mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 6) hY0Aux]
    _ = _ := by ring
end Bounds
section SubmCondMatrixCond
variable {F : Type} [Field F] [NumberField F]
/-- 借助单调性证明Nonempty。 -/
private lemma unitAdapted {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ H E H' E' : ℝ} (hH : H ≤ H') (hE : E ≤ E')
    (f : Nonempty (NumberFieldMatrixUnitHouseData s m ℓ H E)) : Nonempty (NumberFieldMatrixUnitHouseData s m ℓ H' E') := by
  obtain ⟨f⟩ := f
  refine ⟨⟨f.g, f.unit, f.adapted, f.rank, f.rank_inj, f.step,
    fun I => ⟨(f.finsuppDistinct I).1, (f.finsuppDistinct I).2.trans (Real.exp_le_exp.mpr hH)⟩, f.wt,
    fun I => (f.eNNRealLeMul I).trans hH, fun I N => ?_, f.total.trans hE⟩⟩
  obtain ⟨c, h0, h1, h2, h3⟩ := f.shift I N
  exact ⟨c, h0, h1, h2, fun J => (h3 J).trans (by gcongr)⟩
end SubmCondMatrixCond
/-- 分情形证明所需的c'存在。 -/
private lemma valueEq_31 {F : Type} [Field F] {r k : ℕ} (hk : 0 < k) (s : Fin r → 𝓞 F)
    {ℓ B : ℝ} (hB : 0 ≤ B) (c : Finset (Fin r) → ℤ) (hc : ExpCard ℓ c B) :
    ∃ c' : Finset (Fin (r * k)) → ℤ,
      valueAux (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c' = valueAux s c ∧
        ExpCard ℓ c' B := by
  classical
  let e : Fin r ↪ Fin (r * k) := ⟨fun i => finProdFinEquiv (i, ⟨0, hk⟩), fun i j h => by
    simpa using finProdFinEquiv.injective h⟩
  let g : Finset (Fin r) → Finset (Fin (r * k)) := fun J => J.map e
  have hg : Function.Injective g := Finset.map_injective e
  have he : ∀ i, s (finProdFinEquiv.symm (e i)).1 = s i := fun i => by
    change s (finProdFinEquiv.symm (finProdFinEquiv (i, ⟨0, hk⟩))).1 = s i
    rw [Equiv.symm_apply_apply]
  refine ⟨Function.extend g c 0, ?_, ?_⟩
  · unfold valueAux
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨g, hg⟩)) fun J' _ hJ' => ?_,
      Finset.sum_map]
    · refine Finset.sum_congr rfl fun J _ => ?_
      simp only [Function.Embedding.coeFn_mk, hg.extend_apply, phaseAux, Finset.empty_subset,
        ite_true, Finset.sdiff_empty, g, Finset.prod_map, he]
    · have h : ¬ ∃ J, g J = J' := fun ⟨J, hJA⟩ => hJ' (Finset.mem_map.mpr ⟨J, Finset.mem_univ _, hJA⟩)
      simp [Function.extend_apply' _ _ _ h]
  · intro J'
    by_cases h : ∃ J, g J = J'
    · obtain ⟨J, rfl⟩ := h
      rw [hg.extend_apply]
      simpa [g] using hc J
    · rw [Function.extend_apply' _ _ _ h]
      simpa using hB
/-- 由多项式不等式推出该结论。 -/
theorem unfoldOneBound : ArithAllDegreesFormCond_20 := by
  unfold ArithAllDegreesFormCond_20 NumberFieldIndicatorEq
  intro hSpaceHchart_2 iffAux_4 dvdTrans_3 hconstAux_3 hMatrixEq_40 hComputable_3 F _ _ n K hn
  obtain ⟨δ, hValueNonneg, hByEq_23, hPowEqLeSelfPow_2⟩ := differentIdealNeHouse F
  obtain ⟨θ, hFinrankEqLeAbsSelf, hθ⟩ := hconstAux_3 F δ hValueNonneg
  have hS := oneBound_57 F
  have hIcoMem : house (θ : F) ≤ Real.exp (3 * logAux_4 F) := by
    have h1 := expBound_143 F
    calc house (θ : F) ≤ finrankExp F * house (δ : F) ^ 2 := hFinrankEqLeAbsSelf
      _ ≤ Real.exp (logAux_4 F) * Real.exp (logAux_4 F) ^ 2 := by
          gcongr
          exact house_nonneg _
      _ = Real.exp (3 * logAux_4 F) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
  obtain ⟨r, s, i₁, i₂, v, ℓ, hr, hi, hsvCore, hoff, hP⟩ := hSpaceHchart_2 F K θ hIcoMem
  set g : ℕ := indicator2 F with finitePlaceLog_9
  have hg : 2 ≤ g := indicatorEqBound F
  have hg1 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hL : 0 ≤ Real.log ((K : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
  set X : ℝ := logAux_4 F + Real.log ((K : ℝ) + 1) with logAux_180
  have hX : 1 ≤ X := by linarith
  set Λ : ℝ := 2 * 10 ^ 6 * (g : ℝ) ^ 2 * X with mixedEmbeddingAux_2
  have hSmSF2 : 0 ≤ (g : ℝ) ^ 2 * X := by positivity
  have hCardEqMulLeMulLeft_2 : X ≤ Λ := by
    have h4 : (1 : ℝ) ≤ 2 * 10 ^ 6 * (g : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h4 (by linarith : (0 : ℝ) ≤ X)]
  have hLogEq_37 : logAux_4 F ≤ Λ := by linarith
  have hsurj : Function.Surjective (valueAux s) := fun x => (hP.matrixCard.lift x).imp fun c hc => hc.1
  have hrel := dvdTrans_3 F r s ℓ Λ δ hP hByEq_23 (hPowEqLeSelfPow_2.trans (Real.exp_le_exp.mpr hLogEq_37))
  have hMvPoly_4 : ∀ i, ∃ P, DegreeCoeffCond 2 (mvPolyAux_25 s P)
      (MvPolynomial.C δ * (MvPolynomial.X i : MvPolynomial (Fin r) (𝓞 F))) :=
    fun i => (hrel i).imp fun P h => h.1
  have hax := hθ r s i₁ v hsvCore hsurj hMvPoly_4
  have hToBlocksEqSym := fun m => hMatrixEq_40 F r m s i₁ i₂ ℓ Λ δ hP hi hValueNonneg hPowEqLeSelfPow_2 hMvPoly_4 hax
  have hValueNonneg_25 : 0 ≤ ℓ := hP.size.1
  have hMulBound_27 : ℓ * r ≤ Λ := hP.size.2.1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Fin.pos i₁
  have hByEq_30 : ℓ ≤ Λ := by nlinarith
  have hn1 : 1 ≤ n := hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hPowEqLeSelfPow_6 : (n : ℝ) ≤ (n : ℝ) ^ 6 := le_self_pow₀ hn' (by norm_num)
  have hk : 0 < 4 * n := by omega
  have liftAux_39 : 4 * n * Λ ≤ indicatorEqLog F n K := by
    unfold indicatorEqLog
    rw [← finitePlaceLog_9, ← logAux_180, mixedEmbeddingAux_2]
    nlinarith [mul_le_mul_of_nonneg_right hPowEqLeSelfPow_6 hSmSF2, mul_nonneg (Nat.cast_nonneg n) hSmSF2]
  have hH2 : 2 * Λ ≤ indicatorEqLog F n K := by
    have : 0 ≤ Λ := by positivity
    nlinarith
  have hT : ((2 * g + 3 : ℕ) : ℝ) ≤ indicatorEq_3 F n := by
    unfold indicatorEq_3
    rw [← finitePlaceLog_9]
    exact_mod_cast addLePow_103 hn1 hg
  have h8Aux : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp (indicatorEq_3 F n) := by
    have hd : (finrank ℚ F : ℝ) ≤ 2 ^ g := by exact_mod_cast finrankLeIndicatorEq_2 F
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpowA : (2 : ℝ) ^ (2 * g + 3) ≤ Real.exp ((2 * g + 3 : ℕ) : ℝ) := by
      rw [show ((2 * g + 3 : ℕ) : ℝ) = ((2 * g + 3 : ℕ) : ℝ) * 1 by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) h2 _
    calc 8 * (finrank ℚ F : ℝ) ^ 2 ≤ 8 * ((2 : ℝ) ^ g) ^ 2 := by gcongr
      _ = 2 ^ (2 * g + 3) := by ring
      _ ≤ _ := hpowA.trans (Real.exp_le_exp.mpr hT)
  have hMulGt_3 : ∀ m, m ≤ n → Nonempty (NumberFieldMatrixUnitHouseData (fun j : Fin (r * (4 * n)) =>
      s (finProdFinEquiv.symm j).1) m ℓ (indicatorEqLog F n K)
        (n ^ 5 * logAux_4 F + indicatorEq_3 F n)) := by
    intro m hm
    have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
    have hDvdEq : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 5 :=
      (by linarith : (m : ℝ) ≤ m + 1).trans
        (le_self_pow₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) (by norm_num))
    refine unitAdapted ?_ ?_
      (hComputable_3 F r m (4 * n) (4 * m) s ℓ _ _ (by omega) (by omega) hValueNonneg_25 ?_ (hToBlocksEqSym m))
    · unfold indicatorEqLog
      rw [← finitePlaceLog_9, ← logAux_180]
      exact powBoundAux_529 hm hn1 hg1 hX mixedEmbeddingAux_2
    · have h1 : (m : ℝ) ^ 5 * logAux_4 F ≤ (n : ℝ) ^ 5 * logAux_4 F := by
        gcongr
      have h2 : 40 * (m : ℝ) ^ 4 * (r + g) * (r + 1) ^ m ≤ indicatorEq_3 F n := by
        unfold indicatorEq_3
        rw [← finitePlaceLog_9]
        exact_mod_cast powBoundAux_919 hm hn1 hr hg
      linarith
    · have hA : 0 ≤ ((m : ℝ) + 1) ^ 5 * (Λ + g) := by positivity
      calc ℓ * m ≤ Λ * m := mul_le_mul_of_nonneg_right hByEq_30 (Nat.cast_nonneg m)
        _ ≤ (Λ + g) * ((m : ℝ) + 1) ^ 5 :=
          mul_le_mul (by linarith) hDvdEq (Nat.cast_nonneg _) (by positivity)
        _ ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + g) := by nlinarith
  refine ⟨⟨r * (4 * n), ?_, fun j => s (finProdFinEquiv.symm j).1, ℓ, fun j => hP.normLeHeight _, ?_,
    fun j u hu => hoff _ u hu, ?_, fun m hm => Classical.choice (hMulGt_3 m hm)⟩⟩
  · calc r * (4 * n) ≤ 9 * g * (4 * n) := Nat.mul_le_mul_right _ hr
      _ = 36 * (n * g) := by ring
      _ ≤ 40 * (n * g) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 40 * n * g := by ring
  · refine ⟨hValueNonneg_25, ?_⟩
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hMulBound_27 (by positivity : (0 : ℝ) ≤ 4 * n)]
  · intro x
    obtain ⟨c, hc, algebraMapAux_149⟩ := iffAux_4 F r s ℓ Λ hP x
    obtain ⟨c', hc', hAlgebraMapEqBy_9⟩ := valueEq_31 hk s
      (add_nonneg (mul_nonneg (by positivity) (house_nonneg _)) (Real.exp_pos _).le) c algebraMapAux_149
    refine ⟨c', hc'.trans hc, fun J => (hAlgebraMapEqBy_9 J).trans ?_⟩
    have h0 := house_nonneg ((x : 𝓞 F) : F)
    have := Real.exp_le_exp.mpr hH2
    nlinarith [mul_le_mul_of_nonneg_right h8Aux h0]
end Arithmetic.AllDegreesForm
end
end
