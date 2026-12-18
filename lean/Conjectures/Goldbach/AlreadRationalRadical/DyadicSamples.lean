import Conjectures.Goldbach.AlreadRationalRadical.PolynomialResidueSlices
import Conjectures.Goldbach.AlreadRationalRadical.CoordinateRenamings
import Conjectures.Goldbach.AlreadRationalRadical.GeneratedSystemRanks

/-! 用二进样本和坐标重排组织有限近似，检验扩充坐标集时保持的不变量。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M77634 -/
section
open Polynomial TensorProduct
noncomputable section
namespace APF.ResGeo.RatOnePt
open BinFm
variable {K:Type} [Field K]
section Module
variable {W:Type} [AddCommGroup W] [Module K W]
variable (K) in
/-- 逐坐标求和定义线性映射 -/
def supId (e:ℕ):(Fin e → W) →ₗ[K] RatFunc K ⊗[K] W :=
  ∑ i:Fin e, TensorProduct.mk K (RatFunc K) W (mNePoly (X^(i:ℕ))) ∘ₗ LinearMap.proj i
/-- 将supId K e x展开为有限和 -/
theorem supEqMap (e:ℕ) (x:Fin e → W):supId K e x = ∑ i:Fin e, mNePoly (X^(i:ℕ):K[X]) ⊗ₜ x i := by
  simp only [supId, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, mk_apply]
/-- 逐项，将supId展开为求和 -/
theorem supEqSum2 {J:Type} [Fintype J] {e:ℕ} (f:J → K[X]) (t:Matrix (Fin e) J K)
    (ht: ∀ r j, t r j = (f j).coeff r) (x:J → W) (h: ∀ j, (f j).degree < e ∨ x j = 0) :
    supId K e (arAct W t x) = ∑ j, mNePoly (f j) ⊗ₜ x j := by
  simp only [supEqMap, arEqSum, tmul_sum, ← smul_tmul, ht]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h j with hj | hj
  · rw [← sum_tmul]
    congr 1
    conv_rhs => rw [← (f j).sum_C_mul_X_pow_eq, ← sum_fin _ (by simp) hj, map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [map_mul, RatFunc.algebraMap_C, RatFunc.smul_eq_C_mul]
  · simp [hj]
/-- 将supId化为数乘 -/
theorem sup7 {q:K[X]} {e e':ℕ} (h:e+q.natDegree ≤ e') (x:Fin e → W) :
    supId K e' (arAct W (polyMat q e e') x) = mNePoly q • supId K e x := by
  rw [supEqSum2 (fun i:Fin e => q*X^(i:ℕ)) (polyMat q e e') (fun _ _ => rfl) x
    fun j => .inl (sm28.degStrictBd le_rfl (sm28.degLtE2 j.2) h), supEqMap, Finset.smul_sum]
  simp only [map_mul, smul_tmul', smul_eq_mul]
/-- 将supId展开为有限和 -/
theorem supIdEqSum (c:K) (e:ℕ) (u:Fin e → W) :
    supId K e (arAct W (symMat (toZeroMat (c:OnePoint K)) e) u) = ∑ j:Fin e, mNePoly ((X-C c)^(j:ℕ)) ⊗ₜ u j := by
  refine supEqSum2 _ _ (fun r j => ?_) u fun j => .inl (sm28.degLtE (by simp [natDegree_pow]))
  simp [symMat, rowPoly, toZeroMat, sub_eq_add_neg]
/-- 用sumMem15推出OneSm -/
theorem supAct (c:K) (e:ℕ) (x:Fin e → W):OneSm c (supId K e x) (arAct W (monomialRow (c, 1) e) x ()) := by
  rw [supEqMap, arEqSum]
  exact sumMem15 _ fun i _ => by simpa [monomialRow] using evalA12 c (X^(i:ℕ)) (x i)
/-- 选取x实现supId K e x等式 -/
theorem sup8 {e':ℕ} (y:Fin e' → W) {q:K[X]} (hq:q ≠ 0) {c:ℤ} {e:ℕ}
    (he:(q.natDegree:ℤ) < c+e)
    (h:(RatFunc.X^c*(mNePoly q)⁻¹) • supId K e' y ∈ smFunc2 OnePoint.infty (⊤ : Submodule K W)) :
    ∃ x:Fin e → W, supId K e x = supId K e' y := by
  refine ⟨arAct W (polyMat (1:K[X]) e' e) y, ?_⟩
  rw [supEqSum2 (fun j:Fin e' => (X:K[X])^(j:ℕ)) (polyMat 1 e' e) (fun _ _ => by simp [polyMat]) y, supEqMap]
  intro j
  refine (lt_or_ge (j:ℕ) e).imp sm28.degLtE2 fun hj => (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  have hφ := coneLam φ h
  rw [map_smul, supEqMap, monomialE, smul_eq_mul, mul_assoc, mul_comm _⁻¹, ← div_eq_mul_inv] at hφ
  set p := ∑ i:Fin e', φ (y i) • (X^(i:ℕ):K[X]) with hp
  have hc:p.coeff j = φ (y j) := by simp [hp, coeff_X_pow, Fin.val_inj]
  rw [← hc]
  rcases eq_or_ne p 0 with h₀ | h₀
  · simp [h₀]
  · have := (ratIffDeg c h₀ hq).1 hφ
    exact coeff_eq_zero_of_natDegree_lt (by omega)
end Module
variable {M:FMS.{0} K} {a:GradedFam M}
/-- 要求存在e使w=supId K e y -/
def Sup2 (a:GradedFam M) (w:RatFunc K ⊗[K] M.W):Prop := ∃ e, ∃ y ∈ (a e).1, w = supId K e y
/-- 改写证整数运算传递Sup2条件 -/
theorem Sup2.hyHw (h:a.FamIsSaturated) {w w'} (hw:Sup2 a w) (hw':Sup2 a w') (q q':K[X]) :
    Sup2 a (mNePoly q • w+mNePoly q' • w') := by
  obtain ⟨e, y, hy, rfl⟩ := hw
  obtain ⟨e', y', hy', rfl⟩ := hw'
  have he:e+q.natDegree ≤ e+q.natDegree+(e'+q'.natDegree) := by omega
  have heAux:e'+q'.natDegree ≤ e+q.natDegree+(e'+q'.natDegree) := by omega
  exact ⟨_, _, add_mem (sm28.rangeDegLe h he ⟨y, hy, rfl⟩) (sm28.rangeDegLe h heAux ⟨y', hy', rfl⟩),
    by rw [map_add, sup7 he, sup7 heAux]⟩
/-- 逐点得Sup2 a w -/
theorem Sup2.injFunc (h:a.IsSaturated) {c:K} {w} (hw:w ∈ smFunc2 (c:OnePoint K) (⊤ : Submodule K M.W))
    (h':Sup2 a (aevalId c • w)):Sup2 a w := by
  obtain ⟨e, y, hy, he⟩ := h'
  have inj: ∀ {u u':RatFunc K ⊗[K] M.W}, aevalId c • u = aevalId c • u' → u = u' := fun h =>
    smul_right_injective _ (evalNeZero c) h
  cases e with
  | zero => exact ⟨0, y, hy, inj (by simp [he, supEqMap])⟩
  | succ e =>
    have h₀:arAct M.W (monomialRow (c, 1) (e+1)) y () = 0 := (he ▸ supAct c _ y).isomorphicA (eval142 hw)
    have hk:y ∈ (SMS.Sub.comap (M := M.toSMS) (monomialRow (c, 1) (e+1)) ⊥).1 := funext fun _ => h₀
    rw [smsSub2 (by simp)] at hk
    obtain ⟨y', -, rfl⟩ := hk
    refine ⟨e, y', by rw [← h 1 (-c) e (by simp)]; exact hy, inj ?_⟩
    rw [he, mat30, sup7 (Nat.add_le_add_left natDegree_linear_le e), ← subEqEvalE]
    simp [sub_eq_add_neg]
/-- 对hn归纳得Sup2 a w -/
theorem Sup2.squareAlt [IsAlgClosed K] (h:a.IsSaturated) {q:K[X]} (hq:q ≠ 0) {w}
    (hw: ∀ c, q.eval c = 0 → w ∈ smFunc2 (c:OnePoint K) (⊤ : Submodule K M.W)) (h':Sup2 a (mNePoly q • w)) :
    Sup2 a w := by
  induction hn:q.natDegree generalizing q with
  | zero =>
    obtain ⟨r, rfl⟩ := natDegree_eq_zero.1 hn
    have := h'.hyHw h.mul h' (C r⁻¹) 0
    rwa [map_zero, zero_smul, add_zero, smul_smul, ← map_mul, ← C_mul, inv_mul_cancel₀ (C_ne_zero.1 hq), C_1, map_one,
      one_smul] at this
  | succ n ih =>
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (degree_ne_of_natDegree_ne (n := 0) (by omega))
    obtain ⟨q', rfl⟩ := dvd_iff_isRoot.2 hc
    have hq':q' ≠ 0 := right_ne_zero_of_mul hq
    rw [map_mul, subEqEvalE, mul_smul] at h'
    refine ih hq' (fun c' hc' => hw c' (by simp [hc'])) (h'.injFunc h (nMapMem (onePtMem c q') (hw c hc))) ?_
    rw [natDegree_mul (X_sub_C_ne_zero c) hq', natDegree_X_sub_C] at hn
    omega
/-- 用条件集定义clear -/
def clear (h:a.FamIsSaturated):Submodule (RatFunc K) (RatFunc K ⊗[K] M.W) := {
  carrier := {w | ∃ q:K[X], q ≠ 0 ∧ Sup2 a (mNePoly q • w)}
  zero_mem' := ⟨1, one_ne_zero, 0, 0, zero_mem _, by rw [smul_zero, map_zero]⟩, add_mem' := by
    rintro w w' ⟨q, hq, hw⟩ ⟨q', hq', hw'⟩
    refine ⟨q*q', mul_ne_zero hq hq', ?_⟩
    convert hw.hyHw h hw' q' q using 1
    simp only [smul_add, smul_smul, map_mul, mul_comm]
  smul_mem' := by
    rintro r w ⟨q, hq, hw⟩
    refine ⟨q*r.denom, mul_ne_zero hq r.denom_ne_zero, ?_⟩
    convert hw.hyHw h hw r.num 0 using 1
    simp only [smul_smul, map_mul, map_zero, zero_mul, zero_smul, add_zero, ← denomEqNum r]
    congr 1; ring }
/-- 对w归纳得∃e y,w=supId K e y -/
theorem strictEqVal [IsAlgClosed K] {w:RatFunc K ⊗[K] M.W}
    (hw: ∀ c:K, w ∈ smFunc2 (c:OnePoint K) (⊤ : Submodule K M.W)): ∃ e y, w = supId K e y := by
  have hs:GradedFam.IsSaturated (M := M) fun _ => ⊤ := fun _ _ _ _ => SMS.Sub.subEqTop2 _
  have:w ∈ clear hs.mul := by
    clear hw
    induction w with
    | add _ _ h h' => exact add_mem h h'
    | tmul r x =>
      have:(1:RatFunc K) ⊗ₜ[K] x ∈ clear hs.mul := ⟨1, one_ne_zero, 1, fun _ => x, trivial, by simp [supEqMap]⟩
      simpa [smul_tmul'] using Submodule.smul_mem _ r this
  obtain ⟨q, hq, h⟩ := this
  obtain ⟨e, y, -, h⟩ := h.squareAlt hs hq fun c _ => hw c
  exact ⟨e, y, h⟩
/-- 用逆像定义analyticAtE -/
def analyticAtE (A:M.Sub Unit):Submodule K M.W := A.1.comap (LinearMap.pi fun _ => LinearMap.id)
/-- 用A.1刻画x∈analyticAtE A -/
theorem iffIffSub4 {A:M.Sub Unit} {x:M.W}:x ∈ analyticAtE A ↔ (fun _ => x) ∈ A.1 := Iff.rfl
/-- 比较analyticAtE在A和B处 -/
theorem hALe {A B:M.Sub Unit} (h:A ≤ B):analyticAtE A ≤ analyticAtE B := Submodule.comap_mono h
/-- 二元型滤过中有A≤B -/
theorem uLeV {A B:M.Sub Unit} (h: ∀ x ∈ analyticAtE A, x ∈ analyticAtE B):A ≤ B := fun x hx => h (x ()) hx
/-- 化简证x属于analyticAtE -/
theorem iffFin [IsAlgClosed K] (𝔟:SatF M) {s:K} {w} (hw:w ∈ clear 𝔟.sat.mul) {x:M.W} (hx:OneSm s w x) :
    x ∈ analyticAtE (𝔟.fiber (s, 1)) := by
  obtain ⟨q, hq, h⟩ := hw
  obtain ⟨q', e', hq'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq s
  rw [e', map_mul, mul_smul] at h
  have hvAux := evalA8 q' hx
  obtain ⟨e, y, hy, he⟩ := h.squareAlt 𝔟.sat (pow_ne_zero _ (X_sub_C_ne_zero s)) fun c hc => by
    obtain rfl:c = s := by
      rw [eval_pow] at hc
      simpa [sub_eq_zero] using pow_eq_zero_iff'.1 hc |>.1
    exact wOnePt hvAux
  have hy':arAct M.W (monomialRow (s, 1) e) y () ∈ analyticAtE (𝔟.fiber (s, 1)) :=
    hALe (le_iSup (fun e => (𝔟.b e).map (monomialRow (s, 1) e)) e) ⟨y, hy, rfl⟩
  rw [he] at hvAux
  rw [← hvAux.isomorphicA (supAct s e y)] at hy'
  exact (Submodule.smul_mem_iff _ fun h₀ => hq' (dvd_iff_isRoot.2 h₀)).1 hy'
end APF.ResGeo.RatOnePt
end
end

/- P.M69452 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
variable {R:Type} [CommRing R]
/-- 要求ClA含bot及下确界 -/
structure SMS.ClA {M:SMS.{u} R} (𝒲: ∀ (ι:Type) [Fintype ι], Set (M.Sub ι)):Prop where
  bot: ∀ ι [Fintype ι], ⊥ ∈ 𝒲 ι
  inf: ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊓ B ∈ 𝒲 ι
  sup: ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊔ B ∈ 𝒲 ι
  map: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R), ∀ A ∈ 𝒲 ι, A.map t ∈ 𝒲 κ
  comap: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R), ∀ B ∈ 𝒲 κ, B.comap t ∈ 𝒲 ι
/-- 构造SMS.ClA所需见证 -/
theorem SMS.smsGt {M:SMS.{u} R} (𝒰:Set (M.Sub Unit)):SMS.ClA fun ι _ => {S | SMS.GeneratedBy 𝒰 ι S} :=
  ⟨fun ι _ => .bot ι, fun _ hA _ hB => .inf hA hB, fun _ hA _ hB => .sup hA hB, fun t _ h => .map t h,
    fun t _ h => .comap t h⟩
/-- 构造SMS.ClA所需见证 -/
theorem FMS.smsGt4 {M:FMS.{u} R} (𝒰:Set (M.Sub Unit)):SMS.ClA fun ι _ => M.genCl 𝒰 ι := by
  have lift: ∀ {ι:Type} [Fintype ι] {A:M.Sub ι}, A ∈ M.genCl 𝒰 ι ↔ ∃ B, (M.gen3 𝒰).app ι B = A :=
    (M.rangeIff4 𝒰).symm
  refine ⟨fun ι _ => lift.2 ⟨⊥, SMS.Hom.appEqBot _⟩, fun _ hA _ hB => ?_, fun _ hA _ hB => ?_, fun t _ hA => ?_,
    fun t _ hA => ?_⟩ <;> obtain ⟨A, rfl⟩ := lift.1 hA
  · obtain ⟨B, rfl⟩ := lift.1 hB
    exact lift.2 ⟨_, SMS.Hom.appE _ A B⟩
  · obtain ⟨B, rfl⟩ := lift.1 hB
    exact lift.2 ⟨_, SMS.Hom.appE3 _ A B⟩
  · exact lift.2 ⟨_, SMS.Hom.app_map _ t A⟩
  · exact lift.2 ⟨_, SMS.Hom.app_comap _ t A⟩
namespace SMS.ClA
variable {M:SMS.{u} R} {𝒲: ∀ (ι:Type) [Fintype ι], Set (M.Sub ι)} (c:SMS.ClA 𝒲)
include c
/-- 化简得⊤∈𝒲 ι -/
private theorem top (ι:Type) [Fintype ι]: ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0:Matrix ι ι R) _ (c.bot ι)
/-- 改写得SMS.Sub.pi A∈𝒲 (ι×J) -/
private theorem prodSubms {ι J:Type} [Fintype ι] [Fintype J] {A:J → M.Sub ι} (h: ∀ j, A j ∈ 𝒲 ι) :
    SMS.Sub.pi A ∈ 𝒲 (ι × J) := by
  rw [SMS.Sub.subEqUniv]
  exact Finset.inf_induction (c.top _) c.inf fun j _ => c.comap _ _ (h j)
/-- 给出高斯模型条件 -/
private def iffLinIndepSubm:Sublattice (M.Sub Unit) := ⟨𝒲 Unit, fun _ a _ b => c.sup _ a _ b, fun _ a _ b => c.inf _ a _ b⟩
end SMS.ClA
namespace SMS.Sub
variable {M:SMS.{u} R} {ι ι' κ:Type} [Fintype ι] [Fintype ι'] [Fintype κ]
/-- 属于(S.rectProd T).1的判据 -/
private theorem iffSwap {S:M.Sub ι} {T:M.Sub κ} {x:ι × κ → M.W} :
    x ∈ (S.rectProd T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr smsIff (sysActIff.trans ?_)
  rw [arAct10 Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact smsIff
open Classical in
/-- 把T.rectProd化为逆像 -/
theorem comapSm47 (S:M.Sub ι) (T:M.Sub κ) :
    T.rectProd S = (S.rectProd T).comap fun (p:ι × κ) (q:κ × ι) => if p = q.swap then 1 else 0 :=
  aEqB fun x => by
    refine Iff.trans ?_ sysActIff.symm
    rw [arAct10 Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
    exact iffSwap.trans (and_comm.trans (iffSwap (x := fun k => x k.swap)).symm)
open Classical in
/-- 把S.rectProd化为逆像 -/
theorem singleEqSm (S:M.Sub ι) (U:M.Sub Unit) :
    S.rectProd U = (S ⊓ U.pow ι).comap fun (i:ι) (p:ι × Unit) => if i = p.1 then 1 else 0 :=
  aEqB fun x => by
    refine Iff.trans ?_ sysActIff.symm
    rw [arAct10 (fun i => (i, ())) _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
    exact iffSwap.trans (and_congr ⟨fun h => h (), fun h _ => h⟩ (evalSm3 (x := fun i => x (i, ()))).symm)
/-- 由and_congr推得prodSubmsId5 -/
private theorem prodSubmsId5 (V:κ → M.Sub Unit) (U:M.Sub Unit) :
    (pi fun i => V i ⊓ U) = pi V ⊓ U.pow (Unit × κ) :=
  aEqB fun x => by
    simp only [iffIff, smsIff, evalSm3, forall_and, Prod.forall]
    exact and_congr Iff.rfl ⟨fun h _ => h, fun h => h ()⟩
end SMS.Sub
namespace FMS
variable {M:FMS.{u} R} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 逐点证逆像保持秩 -/
private theorem comapSubmoduleSelP939 (e:κ ≃ ι) (t:Matrix κ ι R) (h₁: ∀ k, t k (e k) = 1)
    (h₀: ∀ k i, i ≠ e k → t k i = 0) (X:M.Sub κ):rank (M := M) (X.comap t) = rank X := by
  have gEqInl:(X.comap t).map t = X := SMS.Sub.aEqB fun y => by
    simp only [SMS.Sub.specIffTop, SMS.Sub.sysActIff, arAct10 e t h₁ h₀]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa using hy, by simp⟩⟩
  have ker:X.comap t ⊓ SMS.Sub.comap t ⊥ = ⊥ := bot_unique fun x hx => SMS.Sub.subIff3.2 <| by
    have := SMS.Sub.subIff3.1 (SMS.Sub.sysActIff.1 hx.2)
    rw [arAct10 e t h₁ h₀] at this
    exact funext fun i => by simpa using congrFun this (e.symm i)
  rw [rankMapKer t, gEqInl, ker, rank_bot, add_zero]
open Classical in
/-- 核对rectProd对秩的影响 -/
private theorem single32 (S:M.Sub ι) (T:M.Sub κ):rank (M := M) (T.rectProd S) = rank (M := M) (S.rectProd T) := by
  rw [SMS.Sub.comapSm47]
  exact comapSubmoduleSelP939 (Equiv.prodComm ι κ) _ (fun k => by simp) (fun k i h => ite_eq_right fun e => h (by simp [e])) _
open Classical in
/-- 核对rectProd对秩的影响 -/
private theorem singleIdSubmSys (S:M.Sub ι) (U:M.Sub Unit) :
    rank (M := M) (S.rectProd U) = rank (M := M) (S ⊓ U.pow ι) := by
  rw [SMS.Sub.singleEqSm]
  exact comapSubmoduleSelP939 (Equiv.prodPUnit ι).symm _ (fun k => by simp)
    (fun k i h => ite_eq_right fun e => h (by simp [e])) _
end FMS
/-- 将FMS.rank化为积 -/
def FMS.Indep (M:FMS.{u} R) (𝒲 matrixSub_16: ∀ (ι:Type) [Fintype ι], Set (M.Sub ι)):Prop :=
  ∀ {ι κ:Type} [Fintype ι] [Fintype κ], ∀ S ∈ 𝒲 ι, ∀ T ∈ matrixSub_16 κ,
    FMS.rank (M := M) (S.rectProd T) = FMS.rank S*FMS.rank T
namespace FMS.Indep
variable {M:FMS.{u} R} {𝒲 matrixSub_16: ∀ (ι:Type) [Fintype ι], Set (M.Sub ι)} {ι ι' κ:Type} [Fintype ι]
  [Fintype ι'] [Fintype κ]
/-- 改写传递M.Indep条件 -/
theorem symm (h:M.Indep 𝒲 matrixSub_16):M.Indep matrixSub_16 𝒲 := fun T hT S hS => by
  rw [single32, h S hS T hT, mul_comm]
variable (h:M.Indep 𝒲 matrixSub_16) (c:SMS.ClA 𝒲) (c':SMS.ClA matrixSub_16)
include h c c'
omit c c' in
/-- 将FMS.rank化为积 -/
theorem matSub11 (_c:SMS.ClA 𝒲) (_c':SMS.ClA matrixSub_16) {S:M.Sub ι} (hS:S ∈ 𝒲 ι) {U:M.Sub Unit} (hU:U ∈ matrixSub_16 Unit) :
    FMS.rank (M := M) (S ⊓ U.pow ι) = FMS.rank S*FMS.rank U := by
  rw [← singleIdSubmSys, h S hS U hU]
/-- 核对isUnitGtElim与交相等 -/
theorem sms22 (v:Matrix ι κ R) {V:κ → M.Sub Unit} (hV: ∀ i, V i ∈ 𝒲 Unit) {U:M.Sub Unit}
    (hU:U ∈ matrixSub_16 Unit):SMS.Sub.isUnitGtElim v (fun i => V i ⊓ U) = SMS.Sub.isUnitGtElim v V ⊓ U.pow ι := by
  rw [SMS.Sub.sub17, SMS.Sub.sub17, SMS.Sub.prodSubmsId5]
  generalize (fun j (p:Unit × κ) => v j p.2:Matrix ι (Unit × κ) R) = t
  have hS := c.prodSubms hV
  refine aEqB4 (le_inf (SMS.Sub.monoE t inf_le_left)
    ((SMS.Sub.monoE t inf_le_right).trans (SMS.Sub.arMemLe t U))) ?_
  have h₁ := rankMapKer (M := M) t (SMS.Sub.pi V ⊓ U.pow _)
  rw [inf_right_comm, h.matSub11 c c' hS hU, h.matSub11 c c' (c.inf _ hS _ (c.comap t _ (c.bot ι))) hU,
    rankMapKer t (SMS.Sub.pi V)] at h₁
  rw [h.matSub11 c c' (c.map t _ hS) hU]
  linarith
/-- 由matSub11推得subBot -/
private theorem subBot:SublatBotTopIciData (L := M.Sub Unit) c.iffLinIndepSubm c'.iffLinIndepSubm :=
  ⟨c.bot _, c.top _, c'.bot _, c'.top _, fun U hU V hV => by
    simpa only [SMS.Sub.nId, subCardEq] using h.matSub11 c c' hU hV⟩
variable {y y' z z':M.F} (hm:M.mass = 1) (hy: ∀ a, y.step a ∈ 𝒲 Unit) (hz: ∀ a, z.step a ∈ matrixSub_16 Unit)
include hm hy hz
omit hm in
/-- 将L2F.rankMeas化为和 -/
theorem prod7 (hy': ∀ a, y'.step a ∈ 𝒲 Unit) (hz': ∀ a, z'.step a ∈ matrixSub_16 Unit) :
    L2F.rankMeas (APF.RMA.box y z) (APF.RMA.box y' z') = ((L2F.rankMeas y y').prod (L2F.rankMeas z z')).map fun p => p.1+p.2 :=
  (h.subBot c c').prod7 hy hz hy' hz'
/-- 把幂化为和 -/
theorem dist29 (hy': ∀ a, y'.step a ∈ 𝒲 Unit) (hz': ∀ a, z'.step a ∈ matrixSub_16 Unit)
    (h0:y.mom1 = y'.mom1):dist (APF.RMA.box y z) (APF.RMA.box y' z')^2 = dist y y'^2+dist z z'^2 :=
  (h.subBot c c').dist29 hy hz hy' hz' hm h0
end FMS.Indep
/-- 验证高斯模型的M.Indep -/
theorem IndepMultiply.pEqZero {N:Type} [CoordAlph N] [DecidableEq N] {K:Type} [Field K] {M:FMS.{u} K}
    {Q:PathP N → Prop} {F:PathP N → M.F} (h:IndepMultiply Q F) {I I':Finset N} (hd:Disjoint I I') :
    M.Indep (fun ι _ => {S | SMS.GeneratedBy (stepSubspsOn Q F I) ι S}) fun ι _ => {S | SMS.GeneratedBy (stepSubspsOn Q F I') ι S} :=
  fun S hS T hT => h I I' hd S T hS hT
end APF
end
end

/- P.M83657 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
open SMS SMS.Sub
variable {R:Type} [CommRing R] {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 属于(S.rectProd T).1的判据 -/
theorem SMS.Sub.singleIff {M:SMS.{u} R} {S:M.Sub ι} {T:M.Sub κ} {x:ι × κ → M.W} :
    x ∈ (S.rectProd T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr smsIff (sysActIff.trans ?_)
  rw [arAct10 Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact smsIff
namespace SMS.ClA
variable {M:SMS.{u} R} {𝒲: ∀ (ι:Type) [Fintype ι], Set (M.Sub ι)} (c:SMS.ClA 𝒲)
include c
/-- 化简得⊤∈𝒲 ι -/
theorem cone10 (ι:Type) [Fintype ι]: ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0:Matrix ι ι R) _ (c.bot ι)
/-- 改写得U.pow ι∈𝒲 ι -/
theorem comapLinMap {U:M.Sub Unit} (h:U ∈ 𝒲 Unit):U.pow ι ∈ 𝒲 ι := by
  rw [powEqReal]
  exact Finset.inf_induction (c.cone10 ι) c.inf fun _ _ => c.comap _ _ h
end SMS.ClA
namespace FMS
variable {M:FMS.{u} R} {𝒲 matrixSub_16: ∀ (ι:Type) [Fintype ι], Set (M.Sub ι)}
namespace Indep
variable (h:M.Indep 𝒲 matrixSub_16) (c:SMS.ClA 𝒲) (c':SMS.ClA matrixSub_16)
include h c c'
/-- 用交与并展开交 -/
theorem supLeInfLeInfRightEq {S S':M.Sub ι} (hS:S ∈ 𝒲 ι) (hS':S' ∈ 𝒲 ι) {U:M.Sub Unit} (hU:U ∈ matrixSub_16 Unit) :
    (S ⊔ S') ⊓ U.pow ι = S ⊓ U.pow ι ⊔ S' ⊓ U.pow ι := by
  refine (aEqB4 (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)) ?_).symm
  have h₁ := rankinf (S ⊓ U.pow ι) (S' ⊓ U.pow ι)
  rw [← inf_inf_distrib_right, h.matSub11 c c' hS hU, h.matSub11 c c' hS' hU,
    h.matSub11 c c' (c.inf _ hS _ hS') hU] at h₁
  rw [h.matSub11 c c' (c.sup _ hS _ hS') hU, eq_sub_of_add_eq h₁, eq_sub_of_add_eq (rankinf S S')]
  exact le_of_eq (by ring)
/-- 线性组合，把交化为映射 -/
theorem leInfMonoIdEq (t:Matrix κ ι R) {S:M.Sub ι} (hS:S ∈ 𝒲 ι) {U:M.Sub Unit} (hU:U ∈ matrixSub_16 Unit) :
    S.map t ⊓ U.pow κ = (S ⊓ U.pow ι).map t := by
  refine (aEqB4 (le_inf (monoE t inf_le_left) ((monoE t inf_le_right).trans (arMemLe t U)))
    ?_).symm
  have h₁ := rankMapKer t (S ⊓ U.pow ι)
  rw [inf_right_comm, h.matSub11 c c' hS hU,
    h.matSub11 c c' (c.inf _ hS _ (c.comap t _ (c.bot κ))) hU, rankMapKer t S] at h₁
  rw [h.matSub11 c c' (c.map t _ hS) hU]
  linarith
end Indep
/-- 环化简，将rank化为和 -/
theorem comapEqSub5 (t:Matrix κ ι R) (B:M.Sub κ):rank (M := M) (B.comap t) =
    rank (M := M) ((⊤ : M.Sub ι).map t ⊓ B)+(rank (⊤ : M.Sub ι)-rank (M := M) ((⊤ : M.Sub ι).map t)) := by
  rw [rankMapKer t (B.comap t), comapEqSub, inf_eq_right.2 (monotoneSetoid t bot_le), rankMapKer t ⊤, top_inf_eq]
  ring
namespace AntiD
variable (C:M.AntiD)
/-- 用条件集定义sub113 -/
def sub113 (𝒲: ∀ (ι:Type) [Fintype ι], Set (M.Sub ι)) (ι:Type) [Fintype ι]:Set (C.grA.Sub ι) :=
  {X | ∃ S:Fin C.n → M.Sub ι, (∀ j, S j ∈ 𝒲 ι) ∧ X = C.framePre S}
/-- 用条件集定义sub118 -/
def sub118 (𝒲: ∀ (ι:Type) [Fintype ι], Set (M.Sub ι)) (ι:Type) [Fintype ι]:Set (C.grA.Sub ι) :=
  {X | ∃ S ∈ 𝒲 ι, X = C.sub32 ι S}
variable {C}
/-- 推出C.oneLeVal j S∈𝒲 ι -/
theorem stepMem3 (c:SMS.ClA 𝒲) (hC: ∀ j, C.c j ∈ 𝒲 Unit) (j:Fin C.n) {S:M.Sub ι} (hS:S ∈ 𝒲 ι) :
    C.oneLeVal j S ∈ 𝒲 ι := c.sup _ (c.inf _ hS _ (c.comapLinMap (hC _))) _ (c.comapLinMap (hC _))
/-- 按定义得SMS.ClA (C.sub113 𝒲) -/
theorem smsCl2 (c:SMS.ClA 𝒲) (hC: ∀ j, C.c j ∈ 𝒲 Unit):SMS.ClA (C.sub113 𝒲) where
  bot ι _ := ⟨fun _ => ⊥, fun _ => c.bot ι, (C.frameEqBot fun _ => bot_le).symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.inf _ (stepMem3 c hC j (hS j)) _ (stepMem3 c hC j (hS' j)), C.framePreE S S'⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.sup _ (stepMem3 c hC j (hS j)) _ (stepMem3 c hC j (hS' j)), C.framePre5 S S'⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.map t _ (c.inf _ (hS j) _ (c.comapLinMap (hC _))), C.framePre6 t S⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.comap t _ (stepMem3 c hC j (hS j)), C.framePre8 t S⟩
/-- 逐点，把rectProd化为并 -/
theorem single8 (j:Fin C.n) (S:M.Sub ι) (T:M.Sub κ) :
    (C.oneLeVal j S).rectProd (C.oneLeVal j T) = (C.oneLeVal j S).rectProd T ⊔ C.low (ι × κ) j := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨h₁, h₂⟩ := singleIff.1 hx
    choose y hy z hz e using fun i => addIff3.1 (h₂ i)
    refine addIff3.2 ⟨fun p => y p.1 p.2, singleIff.2 ⟨fun k => ?_, fun i => (hy i).1⟩, fun p => z p.1 p.2,
      evalSm3.2 fun p => evalSm3.1 (hz p.1) p.2, funext fun p => congrFun (e p.1) p.2⟩
    have:(fun i => y i k) = (fun i => x (i, k))-fun i => z i k :=
      funext fun i => eq_sub_of_add_eq (congrFun (e i) k)
    rw [this]
    exact Submodule.sub_mem _ (h₁ k) (C.lowBd4 j S (evalSm3.2 fun i => evalSm3.1 (hz i) k))
  · obtain ⟨h₁, h₂⟩ := singleIff.1 hx
    exact singleIff.2 ⟨h₁, fun i => (le_sup_left:_ ≤ C.oneLeVal j T)
      ⟨h₂ i, evalSm3.2 fun k => evalSm3.1 (C.supLeInfLeRightLe j S (h₁ k)) i⟩⟩
  · exact singleIff.2 ⟨fun k => C.lowBd4 j S (evalSm3.2 fun i => evalSm3.1 hx (i, k)),
      fun i => C.lowBd4 j T (evalSm3.2 fun k => evalSm3.1 hx (i, k))⟩
/-- 把交化为rectProd -/
theorem singleEqLow (j:Fin C.n) (S:M.Sub ι) (T:M.Sub κ) :
    (C.oneLeVal j S).rectProd T ⊓ C.low (ι × κ) j = (C.low ι j).rectProd T := aEqB fun x => by
  simp only [iffIff, singleIff]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨fun k => evalSm3.2 fun i => evalSm3.1 h₂ (i, k), h₁.2⟩, fun ⟨h₁, h₂⟩ =>
    ⟨⟨fun k => C.lowBd4 j S (h₁ k), h₂⟩, evalSm3.2 fun p => evalSm3.1 (h₁ p.2) p.1⟩⟩
/-- 把rectProd化为C.framePre -/
theorem framePre12 (S:Fin C.n → M.Sub ι) (T:M.Sub κ) :
    (C.framePre S).rectProd (C.sub32 κ T) = C.framePre fun j => (C.oneLeVal j (S j)).rectProd T := C.gId6 fun x => by
  have e: ∀ j, C.oneLeVal j ((C.oneLeVal j (S j)).rectProd T) = (C.oneLeVal j (S j)).rectProd (C.oneLeVal j T) := fun j => by
    rw [single8, oneLeVal, inf_eq_left.2]
    exact fun y hy => evalSm3.2 fun p => evalSm3.1 (C.supLeInfLeRightLe j _ ((singleIff.1 hy).1 p.2)) p.1
  rw [framePre2, singleIff, frameIffMul]
  simp only [e, singleIff, forall_and]
  refine and_congr ?_ ?_ <;> rw [forall_comm]
  · exact forall_congr' fun k => C.frameIffMul (x := fun i => x (i, k))
  · exact forall_congr' fun i => C.frameIffMul (x := fun k => x (i, k))
variable (h:M.Indep 𝒲 matrixSub_16) (c:SMS.ClA 𝒲) (c':SMS.ClA matrixSub_16) (hC: ∀ j, C.c j ∈ 𝒲 Unit)
include h c hC
/-- 构造C.grA.Indep所需见证 -/
theorem indep18:C.grA.Indep (C.sub113 𝒲) (C.sub118 matrixSub_16) := by
  rintro ι κ _ _ _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
  rw [framePre12, frameLow, frameLow, botLe, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cellEqFIff, singleEqLow, inf_eq_left.2, h _ (stepMem3 c hC j (hS j)) _ hT, h _ (c.comapLinMap (hC _)) _ hT,
    sub_mul]
  exact fun y hy => evalSm3.2 fun p => evalSm3.1 (C.supLeInfLeRightLe j _ ((singleIff.1 hy).1 p.2)) p.1
include c'
/-- 逐点证sub32保持并 -/
theorem indepHSEq {S S':M.Sub ι} (hS:S ∈ matrixSub_16 ι) (hS':S' ∈ matrixSub_16 ι) :
    C.sub32 ι (S ⊔ S') = C.sub32 ι S ⊔ C.sub32 ι S' := by
  rw [framePre2, framePre2, framePre2, framePre5, ← framePre7]
  congr 1
  funext j
  rw [oneLeVal, oneLeVal, oneLeVal, Indep.supLeInfLeInfRightEq h.symm c' c hS hS' (hC _), sup_sup_distrib_right]
/-- 证明sub32保持交 -/
theorem monotoneInfLeEq2 {S S':M.Sub ι} (hS:S ∈ matrixSub_16 ι) (hS':S' ∈ matrixSub_16 ι) :
    C.sub32 ι (S ⊓ S') = C.sub32 ι S ⊓ C.sub32 ι S' := by
  refine aEqB4 ((C.sub32 ι).monotone.map_inf_le S S') ?_
  have h₁ := rankinf (C.sub32 ι S) (C.sub32 ι S')
  rw [← indepHSEq h c c' hC hS hS', botLe, botLe, botLe, ← rankinf S S'] at h₁
  rw [botLe]
  linarith
/-- 把C.sub32化为映射 -/
theorem indepInfAssocEq (t:Matrix κ ι R) {S:M.Sub ι} (hS:S ∈ matrixSub_16 ι) :
    C.sub32 κ (S.map t) = (C.sub32 ι S).map t := by
  rw [framePre2, framePre2, framePre6]
  refine C.framePre9 fun j => ?_
  rw [← Indep.leInfMonoIdEq h.symm c' c t hS (hC _), oneLeVal, oneLeVal, inf_assoc, inf_idem]
/-- 把C.sub32化为逆像 -/
theorem comapSm84 (t:Matrix κ ι R) {S:M.Sub κ} (hS:S ∈ matrixSub_16 κ) :
    C.sub32 ι (S.comap t) = (C.sub32 κ S).comap t := by
  refine aEqB4 (C.mapLeBd.le_comap t S) ?_
  rw [comapEqSub5, botLe, comapEqSub5, ← top26, ← indepInfAssocEq h c c' hC t (c'.cone10 ι),
    ← monotoneInfLeEq2 h c c' hC (c'.map t _ (c'.cone10 ι)) hS, botLe, botLe, botLe]
/-- 构造SMS.ClA所需见证 -/
theorem smsCl:SMS.ClA (C.sub118 matrixSub_16) where
  bot ι _ := ⟨⊥, c'.bot ι, C.bot25.symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.inf _ hS _ hS', (monotoneInfLeEq2 h c c' hC hS hS').symm⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.sup _ hS _ hS', (indepHSEq h c c' hC hS hS').symm⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.map t _ hS, (indepInfAssocEq h c c' hC t hS).symm⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.comap t _ hS, (comapSm84 h c c' hC t hS).symm⟩
/-- 用C.oneLeVal控制交 -/
theorem lowInfLeInfLeftLe (j:Fin C.n) {U V:M.Sub Unit} (hU:U ∈ 𝒲 Unit) (hV:V ∈ matrixSub_16 Unit) :
    C.oneLeVal j U ⊓ C.oneLeVal j V ≤ C.oneLeVal j (U ⊓ V) := by
  have h₁:C.oneLeVal j U ⊓ C.oneLeVal j V ≤ C.oneLeVal j U ⊓ V ⊔ C.low Unit j := by
    refine (inf_le_inf_left _ (sup_le_sup_right inf_le_left _:C.oneLeVal j V ≤ V ⊔ C.low Unit j)).trans ?_
    rw [inf_sup_assoc_of_le _ (C.lowBd4 j U)]
  have h₂ := h.supLeInfLeInfRightEq c c' (c.inf _ hU _ (c.comapLinMap (ι := Unit) (hC j.castSucc)))
    (c.comapLinMap (ι := Unit) (hC j.succ)) hV
  rw [nId V] at h₂
  refine h₁.trans (sup_le ?_ le_sup_right)
  rw [oneLeVal, h₂]
  exact sup_le_sup (inf_right_comm _ _ _).le inf_le_left
end AntiD
end FMS
end APF
end
end

/- P.M92440 -/
section
noncomputable section
namespace APF
namespace SdiffSdiff
/-- 高斯模型中有g ω n=ω n -/
theorem renamingEq {g:Equiv.Perm (SampSpace MAI)} {S:Finset MAI} (hg:Renaming g S) (ω:SampSpace MAI)
    {n:MAI} (hn:n ∉ S):g ω n = ω n := congrFun (hg.1 ω) ⟨n, hn⟩
/-- 逐点得coordPart I (g ω) ω -/
theorem valBd68 {g:Equiv.Perm (SampSpace MAI)} {S I:Finset MAI} (hg:Renaming g S)
    (hd:Disjoint S I) (ω:SampSpace MAI):coordPart I (g ω) ω :=
  funext fun n => renamingEq hg ω (Finset.disjoint_right.1 hd n.2)
/-- 分类得g (h ω) n=h (g ω) n -/
private theorem valBdEq2 {g h:Equiv.Perm (SampSpace MAI)} {S T:Finset MAI} (hg:Renaming g S)
    (hh:Renaming h T) (hd:Disjoint S T) (ω:SampSpace MAI) {n:MAI} (hn:n ∉ T) :
    g (h ω) n = h (g ω) n := by
  rw [renamingEq hh _ hn]
  by_cases hS:n ∈ S
  · exact congrFun (hg.2 _ _ (valBd68 hh hd.symm ω)) ⟨n, hS⟩
  · rw [renamingEq hg _ hS, renamingEq hg _ hS, renamingEq hh _ hn]
/-- 逐点得g*h=h*g -/
theorem mul242 {g h:Equiv.Perm (SampSpace MAI)} {S T:Finset MAI} (hg:Renaming g S)
    (hh:Renaming h T) (hd:Disjoint S T):g*h = h*g := by
  ext1 ω
  funext n
  by_cases hn:n ∈ T
  · exact (valBdEq2 hh hg hd.symm ω (Finset.disjoint_right.1 hd hn)).symm
  · exact valBdEq2 hg hh hd ω hn
/-- 改写得Renaming (s*g*s⁻¹) T' -/
theorem renamingI {s g:Equiv.Perm (SampSpace MAI)} {T T':Finset MAI} (hg:Renaming g T)
    (sin4:(coordPart T).move s = coordPart T') (hoff:(outsidePartL T).move s = outsidePartL T'):Renaming (s*g*s⁻¹) T' := by
  rw [Renaming, ← sin4, ← hoff]
  refine ⟨fun ω => ?_, fun ω ω' hω => ?_⟩
  · change outsidePartL T (s.symm (s (g (s.symm ω)))) (s.symm ω)
    rw [s.symm_apply_apply]
    exact hg.1 _
  · change coordPart T (s.symm (s (g (s.symm ω)))) (s.symm (s (g (s.symm ω'))))
    rw [s.symm_apply_apply, s.symm_apply_apply]
    exact hg.2 _ _ hω
/-- 逐点得coordPart J≤coordPart I -/
theorem valBdBd {I J:Finset MAI} (h:I ⊆ J):coordPart J ≤ coordPart I :=
  fun _ _ e => funext fun n => congrFun e ⟨n, h n.2⟩
/-- 比较adjLeSm在Z和Z'处 -/
theorem renamingLe {Z Z':SampPart MAI} (h:Z ≤ Z'):adjLeSm Z ≤ adjLeSm Z' := fun _ hg ω => h (hg ω)
variable (I I':Finset MAI)
/-- 用交定义mvPIffMat -/
def mvPIffMat (S:Finset MAI):Subgroup (renamingGroup MAI) :=
  adjLeSm (coordPart (I ∩ I')) ⊓ (sgEquiv7 (S \ (I \ I'))).subgroupOf (renamingGroup MAI)
variable {I I'}
/-- 按定义证属于mvPIffMat的判据 -/
theorem valBdIff3 {S:Finset MAI} {g:renamingGroup MAI} :
    g ∈ mvPIffMat I I' S ↔ g ∈ adjLeSm (coordPart (I ∩ I')) ∧ Renaming g.1 (S \ (I \ I')) := Iff.rfl
/-- 由单调性证mvPIffMat单调 -/
theorem monotone23:Monotone (mvPIffMat I I') := fun _ _ h _ hg =>
  valBdIff3.2 ⟨hg.1, (valBdIff3.1 hg).2.mono (Finset.sdiff_subset_sdiff_left _ h)⟩
/-- 分类时用adjLeSm控制mvPIffMat -/
theorem valBdBd6 (S:Finset MAI):mvPIffMat I I' S ≤ adjLeSm (coordPart I) := fun g hg ω => funext fun n => by
  obtain ⟨hstab, hEval4⟩ := valBdIff3.1 hg
  by_cases hn:n.1 ∈ I'
  · exact congrFun (hstab ω) ⟨n, Finset.mem_inter.2 ⟨n.2, hn⟩⟩
  · exact renamingEq hEval4 ω fun hS => (Finset.mem_sdiff.1 hS).2 (Finset.mem_sdiff.2 ⟨n.2, hn⟩)
/-- 选取s满足各项条件 -/
theorem sMemBd (S:Finset MAI) {g:renamingGroup MAI} (hg:g ∈ adjLeSm (coordPart (I ∩ I'))) :
    ∃ s:renamingGroup MAI, s ∈ adjLeSm (coordPart I') ∧ (∀ h ∈ mvPIffMat I I' S, s*h = h*s) ∧
      ∃ S', s*g*s⁻¹ ∈ mvPIffMat I I' S' := by
  obtain ⟨T, hT⟩ := g.2
  obtain ⟨σ, size, xE14, indepFunGt, supp⟩ := nId4 (I \ I') (I' ∪ S ∪ T)
  obtain ⟨s, hs, -, homMove⟩ := renamingEqBd σ (fun n => congrArg (· + 2) (size n)) _ supp
  have hDisjoint6: ∀ {B}, B ⊆ I' ∪ S ∪ T → Disjoint ((I \ I').image σ) B := fun hB =>
    indepFunGt.mono_right (hB.trans Finset.subset_union_left)
  have comapBdL:(⟨s, _, hs⟩:renamingGroup MAI) ∈ adjLeSm (coordPart I') := valBd68 hs <|
    Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint,
      hDisjoint6 (Finset.subset_union_left.trans Finset.subset_union_left)⟩
  refine ⟨⟨s, _, hs⟩, comapBdL, fun h hh => Subtype.ext ?_, T.image σ, valBdIff3.2 ⟨?_, ?_⟩⟩
  · refine mul242 hs (valBdIff3.1 hh).2 (Finset.disjoint_union_left.2 ⟨Finset.disjoint_sdiff, hDisjoint6 ?_⟩)
    exact Finset.sdiff_subset.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  · have wideA := renamingLe (valBdBd (Finset.inter_subset_right (s₁ := I))) comapBdL
    exact mul_mem (mul_mem wideA hg) (inv_mem wideA)
  · have hDisjointEqDisjointLeft_2:Disjoint (T.image σ) (I \ I') := Finset.disjoint_left.2 fun n hn hJA => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hn
      have back:σ (σ t) = t := congrArg (fun τ:Equiv.Perm MAI => τ t) xE14
      exact Finset.disjoint_left.1 (hDisjoint6 Finset.subset_union_right) (Finset.mem_image.2 ⟨_, hJA, back⟩) ht
    rw [Finset.sdiff_eq_self_of_disjoint hDisjointEqDisjointLeft_2]
    exact renamingI hT (homMove T).1 (homMove T).2
end SdiffSdiff
end APF
end
end

/- P.M19020 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 SdiffSdiff
universe u
variable {X:Type} [MetricSpace X] [CAT0 X] [MulAction (renamingGroup MAI) X] [IsIsometricSMul (renamingGroup MAI) X]
/-- 通过fixedPoints构造aE16 -/
abbrev aE16 (X:Type) [MulAction (renamingGroup MAI) X] (Z:SampPart MAI):Set X := MulAction.fixedPoints (adjLeSm Z) X
omit [MetricSpace X] [CAT0 X] [IsIsometricSMul (renamingGroup MAI) X] in
/-- 属于fixedPoints的判据 -/
private theorem mulActIff {H:Subgroup (renamingGroup MAI)} {p:X} :
    p ∈ MulAction.fixedPoints H X ↔ ∀ g ∈ H, g • p = p := ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g.1 g.2⟩
omit [MetricSpace X] [CAT0 X] [IsIsometricSMul (renamingGroup MAI) X] in
/-- fixedPoints包含于fixedPoints -/
private theorem mulInc {H H':Subgroup (renamingGroup MAI)} (h:H ≤ H') :
    MulAction.fixedPoints H' X ⊆ MulAction.fixedPoints H X :=
  fun _ hp => mulActIff.2 fun g hg => mulActIff.1 hp g (h hg)
/-- 构造ClNonemp所需见证 -/
private theorem mulFixPoints2 (h:(MulAction.fixedPoints (renamingGroup MAI) X).Nonempty) (H:Subgroup (renamingGroup MAI)) :
    ClNonemp (MulAction.fixedPoints H X) :=
  have:IsIsometricSMul H X := ⟨fun g => isometry_smul X g.1⟩
  mulFixPoints (h.imp fun _ hp g => hp g.1)
/-- 证明proj与数乘相容 -/
private theorem proj14 {K K':Set X} (hK:ClNonemp K) (g:renamingGroup MAI) (e: ∀ y, g • y ∈ K' ↔ y ∈ K)
    (p:X):proj K' (g • p) = g • proj K p := by
  have image:(g • ·) '' K = K' := by
    ext y
    exact ⟨fun ⟨z, hz, hy⟩ => hy ▸ (e z).2 hz, fun hy => ⟨g⁻¹ • y, (e _).1 (by simpa using hy), by simp⟩⟩
  rw [← image]
  exact (proj5 (isometry_smul X g) hK p).symm
/-- 把数乘化为投影 -/
private theorem proj11 (h:(MulAction.fixedPoints (renamingGroup MAI) X).Nonempty) {H:Subgroup (renamingGroup MAI)}
    {s:renamingGroup MAI} (comm: ∀ g ∈ H, s*g = g*s) {p:X} (hp:s • p = p) :
    s • proj (MulAction.fixedPoints H X) p = proj (MulAction.fixedPoints H X) p := by
  rw [← proj14 (K' := MulAction.fixedPoints H X) (mulFixPoints2 h H) s, hp]
  intro y
  refine mulActIff.trans (.trans (forall₂_congr fun g hg => ?_) mulActIff.symm)
  rw [← mul_smul, ← comm g hg, mul_smul, smul_left_cancel_iff]
omit [CAT0 X] in
/-- 推出dist (g•q) q≤4*dist q'' q -/
private theorem distBd54 {g s:renamingGroup MAI} {q q'':X} (hq:(s*g*s⁻¹) • q = q) (hs:s • q'' = q'') :
    dist (g • q) q ≤ 4*dist q'' q := by
  have opTgt:dist (s • q) q ≤ 2*dist q'' q := by
    have triA := dist_triangle (s • q) (s • q'') q
    rw [dist_smul, dist_comm q q'', hs] at triA
    linarith
  have first:dist (s • g • q) q = dist (s • q) q :=
    calc dist (s • g • q) q = dist ((s*g*s⁻¹) • s • q) ((s*g*s⁻¹) • q) := by
          rw [hq]; simp [mul_smul]
      _ = dist (s • q) q := dist_smul _ _ _
  have triA := dist_triangle (s • g • q) q (s • q)
  rw [dist_smul, first, dist_comm q] at triA
  linarith
/-- 改写证投影属于aE16 -/
private theorem projA2 (h:(MulAction.fixedPoints (renamingGroup MAI) X).Nonempty) {I I':Finset MAI} {p:X}
    (hp:p ∈ aE16 X (coordPart I')) :
    proj (⋂ S, MulAction.fixedPoints (mvPIffMat I I' S) X) p ∈ aE16 X (coordPart (I ∩ I')) := by
  have ne:(⋂ S, MulAction.fixedPoints (mvPIffMat I I' S) X).Nonempty :=
    h.imp fun _ hy => Set.mem_iInter.2 fun _ g => hy g.1
  have cc := fun S => mulFixPoints2 h (mvPIffMat I I' S)
  have lim := tendstoGtProj cc (fun _ _ le => mulInc (monotone23 le)) ne p
  have mem := Set.mem_iInter.1 (projMem (ClNonemp.memInter cc ne) p)
  refine mulActIff.2 fun g hg => dist_le_zero.1 ?_
  have zero := (tendsto_iff_dist_tendsto_zero.1 lim).const_mul 4
  rw [mul_zero] at zero
  refine ge_of_tendsto' zero fun S => ?_
  obtain ⟨s, comapBdL, comm, S', conj⟩ := sMemBd S hg
  exact distBd54 (mulActIff.1 (mem S') _ conj) (proj11 h comm (mulActIff.1 hp s comapBdL))
/-- 核对fixedPoints对投影的影响 -/
theorem proj13 (h:(MulAction.fixedPoints (renamingGroup MAI) X).Nonempty)
    (I I':Finset MAI) (p:X) (hp:p ∈ MulAction.fixedPoints (adjLeSm (coordPart I')) X) :
    proj (MulAction.fixedPoints (adjLeSm (coordPart I)) X) p =
      proj (MulAction.fixedPoints (adjLeSm (coordPart (I ∩ I'))) X) p := by
  have small:aE16 X (coordPart (I ∩ I')) ⊆ aE16 X (coordPart I) :=
    mulInc (renamingLe (valBdBd Finset.inter_subset_left))
  have largeAux:aE16 X (coordPart I) ⊆ ⋂ S, MulAction.fixedPoints (mvPIffMat I I' S) X :=
    Set.subset_iInter fun S => mulInc (valBdBd6 S)
  have cc := ClNonemp.memInter (fun S => mulFixPoints2 h (mvPIffMat I I' S)) ((mulFixPoints2 h _).ne.mono largeAux)
  have mem := projA2 (I := I) h hp
  rw [proj4 (mulFixPoints2 h _) cc largeAux (small mem),
    proj4 (mulFixPoints2 h _) cc (small.trans largeAux) mem]
/-- 推出ClNonemp (aE16 X Z) -/
theorem aE37 (h:(MulAction.fixedPoints (renamingGroup MAI) X).Nonempty) (Z:SampPart MAI):ClNonemp (aE16 X Z) :=
  mulFixPoints2 h _
omit [MetricSpace X] [CAT0 X] [IsIsometricSMul (renamingGroup MAI) X] in
/-- 推出aE16 X Z'⊆aE16 X Z -/
theorem aInc {Z Z':SampPart MAI} (h:Z ≤ Z'):aE16 X Z' ⊆ aE16 X Z := mulInc (renamingLe h)
omit [MetricSpace X] [CAT0 X] [IsIsometricSMul (renamingGroup MAI) X] in
/-- 用外延性求aE16的值 -/
theorem aEqAct:aE16 X (coordPart ∅) = MulAction.fixedPoints (renamingGroup MAI) X :=
  Set.ext fun _ => ⟨fun H g => H ⟨g, fun _ => funext fun n => absurd n.2 (Finset.notMem_empty _)⟩, fun H g => H g.1⟩
/-- 双向比较，将交写作aE16值 -/
theorem aE4 (h:(MulAction.fixedPoints (renamingGroup MAI) X).Nonempty) (I I':Finset MAI) :
    aE16 X (coordPart I) ∩ aE16 X (coordPart I') = aE16 X (coordPart (I ∩ I')) := by
  refine Set.Subset.antisymm (fun p hp => ?_) (Set.subset_inter
    (aInc (valBdBd Finset.inter_subset_left)) (aInc (valBdBd Finset.inter_subset_right)))
  rw [← projEqX (aE37 h _) hp.1, proj13 h I I' p hp.2]
  exact projMem (aE37 h _) p
/-- 把距离界分成两段 -/
theorem distBd114 (h:(MulAction.fixedPoints (renamingGroup MAI) X).Nonempty) (I I':Finset MAI) (p:X) :
    dist p (proj (aE16 X (coordPart (I ∩ I'))) p)^2 ≤
      dist p (proj (aE16 X (coordPart I)) p)^2+dist p (proj (aE16 X (coordPart I')) p)^2 :=
  distBd178 (K := fun I => aE16 X (coordPart I))
    ⟨fun _ => aE37 h _, aE4 h,
      fun S T y hy => (proj13 h S T y hy).symm ▸ projMem (aE37 h _) y⟩ p I I'
/-- 推出dist p (proj (aE16 X Z) p)≤r -/
theorem distLeR5 (h:(MulAction.fixedPoints (renamingGroup MAI) X).Nonempty) (Z:SampPart MAI) (p:X) (r:ℝ)
    (hr: ∀ g ∈ adjLeSm Z, dist (g • p) p ≤ r):dist p (proj (aE16 X Z) p) ≤ r := by
  have:IsIsometricSMul (adjLeSm Z) X := ⟨fun g => isometry_smul X g.1⟩
  obtain ⟨y, hy, hd⟩ := distLeR (G := adjLeSm Z) p r fun g => hr g.1 g.2
  exact (distBd14 (aE37 h Z) p hy).trans (dist_comm y p ▸ hd)
end APF
end
end

/- P.M12605 -/
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace APF.ResGeo
variable {Γ Δ Θ:Type}
/-- 选取g满足Renaming -/
theorem conj {Z Z':MSS → Γ} {I:Finset MAI} (h:DependsOn Z (I:Set MAI)) (h':DependsOn Z' (I:Set MAI))
    (hl:SameLaw Z Z'): ∃ g:MixRen, Renaming g.1 I ∧ moveVar g Z = Z' := by
  obtain ⟨g, hg, e⟩ := algNumsEqConj I Z Z' (dependsIffInr.1 h) (dependsIffInr.1 h') fun a => by
    have l := hl a
    rw [smUnivEq (ExpDep.dependsOn3 h (ExpDep.dependsGt Z (· = a))),
      smUnivEq (ExpDep.dependsOn3 h' (ExpDep.dependsGt Z' (· = a))), sz3, sz3, ContDifferentiable.degMinpoly, ContDifferentiable.degMinpoly,
      div_left_inj₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_inj] at l
    unfold univFilter27
    convert l
  exact ⟨⟨g, I, hg⟩, hg, funext fun ω => by simpa using (e (g.symm ω)).symm⟩
/-- 选取g使moveVar g Z=Z' -/
theorem conj' {Z Z':MSS → Γ} (h:Loc Z) (h':Loc Z') (hl:SameLaw Z Z'): ∃ g:MixRen, moveVar g Z = Z' :=
  let ⟨_, hI, hI'⟩ := ExpDep.exDependsOn h h'
  (conj hI hI' hl).imp fun _ => And.right
namespace ExpDep
/-- 逐点证使moveVar g Z与Y相等 -/
theorem residualEqLog {Z Y:MSS → Γ} {Z' Y':MSS → Δ} (h:Loc (pairV Z Z')) (h':Loc (pairV Y Y'))
    (hl:SameLaw (pairV Z Z') (pairV Y Y')): ∃ g:MixRen, moveVar g Z = Y ∧ moveVar g Z' = Y' :=
  (conj' h h' hl).imp fun _ e =>
    ⟨funext fun ω => congrArg Prod.fst (congrFun e ω), funext fun ω => congrArg Prod.snd (congrFun e ω)⟩
open Classical in
/-- 选取置换实现degMinpoly等式 -/
theorem sub182 {X:Type} [Fintype X] (f f':X → Γ): ∃ (e:Equiv.Perm X) (A:Set Γ),
    ContDifferentiable.degMinpoly (fun x => f x ≠ f' (e x)) = ContDifferentiable.degMinpoly (fun x => f x ∈ A)-ContDifferentiable.degMinpoly fun x => f' x ∈ A := by
  let D:Equiv.Perm X → Finset X := fun e => Finset.univ.filter fun x => f x ≠ f' (e x)
  have mem: ∀ e x, x ∈ D e ↔ f x ≠ f' (e x) := fun e x => by simp [D]
  obtain ⟨e, he⟩ := Finite.exists_min fun e => (D e).card
  have key: ∀ x ∈ D e, ∀ y ∈ D e, f' (e x) ≠ f y := fun x hx y hy eq => by
    refine (he (e*Equiv.swap x y)).not_gt (Finset.card_lt_card ⟨fun z hz => ?_, fun sub => ?_⟩)
    · by_cases hzx:z = x
      · exact hzx ▸ hx
      by_cases hzy:z = y
      · exact hzy ▸ hy
      rwa [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy, ← mem] at hz
    · have := sub hy
      rw [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_right] at this
      exact this eq.symm
  refine ⟨e, f '' D e, ?_⟩
  have split:(Finset.univ.filter fun x => f x ∈ f '' D e) =
      D e ∪ Finset.univ.filter fun x => f' (e x) ∈ f '' D e := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter_univ]
    by_cases hx:x ∈ D e
    · exact iff_of_true ⟨x, hx, rfl⟩ (Or.inl hx)
    · rw [or_iff_right hx, not_not.1 ((mem e x).not.1 hx)]
  have disjointSpan:Disjoint (D e) (Finset.univ.filter fun x => f' (e x) ∈ f '' D e) :=
    Finset.disjoint_left.2 fun x hx hx' =>
      let ⟨y, hy, eq⟩ := (Finset.mem_filter.1 hx').2
      key x hx y hy eq.symm
  rw [← unfoldCongrGt e fun x => f' x ∈ f '' D e, eq_sub_iff_add_eq]
  unfold ContDifferentiable.degMinpoly
  rw [← add_div, ← Nat.cast_add]
  congr 2
  convert (Finset.card_union_of_disjoint disjointSpan).symm.trans (congrArg Finset.card split.symm)
end ExpDep
/-- 选取g控制eventProb -/
theorem renamingBd {Z Z':MSS → Γ} {I:Finset MAI} (h:DependsOn Z (I:Set MAI))
    (h':DependsOn Z' (I:Set MAI)) {ε:ℝ}
    (hl: ∀ A:Set Γ, eventProb (fun ω => Z ω ∈ A)-eventProb (fun ω => Z' ω ∈ A) ≤ ε) :
    ∃ g:MixRen, Renaming g.1 I ∧ eventProb (fun ω => moveVar g Z ω ≠ Z' ω) ≤ ε := by
  obtain ⟨e, A, he⟩ := ExpDep.sub182 (fun x => Z (extendZero I x)) fun x => Z' (extendZero I x)
  obtain ⟨g, hg, act⟩ := move8 I e
  let g':MixRen := ⟨g, I, hg⟩
  have dep:DependsOn (fun ω => Z ω ≠ Z' (g ω)) (I:Set MAI) := fun ω ω' eq =>
    congrArg₂ (· ≠ ·) (h eq) (h' (ElimH.valBdIff.1 (hg.2 _ _ (ElimH.valBdIff.2 eq))))
  have move:(fun ω => moveVar g' Z ω ≠ Z' ω) = moveVar g' fun ω => Z ω ≠ Z' (g ω) := funext fun ω => by simp [g']
  refine ⟨g', hg, le_trans (le_of_eq ?_) (hl A)⟩
  rw [move, locE2 g' ⟨I, dep⟩, smUnivEq dep, smUnivEq (ExpDep.dependsOn3 h (ExpDep.dependsGt Z (· ∈ A))),
    smUnivEq (ExpDep.dependsOn3 h' (ExpDep.dependsGt Z' (· ∈ A))), sz3, sz3, sz3, ← he]
  refine congrArg ContDifferentiable.degMinpoly (funext fun x => ?_)
  have:smSz I (g (extendZero I x)) = e x := (funext (act _)).trans (congrArg e (ExpDep.smSzEqX I x))
  rw [← ExpDep.smSzE h' (g _), this]
/-- 按定义证使moveVar g Z与Z相等 -/
theorem locE5 [Fintype Γ] {E:MSS → Γ} {Z:MSS → Δ} (hE:LocU E) (h:Indep E Z) (e:Δ → Γ ≃ Γ) :
    ∃ g:MixRen, moveVar g E = (fun ω => e (Z ω) (E ω)) ∧ moveVar g Z = Z :=
  let ⟨hu, hi⟩ := h.mvPDvdEval hE e
  ExpDep.residualEqLog (h.1.evalEqZero h.2.1) (hi.1.evalEqZero hi.2.1) (ExpDep.extIffHE h hi (ExpDep.bothA hE hu) fun _ => rfl)
/-- 逐点得moveVar g Z=Z -/
theorem Renaming.zId2 {g:MixRen} {I J:Finset MAI} (h:Renaming g.1 I) (hd:Disjoint I J) {Z:MSS → Γ}
    (hZImpl:DependsOn Z (J:Set MAI)):moveVar g Z = Z :=
  funext fun ω => hZImpl fun n hn => ElimH.iffElim.1 (h.fderivE.1 ω) n (Finset.disjoint_right.1 hd hn)
namespace ExpDep
/-- 展开证核对equivPerm7与ω相等 -/
theorem equivPermE (τ:ℕ → Equiv.Perm ℕ) (ω:MSS) (n:MAI):(equivPerm7 τ).symm ω n = ω (equivPerm4 τ n) := rfl
/-- 用外延性证明symmEqEquivEq -/
theorem symmEqEquivEq {τ:ℕ → Equiv.Perm ℕ} (inv: ∀ n, equivPerm4 τ (equivPerm4 τ n) = n):(equivPerm7 τ).symm = equivPerm7 τ := by
  have: ∀ k m, (τ k).symm m = τ k m := fun k m =>
    (τ k).symm_apply_eq.2 (congrArg Prod.snd (inv (k, m))).symm
  exact Equiv.ext fun ω => funext fun n =>
    congrArg (fun m:ℕ => (show Fin (n.1+2) from ω (n.1, m))) (this n.1 n.2).symm
/-- 反证得Renaming (equivPerm7 τ) S -/
theorem renaming3 {τ:ℕ → Equiv.Perm ℕ} (inv: ∀ n, equivPerm4 τ (equivPerm4 τ n) = n) {S:Finset MAI}
    (fix: ∀ n ∉ S, equivPerm4 τ n = n):Renaming (equivPerm7 τ) S := by
  rw [← symmEqEquivEq inv]
  refine ⟨fun ω => ElimH.iffElim.2 fun n hn => ?_, fun ω ω' e => ElimH.valBdIff.2 fun n hn => ?_⟩
  · exact congrArg (fun m:ℕ => (show Fin (n.1+2) from ω (n.1, m))) (congrArg Prod.snd (fix n hn))
  · refine ElimH.valBdIff.1 e (equivPerm4 τ n) (by_contra fun hn' => hn' ?_)
    rwa [← fix _ hn', inv]
end ExpDep
/-- 推出Renaming g.1 (I ∪ I')∧g*g=1 -/
theorem EquivPermH.renaming {g:MixRen} {I I':Finset MAI} (h:EquivPermH g I I'):Renaming g.1 (I ∪ I') ∧ g*g = 1 := by
  obtain ⟨τ, hg, inv, -, fix⟩ := h
  refine ⟨hg ▸ ExpDep.renaming3 inv fun n hn => ?_, Subtype.ext (Equiv.ext fun ω => ?_)⟩
  · rw [Finset.mem_union, not_or] at hn
    exact fix n hn.1 hn.2
  · change g.1 (g.1 ω) = ω
    rw [hg]
    nth_rw 1 [← ExpDep.symmEqEquivEq inv]
    exact (equivPerm7 τ).symm_apply_apply ω
/-- 选取g满足EquivPermH -/
theorem exDisjoint (I J:Finset MAI): ∃ (g:MixRen) (I':Finset MAI), Disjoint I' (I ∪ J) ∧ EquivPermH g I I' := by
  obtain ⟨σ, size, sq, disjointSpan, fix⟩ := nId4 I J
  have inv: ∀ n, σ (σ n) = n := fun n => congrArg (fun p:Equiv.Perm MAI => p n) sq
  have pair: ∀ n:MAI, ((n.1, (σ n).2):MAI) = σ n := fun n => Prod.ext (size n).symm rfl
  let τ:ℕ → Equiv.Perm ℕ := fun k => Function.Involutive.toPerm (fun m => (σ (k, m)).2) fun m =>
    (congrArg (fun n => (σ n).2) (pair (k, m))).trans (congrArg Prod.snd (inv (k, m)))
  have hτ:equivPerm4 τ = σ := funext pair
  have inv': ∀ n, equivPerm4 τ (equivPerm4 τ n) = n := hτ ▸ inv
  refine ⟨⟨equivPerm7 τ, _, ExpDep.renaming3 inv' (hτ ▸ fix)⟩, I.image σ, Finset.union_comm J I ▸ disjointSpan,
    τ, rfl, inv', by rw [hτ], fun n hn hn' => ?_⟩
  rw [hτ]
  exact fix n fun h => (Finset.mem_union.1 h).elim hn hn'
/-- 用image推出DependsOn -/
theorem EquivPermH.dependsOn4 {g:MixRen} {I I' J:Finset MAI} (h:EquivPermH g I I') (hJA:Disjoint J (I ∪ I')) {Z:MSS → Γ}
    (hZImpl:DependsOn Z ((J ∪ I:Finset MAI):Set MAI)) :
    DependsOn (moveVar g Z) ((J ∪ I':Finset MAI):Set MAI) := by
  obtain ⟨τ, hg, -, image, fix⟩ := h
  intro ω ω' e
  refine hZImpl fun n hn => ?_
  rw [hg, ExpDep.equivPermE, ExpDep.equivPermE]
  refine e (equivPerm4 τ n) (Finset.mem_union.2 ((Finset.mem_union.1 hn).imp (fun hn => ?_) fun hn => ?_))
  · have := Finset.disjoint_left.1 hJA hn
    rw [Finset.mem_union, not_or] at this
    rwa [fix n this.1 this.2]
  · exact image ▸ Finset.mem_image_of_mem _ hn
namespace ExpDep
/-- 选取g满足DependsOn -/
theorem exDisjointDepends {Z:MSS → Γ} (h:Loc Z) (J:Finset MAI) :
    ∃ (g:MixRen) (I':Finset MAI), Disjoint J I' ∧ DependsOn (moveVar g Z) (I':Set MAI) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, I', hd, hg⟩ := exDisjoint I J
  refine ⟨g, I', (hd.mono_right Finset.subset_union_right).symm, ?_⟩
  simpa using hg.dependsOn4 (J := ∅) (Finset.disjoint_empty_left _) (Z := Z) (by simpa using hI)
end ExpDep
/-- 选取g满足DependsOn -/
theorem MutuallyIndep.pairwiseGtDisjoint {σ:Type} [Fintype σ] {Γ:σ → Type} {Z: ∀ α, MSS → Γ α} (h:MutuallyIndep Z) :
    ∃ (g:MixRen) (I:σ → Finset MAI), Pairwise (fun α β => Disjoint (I α) (I β)) ∧
      ∀ α, DependsOn (moveVar g (Z α)) (I α:Set MAI) := by
  obtain ⟨I, hI⟩ := Loc.prodSubms h.1
  let c:σ → ℕ := fun α => Fintype.equivFin σ α
  have inj:Function.Injective c := Fin.val_injective.comp (Fintype.equivFin σ).injective
  choose k valBd2 _ _ using fun α => move5 (c α) I
  have disjointSpan:Pairwise fun α β => Disjoint (I.image (MAI.supId (c α))) (I.image (MAI.supId (c β))) := fun α β ne =>
    Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨m', -, e⟩ := Finset.mem_image.1 hn'
      exact ne (inj (MAI.supIff e).1).symm
  have dep: ∀ α, DependsOn (moveVar (k α) (Z α)) (I.image (MAI.supId (c α)):Finset MAI) := fun α => by
    rw [dependsIffInr, SampPart.IsSuppOn, ← valBd2 α, setoidEqInr, SampPart.moveIff]
    exact dependsIffInr.1 fun _ _ e => congrFun (hI e) α
  have ind := ExpDep.keyInd dep disjointSpan
  obtain ⟨g, hg⟩ := conj' (Loc.prodSubms h.1) (Loc.prodSubms ind.1) fun a => by
    simp only [funext_iff]
    rw [h.2, ind.2]
    exact Finset.prod_congr rfl fun α _ => (ExpDep.locA6 (h.1 α) (k α) (a α)).symm
  refine ⟨g, _, disjointSpan, fun α => ?_⟩
  have:moveVar g (Z α) = moveVar (k α) (Z α) := funext fun ω => congrFun (congrFun hg ω) α
  exact this ▸ dep α
end APF.ResGeo
end
end

/- P.M70893 -/
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace APF.ResGeo
variable {Γ Δ Θ:Type}
namespace ExpDep
/-- 用Setoid.ker刻画Is -/
theorem setoidIff {J:Finset MAI} {E:MSS → Γ}:(InrD.cardLeMul J).Is E ↔ Setoid.ker E = coordPart J := Iff.rfl
/-- E (J:Set MAI)满足DependsOn -/
theorem dependsOn2 {J:Finset MAI} {E:MSS → Γ} (h:(InrD.cardLeMul J).Is E):DependsOn E (J:Set MAI) :=
  dependsIffInr.2 (setoidIff.1 h).ge
/-- 化简得LocU E -/
theorem injInjective [Fintype Γ] {J:Finset MAI} {E:MSS → Γ} (h:(InrD.cardLeMul J).Is E)
    (card:Fintype.card (SzCarrier2 J) = Fintype.card Γ):LocU E := by
  have inj:Function.Injective fun x => E (extendZero J x) := fun x y e => by
    have:coordPart J (extendZero J x) (extendZero J y) := (setoidIff.1 h).le e
    exact (smSzEqX J x).symm.trans (Eq.trans this (smSzEqX J y))
  have := smIndep (smSz4 J) (Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj, card⟩))
  simpa only [Equiv.ofBijective_apply, smSzE (dependsOn2 h)] using this
/-- 将card值化为q -/
theorem cardEqQ {q:ℕ} (hq:2 ≤ q) (l:ℕ):Fintype.card (SzCarrier2 {coordIdx q l}) = q := by
  rw [Fintype.card_pi, Finset.prod_coe_sort {coordIdx q l} fun n => Fintype.card (Fin (CoordAlph.size n)),
    Finset.prod_singleton, Fintype.card_fin]
  exact Nat.sub_add_cancel hq
/-- 选取有限集满足Disjoint -/
theorem disjointEqQ (I:Finset MAI) {q:ℕ} (hq:0 < q) :
    ∃ J:Finset MAI, Disjoint I J ∧ Fintype.card (SzCarrier2 J) = q := by
  rcases (Nat.succ_le_of_lt hq).eq_or_lt with rfl | hq
  · exact ⟨∅, Finset.disjoint_empty_right I, by simp⟩
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (I.image Prod.snd)
  exact ⟨{coordIdx q l}, Finset.disjoint_singleton_right.2 fun h => hl (Finset.mem_image_of_mem Prod.snd h),
    cardEqQ hq l⟩
end ExpDep
/-- 选取函数E满足Disjoint -/
theorem finsuppE (Γ:Type) [Fintype Γ] [Nonempty Γ] (I:Finset MAI) :
    ∃ (E:MSS → Γ) (J:Finset MAI), Disjoint I J ∧ LocU E ∧ (InrD.cardLeMul J).Is E := by
  obtain ⟨J, hd, card⟩ := ExpDep.disjointEqQ I (Fintype.card_pos (α := Γ))
  let e := Fintype.equivOfCardEq card
  exact ⟨fun ω => e (smSz J ω), J, hd, ExpDep.smIndep (smSz4 J) e, Setoid.ext fun _ _ => e.injective.eq_iff⟩
/-- 选取E使LocU E∧Indep E Z -/
theorem isRatLeSqrt (Γ:Type) [Fintype Γ] [Nonempty Γ] {Z:MSS → Δ} (h:Loc Z) :
    ∃ E:MSS → Γ, LocU E ∧ Indep E Z :=
  let ⟨I, hI⟩ := h
  let ⟨E, _, hd, hE, hJA⟩ := finsuppE Γ I
  ⟨E, hE, indepA (ExpDep.dependsOn2 hJA) hI hd.symm⟩
namespace ExpDep
/-- 由card_subtype推得mul570 -/
theorem mul570 {X:Type} [Fintype X] (p q:X → Prop) [Fintype {x // p x}] [Nonempty {x // p x}] :
    ContDifferentiable.degMinpoly (fun x:{x // p x} => q x)*ContDifferentiable.degMinpoly p = ContDifferentiable.degMinpoly fun x => q x ∧ p x := by
  classical
  have pos:(Fintype.card {x // p x}:ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  unfold ContDifferentiable.degMinpoly
  rw [← Fintype.card_subtype p, div_mul_div_cancel₀ pos]
  congr 2
  exact Finset.card_bij (fun x _ => x.1) (fun x hx => by simpa [x.2] using hx) (fun _ _ _ _ => Subtype.ext)
    fun x hx => by simpa [and_comm] using hx
/-- 选取函数φ满足Disjoint -/
theorem disjointE {Z':MSS → Δ} {E:MSS → Θ} (h':Loc Z') (hE:Loc E) (I:Finset MAI) :
    ∃ (φ:Set.range E → MSS → Δ) (J:Finset MAI), Disjoint I J ∧ (∀ e, DependsOn (φ e) (J:Set MAI)) ∧
      ∀ e z, eventProb (fun ω => φ e ω = z)*eventProb (fun ω => E ω = e) = eventProb fun ω => Z' ω = z ∧ E ω = e := by
  classical
  obtain ⟨K, hK', hK⟩ := exDependsOn h' hE
  have := hE.finFldRange.fintype
  let fib:Set.range E → Type := fun e => {x:SzCarrier2 K // E (extendZero K x) = e}
  have: ∀ e, Nonempty (fib e) := fun ⟨_, ω, e⟩ => ⟨⟨smSz K ω, (smSzE hK ω).trans e⟩⟩
  obtain ⟨T, J, hd, hT, hJA⟩ := finsuppE (∀ e, fib e) I
  refine ⟨fun e ω => Z' (extendZero K (T ω e).1), J, hd,
    fun e => dependsOn3 (dependsOn2 hJA) (dependsGt T fun t => Z' (extendZero K (t e).1)), fun e z => ?_⟩
  rw [filterUnivGt ((iffIndep (E := fun e ω => T ω e)).1 hT |>.1 e) fun x => Z' (extendZero K x.1) = z,
    smUnivEq (dependsOn3 hK (dependsGt E (· = e.1))),
    smUnivEq (I := K) fun ω ω' eq => congrArg₂ (fun a b => a = z ∧ b = e.1) (hK' eq) (hK eq)]
  exact mul570 (fun x => E (extendZero K x) = e) fun x => Z' (extendZero K x) = z
end ExpDep
/-- 选取g满足Disjoint -/
theorem CondallyIndep.algNumsEqConj {Z:MSS → Γ} {Z':MSS → Δ} {E:MSS → Θ} (h:CondallyIndep Z Z' E) (hE:DetBy E Z)
    {I:Finset MAI} (hI:DependsOn Z (I:Set MAI)): ∃ (g:MixRen) (I₁:Finset MAI), Disjoint I I₁ ∧
      moveVar g Z = Z ∧ DetBy (moveVar g Z') (pairV E (smSz I₁)) := by
  obtain ⟨hZImpl, hZ', hNormLeMul, cond⟩ := h
  obtain ⟨φ, J, hd, dep, law⟩ := ExpDep.disjointE hZ' hNormLeMul I
  let Y:MSS → Δ := fun ω => φ ⟨E ω, ω, rfl⟩ ω
  have hY:DetBy Y (pairV E (smSz J)) := fun ω ω' e => by
    have e₁:(⟨E ω, ω, rfl⟩:Set.range E) = ⟨E ω', ω', rfl⟩ := Subtype.ext (congrArg Prod.fst e)
    simp only [Y, e₁]
    exact dep _ (ElimH.valBdIff.1 (congrArg Prod.snd e))
  have statement_eq_proof_type:SameLaw (pairV Z Z') (pairV Z Y) := fun ⟨c, z⟩ => by
    simp only [Prod.mk.injEq]
    by_cases hc: ∃ dim29, Z dim29 = c
    swap
    · rw [ExpDep.valEqZero26 fun ω hω => hc ⟨ω, hω.1⟩, ExpDep.valEqZero26 fun ω hω => hc ⟨ω, hω.1⟩]
    obtain ⟨dim29, rfl⟩ := hc
    have e₁:eventProb (fun ω => Z ω = Z dim29 ∧ Z' ω = z) = eventProb fun ω => Z ω = Z dim29 ∧ Z' ω = z ∧ E ω = E dim29 :=
      ExpDep.propextSmEq fun ω => and_congr_right fun e => (and_iff_left (hE _ _ e)).symm
    have e₂:eventProb (fun ω => Z ω = Z dim29 ∧ E ω = E dim29) = eventProb fun ω => Z ω = Z dim29 :=
      ExpDep.propextSmEq fun ω => and_iff_left_of_imp (hE _ _)
    have e₃:eventProb (fun ω => Z ω = Z dim29 ∧ Y ω = z) = eventProb fun ω => Z ω = Z dim29 ∧ φ ⟨E dim29, dim29, rfl⟩ ω = z :=
      ExpDep.propextSmEq fun ω => and_congr_right fun e => by
        have:(⟨E ω, ω, rfl⟩:Set.range E) = ⟨E dim29, dim29, rfl⟩ := Subtype.ext (hE _ _ e)
        simp only [Y, this]
    refine mul_right_cancel₀ (ExpDep.valPos22 (A := fun ω => E ω = E dim29) (hNormLeMul.comp (· = E dim29)) rfl).ne' ?_
    rw [e₁, cond, e₂, e₃, (indepA hI (dep _) hd).2.2, mul_assoc, law]
  obtain ⟨g, hg, hg'⟩ := ExpDep.residualEqLog (hZImpl.evalEqZero hZ') (hZImpl.evalEqZero ((hNormLeMul.evalEqZero (ExpDep.locSmSz J)).rootConjecture hY)) statement_eq_proof_type
  exact ⟨g, J, hd, hg, hg' ▸ hY⟩
namespace ExpDep
/-- 推出(B.move g).Is (moveVar g Z) -/
theorem moveLoc {B:InrD} {Z:MSS → Γ} (h:B.Is Z) (g:MixRen):(B.move g).Is (moveVar g Z) :=
  congrArg (SampPart.move g.1) h
/-- 核验高斯模型中的move -/
theorem moveLoc2 {B:InrD} {Z:MSS → Γ} (h:B.SetoidKer Z) (g:MixRen):(B.move g).SetoidKer (moveVar g Z) :=
  ElimH.monotoneInr g.1 h
/-- 构造moveLoc3的见证 -/
theorem moveLoc3 {B:InrD} {Z:MSS → Γ} (h:B.LocSetoid Z) (g:MixRen):(B.move g).LocSetoid (moveVar g Z) :=
  ⟨h.1.locA g, ElimH.monotoneInr g.1 h.2⟩
/-- 将逆元写作InrD.cardLeMul值 -/
theorem move10 (B:InrD):B.move B.g⁻¹ = InrD.cardLeMul B.I := by
  rw [InrD.move, inv_mul_cancel, InrD.cardLeMul]
/-- 推出(InrD.cardLeMul I).LocSetoid Z -/
theorem elimRight {I J:Finset MAI} (hd:Disjoint I J) {Z:MSS → Γ} (h:DependsOn Z (J:Set MAI)) :
    (InrD.cardLeMul I).LocSetoid Z :=
  ⟨⟨J, h⟩, fun _ _ e => h fun n hn => ElimH.iffElim.1 e n (Finset.disjoint_right.1 hd hn)⟩
/-- 将outsidePartL化为交 -/
theorem valBd29 {I J:Finset MAI} (hd:Disjoint I J):outsidePartL I = coordPart J ⊓ outsidePartL (I ∪ J) := by
  refine le_antisymm (le_inf ?_ (ElimH.hnLeA Finset.subset_union_left)) ?_
  · exact fun _ _ e => ElimH.valBdIff.2 fun n hn => ElimH.iffElim.1 e n (Finset.disjoint_right.1 hd hn)
  · rw [← Finset.union_sdiff_cancel_left hd]
    simpa using ElimH.hnSdiffLe (I := I) (I' := I ∪ J)
/-- 逐点证使move与outsidePartL相等 -/
theorem locEqMove [Fintype Γ] {I J:Finset MAI} (hd:Disjoint I J) {X Y:MSS → Γ}
    (hX:(InrD.cardLeMul I).Is X) (hY:(InrD.cardLeMul J).Is Y) (eqv51:LocU X) (setoid20:LocU Y) :
    ∃ g:MixRen, moveVar g Y = X ∧ (outsidePartL J).move g.1 = outsidePartL I := by
  have dX := dependsOn2 hX
  have detLaw := dependsOn2 hY
  have ind := indepA dX detLaw hd
  obtain ⟨g, suppAlg, hg⟩ := conj (Finset.union_comm J I ▸ dependsOnA detLaw dX) (dependsOnA dX detLaw)
    (extIffHE ind.symm ind (bothA setoid20 eqv51) (bothA eqv51 setoid20))
  have hXY:moveVar g X = Y := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), ?_⟩
  rw [valBd29 hd.symm, SampPart.move7, Finset.union_comm J I, suppAlg.valBdE.2, ← setoidIff.1 hX, ← setoidEqInr, hXY,
    setoidIff.1 hY, ← valBd29 hd]
/-- 改写证使moveVar g Y与X相等 -/
theorem locEqMove2 [Fintype Γ] {B B':InrD} {X Y:MSS → Γ} (hX:B.Is X) (hY:B'.Is Y) (eqv51:LocU X)
    (setoid20:LocU Y): ∃ g:MixRen, moveVar g Y = X ∧ (B'.move g).evalEqFderiv = B.evalEqFderiv := by
  have:Nonempty Γ := ⟨X 0⟩
  obtain ⟨E, J, hd, sub14, hE⟩ := finsuppE Γ (B.I ∪ B'.I)
  rw [Finset.disjoint_union_left] at hd
  obtain ⟨g, hg, cg⟩ := locEqMove hd.1 (move10 B ▸ moveLoc hX B.g⁻¹) hE (eqv51.locA _) sub14
  obtain ⟨k, hk, mat23⟩ := locEqMove hd.2.symm hE (move10 B' ▸ moveLoc hY B'.g⁻¹) sub14 (setoid20.locA _)
  refine ⟨B.g*(g*(k*B'.g⁻¹)), ?_, ?_⟩
  · rw [loc4, loc4, loc4, hk, hg, zE4]
  · change SampPart.move B.g.1 (SampPart.move g.1 (SampPart.move k.1 (B'.move B'.g⁻¹).evalEqFderiv)) = _
    rw [move10]
    exact congrArg (SampPart.move B.g.1) ((congrArg (SampPart.move g.1) mat23).trans cg)
/-- 用外延性，将coordPart化为交 -/
theorem valBdE3 (I J:Finset MAI):coordPart (I ∪ J) = coordPart I ⊓ coordPart J :=
  Setoid.ext fun _ _ => by
    simp only [Setoid.inf_iff_and, ElimH.valBdIff, Finset.forall_mem_union]
end ExpDep
/-- 选取B满足B.SetoidKer -/
theorem Indep.rangeE {Z:MSS → Γ} {Z':MSS → Δ} (h:Indep Z Z'): ∃ B:InrD, B.SetoidKer Z ∧ B.LocSetoid Z' := by
  obtain ⟨I, hI⟩ := h.1
  obtain ⟨k, J, hd, hJA⟩ := ExpDep.exDisjointDepends h.2.1 I
  have ind := indepA hI hJA hd
  obtain ⟨g, hg, hg'⟩ := ExpDep.residualEqLog (ind.1.evalEqZero ind.2.1) (h.1.evalEqZero h.2.1)
    (ExpDep.extIffHE ind h (fun _ => rfl) (ExpDep.locA6 h.2.1 k))
  have on:(InrD.cardLeMul I).SetoidKer Z := dependsIffInr.1 hI
  exact ⟨(InrD.cardLeMul I).move g, hg ▸ ExpDep.moveLoc2 on g, hg' ▸ ExpDep.moveLoc3 (ExpDep.elimRight hd hJA) g⟩
/-- 选取B满足B.LocSetoid -/
theorem LocU.rangeE [Fintype Γ] {E:MSS → Γ} {Z:MSS → Δ} (hE:LocU E) (h:Indep E Z) :
    ∃ B:InrD, B.Is E ∧ B.LocSetoid Z := by
  have:Nonempty Γ := ⟨E 0⟩
  obtain ⟨I, hI⟩ := h.2.1
  obtain ⟨E₀, J, hd, u₀, hJA⟩ := finsuppE Γ I
  have ind := indepA (ExpDep.dependsOn2 hJA) hI hd.symm
  obtain ⟨g, hg, hg'⟩ := ExpDep.residualEqLog (ind.1.evalEqZero ind.2.1) (h.1.evalEqZero h.2.1)
    (ExpDep.extIffHE ind h (ExpDep.bothA u₀ hE) fun _ => rfl)
  exact ⟨(InrD.cardLeMul J).move g, hg ▸ ExpDep.moveLoc hJA g, hg' ▸ ExpDep.moveLoc3 (ExpDep.elimRight hd.symm hI) g⟩
/-- 选取B₁满足B₁.Is -/
theorem InrD.fEqCoeff [Fintype Γ] [Fintype Δ] {B:InrD} {E:MSS → Γ} {E':MSS → Δ} (h:B.Is (pairV E E'))
    (hu:LocU (pairV E E')): ∃ B₁ B₂, B.ArH B₁ B₂ ∧ B₁.Is E ∧ B₂.Is E' := by
  have:Nonempty Γ := ⟨E 0⟩
  have:Nonempty Δ := ⟨E' 0⟩
  obtain ⟨Y, J, -, setoid20, hY⟩ := finsuppE Γ ∅
  obtain ⟨Y', J', hd, hHYFinsuppId, hY'⟩ := finsuppE Δ J
  have hUnionEqBy_2:(InrD.cardLeMul (J ∪ J')).Is (pairV Y Y') := by
    rw [ExpDep.setoidIff, ExpDep.valBdE3, ← ExpDep.setoidIff.1 hY, ← ExpDep.setoidIff.1 hY']
    exact Setoid.ext fun _ _ => Prod.ext_iff
  obtain ⟨g, hg, evalEqFderiv⟩ := ExpDep.locEqMove2 h hUnionEqBy_2 hu
    (indepIff.2 ⟨setoid20, hHYFinsuppId, indepA (ExpDep.dependsOn2 hY) (ExpDep.dependsOn2 hY') hd⟩)
  have e:moveVar g Y = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have e':moveVar g Y' = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  exact ⟨⟨g, J⟩, ⟨g, J'⟩, ⟨g, J, J', hd, rfl, rfl, rfl, rfl, h.symm.trans (hg ▸ ExpDep.moveLoc hUnionEqBy_2 g), evalEqFderiv.symm⟩,
    e ▸ ExpDep.moveLoc hY g, e' ▸ ExpDep.moveLoc hY' g⟩
/-- 高斯模型中有Loc Z -/
theorem InrD.Is.detLog {B:InrD} {Z:MSS → Γ} (h:B.Is Z):Loc Z :=
  ((ExpDep.locSmSz B.I).locA B.g).rootConjecture fun _ _ e => Eq.ge h e
/-- 由valBdIff推得coordAuxL -/
theorem coordAuxL {q:ℕ} (hq:2 ≤ q) (l:ℕ):(InrD.cardLeMul {coordIdx q l}).Is (coordVar q l) := by
  have lt: ∀ ω:MSS, (ω (coordIdx q l):ℕ) < q := fun ω => (ω (coordIdx q l)).2.trans_eq (Nat.sub_add_cancel hq)
  refine ExpDep.setoidIff.2 (Setoid.ext fun ω ω' => ?_)
  rw [ElimH.valBdIff, Setoid.ker_def, coordVar, coordVar, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω),
    Nat.mod_eq_of_lt (lt ω'), Fin.val_inj]
  simp
/-- 构造LocU所需见证 -/
theorem coordGt {q:ℕ} [NeZero q] (hq:2 ≤ q) {σ:Type} [Fintype σ] [DecidableEq σ] (i:σ ↪ ℕ) :
    LocU fun ω α => coordVar q (i α) ω :=
  iffIndep.2 ⟨fun _ => ExpDep.injInjective (coordAuxL hq _) ((ExpDep.cardEqQ hq _).trans (ZMod.card q).symm),
    ExpDep.keyInd (fun α => ExpDep.dependsOn2 (coordAuxL hq (i α))) fun _ _ ne =>
      Finset.disjoint_singleton.2 fun e => ne (i.injective (congrArg Prod.snd e))⟩
/-- 逐点证使moveVar与E α相等 -/
theorem InrD.mvPEqSz {q:ℕ} [NeZero q] (hq:2 ≤ q) {σ:Type} [Fintype σ] [DecidableEq σ] {B:InrD}
    {E:σ → MSS → ZMod q} (hB:B.Is fun ω α => E α ω) (hE:LocU fun ω α => E α ω) (i:σ ↪ ℕ) :
    ∃ g:MixRen, (∀ α, moveVar g (coordVar q (i α)) = E α) ∧
      (InrD.mk g (Finset.univ.image fun α => coordIdx q (i α))).evalEqFderiv = B.evalEqFderiv := by
  have names:(InrD.cardLeMul (Finset.univ.image fun α => coordIdx q (i α))).Is fun ω α => coordVar q (i α) ω := by
    refine ExpDep.setoidIff.2 (Setoid.ext fun ω ω' => ?_)
    rw [ElimH.valBdIff, Finset.forall_mem_image, Setoid.ker_def, funext_iff]
    refine forall_congr' fun α => ?_
    have := Setoid.ext_iff.1 (ExpDep.setoidIff.1 (coordAuxL hq (i α))) ω ω'
    rw [ElimH.valBdIff] at this
    simpa using this
  obtain ⟨g, hg, evalEqFderiv⟩ := ExpDep.locEqMove2 hB names hE (coordGt hq i)
  exact ⟨g, fun α => funext fun ω => congrFun (congrFun hg ω) α, evalEqFderiv⟩
end APF.ResGeo
end
end

/- P.M33230 -/
section
open Set
noncomputable section
namespace APF.RenamingLeBotIff
open PathP
variable {N:Type} [CoordAlph N] [DecidableEq N] {I I' D:Finset N} {x x' y y':PathP N} {Y Y':SampPart N}
/-- 由partEnt构造coneMemNe -/
def coneMemNe (I:Finset N) (x:PathP N) (t:ℝ):ℝ := partEnt I (x.restrict I t)
/-- 把x.entQuantile化为sSup3 -/
theorem sSup7 (x:PathP N) (I:Finset N):x.entQuantile I = sSup3 (coneMemNe I x) := rfl
/-- 构造AntiPf所需见证 -/
theorem valBd32 (h:x.IsFilOn I):AntiPf (partEnt I (coordPart I)) (coneMemNe I x) where
  anti _ _ st := quotientSoundLe I (monotone16 h st)
  left t := (h.left t).imp fun _ opTgt => ⟨opTgt.1, fun s hs => by rw [coneMemNe, coneMemNe, PathP.restrict, opTgt.2 s hs, PathP.restrict]⟩
  low := h.low.imp fun a ha t ht => by
    rw [coneMemNe, PathP.restrict, le_bot_iff.1 ((h.mono ht).trans_eq ha), bot_sup_eq]
  high := h.high.imp fun b hb t ht => by
    rw [coneMemNe, PathP.restrict, top_le_iff.1 (hb.ge.trans (h.mono ht)), top_sup_eq, topEqZero2]
/-- 由几乎处处相等替换积分 -/
theorem valBdE17 {u v:ℝ → ℝ} (h: ∀ r ∈ Ioc 0 (partEnt I (coordPart I)), u r = v r) :
    ∫ r in (0:ℝ)..partEnt I (coordPart I), u r = ∫ r in (0:ℝ)..partEnt I (coordPart I), v r :=
  intervalIntegral.integral_congr_ae (.of_forall fun r hr => h r (by rwa [uIoc_of_le (valNonneg43 _ _)] at hr))
section CoeffH
variable {r:ℝ}
/-- 把entQuantile化为积 -/
theorem evalIffEqMul4 (x:PathP N) {ξ:ℝ} (hξ:0 < ξ) (r:ℝ):(x.dilate ξ).entQuantile I r = ξ*x.entQuantile I r := by
  rw [PathP.entQuantile, PathP.entQuantile, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, inv_mul_eq_div]
  rfl
/-- 把entQuantile化为和 -/
theorem liftEqAdd (h:x.IsFilOn I) (ϱ:ℝ) (hr:r ∈ Ioc 0 (partEnt I (coordPart I))) :
    (x.lift ϱ I).entQuantile I r = ϱ+x.entQuantile I r :=
  sSupEqA (e := coneMemNe I (x.lift ϱ I)) fun t => by
    rw [coneMemNe, liftEqSub, ← sub_le_iff_le_add', sSup7, (valBd32 h).sSupIff hr, coneMemNe]
/-- 分类得x.entQuantile I r=a -/
theorem aE64 {a:ℝ} (h: ∀ t, x.restrict I t = if t ≤ a then coordPart I else ⊤)
    (hr:r ∈ Ioc 0 (partEnt I (coordPart I))):x.entQuantile I r = a :=
  sSupEqA (e := coneMemNe I x) fun t => by
    rw [coneMemNe, h]
    split_ifs with ht
    · exact iff_of_true hr.2 ht
    · exact iff_of_false (by rw [topEqZero2]; exact hr.1.not_ge) ht
/-- 核对entQuantile与partEnt相等 -/
theorem iffTrueZeroLeOneLe (h:Y.IsSuppOn I) (hr:r ∈ Ioc 0 (partEnt I (coordPart I))) :
    (F Y).entQuantile I r = if r ≤ partEnt I Y then 1 else 0 :=
  sSupEqA (e := coneMemNe I (F Y)) fun t => by
    rw [coneMemNe, valBd11 h]
    split_ifs with h₀ hY h₁ hY h₁
    · exact iff_of_true hr.2 (h₀.trans zero_le_one)
    · exact iff_of_true hr.2 h₀
    · exact iff_of_true ‹_› ‹_›
    · exact iff_of_false ‹_› ‹_›
    · exact iff_of_false (by rw [topEqZero2]; exact hr.1.not_ge) ‹_›
    · exact iff_of_false (by rw [topEqZero2]; exact hr.1.not_ge) ‹_›
/-- 将entQuantile写作x.entQuantile值 -/
theorem move20 {g:Equiv.Perm (SampSpace N)} (hg:Renaming g I):(x.move g).entQuantile I = x.entQuantile I := by
  funext r
  simp only [PathP.entQuantile, move23 hg, (hg.move11 (sr69 x I _)).2]
end CoeffH
/-- 改写证entProfilePair为零 -/
theorem evalIffEqZero2 (x:PathP N):entProfilePair I x PathP.zero = 0 := by
  rw [entProfilePair, valBdE17 (v := fun _ => 0) fun r hr => by rw [aE64 evalIffEqBd hr, mul_zero],
    intervalIntegral.integral_zero]
/-- 分类求entProfilePair的值 -/
theorem srIocEq (h:Y.IsSuppOn I) (le:Y ≤ Y'):entProfilePair I (F Y) (F Y') = partEnt I Y' := by
  have h':Y'.IsSuppOn I := h.trans le
  have val: ∀ r ∈ Ioc 0 (partEnt I (coordPart I)), (F Y).entQuantile I r*(F Y').entQuantile I r =
      indicator {r | r ≤ partEnt I Y'} (fun _ => (1:ℝ)) r := fun r hr => by
    rw [iffTrueZeroLeOneLe h hr, iffTrueZeroLeOneLe h' hr, indicator_apply]
    by_cases hr':r ≤ partEnt I Y'
    · simp [hr', hr'.trans (quotientSoundLe I le)]
    · simp [hr']
  rw [entProfilePair, valBdE17 val, intervalIntegral.integral_indicator ⟨valNonneg43 _ _, quotientSoundLe I h'⟩]
  simp
/-- 将coneMemNe化为和 -/
theorem unionEqAdd6 (h:x.IsFilOn I) (h':x'.IsFilOn I') (hd:Disjoint I I') (t:ℝ) :
    coneMemNe (I ∪ I') (x.add x') t = coneMemNe I x t+coneMemNe I' x' t := by
  rw [coneMemNe, union6 h h' hd, unionEqAdd2 hd (sr69 _ _ _) (sr69 _ _ _), coneMemNe, coneMemNe]
/-- 将entProfilePair化为和 -/
theorem unionEqAdd3 (h:x.IsFilOn I) (h':x'.IsFilOn I') (hd:Disjoint I I') :
    entProfilePair (I ∪ I') (x.add x') (x.add x') = entProfilePair I x x+entProfilePair I' x' x' :=
  (valBd32 h).sSupE6 (valBd32 h') (valBd32 (h.add h' hd)) (unionEqAdd6 h h' hd)
/-- 用x'.restrict I t控制限制 -/
theorem iteEqLeftEqRightLe (h:x.IsFilOn I) (h':x'.IsFilOn I) (hd:Disjoint I D) (hc:OnChain (I ∪ D) x x')
    (hD:partEnt D (coordPart D) ≠ 0) {s t:ℝ} (hs:s ≤ 0) (ht: ¬t ≤ 0):x.restrict I s ≤ x'.restrict I t := by
  have comp := hc.2.2 s t
  rw [unionEqEvalIff h hd, unionEqEvalIff h' hd, evalIffEqBd, evalIffEqBd, ite_eq_left hs, ite_eq_right ht, inf_top_eq] at comp
  rcases comp with le | le
  · exact yLeZ (sr69 _ _ _) (sr69 _ _ _) hd le
  · have top: ⊤ ≤ coordPart D := yLeZ le_top le_rfl hd.symm
      (inf_le_right.trans ((sr69 x' I t).trans (le.trans inf_le_right)))
    exact absurd (by rw [top_le_iff.1 top, topEqZero2]) hD
omit [DecidableEq N] in
/-- 高斯模型中有OnChain I x' x -/
theorem moreA (h:OnChain I x x'):OnChain I x' x := ⟨h.2.1, h.1, fun s t => (h.2.2 t s).symm⟩
/-- I ∪ D换成I不改变entProfilePair -/
theorem union13 (h:x.IsFilOn I) (h':x'.IsFilOn I) (hd:Disjoint I D) (hc:OnChain (I ∪ D) x x') :
    entProfilePair (I ∪ D) x x' = entProfilePair I x x' := by
  have hEvalIff7:(PathP.zero:PathP N).IsFilOn D := evalIff6
  have more: ∀ {y:PathP N}, y.IsFilOn I → ∀ t, coneMemNe (I ∪ D) y t = coneMemNe I y t+coneMemNe D PathP.zero t := fun hy t => by
    rw [← unionEqAdd6 hy hEvalIff7 hd, aevalIffEqX]
  have drop: ∀ t, coneMemNe D (PathP.zero:PathP N) t = if t ≤ 0 then partEnt D (coordPart D) else 0 := fun t => by
    rw [coneMemNe, evalIffEqBd, apply_ite (partEnt D), topEqZero2]
  rw [← add_zero (entProfilePair I x x'), ← evalIffEqZero2 (I := D) PathP.zero]
  refine (AntiPf.sSup5 (valBd32 h) (valBd32 h') (valBd32 hEvalIff7) (valBd32 hEvalIff7) (valBd32 hc.1)
    (valBd32 hc.2.1) fun s t => ?_ :)
  have pos := valNonneg43 D (coordPart D)
  rw [more h, more h', drop, drop]
  by_cases hD:partEnt D (coordPart D) = 0
  · simp [hD]
  split_ifs with hs ht ht
  · rw [min_self, min_add_add_right]
  · have le:coneMemNe I x' t ≤ coneMemNe I x s := quotientSoundLe I (iteEqLeftEqRightLe h h' hd hc hD hs ht)
    rw [min_eq_right le, min_eq_right pos, min_eq_right (add_le_add le pos)]
  · have le:coneMemNe I x s ≤ coneMemNe I x' t := quotientSoundLe I (iteEqLeftEqRightLe h' h hd (moreA hc) hD ht hs)
    rw [min_eq_left le, min_eq_left pos, min_eq_left (add_le_add le pos)]
  · rw [min_self, min_add_add_right]
/-- I'换成I不改变entProfilePair -/
theorem unionUnionEq (h:x.IsFilOn I) (h':x'.IsFilOn I) (le:I ⊆ I') (hc:OnChain I' x x') :
    entProfilePair I' x x' = entProfilePair I x x' := by
  rw [← Finset.union_sdiff_of_subset le] at hc ⊢
  exact union13 h h' Finset.disjoint_sdiff hc
omit [DecidableEq N] in
/-- 高斯模型中有OnChain I x x -/
theorem leImp (h:x.IsFilOn I):OnChain I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun st => monotone16 h st) fun existsSubalgebraIsAlgebraic => monotone16 h existsSubalgebraIsAlgebraic⟩
/-- 逐点得x=PathP.zero -/
theorem xEqEvalIff (h:x.IsFilOn I) (h₀:entProfilePair I x x = 0):x = PathP.zero := by
  obtain ⟨above, below⟩ := (valBd32 h).intervalLeLe h₀
  funext t
  rw [ElimH.evalIffEqBot]
  split_ifs with ht
  · rw [h.neg t ht, ← yE13 (Y := coordPart I) le_rfl (sr69 x I t) (below t ht).ge, valEqBot]
  · rw [← supEqLeftPosEq h (not_le.1 ht)]
    exact yE13 (sr69 x I t) le_top ((above t (not_le.1 ht)).trans (topEqZero2 I).symm).le
end APF.RenamingLeBotIff
end
end

/- P.M92063 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
variable {N:Type} [CoordAlph N] [DecidableEq N]
namespace PathP
open RenamingLeBotIff
variable {I I':Finset N} {x x' y:PathP N}
omit [DecidableEq N] in
/-- 高斯模型中有OnChain I x' x -/
theorem OnChain.symm (h:OnChain I x x'):OnChain I x' x := moreA h
/-- 构造OnChain所需见证 -/
theorem IsFilOn.evalIff_13 (h:x.IsFilOn I) {ξ finIdx:ℝ} (hξ:0 < ξ) (hAevalIffEval:0 < finIdx) :
    OnChain I (x.dilate ξ) (x.dilate finIdx) :=
  ⟨h.evalIff hξ, h.evalIff hAevalIffEval, fun _ _ => (leImp h).2.2 _ _⟩
/-- 推出OnChain I x zero -/
theorem IsFilOn.evalIff18 (h:x.IsFilOn I):OnChain I x zero :=
  ⟨h, evalIff6, fun s t => evalIffEqBd (I := I) t ▸ yLeBd (sr69 x I s) _⟩
/-- 改写传递OnChain条件 -/
theorem OnChain.lift' (h:OnChain I x x') {ϱ real38:ℝ} (hLamBd3:0 ≤ ϱ) (hValueNonneg_57:0 ≤ real38) :
    OnChain I (x.lift ϱ I) (x'.lift real38 I) :=
  ⟨h.1.lift hLamBd3, h.2.1.lift hValueNonneg_57, fun s t => by rw [liftEqSub, liftEqSub]; exact h.2.2 _ _⟩
/-- 构造OnChain所需见证 -/
theorem IsFilOn.liftValBd (h:x.IsFilOn I) {ϱ real38:ℝ} (hLamBd3:0 ≤ ϱ) (hValueNonneg_57:0 ≤ real38) :
    OnChain I (x.lift ϱ I) (x.lift real38 I) ∧ OnChain I (x.lift ϱ I) (F (coordPart I)) ∧
      OnChain I x (negStep ⊤ I) :=
  ⟨(leImp h).lift' hLamBd3 hValueNonneg_57,
    ⟨h.lift hLamBd3, zeroLeOneMove le_rfl, fun s t => valBd24 (I := I) t ▸ yLeBd (sr69 _ I s) _⟩,
    ⟨h, smCond2 le_top, fun s t => smEqBd (I := I) t ▸ yLeBd (sr69 x I s) _⟩⟩
/-- 由同余性传递OnChain条件 -/
theorem OnChain.lift (h:OnChain I x x') {ϱ:ℝ} (hLamBd3:0 ≤ ϱ) :
    OnChain I (x.lift ϱ I) (x'.lift ϱ I) ∧ entropyDist I (x.lift ϱ I) (x'.lift ϱ I) = entropyDist I x x' := by
  refine ⟨h.lift' hLamBd3 hLamBd3, congrArg Real.sqrt (RenamingLeBotIff.valBdE17 fun r hr => ?_)⟩
  rw [liftEqAdd h.1 ϱ hr, liftEqAdd h.2.1 ϱ hr, add_sub_add_left_eq_sub]
/-- 将entProfilePair化为积 -/
theorem valBdE40 (x x':PathP N) {ξ finIdx:ℝ} (hξ:0 < ξ) (hAevalIffEval:0 < finIdx) :
    entProfilePair I (x.dilate ξ) (x'.dilate finIdx) = ξ*finIdx*entProfilePair I x x' := by
  simp only [entProfilePair, evalIffEqMul4 _ hξ, evalIffEqMul4 _ hAevalIffEval, mul_mul_mul_comm ξ _ finIdx,
    intervalIntegral.integral_const_mul]
/-- OnChain对积的封闭性 -/
theorem OnChain.evalIff (h:OnChain I x x') {ξ finIdx:ℝ} (hξ:0 < ξ) (hAevalIffEval:0 < finIdx) :
    OnChain I (x.dilate ξ) (x'.dilate finIdx) ∧ entProfilePair I (x.dilate ξ) (x'.dilate finIdx) = ξ*finIdx*entProfilePair I x x' :=
  ⟨⟨h.1.evalIff hξ, h.2.1.evalIff hAevalIffEval, fun _ _ => h.2.2 _ _⟩, valBdE40 x x' hξ hAevalIffEval⟩
/-- 构造OnChain所需见证 -/
theorem valBdE5 {Y Y':SampPart N} (h:Y.IsSuppOn I) (le:Y ≤ Y') :
    OnChain I (F Y) (F Y') ∧ entProfilePair I (F Y) (F Y') = partEnt I Y' := by
  have h':Y'.IsSuppOn I := h.trans le
  refine ⟨⟨zeroLeOneMove h, zeroLeOneMove h', fun s t => ?_⟩, srIocEq h le⟩
  rw [valBd11 h, valBd11 h']
  split_ifs
  exacts [.inl le_rfl, .inl h', .inl le_top, .inr h, .inl le, .inl le_top, .inr le_top, .inr le_top, .inl le_rfl]
/-- I换成I'不改变entProfilePair -/
theorem valBdE38 (h:OnChain I x x') (h':OnChain I' x x'):entProfilePair I x x' = entProfilePair I' x x' :=
  (unionUnionEq (h.1.eval24 h'.1) (h.2.1.eval24 h'.2.1) Finset.inter_subset_left h).trans
    (unionUnionEq (h.1.eval24 h'.1) (h.2.1.eval24 h'.2.1) Finset.inter_subset_right h').symm
/-- 化简证entProfilePair的对称性 -/
theorem valBdE4 (I:Finset N) (x x':PathP N):entProfilePair I x x' = entProfilePair I x' x := by
  simp only [entProfilePair, mul_comm]
/-- 把幂化为和 -/
theorem valBdE2 (h:x.IsFilOn I) (h':x'.IsFilOn I) :
    entropyDist I x x'^2 = entProfilePair I x x+entProfilePair I x' x'-2*entProfilePair I x x' := by
  have := (valBd32 h).sSupE (valBd32 h') 1
  simp only [one_mul, one_pow, mul_one] at this
  rw [entropyDist, Real.sq_sqrt (intervalIntegral.integral_nonneg (valNonneg43 _ _) fun _ _ => sq_nonneg _)]
  exact this
/-- 用积控制幂 -/
theorem valBdBd3 (h:x.IsFilOn I) (h':x'.IsFilOn I) :
    entProfilePair I x x'^2 ≤ entProfilePair I x x*entProfilePair I x' x' := (valBd32 h).sSupBd8 (valBd32 h')
/-- 将entProfilePair化为和 -/
theorem valBd12 (h:x.IsFilOn I) (h':x'.IsFilOn I) {ϱ:ℝ} (_hLamBd3:0 ≤ ϱ) :
    entProfilePair I (x.lift ϱ I) x' = ϱ*entProfilePair I (F (coordPart I)) x'+entProfilePair I x x' := by
  have top := ((valBd32 (zeroLeOneMove (I := I) le_rfl)).intervalGtSup (valBd32 h')).const_mul ϱ
  have pair := (valBd32 h).intervalGtSup (valBd32 h')
  simp only [← sSup7] at top pair
  rw [entProfilePair, entProfilePair, entProfilePair, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add top pair]
  refine RenamingLeBotIff.valBdE17 fun r hr => ?_
  rw [liftEqAdd h ϱ hr, aE64 valBd24 hr, one_mul, add_mul]
/-- 将entProfilePair化为相反数 -/
theorem valBdE18 (_h:x.IsFilOn I):entProfilePair I (negStep ⊤ I) x = -entProfilePair I (F (coordPart I)) x := by
  rw [entProfilePair, entProfilePair, ← intervalIntegral.integral_neg]
  refine RenamingLeBotIff.valBdE17 fun r hr => ?_
  rw [aE64 smEqBd hr, aE64 valBd24 hr, neg_mul]
open Classical in
/-- 按条件分段定义norm -/
def norm (x:PathP N):ℝ := if h:x.FSF then √(entProfilePair h.choose x x) else 0
/-- 分类得0≤x.norm -/
theorem normNonneg (x:PathP N):0 ≤ x.norm := by
  rw [norm]
  split_ifs
  exacts [Real.sqrt_nonneg _, le_rfl]
/-- 推出x.norm^2=entProfilePair I x x -/
theorem IsFilOn.normEqBd (h:x.IsFilOn I):x.norm^2 = entProfilePair I x x := by
  have plus:x.FSF := ⟨I, h⟩
  rw [norm, dite_eq_left plus, valBdE38 (leImp plus.choose_spec) (leImp h), Real.sq_sqrt]
  exact intervalIntegral.integral_nonneg (valNonneg43 _ _) fun _ _ => mul_self_nonneg _
/-- 高斯模型中范数为零 -/
theorem aevalIffEqZero:(zero:PathP N).norm = 0 :=
  pow_eq_zero_iff two_ne_zero |>.1 ((evalIff6 (I := ∅)).normEqBd.trans (evalIffEqZero2 _))
/-- 改写证x.norm为零的判据 -/
theorem FSF.normIff4 (h:x.FSF):x.norm = 0 ↔ x = zero := by
  obtain ⟨I, h⟩ := h
  exact ⟨fun h₀ => xEqEvalIff h (by rw [← h.normEqBd, h₀, zero_pow two_ne_zero]),
    fun h₀ => h₀ ▸ aevalIffEqZero⟩
/-- 改写得(x.dilate ξ).norm=ξ*x.norm -/
theorem FSF.evalIffEqNorm (h:x.FSF) {ξ:ℝ} (hξ:0 < ξ):(x.dilate ξ).norm = ξ*x.norm := by
  obtain ⟨I, h⟩ := h
  rw [← pow_left_inj₀ (normNonneg _) (mul_nonneg hξ.le (normNonneg _)) two_ne_zero, (h.evalIff hξ).normEqBd,
    valBdE40 x x hξ hξ, mul_pow, h.normEqBd, sq]
/-- 由单调性得(x.move g).norm=x.norm -/
theorem FSF.moveEqNorm (h:x.FSF) {g:Equiv.Perm (SampSpace N)} (hg:IsRenaming g):(x.move g).norm = x.norm := by
  obtain ⟨I, h⟩ := h
  obtain ⟨J, hg⟩ := hg
  have on:x.IsFilOn (I ∪ J) := h.elimFin Finset.subset_union_left
  have suppAlg:Renaming g (I ∪ J) := hg.mono Finset.subset_union_right
  rw [← pow_left_inj₀ (normNonneg _) (normNonneg _) two_ne_zero, on.normEqBd,
    (on.move suppAlg.valBdE.1 suppAlg.valBdE.2).normEqBd, entProfilePair, entProfilePair, move20 suppAlg]
/-- 把幂化为和 -/
theorem norm10 (h:x.IsFilOn I) (h':x'.IsFilOn I') (hd:Disjoint I I') :
    (x.add x').norm^2 = x.norm^2+x'.norm^2 := by
  rw [(h.add h' hd).normEqBd, h.normEqBd, h'.normEqBd, unionEqAdd3 h h' hd]
/-- 环化简求entropyDist的值 -/
theorem IsFilOn.valEqNorm2 (h:x.IsFilOn I) {ξ finIdx:ℝ} (hξ:0 < ξ) (hAevalIffEval:0 < finIdx) :
    entropyDist I (x.dilate ξ) (x.dilate finIdx) = |ξ-finIdx| * x.norm := by
  rw [← pow_left_inj₀ (show 0 ≤ entropyDist I _ _ from Real.sqrt_nonneg _) (mul_nonneg (abs_nonneg _) (normNonneg _))
    two_ne_zero, valBdE2 (h.evalIff hξ) (h.evalIff hAevalIffEval), valBdE40 x x hξ hξ, valBdE40 x x hAevalIffEval hAevalIffEval,
    valBdE40 x x hξ hAevalIffEval, mul_pow, sq_abs, h.normEqBd]
  ring
/-- 改写得entropyDist I x zero=x.norm -/
theorem IsFilOn.valEqNorm (h:x.IsFilOn I):entropyDist I x zero = x.norm := by
  rw [← pow_left_inj₀ (show 0 ≤ entropyDist I _ _ from Real.sqrt_nonneg _) (normNonneg _) two_ne_zero,
    valBdE2 h evalIff6, evalIffEqZero2, evalIffEqZero2, h.normEqBd]
  ring
/-- 对s归纳，将幂展开为有限和 -/
theorem norm21 {J:Type} (s:Finset J) (x:J → PathP N) (A:J → Finset N) (h: ∀ j ∈ s, (x j).IsFilOn (A j))
    (hd:(s:Set J).PairwiseDisjoint A):(mprA s x).norm^2 = ∑ j ∈ s, (x j).norm^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [emptyEqEvalIff, aevalIffEqZero, Finset.sum_empty, zero_pow two_ne_zero]
  | insert j s hj ih =>
    have sub:(s:Set J) ⊆ (insert j s:Finset J) := Finset.coe_subset.2 (Finset.subset_insert j s)
    have on: ∀ k ∈ s, (x k).IsFilOn (A k) := fun k hk => h k (sub hk)
    have disjointSpan:Disjoint (A j) (s.biUnion A) := (Finset.disjoint_biUnion_right _ _ _).2 fun k hk =>
      hd (Finset.mem_insert_self j s) (sub hk) fun e => hj (e ▸ hk)
    rw [insertE, norm10 (h j (Finset.mem_insert_self j s)) (biUnionA s x A on (hd.subset sub)) disjointSpan,
      ih on (hd.subset sub), Finset.sum_insert hj]
end PathP
open PathP in
/-- 核对(c.pow x).norm与范数相等 -/
theorem BlockCopies.normEqFn {m:ℕ} (c:BlockCopies m) {x:Fin m → PathP MAI}
    (h: ∀ j, (x j).IsFilOn (c.I j)) :
    (c.pow x).norm = (PathP.listSum (List.ofFn x)).norm := by
  have mat15: ∀ {j j'} (k:Fin (c.q j)) (k':Fin (c.q j')), (⟨j, k⟩:Σ j, Fin (c.q j)) ≠ ⟨j', k'⟩ →
      Disjoint (c.I' j k) (c.I' j' k') := fun _ _ ne => c.pairwise_disjoint_copies ne
  have inner: ∀ j, ((Finset.univ:Finset (Fin (c.q j))):Set _).PairwiseDisjoint (c.I' j) :=
    fun j k _ k' _ ne => mat15 k k' fun e => ne (by simpa using e)
  have copy: ∀ j k, ((x j).move (c.g j k).1).IsFilOn (c.I' j k) := fun j k => (h j).move (c.move_coordinatePartition j k) (c.move_outsidePartition j k)
  have block: ∀ j, (mprA Finset.univ fun k => (x j).move (c.g j k).1).IsFilOn (Finset.univ.biUnion (c.I' j)) :=
    fun j => biUnionA _ _ _ (fun k _ => copy j k) (inner j)
  have q_pos: ∀ j, (0:ℝ) < c.q j := fun j => Nat.cast_pos.2 (c.pos j)
  have hValuePos_10: ∀ j, 0 < 1 / √(c.q j) := fun j => one_div_pos.2 (Real.sqrt_pos.2 (q_pos j))
  have dualNum2:((Finset.univ:Finset (Fin m)):Set _).PairwiseDisjoint fun j => Finset.univ.biUnion (c.I' j) :=
    fun j _ j' _ ne => (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2
      fun k' _ => mat15 k k' fun e => ne (congrArg Sigma.fst e)
  simp only [BlockCopies.pow, ofFnEqUniv]
  rw [← pow_left_inj₀ (PathP.normNonneg _) (PathP.normNonneg _) two_ne_zero,
    norm21 _ _ _ (fun j _ => (block j).evalIff (hValuePos_10 j)) dualNum2,
    norm21 _ _ c.I (fun j _ => h j) fun j _ j' _ ne => c.pairwise_disjoint_blocks ne]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [FSF.evalIffEqNorm ⟨_, block j⟩ (hValuePos_10 j), mul_pow, norm21 _ _ _ (fun k _ => copy j k) (inner j)]
  simp only [fun k => FSF.moveEqNorm ⟨_, h j⟩ (c.g j k).2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, Real.sq_sqrt (q_pos j).le,
    one_pow, ← mul_assoc, one_div_mul_cancel (q_pos j).ne', one_mul]
open PathP in
/-- 逐项得(W.mat44 x).norm=x.norm -/
theorem PosMoveAddD.matEqNorm (W:PosMoveAddD) {x:PathP MAI} (h:x.FSF):(W.mat44 x).norm = x.norm := by
  obtain ⟨I, h⟩ := h
  have copy: ∀ c, (x.mvPIffEval2 c).norm = x.norm := fun c => by
    obtain ⟨g, -, -, hg⟩ := move5 c I
    rw [hg x h, FSF.moveEqNorm ⟨I, h⟩ g.2]
  have mat15:(W.s:Set ℕ).PairwiseDisjoint fun c => I.image (MAI.supId c) := fun c _ c' _ ne =>
    Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
      exact ne (MAI.supIff e).1.symm
  rw [← pow_left_inj₀ (PathP.normNonneg _) (PathP.normNonneg _) two_ne_zero, PosMoveAddD.mat44,
    norm21 _ _ _ (fun c hc => (h.mvPIffEval2 c).evalIff (W.pos c hc)) mat15,
    Finset.sum_congr rfl fun c hc => by rw [FSF.evalIffEqNorm ⟨_, h.mvPIffEval2 c⟩ (W.pos c hc), copy, mul_pow],
    ← Finset.sum_mul, W.sq, one_mul]
end APF
end
end

/- P.M70545 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
/-- 取各坐标有限集的乘积 -/
abbrev MatAckD (I:Finset BinIdx):Type := (n:I) → Fin (CoordAlph.size (n:BinIdx))
/-- 用条件集定义DyadSample -/
def DyadSample (I:Finset BinIdx) (j:ℕ):Type :=
  {ω:Fin (2^j) → MatAckD I // ∀ a, #{i | ω i = a}*Fintype.card (MatAckD I) = 2^j}
/-- 赋予DyadSample有限枚举 -/
instance (I:Finset BinIdx) (j:ℕ):Fintype (DyadSample I j) := inferInstanceAs (Fintype {_ω // _})
/-- 赋予DyadSample可判等性 -/
instance (I:Finset BinIdx) (j:ℕ):DecidableEq (DyadSample I j) := inferInstanceAs (DecidableEq {_ω // _})
/-- 定义OneMod -/
abbrev OneMod (I:Finset BinIdx) (j:ℕ):Type := Fin (2^j) → Finset (MatAckD I)
variable {I J:Finset BinIdx} {j:ℕ}
open Classical in
/-- 用筛选集定义idlInc -/
def idlInc (Y:SampPart BinIdx) (a:MatAckD I):Finset (MatAckD I) := univ.filter fun b => Y (extendZero I a) (extendZero I b)
/-- 取lab为idlInc Y (ω.1 i) -/
def DyadSample.lab (Y:SampPart BinIdx) (ω:DyadSample I j):OneMod I j := fun i => idlInc Y (ω.1 i)
/-- 用对数定义logUniv2 -/
def logUniv2 (Y:SampPart BinIdx) (I:Finset BinIdx) (j:ℕ):ℝ :=
  Real.log #(univ.image (DyadSample.lab Y:DyadSample I j → OneMod I j))
/-- 用对数定义smFunc -/
def smFunc (I:Finset BinIdx) (j:ℕ):ℝ := Real.log (Fintype.card (DyadSample I j))
/-- 取derivW为√(2/2^j) -/
def derivW (j:ℕ):ℝ := √(2/2^j)
/-- 用积定义ioiUniv -/
def ioiUniv (x:PathP BinIdx) (I:Finset BinIdx) (j:ℕ):ℝ := derivW j/2 * ∫ t in Set.Ioi (0:ℝ), logUniv2 (x t) I j
/-- 要求x s=x t -/
def Renaming2 (x:PathP BinIdx) (E:Finset ℝ):Prop :=
  (∀ e ∈ E, 0 < e) ∧ ∀ s t, 0 < s → s ≤ t → (∀ e ∈ E, e < s ∨ t ≤ e) → x s = x t
/-- 把基数化为幂 -/
theorem DyadSample.cardEqPow (g:Equiv.Perm (Fin (2^j))) (ω:DyadSample I j) (a:MatAckD I) :
    #{i | ω.1 (g⁻¹ i) = a}*Fintype.card (MatAckD I) = 2^j := EqEqRightSubtype.AbCast.putGt ω.2 g⁻¹ a
/-- 为Equiv.Perm给出MulAction -/
instance:MulAction (Equiv.Perm (Fin (2^j))) (DyadSample I j) where
  smul g ω := ⟨fun i => ω.1 (g⁻¹ i), ω.cardEqPow g⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
/-- 展开得(g•ω).1 i=ω.1 (g⁻¹ i) -/
theorem DyadSample.cPropsEq (g:Equiv.Perm (Fin (2^j))) (ω:DyadSample I j) (i):(g • ω).1 i = ω.1 (g⁻¹ i) := rfl
/-- 核对(g•ω).lab Y与函数相等 -/
theorem DyadSample.lab9 (Y:SampPart BinIdx) (g:Equiv.Perm (Fin (2^j))) (ω:DyadSample I j) :
    (g • ω).lab Y = fun i => ω.lab Y (g⁻¹ i) := rfl
/-- 把基数化为幂 -/
theorem DyadSample.resultantMem (h:I ⊆ J) (ω:DyadSample J j) (a:MatAckD I) :
    #{i | (fun n:I => ω.1 i ⟨n, h n.2⟩) = a}*Fintype.card (MatAckD I) = 2^j :=
  EqEqRightSubtype.AbCast.map ω.2 (EqEqRightSubtype.cardA57 h fun n:BinIdx => Fin (CoordAlph.size n)) a
/-- 组合DyadSample数据得到restrict -/
def DyadSample.restrict (h:I ⊆ J) (ω:DyadSample J j):DyadSample I j := ⟨fun i n => ω.1 i ⟨n, h n.2⟩, ω.resultantMem h⟩
/-- 逐项，将Fintype.card化为幂 -/
private theorem card3:Fintype.card (MatAckD I) = 2 ^ #I := by
  rw [Fintype.card_pi, ← Fintype.card_coe, ← card_univ, ← prod_const]
  exact prod_congr rfl fun _ _ => Fintype.card_fin 2
/-- 用幂律，把card值写成二的幂 -/
private theorem card90 (h: #I ≤ j):Fintype.card (Fin (2^j)) = 2^(j - #I)*Fintype.card (MatAckD I) := by
  rw [Fintype.card_fin, card3, ← pow_add, Nat.sub_add_cancel h]
/-- 推出extendZero I a n=a n -/
private theorem diteEqLeftEq2 (a:MatAckD I) (n:I):extendZero I a n = a n := dite_eq_left n.2
/-- 逐点证extendZero为单射 -/
private theorem injCarrier:Function.Injective (extendZero I:MatAckD I → SampSpace BinIdx) := fun a b e =>
  funext fun n => by rw [← diteEqLeftEq2 a, e, diteEqLeftEq2]
/-- 化简证idlInc的等价判据 -/
private theorem idealIffLow {Y:SampPart BinIdx} {a b:MatAckD I}:idlInc Y a = idlInc Y b ↔ Y (extendZero I a) (extendZero I b) := by
  simp only [idlInc, Finset.ext_iff, mem_filter, mem_univ, true_and]
  exact ⟨fun h => (h b).2 (Y.refl _), fun h c => ⟨Y.trans (Y.symm h), Y.trans h⟩⟩
/-- 用量化式刻画ω.lab Y=ω'.lab Y -/
private theorem DyadSample.labIffP995 {Y:SampPart BinIdx} {ω ω':DyadSample I j} :
    ω.lab Y = ω'.lab Y ↔ ∀ i, Y (extendZero I (ω.1 i)) (extendZero I (ω'.1 i)) := by
  simp only [funext_iff, DyadSample.lab, idealIffLow]
/-- 高斯模型中DyadSample非空 -/
theorem DyadSample.nonempPushforward (h: #I ≤ j):Nonempty (DyadSample I j) := by
  obtain ⟨ω, hω⟩ := EqEqRightSubtype.exCard (card90 h)
  exact ⟨ω, fun a => (hω a).trans (Fintype.card_fin _)⟩
/-- 为Equiv.Perm给出IsPretransitive -/
instance:MulAction.IsPretransitive (Equiv.Perm (Fin (2^j))) (DyadSample I j) where
  exists_smul_eq ω ω' := by
    obtain ⟨σ, hσ⟩ := EqEqRightSubtype.AbCast.atTop2 ω.2 ω'.2
    exact ⟨σ⁻¹, Subtype.ext (funext hσ)⟩
/-- 反证得∃E,Renaming2 x E -/
theorem exElimInrMat {x:PathP BinIdx} (hx:x.FSF): ∃ E, Renaming2 x E := by
  obtain ⟨I, hx⟩ := hx
  let b (Y:SampPart BinIdx):ℝ := sSup {u | x u = Y}
  refine ⟨(hx.finite.toFinset.image b).filter (0 < ·), fun e he => (mem_filter.1 he).2, fun s t hs hst hE => ?_⟩
  by_contra hNeA
  obtain ⟨ε, hε, hleft⟩ := hx.left t
  have hubAux:t-ε ∈ upperBounds {u | x u = x s} := fun u hu => le_of_not_gt fun hlt => hNeA <| by
    rcases le_total u t with hut | hut
    · exact hu.symm.trans (hleft u ⟨hlt, hut⟩)
    · exact le_antisymm (hx.mono hst) ((hx.mono hut).trans_eq hu)
  have h₁:s ≤ b (x s) := le_csSup ⟨_, hubAux⟩ rfl
  have h₂:b (x s) ≤ t-ε := csSup_le ⟨s, rfl⟩ hubAux
  rcases hE (b (x s)) (mem_filter.2 ⟨mem_image_of_mem _ (by simp), hs.trans_le h₁⟩) with h | h <;> linarith
/-- 高斯模型中有Renaming2 x E' -/
theorem Renaming2.mono {x:PathP BinIdx} {E E':Finset ℝ} (h:Renaming2 x E) (hE:E ⊆ E') (h': ∀ e ∈ E', 0 < e) :
    Renaming2 x E' :=
  ⟨h', fun s t hs hst he => h.2 s t hs hst fun e hx => he e (hE hx)⟩
/-- 逐点证DyadSample.lab为单射 -/
theorem DyadSample.injProps:Function.Injective (DyadSample.lab ⊥ : DyadSample I j → OneMod I j) :=
  fun _ _ e => Subtype.ext (funext fun i => injCarrier (DyadSample.labIffP995.1 e i))
/-- 推出ω.lab Y'=ω'.lab Y' -/
theorem DyadSample.lab7 {Y Y':SampPart BinIdx} (h:Y ≤ Y') {ω ω':DyadSample I j} (e:ω.lab Y = ω'.lab Y) :
    ω.lab Y' = ω'.lab Y' :=
  DyadSample.labIffP995.2 fun i => h (DyadSample.labIffP995.1 e i)
/-- 用lab刻画ω.lab Y=ω'.lab Y -/
theorem DyadSample.labIffBd2 (h:I ⊆ J) {Y:SampPart BinIdx} (hY:Y.IsSuppOn I) (ω ω':DyadSample J j) :
    ω.lab Y = ω'.lab Y ↔ (ω.restrict h).lab Y = (ω'.restrict h).lab Y := by
  have hres (η:DyadSample J j) (i):Y (extendZero J (η.1 i)) (extendZero I ((η.restrict h).1 i)) :=
    hY (ElimH.valBdIff.2 fun n hn => (diteEqLeftEq2 _ ⟨n, h hn⟩).trans (diteEqLeftEq2 ((η.restrict h).1 i) ⟨n, hn⟩).symm)
  simp only [DyadSample.labIffP995]
  exact forall_congr' fun i => ⟨fun e => Y.trans (Y.symm (hres ω i)) (Y.trans e (hres ω' i)),
    fun e => Y.trans (hres ω i) (Y.trans e (Y.symm (hres ω' i)))⟩
/-- 化简得logUniv2⊤I j=0 -/
theorem logUnivEqZero:logUniv2 ⊤ I j = 0 := by
  have h: #(univ.image (DyadSample.lab ⊤ : DyadSample I j → OneMod I j)) ≤ 1 := by
    simp only [card_le_one, mem_image]
    rintro _ ⟨ω, -, rfl⟩ _ ⟨ω', -, rfl⟩
    exact DyadSample.labIffP995.2 fun _ => trivial
  rw [logUniv2]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h <;> simp [h]
/-- 选取C控制两项之差 -/
theorem elimInrBd (I:Finset BinIdx): ∃ C:ℝ, ∀ (Y:SampPart BinIdx) (j:ℕ), #I ≤ j →
    |logUniv2 Y I j-2^j*partEnt I Y| ≤ C*(j+1) := by
  refine ⟨Fintype.card (MatAckD I), fun Y j hj => ?_⟩
  have h := EqEqRightSubtype.logCard11 (by positivity) (card90 hj) (idlInc Y:MatAckD I → Finset (MatAckD I))
  have hlab:(EqEqRightSubtype.unifEqRoot (Fin (2^j)) (MatAckD I) (2^j)).image (idlInc Y ∘ ·) =
      univ.image (DyadSample.lab Y:DyadSample I j → OneMod I j) := by
    ext z
    simp only [mem_image, EqEqRightSubtype.iffStirling, mem_univ, true_and]
    exact ⟨fun ⟨ω, hω, e⟩ => ⟨⟨ω, hω⟩, e⟩, fun ⟨ω, e⟩ => ⟨ω.1, ω.2, e⟩⟩
  have hEvalE7 (a:MatAckD I):({b | idlInc Y b = idlInc Y a}:Finset (MatAckD I)) = idlInc Y a := by
    ext b
    rw [mem_filter_univ, eq_comm, idealIffLow]
    simp only [idlInc, mem_filter, mem_univ, true_and]
  have diffExp:Real.log (2^(j - #I):ℕ) ≤ j := by
    rw [Nat.cast_pow, Real.log_pow]
    have h₂:Real.log (2:ℕ) ≤ 1 := (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by norm_num)
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) h₂).trans (Nat.cast_le.2 (Nat.sub_le _ _))
  rw [Fintype.card_fin, hlab] at h
  simp only [hEvalE7, Nat.cast_pow (α := ℝ) 2 j, Nat.cast_ofNat] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
/-- 由单调性，将ioiUniv化为积 -/
theorem succE {x:PathP BinIdx} (hx:x.FSF) {n:ℕ} (e:Fin (n+1) → ℝ) (he:StrictMono e) (h0:e 0 = 0)
    (hE:Renaming2 x (univ.image fun α:Fin n => e α.succ)) (I:Finset BinIdx) (j:ℕ) :
    ioiUniv x I j = derivW j/2 * ∑ α:Fin n, (e α.succ-e α.castSucc)*logUniv2 (x (e α.succ)) I j := by
  obtain ⟨I', hx⟩ := hx
  have hpos (α):0 ≤ e α := h0 ▸ he.monotone (Fin.zero_le α)
  have hstepA (α:Fin n) (t) (ht:t ∈ Set.Ioc (e α.castSucc) (e α.succ)):x t = x (e α.succ) := by
    refine hE.2 _ _ ((hpos _).trans_lt ht.1) ht.2 fun _ hβ => ?_
    obtain ⟨β, -, rfl⟩ := mem_image.1 hβ
    rcases lt_or_ge β α with h | h
    · exact .inl ((he.monotone (Fin.succ_le_castSucc_iff.2 h)).trans_lt ht.1)
    · exact .inr (he.monotone (Fin.succ_le_succ_iff.2 h))
  have htop (t) (ht:e (Fin.last n) < t):x t = ⊤ := by
    obtain ⟨u, hu⟩ := hx.high
    rcases le_total u t with h | h
    · exact top_le_iff.1 (hu.ge.trans (hx.mono h))
    · refine (hE.2 _ _ ((hpos _).trans_lt ht) h fun _ hβ => ?_).trans hu
      obtain ⟨β, -, rfl⟩ := mem_image.1 hβ
      exact .inl ((he.monotone (Fin.le_last _)).trans_lt ht)
  rw [ioiUniv, ← h0, (EqEqRightSubtype.intOnEqSucc e he.monotone (fun α => logUniv2 (x (e α.succ)) I j)
    (fun α t ht => by rw [hstepA α t ht]) fun t ht => by rw [htop t ht, logUnivEqZero]).2]
/-- 逐点证使对数与差相等 -/
theorem derE (hj: #I ≤ j) {q:ℕ} (Y:Fin (q+1) → SampPart BinIdx) (hY:Monotone Y) (h0:Y 0 ≤ coordPart I)
    (hq:Y (Fin.last q) = ⊤) :
    ∃ (n:Fin q → ℕ) (e:DyadSample I j ≃ ∀ i, Fin (n i)),
      (∀ i, Real.log (n i) = logUniv2 (Y i.castSucc) I j-logUniv2 (Y i.succ) I j) ∧
      ∀ m ω ω', ω.lab (Y m) = ω'.lab (Y m) ↔ ∀ i:Fin q, m ≤ i.castSucc → e ω i = e ω' i := by
  have := DyadSample.nonempPushforward hj
  have hinv (m):EqEqRightSubtype.AddSpace (Equiv.Perm (Fin (2^j))) (DyadSample.lab (Y m):DyadSample I j → OneMod I j) :=
    fun g ω ω' => by
      simp only [DyadSample.labIffP995, DyadSample.cPropsEq]
      exact g⁻¹.forall_congr fun _ => Iff.rfl
  have hinj:Function.Injective (DyadSample.lab (Y 0):DyadSample I j → OneMod I j) := fun ω ω' e =>
    Subtype.ext <| funext fun i => funext fun n => (diteEqLeftEq2 _ n).symm.trans <|
      (ElimH.valBdIff.1 (h0 (DyadSample.labIffP995.1 e i)) n n.2).trans (diteEqLeftEq2 _ n)
  obtain ⟨n, e, hn, he⟩ := EqEqRightSubtype.derE (fun m => (DyadSample.lab (Y m):DyadSample I j → OneMod I j)) hinv
    (fun i _ _ => DyadSample.lab7 (hY Fin.castSucc_lt_succ.le)) hinj
    fun _ _ => DyadSample.labIffP995.2 fun _ => by rw [hq]; trivial
  refine ⟨n, e, fun i => ?_, he⟩
  have hpos (m): #(univ.image (DyadSample.lab (Y m):DyadSample I j → OneMod I j)) ≠ 0 :=
    card_ne_zero.2 (univ_nonempty.image _)
  have hn0Aux:n i ≠ 0 := left_ne_zero_of_mul (hn i ▸ hpos i.castSucc)
  rw [logUniv2, logUniv2, hn i, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 hn0Aux) (Nat.cast_ne_zero.2 (hpos _)),
    (add_sub_cancel_right)]
/-- 选取置换实现extendZero等式 -/
private theorem exEquivPerm6 {g:Equiv.Perm (SampSpace BinIdx)} (hg:Renaming g I) :
    ∃ τ:Equiv.Perm (MatAckD I), ∀ a, extendZero I (τ a) = g (extendZero I a) := by
  let f (a:MatAckD I):MatAckD I := fun n => g (extendZero I a) n
  have hf (a):extendZero I (f a) = g (extendZero I a) := funext fun n => by
    by_cases hn:n ∈ I
    · exact diteEqLeftEq2 (f a) ⟨n, hn⟩
    · rw [ElimH.iffElim.1 (hg.1 _) n hn, extendZero, extendZero, dite_eq_right hn, dite_eq_right hn]
  have hinj:Function.Injective f := fun a b e => injCarrier (g.injective (by rw [← hf, e, hf]))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), hf⟩
/-- 选取e满足等价条件 -/
theorem elimInrIffLab {g:Equiv.Perm (SampSpace BinIdx)} (hg:Renaming g I) (j:ℕ) :
    ∃ e:DyadSample I j ≃ DyadSample I j, ∀ (Y:SampPart BinIdx) ω ω',
      (e ω).lab (Y.move g) = (e ω').lab (Y.move g) ↔ ω.lab Y = ω'.lab Y := by
  obtain ⟨τ, hτ⟩ := exEquivPerm6 hg
  let act (σ:Equiv.Perm (MatAckD I)) (ω:DyadSample I j):DyadSample I j := ⟨fun i => σ (ω.1 i), EqEqRightSubtype.AbCast.equivEqSymmApplyGt ω.2 σ⟩
  refine ⟨⟨act τ, act τ.symm, fun ω => Subtype.ext (funext fun i => τ.symm_apply_apply _),
    fun ω => Subtype.ext (funext fun i => τ.apply_symm_apply _)⟩, fun Y ω ω' => ?_⟩
  rw [DyadSample.labIffP995, DyadSample.labIffP995]
  refine forall_congr' fun i => ?_
  change (Y.move g) (extendZero I (τ (ω.1 i))) (extendZero I (τ (ω'.1 i))) ↔ _
  rw [hτ, hτ, ElimH.elimInrIff, g.symm_apply_apply, g.symm_apply_apply]
/-- 高斯模型中有Renaming g J -/
theorem renamingA {g:Equiv.Perm (SampSpace BinIdx)} (hg:Renaming g I) (h:I ⊆ J):Renaming g J :=
  ElimH.renamingA hg h
end APF.FlatR
end
end

/- P.M89896 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
variable {I I' J:Finset BinIdx} {j:ℕ}
/-- 用限制定义split -/
def DyadSample.split (h:I ⊆ J) (h':I' ⊆ J) (ω:DyadSample J j):DyadSample I j × DyadSample I' j := (ω.restrict h, ω.restrict h')
/-- 逐点证DyadSample.split为单射 -/
theorem DyadSample.inj25 (h:I ⊆ J) (h':I' ⊆ J) (hJA:J ⊆ I ∪ I') :
    Function.Injective (DyadSample.split h h':DyadSample J j → _) := by
  intro ω ω' e
  refine Subtype.ext (funext fun i => funext fun n => ?_)
  rcases mem_union.1 (hJA n.2) with hn | hn
  · exact congrArg (fun η:DyadSample I j × DyadSample I' j => η.1.1 i ⟨n, hn⟩) e
  · exact congrArg (fun η:DyadSample I j × DyadSample I' j => η.2.1 i ⟨n, hn⟩) e
/-- 用量化式刻画ω.lab Y=ω'.lab Y -/
private theorem DyadSample.labIffP997 {Y:SampPart BinIdx} {ω ω':DyadSample I j} :
    ω.lab Y = ω'.lab Y ↔ ∀ i, Y (extendZero I (ω.1 i)) (extendZero I (ω'.1 i)) := by
  simp only [funext_iff, DyadSample.lab, idlInc, Finset.ext_iff, mem_filter, mem_univ, true_and]
  exact forall_congr' fun _ => ⟨fun h => (h _).2 (Y.refl _), fun h _ => ⟨Y.trans (Y.symm h), Y.trans h⟩⟩
/-- 化简证ω.lab的等价判据 -/
theorem DyadSample.labIffBd (h:I ⊆ J) (h':I' ⊆ J) {Y Y':SampPart BinIdx} (hY:Y.IsSuppOn I) (hY':Y'.IsSuppOn I') (ω ω':DyadSample J j) :
    ω.lab (Y ⊓ Y') = ω'.lab (Y ⊓ Y') ↔
      (ω.restrict h).lab Y = (ω'.restrict h).lab Y ∧ (ω.restrict h').lab Y' = (ω'.restrict h').lab Y' := by
  rw [← DyadSample.labIffBd2 h hY, ← DyadSample.labIffBd2 h' hY']
  simp only [DyadSample.labIffP997]
  exact forall_and
/-- 改写估计基数的上界 -/
private theorem univIm17 (h:I ⊆ J) (h':I' ⊆ J) {Y Y':SampPart BinIdx} (hY:Y.IsSuppOn I) (hY':Y'.IsSuppOn I') :
    #(univ.image (DyadSample.lab (Y ⊓ Y'):DyadSample J j → OneMod J j)) ≤
      #(univ.image (DyadSample.lab Y:DyadSample I j → OneMod I j)) *
        #(univ.image (DyadSample.lab Y':DyadSample I' j → OneMod I' j)) := by
  let pair (ω:DyadSample J j) := ((ω.restrict h).lab Y, (ω.restrict h').lab Y')
  have hfac:Function.FactorsThrough (DyadSample.lab (Y ⊓ Y')) pair := fun ω ω' e =>
    (DyadSample.labIffBd h h' hY hY' ω ω').2 (Prod.ext_iff.1 e)
  rw [← card_product]
  refine card_le_card_of_surjOn (Function.extend pair (DyadSample.lab (Y ⊓ Y')) fun _ _ => ∅) fun z hz => ?_
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hz
  exact ⟨pair ω, mem_coe.2 (mem_product.2 ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩),
    hfac.extend_apply _ ω⟩
/-- 用基数控制0:ℝ -/
private theorem univIm18 (hj: #I ≤ j) (Y:SampPart BinIdx) :
    (0:ℝ) < #(univ.image (DyadSample.lab Y:DyadSample I j → OneMod I j)) :=
  have := DyadSample.nonempPushforward hj
  Nat.cast_pos.2 (card_pos.2 (univ_nonempty.image _))
/-- 选取C控制logUniv2 -/
theorem srLeUniv (I I':Finset BinIdx) (hd:Disjoint I I'): ∃ C:ℝ, ∀ (j:ℕ), #(I ∪ I') ≤ j →
    ∀ Y Y':SampPart BinIdx, Y.IsSuppOn I → Y'.IsSuppOn I' →
      logUniv2 (Y ⊓ Y') (I ∪ I') j ≤ logUniv2 Y I j+logUniv2 Y' I' j ∧
      logUniv2 Y I j+logUniv2 Y' I' j ≤ logUniv2 (Y ⊓ Y') (I ∪ I') j+C*(j+1) := by
  obtain ⟨C, hC⟩ := elimInrBd I
  obtain ⟨C', hC'⟩ := elimInrBd I'
  obtain ⟨C'', hC''⟩ := elimInrBd (I ∪ I')
  refine ⟨C+C'+C'', fun j hj Y Y' hY hY' => ⟨?_, ?_⟩⟩
  · have hI := (card_le_card (subset_union_left (s₂ := I'))).trans hj
    have hI' := (card_le_card (subset_union_right (s₁ := I))).trans hj
    rw [logUniv2, logUniv2, logUniv2, ← Real.log_mul (univIm18 hI Y).ne' (univIm18 hI' Y').ne', ← Nat.cast_mul]
    exact Real.log_le_log (univIm18 hj _)
      (Nat.cast_le.2 (univIm17 subset_union_left subset_union_right hY hY'))
  · have h₁ := (abs_le.1 (hC Y j ((card_le_card subset_union_left).trans hj))).2
    have h₂ := (abs_le.1 (hC' Y' j ((card_le_card subset_union_right).trans hj))).2
    have h₃ := (abs_le.1 (hC'' (Y ⊓ Y') j hj)).1
    rw [unionEqAdd2 hd hY hY'] at h₃
    linarith
/-- 将logUniv2值化为smFunc I j -/
private theorem logUnivE2:logUniv2 (coordPart I) I j = smFunc I j := by
  have hinj:Function.Injective (DyadSample.lab (coordPart I):DyadSample I j → OneMod I j) := fun ω ω' e =>
    Subtype.ext <| funext fun i => funext fun n => by
      simpa [extendZero] using ElimH.valBdIff.1 (DyadSample.labIffP997.1 e i) n n.2
  rw [logUniv2, card_image_of_injective _ hinj, card_univ, smFunc]
/-- 推出logUniv2 Y I j≤smFunc I j -/
private theorem logUnivBd (hj: #I ≤ j) (Y:SampPart BinIdx):logUniv2 Y I j ≤ smFunc I j :=
  Real.log_le_log (univIm18 hj Y) (Nat.cast_le.2 card_image_le)
/-- 用基数控制0:ℝ -/
private theorem cardStrictBd11 (hj: #I ≤ j):(0:ℝ) < Fintype.card (DyadSample I j) :=
  Nat.cast_pos.2 (Fintype.card_pos_iff.2 (DyadSample.nonempPushforward hj))
/-- 用幂控制基数 -/
private theorem cardBd89:Fintype.card (DyadSample I j) ≤ Fintype.card (MatAckD I)^2^j := by
  have := Fintype.card_le_of_injective (fun ω:DyadSample I j => ω.1) Subtype.val_injective
  rwa [Fintype.card_fun, Fintype.card_fin] at this
/-- 选取c控制基数 -/
private theorem addLeCard11 (hd:Disjoint I I'): ∃ c:ℕ, ∀ j:ℕ, #(I ∪ I')+1 ≤ j →
    (Fintype.card (DyadSample I j)*Fintype.card (DyadSample I' j):ℝ) ≤ (2^j)^c*Fintype.card (DyadSample (I ∪ I') j) := by
  obtain ⟨C, hC⟩ := srLeUniv I I' hd
  refine ⟨⌈4 * |C|⌉₊, fun j hj => ?_⟩
  have hJA: #(I ∪ I') ≤ j := by omega
  have hI := cardStrictBd11 ((card_le_card subset_union_left).trans hJA)
  have hI' := cardStrictBd11 ((card_le_card subset_union_right).trans hJA)
  have h := (hC j hJA (coordPart I) (coordPart I') le_rfl le_rfl).2
  rw [logUnivE2, logUnivE2] at h
  have hconst:C*(j+1) ≤ ⌈4 * |C|⌉₊ * (j*Real.log 2) := by
    have hj1:(1:ℝ) ≤ j := Nat.one_le_cast.2 (by omega)
    have diffExp:1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    calc C*(j+1) ≤ |C| * (j+j) := by gcongr; exact le_abs_self C
      _ = 4 * |C| * (j*(1/2)) := by ring
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  rw [← Real.log_le_log_iff (mul_pos hI hI') (mul_pos (by positivity) (cardStrictBd11 hJA)),
    Real.log_mul hI.ne' hI'.ne', Real.log_mul (by positivity) (cardStrictBd11 hJA).ne', Real.log_pow, Real.log_pow]
  exact h.trans ((add_le_add (logUnivBd hJA _) hconst).trans_eq (add_comm _ _))
open Classical in
/-- 选取C控制0 -/
theorem equivLtCard (h:I ⊆ J) (h':I' ⊆ J) (hd:Disjoint I I') (hJA:J ⊆ I ∪ I') :
    ∃ C:ℕ, ∀ j:ℕ, #J+1 ≤ j → ∃ (m lo hi:ℕ) (g:Fin m → Equiv.Perm (Fin (2^j)) × Equiv.Perm (Fin (2^j))),
      0 < lo ∧ m ≤ (2^j)^C ∧
      (1-1/2^j:ℝ)*m*Fintype.card (DyadSample J j) ≤
        lo*(Fintype.card (DyadSample I j)*Fintype.card (DyadSample I' j)) ∧
      (hi:ℝ)*(Fintype.card (DyadSample I j)*Fintype.card (DyadSample I' j)) ≤
        (1+1/2^j:ℝ)*m*Fintype.card (DyadSample J j) ∧
      ∀ (a:DyadSample I j) (a':DyadSample I' j),
        #{c | ∃ ω:DyadSample J j, ((g c).1 • ω.restrict h, (g c).2 • ω.restrict h') = (a, a')} ∈ Set.Icc lo hi := by
  obtain rfl:J = I ∪ I' := hJA.antisymm (union_subset h h')
  obtain ⟨c, hc⟩ := addLeCard11 hd
  let D := Fintype.card (MatAckD I)*Fintype.card (MatAckD I')
  refine ⟨c+D+5, fun j hj => ?_⟩
  have hDisjointE: #(I ∪ I') ≤ j := by omega
  have hk:2 ≤ 2^j := Nat.le_self_pow (by omega) 2
  set N:ℝ := Fintype.card (DyadSample I j)*Fintype.card (DyadSample I' j) with hN
  have inlInr:0 < N :=
    mul_pos (cardStrictBd11 ((card_le_card h).trans hDisjointE)) (cardStrictBd11 ((card_le_card h').trans hDisjointE))
  have transcendentalZMod:N ≤ (D:ℝ)^2^j := by
    rw [hN, Nat.cast_mul, mul_pow]
    exact_mod_cast Nat.mul_le_mul cardBd89 cardBd89
  let p:ℝ := Fintype.card (DyadSample (I ∪ I') j)/N
  have hp0:0 < p := div_pos (cardStrictBd11 hDisjointE) inlInr
  have coprimeCard:p*N = Fintype.card (DyadSample (I ∪ I') j) := div_mul_cancel₀ _ inlInr.ne'
  have helimA:1 ≤ ((2^j:ℕ):ℝ)^c*p := by
    rw [← mul_div_assoc, one_le_div inlInr, Nat.cast_pow, Nat.cast_two]
    exact hc j hj
  have hε:(0:ℝ) < 1/2^j := by positivity
  have hε':(1/2^j:ℝ) < 1 := (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega))
  have hm := ExSmulEqAbsOneSubLe.logLePow23 hk inlInr transcendentalZMod helimA
  set m := (2^j)^(c+D+5)
  have hm0:(0:ℝ) < m := by positivity
  rw [Nat.cast_pow 2 j, Nat.cast_two] at hm
  obtain ⟨g, hg⟩ := ExSmulEqAbsOneSubLe.iccMem5 (Equiv.Perm (Fin (2^j)))
    (S := univ.map ⟨DyadSample.split h h', DyadSample.inj25 h h' hJA⟩) (p := p) (by rw [card_map, card_univ, coprimeCard])
    hε hε'.le hm
  refine ⟨m, ⌈(1-1/2^j)*(m*p)⌉₊, ⌊(1+1/2^j)*(m*p)⌋₊, g,
    Nat.ceil_pos.2 (mul_pos (sub_pos.2 hε') (mul_pos hm0 hp0)), le_rfl, ?_, ?_, fun a a' => ?_⟩
  · rw [← coprimeCard, ← mul_assoc _ p, mul_assoc _ (m:ℝ) p]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) inlInr.le
  · rw [← coprimeCard, ← mul_assoc _ p, mul_assoc _ (m:ℝ) p]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) inlInr.le
  · convert hg (a, a') using 4
    simp [DyadSample.split]
end APF.FlatR
end
end

/- P.M61388 -/
section
open Filter Topology
open scoped ENNReal
noncomputable section
namespace APF
universe u
variable {R:Type} [CommRing R] {A B:Type} {ι κ:Type} [Fintype ι] [Fintype κ]
open SMS SMS.Sub
omit [Fintype κ] in
/-- 用存在性刻画ValFinty -/
theorem matIff11 [DecidableEq κ] {t:Matrix κ ι R}:ValFinty t ↔ ∃ s:Matrix ι κ R, t*s = 1 := by
  refine exists_congr fun s => ?_
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun j j' => ?_
  rw [Matrix.one_apply]
  congr!
omit [Fintype κ] in
/-- 改写得ValFinty (mat76 R f) -/
theorem mat642 {f:κ → ι} (hf:Function.Injective f):ValFinty (mat76 R f) := by
  classical
  exact ⟨(mat76 R f).transpose, fun j j' => by rw [matEqOne21 hf, Matrix.one_apply]⟩
/-- 构造ValFinty所需见证 -/
theorem matCols [DecidableEq κ] (t:Matrix κ ι R):ValFinty (Matrix.fromCols t (1:Matrix κ κ R)) :=
  matIff11.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩
/-- 推出(pow ι U).map t=pow κ U -/
theorem SMS.Sub.matIffEq {M:SMS.{u} R} {t:Matrix κ ι R} (h:ValFinty t) (U:M.Sub Unit) :
    (pow ι U).map t = pow κ U := by
  classical
  obtain ⟨s, hs⟩ := matIff11.1 h
  exact powEqObj hs U
namespace GenCases
/-- 逐分支定义genSubmodules -/
def genSubmodules (f:A → B): ∀ {ι:Type} [Fintype ι], GenCases R A ι → GenCases R B ι
  | _, _, .gen a => .gen (f a)
  | _, _, @GenCases.dirSubmodules _ _ _ _ _ _ _ e e' => .dirSubmodules (e.genSubmodules f) (e'.genSubmodules f)
  | _, _, @GenCases.map _ _ _ _ _ _ _ t h e => .map t h (e.genSubmodules f)
  | _, _, @GenCases.elimRows _ _ _ _ _ _ _ t e e' => .elimRows t (e.genSubmodules f) (e'.genSubmodules f)
variable {M:SMS.{u} R}
/-- 归纳，将求值写作e.eval值 -/
theorem eval73 (f:A → B) (U:B → M.Sub Unit) (e:GenCases R A ι):(e.genSubmodules f).eval U = e.eval (U ∘ f) := by
  induction e with
  | gen a => rfl
  | dirSubmodules e e' ih ih' => simp only [genSubmodules, eval, ih, ih']
  | map t h e ih => simp only [genSubmodules, eval, ih]
  | elimRows t e e' ih ih' => simp only [genSubmodules, eval, ih, ih']
/-- 对e归纳得e.eval U≤e.eval V -/
theorem evalBd7 {U V:A → M.Sub Unit} (h: ∀ a, U a ≤ V a) (e:GenCases R A ι):e.eval U ≤ e.eval V := by
  induction e with
  | gen a => exact h a
  | dirSubmodules e e' ih ih' => exact dirBd ih ih'
  | map t _ e ih => exact monoE t ih
  | elimRows t e e' ih ih' => exact inf_le_inf ih (monotoneSetoid t ih')
/-- 归纳，将eval值化为V.pow ι -/
theorem eval101 (V:M.Sub Unit) (e:GenCases R A ι):e.eval (fun _ => V) = V.pow ι := by
  induction e with
  | gen a => exact (nId V).symm
  | dirSubmodules e e' ih ih' => rw [eval, ih, ih', dirSubmodules2]
  | map t h e ih => rw [eval, ih, matIffEq h]
  | elimRows t e e' ih ih' => rw [eval, ih, ih', inf_eq_left.2 (comapSmIff.1 (arMemLe t V))]
/-- 高斯模型中GenCases非空 -/
theorem indEmptyEquiv (a:A) (ι:Type) [Fintype ι]:Nonempty (GenCases R A ι) := by
  refine Fintype.induction_empty_option (P := fun ι _ => Nonempty (GenCases R A ι)) ?_ ?_ ?_ ι
  · intro α β _ e ⟨x⟩
    let _:Fintype α := Fintype.ofEquiv β e.symm
    exact ⟨x.map _ (mat642 e.symm.injective)⟩
  · exact ⟨(GenCases.gen a).map _ (mat642 (f := PEmpty.elim) fun x => x.elim)⟩
  · intro α _ ⟨x⟩
    exact ⟨(x.dirSubmodules (.gen a)).map _ (mat642 (Equiv.optionEquivSumPUnit.{0} α).injective)⟩
/-- 选取e实现e.eval U等式 -/
theorem eval21 (a:A) (ι:Type) [Fintype ι] :
    ∃ e:GenCases R A ι, ∀ (M:SMS.{u} R) (U:A → M.Sub Unit), e.eval U = (U a).pow ι := by
  obtain ⟨e⟩ := indEmptyEquiv (R := R) a ι
  exact ⟨e.genSubmodules fun _ => a, fun M U => by rw [eval73]; exact eval101 (U a) e⟩
/-- 选取l控制M.rel -/
theorem subLeRel3 (e:GenCases R A ι): ∃ l:List A, ∀ (M:MSys.{u} R) (U V:A → M.toSMS.Sub Unit),
    M.rel (e.eval U) (e.eval V) ≤ (l.map fun a => M.rel (U a) (V a)).sum := by
  induction e with
  | gen a => exact ⟨[a], fun M U V => by simp [eval]⟩
  | dirSubmodules e e' ih ih' =>
    obtain ⟨l, h⟩ := ih
    obtain ⟨l', h'⟩ := ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append, eval, eval, M.rel13]
    exact add_le_add (h M U V) (h' M U V)
  | map t _ e ih =>
    obtain ⟨l, h⟩ := ih
    exact ⟨l, fun M U V => (M.relBd5 t _ _).trans (h M U V)⟩
  | elimRows t e e' ih ih' =>
    obtain ⟨l, h⟩ := ih
    obtain ⟨l', h'⟩ := ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    exact (M.relBd15 _ _ _ _).trans (add_le_add (h M U V) ((M.relBd8 t _ _).trans (h' M U V)))
variable {M:MSys.{u} R}
/-- 对l归纳证M.rel与∞不等 -/
theorem relNe12 {U V:A → M.toSMS.Sub Unit} (h: ∀ a, M.rel (U a) (V a) ≠ ∞) (e:GenCases R A ι) :
    M.rel (e.eval U) (e.eval V) ≠ ∞ := by
  obtain ⟨l, hl⟩ := e.subLeRel3
  refine ne_top_of_le_ne_top ?_ (hl M U V)
  clear hl
  induction l with
  | nil => simp
  | cons a l ih => simpa using ⟨h a, ih⟩
/-- 化简传递M.SuccH条件 -/
theorem evalGt12 {α:Type} {l:Filter α} {U V:α → A → M.toSMS.Sub Unit}
    (h: ∀ a, M.SuccH l (fun x => U x a) fun x => V x a) (e:GenCases R A ι) :
    M.SuccH l (fun x => e.eval (U x)) fun x => e.eval (V x) := by
  obtain ⟨s, hs⟩ := e.subLeRel3
  refine .tendstoLeLe ?_ (.of_forall fun x => hs M (U x) (V x))
  simpa using tendsto_list_sum s fun a _ => h a
/-- 对e归纳证最终满足幂条件 -/
theorem evalBd8 {M:SMS.{u} R} {α:Type} {l:Filter α} {V:α → M.Sub Unit}
    {U:α → A → M.Sub Unit} (h: ∀ a, ∀ᶠ x in l, V x ≤ U x a) (e:GenCases R A ι) :
    ∀ᶠ x in l, (V x).pow ι ≤ e.eval (U x) := by
  induction e with
  | gen a => exact (h a).mono fun x hx => (nId _).trans_le hx
  | dirSubmodules e e' ih ih' => exact (ih.and ih').mono fun x hx => (dirSubmodules2 _).trans_le (dirBd hx.1 hx.2)
  | map t ht e ih => exact ih.mono fun x hx => (matIffEq ht _).symm.trans_le (monoE t hx)
  | elimRows t e e' ih ih' =>
    exact (ih.and ih').mono fun x hx => le_inf hx.1 ((comapSmIff.1 (arMemLe t _)).trans (monotoneSetoid t hx.2))
end GenCases
/-- 将M.rel化为和 -/
theorem MSys.rel34 (M:MSys.{u} R) {μ:Type} [Fintype μ] {k:Matrix μ ι R} {p:Matrix κ ι R}
    (h:ValFinty (Matrix.fromRows k p)) {P:M.toSMS.Sub ι} {V:M.toSMS.Sub Unit} (hV:V.pow ι ≤ P) :
    M.rel (P.map (Matrix.fromRows k p)) (V.pow _) =
      M.rel (P.map k) (V.pow μ)+M.rel ((P ⊓ Sub.comap k ⊥).map p) (V.pow κ) := by
  classical
  have hle:V.pow (μ ⊕ κ) ≤ P.map (Matrix.fromRows k p) := (matIffEq h V).symm.trans_le (monoE _ hV)
  have hfst:(P.map (Matrix.fromRows k p)).map (mat76 R Sum.inl) = P.map k := by
    rw [Sub.hIdL, matEqSubmat]; rfl
  have hkerAux:P.map (Matrix.fromRows k p) ⊓ Sub.comap (mat76 R Sum.inl) ⊥ =
      ((P ⊓ Sub.comap k ⊥).map p).map (Matrix.fromRows 0 1) := by
    rw [← comapSm2, Sub.comapEqV, matEqSubmat, Sub.hIdL, Matrix.fromRows_mul, Matrix.zero_mul,
      Matrix.one_mul]
    refine aEqB fun y => exists_congr fun x => and_congr_right fun hx => ?_
    rw [arEqElim, arEqElim, arEqZero, show arAct M.W k x = 0 from hx.2]
  have hsplit:Matrix.fromCols (0:Matrix κ μ R) (1:Matrix κ κ R) *
      Matrix.fromRows (0:Matrix μ κ R) (1:Matrix κ κ R) = 1 := by
    simp [Matrix.fromCols_mul_fromRows]
  rw [M.rel8 (mat76 R Sum.inl) hle, hfst, matIffEq (mat642 Sum.inl_injective), hkerAux,
    M.rel6 (Matrix.fromRows 0 1), comapSm16 hsplit]
end APF
end
end

/- P.M64478 -/
section
open Filter Topology
open scoped ENNReal APF.EEqEqZero
noncomputable section
namespace APF
universe u
open SMS SMS.Sub
namespace GenCases
variable {R:Type} [CommRing R] {A:Type} {M:CMS.{u} R} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 用闭包定义evalNeEqSm -/
def evalNeEqSm (U V:A → M.toSMS.Sub Unit) (ι:Type) [Fintype ι]:Set (M.toSMS.Sub ι × M.toSMS.Sub ι) :=
  closure (Set.range fun e:GenCases R A ι => (e.eval U, e.eval V))
/-- 用条件集定义isAlgIsRing -/
def isAlgIsRing (U:A → M.toSMS.Sub Unit) (ι:Type) [Fintype ι]:Set (M.toSMS.Sub ι) := {S | (S, S) ∈ evalNeEqSm U U ι}
/-- 高斯模型中核对M.rel的等式 -/
def RelEval (U V:A → M.toSMS.Sub Unit):Prop :=
  ∀ (ι:Type) [Fintype ι] (e e':GenCases R A ι), M.rel (e.eval V) (e'.eval V) = M.rel (e.eval U) (e'.eval U)
variable {U V:A → M.toSMS.Sub Unit} {S S' T T':M.toSMS.Sub ι} {B B':M.toSMS.Sub κ}
/-- 按定义证求值属于evalNeEqSm -/
theorem evalMem2 (e:GenCases R A ι):(e.eval U, e.eval V) ∈ evalNeEqSm U V ι := subset_closure ⟨e, rfl⟩
/-- 化简证幂属于evalNeEqSm U V ι -/
theorem evalMemMem (a:A):((U a).pow ι, (V a).pow ι) ∈ evalNeEqSm U V ι := by
  obtain ⟨e, he⟩ := eval21.{u} (R := R) a ι
  simpa only [he] using e.evalMem2 (U := U) (V := V)
/-- 逐点证属于evalNeEqSm的判据 -/
theorem tendstoGtEval3:(S, S') ∈ evalNeEqSm U V ι ↔ ∃ e:ℕ → GenCases R A ι,
    Tendsto (fun n => (e n).eval U) atTop (𝓝 S) ∧ Tendsto (fun n => (e n).eval V) atTop (𝓝 S') := by
  rw [evalNeEqSm, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨x, hx, h⟩
    choose e he using hx
    obtain rfl:x = fun n => ((e n).eval U, (e n).eval V) := funext fun n => (he n).symm
    exact ⟨e, h.fst_nhds, h.snd_nhds⟩
  · rintro ⟨e, h, h'⟩
    exact ⟨_, fun n => ⟨e n, rfl⟩, h.prodMk_nhds h'⟩
/-- 直和属于evalNeEqSm -/
theorem dirSubmodulesMem (h:(S, S') ∈ evalNeEqSm U V ι) (h':(B, B') ∈ evalNeEqSm U V κ) :
    (S.directSum B, S'.directSum B') ∈ evalNeEqSm U V (ι ⊕ κ) := by
  obtain ⟨e, h₁, h₂⟩ := tendstoGtEval3.1 h
  obtain ⟨e', h₁', h₂'⟩ := tendstoGtEval3.1 h'
  exact tendstoGtEval3.2 ⟨fun n => (e n).dirSubmodules (e' n), EEqEqZero.tendstoGtSubmodules h₁ h₁', EEqEqZero.tendstoGtSubmodules h₂ h₂'⟩
/-- 映射属于evalNeEqSm -/
theorem tendstoGtMem {t:Matrix κ ι R} (ht:ValFinty t) (h:(S, S') ∈ evalNeEqSm U V ι) :
    (S.map t, S'.map t) ∈ evalNeEqSm U V κ := by
  obtain ⟨e, h₁, h₂⟩ := tendstoGtEval3.1 h
  exact tendstoGtEval3.2 ⟨fun n => (e n).map t ht, EEqEqZero.tendstoGt4 t h₁, EEqEqZero.tendstoGt4 t h₂⟩
/-- 交属于evalNeEqSm U V ι -/
theorem comapSmMem (t:Matrix κ ι R) (h:(S, S') ∈ evalNeEqSm U V ι) (h':(B, B') ∈ evalNeEqSm U V κ) :
    (S ⊓ B.comap t, S' ⊓ B'.comap t) ∈ evalNeEqSm U V ι := by
  obtain ⟨e, h₁, h₂⟩ := tendstoGtEval3.1 h
  obtain ⟨e', h₁', h₂'⟩ := tendstoGtEval3.1 h'
  exact tendstoGtEval3.2 ⟨fun n => .elimRows t (e n) (e' n),
    EEqEqZero.tendstoGt2 h₁ (EEqEqZero.tendstoGtSm t h₁'), EEqEqZero.tendstoGt2 h₂ (EEqEqZero.tendstoGtSm t h₂')⟩
/-- 化简证并属于evalNeEqSm U V κ -/
theorem subMem (t:Matrix κ ι R) (h:(S, S') ∈ evalNeEqSm U V ι) (h':(B, B') ∈ evalNeEqSm U V κ) :
    (S.map t ⊔ B, S'.map t ⊔ B') ∈ evalNeEqSm U V κ := by
  classical
  simpa only [directSumSubmsId, Sub.matEqS] using tendstoGtMem (matCols t) (dirSubmodulesMem h h')
/-- 化简证逆像属于evalNeEqSm -/
theorem comapSmMem3 [DecidableEq κ] {t:Matrix κ ι R} {s:Matrix ι κ R} (htsAux:t*s = 1)
    (h:(S, S') ∈ evalNeEqSm U V ι):(S.comap s, S'.comap s) ∈ evalNeEqSm U V κ := by
  have hle: ∀ X:M.toSMS.Sub ι, X.map t ⊓ X.comap s = X.comap s := fun X => inf_eq_right.2 <| by
    rw [← Sub.matEqS (X.comap s), ← htsAux, ← Sub.hIdL]
    exact monoE t (comapLeB s X)
  simpa only [hle] using comapSmMem s (tendstoGtMem (matIff11.2 ⟨s, htsAux⟩) h) h
/-- 化简证并属于evalNeEqSm U V ι -/
theorem subSubMemMem (h:(S, S') ∈ evalNeEqSm U V ι) (h':(T, T') ∈ evalNeEqSm U V ι) :
    (S ⊔ T, S' ⊔ T') ∈ evalNeEqSm U V ι := by
  classical
  simpa only [Sub.matEqS] using subMem 1 h h'
/-- 化简证交属于evalNeEqSm U V ι -/
theorem subMem_2 (h:(S, S') ∈ evalNeEqSm U V ι) (h':(T, T') ∈ evalNeEqSm U V ι) :
    (S ⊓ T, S' ⊓ T') ∈ evalNeEqSm U V ι := by
  classical
  simpa only [Sub.comapIffVal4] using comapSmMem 1 h h'
/-- 按定义得S≤S' -/
theorem sBd12 (hUV: ∀ a, U a ≤ V a) (h:(S, S') ∈ evalNeEqSm U V ι):S ≤ S' :=
  closure_minimal (by rintro _ ⟨e, rfl⟩; exact e.evalBd7 hUV) EEqEqZero.clBd h
/-- 化简证属于isAlgIsRing的判据 -/
theorem algIndepIffIsAlg2:S ∈ isAlgIsRing U ι ↔ ∃ e:ℕ → GenCases R A ι, Tendsto (fun n => (e n).eval U) atTop (𝓝 S) := by
  simp only [isAlgIsRing, Set.mem_ofPred_eq, tendstoGtEval3, and_self]
/-- 高斯模型中isAlgIsRing闭 -/
theorem cl7:IsClosed (isAlgIsRing U ι) := isClosed_closure.preimage (continuous_id.prodMk continuous_id)
/-- 化简得S'∈isAlgIsRing U ι -/
theorem evalIdMem {f:A → A} (h:(S, S') ∈ evalNeEqSm V (U ∘ f) ι):S' ∈ isAlgIsRing U ι :=
  let ⟨e, _, h₂⟩ := tendstoGtEval3.1 h
  algIndepIffIsAlg2.2 ⟨fun n => (e n).genSubmodules f, by simpa only [eval73] using h₂⟩
/-- 选取e控制扩展距离 -/
theorem edistBd (h:S ∈ isAlgIsRing U ι) {ε:ℝ≥0∞} (hε:0 < ε): ∃ e:GenCases R A ι, edist S (e.eval U) < ε := by
  obtain ⟨e, he⟩ := algIndepIffIsAlg2.1 h
  obtain ⟨n, hn⟩ := (EMetric.tendsto_nhds.1 he ε hε).exists
  exact ⟨e n, by rwa [edist_comm]⟩
namespace RelEval
/-- 由同余性得M.rel S' T'=M.rel S T -/
theorem ideal5 (hI:RelEval U V) (h:(S, S') ∈ evalNeEqSm U V ι) (h':(T, T') ∈ evalNeEqSm U V ι) :
    M.rel S' T' = M.rel S T := by
  obtain ⟨e, h₁, h₂⟩ := tendstoGtEval3.1 h
  obtain ⟨e', h₁', h₂'⟩ := tendstoGtEval3.1 h'
  exact tendsto_nhds_unique (EEqEqZero.tendstoGtRel h₂ h₂')
    ((EEqEqZero.tendstoGtRel h₁ h₁').congr fun n => (hI ι _ _).symm)
/-- 改写得edist S' T'=edist S T -/
theorem edistE (hI:RelEval U V) (h:(S, S') ∈ evalNeEqSm U V ι) (h':(T, T') ∈ evalNeEqSm U V ι) :
    edist S' T' = edist S T := by
  rw [EEqEqZero.edistEqRel, EEqEqZero.edistEqRel, hI.ideal5 h h', hI.ideal5 h' h]
/-- 高斯模型中有S'≤T'↔S≤T -/
theorem valIffComap (hI:RelEval U V) (h:(S, S') ∈ evalNeEqSm U V ι) (h':(T, T') ∈ evalNeEqSm U V ι):S' ≤ T' ↔ S ≤ T :=
  ⟨fun hle => M.strict (hI.ideal5 h h' ▸ M.rel_eq_zero_of_le hle), fun hle => M.strict (hI.ideal5 h h' ▸ M.rel_eq_zero_of_le hle)⟩
/-- 双向比较得S'=T' -/
theorem isomorphicA (hI:RelEval U V) (h:(S, S') ∈ evalNeEqSm U V ι) (h':(S, T') ∈ evalNeEqSm U V ι):S' = T' :=
  le_antisymm ((hI.valIffComap h h').2 le_rfl) ((hI.valIffComap h' h).2 le_rfl)
/-- 选取S满足归属条件 -/
theorem exIsomSMem (hI:RelEval U V) (h:S ∈ isAlgIsRing U ι): ∃ S', (S, S') ∈ evalNeEqSm U V ι := by
  obtain ⟨e, he⟩ := algIndepIffIsAlg2.1 h
  have hc:CauchySeq fun n => (e n).eval V := by
    simpa only [EMetric.cauchySeq_iff, hI.edistE (evalMem2 _) (evalMem2 _)] using he.cauchySeq
  obtain ⟨S', hS'⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨S', tendstoGtEval3.2 ⟨e, he, hS'⟩⟩
/-- 化简证S属于evalNeEqSm -/
theorem sMem6 (hI:RelEval U V) {f:A → A} {S'':M.toSMS.Sub ι} (h:(S, S') ∈ evalNeEqSm U (U ∘ f) ι)
    (h':(S', S'') ∈ evalNeEqSm U V ι):(S, S'') ∈ evalNeEqSm U (V ∘ f) ι := by
  obtain ⟨e, h₁, h₂⟩ := tendstoGtEval3.1 h
  refine tendstoGtEval3.2 ⟨e, h₁, ?_⟩
  simp only [← eval73] at h₂ ⊢
  simpa only [EMetric.tendsto_nhds, hI.edistE (evalMem2 _) h'] using h₂
end RelEval
end GenCases
end APF
end
end

/- P.M69555 -/
section
open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace GenCases
variable {R:Type} [CommRing R] {A:Type}
/-- 选取E实现E.eval U等式 -/
theorem subEqSubmSys4 {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ R) (e:κ → GenCases R A Unit)
    (B:GenCases R A ρ): ∃ E:GenCases R A ρ, ∀ (M:SMS.{u} R) (U:A → M.Sub Unit),
      E.eval U = SMS.Sub.isUnitGtElim v (fun i => (e i).eval U) ⊔ B.eval U := by
  classical
  unfold SMS.Sub.isUnitGtElim
  induction (Finset.univ:Finset κ) using Finset.induction_on with
  | empty => exact ⟨B, fun M U => by simp⟩
  | insert i s _ ih =>
    obtain ⟨E, hE⟩ := ih
    refine ⟨((e i).dirSubmodules E).map (fromCols (of fun j _ => v j i) 1) (matCols _), fun M U => ?_⟩
    simp only [GenCases.eval]
    rw [SMS.Sub.directSumSubmsId, SMS.Sub.matEqS, hE, Finset.sup_insert, sup_assoc]
    rfl
end GenCases
namespace CSys
variable {T:CSys} {ι κ:Type} [Fintype ι] [Fintype κ] {S S':T.Sub ι}
/-- 双向比较得S=S' -/
theorem Sub4.isomorphicA {s:Set (T.Sub ι)} (h:T.Sub4 s S) (h':T.Sub4 s S'):S = S' :=
  le_antisymm (h'.2.2 S h.1 h.2.1) (h.2.2 S' h'.1 h'.2.1)
/-- 改写证T.rel与∞不等 -/
theorem relNe2 (hS:S ∈ T.C ι) (φ:ℝ):T.rel S (T.scale φ (T.o.pow ι)) ≠ ∞ := by
  rw [← T.relE]
  exact relNe6 (isomMem φ hS) (hSTendstoMem φ (T.pow_mem ι))
/-- 由add_const推得tendstoGt23 -/
theorem tendstoGt23 {α:Type} {l:Filter α} {A:α → T.Sub ι} (hS:S ∈ T.C ι) (le: ∀ t, S ≤ A t) {φ:ℝ}
    (h:T.toMSys.SuccH l A fun _ => T.subA φ S):Tendsto (fun t => T.normLeN (A t) φ) l (𝓝 (T.normLeN S φ)) := by
  refine (ENNReal.tendsto_toReal (relNe2 hS φ)).comp ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using Tendsto.add_const (T.rel S (T.scale φ (T.o.pow ι))) h) (fun t => T.relBd3 (le t) _)
    fun t => (T.relBd2 _ (T.subA φ S) _).trans_eq ?_
  rw [subA, T.relE]
/-- 用sup_le_sup推出T.toMSys.SuccH -/
theorem smsGt2 {α:Type} {l:Filter α} (v:Matrix ι κ ℤ) {A:κ → α → T.Sub Unit} {B:κ → T.Sub Unit} {φ:ℝ}
    (h: ∀ i, T.toMSys.SuccH l (A i) fun _ => T.subA φ (B i)) :
    T.toMSys.SuccH l (fun t => SMS.Sub.isUnitGtElim v fun i => A i t) fun _ => T.subA φ (SMS.Sub.isUnitGtElim v B) := by
  refine MSys.SuccH.supGt fun i hi => .tendstoLeLe (h i) (.of_forall fun t => ?_)
  refine le_trans (T.relBd _ ?_) (T.relBd5 (of fun j _ => v j i) _ _)
  rw [subA, SMS.Sub.subSubmodules, ← mapEqUnits φ _ hSSIdMem]
  exact sup_le_sup (Finset.le_sup (f := fun i => SMS.Sub.colImage (fun j => v j i) (B i)) hi)
    ((monotoneA φ (T.map_mem_C _ _ hSSIdMem) hSSIdMem).2 (SMS.Sub.arMemLe _ _))
/-- 将T.normLeN化为差 -/
theorem rel49 (hS:S ∈ T.C ι) {φ:ℝ} (hφ:0 ≤ φ) :
    T.normLeN (T.o.pow ι ⊓ S) φ = (T.rel S (T.scale φ (T.o.pow ι))).toReal-(T.rel S (T.o.pow ι)).toReal := by
  have le:T.scale φ (T.o.pow ι) ≤ T.o.pow ι := T.scale_le φ hφ _ hSSIdMem
  have e := T.rel_add (inf_le_inf_left S le) (inf_le_left:S ⊓ T.o.pow ι ≤ S)
  have e':T.rel (S ⊓ T.o.pow ι) (S ⊓ T.scale φ (T.o.pow ι)) = T.rel (T.o.pow ι ⊓ S) (T.scale φ (T.o.pow ι)) := by
    rw [inf_comm S (T.o.pow ι)]
    exact T.rel3 (by rw [← inf_assoc, inf_assoc _ S S, inf_idem])
  rw [T.rel_inf, T.rel_inf, e'] at e
  rw [e, ENNReal.toReal_add (relNe3 hS) (relNe2 ((T.C ι).inf_mem hSSIdMem hS) φ), add_sub_cancel_left,
    normLeN]
end CSys
end APF
end
end
