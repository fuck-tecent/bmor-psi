import Conjectures.Goldbach.AlreadRationalRadical.FiniteEtaleCoordinates
import Conjectures.Goldbach.AlreadRationalRadical.SpectralPairings

/-! 利用点与超平面滤过间的距离平方界推导模型的对称条件。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M09897 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N:FMS.{0} K} {a:Action (evGL p) M} {a₂:Action (evGL p) N}
open PHM
/-- 用相反数定义polyMvP2 -/
def polyMvP2 (x x' z:M.F):ℝ := -(cPair z x+cPair z x')
/-- ZSig含H及hToMap -/
structure ZSig (X:PHM a) (ε:ℝ) where
  H:FpSpace p → M.F
  hToMap: ∀ (g:evGL p) j, j ≠ 0 → a.smul (valEqOne7 p succInj g) (H j) = H (g.1 j)
  smulTopEq: ∀ (c:ZMod p) j, c ≠ 0 → H (c • j) = H j
  tail: ∀ A, dist (H (e p 0)) ((H (e p 0)).truncate A) ≤ dist X.oneInfty3 (X.oneInfty3.truncate A)+ε
  norm: |radius (H (e p 0))-radius X.oneInfty3| ≤ ε
  mean: |(H (e p 0)).mom1| ≤ ε
  comapBd: ∀ i ≤ 2, polyMvP2 (X.f i) (X.h i) (H (e p 0)) ≤ ε
  hMatBd5: |cPair (H (e p 0)) (X.f 0)+cPair (H (e p 0)) (X.f 1)-(p+1)*radius (X.f 0)^2| ≤ ε
  finsuppEqAdd:(p^2+p+1)*(X.eval4-p*radius (X.f 0)^2) ≤
    mat54 (fun s => (APF.RMA.box (H (ptVec s)) (((p:ℝ≥0)/(p+1)) • X.h 0)))^2+ε
namespace ZSig
variable {X:PHM a} {ε:ℝ} (Φ:ZSig X ε)
/-- 取H₀为Φ.H (e p 0) -/
abbrev H₀:M.F := Φ.H (e p 0)
/-- 将Φ.H (e p n)代入trdegEqCardinal -/
def b:M.F := trdegEqCardinal fun n => Φ.H (e p n)
/-- 由APF.RMA.box构造fromBlocksE -/
def fromBlocksE:M.F := (APF.RMA.box Φ.b ((((p:ℝ≥0)+1)/2) • X.h 0))
/-- 由APF.RMA.box构造sig -/
def sig:M.F := (APF.RMA.box Φ.H₀ ((((p:ℝ≥0)+1)/2) • X.V'))
/-- 用差定义g -/
def g:ℝ := cPair Φ.H₀ (X.f 0)-(p+1)*radius (X.f 0)^2/2
/-- 用η控制polyMvP2 -/
def AtTopH3 (G:PHM a) (η:ℝ):Prop := ∀ i ≤ 2, polyMvP2 (G.f i) (G.h i) Φ.H₀ ≤ η
/-- 用cPair控制求和 -/
def ElimInr2 (η:ℝ) (Z:M.F):Prop :=
  X.IsBalancedAt 0 Z → ∑ s, cPair (X.F (ptVec s)) Z-η*radius Z ≤ cPair Φ.H₀ Z
/-- 用和控制Y.eval4 -/
def inrE (η:ℝ) (Y:PHM a):Prop :=
  X.IsBalancedAt 0 (Y.f 0) → Y.eval4 ≤ X.eval4+2*(p+1)*cPair Φ.H₀ (APF.RMA.box (Y.f 0) (X.h 0)) +
    2*((p+1)*radius (APF.RMA.box (Y.f 0) (X.h 0)))^2+η*(1+radius (APF.RMA.box (Y.f 0) (X.h 0)))^2
/-- 用cPair控制求和 -/
def DerMid (η:ℝ):Prop :=
  ∀ (N:FMS.{0} K) (φ:M.toSMS.Hom N.toSMS)
    (h: ∀ ι [Fintype ι] (A:M.Sub ι), FMS.rank (M := N) (φ.app ι A) = FMS.rank A) (n n':N.F), L2F.IsOpp n n' →
    (∀ x, L2F.stepCan n n' (FMS.mapF φ (h Unit) x)) →
    ∑ s, cPair (FMS.mapF φ (h Unit) (X.F (ptVec s))) n-η*radius n ≤ cPair (FMS.mapF φ (h Unit) Φ.H₀) n
/-- 构造IsoEquiv所需映射 -/
theorem elimNeZero:IsoEquiv fun n => Φ.H (e p n) := fun i j =>
  ⟨a.smul (valEqOne7 p succInj (sgZMod5 p i j)), PerfectInf.iso6 a _, PerfectInf.actE a _, fun n => by
    rw [Φ.hToMap _ _ (valNeZero3 n), PerfectInf.equiv5]⟩
/-- 将smul值化为Φ.b -/
theorem filterIsClEq (g:evGL p):a.smul (valEqOne7 p succInj g) Φ.b = Φ.b := by
  refine Φ.elimNeZero.isoEquivEq (PerfectInf.iso6 a _) ?_
  filter_upwards [g.2] with n hn
  rw [Φ.hToMap _ _ (valNeZero3 n), hn]
/-- 将smul值化为Φ.fromBlocksE -/
theorem isAlgVarsEq (g:evGL p):a.smul (valEqOne7 p succInj g) Φ.fromBlocksE = Φ.fromBlocksE := by
  rw [fromBlocksE, PerfectInf.coneActEq, PerfectInf.actE, Φ.filterIsClEq, PerfectInf.zModEq2]
variable [IsAlgClosed K] (hM:M.mass = 1)
open IsoRing
include hM in
omit [IsAlgClosed K] hM in
/-- 选取Φ实现Φ'.H j等式 -/
theorem injEqIsPushout (i:ZApp a a₂): ∃ Φ':ZSig (X.topNull i) ε, ∀ j, Φ'.H j = i.lmIff (Φ.H j) := by
  refine ⟨{
    H j := i.lmIff (Φ.H j)
    hToMap g j hj := by rw [← i.zModEq, Φ.hToMap g j hj]
    smulTopEq c j hc := by rw [Φ.smulTopEq c j hc]
    tail A := by
      rw [evalInfEq, dist56, dist56]
      exact Φ.tail A
    norm := by
      rw [evalInfEq, coneEqEq2, coneEqEq2]
      exact Φ.norm
    mean := by
      rw [distEq2]
      exact Φ.mean
    comapBd n hn := by simpa only [polyMvP2, nullEq3, nullEq2, mat146] using Φ.comapBd n hn
    hMatBd5 := by simpa only [nullEq3, mat146, coneEqEq2] using Φ.hMatBd5
    finsuppEqAdd := ?_ }, fun _ => rfl⟩
  simpa only [eval25, nullEq3, nullEq2, coneEqEq2, ← mvPId2, ← coneEqEq, appMat] using Φ.finsuppEqAdd
/-- 选取满足条件的map -/
def map (_mass:M.mass = 1) (i:ZApp a a₂):ZSig (X.topNull i) ε := (Φ.injEqIsPushout i).choose
omit [IsAlgClosed K] in
/-- 把H化为i.lmIff -/
theorem sigEqIsoEq (i:ZApp a a₂) (j):(Φ.map hM i).H j = i.lmIff (Φ.H j) := (Φ.injEqIsPushout i).choose_spec j
omit [IsAlgClosed K] in
/-- 逐点得(Φ.map hM i).b=i.lmIff Φ.b -/
theorem sigEq (i:ZApp a a₂):(Φ.map hM i).b = i.lmIff Φ.b := by
  rw [b, b, Φ.elimNeZero.limTendstoEq (iso5 i)]
  exact congrArg trdegEqCardinal (funext fun n => Φ.sigEqIsoEq hM i _)
omit [IsAlgClosed K] in
/-- 把fromBlocksE化为i.lmIff -/
theorem sigEqSigEq (i:ZApp a a₂):(Φ.map hM i).fromBlocksE = i.lmIff Φ.fromBlocksE := by
  rw [fromBlocksE, fromBlocksE, sigEq, coneEqEq, mvPId2]
  rfl
omit [IsAlgClosed K] in
/-- 把sig化为i.lmIff -/
theorem sigE (i:ZApp a a₂):(Φ.map hM i).sig = i.lmIff Φ.sig := by
  rw [sig, sig, H₀, sigEqIsoEq, coneEqEq, mvPId2, perfectRingEq]
omit [IsAlgClosed K] in
/-- 由polyMvP2推得valInr -/
theorem valInr (i:ZApp a a₂) {G η} (h:Φ.AtTopH3 G η):(Φ.map hM i).AtTopH3 (G.topNull i) η := fun n hn => by
  simpa only [polyMvP2, sigEqIsoEq, nullEq3, nullEq2, mat146] using h n hn
end ZSig
/-- 定义ValH -/
def ZSig.ValH {X:PHM a₂} (Φ:ZSig X 0) (i:ZApp a a₂):Prop :=
  (∀ Z, Φ.ElimInr2 0 (i.lmIff Z)) ∧ ∀ Y:PHM a, Φ.inrE 0 (Y.topNull i)
end APF.ResGeo
end
end

/- P.M22167 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.PerfectInf
open RMA CAT0
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M:FMS.{0} K} {a:Action (evGL p) M} {X G:PHM a} {ε:ℝ} (Φ:ZSig X ε)
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 推出G.IsBalancedAt i z -/
theorem negNonposMat {i:ℕ} {z:M.F} (h:polyMvP2 (G.f i) (G.h i) z ≤ 0):G.IsBalancedAt i z :=
  (eqNeElim G i).comapHA (neg_nonpos.1 h)
/-- 将smul值化为Φ.H j -/
theorem matEq6 {g:evGL p} {j:FpSpace p} (hg:g.1 (e p 0) = j):a.smul (valEqOne7 p succInj g) Φ.H₀ = Φ.H j := by
  rw [Φ.hToMap _ _ (valNeZero3 0), hg]
/-- Φ.H j换成Φ.H₀不改变cPair -/
theorem mat329 {z:M.F} (hz: ∀ g, a.smul (valEqOne7 p succInj g) z = z) {j:FpSpace p} (hj:j ≠ 0) :
    cPair (Φ.H j) z = cPair Φ.H₀ z := by
  obtain ⟨g, hg⟩ := zModE3 hj
  rw [← matEq6 Φ hg, ← mat104 a (valEqOne7 p succInj g) Φ.H₀ z, hz]
/-- Φ.H j换成Φ.H₀不改变半径 -/
theorem matEqMatEq {j:FpSpace p} (hj:j ≠ 0):radius (Φ.H j) = radius Φ.H₀ := by
  obtain ⟨g, hg⟩ := zModE3 hj
  rw [← matEq6 Φ hg, coneActEq2]
/-- 将cPair值化为radius Φ.b^2 -/
theorem matEqPow2 {j:FpSpace p} (hj:j ≠ 0):cPair (Φ.H j) Φ.b = radius Φ.b^2 :=
  (mat329 Φ Φ.filterIsClEq hj).trans (Φ.elimNeZero.matEqPow11 0)
/-- Φ.b换成Φ.H₀不改变cPair -/
theorem mat812 {z z':M.F} (hz: ∀ g, a.smul (valEqOne7 p succInj g) z = z) (hz': ∀ g, a.smul (valEqOne7 p succInj g) z' = z')
    (le:cPair Φ.b z+cPair Φ.b z' ≤ 0) (h:cPair Φ.H₀ z+cPair Φ.H₀ z' = 0):cPair Φ.b z = cPair Φ.H₀ z := by
  have h₁:cPair Φ.H₀ z ≤ cPair Φ.b z :=
    Φ.elimNeZero.tLeMat (Eventually.of_forall fun n => (mat329 Φ hz (valNeZero3 n)).ge)
  have h₂:cPair Φ.H₀ z' ≤ cPair Φ.b z' :=
    Φ.elimNeZero.tLeMat (Eventually.of_forall fun n => (mat329 Φ hz' (valNeZero3 n)).ge)
  linarith
/-- 线性组合得Φ.b.mom1=Φ.H₀.mom1 -/
theorem matEqKeyEq:Φ.b.mom1 = Φ.H₀.mom1 := by
  have h: ∀ n, (Φ.H (e p n)).mom1 = Φ.H₀.mom1 := fun n => by
    obtain ⟨g, hg⟩ := zModE3 (valNeZero3 (p := p) n)
    rw [← matEq6 Φ hg, actEq4]
  have key: ∀ c:ℝ, c*Φ.H₀.mom1 ≤ c*Φ.b.mom1 := fun c => by
    rw [← L2F.matEqMul c Φ.b, matE]
    exact Φ.elimNeZero.tLeMat (Eventually.of_forall fun n => by rw [matE, L2F.matEqMul, h n])
  linarith [key 1, key (-1)]
/-- 改写得G.IsBalancedAt 0 (Φ.H j) -/
theorem matEqEv (h:G.IsBalancedAt 0 Φ.H₀) {j:FpSpace p} (hj:j ≠ 0):G.IsBalancedAt 0 (Φ.H j) := by
  obtain ⟨g, hg⟩ := zModE3 hj
  have := act3 a (valEqOne7 p succInj g) h
  rwa [sgZModEq, zModEq2, matEq6 Φ hg] at this
/-- 推出G.IsBalancedAt 0 Φ.b -/
theorem evForall (h:G.IsBalancedAt 0 Φ.H₀):G.IsBalancedAt 0 Φ.b :=
  Φ.elimNeZero.cMem2 (smulStep2 (eqNeElim G 0)) (Eventually.of_forall fun n => matEqEv Φ h (valNeZero3 n))
/-- Φ.b换成Φ.H₀不改变cPair -/
theorem mat197 (h:G.IsBalancedAt 0 Φ.H₀):cPair Φ.b (G.f 0) = cPair Φ.H₀ (G.f 0) :=
  mat812 Φ (sgZModEq G) (zModEq2 G) ((eqNeElim G 0).matNonpos _) ((eqNeElim G 0).evalIffEval h)
section AtTopHQ
variable (h:G.IsBalancedAt 2 Φ.H₀)
include h
/-- 构造L2F.stepCan所需见证 -/
theorem zEqMat4 {j v:FpSpace p} {ψ:FpDual p} (hj:j ≠ 0) (hψ:NZFS p ψ) (h0:ψ j = 0) (hvAux:ψ v ≠ 0) :
    L2F.stepCan (G.F (zMod14 succInj v)) (G.H (finsuppDom succInj ψ)) (Φ.H j) ∧ cPair (Φ.H j) (G.H (finsuppDom succInj ψ)) = cPair Φ.H₀ (G.h 2) := by
  obtain ⟨g, hg₀, hg₁, hg₂⟩ := exFilterOnePt (v := (ψ v)⁻¹ • v) hj hψ h0 (by simp [hvAux])
  have h₁ := act3 a (valEqOne7 p succInj g) h
  have h₂ := mat104 a (valEqOne7 p succInj g) Φ.H₀ (G.h 2)
  rw [addEqLapply G g 1, hg₂, matEq6 Φ hg₀] at h₁ h₂
  rw [addEqMod2 G g 1, hg₁, zMod72 G hvAux] at h₁
  exact ⟨h₁, h₂⟩
/-- 化简得cPair Φ.H₀ (G.h 2)=0 -/
theorem matEqZero118:cPair Φ.H₀ (G.h 2) = 0 := by
  have key := fun i:ℕ => zEqMat4 Φ h (v := e p (i+1)) (valNeZero3 0) (evMono (i+1)) (by simp)
    (by simp)
  simp only [zMod10, finsuppLapply] at key
  exact tEqZero3 G (succInj.trans succInj) (fun i => (key i).1) fun i => (key i).2
/-- 验证点与超平面的L2F.stepCan -/
theorem zEqZero5 {j v:FpSpace p} {ψ:FpDual p} (hj:j ≠ 0) (hψ:NZFS p ψ) (h0:ψ j = 0) (hvAux:ψ v ≠ 0) :
    L2F.stepCan (G.F (zMod14 succInj v)) (G.H (finsuppDom succInj ψ)) (Φ.H j) ∧ cPair (Φ.H j) (G.H (finsuppDom succInj ψ)) = 0 :=
  (zEqMat4 Φ h hj hψ h0 hvAux).imp_right fun h₁ => h₁.trans (matEqZero118 Φ h)
/-- 验证点与超平面的L2F.stepCan -/
theorem zMod99 {v:FpSpace p} {ψ:FpDual p} (hψ:NZFS p ψ) (hvAux:ψ v ≠ 0) :
    L2F.stepCan (G.F (zMod14 succInj v)) (G.H (finsuppDom succInj ψ)) Φ.b := by
  refine Φ.elimNeZero.cMem2 (smulStep2 (zMod_83 G hψ hvAux)) ?_
  filter_upwards [hψ.2] with n hn
  exact (zEqZero5 Φ h (valNeZero3 n) hψ hn hvAux).1
/-- 化简得G.IsBalancedAt (i+1) Φ.b -/
theorem zModMat5 (i:ℕ):G.IsBalancedAt (i+1) Φ.b := by
  simpa using zMod99 Φ h (v := e p i) (evMono i) (by simp)
/-- 构造cPair所需见证 -/
theorem mat302 {v:FpSpace p} {ψ:FpDual p} (hψ:NZFS p ψ) (hvAux:ψ v ≠ 0) :
    cPair Φ.b (G.F (zMod14 succInj v)) = 0 ∧ cPair Φ.b (G.H (finsuppDom succInj ψ)) = 0 := by
  have move: ∀ {v:FpSpace p} {ψ:FpDual p}, NZFS p ψ → ψ v ≠ 0 → cPair Φ.b (G.H (finsuppDom succInj ψ)) = cPair Φ.b (G.h 1) :=
    fun {v ψ} hψ hvAux => by
      obtain ⟨g, -, hg⟩ := exDer2 (v := (ψ v)⁻¹ • v) hψ (by simp [hvAux])
      rw [← mat104 a (valEqOne7 p succInj g) Φ.b (G.h 1), Φ.filterIsClEq, addEqLapply G g 0, hg]
  have h₁:cPair Φ.b (G.h 1) = 0 := tEqZero3 G succInj (zModMat5 Φ h) fun i => by
    simpa using move (v := e p i) (evMono i) (by simp)
  have h₂ := (zMod_83 G hψ hvAux).mat61 (zMod99 Φ h hψ hvAux)
  rw [move hψ hvAux, h₁] at h₂ ⊢
  exact ⟨neg_eq_zero.1 h₂.symm, rfl⟩
/-- 化简验证cPair -/
theorem mat355 (i:ℕ):cPair Φ.b (G.f (i+1)) = 0 ∧ cPair Φ.b (G.h (i+1)) = 0 := by
  simpa using mat302 Φ h (v := e p i) (evMono i) (by simp)
end AtTopHQ
end APF.ResGeo.PerfectInf
end
end

/- P.M52636 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.PerfectInf
open RMA CAT0
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N:FMS.{0} K} {a:Action (evGL p) M} {X:PHM a} {ε:ℝ} (Φ:ZSig X ε)
variable {a':Action (evGL p) N} (c:ZCom (a.comp (valEqOne7 p succInj)) a') (b':N.F)
/-- 由APF.RMA.box构造valSr -/
def valSr (v:FpSpace p):N.F := (APF.RMA.box (c.toLaxHom.mapF (Φ.H v)) b')
variable {c b'}
/-- 把数乘化为valSr -/
theorem valSr12 (hb': ∀ g, a'.smul g b' = b') (g:evGL p) {v:FpSpace p} (hvAux:v ≠ 0) :
    a'.smul g (valSr Φ c b' v) = valSr Φ c b' (g.1 v) := by
  rw [valSr, coneActEq, hb', valSr, ← Φ.hToMap g v hvAux]
  exact congrArg (fun u => APF.RMA.box u b') (c.zModEq g _).symm
/-- 改写核对cPair的等式 -/
theorem mat274 (hb': ∀ g, a'.smul g b' = b') {s t:OnePoint (ZMod p)} (h:s ≠ t) :
    cPair (valSr Φ c b' (ptVec s)) (valSr Φ c b' (ptVec t)) = cPair (valSr Φ c b' (e p 0)) (valSr Φ c b' (e p 1)) := by
  obtain ⟨g, hg₀, hg₁⟩ := exSmulInvNeZero h
  rw [← mat104 a' g (valSr Φ c b' (e p 0)), valSr12 Φ hb' g (valNeZero3 0), valSr12 Φ hb' g (valNeZero3 1), hg₀, hg₁]
variable (hc:FMS.TopSuccLe c.toLaxHom Φ.b b')
include hc
/-- 核对APF.RMA.box与mapF相等 -/
theorem valSr31 (v:FpSpace p):(APF.RMA.box (valSr Φ c b' v) (c.toLaxHom.mapF Φ.b)) = c.toLaxHom.mapF (Φ.H v) :=
  hc.topA.symm.xId4 (hc.comapBdL _).symm
/-- 验证点与超平面的L2F.stepCan -/
theorem valSr67 (v:FpSpace p):L2F.stepCan (c.toLaxHom.mapF Φ.b) b' (valSr Φ c b' v) :=
  hc.topA.stepA (hc.comapBdL _) hc.topA.constConst
/-- 将cPair化为差 -/
theorem mat760 (z:M.F) (v:FpSpace p) :
    cPair (c.toLaxHom.mapF z) (valSr Φ c b' v) = cPair (c.toLaxHom.mapF z) (c.toLaxHom.mapF (Φ.H v))-cPair z Φ.b := by
  have h₁ := hc.topA.symm.matBd (hc.comapBdL (Φ.H v)).symm (hc.comapBdL z).symm
  rw [hc.topA.mat61 (hc.comapBdL z), hc.lowE] at h₁
  exact h₁
/-- 改写证cPair为零 -/
theorem matEqZero95 {v:FpSpace p} (hvAux:v ≠ 0):cPair (valSr Φ c b' v) (c.toLaxHom.mapF Φ.b) = 0 := by
  rw [matE, mat760 Φ hc, matE, matEqPow]
  exact sub_eq_zero.2 ((hc.lowE _).trans (matEqPow2 Φ hvAux))
/-- 线性组合，把幂化为差 -/
theorem valEqPow2 {v:FpSpace p} (hvAux:v ≠ 0):radius (valSr Φ c b' v)^2 = radius Φ.H₀^2-radius Φ.b^2 := by
  have h₁ := powEqMat (valSr Φ c b' v) (c.toLaxHom.mapF Φ.b)
  rw [valSr31 Φ hc, matEqZero95 Φ hc hvAux, matWithEq, matWithEq, matEqMatEq Φ hvAux] at h₁
  linarith
/-- 改写证线性组合证mom1为零 -/
theorem valSrEqZero3:(valSr Φ c b' (e p 0)).mom1 = 0 := by
  have h₁ := L2F.addE (valSr Φ c b' (e p 0)) (c.toLaxHom.mapF Φ.b)
  rw [valSr31 Φ hc, matAntisymmEq, matAntisymmEq, matEqKeyEq] at h₁
  linarith
/-- 改写证cPair非正 -/
theorem matNonpos3 (hb': ∀ g, a'.smul g b' = b') {ξ:N.F} (hξ: ∀ᶠ n in atTop, a'.smul (sgZMod5 p 0 n) ξ = ξ) :
    cPair (valSr Φ c b' (e p 0)) ξ ≤ 0 := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 hξ
  obtain ⟨ex, htbAux⟩ := Φ.elimNeZero.impApplyEq (addRightEmbedding m)
  have hc':FMS.TopSuccLe c.toLaxHom (trdegEqCardinal ((fun n => Φ.H (e p n)) ∘ addRightEmbedding m)) b' := by rwa [htbAux]
  have bound := fun n => (ex.powLeDist6 hc' n).trans_eq (mul_comm _ _)
  refine tNonpos (ξ := ξ) bound fun i => ?_
  rw [← mat104 a' (sgZMod5 p 0 (i+m)), hm _ (Nat.le_add_left m i), valSr12 Φ hb' _ (valNeZero3 0), equiv5,
    Equiv.swap_apply_left]
  rfl
/-- 改写证cPair非正 -/
theorem matNonpos4 (hb': ∀ g, a'.smul g b' = b'):cPair (valSr Φ c b' (e p 0)) (valSr Φ c b' (e p 1)) ≤ 0 := by
  refine matNonpos3 Φ hc hb' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [valSr12 Φ hb' _ (valNeZero3 1), equiv5, Equiv.swap_apply_of_ne_of_ne one_ne_zero hn.ne]
/-- L2F.stepCan对差的封闭性 -/
theorem valSrEqMat {x x':M.F} (ho:L2F.IsOpp x x') (hb:L2F.stepCan x x' Φ.b) {v:FpSpace p}
    (hH:L2F.stepCan x x' (Φ.H v)):L2F.stepCan (c.toLaxHom.mapF x) (c.toLaxHom.mapF x') (valSr Φ c b' v) ∧
      cPair (valSr Φ c b' v) (c.toLaxHom.mapF x) = cPair (Φ.H v) x-cPair Φ.b x := by
  obtain ⟨o, -, k⟩ := topDist hc ho hb
  obtain ⟨k', e, -⟩ := mat36 c.toLaxHom o hH
  refine ⟨o.stepA k' k, ?_⟩
  rw [matE, mat760 Φ hc, matE, matE x]
  exact congrArg (· - _) e
/-- 用和控制幂 -/
theorem matBd34 [IsAlgClosed K] (hM:M.mass = 1) (hl:X.IsBalancedAt 0 Φ.H₀) (t:ℝ≥0) :
    mat54 (fun s => (APF.RMA.box (Φ.H (ptVec s)) (t • X.h 0)))^2 ≤ mat54 (fun s => valSr Φ c b' (ptVec s))^2 +
      (p+1)^2*(radius Φ.b^2+t^2*radius (X.f 0)^2-2*t*cPair Φ.b (X.f 0)) := by
  have l := (eqNeElim X 0).symm
  have lb := (evForall Φ hl).symm
  have log23 := fun s:OnePoint (ZMod p) => (matEqEv Φ hl (valNeZero5 s)).symm
  obtain ⟨o, cardFac, kb'⟩ := topDist hc l lb
  have prVec2 := fun s => valSrEqMat Φ hc l lb (log23 s)
  have addBoundMinpolyIdentity := o.smul t
  have label: ∀ s, c.toLaxHom.mapF (APF.RMA.box (Φ.H (ptVec s)) (t • X.h 0)) =
      (APF.RMA.box (valSr Φ c b' (ptVec s)) (APF.RMA.box (c.toLaxHom.mapF Φ.b) (t • c.toLaxHom.mapF (X.h 0)))) := fun s => by
    rw [← addBoundMinpolyIdentity.elimShiftEq (o.smulStepH (prVec2 s).1 t) (o.smulStepH cardFac t), valSr31 Φ hc, antisymmBdEq,
      matEq]
    rw [matEq, matE2, matE2, (mat36 c.toLaxHom o (log23 s)).2.1]
  have suppE: ∀ s, cPair (valSr Φ c b' (ptVec s)) (APF.RMA.box (c.toLaxHom.mapF Φ.b) (t • c.toLaxHom.mapF (X.h 0))) = 0 := fun s => by
    have h₁:cPair Φ.H₀ (X.h 0) = cPair Φ.b (X.h 0) := by
      rw [l.symm.mat61 hl, l.symm.mat61 lb.symm, mat197 Φ hl]
    rw [o.mat151 cardFac (prVec2 s).1 t, matEqZero95 Φ hc (valNeZero5 s), (prVec2 s).2,
      mat329 Φ (zModEq2 X) (valNeZero5 s), h₁, sub_self, mul_zero, add_zero]
  have level:radius (APF.RMA.box (c.toLaxHom.mapF Φ.b) (t • c.toLaxHom.mapF (X.h 0)))^2 =
      radius Φ.b^2+t^2*radius (X.f 0)^2-2*t*cPair Φ.b (X.f 0) := by
    rw [powEqMat, val3, matE2, matWithEq, matWithEq, l.symm.amEqSupp,
      (mat36 c.toLaxHom o lb).2.1, l.symm.mat61 lb.symm]
    ring
  have split := mat366 ((subAppEq2 c.toLaxHom).trans hM) (fun s => valSr Φ c b' (ptVec s))
    (addBoundMinpolyIdentity.box hc.topA (o.smulStepH cardFac t) (o.smulStepH kb' t))
    (fun s => addBoundMinpolyIdentity.boxHz hc.topA (o.smulStepH cardFac t) (o.smulStepH kb' t) (o.smulStepH (prVec2 s).1 t)
      (valSr67 Φ hc _)) (Finset.sum_eq_zero fun s _ => suppE s)
  have up := matBd16 hM c.toLaxHom fun s => (APF.RMA.box (Φ.H (ptVec s)) (t • X.h 0))
  rw [← level]
  refine (pow_le_pow_left₀ (valNN _) up 2).trans_eq (Eq.trans ?_ split)
  exact congrArg (fun z => mat54 z^2) (funext label)
end APF.ResGeo.PerfectInf
end
end

/- P.M45498 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {I:Type} {𝒰:Ultrafilter I}
open PHM
/-- 定义rkBd -/
def UFCls.rkBd {G G':Type} [Group G] [Group G'] {S T:MetDep K G} (E:UFCls 𝒰 S T) (ρ:G' →* G) :
    UFCls 𝒰 (S.rkBd ρ) (T.rkBd ρ) :=
  { toExt := E.toExt.rkBd ρ, U := E.U, U' := E.U', hAppEqCls := E.hAppEqCls, hAppEqCls_2 := E.hAppEqCls_2, grA := E.grA
    act := fun g => E.act (ρ g), act' := fun g => E.act' (ρ g) }
section Ultra
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
/-- 验证点与超平面的valPrimes -/
theorem valPrimes.inlLeDist {N:I → FMS.{0} K} (x: ∀ i, (N i).F) (A:ℝ≥0):valPrimes 𝒰 fun i => (x i).truncate A :=
  AemeasurableFst.FilterDist.lowLeRfl (.of_forall fun i => L2F.lowEqLeft (x i) A)
/-- 由lim推得tendstoGtLam -/
theorem LieRk.tendstoGtLam {N:I → FMS.{0} K} {Ω} (U:LieRk 𝒰 N Ω) (h: ∀ i, (N i).mass = 1) {x} (hx:valPrimes 𝒰 x) :
    Tendsto (fun i => radius (x i)) 𝒰 (𝓝 (radius (U.lim x))) := by
  obtain ⟨V, -, lim⟩ := U.lim8 h
  rw [← lim x hx]
  exact (V.sub35 Unit).tendstoGtLam hx
namespace UFCls
variable {G:Type} [Group G] {S T:MetDep K G} (E:UFCls 𝒰 S T) {x:I → S.src.M.F} (hx:valPrimes 𝒰 x)
include hx
/-- 验证tendstoGtMat17 -/
theorem tendstoGtMat17 (y:S.src.M.F):Tendsto (fun n => cPair (x n) y) 𝒰 (𝓝 (cPair (E.U.lim x) (E.i.lmIff y))) :=
  E.lim6 y ▸ E.U.tendstoGtLim (fun _ => S.src.one) hx (valPrimes.const y)
/-- 构造valPrimes所需见证 -/
theorem valEqLim3 (y:S.src.M.F) :
    valPrimes 𝒰 (fun n => (APF.RMA.box (x n) y)) ∧ E.U.lim (fun n => (APF.RMA.box (x n) y)) = (APF.RMA.box (E.U.lim x) (E.i.lmIff y)) :=
  ⟨hx.box (fun _ => S.src.one) (valPrimes.const y), E.lim6 y ▸ E.U.limE (fun _ => S.src.one) hx (valPrimes.const y)⟩
/-- 验证tendstoGtLim3 -/
theorem tendstoGtLim3 (y y':S.src.M.F) :
    Tendsto (fun n => polyMvP2 y y' (x n)) 𝒰 (𝓝 (polyMvP2 (E.i.lmIff y) (E.i.lmIff y') (E.U.lim x))) :=
  ((E.tendstoGtMat17 hx y).add (E.tendstoGtMat17 hx y')).neg
/-- 验证tendstoGtDist3 -/
theorem tendstoGtDist3 (A:ℝ≥0) :
    Tendsto (fun n => dist (x n) ((x n).truncate A)) 𝒰 (𝓝 (dist (E.U.lim x) ((E.U.lim x).truncate A))) :=
  E.U.lim7 (fun _ => S.src.one) A hx ▸ E.U.tendstoGtDist (fun _ => S.src.one) hx (valPrimes.inlLeDist x A)
end UFCls
end Ultra
variable [IsAlgClosed K]
omit [IsAlgClosed K] in
/-- 化简证明tendstoGtMat25 -/
theorem tendstoGtMat25 {N:I → FMS.{0} K} {Ω} (U:LieRk 𝒰 N Ω) (h: ∀ i, (N i).mass = 1)
    (z:OnePoint (ZMod p) → ∀ i, (N i).F) (hz: ∀ s, valPrimes 𝒰 (z s)) :
    Tendsto (fun i => mat54 fun s => z s i) 𝒰 (𝓝 (mat54 fun s => U.lim (z s))) := by
  obtain ⟨V, -, lim⟩ := U.lim8 h
  have lamGt: ∀ v ∈ Finset.univ.map (ptEmb (K := K) p), L2F.FilterDist 𝒰 (z (Function.invFun (ptEmb p) v)) := fun _ _ => hz _
  simp only [← fun s => lim (z s) (hz s), mat54, frobFp]
  rw [ultraUltrafilterGt p _ _ V (fun i => (h i).le) _ lamGt]
  exact (V.sub35 Unit).tendstoGtLam (filterCardGt p _ _ _ lamGt)
variable {S T:MetDep K (evGL p)} (E:UFCls 𝒰 S T) {X:PHM S.src.a} {ε:I → ℝ}
open IsoRing
omit [IsAlgClosed K] in
/-- 将rankMes写作Φ.H₀.rankMes值 -/
private theorem ZSig.isAlgTendstoEq {M:FMS.{0} K} {a:Action (evGL p) M} {X:PHM a} {η:ℝ} (Φ:ZSig X η) {j} (hj:j ≠ 0) :
    (Φ.H j).rankMes = Φ.H₀.rankMes := by
  obtain ⟨g, rfl⟩ := PerfectInf.zModE3 hj
  rw [← Φ.hToMap g _ (valNeZero3 0)]
  exact FMS.cone3 _ _ _
omit [IsAlgClosed K] in
/-- 构造valPrimes所需见证 -/
private theorem valPrimesGt (hε:Tendsto ε 𝒰 (𝓝 0)) (Φ: ∀ n, ZSig X (ε n)) {j} (hj:j ≠ 0) :
    valPrimes 𝒰 fun n => (Φ n).H j := by
  refine valPrimes.valToNNRealCoe (x := fun n => (Φ n).H₀) (fun δ hδ => ?_) fun n => (Φ n).isAlgTendstoEq hj
  obtain ⟨A, hA⟩ := valPrimes.const (𝒰 := 𝒰) X.oneInfty3 (δ/2) (half_pos hδ)
  refine ⟨A, ?_⟩
  filter_upwards [hA, hε.eventually (eventually_le_nhds (half_pos hδ))] with n h₁ h₂
  linarith [(Φ n).tail A]
omit [IsAlgClosed K] in
/-- 选取Φ实现Φ'.H j等式 -/
private theorem ZSig.lim14 (hε:Tendsto ε 𝒰 (𝓝 0)) (Φ: ∀ n, ZSig X (ε n)) :
    ∃ Φ':ZSig (X.topNull E.i) 0, ∀ j, Φ'.H j = E.U.lim fun n => (Φ n).H j := by
  have one: ∀ _:I, S.src.M.mass = 1 := fun _ => S.src.one
  have h₀ := valPrimesGt hε Φ (valNeZero3 0)
  refine ⟨{
    H j := E.U.lim fun n => (Φ n).H j
    hToMap g j hj := by simp only [E.srcEqLim _ (valPrimesGt hε Φ hj), fun n => (Φ n).hToMap g j hj]
    smulTopEq c j hc := by simp only [fun n => (Φ n).smulTopEq c j hc]
    tail A := by
      rw [evalInfEq, dist56]
      exact le_of_tendsto_of_tendsto' (E.tendstoGtDist3 h₀ A) (hε.const_add _) fun n => (Φ n).tail A
    norm := by
      rw [evalInfEq, coneEqEq2]
      exact le_of_tendsto_of_tendsto' ((E.U.tendstoGtLam one h₀).sub_const _).abs hε fun n => (Φ n).norm
    mean := le_of_tendsto_of_tendsto' (E.U.tendstoGtLim2 one h₀).abs hε fun n => (Φ n).mean
    comapBd i hi := le_of_tendsto_of_tendsto' (E.tendstoGtLim3 h₀ _ _) hε fun n => (Φ n).comapBd i hi
    hMatBd5 := by
      simp only [nullEq3, coneEqEq2]
      exact le_of_tendsto_of_tendsto' (((E.tendstoGtMat17 h₀ _).add (E.tendstoGtMat17 h₀ _)).sub_const _).abs hε
        fun n => (Φ n).hMatBd5
    finsuppEqAdd := ?_ }, fun _ => rfl⟩
  have label := fun s => E.valEqLim3 (valPrimesGt hε Φ (valNeZero5 s)) (((p:ℝ≥0)/(p+1)) • X.h 0)
  have lim := tendstoGtMat25 E.U one _ fun s => (label s).1
  simp only [fun s => (label s).2, mvPId2] at lim
  simp only [eval25, nullEq3, coneEqEq2]
  exact ge_of_tendsto' ((lim.pow 2).add hε) fun n => (Φ n).finsuppEqAdd
omit [IsAlgClosed K] in
/-- 选取Φ满足valPrimes -/
theorem ZSig.exLimSig (hε:Tendsto ε 𝒰 (𝓝 0)) (Φ: ∀ n, ZSig X (ε n)) :
    ∃ Φ':ZSig (X.topNull E.i) 0,
      (valPrimes 𝒰 (fun n => (Φ n).fromBlocksE) ∧ Φ'.fromBlocksE = E.U.lim fun n => (Φ n).fromBlocksE) ∧
      (valPrimes 𝒰 (fun n => (Φ n).sig) ∧ Φ'.sig = E.U.lim fun n => (Φ n).sig) ∧
      (∀ G, (∀ n, (Φ n).AtTopH3 G (ε n)) → Φ'.AtTopH3 (G.topNull E.i) 0) ∧
      (∀ Z, (∀ n, (Φ n).ElimInr2 (ε n) Z) → Φ'.ElimInr2 0 (E.i.lmIff Z)) ∧
      ∀ Y, (∀ n, (Φ n).inrE (ε n) Y) → Φ'.inrE 0 (Y.topNull E.i) := by
  obtain ⟨Φ', hH⟩ := ZSig.lim14 E hε Φ
  have h₀ := valPrimesGt hε Φ (valNeZero3 0)
  have elimNeZero:IsoEquiv fun k => E.U.lim fun n => (Φ n).H (e p k) := by simpa only [hH] using Φ'.elimNeZero
  obtain ⟨hIsEqIsAlgebraic, hSrc_5⟩ := E.U.valEqLim (fun _ => S.src.one) (x := fun k n => (Φ n).H (e p k)) h₀ (fun n => (Φ n).elimNeZero)
    (fun k n => (Φ n).isAlgTendstoEq (valNeZero3 k)) elimNeZero
  have hb:Φ'.b = E.U.lim fun n => (Φ n).b := by simpa only [ZSig.b, hH] using hSrc_5.symm
  obtain ⟨hSrc_10, hSrc_6⟩ := E.valEqLim3 hIsEqIsAlgebraic ((((p:ℝ≥0)+1)/2) • X.h 0)
  obtain ⟨hSrc_9, hSrc_7⟩ := E.valEqLim3 h₀ ((((p:ℝ≥0)+1)/2) • X.V')
  refine ⟨Φ', ⟨hSrc_10, ?_⟩, ⟨hSrc_9, ?_⟩, fun G hG i hi => ?_, fun Z hZImpl hk => ?_, fun Y hY hk => ?_⟩
  · rw [ZSig.fromBlocksE, hb, PHM.h, nullEq2, ← mvPId2]
    exact hSrc_6.symm
  · rw [ZSig.sig, ZSig.H₀, hH, perfectRingEq, ← mvPId2]
    exact hSrc_7.symm
  · rw [ZSig.H₀, hH]
    exact le_of_tendsto_of_tendsto' (E.tendstoGtLim3 h₀ _ _) hε fun n => hG n i hi
  · simp only [hH, nullEq3, mat146, coneEqEq2]
    exact le_of_tendsto_of_tendsto' ((hε.mul_const _).const_sub _) (E.tendstoGtMat17 h₀ Z)
      fun n => hZImpl n ((iffDist E.i).1 hk)
  · simp only [hH, eval25, nullEq3, nullEq2, ← coneEqEq, coneEqEq2]
    exact ge_of_tendsto' (((((E.tendstoGtMat17 h₀ _).const_mul _).const_add _).add_const _).add (hε.mul_const _))
      fun n => hY n ((iffDist E.i).1 hk)
end APF.ResGeo
end
end

/- P.M05776 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.PerfectSig
open RMA CAT0 PHM PerfectInf
/-- 线性组合证双向比较得x=y -/
theorem xEqY {E:Type*} [MetricSpace E] [RMA E] {x y:E} (h:radius x^2 ≤ radius y^2)
    (h':radius y^2 ≤ cPair x y):x = y :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [intIoi x y]) (sq_nonneg _)))
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] {M N:FMS.{0} K} {a:Action (evGL p) M} {b:Action (evGL p) N}
section IntermediateFieldAlgebraicClosure
variable {X Y A A' C D T:PHM a}
/-- 分情形得Y.IsBalancedAt i (X.f j) -/
theorem eqNeExacts (h:Compatible X Y) (i j:ℕ):Y.IsBalancedAt i (X.f j) :=
  h.impTopSmulEq (evMono i) (by simp) (valNeZero3 j) (by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr ⟨1, by simp⟩, .inl (by simp [hij])])
/-- 分情形得Y.IsBalancedAt i (X.h j) -/
theorem eqNeExacts2 (h:Compatible X Y) (i j:ℕ):Y.IsBalancedAt i (X.h j) :=
  h.impTopLeftNeZeroSmul (evMono i) (by simp) (evMono j) (by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr ⟨1, by simp⟩, .inl (by simp [hij.symm])])
/-- 化简得cPair (X.h i) (Y.f j)=0 -/
theorem valEqZero199 (h:Compatible X Y) {i j:ℕ} (hij:i ≠ j):cPair (X.h i) (Y.f j) = 0 := by
  rw [matE, h.symm.matEqInt2 (evMono i) (valNeZero3 j)]
  simp [hij]
/-- 改写得cPair (X.f i) (Y.f j)=0 -/
theorem valEqZero155 (h:Compatible X Y) {i j:ℕ} (hij:i ≠ j):cPair (X.f i) (Y.f j) = 0 := by
  have h₁ := (eqNeElim Y j).mat61 (eqNeExacts h j i)
  rw [matE, valEqZero199 h.symm hij.symm] at h₁
  exact neg_eq_zero.1 h₁.symm
/-- 改写证核对theorEq的box变换 -/
theorem theorEq (hC:IsBoxSum A D C) (hT:IsBoxSum A' D T) (i:ℕ) :
    (APF.RMA.box (C.f i) (T.h i)) = (APF.RMA.box (A.f i) (A'.h i)) := by
  have o := eqNeElim D i
  have powEqMul := eqNeExacts hC.1 i i
  have hTsubTsubEqMin := eqNeExacts2 hT.1 i i
  rw [f, PHM.h, hC.F (valNeZero3 i), hT.H (evMono i),
    ← o.symm.elimShiftEq (o.stepA powEqMul o.constSmul).symm hTsubTsubEqMin.symm, boxMidEqL _ (A'.h i), ← o.elimShiftEq hTsubTsubEqMin powEqMul,
    o.xId4 (o.stepA hTsubTsubEqMin powEqMul), boxMidEqL]
/-- 由同余性传递IsBoxSum条件 -/
theorem box10 (h:IsBoxSum X Y C) (i:ZApp a b):IsBoxSum (X.topNull i) (Y.topNull i) (C.topNull i) :=
  ⟨(iffMat i).2 h.1, (congrArg i.lmIff h.2.1).trans (coneE _ _ _ _),
    (congrArg i.lmIff h.2.2).trans (coneE _ _ _ _)⟩
/-- 合并V与V'的条件 -/
theorem nullEq4 (X:PHM a) (i:ZApp a b):(X.topNull i).V = i.lmIff X.V ∧ (X.topNull i).V' = i.lmIff X.V' :=
  ⟨(coneE _ _ _ _).symm, (coneE _ _ _ _).symm⟩
/-- 用antisymmBdEq推出d.lmIff -/
theorem tsubEqMinEq {d:ZCom a b} {X':PHM b} (h:d.NullH X X'):d.lmIff X.V = X'.V ∧ d.lmIff X.V' = X'.V' := by
  have hf := fun i => h.F (valNeZero3 i)
  have hh := fun i => h.H (evMono i)
  constructor
  · rw [V, V, f, f, f, f, hf, hf]
    exact antisymmBdEq d.toLaxHom (by rw [X.pairFF0]; exact (hf 0 ▸ hf 1 ▸ X'.pairFF0).le)
  · rw [V', V', PHM.h, PHM.h, PHM.h, PHM.h, hh, hh]
    exact antisymmBdEq d.toLaxHom (by rw [X.conePairing_H_H_eq_zero]; exact (hh 0 ▸ hh 1 ▸ X'.conePairing_H_H_eq_zero).le)
end IntermediateFieldAlgebraicClosure
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X:PHM a} (B:SpectralRep X)
/-- 定义NegZeroBox -/
def NegZeroBox (i:ℕ) (u:M.F):Prop := ∀ δ, (B.ofWt δ).IsBalancedAt i u ∧ cPair u ((B.ofWt δ).f i) = 0
variable {B} {i j:ℕ} {u v:M.F}
/-- 改写得cPair u ((B.ofWt δ).h i)=0 -/
theorem NegZeroBox.valEqZero594 (h:NegZeroBox B i u) (δ):cPair u ((B.ofWt δ).h i) = 0 := by
  rw [(eqNeElim _ i).mat61 (h δ).1, (h δ).2, neg_zero]
/-- 改写传递NegZeroBox条件 -/
theorem NegZeroBox.box (h:NegZeroBox B i u) (h':NegZeroBox B i v):NegZeroBox B i (APF.RMA.box u v) := fun δ =>
  ⟨(eqNeElim _ i).stepA (h δ).1 (h' δ).1, by
    rw [matE, (eqNeElim _ i).matE15 (h δ).1 (h' δ).1, matE _ u, matE _ v, (h δ).2, (h' δ).2, add_zero]⟩
/-- 改写得NegZeroBox B i (t•u) -/
theorem NegZeroBox.smul (h:NegZeroBox B i u) (t:ℝ≥0):NegZeroBox B i (t • u) := fun δ =>
  ⟨(eqNeElim _ i).smulStep (h δ).1 t, by rw [mat4, (h δ).2, mul_zero]⟩
/-- 构造NegZeroBox所需见证 -/
theorem subBox2 (B:SpectralRep X) (γ) (h:j ≠ i):NegZeroBox B i ((B.ofWt γ).f j) := fun δ =>
  ⟨eqNeExacts (B.topBoxH γ δ) i j, valEqZero155 (B.topBoxH γ δ) h⟩
/-- 构造NegZeroBox所需见证 -/
theorem subBox (B:SpectralRep X) (γ) (h:j ≠ i):NegZeroBox B i ((B.ofWt γ).h j) := fun δ =>
  ⟨eqNeExacts2 (B.topBoxH γ δ) i j, valEqZero199 (B.topBoxH γ δ) h⟩
/-- 验证点与超平面的NegZeroBox -/
theorem subMem13 (B:SpectralRep X) (γ γ') (h:j ≠ i):NegZeroBox B i (B.subMemL γ γ' j) :=
  (subBox2 B γ h).box (subBox B γ' h)
/-- 构造L2F.stepCan所需见证 -/
theorem NegZeroBox.subMemL (h:NegZeroBox B i u) (γ γ') :
    L2F.stepCan (B.subMemL γ γ' i) (B.subMemL γ' γ i) u ∧ cPair u (B.subMemL γ γ' i) = 0 := by
  have ge: ∀ δ δ', 0 ≤ cPair u (B.subMemL δ δ' i) := fun δ δ' => by
    simpa only [(h δ).2, h.valEqZero594 δ', add_zero, SpectralRep.subMemL] using matBd u ((B.ofWt δ).f i) ((B.ofWt δ').h i)
  have le := (B.subMem7 γ γ' i).matNonpos u
  exact ⟨(B.subMem7 γ γ' i).comapHA (add_nonneg (ge _ _) (ge _ _)), by linarith [ge γ γ', ge γ' γ]⟩
/-- 把APF.RMA.box化为数乘 -/
theorem icoSmul (B:SpectralRep X) (γ:BddWt (p := p)) (i:ℕ) :
    (APF.RMA.box ((B.ofWt γ.prPr).f i) ((((p:ℝ≥0)+1)/2) • (B.ofWt γ).h i)) = B.subMemL γ.logbSmul γ.smulPr i := by
  have hs := (B.smul ((p+1)/2) γ (γ.smul ((p+1)/2)) fun _ => rfl).H (evMono i)
  rw [PHM.h, ← smulEqEq, ← hs]
  refine theorEq (D := B.ofWt (γ.prPr.logbPr γ.logbSmul)) (B.add _ _ _ fun μ => ?_) (B.add _ _ _ fun μ => ?_) i
  · exact (add_tsub_cancel_of_le (tsub_le_self:γ.logbSmul.1 μ ≤ γ.prPr.1 μ)).symm
  · change _ = _-_+(_-(_-_))
    rw [tsub_tsub_eq_min, min_comm, tsub_add_min]
/-- 把数乘化为B.subMemL -/
theorem exReflEquiv (B:SpectralRep X) (γ γ'):a.smul (sgZMod5 p 0 1) (B.subMemL γ γ' 1) = B.subMemL γ γ' 0 := by
  rw [SpectralRep.subMemL, coneActEq, smul_F _ _ _ (valNeZero3 1), smul_H _ _ _ (evMono 1), equiv5,
    show _ ∘ₗ _ = _ from equiv15 0 1 1, Equiv.swap_apply_right, SpectralRep.subMemL]
end APF.ResGeo.PerfectSig
end
end

/- P.M67619 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.PerfectSig
open RMA CAT0 PHM PerfectInf
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M:FMS.{0} K} {a:Action (evGL p) M} {Y G W Y₁ Y₂:PHM a} {Φ:ZSig Y 0}
/-- 按定义证使Ψ.sig与Φ.sig相等 -/
theorem sig3 {ε:ℝ} (h:Y₁ = Y₂) (Φ:ZSig Y₁ ε): ∃ Ψ:ZSig Y₂ ε, Ψ.sig = Φ.sig ∧ Ψ.fromBlocksE = Φ.fromBlocksE := by
  subst h
  exact ⟨Φ, rfl, rfl⟩
/-- 改写得L2F.stepCan n n' Φ.H₀ -/
theorem sumMat {n n':M.F} (h:L2F.IsOpp n n') (hn:Y.IsBalancedAt 0 n) (hn':Y.IsBalancedAt 0 n')
    (hs: ∀ s, L2F.stepCan n n' (Y.F (ptVec s))) (h₁:Φ.ElimInr2 0 n) (h₂:Φ.ElimInr2 0 n'):L2F.stepCan n n' Φ.H₀ := by
  have sum: ∑ s, cPair (Y.F (ptVec s)) n + ∑ s, cPair (Y.F (ptVec s)) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => h.evalIffEval (hs s)
  exact h.comapHA (by linarith [h₁ hn, h₂ hn'])
/-- 对s归纳得G.IsBalancedAt 2 Φ.H₀ -/
theorem sumMatInl (hc:Compatible G Y) (h₁:Φ.ElimInr2 0 (G.f 2)) (h₂:Φ.ElimInr2 0 (G.h 2)):G.IsBalancedAt 2 Φ.H₀ :=
  sumMat (eqNeElim G 2) (eqNeExacts hc 0 2) (eqNeExacts2 hc 0 2)
    (fun s => hc.symm.impTopSmulEq (evMono 2) (by simp) (valNeZero5 s) (.inl (by
      induction s using OnePoint.rec <;> simp [ptVec]))) h₁ h₂
/-- 推出L2F.stepCan G.V G.V' Φ.H₀ -/
theorem sumStep (hc:Compatible G Y) (h₁:Φ.ElimInr2 0 G.V) (h₂:Φ.ElimInr2 0 G.V'):L2F.stepCan G.V G.V' Φ.H₀ :=
  sumMat G.zeroNeOneSub ((eqNeElim Y 0).stepA (eqNeExacts hc 0 0) (eqNeExacts hc 0 1))
    ((eqNeElim Y 0).stepA (eqNeExacts2 hc 0 0) (eqNeExacts2 hc 0 1)) (fun s => (hc.symm.setoid5 s).2.1) h₁ h₂
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 线性组合得G.IsBalancedAt 1 z -/
theorem matBdMat {z:M.F} (h₀:G.IsBalancedAt 0 z) (hV:L2F.stepCan G.V G.V' z):G.IsBalancedAt 1 z := by
  have o := eqNeElim G 0
  have h₁ := o.matBd (eqNeExacts G.topSmul 0 1) h₀
  have h₂ := o.symm.matBd (eqNeExacts2 G.topSmul 0 1).symm h₀.symm
  have h₃:cPair z G.V+cPair z G.V' = 0 := G.zeroNeOneSub.evalIffEval hV
  rw [V, V', boxMidEqL, boxMidEqL (G.h 0), h₁, h₂] at h₃
  exact (eqNeElim G 1).comapHA (by linarith [o.mat61 h₀])
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 推出polyMvP2 (G.f i) (G.h i) z≤0 -/
theorem valNonpos11 {i:ℕ} {z:M.F} (h:G.IsBalancedAt i z):polyMvP2 (G.f i) (G.h i) z ≤ 0 :=
  (neg_eq_zero.2 ((eqNeElim G i).evalIffEval h)).le
/-- 多项式估算估计和的上界 -/
theorem powBd319 [IsAlgClosed K] (hM:M.mass = 1) (h₁:IsBoxSum Y W Y₁) (h₂:IsBoxSum W Y₂ Y)
    (v₁:Φ.inrE 0 Y₁) (v₂:Φ.inrE 0 Y₂):Y₁.S^2+Y₂.S^2-2*Y.S^2 ≤
      -(2*(p+1))*polyMvP2 (W.f 0) (W.h 0) Φ.H₀+4*((p+1)*radius (W.f 0))^2 := by
  have o := eqNeElim Y 0
  have cW := h₁.1.symm
  have e₂:(APF.RMA.box (Y₂.f 0) (Y.h 0)) = W.h 0 := by rw [h₂.differentiableGtEval.1, boxMidEqL (Y.f 0), o.xId4 (eqNeExacts2 cW 0 0)]
  have w₁ := v₁ (eqNeExacts (h₁.topBoxH Y.topSmul cW) 0 0)
  have w₂ := v₂ (eqNeExacts (h₂.topBox2 cW Y.topSmul) 0 0)
  have n₁:radius (Y₁.f 0)^2 = _ := h₁.2.1 ▸ powEqMat (Y.f 0) (W.f 0)
  have n₂:radius (Y₂.f 0)^2 = _ := h₂.differentiableGtEval.1 ▸ powEqMat (Y.f 0) (W.h 0)
  rw [(eqNeElim W 0).mat61 (eqNeExacts h₁.1 0 0), (eqNeElim W 0).amEqSupp] at n₂
  rw [← h₁.differentiableGtEval.1, red5 hM, red5 hM, n₁] at w₁
  rw [e₂, red5 hM, red5 hM, n₂, (eqNeElim W 0).amEqSupp] at w₂
  rw [polyMvP2]
  nlinarith [sq_nonneg (((p:ℝ)+1)*radius (W.f 0))]
/-- 化简证线性组合得c≤0 -/
theorem cNonpos {u:ℝ≥0 → ℝ} {c D:ℝ} (hu:Tendsto (fun ε => u ε/ε) (𝓝[>] 0) (𝓝 0))
    (h: ∀ᶠ ε in 𝓝[>] (0:ℝ≥0), u ε ≤ -(ε*c)+ε^2*D):c ≤ 0 := by
  have lim:Tendsto (fun ε:ℝ≥0 => -c+ε*D) (𝓝[>] 0) (𝓝 (-c+(0:ℝ≥0)*D)) :=
    Tendsto.mono_left (Continuous.tendsto (by fun_prop) _) nhdsWithin_le_nhds
  have le := le_of_tendsto_of_tendsto hu lim (by
    filter_upwards [h, self_mem_nhdsWithin] with ε h₁ h₂
    have h₃:(0:ℝ) < ε := h₂
    rw [div_le_iff₀ h₃]
    linarith)
  simpa using le
end APF.ResGeo.PerfectSig
end
end

/- P.M02777 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N:FMS.{0} K} {a:Action (evGL p) M} {b:Action (evGL p) N}
open PHM
/-- 组合Λ与dense等结构 -/
structure DenseDenseBaseToNNRealCoeData (X:PHM a) where
  Λ:Set ℝ≥0
  dense:Dense Λ
  P:ℝ≥0 → PHM a
  hMem_6: ∀ l ∈ Λ, ExpSym (l • X) (P l)
  base: ∀ l ∈ Λ, Compatible X (P l)
  compat: ∀ l ∈ Λ, ∀ l' ∈ Λ, Compatible (P l) (P l')
  mono: ∀ l ∈ Λ, ∀ l' ∈ Λ, 0 < l → l < l' → l' < p*l → Le (P l) (P l') ∧ Le (P l') ((p:ℝ≥0) • P l)
/-- 分类证MesEquiv非空 -/
private theorem DenseDenseBaseToNNRealCoeData.sgEqApp [IsAlgClosed K] (hM:M.mass = 1) {X:PHM a} (P:DenseDenseBaseToNNRealCoeData X) {l₀:ℝ≥0}
    (h₀:l₀ ∈ P.Λ) (hpos:0 < l₀) :
    Nonempty (CompatRing.MesEquiv X (P.P l₀) l₀ {t | t ≤ l₀ ∨ p*(l₀:ℝ) ≤ t ∨ t.toNNReal ∈ P.Λ}) := by
  classical
  have hp:(1:ℝ≥0) < p := by exact_mod_cast (Fact.out:p.Prime).one_lt
  have hlt:(l₀:ℝ) < p*l₀ := by exact_mod_cast lt_mul_of_one_lt_left hpos hp
  let Q:ℝ → PHM a := fun t =>
    if t ≤ l₀ then P.P l₀ else if p*(l₀:ℝ) ≤ t then (p:ℝ≥0) • P.P l₀ else P.P t.toNNReal
  have hcaseA: ∀ t ∈ {t:ℝ | t ≤ l₀ ∨ p*(l₀:ℝ) ≤ t ∨ t.toNNReal ∈ P.Λ}, (t ≤ l₀ ∧ Q t = P.P l₀) ∨
      (p*(l₀:ℝ) ≤ t ∧ Q t = (p:ℝ≥0) • P.P l₀) ∨
      ∃ l ∈ P.Λ, t = l ∧ l₀ < l ∧ l < p*l₀ ∧ Q t = P.P l := fun t ht => by
    by_cases h₁:t ≤ l₀
    · exact .inl ⟨h₁, ite_eq_left h₁⟩
    by_cases h₂:p*(l₀:ℝ) ≤ t
    · exact .inr (.inl ⟨h₂, (ite_eq_right h₁).trans (ite_eq_left h₂)⟩)
    obtain ⟨l, rfl⟩: ∃ l:ℝ≥0, t = l := ⟨⟨t, l₀.2.trans (not_le.1 h₁).le⟩, rfl⟩
    refine .inr (.inr ⟨l, by simpa [h₁, h₂] using ht, rfl, by exact_mod_cast not_le.1 h₁,
      by exact_mod_cast not_le.1 h₂, ?_⟩)
    simp only [Q, h₁, h₂, ite_false, Real.toNNReal_coe]
  have ctbleAlgNums: ∀ {W}, (∀ l ∈ P.Λ, Compatible (P.P l) W) → ∀ t ∈ _, Compatible (Q t) W := fun h t ht => by
    obtain ⟨-, e⟩ | ⟨-, e⟩ | ⟨l, hl, -, -, -, e⟩ := hcaseA t ht <;> rw [e]
    exacts [h _ h₀, CompatRing.xSmul (h _ h₀) _, h l hl]
  have hpP:Le (P.P l₀) ((p:ℝ≥0) • P.P l₀) := by simpa only [PHM.xId5] using actSmul (P.P l₀) hp.le
  have ge: ∀ t ∈ _, Le (P.P l₀) (Q t) := fun t ht => by
    obtain ⟨-, e⟩ | ⟨-, e⟩ | ⟨l, hl, -, h₁, h₂, e⟩ := hcaseA t ht <;> rw [e]
    exacts [Le.reflA _, hpP, (P.mono _ h₀ l hl hpos h₁ h₂).1]
  have le: ∀ t ∈ _, Le (Q t) ((p:ℝ≥0) • P.P l₀) := fun t ht => by
    obtain ⟨-, e⟩ | ⟨-, e⟩ | ⟨l, hl, -, h₁, h₂, e⟩ := hcaseA t ht <;> rw [e]
    exacts [hpP, Le.reflA _, (P.mono _ h₀ l hl hpos h₁ h₂).2]
  have hle := fun l hl => (P.hMem_6 l hl).le hM
  have mvPBd4 := P.base _ h₀
  refine CompatRing.sgEqApp hM Q (P.hMem_6 _ h₀).placeA mvPBd4.symm (ctbleAlgNums fun l hl => (P.base l hl).symm)
    (fun s hs t ht => ctbleAlgNums (fun l hl => (ctbleAlgNums (fun l' hl' => P.compat l' hl' l hl) t ht).symm) s hs)
    (fun t ht => ?_) ge le (fun s hs t ht h => ?_) (fun t _ h => ite_eq_left h.le)
    (fun t _ h => (ite_eq_right (hlt.trans_le h).not_ge).trans (ite_eq_left h)) (fun t ht => ?_) fun t ht h => ?_
  · obtain ⟨-, e⟩ | ⟨-, e⟩ | ⟨l, hl, -, -, -, e⟩ := hcaseA t ht <;> rw [e]
    exacts [(P.hMem_6 _ h₀).placeA, by simpa using (P.hMem_6 _ h₀).placeA.powGe2 hM 1, (P.hMem_6 l hl).placeA]
  · obtain ⟨-, e⟩ | ⟨h₁, e⟩ | ⟨l, hl, rfl, h₁, h₂, e⟩ := hcaseA s hs
    · exact e ▸ ge t ht
    · rw [e, show Q t = _ from (ite_eq_right (hlt.trans_le (h₁.trans h)).not_ge).trans (ite_eq_left (h₁.trans h))]
      exact Le.reflA _
    obtain ⟨h₃, -⟩ | ⟨-, e'⟩ | ⟨l', hl', rfl, h₃, h₄, e'⟩ := hcaseA t ht
    · exact absurd (h.trans h₃) (by exact_mod_cast h₁.not_ge)
    · exact e' ▸ le _ hs
    rw [e, e']
    rcases (NNReal.coe_le_coe.1 h).eq_or_lt with rfl | h
    · exact Le.reflA _
    · exact (P.mono l hl l' hl' (hpos.trans h₁) h (h₄.trans (mul_lt_mul_of_pos_left h₁ (zero_lt_one.trans hp)))).1
  · obtain ⟨h₁, e⟩ | ⟨h₁, e⟩ | ⟨l, hl, rfl, h₁, h₂, e⟩ := hcaseA t ht <;> rw [e]
    · exact (actSmul X (Real.toNNReal_le_iff_le_coe.2 ((min_le_left _ _).trans h₁))).trans (hle _ h₀).1
        (CompatRing.xSmul mvPBd4 _)
    · have := (hle _ h₀).1.smul p
      rwa [PHM.mul29, ← Real.toNNReal_coe (r := p*l₀), NNReal.coe_mul, NNReal.coe_natCast,
        ← min_eq_right h₁] at this
    · rw [min_eq_left (by exact_mod_cast h₂.le), Real.toNNReal_coe]
      exact (hle l hl).1
  · have key: ∀ l ∈ P.Λ, Le (P.P l) ((p*(l:ℝ)).toNNReal • X) := fun l hl => by
      have := (hle l hl).2
      rwa [PHM.mul29, ← Real.toNNReal_coe (r := p*l), NNReal.coe_mul, NNReal.coe_natCast] at this
    obtain ⟨h₁, e⟩ | ⟨h₁, e⟩ | ⟨l, hl, rfl, h₁, h₂, e⟩ := hcaseA t ht <;> rw [e]
    · exact le_antisymm h h₁ ▸ key _ h₀
    · have := (hle _ h₀).2.smul p
      rw [PHM.mul29, PHM.mul29] at this
      refine this.trans (actSmul X ?_) (mvPBd4.symm.smul _ _)
      rw [Real.le_toNNReal_iff_coe_le (mul_nonneg p.cast_nonneg (l₀.2.trans h))]
      push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h₁ p.cast_nonneg
    · exact key l hl
/-- 转换数域证SpectralRep非空 -/
theorem DenseDenseBaseToNNRealCoeData.outPr [IsAlgClosed K] (hM:M.mass = 1) {X:PHM a} (P:DenseDenseBaseToNNRealCoeData X) :
    Nonempty (SpectralRep X) := by
  have hp:(1:ℝ≥0) < p := by exact_mod_cast (Fact.out:p.Prime).one_lt
  obtain ⟨l₀, h₀, h₁, h₂⟩ := P.dense.exists_between hp
  obtain ⟨R⟩ := P.sgEqApp hM h₀ (zero_lt_one.trans h₁)
  have hD:Dense {t:ℝ | t ≤ l₀ ∨ p*(l₀:ℝ) ≤ t ∨ t.toNNReal ∈ P.Λ} := fun t => by
    rcases le_total t l₀ with h | h
    · exact subset_closure (.inl h)
    · obtain ⟨l, rfl⟩: ∃ l:ℝ≥0, t = l := ⟨⟨t, l₀.2.trans h⟩, rfl⟩
      exact map_mem_closure NNReal.continuous_coe (P.dense l) fun x hx => .inr (.inr (by simpa using hx))
  obtain ⟨S⟩ := R.polyEqEval8 hM hD (P.hMem_6 _ h₀).placeA
  exact S.outPr (by exact_mod_cast h₁) (by exact_mod_cast h₂) hM
end APF.ResGeo
end
end

/- P.M52497 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.PerfectInf
open RMA CAT0 BinFm
section Cone
variable {X:Type*} [MetricSpace X] [RMA X] [CAT0 X] {x y z:X} {n:ℝ}
/-- 推出n≤cPair x (APF.RMA.box x y) -/
theorem nLeMat (hx:radius x^2 = n) (hxy:cPair x y = 0):n ≤ cPair x (APF.RMA.box x y) := by
  have := matBd x x y
  rwa [matEqPow, hx, hxy, add_zero] at this
/-- 推出radius (APF.RMA.box x y)^2=2*n -/
theorem pow122 (hx:radius x^2 = n) (hy:radius y^2 = n) (hxy:cPair x y = 0) :
    radius (APF.RMA.box x y)^2 = 2*n := by rw [powEqMat, hx, hy, hxy]; ring
/-- 改写证核对box对半径的影响 -/
theorem sqEqNonnegEq4 (hx:radius x^2 = n) (hy:radius y^2 = n) (hz:radius z^2 = n) (hxy:cPair x y = 0)
    (hxz:cPair x z = 0):radius (APF.RMA.box x y) = radius (APF.RMA.box x z) :=
  (sq_eq_sq₀ (valNN _) (valNN _)).1 (by rw [pow122 hx hy hxy, pow122 hx hz hxz])
/-- 推出cPair (APF.RMA.box x y) z≤n -/
theorem matLeN (hx:radius x^2 = n) (hy:radius y^2 = n) (hz:radius z^2 = n) (hxy:cPair x y = 0)
    (hxz:cPair x z = 0):cPair (APF.RMA.box x y) z ≤ n := by
  have h₁ := matBd (APF.RMA.box x y) x z
  have h₂ := (le_abs_self _).trans (matLeMul (APF.RMA.box x y) (APF.RMA.box x z))
  rw [← sqEqNonnegEq4 hx hy hz hxy hxz, ← pow_two, pow122 hx hy hxy] at h₂
  have h₃ := nLeMat hx hxy
  rw [matE] at h₃
  linarith
/-- 改写证y换成z不改变box -/
theorem wMatEq (hx:radius x^2 = n) (hy:radius y^2 = n) (hz:radius z^2 = n) (hxy:cPair x y = 0)
    (hxz:cPair x z = 0) (h:n ≤ cPair (APF.RMA.box x y) z):(APF.RMA.box x y) = (APF.RMA.box x z) := by
  refine wId (sqEqNonnegEq4 hx hy hz hxy hxz).le ?_
  have h₃ := nLeMat hx hxy
  rw [matE] at h₃
  rw [pow122 hx hz hxz]
  linarith
end Cone
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M:FMS.{0} K}
/-- 将card值化为p+1 -/
theorem onePtE:Fintype.card (OnePoint (ZMod p)) = p+1 :=
  (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])
/-- 选取h满足radius -/
theorem admEqRange (z:OnePoint (ZMod p) → M.F): ∃ h:MonotoneZero p M, h.MatEnd ∧ radius h = mat54 z ∧
    mat54 z^2 = ∑ s, monEnd.intSubr (ptEmb p s) (z s) h-h.rHEqSupp := by
  classical
  have H := sm52 p (Finset.univ.map (ptEmb (K := K) p)) fun v => z (Function.invFun (ptEmb p) v)
  refine ⟨_, H.fin, smId7 p _ _ OnePoint.infty, ?_⟩
  rw [mat54, frobFp, ← smId7, ← H.eq, monEnd.TotalTop, Finset.sum_map]
  simp only [Function.leftInverse_invFun (ptEmb (K := K) p).injective _]
/-- 逐项比较证有限和非正 -/
theorem univNonpos [DecidableEq (OnePoint (ZMod p))] (z:OnePoint (ZMod p) → M.F) {a b:OnePoint (ZMod p)}
    (hab:a ≠ b) {c:ℝ≥0} (hc:(c:ℝ) = p-1): ∑ s ∈ (Finset.univ.erase a).erase b,
      (mat54 z^2-mat54 z*radius (APF.RMA.box (APF.RMA.box (z a) (z b)) (c • z s))) ≤ 0 := by
  obtain ⟨h, hfin, hn, hdegAux⟩ := admEqRange z
  set T := (Finset.univ.erase a).erase b with hT
  have hb:b ∈ Finset.univ.erase a := by simp [hab.symm]
  have hcard:(T.card:ℝ) = c := by
    have:T.card+1+1 = p+1 := by
      rw [hT, Finset.card_erase_add_one hb, Finset.card_erase_add_one (Finset.mem_univ a), Finset.card_univ,
        onePtE]
    have:(T.card:ℝ)+1+1 = p+1 := by exact_mod_cast this
    linarith
  have two := addLeMat p ((ptEmb (K := K) p).injective.ne hab) (z a) (z b) hfin
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb, ← hT] at hdegAux
  have node: ∀ s, cPair h (monEnd.coeffEqSupp _ (APF.RMA.box (z a) (z b)))+c*monEnd.intSubr (ptEmb p s) (z s) h ≤
      mat54 z*radius (APF.RMA.box (APF.RMA.box (z a) (z b)) (c • z s)) := fun s => by
    have h₁ := monEnd.matBd5 h (monEnd.coeffEqSupp _ (APF.RMA.box (z a) (z b))) (ptEmb p s)
    have h₂ := mul_le_mul_of_nonneg_left (monEnd.matBd3 h (ptEmb p s) (z s)) c.coe_nonneg
    have h₃ := matBd (h.rHBd (ptEmb p s)) (APF.RMA.box (z a) (z b)) (c • z s)
    have h₄ := (le_abs_self _).trans (matLeMul (h.rHBd (ptEmb p s)) (APF.RMA.box (APF.RMA.box (z a) (z b)) (c • z s)))
    rw [monEnd.zId3] at h₁
    rw [matE2, matE _ (z s)] at h₃
    rw [monEnd.matMatEq, hn] at h₄
    linarith
  have sum := Finset.sum_le_sum fun s (_:s ∈ T) => node s
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hcard] at sum
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  have := mul_le_mul_of_nonneg_left two c.coe_nonneg
  rw [hdegAux]
  linarith
/-- z b换成z s不改变box -/
theorem outPrEq2 (z:OnePoint (ZMod p) → M.F) {n:ℝ} (hn: ∀ s, radius (z s)^2 = n)
    (h0: ∀ s s', s ≠ s' → cPair (z s) (z s') = 0) (hS:(p^2+1)*n ≤ mat54 z^2) {a b s:OnePoint (ZMod p)}
    (hab:a ≠ b) (hasAux:a ≠ s) (hbs:b ≠ s):(APF.RMA.box (z a) (z b)) = (APF.RMA.box (z a) (z s)) := by
  classical
  have hp:(1:ℝ) < p := by exact_mod_cast (Fact.out:p.Prime).one_lt
  obtain ⟨c, hc⟩: ∃ c:ℝ≥0, (c:ℝ) = p-1 := ⟨⟨p-1, by linarith⟩, rfl⟩
  have hS0:0 ≤ mat54 z := valNN _
  have sq: ∀ t, radius (APF.RMA.box (APF.RMA.box (z a) (z b)) (c • z t))^2 = (2+(p-1)^2)*n+2*(p-1)*cPair (APF.RMA.box (z a) (z b)) (z t) :=
    fun t => by
      rw [powEqMat, pow122 (hn a) (hn b) (h0 a b hab), val3, mul_pow, hn, matE2, hc]
      ring
  have le: ∀ t ∈ (Finset.univ.erase a).erase b, 0 ≤ mat54 z^2-mat54 z*radius (APF.RMA.box (APF.RMA.box (z a) (z b)) (c • z t)) := by
    intro t ht
    have hat:a ≠ t := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)).symm
    have h₁ := matLeN (hn a) (hn b) (hn t) (h0 a b hab) (h0 a t hat)
    have h₂:radius (APF.RMA.box (APF.RMA.box (z a) (z b)) (c • z t)) ≤ mat54 z := by
      refine (sq_le_sq₀ (valNN _) hS0).1 ?_
      rw [sq t]
      nlinarith
    nlinarith
  have hs:s ∈ (Finset.univ.erase a).erase b := by simp [hasAux.symm, hbs.symm]
  have h₁ := (Finset.single_le_sum le hs).trans (univNonpos z hab hc)
  have h₂:mat54 z^2 ≤ radius (APF.RMA.box (APF.RMA.box (z a) (z b)) (c • z s))^2 := by
    nlinarith [sq_nonneg (mat54 z-radius (APF.RMA.box (APF.RMA.box (z a) (z b)) (c • z s)))]
  refine wMatEq (hn a) (hn b) (hn s) (h0 a b hab) (h0 a s hasAux) ?_
  rw [sq s] at h₂
  nlinarith
end APF.ResGeo.PerfectInf
end
end

/- P.M97127 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N:FMS.{0} K} {a:Action (evGL p) M} {a₂:Action (evGL p) N}
open PHM PerfectInf
namespace ZSig
variable {X G:PHM a} (Φ:ZSig X 0)
/-- 改写得radius Φ.H₀^2=X.eval4 -/
theorem powEqEvalE:radius Φ.H₀^2 = X.eval4 := by
  rw [eval4, sub_eq_zero.1 (abs_nonpos_iff.1 Φ.norm)]
/-- 推出G.IsBalancedAt i Φ.H₀ -/
private theorem AtTopH3.gen6 (h:Φ.AtTopH3 G 0) {i:ℕ} (hi:i ≤ 2):G.IsBalancedAt i Φ.H₀ :=
  negNonposMat (h i hi)
/-- 推出X.IsBalancedAt i Φ.H₀ -/
private theorem gen6 {i:ℕ} (hi:i ≤ 2):X.IsBalancedAt i Φ.H₀ := negNonposMat (Φ.comapBd i hi)
/-- 构造L2F.stepCan所需见证 -/
theorem AtTopH3.zEqMat (h:Φ.AtTopH3 G 0) :
    G.IsBalancedAt 0 Φ.b ∧ ∀ v ψ, NZFS p ψ → ψ v ≠ 0 → L2F.stepCan (G.F (zMod14 succInj v)) (G.H (finsuppDom succInj ψ)) Φ.b ∧
      cPair Φ.b (G.F (zMod14 succInj v)) = 0 ∧ cPair Φ.b (G.H (finsuppDom succInj ψ)) = 0 :=
  ⟨evForall Φ (h.gen6 Φ (by norm_num)), fun _ _ hψ hvAux =>
    ⟨zMod99 Φ (h.gen6 Φ le_rfl) hψ hvAux, mat302 Φ (h.gen6 Φ le_rfl) hψ hvAux⟩⟩
/-- 验证点与超平面的L2F.stepCan -/
theorem zEqZero7 (h:polyMvP2 (G.f 2) (G.h 2) Φ.H₀ ≤ 0) {v ψ} (hψ:NZFS p ψ) (h0:ψ (e p 0) = 0)
    (hvAux:ψ v ≠ 0):L2F.stepCan (G.F (zMod14 succInj v)) (G.H (finsuppDom succInj ψ)) Φ.H₀ ∧ cPair Φ.H₀ (G.H (finsuppDom succInj ψ)) = 0 :=
  zEqZero5 Φ (negNonposMat h) (valNeZero3 0) hψ h0 hvAux
/-- 构造G.IsBalancedAt所需见证 -/
theorem stepStep {ε:ℝ} (Φ:ZSig X ε) (hc:Compatible X G) (h:polyMvP2 (G.f 2) (G.h 2) Φ.H₀ ≤ 0) (i:ℕ) :
    G.IsBalancedAt (i+1) Φ.b ∧ G.IsBalancedAt (i+1) Φ.fromBlocksE := by
  have hb := zModMat5 Φ (negNonposMat h) i
  have ho := eqNeElim G (i+1)
  exact ⟨hb, ho.stepA hb (ho.smulStep (hc.inl21 G (Nat.succ_ne_zero i).symm) _)⟩
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 验证和满足L2F.stepCan -/
private theorem sumStep {z:M.F} (h₀:X.IsBalancedAt 0 z) (h₁:X.IsBalancedAt 1 z) :
    L2F.stepCan X.V X.V' z ∧ cPair z X.V = cPair z (X.f 0)+cPair z (X.f 1) := by
  have hf := inlRoot X (i := 1) (j := 0) one_ne_zero
  have hh := X.topSmul.inl21 X (i := 1) (j := 0) zero_ne_one
  exact ⟨(eqNeElim X 1).boxHz (eqNeElim X 0) hf hh h₁ h₀, (eqNeElim X 1).matBd hf h₁⟩
/-- 把和化为积 -/
private theorem matEqPow22:cPair Φ.H₀ (X.f 0)+cPair Φ.H₀ (X.f 1) = (p+1)*radius (X.f 0)^2 :=
  sub_eq_zero.1 (abs_nonpos_iff.1 Φ.hMatBd5)
/-- 验证积满足L2F.stepCan -/
theorem atTopTop:L2F.stepCan X.V X.V' Φ.H₀ ∧ cPair Φ.H₀ X.V = (p+1)*radius (X.f 0)^2 :=
  (sumStep (Φ.gen6 zero_le_two) (Φ.gen6 one_le_two)).imp_right fun h => h.trans Φ.matEqPow22
/-- 线性组合，将cPair化为差 -/
theorem mat201:cPair Φ.H₀ (X.f 1) = (p+1)*radius (X.f 0)^2/2-Φ.g := by
  rw [g]
  linarith [Φ.matEqPow22]
/-- 环化简，将cPair化为和 -/
theorem matEqPow15:cPair Φ.b (X.f 0) = (p+1)*radius (X.f 0)^2/2+Φ.g := by
  rw [mat197 Φ (Φ.gen6 zero_le_two), g]
  ring
/-- 推出X.IsBalancedAt 0 Φ.b -/
private theorem genZeroLeTwo:X.IsBalancedAt 0 Φ.b := evForall Φ (Φ.gen6 zero_le_two)
/-- 将cPair化为相反数 -/
private theorem matEqPow16:cPair Φ.b (X.h 0) = -((p+1)*radius (X.f 0)^2/2+Φ.g) := by
  rw [(eqNeElim X 0).mat61 Φ.genZeroLeTwo, matEqPow15]
/-- 将box值化为Φ.b -/
theorem add308:(APF.RMA.box Φ.fromBlocksE ((((p:ℝ≥0)+1)/2) • X.f 0)) = Φ.b :=
  ((eqNeElim X 0).symm.smul _).xId4 ((eqNeElim X 0).symm.smulStepH Φ.genZeroLeTwo.symm _)
/-- 转换数域，把幂化为和 -/
theorem pow130:radius Φ.b^2 = (p+1)^2*radius (X.f 0)^2/4+(p+1)*Φ.g+radius Φ.fromBlocksE^2 := by
  rw [fromBlocksE, powEqMat, val3, matE2, matEqPow16, (eqNeElim X 0).amEqSupp]
  push_cast
  ring
/-- 线性组合，将cPair化为幂 -/
theorem matEqPow9:cPair Φ.sig Φ.fromBlocksE = radius Φ.fromBlocksE^2 := by
  have l := eqNeElim X 0
  have V := X.zeroNeOneSub
  have hh := X.topSmul.inl21 X (i := 1) (j := 0) zero_ne_one
  obtain ⟨sub64, hGenLeRfl⟩ := sumStep Φ.genZeroLeTwo (zModMat5 Φ (Φ.gen6 le_rfl) 0)
  obtain ⟨sr34, hSubr18⟩ := sumStep l.constConst hh
  have locFinrankCondition:X.IsBalancedAt 0 X.V' := l.stepA l.constConst (X.topSmul.inl21 X one_ne_zero)
  have hSigEqStep:X.IsBalancedAt 0 Φ.sig := l.stepA (Φ.gen6 zero_le_two) (l.smulStep locFinrankCondition _)
  have h₁:cPair (X.h 0) (X.f 1) = 0 := by
    rw [matE, X.topSmul.matEqInt2 (evMono 0) (valNeZero3 1)]
    simp
  have h₂:cPair (X.h 0) (X.f 0) = -radius (X.f 0)^2 := (matE _ _).trans (mat21 l).2.1
  have h₃:cPair (X.h 0) Φ.H₀ = cPair Φ.b (X.h 0) := by
    rw [matE, l.mat61 (Φ.gen6 zero_le_two), l.mat61 Φ.genZeroLeTwo, mat197 Φ (Φ.gen6 zero_le_two)]
  have hMat131:cPair Φ.b Φ.sig = radius Φ.b^2+((p:ℝ)+1)/2*cPair Φ.b (X.h 0) := by
    rw [sig, V.symm.mat151 Φ.atTopTop.1.symm sub64.symm, V.mat61 sub64, hGenLeRfl, (mat355 Φ (Φ.gen6 le_rfl) 0).1,
      matE, matEqPow2 Φ (valNeZero3 0), l.mat61 Φ.genZeroLeTwo]
    push_cast
    ring
  have hMat209:cPair (X.h 0) Φ.sig = cPair Φ.b (X.h 0)+((p:ℝ)+1)/2*radius (X.f 0)^2 := by
    rw [sig, V.symm.mat151 Φ.atTopTop.1.symm sr34.symm, V.mat61 sr34, hSubr18, h₁, h₂, h₃]
    push_cast
    ring
  have hPowE7 := Φ.pow130
  rw [fromBlocksE, l.symm.mat151 Φ.genZeroLeTwo.symm hSigEqStep.symm, matE, hMat131, matE Φ.sig, hMat209, matEqPow16, ← fromBlocksE]
  push_cast
  linarith
variable [IsAlgClosed K] (hM:M.mass = 1)
include hM
omit [IsAlgClosed K] in
/-- 环化简得radius Φ.sig^2=X.S^2 -/
theorem sigEqPow:radius Φ.sig^2 = X.S^2 := by
  have hV:radius X.V'^2 = 2*radius (X.f 0)^2 := by
    rw [X.zeroNeOneSub.amEqSupp, PHM.V, powEqMat, X.pairFF0, X.pow12 (valNeZero3 1)]
    ring
  rw [sig, powEqMat, powEqEvalE, red5 hM, val3, mul_pow, hV, matE2, X.zeroNeOneSub.mat61 Φ.atTopTop.1,
    Φ.atTopTop.2]
  push_cast
  ring
section smCompletion
variable {a':Action (evGL p) N} {c:ZCom (a.comp (valEqOne7 p succInj)) a'} {b':N.F}
  (hc:FMS.TopSuccLe c.toLaxHom Φ.b b')
include hc
/-- 清分母时用幂控制和 -/
private theorem valSrLeMat:(p^2+1)*radius (valSr Φ c b' (e p 0))^2+p*(X.S^2-2*radius Φ.fromBlocksE^2) ≤
    mat54 (fun s => valSr Φ c b' (ptVec s))^2 := by
  have h₁ := Φ.finsuppEqAdd.trans_eq (add_zero _)
  have h₂ := matBd34 Φ hc hM (Φ.gen6 zero_le_two) ((p:ℝ≥0)/(p+1))
  have hk:(p:ℝ)+1 ≠ 0 := by positivity
  have h₃:((p:ℝ)+1)^2*(radius Φ.b^2+(((p:ℝ≥0)/(p+1):ℝ≥0):ℝ)^2*radius (X.f 0)^2 -
      2*(((p:ℝ≥0)/(p+1):ℝ≥0):ℝ)*cPair Φ.b (X.f 0)) =
      (p+1)^2*radius Φ.b^2+p^2*radius (X.f 0)^2-2*p*(p+1)*cPair Φ.b (X.f 0) := by
    push_cast
    field_simp
  rw [h₃, matEqPow15, pow130] at h₂
  rw [red5 hM] at h₁
  rw [valEqPow2 Φ hc (valNeZero3 0), powEqEvalE, red5 hM, pow130]
  linarith
/-- 用和控制X.S^2/2 -/
private theorem powLeMat25 (hb': ∀ g, a'.smul g b' = b') :
    X.S^2/2 ≤ radius Φ.fromBlocksE^2+cPair (valSr Φ c b' (e p 0)) (valSr Φ c b' (e p 1)) := by
  have h₁ := Φ.valSrLeMat hM hc
  have h₂ := matLePow8 ((subAppEq2 c.toLaxHom).trans hM) (fun s => valSr Φ c b' (ptVec s))
    (fun s => valEqPow2 Φ hc (valNeZero5 s)) fun _ _ h => mat274 Φ hb' h
  rw [valEqPow2 Φ hc (valNeZero3 0)] at h₁
  have hp:(0:ℝ) < p := by exact_mod_cast (Fact.out:p.Prime).pos
  refine le_of_mul_le_mul_left ?_ hp
  linarith
end smCompletion
/-- 用幂控制X.S^2/2 -/
theorem powBd176:X.S^2/2 ≤ radius Φ.fromBlocksE^2 := by
  obtain ⟨O', c, b', hc, hb'⟩ := exZFix ⟨M, a.comp (valEqOne7 p succInj), hM⟩ Φ.b Φ.filterIsClEq
  linarith [Φ.powLeMat25 hM hc hb', matNonpos4 Φ hc hb']
/-- 选取Q满足c.NullH -/
theorem appBd (hb:radius Φ.fromBlocksE^2 ≤ X.S^2/2) {a':Action (evGL p) N} (c:ZCom (a.comp (valEqOne7 p succInj)) a')
    {b':N.F} (hc:FMS.TopSuccLe c.toLaxHom Φ.b b') (hb': ∀ g, a'.smul g b' = b') :
    ∃ Q:SubFlag a', (∀ v, Q.F v = (APF.RMA.box (c.lmIff (Φ.H v)) b')) ∧ Q.AtTopHQ ∧
      (p^2+1)*radius (Q.F (e p 0))^2 ≤ mat54 (fun s => Q.F (ptVec s))^2 ∧
      dist (Q.F (e p 0)) ((((p:ℝ≥0)+1)/2) • c.lmIff (X.f 1))^2 = X.S^2/2 ∧
      ∀ G:PHM a, Φ.AtTopH3 G 0 → ∃ G':PHM a', c.NullH (G.rkBd succInj) G' ∧ Q.AtTopH3 G' := by
  have hbl:radius Φ.fromBlocksE^2 = X.S^2/2 := le_antisymm hb (Φ.powBd176 hM)
  have suppE:cPair (valSr Φ c b' (e p 0)) (valSr Φ c b' (e p 1)) = 0 :=
    le_antisymm (matNonpos4 Φ hc hb') (by linarith [Φ.powLeMat25 hM hc hb'])
  have star:(p^2+1)*radius (valSr Φ c b' (e p 0))^2 ≤ mat54 (fun s => valSr Φ c b' (ptVec s))^2 := by
    have := Φ.valSrLeMat hM hc
    rw [hbl] at this
    linarith
  have flat:(APF.RMA.box (valSr Φ c b' (e p 0+e p 1)) (valSr Φ c b' (e p 1))) = (APF.RMA.box (valSr Φ c b' (e p 0)) (valSr Φ c b' (e p 1))) := by
    have := outPrEq2 (fun s => valSr Φ c b' (ptVec s))
      (fun s => (valEqPow2 Φ hc (valNeZero5 s)).trans (valEqPow2 Φ hc (valNeZero3 0)).symm)
      (fun _ _ h => (mat274 Φ hb' h).trans suppE) star (a := OnePoint.infty) (b := (1:ZMod p))
      (s := (0:ZMod p)) (OnePoint.infty_ne_coe _) (OnePoint.infty_ne_coe _) (by simp)
    simp only [ptVec, one_smul, zero_smul, add_zero] at this
    rw [boxMidEqL, this, boxMidEqL]
  refine ⟨⟨valSr Φ c b', fun g _ => valSr12 Φ hb' g, fun r v hr => by rw [valSr, Φ.smulTopEq r v hr, valSr], valSrEqZero3 Φ hc, suppE,
    flat⟩, fun _ => rfl, fun _ => matNonpos3 Φ hc hb', star, ?_, fun G hG => ?_⟩
  ·
    have signE:X.IsBalancedAt 2 Φ.H₀ := Φ.gen6 le_rfl
    have h₁ := (valSrEqMat Φ hc (eqNeElim X 1) (zModMat5 Φ signE 0) (Φ.gen6 one_le_two)).2
    rw [(mat355 Φ signE 0).1, mat201] at h₁
    change dist (valSr Φ c b' (e p 0)) _^2 = _
    rw [ZCom.lmIff, intIoi, val3, matE2, h₁, valEqPow2 Φ hc (valNeZero3 0), powEqEvalE, red5 hM,
      pow130, hbl, matWithEq, X.pow12 (valNeZero3 1)]
    push_cast
    ring
  ·
    have signE:G.IsBalancedAt 2 Φ.H₀ := hG.gen6 Φ le_rfl
    have cardFac := zModMat5 Φ signE 0
    have trEqMul:G.IsBalancedAt 1 (Φ.H (e p 1)) := by
      simpa using (zEqZero5 Φ signE (v := e p 0) (valNeZero3 1) (evMono 0) (by simp) (by simp)).1
    have hk:c.DifferentiableIcc (G.rkBd succInj) := by
      rw [ZCom.DifferentiableIcc, coeff10, rkBd2]
      exact (topDist hc (eqNeElim G 1) cardFac).1
    have evalIff3 := null6 c hk
    refine ⟨_, evalIff3, ?_⟩
    rw [SubFlag.AtTopH3, IsBalancedAt, IsBalancedAt, evalIff3.1, evalIff3.2, coeff10, rkBd2]
    exact ⟨(valSrEqMat Φ hc (eqNeElim G 1) cardFac (hG.gen6 Φ one_le_two)).1, (valSrEqMat Φ hc (eqNeElim G 1) cardFac trEqMul).1⟩
end ZSig
/-- 双向比较得ExpSym X P -/
theorem leLeSq [IsAlgClosed K] (hM:M.mass = 1) {X P:PHM a} (hc:Compatible X P) {x:ℝ}
    (hx:x ≤ X.S^2) (hs:(p^2+1)*radius (P.f 0)^2 ≤ P.eval4)
    (hd:dist (P.f 0) ((((p:ℝ≥0)+1)/2) • X.f 0)^2 ≤ x/2):ExpSym X P := by
  have hu := redNull hM hs
  refine ⟨hc, hu, le_antisymm (completionBd hM X hu) ((sq_le_sq₀ dist_nonneg (valNN _)).1 ?_)⟩
  rw [intIoi, val3, matE2, matE] at hd
  push_cast at hd
  change completionE X P^2 ≤ X.S^2
  rw [completionEqPow hc]
  linarith
end APF.ResGeo
end
end

/- P.M85987 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.PerfectSrc
open RMA CAT0
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] {M N:FMS.{0} K} {a:Action (evGL p) M} {a₂:Action (evGL p) N}
open PHM PerfectInf
/-- 对s归纳证coordFn为零 -/
theorem finsuppLapplyEqZero {n:ℕ} (hn:n ≠ 1) (s:OnePoint (ZMod p)) :
    coordFn p 2 ((valEqOne7 p succInj (sgZMod5 p 0 n)).1 (ptVec s)) = 0 := by
  have h₀:(valEqOne7 p succInj (sgZMod5 p 0 n)).1 (e p 0) = e p 0 := sgRangeEq succInj _ zeroNotRange
  have h₁:(valEqOne7 p succInj (sgZMod5 p 0 n)).1 (e p 1) = e p (n+1) := by
    have := zMod22 succInj (sgZMod5 p 0 n) (e p 0)
    simpa using this
  have h₂:coordFn p 2 (e p (n+1)) = 0 := by
    rw [finsuppLapplyE2, ite_eq_right (by omega)]
  induction s using OnePoint.rec with
  | infty => exact (congrArg _ h₁).trans h₂
  | coe s => simp [ptVec, h₀, h₁, h₂]
/-- 改写证使coordFn与0相等 -/
theorem finsuppLapply12 {v:FpSpace p} (hvAux:v ≠ 0) (h:coordFn p 2 v = 0) :
    ∃ j, coordFn p 2 (e p j) = 0 ∧ finsuppCombination v (e p j) ≠ 0 := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hvAux
  refine ⟨j, ?_, ?_⟩
  · rw [finsuppLapplyE2, ite_eq_right]
    rintro rfl
    exact hj h
  · rwa [zFlipEq, finsuppLapply3]
/-- 构造cPair所需见证 -/
theorem mat268 (X:PHM a) {A:M.Sub Unit}
    (hA: ∀ v ψ, coordFn p 2 v = 0 → NZFS p ψ → ψ v ≠ 0 → L2F.PairingsAt (X.F v) (X.H ψ) A) {v:FpSpace p}
    (hvAux:v ≠ 0) (h:coordFn p 2 v = 0):cPair (L2F.ofLatEl A) (X.F v) = 0 ∧ cPair (L2F.ofLatEl A) (X.H (finsuppCombination v)) = 0 := by
  obtain ⟨ψ, hψ, h₁⟩ := isHomIffCl hvAux
  obtain ⟨j, hj, h₂⟩ := finsuppLapply12 hvAux h
  exact ⟨(X.mat184 (.inr (evMono 2)) hA h hψ (h₁ ▸ one_ne_zero)).1,
    (X.mat184 (.inr (evMono 2)) hA hj (injectiveMono hvAux) h₂).2⟩
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X:PHM a₂} (Φ:ZSig X 0)
variable {i:ZApp a a₂} (hΦ:Φ.ValH i) {z:M.F} (h₀:cPair (i.lmIff z) (X.h 0) = 0)
  (hz: ∀ v ≠ 0, coordFn p 2 v = 0 → cPair (i.lmIff z) (X.F v) = 0)
include hΦ h₀ hz
/-- 化简证cPair非负 -/
theorem matNonneg19 {n:ℕ} (hn:n ≠ 1):0 ≤ cPair (i.lmIff z) (Φ.H (e p n)) := by
  set g := valEqOne7 p succInj (sgZMod5 p 0 n) with hg
  have back:a₂.smul g (i.lmIff (a.smul g⁻¹ z)) = i.lmIff z := by
    rw [← i.zModEq, ← Action.mul47, mul_inv_cancel, Action.xId9]
  have move: ∀ x, cPair x (i.lmIff (a.smul g⁻¹ z)) = cPair (i.lmIff z) (a₂.smul g x) := fun x => by
    rw [← mat104 a₂ g, back, matE]
  have h := hΦ.1 (a.smul g⁻¹ z) (((eqNeElim X 0).sEqStep _).2 ?_)
  · rw [move, Φ.hToMap _ _ (valNeZero3 0), equiv5, Equiv.swap_apply_left, Finset.sum_eq_zero] at h
    · simpa using h
    · intro s _
      rw [move, X.smul_F _ _ (valNeZero5 s)]
      exact hz _ (by simpa using valNeZero5 s) (finsuppLapplyEqZero hn s)
  · rw [matE, move, matE _ (X.h 0), move, sgZModEq, zModEq2, h₀, hz _ (valNeZero3 0) (by simp), add_zero]
/-- 改写证cPair非负 -/
theorem matNonneg16:0 ≤ cPair (i.lmIff z) Φ.fromBlocksE := by
  have hb:0 ≤ cPair Φ.b (i.lmIff z) := Φ.elimNeZero.tLeMat <| by
    filter_upwards [eventually_ne_atTop 1] with n hn
    exact (matNonneg19 Φ hΦ h₀ hz hn).trans_eq (matE _ _)
  refine le_trans ?_ (matBd _ _ _)
  rwa [matE2, h₀, mul_zero, add_zero, matE]
end APF.ResGeo.PerfectSrc
end
end

/- P.M51024 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
section Central
variable {K:Type} [Field K] {G:Type} [Group G] {M:FMS.{0} K} {a:Action G M}
/-- 将cPair值化为cPair x y -/
theorem Action.mat111 (a:Action G M) (g:G) (x y:M.F):cPair (a.smul g x) (a.smul g y) = cPair x y := mat20 _ _ x y
/-- 推出cPair (a.smul g x) u=cPair x u -/
theorem Action.mat807 {u:M.F} (hu: ∀ g, a.smul g u = u) (g:G) (x:M.F):cPair (a.smul g x) u = cPair x u := by
  rw [← a.mat111 g x u, hu]
/-- 选取N满足L2F.IsOpp -/
theorem SublatticeIsCompl.lamEqRk (hc:SublatticeIsCompl a) {u:M.F} (hu: ∀ g, a.smul g u = u) :
    ∃ (N:FMS.{0} K) (φ:M.toSMS.Hom N.toSMS)
      (h: ∀ ι [Fintype ι] (A:M.Sub ι), FMS.rank (M := N) (φ.app ι A) = FMS.rank A) (n n':N.F),
      L2F.IsOpp n n' ∧ radius n = radius u ∧ (∀ x, L2F.stepCan n n' (FMS.mapF φ (h Unit) x)) ∧
        ∀ x, cPair (FMS.mapF φ (h Unit) x) n = -cPair x u := by
  obtain ⟨N, φ, h, u', topA, comapBdL⟩ := hc u hu
  refine ⟨N, φ, h, u', _, (boxMidEqL _ _).trans topA, ?_, fun x t => (add_comm _ _).trans (comapBdL x t), fun x => ?_⟩
  · rw [(mat21 topA).1, coneE4]
  · have := (topA.sEqStep _).1 (comapBdL x)
    rw [mat20] at this
    linarith
/-- 用和控制cPair -/
theorem SublatticeIsCompl.matBd140 (hc:SublatticeIsCompl a) {u:M.F} (hu: ∀ g, a.smul g u = u) (x y:M.F) :
    cPair (APF.RMA.box x y) u ≤ cPair x u+cPair y u := by
  obtain ⟨N, φ, h, n, n', -, -, -, e⟩ := hc.lamEqRk hu
  have := matBd n (FMS.mapF φ (h Unit) x) (FMS.mapF φ (h Unit) y)
  simp only [← coneE, matE n, e] at this
  linarith
set_option maxHeartbeats 800000 in
/-- 验证条件集满足ClNonemp -/
theorem SublatticeIsCompl.matBd211 (hc:SublatticeIsCompl a) {u:M.F} (hu: ∀ g, a.smul g u = u) {t:ℝ} (ht:0 ≤ t) :
    ClNonemp {x | cPair x u ≤ t} := by
  refine ⟨isClosed_le (contGtMat.comp (continuous_id.prodMk continuous_const)) continuous_const,
    fun x hx y hy s hs => ?_, 0, by simpa using ht⟩
  have := hc.matBd140 hu ((1-s).toNNReal • x) (s.toNNReal • y)
  rw [← toNNRealId2 x y hs, mat4, mat4, Real.coe_toNNReal _ hs.1,
    Real.coe_toNNReal _ (sub_nonneg.2 hs.2)] at this
  have h₁ := mul_le_mul_of_nonneg_left (show cPair x u ≤ t from hx) (sub_nonneg.2 hs.2)
  have h₂ := mul_le_mul_of_nonneg_left (show cPair y u ≤ t from hy) hs.1
  change cPair (geodesicPt x y s) u ≤ t
  linarith
end Central
section IntermediateFieldAlgebraicClosure
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] {M:FMS.{0} K} {a:Action (evGL p) M}
/-- 推出(sgZMod5 p i j).1 (e p i)=e p j -/
theorem equivLeftEq3 (i j:ℕ):(sgZMod5 p i j).1 (e p i) = e p j := by
  rw [sgZMod5, sgZMod9, Equiv.swap_apply_left]
/-- 将toLinOnePt值化为coordFn p j -/
theorem equivLeftEq4 (i j:ℕ):toLinOnePt (sgZMod5 p i j) (coordFn p i) = coordFn p j := by
  rw [sgZMod5, sgZMod10, Equiv.swap_apply_left]
/-- 将smul值化为X.f n -/
theorem PHM.equiv2 (X:PHM a) (n:ℕ):a.smul (sgZMod5 p 0 n) (X.f 0) = X.f n := by
  rw [X.smul_F _ _ (valNeZero3 0), equivLeftEq3]
/-- 将smul值化为X.h n -/
theorem PHM.equiv3 (X:PHM a) (n:ℕ):a.smul (sgZMod5 p 0 n) (X.h 0) = X.h n := by
  rw [X.smul_H _ _ (evMono 0)]
  exact congrArg X.H (equivLeftEq4 0 n)
/-- 选取g使g.1 (e p 0)=v -/
theorem evGL.uId9 {v:FpSpace p} (hvAux:v ≠ 0): ∃ g:evGL p, g.1 (e p 0) = v := by
  obtain ⟨φ, hφ, h⟩ := ringEqSm (fun _:Fin 1 => v) (linearIndependent_unique_iff.2 hvAux)
  obtain ⟨g, hg⟩ := evGL.derE _ φ hφ h
  exact ⟨g, (hg 0).1⟩
/-- 由tNonpos推得matNonpos7 -/
theorem PHM.matNonpos7 (X:PHM a) {u:M.F} (hu: ∀ g, a.smul g u = u) :
    (∀ v ≠ 0, cPair (X.F v) u ≤ 0) ∧ cPair (X.h 0) u ≤ 0 := by
  have norm := fun n => X.pow44 (Function.Embedding.refl ℕ) n
  refine ⟨fun v hvAux => ?_, tNonpos (x := X.h) (ξ := u) (fun n => (norm n).2.le) fun n => ?_⟩
  · obtain ⟨g, rfl⟩ := evGL.uId9 hvAux
    rw [← X.smul_F g _ (valNeZero3 0), Action.mat807 hu]
    refine tNonpos (x := X.f) (ξ := u) (fun n => (norm n).1.le) fun n => ?_
    rw [← X.equiv2 n, Action.mat807 hu]
  · rw [← X.equiv3 n, Action.mat807 hu]
variable {w:M.F} (hw: ∀ g, a.smul (valEqOne7 p succInj g) w = w)
include hw
/-- 比较smul第1个输入 -/
theorem symmEqMapEq {g:evGL p} {n:ℕ} (h:g.1 (e p 0) = e p n) (h':toLinOnePt g (coordFn p 0) = coordFn p n) :
    a.smul g w = a.smul (sgZMod5 p 0 n) w := by
  obtain ⟨g', e⟩ := gE12 ((sgZMod5 p 0 n)⁻¹*g)
    ((sgZMod5 p 0 n).1.symm_apply_eq.2 (h.trans (equivLeftEq3 0 n).symm)) (LinearMap.ext fun v => by
      have h₁ := LinearMap.congr_fun h' ((sgZMod5 p 0 n).1 v)
      have h₂ := LinearMap.congr_fun (equivLeftEq4 0 n) ((sgZMod5 p 0 n).1 v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h₁ h₂
      exact h₁.trans h₂.symm)
  rw [← mul_inv_cancel_left (sgZMod5 p 0 n) g, Action.mul47, ← e, hw]
/-- 改写证合并两次smul运算 -/
theorem sgMod5 {g:evGL p} {m n:ℕ} (h:g.1 (e p m) = e p n) (h':toLinOnePt g (coordFn p m) = coordFn p n) :
    a.smul g (a.smul (sgZMod5 p 0 m) w) = a.smul (sgZMod5 p 0 n) w := by
  rw [← Action.mul47]
  exact symmEqMapEq hw ((congrArg g.1 (equivLeftEq3 0 m)).trans h)
    ((congrArg (toLinOnePt g) (equivLeftEq4 0 m)).trans h')
/-- 构造IsoEquiv所需映射 -/
theorem sgModGt:IsoEquiv fun n => a.smul (sgZMod5 p 0 n) w := fun i j =>
  ⟨a.smul (sgZMod5 p i j), isoCone2 _ _, cone2 _ _, fun n =>
    sgMod5 hw (sgZMod9 _ _ n) (sgZMod10 _ _ n)⟩
/-- smul与trdegEqCardinal换序 -/
theorem filterUpwardsGt (g:evGL p) :
    a.smul g (trdegEqCardinal fun n => a.smul (sgZMod5 p 0 n) w) = trdegEqCardinal fun n => a.smul (sgZMod5 p 0 n) w := by
  refine (sgModGt hw).isoEquivEq (isoCone2 _ _) ?_
  filter_upwards [g.2, evGL.finsuppLapplyE4 g] with n h h' using sgMod5 hw h h'
/-- 比较cPair第2参数的影响 -/
theorem matBd99 {z:M.F} (hz: ∀ g, a.smul (valEqOne7 p succInj g) z = z) :
    cPair z (a.smul (sgZMod5 p 0 1) w) ≤ cPair z (trdegEqCardinal fun n => a.smul (sgZMod5 p 0 n) w) := by
  rw [matE z (trdegEqCardinal _)]
  refine (sgModGt hw).tLeMat ((eventually_ge_atTop 1).mono fun n hn => le_of_eq ?_)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e:valEqOne7 p succInj (sgZMod5 p 0 n) = sgZMod5 p 1 (n+1) := sgZModE succInj 0 n
  rw [← a.mat111 (sgZMod5 p 1 (n+1)), sgMod5 hw (equivLeftEq3 1 _) (equivLeftEq4 1 _), ← e, hz, matE]
end IntermediateFieldAlgebraicClosure
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M:FMS.{0} K} {a:Action (evGL p) M} {X:PHM a} {ε:ℝ} (Φ:ZSig X ε)
/-- 用ε*radius u控制cPair -/
theorem ZSig.matLeMul6 (hc:SublatticeIsCompl a) (hΦ:Φ.DerMid ε) {u:M.F} (hu: ∀ g, a.smul g u = u) :
    cPair Φ.fromBlocksE u ≤ ε*radius u := by
  obtain ⟨hF, hH⟩ := X.matNonpos7 hu
  have h₀:cPair Φ.H₀ u ≤ ε*radius u := by
    obtain ⟨N, φ, h, n, n', topA, norm, comapBdL, e⟩ := hc.lamEqRk hu
    have pos := hΦ N φ h n n' topA comapBdL
    simp only [e, norm] at pos
    have:0 ≤ ∑ s, -cPair (X.F (ptVec s)) u := Finset.sum_nonneg fun s _ => neg_nonneg.2 (hF _ (valNeZero5 s))
    linarith
  have hb:cPair Φ.b u ≤ ε*radius u := by
    refine Φ.elimNeZero.cMem2 (hc.matBd211 hu (mul_nonneg ((abs_nonneg _).trans Φ.norm) (valNN u)))
      (.of_forall fun n => ?_)
    have e:a.smul (valEqOne7 p succInj (sgZMod5 p 0 n)) Φ.H₀ = Φ.H (e p n) := by
      rw [Φ.hToMap _ _ (valNeZero3 0), equivLeftEq3]
    rwa [Set.mem_ofPred_eq, ← e, Action.mat807 hu]
  have := hc.matBd140 hu Φ.b ((((p:ℝ≥0)+1)/2) • X.h 0)
  rw [mat4] at this
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg (((p:ℝ≥0)+1)/2)) hH
  exact this.trans (by linarith)
/-- 将smul值化为Ψ.fromBlocksE -/
theorem ZSig.rangeEqEq {ε':ℝ} (Ψ:ZSig X.evalE3 ε') (g:evGL p):a.smul (valEqOne7 p succInj g) Ψ.fromBlocksE = Ψ.fromBlocksE := by
  have := Ψ.isAlgVarsEq (rankLeMinpoly p g)
  rwa [Action.subAppEq, rangeEq, starEqV] at this
end APF.ResGeo
end
end

/- P.M00811 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
section Lift
variable {K:Type} [Field K] {G:Type} [Group G] {M N P:FMS.{0} K}
/-- 选取ψ实现j.app等式 -/
theorem app48 (j:N.toSMS.Hom M.toSMS) (hj: ∀ ι [Fintype ι], Function.Injective (j.app ι))
    (φ:P.toSMS.Hom M.toSMS) (h: ∀ ι [Fintype ι] A, φ.app ι A ∈ Set.range (j.app ι)) :
    ∃ ψ:P.toSMS.Hom N.toSMS, ∀ ι [Fintype ι] A, j.app ι (ψ.app ι A) = φ.app ι A := by
  choose f hf using h
  refine ⟨⟨fun ι _ => ⟨⟨⟨f ι, fun A B => hj ι ?_⟩, fun A B => hj ι ?_⟩, hj ι ?_, hj ι ?_⟩,
    fun t A => hj _ ?_, fun t A => hj _ ?_⟩, hf⟩
  · rw [j.appE3, hf, hf, hf, φ.appE3]
  · exact (hf ι _).trans (by rw [j.appE, φ.appE]; exact congrArg₂ _ (hf ι A).symm (hf ι B).symm)
  · exact (hf ι _).trans (by rw [j.appEqTop, φ.appEqTop])
  · exact (hf ι _).trans (by rw [j.appEqBot, φ.appEqBot])
  · exact (hf _ _).trans (by rw [j.app_map, φ.app_map]; exact congrArg _ (hf _ A).symm)
  · exact (hf _ _).trans (by rw [j.app_comap, φ.app_comap]; exact congrArg _ (hf _ A).symm)
/-- 选取a₀使j.hom=M.gen3 𝒰 -/
theorem exGen2 (a:Action G M) (𝒰:Set (M.Sub Unit)) (h: ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ 𝒰) :
    ∃ (a₀:Action G (M.gen 𝒰)) (j:ZApp a₀ a), j.hom = M.gen3 𝒰 := by
  have inj: ∀ ι [Fintype ι], Function.Injective ((M.gen3 𝒰).app ι) :=
    fun ι _ => FMS.appInj _ (M.genApp 𝒰)
  choose ψ hψ using fun g => app48 (M.gen3 𝒰) inj ((a.hom g).comp (M.gen3 𝒰)) fun ι _ A =>
    (M.rangeIff4 𝒰).2 (FMS.appMem2 (a.rank_hom_app g ι) (h g) ((M.rangeIff4 𝒰).1 ⟨A, rfl⟩))
  refine ⟨⟨⟨ψ, fun ι _ A => inj ι ?_, fun g g' ι _ A => inj ι ?_⟩, fun g ι _ A => ?_⟩,
    ⟨M.gen3 𝒰, fun ι _ => M.genApp 𝒰, hψ⟩, rfl⟩
  · rw [hψ, SMS.Hom.app10, a.one]
  · rw [hψ, hψ, SMS.Hom.app10, SMS.Hom.app10, hψ, SMS.Hom.app10, a.mul]
  · rw [← M.genApp 𝒰, hψ, SMS.Hom.app10, a.rank_hom_app, M.genApp]
end Lift
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] {M N:FMS.{0} K} {a:Action (evGL p) M} {b:Action (evGL p) N}
open PHM
/-- 选取Y满足PHM.Eqv -/
theorem PHM.exliftA (j:ZApp b a) (X:PHM a) (hF: ∀ v ≠ 0, X.F v ∈ Set.range j.lmIff)
    (hH: ∀ φ, NZFS p φ → X.H φ ∈ Set.range j.lmIff): ∃ Y:PHM b, PHM.Eqv (Y.topNull j) X := by
  have:Nonempty N.F := ⟨0⟩
  have inj:Function.Injective j.lmIff := (isoCone2 _ _).injective
  have iooCarrier: ∀ {v}, v ≠ 0 → j.lmIff (Function.invFun j.lmIff (X.F v)) = X.F v :=
    fun hvAux => Function.invFun_eq (hF _ hvAux)
  have log5: ∀ {φ}, NZFS p φ → j.lmIff (Function.invFun j.lmIff (X.H φ)) = X.H φ :=
    fun hφ => Function.invFun_eq (hH _ hφ)
  have box: ∀ x y, j.lmIff (APF.RMA.box x y) = (APF.RMA.box (j.lmIff x) (j.lmIff y)) := coneE _ _
  have hMat82: ∀ x y, cPair x y = cPair (j.lmIff x) (j.lmIff y) := fun x y => (mat20 _ _ x y).symm
  have e₀₁:e p 0+e p 1 ≠ 0 := fun h => by simpa using congrArg (coordFn p 0) h
  have hFinsuppLapplyEqBy:NZFS p (coordFn p 0+coordFn p 1) := by
    rw [← finsuppLapply3, ← finsuppLapply3, ← add67]
    exact injectiveMono e₀₁
  refine ⟨{ F v := Function.invFun j.lmIff (X.F v)
            H φ := Function.invFun j.lmIff (X.H φ)
            smul_F g d hd := inj ?_
            smul_H g φ hφ := inj ?_
            F_smul c d hc := by rw [X.F_smul c d hc]
            H_smul c φ hc := by rw [X.H_smul c φ hc]
            mean := ?_
            antipodal := (cone5 j.hom (j.logAbs Unit)).1 ?_
            pairFF0 := ?_
            conePairing_F_H_eq_zero := ?_
            conePairing_H_H_eq_zero := ?_
            box_F_add_self_left := inj ?_
            box_H_add_self_left := inj ?_ }, iooCarrier (valNeZero3 0), log5 (evMono 0)⟩
  · rw [j.zModEq, iooCarrier hd, iooCarrier (g.1.map_ne_zero_iff.2 hd), X.smul_F g d hd]
  · rw [j.zModEq, log5 hφ, log5 (hφ.toLinOnePt g), X.smul_H g φ hφ]
  · exact (coneE5 j.hom (j.logAbs Unit) _).symm.trans ((congrArg L2F.mom1 (iooCarrier (valNeZero3 0))).trans X.mean)
  · exact (congrArg₂ L2F.IsOpp (iooCarrier (valNeZero3 0)) (log5 (evMono 0))).mpr X.antipodal
  · rw [hMat82, iooCarrier (valNeZero3 0), iooCarrier (valNeZero3 1), X.pairFF0]
  · rw [hMat82, iooCarrier (valNeZero3 0), log5 (evMono 1), X.conePairing_F_H_eq_zero]
  · rw [hMat82, log5 (evMono 0), log5 (evMono 1), X.conePairing_H_H_eq_zero]
  · rw [box, box, iooCarrier e₀₁, iooCarrier (valNeZero3 0), iooCarrier (valNeZero3 1), X.box_F_add_self_left]
  · rw [box, box, log5 hFinsuppLapplyEqBy, log5 (evMono 0), log5 (evMono 1), X.box_H_add_self_left]
variable {ι:Type}
/-- 用条件集定义finLeDeg -/
def finLeDeg (𝒢:ι → PHM a):Set (M.Sub Unit) :=
  {S | ∃ i t, (∃ v ≠ 0, S = ((𝒢 i).F v).step t) ∨ ∃ φ, NZFS p φ ∧ S = ((𝒢 i).H φ).step t}
/-- 按定义证app属于finLeDeg -/
theorem appMem3 (𝒢:ι → PHM a) (g:evGL p): ∀ U ∈ finLeDeg 𝒢, (a.hom g).app Unit U ∈ finLeDeg 𝒢 := by
  rintro _ ⟨i, t, ⟨v, hvAux, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · exact ⟨i, t, .inl ⟨g.1 v, g.1.map_ne_zero_iff.2 hvAux, by rw [← (𝒢 i).smul_F g v hvAux]; rfl⟩⟩
  · exact ⟨i, t, .inr ⟨_, hφ.toLinOnePt g, by rw [← (𝒢 i).smul_H g φ hφ]; rfl⟩⟩
/-- 按定义证明eqvEqUniv -/
theorem eqvEqUniv (O:FamInter K (evGL p)) (𝒢:ι → PHM O.a) :
    ∃ (valuationSubringRatFunc_4:FamInter K (evGL p)) (j:ZApp valuationSubringRatFunc_4.a O.a) (germ17:ι → PHM valuationSubringRatFunc_4.a), (∀ i, PHM.Eqv ((germ17 i).topNull j) (𝒢 i)) ∧
      (∀ S, j.hom.app Unit S ∈ O.M.genCl (finLeDeg 𝒢) Unit) ∧
      ∀ κ [Fintype κ], valuationSubringRatFunc_4.M.genCl {S | j.hom.app Unit S ∈ finLeDeg 𝒢} κ = Set.univ := by
  obtain ⟨a₀, j, hj⟩ := exGen2 O.a (finLeDeg 𝒢) (appMem3 𝒢)
  have mem: ∀ U ∈ finLeDeg 𝒢, U ∈ Set.range (j.hom.app Unit) := fun U hU => by
    rw [hj]
    exact (FMS.rangeIff4 _ _).2 (FMS.sMem3 (.gen hU))
  choose germ17 hMemUnionLeftGt using fun i => (𝒢 i).exliftA j
    (fun v hvAux => FMS.coneEqY _ _ fun t => mem _ ⟨i, t, .inl ⟨v, hvAux, rfl⟩⟩)
    fun φ hφ => FMS.coneEqY _ _ fun t => mem _ ⟨i, t, .inr ⟨φ, hφ, rfl⟩⟩
  refine ⟨⟨_, a₀, O.one⟩, j, germ17, hMemUnionLeftGt, fun S => ?_, fun κ _ => FMS.genEqUniv fun U hU => ?_⟩
  · rw [hj]
    exact (FMS.rangeIff4 _ _).1 ⟨S, rfl⟩
  · obtain ⟨V, rfl⟩ := mem U hU
    exact ⟨V, hU, by rw [hj]⟩
/-- 由单调性证明submSys19 -/
theorem submSys19 {α:Type*} {l:Filter α} {𝒰:Set (M.Sub Unit)} {𝒱:α → Set (M.Sub Unit)}
    (h: ∀ U ∈ 𝒰, ∀ᶠ n in l, U ∈ 𝒱 n) {κ:Type} [Fintype κ] {B:M.Sub κ} (hB:SMS.GeneratedBy 𝒰 κ B) :
    ∀ᶠ n in l, SMS.GeneratedBy (𝒱 n) κ B := by
  induction hB with
  | gen hU => exact (h _ hU).mono fun _ => .gen
  | bot => exact .of_forall fun _ => .bot _
  | inf _ _ x y => exact (x.and y).mono fun _ z => z.1.inf z.2
  | sup _ _ x y => exact (x.and y).mono fun _ z => z.1.sup z.2
  | map t _ x => exact x.mono fun _ z => z.map t
  | comap t _ x => exact x.mono fun _ z => z.comap t
variable {𝒢:ι → PHM a} {Y:PHM a} (h: ∀ i, Compatible (𝒢 i) Y)
include h
/-- 由单调性证明atTop27 -/
theorem atTop27: ∀ U ∈ finLeDeg 𝒢, ∀ᶠ n in atTop, L2F.PairingsAt (Y.f n) (Y.h n) U := by
  have one: ∀ n, coordFn p n (e p n) ≠ 0 := fun n => by simp
  rintro _ ⟨i, t, ⟨v, hvAux, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · have signE: ∀ᶠ n in atTop, n ∉ v.support := Nat.cofinite_eq_atTop ▸ v.support.eventually_cofinite_notMem
    exact signE.mono fun n hn => (h i).impTopSmulEq (evMono n) (one n) hvAux (.inl (Finsupp.notMem_support_iff.1 hn)) t
  · exact hφ.2.mono fun n hn => (h i).impTopLeftNeZeroSmul (evMono n) (one n) hφ (.inl hn) t
/-- 构造L2F.PairingsAt所需见证 -/
theorem fixFix {S:M.Sub Unit} (hS:S ∈ M.genCl (finLeDeg 𝒢) Unit) (fix: ∀ g, (a.hom g).app Unit S = S) :
    L2F.PairingsAt (Y.f 0) (Y.h 0) S := by
  have fix': ∀ g, a.smul g (L2F.ofLatEl S) = L2F.ofLatEl S := fun g => (coneEqApp2 _ _ S).trans (by rw [fix])
  refine (cl6 _ _).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨B, hB, hd⟩ := hS (ε^2) (by positivity)
  obtain ⟨n, hn⟩ :=
    (submSys19 (𝒱 := fun n => {U | L2F.PairingsAt (Y.f n) (Y.h n) U}) (atTop27 h) hB).exists
  have comapBd:L2F.PairingsAt (Y.f n) (Y.h n) B := FMS.subIffSubset (Y.valEqZero32 (evMono n) (by simp))
    (Y.normE (valNeZero3 n)) (fun _ hU => hU) (FMS.sMem3 hn)
  refine ⟨a.smul (sgZMod5 p 0 n)⁻¹ (L2F.ofLatEl B), ?_, ?_⟩
  · have back:a.smul (sgZMod5 p 0 n) (a.smul (sgZMod5 p 0 n)⁻¹ (L2F.ofLatEl B)) = L2F.ofLatEl B := by
      rw [← Action.mul47, mul_inv_cancel, Action.xId9]
    rwa [Set.mem_ofPred_eq, BindD, ← a.mat111 (sgZMod5 p 0 n), ← a.mat111 (sgZMod5 p 0 n) _ (Y.h 0), back, Y.equiv2,
      Y.equiv3]
  · rw [← L2F.dist19] at hd
    rw [← fix' (sgZMod5 p 0 n)⁻¹]
    exact ((isoCone2 _ _).dist_eq _ _).trans_lt (lt_of_pow_lt_pow_left₀ 2 hε.le hd)
end APF.ResGeo
end
end

/- P.M51680 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N:FMS.{0} K} {a:Action (evGL p) M} {a₂:Action (evGL p) N}
open PHM
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 选取O₁满足d.NullH -/
theorem exNull5 (O:FamInter K (evGL p)) {ι:Type} (𝒢:ι → PHM O.a)
    (h: ∀ i k, Compatible (𝒢 i) (𝒢 k)) :
    ∃ (O₁ valuationSubringRatFunc_4:FamInter K (evGL p)) (d:ZCom O.a O₁.a) (j:ZApp valuationSubringRatFunc_4.a O₁.a) (germ17:ι → PHM valuationSubringRatFunc_4.a),
      SublatticeIsCompl valuationSubringRatFunc_4.a ∧ ∀ i, d.NullH (𝒢 i) ((germ17 i).topNull j) := by
  obtain ⟨O₁, d, comapBdL, min⟩ := exChainIsChain O (fun i => (𝒢 i).f 0) (fun i => (𝒢 i).h 0) fun i => (𝒢 i).antipodal
  let comapBd17:ι → PHM O₁.a := fun i => (𝒢 i).map d (comapBdL i)
  have h₁: ∀ i k, Compatible (comapBd17 i) (comapBd17 k) := fun i k =>
    ((null6 d (comapBdL i)).topBoxH (null6 d (comapBdL k)) (h i k)).1
  obtain ⟨valuationSubringRatFunc_4, j, germ17, eqv, cl, gen⟩ := eqvEqUniv O₁ comapBd17
  refine ⟨O₁, valuationSubringRatFunc_4, d, j, germ17, fun u hu => ?_, eqv⟩
  have fix: ∀ g, O₁.a.smul g (j.lmIff u) = j.lmIff u := fun g => by rw [← j.zModEq, hu]
  obtain ⟨O₂, c, V', grA, -⟩ := exZFix O₁ (j.lmIff u) fix
  have statement_eq_proof_type := min O₂ c fun i => (topDist grA (comapBdL i) fun t =>
    fixFix (fun k => h₁ k i) (cl (u.step t)) fun g => congrArg (L2F.step · t) (fix g)).1
  let 𝒰:Set (valuationSubringRatFunc_4.M.Sub Unit) := {S | j.hom.app Unit S ∈ Set.range (d.app Unit)}
  have top: ⊤ ∈ 𝒰 := ⟨⊤, (d.app_top Unit).trans j.hom.appEqTop.symm⟩
  have vEqAdd: ∀ κ [Fintype κ], valuationSubringRatFunc_4.M.genCl 𝒰 κ = Set.univ := fun κ _ => by
    refine Set.eq_univ_of_univ_subset ((gen κ).ge.trans (FMS.impSubset ?_))
    rintro S ⟨i, t, ⟨v, -, e⟩ | ⟨φ, -, e⟩⟩
    exacts [⟨_, e.symm⟩, ⟨_, e.symm⟩]
  obtain ⟨φ, hφ⟩ := subE55 (j.valPolyLe.trans c).toLaxHom top vEqAdd fun m n t A hA => by
    choose B hB using hA
    have e := congrFun statement_eq_proof_type ⟨m, n, t, B⟩
    simp only [supEqSup, ZCom.trans, OrderHom.comp_coe, Function.comp_apply, hB] at e
    rw [← j.logAbs, FMS.app14]
    simp only [SMS.Hom.app6]
    exact e
  have logAbs: ∀ κ [Fintype κ] (A:valuationSubringRatFunc_4.M.Sub κ), FMS.rank (M := O₂.M) (φ.app κ A) = FMS.rank A :=
    fun κ _ A => by rw [hφ, FMS.LaxHom.rank_app]
  have lmIff: ∀ x, FMS.mapF φ (logAbs Unit) x = c.lmIff (j.lmIff x) := fun x => L2F.ext (funext fun t => hφ Unit _)
  exact ⟨O₂.M, φ, logAbs, V', lmIff u ▸ grA.topA, fun x => lmIff u ▸ lmIff x ▸ grA.comapBdL _⟩
/-- 以乘ε的积约束数乘 -/
theorem ZSig.matLeMul5 (_hM:M.mass = 1) (hc:SublatticeIsCompl a) {X:PHM a} {ε ε':ℝ} (Φ:ZSig X ε) (hΦ:Φ.DerMid ε)
    (Ψ:ZSig X.evalE3 ε'):cPair Φ.fromBlocksE (a.smul (sgZMod5 p 0 1) Ψ.fromBlocksE) ≤ ε*radius Ψ.fromBlocksE := by
  have hw := Ψ.rangeEqEq
  refine (matBd99 hw Φ.isAlgVarsEq).trans ((Φ.matLeMul6 hc hΦ (filterUpwardsGt hw)).trans ?_)
  exact mul_le_mul_of_nonneg_left ((sgModGt hw).leLeNonnegLe.trans_eq (coneE4 _ _ _))
    ((abs_nonneg _).trans Φ.norm)
end APF.ResGeo
end
end

/- P.M60385 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
open BinFm
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M:FMS.{0} K} {a:Action (evGL p) M}
open PHM
/-- 逐分支定义oneMod17 -/
def oneMod17 (v:FpSpace p):OnePoint (ZMod p) → FpSpace p
  | OnePoint.infty => zMod14 succInj v
  | (s:ZMod p) => e p 0+s • zMod14 succInj v
open Classical in
/-- 由sm34构造univInvFun2 -/
def univInvFun2 (z:OnePoint (ZMod p) → M.F):MonotoneZero p M :=
  sm34 p (Finset.univ.map (ptEmb p)) fun v => z (Function.invFun (ptEmb p) v)
/-- 用sub12定义top22 -/
def PHM.top22 (X:PHM a) (j:ℕ) (θ:ℝ) (ϱ:ℕ) (v:FpSpace p):M.F :=
  (univInvFun2 fun s => X.F (oneMod17 v s)).sub12 j (0:K) (suppMonomial3 p X.antipodal j θ ϱ)
end APF.ResGeo
end
end

/- P.M27065 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
open BinFm
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime]
variable {M:FMS.{0} K} {a:Action (evGL p) M}
open PHM
namespace PerfectInfty
/-- 用和定义adjE -/
def adjE (u w:FpSpace p) (s:OnePoint (ZMod p)):FpSpace p := s.elim w fun t => u+t • w
/-- 逐点，把oneMod17 v化为adjE -/
theorem adj6 (v:FpSpace p):oneMod17 v = adjE (e p 0) (zMod14 succInj v) := funext fun s => by cases s <;> rfl
/-- 逐点得ptVec=adjE (e p 0) (e p 1) -/
theorem rep8:ptVec = adjE (e p 0) (e p 1) := funext fun s => by cases s <;> rfl
/-- 改写得oneMod17 (e p 0)=ptVec -/
theorem repModEq:oneMod17 (e p 0) = ptVec := by rw [adj6, rep8, zMod10, add72]
/-- 将ptVec值化为e p 0 -/
theorem zMod16:ptVec ((0:ZMod p):OnePoint (ZMod p)) = e p 0 := by simp [ptVec]
/-- 分情形证1与adjE换序 -/
theorem adjIdId3 (g:evGL p) (u w:FpSpace p) (s):g.1 (adjE u w s) = adjE (g.1 u) (g.1 w) s := by
  cases s <;> simp [adjE]
/-- 化简证coordFn为零 -/
theorem zEqZero8 (v:FpSpace p):coordFn p 0 (zMod14 succInj v) = 0 :=
  Finsupp.mapDomain_of_notMem_range v 0 (by simp)
/-- 由同余性证oneMod17 v s非零 -/
theorem valNeZero146 {v:FpSpace p} (hvAux:v ≠ 0) (s):oneMod17 v s ≠ 0 := by
  cases s with
  | infty => exact fun h => hvAux (inj8 succInj (h.trans (map_zero _).symm))
  | coe s => exact fun h => by simpa [oneMod17, zEqZero8] using congrArg (coordFn p 0) h
/-- 选取g使g.1 (e p 0)=u -/
theorem uId9 {u:FpSpace p} {i:ℕ} (h:coordFn p i u = 1): ∃ g:evGL p, g.1 (e p 0) = u := by
  obtain ⟨g, hg⟩ := evGL.derE ![u] ![coordFn p i] (by simp [evMono]) (by simp [h])
  exact ⟨g, (hg 0).1⟩
/-- 选取g实现g.1 (e p 0)等式 -/
theorem exInftyU (s:OnePoint (ZMod p)): ∃ g:evGL p, g.1 (e p 0) = ptVec s := by
  cases s with
  | infty => exact uId9 (i := 1) (by simp [ptVec])
  | coe s => exact uId9 (i := 0) (by simp [ptVec])
/-- 化简证使g.1 (e p 0)与u相等 -/
theorem exDerE {u w:FpSpace p} {i k:ℕ} (h₁:coordFn p i u = 1) (h₂:coordFn p i w = 0) (h₃:coordFn p k u = 0)
    (h₄:coordFn p k w = 1): ∃ g:evGL p, g.1 (e p 0) = u ∧ g.1 (e p 1) = w := by
  obtain ⟨g, hg⟩ := evGL.derE ![u, w] ![coordFn p i, coordFn p k] (by simp [evMono])
    (by simp [h₁, h₂, h₃, h₄])
  exact ⟨g, (hg 0).1, (hg 1).1⟩
/-- 核对valEqOne7与oneMod17相等 -/
theorem inftyEq2 (g:evGL p) (v:FpSpace p) (s):(valEqOne7 p succInj g).1 (oneMod17 v s) = oneMod17 (g.1 v) s := by
  rw [adj6, adj6, adjIdId3, zMod22, sgRangeEq succInj g (by simp)]
/-- 化简得∃t u,s≠t∧s≠u∧t≠u -/
theorem sNe6 (s:OnePoint (ZMod p)): ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  cases s with
  | infty => exact ⟨(0:ZMod p), (1:ZMod p), by simp⟩
  | coe s => exact ⟨OnePoint.infty, (s+1:ZMod p), by simp⟩
/-- 化简证使数乘与乘r的积相等 -/
theorem onePtE14 {r:ZMod p} (hr:r ≠ 0): ∃ γ:GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty:OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s:ZMod p, γ • (s:OnePoint (ZMod p)) = (r*s:ZMod p) :=
  ⟨.mkOfDetNeZero !![r, 0; 0, 1] (by simpa using hr), by simp [OnePoint.smul_infty_eq_ite],
    fun s => by simp [OnePoint.smul_some_eq_ite]⟩
/-- 化简证使数乘与0:ZMod p相等 -/
theorem oneEqMod3: ∃ γ:GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty:OnePoint (ZMod p)) = (0:ZMod p) ∧
      γ • ((0:ZMod p):OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s:ZMod p, s ≠ 0 → γ • (s:OnePoint (ZMod p)) = (s⁻¹:ZMod p) :=
  ⟨.mkOfDetNeZero !![0, 1; 1, 0] (by simp), by simp [OnePoint.smul_infty_eq_ite],
    by simp [OnePoint.smul_some_eq_ite], fun s hs => by simp [OnePoint.smul_some_eq_ite, hs]⟩
/-- 改写证使数乘与Y.F相等 -/
theorem zModE3 (s:OnePoint (ZMod p)): ∃ (g:evGL p) (γ:GL (Fin 2) (ZMod p)),
    γ • ((0:ZMod p):OnePoint (ZMod p)) = s ∧
      ∀ (Y:PHM a) c, a.smul g (Y.F (ptVec c)) = Y.F (ptVec (γ • c)) := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := sNe6 ((0:ZMod p):OnePoint (ZMod p))
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := sNe6 s
  obtain ⟨g, γ, π, hs, -, -, hπ, -, hg⟩ := evGL.finsuppLapply6 h₁ h₂ h₃ h₁' h₂' h₃'
  refine ⟨g, γ, (hπ _).symm.trans hs, fun Y c => ?_⟩
  obtain ⟨⟨r, hr, eq⟩, -⟩ := hg c
  rw [Y.smul_F g _ (valNeZero5 c), eq, Y.F_smul r _ hr, hπ]
variable (X:PHM a)
/-- 将smul值化为X.f 0 -/
theorem equivSwapEq (g:evGL p):a.smul (valEqOne7 p succInj g) (X.f 0) = X.f 0 := by
  rw [f, X.smul_F _ _ (valNeZero3 0), sgRangeEq succInj g (by simp)]
/-- 将smul值化为X.h 0 -/
theorem equivSwapEq2 (g:evGL p):a.smul (valEqOne7 p succInj g) (X.h 0) = X.h 0 :=
  (X.smul_H _ _ (evMono 0)).trans (congrArg X.H (finsuppLapply5 succInj g (by simp)))
/-- 把数乘化为X.f -/
theorem equiv2 (i k n:ℕ):a.smul (sgZMod5 p i k) (X.f n) = X.f (Equiv.swap i k n) := by
  rw [f, X.smul_F _ _ (valNeZero3 n), sgZMod5, sgZMod9]
/-- 把数乘化为X.h -/
theorem equiv3 (i k n:ℕ):a.smul (sgZMod5 p i k) (X.h n) = X.h (Equiv.swap i k n) :=
  (X.smul_H _ _ (evMono n)).trans (congrArg X.H (sgZMod10 _ _ n))
/-- 化简证核对oneMod17对F的影响 -/
theorem inftyRootEq {r:ZMod p} (hr:r ≠ 0) {γ:GL (Fin 2) (ZMod p)}
    (h₁:γ • (OnePoint.infty:OnePoint (ZMod p)) = OnePoint.infty)
    (h₂: ∀ s:ZMod p, γ • (s:OnePoint (ZMod p)) = (r*s:ZMod p)) (v:FpSpace p) (s) :
    X.F (oneMod17 (r • v) s) = X.F (oneMod17 v (γ • s)) := by
  cases s with
  | infty => simp only [h₁, oneMod17, map_smul, X.F_smul r _ hr]
  | coe s => simp only [h₂, oneMod17, map_smul, smul_smul, mul_comm]
/-- 分情形，把数乘化为X.ptFil -/
theorem evalEqSetoid2 {γ:GL (Fin 2) (ZMod p)} (h₁:γ • (OnePoint.infty:OnePoint (ZMod p)) = OnePoint.infty)
    (h₂: ∀ s:ZMod p, γ • (s:OnePoint (ZMod p)) = (-1*s:ZMod p)) (s) :
    a.smul (sgZMod5 p 0 1) (X.evalE3.ptFil s) = X.ptFil (γ • s) := by
  have form := injectiveMono (valNeZero5 s)
  have vec := injNeZero (linZeroApply s)
  rw [ptFil, ptFil, evalId12L, evalE20 X (linZeroApply s), Action.smul, cone2, coneE, boxMidEqL]
  change _ • (APF.RMA.box (a.smul _ _) (a.smul _ _)) = _
  rw [X.smul_F _ _ vec, X.smul_H _ _ form]
  have he (n):(sgZMod5 p 0 1).1 (e p n) = e p (Equiv.swap 0 1 n) := sgZMod9 _ _ n
  have hs (n):coordFn p n ∘ₗ (sgZMod5 p 0 1).1.symm.toLinearMap = coordFn p (Equiv.swap 0 1 n) := sgZMod10 _ _ n
  cases s with
  | infty => simp [h₁, ptVec, ptCovec, he, hs]
  | coe s =>
    have ne:s • e p 0+(-1:ZMod p) • e p 1 ≠ 0 := fun h => by simpa using congrArg (coordFn p 1) h
    have vec:injMono2 (ptCovec (s:OnePoint (ZMod p))) = s • e p 0+(-1:ZMod p) • e p 1 := by
      rw [← injEqU ne, add67, finsuppCongrEq, finsuppCongrEq, finsuppLapply3, finsuppLapply3, neg_one_smul (ZMod p) (coordFn p 1),
        ← sub_eq_add_neg]
      rfl
    have neg:(-1:ZMod p) ≠ 0 := neg_ne_zero.2 one_ne_zero
    rw [h₂, vec, ← X.F_smul (-1) (ptVec _) neg, ← X.H_smul (-1) (ptCovec _) neg]
    simp [ptVec, ptCovec, he, hs, add67, finsuppCongrEq, LinearMap.add_comp, LinearMap.smul_comp, add_comm,
      sub_eq_add_neg]
    rw [neg_smul s (coordFn p 0), neg_neg]
/-- 分情形得X.IsBalancedAt 0 (X.f i) -/
theorem eqNeInr2 (i:ℕ):X.IsBalancedAt 0 (X.f i) := by
  refine X.topSmul.impTopSmulEq (evMono 0) (by simp) (valNeZero3 i) ?_
  rcases eq_or_ne 0 i with rfl | hi
  · exact .inr ⟨1, (one_smul _ _).symm⟩
  · exact .inl (by simp [hi])
/-- 分情形得X.IsBalancedAt 0 (X.h i) -/
theorem eqNeInr (i:ℕ):X.IsBalancedAt 0 (X.h i) := by
  refine X.topSmul.impTopLeftNeZeroSmul (evMono 0) (by simp) (evMono i) ?_
  rcases eq_or_ne i 0 with rfl | hi
  · exact .inr ⟨1, (one_smul _ _).symm⟩
  · exact .inl (by simp [hi])
/-- 推出BindD (X.f 0) (X.h 0) (X.f i) -/
theorem topBox3 (i:ℕ):BindD (X.f 0) (X.h 0) (X.f i) := (X.antipodal.sEqStep _).1 (eqNeInr2 X i)
/-- 推出BindD (X.f 0) (X.h 0) (X.h i) -/
theorem topBox4 (i:ℕ):BindD (X.f 0) (X.h 0) (X.h i) := (X.antipodal.sEqStep _).1 (eqNeInr X i)
/-- 推出X.IsBalancedAt 0 X.V -/
theorem topBox_2:X.IsBalancedAt 0 X.V := (X.antipodal.sEqStep _).2 (BindD.box X.antipodal (topBox3 X 0) (topBox3 X 1))
/-- 推出X.IsBalancedAt 0 X.V' -/
theorem topBox:X.IsBalancedAt 0 X.V' := (X.antipodal.sEqStep _).2 (BindD.box X.antipodal (topBox4 X 0) (topBox4 X 1))
/-- 验证点与超平面的L2F.stepCan -/
theorem zOnePt3 (s):L2F.stepCan X.V X.V' (X.F (ptVec s)) := (X.topSmul.setoid5 s).2.1
/-- 改写得BindD X.V X.V' (X.f 0) -/
theorem zOnePt4:BindD X.V X.V' (X.f 0) := by
  have := zOnePt3 X (0:ZMod p)
  rw [zMod16] at this
  exact (X.zeroNeOneSub.sEqStep _).1 this
/-- 推出BindD X.V X.V' (X.h 0) -/
theorem oneInfty8:BindD X.V X.V' (X.h 0) := (X.zeroNeOneSub.sEqStep _).1 (X.topSmul.setoid5 OnePoint.infty).2.2
/-- 推出X.f 1=(APF.RMA.box (X.h 0) X.V) -/
theorem topTopBoxEq:X.f 1 = (APF.RMA.box (X.h 0) X.V) := by
  rw [boxMidEqL, V, boxMidEqL (X.f 0), BindD.equivEqZero X.antipodal (topBox3 X 1)]
/-- 把X.h 1化为APF.RMA.box -/
theorem topTopBoxEq2:X.h 1 = (APF.RMA.box (X.f 0) X.V') := by
  rw [boxMidEqL, V', boxMidEqL (X.h 0), BindD.equivEqZero ((boxMidEqL _ _).trans X.antipodal) (topBox4 X 1).symm]
/-- 改写得cPair X.V (X.ptFil s)=0 -/
theorem matEqZero111 (s):cPair X.V (X.ptFil s) = 0 := by
  have par (s):BindD X.V X.V' (X.ptFil s) := (X.zeroNeOneSub.sEqStep _).1 (X.topSmul.setoid5 s).1
  have pair {s t} (h:s ≠ t):cPair X.V (X.ptFil s)+cPair X.V (X.ptFil t) = 0 := by
    rw [← BindD.matE15 X.zeroNeOneSub (par s) (par t), show (APF.RMA.box (X.ptFil s) (X.ptFil t)) = 0 from X.setoid4 h, matEqZero]
  obtain ⟨t, u, h₁, h₂, h₃⟩ := sNe6 s
  linarith [pair h₁, pair h₂, pair h₃]
/-- 环化简，将cPair化为幂 -/
theorem matEqPow10 (s):cPair (X.F (ptVec s)) X.V = radius (X.f 0)^2 := by
  have par:BindD X.V X.V' (X.ptFil s) := (X.zeroNeOneSub.sEqStep _).1 (X.topSmul.setoid5 s).1
  have hPow455:radius X.V^2 = 2*radius (X.f 0)^2 := by
    rw [V, powEqMat, X.pairFF0, X.pow12 (valNeZero3 1)]; ring
  rw [← (X.setoid2 s).1, matE, BindD.matE15 X.zeroNeOneSub par ((matSmul X.zeroNeOneSub).smul _), matEqZero111,
    matE2, matEqPow, hPow455]
  push_cast; ring
/-- 分情形证cPair为零 -/
theorem matEqZero61 (s):cPair (X.F (ptVec s)) (X.f 2) = 0 := by
  obtain ⟨g, h₀, h₁⟩: ∃ g:evGL p, g.1 (e p 0) = ptVec s ∧ g.1 (e p 1) = e p 2 := by
    cases s with
    | infty => exact exDerE (i := 1) (k := 2) (by simp [ptVec]) (by simp) (by simp [ptVec]) (by simp)
    | coe s => exact exDerE (i := 0) (k := 2) (by simp [ptVec]) (by simp) (by simp [ptVec]) (by simp)
  rw [f, ← h₀, ← h₁, ← X.smul_F _ _ (valNeZero3 0), ← X.smul_F _ _ (valNeZero3 1), Action.smul, Action.smul, mat20, X.pairFF0]
/-- 分情形证cPair为零 -/
theorem matEqZero49 (s):cPair (X.F (ptVec s)) (X.h 2) = 0 := by
  classical
  rw [h, X.topSmul.matEqInt2 (evMono 2) (valNeZero5 s), ite_eq_left (by cases s <;> simp [ptVec])]
end PerfectInfty
end APF.ResGeo
end
end

/- P.M16222 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
open BinFm
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N:FMS.{0} K}
namespace PerfectInfty
section CoprimeCardCondition
omit [Infinite K] [CharP K p] [PerfectRing K p]
/-- 将card值化为p+1 -/
theorem onePtE:Fintype.card (OnePoint (ZMod p)) = p+1 := by
  have:Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [this, Fintype.card_option, ZMod.card]
/-- 转换数域，将求和化为(p+1)*t -/
theorem oneEqAdd (t:ℝ): ∑ _s:OnePoint (ZMod p), t = (p+1)*t := by
  rw [Finset.sum_const, Finset.card_univ, onePtE, nsmul_eq_mul]; push_cast; rfl
/-- 将onePt6值化为z s -/
theorem leftInvInj (z:OnePoint (ZMod p) → M.F) (s):onePt6 p z (ptEmb (K := K) p s) = z s :=
  congrArg z (Function.leftInverse_invFun (ptEmb p).injective s)
/-- 把有限和化为求和 -/
theorem sum77 {A:Type*} [AddCommMonoid A] (F:OnePoint K → A) :
    ∑ v ∈ onePt7 p K, F v = ∑ s, F (ptEmb p s) := Finset.sum_map _ _ _
/-- 按定义得P v -/
theorem memModMem {P:OnePoint K → Prop} (h: ∀ s, P (ptEmb p s)): ∀ v ∈ onePt7 p K, P v := fun v hvAux => by
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hvAux
  exact h s
/-- 化简求ptEmb的值 -/
theorem zEqOnePt:ptEmb p ((0:ZMod p):OnePoint (ZMod p)) = ((0:K):OnePoint K) := by
  simp [ptEmb]
/-- 按定义求ptEmb的值 -/
theorem onePtE4:ptEmb p OnePoint.infty = (OnePoint.infty:OnePoint K) := rfl
/-- 证明ptEmb与数乘相容 -/
theorem ratSmul [DecidableEq K] (γ:GL (Fin 2) (ZMod p)) (s:OnePoint (ZMod p)) :
    ptEmb (K := K) p (γ • s) = γ.map (algebraMap (ZMod p) K) • ptEmb (K := K) p s := OnePoint.map_smul _ γ s
end CoprimeCardCondition
variable (z z':OnePoint (ZMod p) → M.F)
/-- 按定义，把univInvFun2化为sm34 -/
theorem oneMatEq:univInvFun2 z = sm34 p (onePt7 p K) (onePt6 p z) := rfl
/-- 把rHBd化为frobFp z t -/
theorem matEq4 (t:OnePoint K):(univInvFun2 z).rHBd t = frobFp z t := smId2 ..
/-- 验证点与超平面的monEnd.DegMat -/
theorem matSum:monEnd.DegMat (onePt7 p K) (onePt6 p z) (univInvFun2 z) := sm52 ..
/-- 推出radius (univInvFun2 z)=mat54 z -/
theorem mat188:radius (univInvFun2 z) = mat54 z := smId7 ..
/-- 将monEnd.TotalTop展开为求和 -/
theorem sum228 (ξ:MonotoneZero p M) :
    monEnd.TotalTop (onePt7 p K) (onePt6 p z) ξ = ∑ s, monEnd.intSubr (ptEmb p s) (z s) ξ-ξ.rHEqSupp := by
  simp only [monEnd.TotalTop, sum77, leftInvInj]
/-- 逐项相加控制距离 -/
theorem distBd118:dist (univInvFun2 z) (univInvFun2 z') ≤ ∑ s, dist (z s) (z' s) := by
  simpa only [sum77, leftInvInj] using (matSum z).filterLeDist (matSum z')
/-- 化简得mat54 z≤∑s,radius (z s) -/
theorem matLeSum2:mat54 z ≤ ∑ s, radius (z s) := by
  simpa only [sum77, leftInvInj] using! sumBd5 p (onePt7 p K) (onePt6 p z) OnePoint.infty
/-- 用和式控制mat54 z -/
theorem matBd36:mat54 z ≤ mat54 z' + ∑ s, dist (z s) (z' s) := by
  rw [← mat188, ← mat188]
  unfold radius
  linarith [distBd118 z z', dist_triangle (univInvFun2 z) (univInvFun2 z') 0]
/-- 将(frobFp z t).mom1展开为求和 -/
theorem sum174 (t:OnePoint K):(frobFp z t).mom1 = ∑ s, (z s).mom1 := by
  simpa only [sum77, leftInvInj] using! sum12 p (onePt7 p K) (onePt6 p z) t
/-- 用cPair控制和式 -/
theorem matBd125 (y:M.F): ∑ s, cPair (z s) y ≤ cPair (univInvFun2 z) (monEnd.coeffEqSupp _ y) := by
  have fin:(monEnd.coeffEqSupp (Frobenius.ofPerfectRing K p) y).MatEnd := by rw [monEnd.MatEnd, monEnd.matEqZero9]; exact ENNReal.zero_ne_top
  simpa only [monEnd.mat49, sum77, leftInvInj, matE (monEnd.coeffEqSupp _ y)] using (matSum z).le _ fin
/-- 把univInvFun2化为hom -/
theorem appZMod (φ:M.toSMS.Hom N.toSMS) (hφ: ∀ A:M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A) :
    univInvFun2 (fun s => FMS.mapF φ hφ (z s)) = (univInvFun2 z).hom φ hφ := appSm p (onePt7 p K) (onePt6 p z) φ hφ
/-- 把univInvFun2化为代数映射 -/
theorem algMap101 [DecidableEq K] (γ:GL (Fin 2) (ZMod p)) :
    univInvFun2 (fun s => z (γ • s)) = (univInvFun2 z).algMap7 (γ.map (algebraMap (ZMod p) K)) := by
  classical
  set γ' := γ.map (algebraMap (ZMod p) K)
  have image:(onePt7 p K).image (γ' • ·) = onePt7 p K := by
    refine Finset.eq_of_subset_of_card_le (fun v hvAux => ?_) ?_
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hvAux
      obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hw
      exact Finset.mem_map.2 ⟨γ • s, Finset.mem_univ _, ratSmul γ s⟩
    · rw [Finset.card_image_of_injective _ (MulAction.injective γ')]
  refine monEnd.sMonStepEq _ _ fun t => ?_
  rw [monEnd.algEqAdd, oneMatEq, oneMatEq, smId2, smId2, ← imE p _ _ t γ', image]
  refine rangeOnePtEq p _ _ _ _ (memModMem fun s => ?_)
  have:γ'⁻¹ • ptEmb (K := K) p s = ptEmb p (γ⁻¹ • s) := by rw [ratSmul, map_inv]
  rw [this, leftInvInj, leftInvInj, smul_inv_smul]
/-- 改写证univInvFun2与box换序 -/
theorem add513 {n n':M.F} (hn:L2F.IsOpp n n') (hk: ∀ s, L2F.stepCan n n' (z s)) (t:ℝ≥0) :
    univInvFun2 (fun s => (APF.RMA.box (z s) (t • n))) = (APF.RMA.box (univInvFun2 z) (monEnd.coeffEqSupp _ (((p+1)*t) • n))) := by
  have := smId28 p (onePt7 p K) (onePt6 p z) hn (memModMem fun s => by rw [leftInvInj]; exact hk s) fun _ => t
  rw [sum77, Finset.sum_const, Finset.card_univ, onePtE, nsmul_eq_mul, Nat.cast_succ] at this
  exact this
/-- 改写证frobFp与box换序 -/
theorem add201 {n n':M.F} (hn:L2F.IsOpp n n') (hk: ∀ s, L2F.stepCan n n' (z s)) (t:ℝ≥0) (v:OnePoint K) :
    frobFp (fun s => (APF.RMA.box (z s) (t • n))) v = (APF.RMA.box (frobFp z v) (((p+1)*t) • n)) := by
  have := sum6 p (onePt7 p K) (onePt6 p z) v hn (memModMem fun s => by rw [leftInvInj]; exact hk s) fun _ => t
  rw [sum77, Finset.sum_const, Finset.card_univ, onePtE, nsmul_eq_mul, Nat.cast_succ] at this
  exact this
/-- 将mat54值化为mat54 z -/
theorem mat216 (γ:GL (Fin 2) (ZMod p)):mat54 (fun s => z (γ • s)) = mat54 z := by
  classical
  have h := ((univInvFun2 z).matE137 (univInvFun2 z) OnePoint.infty 0 (γ.map (algebraMap (ZMod p) K))).1
  rw [matEqPow, matEqPow, ← algMap101, mat188, mat188] at h
  exact (pow_left_inj₀ (valNN _) (valNN _) two_ne_zero).1 h
/-- 改写证映射后mat54不变 -/
theorem appMat (φ:M.toSMS.Hom N.toSMS) (hφ: ∀ A:M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A) :
    mat54 (fun s => FMS.mapF φ hφ (z s)) = mat54 z := by
  rw [mat54, ← matEq4, appZMod, monEnd.app5, coneE4, matEq4, mat54]
omit [Infinite K] in
/-- 逐点得c.valPolyLe.mapF y=y -/
theorem yE11 (c:TSmul M) {y:M.F} (h:L2F.stepCan c.z c.z' y):c.valPolyLe.mapF y = y :=
  L2F.ext (funext fun t => c.sId8 (h t))
omit [Infinite K] in
/-- 按定义证使c'.z'与FMS.mapF相等 -/
theorem appTopA (c:TSmul M) (φ:M.toSMS.Hom N.toSMS)
    (hφ: ∀ A:M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A) :
    ∃ c':TSmul N, c'.z = FMS.mapF φ hφ c.z ∧ c'.z' = FMS.mapF φ hφ c.z' := by
  refine ⟨⟨_, _, c.R, (cone5 φ hφ).2 c.topA, fun t => ?_, ?_, ?_⟩, rfl, rfl⟩
  · exact congrArg (φ.app Unit) (c.int.1 t)
  · exact (congrArg (φ.app Unit) c.int.2.1).trans (φ.app Unit).map_top'
  · exact (congrArg (φ.app Unit) c.int.2.2).trans (φ.app Unit).map_bot'
/-- 改写求FMS.mapF的值 -/
theorem appHz4 (c:TSmul M) (φ:M.toSMS.Hom N.toSMS)
    (hφ: ∀ A:M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A) (c':TSmul N)
    (hz:c'.z = FMS.mapF φ hφ c.z) (hz':c'.z' = FMS.mapF φ hφ c.z') (y:M.F) :
    FMS.mapF φ hφ (c.valPolyLe.mapF y) = c'.valPolyLe.mapF (FMS.mapF φ hφ y) := by
  have coeffEqSupp:(monEnd.coeffEqSupp (Frobenius.ackMem K) y).hom φ hφ = monEnd.coeffEqSupp _ (FMS.mapF φ hφ y) :=
    monEnd.sMonStepEq _ _ fun s => by rw [monEnd.app5, monEnd.zId3, monEnd.zId3]
  rw [← monEnd.sMonBdEq2 (Λ := Frobenius.ackMem K) 0 OnePoint.infty c, ← monEnd.sMonBdEq2 (Λ := Frobenius.ackMem K) 0 OnePoint.infty c',
    ← coeffEqSupp, monEnd.appHz _ _ _ c φ hφ c' hz hz']
variable (j:ℕ) (s:OnePoint K) (c:TSmul M)
/-- 由algMap101推得subAppGt -/
theorem subAppGt (γ:GL (Fin 2) (ZMod p)) (u:OnePoint (ZMod p)) :
    (univInvFun2 fun s => z (γ • s)).sub12 j (ptEmb p u) c = (univInvFun2 z).sub12 j (ptEmb p (γ • u)) c := by
  classical
  rw [algMap101, monEnd.algMap29, ratSmul]
/-- 把FMS.mapF化为sub12 -/
theorem appHz2 (φ:M.toSMS.Hom N.toSMS) (hφ: ∀ A:M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A)
    (c':TSmul N) (hz:c'.z = FMS.mapF φ hφ c.z) (hz':c'.z' = FMS.mapF φ hφ c.z') :
    FMS.mapF φ hφ ((univInvFun2 z).sub12 j s c) = (univInvFun2 fun s => FMS.mapF φ hφ (z s)).sub12 j s c' := by
  rw [appZMod, monEnd.appHz _ _ _ c φ hφ c' hz hz']
/-- 由matMatEq2推得onePt16 -/
theorem onePt16:((univInvFun2 z).sub12 j s c).rankMes = (frobFp z OnePoint.infty).rankMes := by
  rw [monEnd.matMatEq2, ← matEq4, monEnd.arActNe2]
/-- 将radius值化为mat54 z -/
theorem mat211:radius ((univInvFun2 z).sub12 j s c) = mat54 z := by rw [monEnd.matMatEq3, mat188]
variable {c}
omit [Algebra (ZMod p) K] in
/-- 改写比较cPair的取值 -/
theorem matBd150 (ξ:MonotoneZero p M) {y:M.F} (hy:L2F.stepCan c.z c.z' y) :
    cPair ξ (monEnd.coeffEqSupp _ y) ≤ cPair (ξ.sub12 j s c) y := by
  have := ξ.matBd60 (monEnd.coeffEqSupp _ y) j s c
  rwa [monEnd.sMonBdEq2, yE11 c hy] at this
/-- 用cPair控制和式 -/
theorem matBd81 {y:M.F} (hy:L2F.stepCan c.z c.z' y): ∑ s, cPair (z s) y ≤ cPair ((univInvFun2 z).sub12 j s c) y :=
  (matBd125 z y).trans (matBd150 j s _ hy)
variable {z} {n n':M.F}
/-- 用sum_eq_zero推出cPair -/
theorem mat323 (hn:L2F.IsOpp n n') (hk: ∀ s, L2F.stepCan n n' (z s)) (h₁:L2F.stepCan c.z c.z' n)
    (h₂:L2F.stepCan c.z c.z' n'):cPair ((univInvFun2 z).sub12 j s c) n = ∑ s, cPair (z s) n ∧
      cPair (univInvFun2 z) (monEnd.coeffEqSupp _ n) = ∑ s, cPair (z s) n ∧ BindD n n' ((univInvFun2 z).sub12 j s c) := by
  have sum: ∑ s, cPair (z s) n + ∑ s, cPair (z s) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => (hn.sEqStep _).1 (hk s)
  have := hn.matNonpos ((univInvFun2 z).sub12 j s c)
  have := matBd125 z n
  have := matBd150 j s (univInvFun2 z) h₁
  have := matBd81 z j s h₂
  refine ⟨by linarith, by linarith, ?_⟩
  rw [BindD]; linarith
/-- 把APF.RMA.box化为sub12 -/
theorem add261 (hn:L2F.IsOpp n n') (hk: ∀ s, L2F.stepCan n n' (z s)) (h₁:L2F.stepCan c.z c.z' n)
    (h₂:L2F.stepCan c.z c.z' n') (t:ℝ≥0) :
    (APF.RMA.box ((univInvFun2 fun s => (APF.RMA.box (z s) (t • n))).sub12 j s c) (((p+1)*t) • n')) = (univInvFun2 z).sub12 j s c := by
  obtain ⟨e₁, e₂, par⟩ := mat323 j s hn hk h₁ h₂
  set r:ℝ≥0 := (p+1)*t
  have comapBd:L2F.stepCan c.z c.z' (r • n) := (c.topA.sEqStep _).2 (BindD.smul ((c.topA.sEqStep _).1 h₁) r)
  have coeffEqSupp:(monEnd.coeffEqSupp (Frobenius.ofPerfectRing K p) (r • n)).sub12 j s c = r • n := by rw [monEnd.sMonBdEq2, yE11 c comapBd]
  have box:monEnd.sub12 (APF.RMA.box (univInvFun2 z) (monEnd.coeffEqSupp _ (r • n))) j s c =
      (APF.RMA.box ((univInvFun2 z).sub12 j s c) ((monEnd.coeffEqSupp (Frobenius.ofPerfectRing K p) (r • n)).sub12 j s c)) := by
    refine L2F.distIdEq _ _ _ _ _ ?_
    change cPair ((univInvFun2 z).sub12 j s c) ((monEnd.coeffEqSupp (Frobenius.ofPerfectRing K p) (r • n)).sub12 j s c) = _
    rw [coeffEqSupp, monEnd.matCongrEq, matE2, matE2, e₁, e₂]
  rw [add513 z hn hk, box, coeffEqSupp]
  exact BindD.equivEqZero (valEqZero12 hn r) (par.stepH r)
end PerfectInfty
end APF.ResGeo
end
end

/- P.M95002 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
open BinFm
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N:FMS.{0} K} {a:Action (evGL p) M}
open PHM
namespace PerfectInfty
/-- 用sub12定义arFm2 -/
def arFm2 (X:PHM a) (j:ℕ) (c:TSmul M) (v:FpSpace p):M.F :=
  (univInvFun2 fun s => X.F (oneMod17 v s)).sub12 j (0:K) c
/-- 要求AtTopMes含inv及comapBdL -/
structure AtTopMes (X:PHM a) (j:ℕ) (c:TSmul M) (η:ℝ):Prop where
  inv: ∀ g, a.smul (valEqOne7 p succInj g) c.z = c.z ∧ a.smul (valEqOne7 p succInj g) c.z' = c.z'
  comapBdL: ∀ x, X.IsBalancedAt 0 x → L2F.stepCan c.z c.z' x
  opTgt:dist (((Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z) (X.f 0) ≤ η
  valuationIff_2:dist (((Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z') (X.h 0) ≤ η
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- h换成h'不改变suppMonomial3 -/
theorem suppMonomialE3 {n n' m m':M.F} (h:L2F.IsOpp n n') (h':L2F.IsOpp m m') (e:n = m) (e':n' = m') (j θ ϱ) :
    suppMonomial3 p h j θ ϱ = suppMonomial3 p h' j θ ϱ := by subst e e'; rfl
omit [Infinite K] [Algebra (ZMod p) K] in
/-- 构造AtTopMes所需见证 -/
theorem suppTop (hM:M.mass = 1) (X:PHM a) (j:ℕ) {θ:ℝ} (hθ:θ ∈ Set.Ico (0:ℝ) 1) (ϱ:ℕ) :
    AtTopMes X j (suppMonomial3 p X.antipodal j θ ϱ) (dist (X.f 0) ((X.f 0).truncate ϱ)+2/p^j) := by
  have Q:(Frobenius.ofPerfectRing K p).Q j = (p:ℝ≥0)^j := Nat.cast_pow p j
  refine ⟨fun g => ?_, fun x => suppMonomial5 X.antipodal j θ ϱ, ?_, ?_⟩
  · have topA := (cone5 (a.hom (valEqOne7 p succInj g)) (a.rank_hom_app _ Unit)).2 X.antipodal
    have h := appMonomial (p := p) X.antipodal j θ ϱ _ _ topA
    rw [suppMonomialE3 (p := p) topA X.antipodal (equivSwapEq X g) (equivSwapEq2 X g)] at h
    exact ⟨h.1.symm, h.2.symm⟩
  · rw [Q]; exact (distBd129 X.antipodal j θ ϱ hM hθ).1
  · rw [Q]; exact (distBd129 X.antipodal j θ ϱ hM hθ).2
variable (X:PHM a) (j:ℕ) (c:TSmul M)
/-- 把arFm2化为sub12 -/
theorem matZModGt:arFm2 X j c (e p 0) = (univInvFun2 fun s => X.F (ptVec s)).sub12 j (0:K) c := by rw [arFm2, repModEq]
/-- 按定义，把半径化为mat54 -/
theorem mat427:radius X.oneInfty3 = mat54 fun s => X.F (ptVec s) := rfl
/-- 化简证r•v换成v不改变arFm2 -/
theorem mulZeroEq {r:ZMod p} (hr:r ≠ 0) (v:FpSpace p):arFm2 X j c (r • v) = arFm2 X j c v := by
  obtain ⟨γ, h₁, h₂⟩ := onePtE14 hr
  simp only [arFm2, inftyRootEq X hr h₁ h₂]
  rw [← zEqOnePt (p := p), subAppGt (fun s => X.F (oneMod17 v s)), h₂, mul_zero]
/-- 由matZModGt推得matSumEq2 -/
theorem matSumEq2:(arFm2 X j c (e p 0)).rankMes = X.oneInfty3.rankMes := by rw [matZModGt, onePt16, oneInfty3]
/-- 核对arFm2对半径的影响 -/
theorem matSumEq:radius (arFm2 X j c (e p 0)) = radius X.oneInfty3 := by rw [matZModGt, mat211, mat427]
/-- 改写得(arFm2 X j c (e p 0)).mom1=0 -/
theorem valEqZero307:(arFm2 X j c (e p 0)).mom1 = 0 := by
  rw [L2F.mom1, matSumEq2, ← L2F.mom1, oneInfty3, sum174]
  exact Finset.sum_eq_zero fun s _ => X.normE (valNeZero5 s)
/-- 将dist化为距离 -/
theorem dist79 (A:ℝ≥0):dist (arFm2 X j c (e p 0)) ((arFm2 X j c (e p 0)).truncate A) =
    dist X.oneInfty3 (X.oneInfty3.truncate A) := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, L2F.distEqMax, L2F.distEqMax, matSumEq2]
/-- 用cPair控制和式 -/
theorem appCone5 (θ:ℝ) (ϱ:ℕ) (φ:M.toSMS.Hom N.toSMS)
    (hφ: ∀ A:M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A) {n n':N.F} (hn:L2F.IsOpp n n')
    (hk: ∀ x, L2F.stepCan n n' (FMS.mapF φ hφ x)): ∑ s, cPair (FMS.mapF φ hφ (X.F (ptVec s))) n ≤
      cPair (FMS.mapF φ hφ (arFm2 X j (suppMonomial3 p X.antipodal j θ ϱ) (e p 0))) n := by
  have topA := (cone5 φ hφ).2 X.antipodal
  obtain ⟨hz, hz'⟩ := appMonomial (p := p) X.antipodal j θ ϱ φ hφ topA
  rw [matZModGt, appHz2 _ _ _ _ φ hφ _ hz hz']
  exact matBd81 _ _ _ (suppMonomial5 topA j θ ϱ (matNonposMat topA hn (hk _) (hk _)).1)
namespace AtTopMes
variable {X j c} {η:ℝ} (h:AtTopMes X j c η)
include h
/-- 逐点，把数乘化为arFm2 -/
theorem appAEq (g:evGL p) {v:FpSpace p} (hvAux:v ≠ 0) :
    a.smul (valEqOne7 p succInj g) (arFm2 X j c v) = arFm2 X j c (g.1 v) := by
  rw [arFm2, Action.smul, appHz2 _ _ _ _ _ _ c (h.inv g).1.symm (h.inv g).2.symm, arFm2]
  congr 2
  funext s
  exact (X.smul_F _ _ (valNeZero146 hvAux s)).trans (congrArg X.F (inftyEq2 g v s))
/-- 用cPair控制和式 -/
theorem aId {Z:M.F} (hZImpl:X.IsBalancedAt 0 Z): ∑ s, cPair (X.F (ptVec s)) Z ≤ cPair (arFm2 X j c (e p 0)) Z := by
  rw [matZModGt]; exact matBd81 _ _ _ (h.comapBdL Z hZImpl)
/-- 验证积满足cPair -/
theorem topMemEq:cPair (arFm2 X j c (e p 0)) X.V = (p+1)*radius (X.f 0)^2 ∧ BindD X.V X.V' (arFm2 X j c (e p 0)) := by
  obtain ⟨eq, -, par⟩ := mat323 j (0:K) X.zeroNeOneSub (zOnePt3 X) (h.comapBdL _ (topBox_2 X))
    (h.comapBdL _ (topBox X))
  rw [← matZModGt] at eq par
  simp only [matEqPow10, oneEqAdd] at eq
  exact ⟨eq, par⟩
omit [Infinite K] [Algebra (ZMod p) K] in
/-- 用2*η*radius y控制polyMvP2 -/
theorem distLeMul8 {y:M.F} (hy:L2F.stepCan c.z c.z' y):polyMvP2 (X.f 0) (X.h 0) y ≤ 2*η*radius y := by
  set δ := ((Frobenius.ofPerfectRing K p).Q j)⁻¹
  have par:BindD (δ • c.z) (δ • c.z') y := BindD.stepH ((c.topA.sEqStep y).1 hy) δ
  have h₁ := (matLeDist y _ _).trans (mul_le_mul_of_nonneg_left h.opTgt (valNN y))
  have h₂ := (matLeDist y _ _).trans (mul_le_mul_of_nonneg_left h.valuationIff_2 (valNN y))
  rw [BindD] at par
  rw [polyMvP2]; linarith
/-- 以乘2的积约束polyMvP2 -/
theorem mulBd66:polyMvP2 (X.f 0) (X.h 0) (arFm2 X j c (e p 0)) ≤ 2*η*radius X.oneInfty3 := by
  rw [← matSumEq X j c]; exact h.distLeMul8 (monEnd.sMonBd _ _ _ _)
/-- 将cPair化为和 -/
theorem mat201:cPair (arFm2 X j c (e p 0)) (X.f 1) =
    cPair (arFm2 X j c (e p 0)) (X.h 0)+(p+1)*radius (X.f 0)^2 := by
  rw [topTopBoxEq, BindD.matBd X.zeroNeOneSub (oneInfty8 X) h.topMemEq.2, h.topMemEq.1]
/-- 线性组合核对polyMvP2的等式 -/
theorem parMatEq :
    polyMvP2 (X.f 1) (X.h 1) (arFm2 X j c (e p 0)) = polyMvP2 (X.f 0) (X.h 0) (arFm2 X j c (e p 0)) := by
  have par := h.topMemEq.2
  rw [polyMvP2, polyMvP2, h.mat201, topTopBoxEq2,
    BindD.matBd ((boxMidEqL _ _).trans X.zeroNeOneSub) (zOnePt4 X).symm par.symm, ← h.topMemEq.1]
  rw [BindD] at par
  linarith
/-- 线性组合证polyMvP2非正 -/
theorem valNonpos4:polyMvP2 (X.f 2) (X.h 2) (arFm2 X j c (e p 0)) ≤ 0 := by
  have h₁ := h.aId (eqNeInr2 X 2)
  have h₂ := h.aId (eqNeInr X 2)
  simp only [matEqZero61, matEqZero49, Finset.sum_const_zero] at h₁ h₂
  rw [polyMvP2]; linarith
omit [Infinite K] [Algebra (ZMod p) K] in
/-- 点与超平面中有0≤η -/
theorem valNonneg3:0 ≤ η := dist_nonneg.trans h.opTgt
/-- 以乘2的积约束polyMvP2 -/
theorem comapBd (i:ℕ) (hi:i ≤ 2):polyMvP2 (X.f i) (X.h i) (arFm2 X j c (e p 0)) ≤ 2*η*radius X.oneInfty3 := by
  have := h.valNonneg3
  have := valNN X.oneInfty3
  interval_cases i
  · exact h.mulBd66
  · exact h.parMatEq.trans_le h.mulBd66
  · exact h.valNonpos4.trans (by positivity)
/-- 以乘2的积约束两项之差 -/
theorem powLeMul7: |cPair (arFm2 X j c (e p 0)) (X.f 0)+cPair (arFm2 X j c (e p 0)) (X.f 1)-(p+1)*radius (X.f 0)^2| ≤
    2*η*radius X.oneInfty3 := by
  have h₁ := h.mulBd66
  have h₂ := X.antipodal.matNonpos (arFm2 X j c (e p 0))
  rw [polyMvP2] at h₁
  rw [h.mat201, abs_le]
  constructor <;> linarith
end AtTopMes
/-- 逐点核对monEnd.intSubr的等式 -/
theorem sMonEnd12 (Y:PHM a) (s:OnePoint (ZMod p)) :
    monEnd.intSubr (ptEmb p s) (Y.F (ptVec s)) (univInvFun2 fun s => X.F (ptVec s)) =
      monEnd.intSubr (0:K) (Y.f 0) (univInvFun2 fun s => X.F (ptVec s)) := by
  classical
  obtain ⟨g, γ, h₀, hg⟩ := zModE3 (a := a) s
  have evalEqMap:(univInvFun2 fun s => X.F (ptVec s)).hom (a.hom g) (a.rank_hom_app g Unit) =
      (univInvFun2 fun s => X.F (ptVec s)).algMap7 (γ.map (algebraMap (ZMod p) K)) := by
    rw [← appZMod, ← algMap101]
    exact congrArg univInvFun2 (funext (hg X))
  have label:FMS.mapF (a.hom g) (a.rank_hom_app g Unit) (Y.f 0) = Y.F (ptVec s) := by
    rw [← h₀, ← hg Y, zMod16, Action.smul]
  rw [← monEnd.monotoneZeroLeOneEq _ (0:K) (Y.f 0) (a.hom g) (a.rank_hom_app g Unit), evalEqMap, label, (monEnd.matE137 _ 0 _ _ _).2.2,
    ← zEqOnePt (p := p), ← ratSmul, h₀]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 把距离化为半径 -/
theorem dist121 {Y:PHM a} (hY:X.IsBalancedAt 0 (Y.f 0)) (s:OnePoint (ZMod p)) :
    dist (X.F (ptVec s)) (Y.F (ptVec s)) = radius (APF.RMA.box (Y.f 0) (X.h 0)) := by
  obtain ⟨g, hg⟩ := exInftyU s
  have topA:(APF.RMA.box (X.h 0) (X.f 0)) = 0 := (boxMidEqL _ _).trans X.antipodal
  rw [← hg, ← X.smul_F g _ (valNeZero3 0), ← Y.smul_F g _ (valNeZero3 0), Action.smul, Action.smul, (isoCone2 _ _).dist_eq,
    ← BindD.distBd topA (topBox3 X 0).symm (BindD.symm ((X.antipodal.sEqStep _).1 hY)), dist_comm,
    show (APF.RMA.box (X.F (e p 0)) (X.h 0)) = 0 from X.antipodal, radius]
variable {X j c} in
/-- 用和控制Y.eval4 -/
theorem AtTopMes.exHt {η:ℝ} (h:AtTopMes X j c η) {Y:PHM a} (hY:X.IsBalancedAt 0 (Y.f 0)) :
    Y.eval4 ≤ X.eval4+2*(p+1)*cPair (arFm2 X j c (e p 0)) (APF.RMA.box (Y.f 0) (X.h 0)) +
      2*((p+1)*radius (APF.RMA.box (Y.f 0) (X.h 0)))^2+4*(p+1)*η*radius X.oneInfty3 := by
  set ξ:MonotoneZero p M := univInvFun2 fun s => X.F (ptVec s)
  set δ := ((Frobenius.ofPerfectRing K p).Q j)⁻¹
  have env := ((matSum fun s => X.F (ptVec s)).powLeDist2 (matSum fun s => Y.F (ptVec s))).2
  simp only [sum228, sum77, leftInvInj, sMonEnd12, dist121 X hY, oneEqAdd, mat188] at env
  have S := valNN X.oneInfty3
  have h7 := ξ.subLeMat2 j (0:K) c (Y.f 0)
  rw [yE11 c (h.comapBdL _ hY), ← matZModGt, matE] at h7
  have evalBd := ξ.subLeDist (0:K) (δ • c.z) (X.f 0)
  rw [mat188, ← mat427] at evalBd
  have hEvalBdE := matLeDist (arFm2 X j c (e p 0)) (APF.RMA.box (Y.f 0) (δ • c.z')) (APF.RMA.box (Y.f 0) (X.h 0))
  have box := distBd (Y.f 0) (δ • c.z') (Y.f 0) (X.h 0)
  rw [dist_self, zero_add] at box
  rw [matSumEq] at hEvalBdE
  have con:monEnd.intSubr (0:K) (Y.f 0) ξ-monEnd.intSubr (0:K) (X.f 0) ξ ≤
      cPair (arFm2 X j c (e p 0)) (APF.RMA.box (Y.f 0) (X.h 0))+2*η*radius X.oneInfty3 := by
    nlinarith [mul_le_mul_of_nonneg_right h.opTgt S, mul_le_mul_of_nonneg_left (box.trans h.valuationIff_2) S]
  have k:(0:ℝ) ≤ p+1 := by positivity
  rw [eval4, eval4, mat427 Y, mat427 X] at *
  nlinarith [mul_le_mul_of_nonneg_left con k]
end PerfectInfty
end APF.ResGeo
end
end

/- P.M05311 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
open BinFm
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N:FMS.{0} K} {a:Action (evGL p) M}
open PHM
namespace PerfectInfty
section General
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
/-- 以乘2的积约束幂 -/
theorem distLeMul62 (d:FMS.LaxHom M N) (x y:M.F) :
    dist (d.mapF (APF.RMA.box x y)) (APF.RMA.box (d.mapF x) (d.mapF y))^2 ≤ 2*(cPair (d.mapF x) (d.mapF y)-cPair x y) := by
  have self (u v:M.F):cPair (APF.RMA.box u v) u = radius u^2+cPair u v := by
    rw [cPair, dist_comm, dist4, powEqMat]; ring
  have h₁ := matBd10 d (APF.RMA.box x y) x
  have h₂ := matBd10 d (APF.RMA.box x y) y
  have h₃ := matBd (d.mapF (APF.RMA.box x y)) (d.mapF x) (d.mapF y)
  rw [self] at h₁
  rw [boxMidEqL x, self, boxMidEqL y, matE y] at h₂
  rw [intIoi, powEqMat, matWithEq, matWithEq, matWithEq, powEqMat]
  linarith
variable (c:TSmul M) {x x':M.F} (hx:L2F.stepCan c.z c.z' x) (hx':L2F.stepCan c.z c.z' x') (y:M.F)
include hx
/-- 比较cPair第1参数的影响 -/
theorem hxTopLe:cPair y x ≤ cPair (c.valPolyLe.mapF y) x := by
  simpa only [yE11 c hx] using matBd10 c.valPolyLe y x
include hx'
/-- 比较polyMvP2第3参数的影响 -/
theorem hxTopLe2:polyMvP2 x x' (c.valPolyLe.mapF y) ≤ polyMvP2 x x' y := by
  rw [polyMvP2, polyMvP2]; linarith [hxTopLe c hx y, hxTopLe c hx' y]
omit hx in
/-- 用和控制cPair -/
theorem addBd265 (topA:L2F.IsOpp x x'):cPair (c.valPolyLe.mapF y) x ≤ cPair y x+polyMvP2 x x' y := by
  rw [polyMvP2]; linarith [hxTopLe c hx' y, topA.matNonpos (c.valPolyLe.mapF y)]
end General
/-- 要求组合inv与comapBdL等条件 -/
structure ComputableSized (X:PHM a) (c:TSmul M):Prop where
  inv: ∀ g, a.smul (valEqOne7 p succInj g) c.z = c.z ∧ a.smul (valEqOne7 p succInj g) c.z' = c.z'
  comapBdL: ∀ i ≤ 1, L2F.stepCan c.z c.z' (X.f i) ∧ L2F.stepCan c.z c.z' (X.h i)
namespace ComputableSized
variable {X:PHM a} {c:TSmul M} (h:ComputableSized X c) {η:ℝ} (Φ:ZSig X η)
include h
omit [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- smul与mapF换序 -/
theorem infPEq (g:evGL p) (y:M.F) :
    a.smul (valEqOne7 p succInj g) (c.valPolyLe.mapF y) = c.valPolyLe.mapF (a.smul (valEqOne7 p succInj g) y) :=
  appHz4 c _ _ c (h.inv g).1.symm (h.inv g).2.symm y
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 用comapBdL推出L2F.stepCan -/
theorem ltEqBd (i:ℕ) (hi:i ≤ 2):L2F.stepCan c.z c.z' (X.f i) ∧ L2F.stepCan c.z c.z' (X.h i) := by
  rcases hi.lt_or_eq with hi | rfl
  · exact h.comapBdL i (by omega)
  have swap:valEqOne7 p succInj (sgZMod5 p 0 1) = sgZMod5 p 1 2 := sgZModE succInj 0 1
  obtain ⟨hz, hz'⟩ := h.inv (sgZMod5 p 0 1)
  have hf := equiv2 X 1 2 1
  have hh := equiv3 X 1 2 1
  rw [swap] at hz hz'
  rw [Equiv.swap_apply_left] at hf hh
  rw [← hz, ← hz', ← hf, ← hh]
  exact ⟨(cone4 _ _).2 (h.comapBdL 1 le_rfl).1, (cone4 _ _).2 (h.comapBdL 1 le_rfl).2⟩
/-- 用η控制polyMvP2 -/
theorem comapBd (i:ℕ) (hi:i ≤ 2):polyMvP2 (X.f i) (X.h i) (c.valPolyLe.mapF Φ.H₀) ≤ η :=
  (hxTopLe2 c (h.ltEqBd i hi).1 (h.ltEqBd i hi).2 _).trans (Φ.comapBd i hi)
/-- 用3*η控制两项之差 -/
theorem powLeMul7: |cPair (c.valPolyLe.mapF Φ.H₀) (X.f 0)+cPair (c.valPolyLe.mapF Φ.H₀) (X.f 1)-(p+1)*radius (X.f 0)^2| ≤
    3*η := by
  obtain ⟨f₀, h₀⟩ := h.comapBdL 0 zero_le_one
  obtain ⟨f₁, h₁⟩ := h.comapBdL 1 le_rfl
  have topA:L2F.IsOpp (X.f 1) (X.h 1) := X.valEqZero32 (evMono 1) (by simp)
  obtain ⟨lo, hi⟩ := abs_le.1 Φ.hMatBd5
  rw [abs_le]
  constructor <;> linarith [hxTopLe c f₀ Φ.H₀, hxTopLe c f₁ Φ.H₀, addBd265 c h₀ Φ.H₀ X.antipodal,
    addBd265 c h₁ Φ.H₀ topA, Φ.comapBd 0 (by omega), Φ.comapBd 1 (by omega)]
omit h in
/-- 验证和满足polyMvP2 -/
theorem addBd335 (s):polyMvP2 (X.f 0) (X.h 0) (Φ.H (ptVec s)) ≤ η ∧ radius (Φ.H (ptVec s)) ≤ radius X.oneInfty3+η := by
  obtain ⟨g, hg⟩ := exInftyU s
  rw [← hg, ← Φ.hToMap g _ (valNeZero3 0)]
  refine ⟨?_, by rw [Action.smul, coneE4]; linarith [(abs_le.1 Φ.norm).2]⟩
  rw [← equivSwapEq X g, ← equivSwapEq2 X g]
  simpa only [polyMvP2, Action.smul, mat20] using Φ.comapBd 0 (by omega)
/-- 以平方根项估计距离 -/
theorem distLeMul77 {t:ℝ≥0} (ht:t ≤ 1) (s) :
    dist (c.valPolyLe.mapF (APF.RMA.box (Φ.H (ptVec s)) (t • X.h 0))) (APF.RMA.box (c.valPolyLe.mapF (Φ.H (ptVec s))) (t • X.h 0)) ≤ √(2*η) := by
  obtain ⟨f₀, h₀⟩ := h.comapBdL 0 zero_le_one
  have box := distLeMul62 c.valPolyLe (Φ.H (ptVec s)) (t • X.h 0)
  have subCard := addBd265 c f₀ (Φ.H (ptVec s)) ((boxMidEqL _ _).trans X.antipodal)
  have hAddBdE15 := (addBd335 Φ s).1
  have hη:0 ≤ η := (abs_nonneg _).trans Φ.mean
  have ht':(t:ℝ) ≤ 1 := ht
  rw [matEq, yE11 c h₀, matE2, matE2] at box
  rw [polyMvP2] at subCard hAddBdE15
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [t.coe_nonneg]
variable [IsAlgClosed K]
omit [IsAlgClosed K] in
/-- 用和控制积 -/
theorem finsuppEqAdd (hM:M.mass = 1):(p^2+p+1)*(X.eval4-p*radius (X.f 0)^2) ≤
    mat54 (fun s => (APF.RMA.box (c.valPolyLe.mapF (Φ.H (ptVec s))) (((p:ℝ≥0)/(p+1)) • X.h 0)))^2 +
      (η+2*((p+1) * √(2*η))*((p+1)*(radius X.oneInfty3+η+radius (X.f 0)))) := by
  set t:ℝ≥0 := p/(p+1)
  have ht:t ≤ 1 := div_le_one_of_le₀ le_self_add zero_le
  have count := Φ.finsuppEqAdd
  set T := mat54 fun s => (APF.RMA.box (Φ.H (ptVec s)) (t • X.h 0))
  set T' := mat54 fun s => (APF.RMA.box (c.valPolyLe.mapF (Φ.H (ptVec s))) (t • X.h 0))
  have opTgt:T ≤ T'+(p+1) * √(2*η) := by
    refine (matBd16 hM c.valPolyLe _).trans ((matBd36 _ _).trans (add_le_add le_rfl ?_))
    exact (Finset.sum_le_sum fun s _ => h.distLeMul77 Φ ht s).trans_eq (oneEqAdd _)
  have label (s):radius (APF.RMA.box (Φ.H (ptVec s)) (t • X.h 0)) ≤ radius X.oneInfty3+η+radius (X.f 0) := by
    have := distBd (Φ.H (ptVec s)) (t • X.h 0) 0 0
    rw [boxEqTop, ← radius, ← radius, ← radius, val3, X.matEqMatEq (evMono 0)] at this
    linarith [(addBd335 Φ s).2, mul_le_of_le_one_left (valNN (X.f 0)) (show (t:ℝ) ≤ 1 from ht)]
  have bound:T ≤ (p+1)*(radius X.oneInfty3+η+radius (X.f 0)) :=
    (matLeSum2 _).trans ((Finset.sum_le_sum fun s _ => label s).trans_eq (oneEqAdd _))
  have hT:0 ≤ T := valNN _
  have hu:0 ≤ (p+1) * √(2*η) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left bound hu, mul_le_mul_of_nonneg_left opTgt hT, sq_nonneg (T-T')]
end ComputableSized
/-- 比较cPair第1参数的影响 -/
theorem appHz3 (c:TSmul M) (φ:M.toSMS.Hom N.toSMS)
    (hφ: ∀ A:M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A) {n n':N.F} (hn:L2F.IsOpp n n')
    (hk: ∀ x, L2F.stepCan n n' (FMS.mapF φ hφ x)) (y:M.F) :
    cPair (FMS.mapF φ hφ y) n ≤ cPair (FMS.mapF φ hφ (c.valPolyLe.mapF y)) n := by
  obtain ⟨c', hz, hz'⟩ := appTopA c φ hφ
  rw [appHz4 c φ hφ c' hz hz']
  exact hxTopLe c' (matNonposMat c'.topA hn (hz ▸ hk _) (hz' ▸ hk _)).1 _
/-- 最终有E η≤ε -/
theorem toSmBd3 {E:ℝ → ℝ} (hE:Continuous E) (h0:E 0 = 0) {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ η in 𝓝[>] 0, E η ≤ ε :=
  ((hE.tendsto' 0 0 h0).eventually (eventually_le_nhds hε)).filter_mono nhdsWithin_le_nhds
end PerfectInfty
end APF.ResGeo
end
end

/- P.M82888 -/
section
noncomputable section
namespace APF.PPM.WCP.FinsuppWt
open MvPolynomial
variable {p:ℕ} [Fact p.Prime] {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ} {K:Type} [Field K]
section supported
variable {σ:Type} {y:σ} {Q:MvPolynomial σ K}
omit [Fact p.Prime] in
/-- 改写得p∣a y -/
theorem pDvd [CharP K p] (h:pderiv y Q = 0) {a:σ →₀ ℕ} (ha:a ∈ Q.support):p ∣ a y := by
  rcases Nat.eq_zero_or_pos (a y) with h0 | h0
  · rw [h0]; exact dvd_zero p
  have hle:Finsupp.single y 1 ≤ a := Finsupp.single_le_iff.2 h0
  have hc := coeff_pderiv (i := y) Q (a-Finsupp.single y 1)
  rw [h, tsub_add_cancel_of_le hle, Finsupp.tsub_apply, Finsupp.single_eq_same, ← Nat.cast_succ,
    Nat.succ_eq_add_one, Nat.sub_add_cancel h0] at hc
  exact (CharP.cast_eq_zero_iff K p _).1 ((mul_eq_zero.1 hc.symm).resolve_left (mem_support_iff.1 ha))
end supported
variable {y:inrE dep} {Q:psIdl K dep}
/-- 对i归纳，将幂写作D值 -/
theorem finsupp34 [CharP K p] [Infinite K] (l:ι) (h0:0 < dep l) (i:ℕ) (hi:i < dep l) :
    D p K (Finsupp.single (⟨(l, 0), h0⟩:inrE dep) 1)^p^i = D p K (Finsupp.single (⟨(l, i), hi⟩:inrE dep) 1) := by
  induction i with
  | zero => rw [pow_zero, pow_one]
  | succ i ih => rw [pow_succ, pow_mul, ih (by omega), finsupp21 l i 1 hi]
end APF.PPM.WCP.FinsuppWt
end
end
