import Conjectures.Goldbach.AlreadRationalRadical.ProjectiveSymmetryBounds
import Conjectures.Goldbach.AlreadRationalRadical.WeightedModelPairs

/-! 在给定扩张中构造稠密模型，考察点与超平面数据经限制后的相容性。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType61 {T:Sort*} (_:T) := T

/- P.M54415 -/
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
namespace PerfectInfty
variable (X:PHM a)
/-- 由X.F构造zOnePt6 -/
def zOnePt6 (i:OnePoint (ZMod p)) (r:ZMod p):M.F := X.F (zMod14 succInj (ptVec i)+r • e p 0)
/-- 取值为t.elim y (zOnePt6 X i) -/
def elimMod2 (y:M.F) (i:OnePoint (ZMod p)) (t:OnePoint (ZMod p)):M.F := t.elim y (zOnePt6 X i)
/-- 由t.elim构造elimOnePt2 -/
def elimOnePt2 (r r':ZMod p) (t:OnePoint (ZMod p)):M.F :=
  t.elim (zOnePt6 X OnePoint.infty r') fun s => zOnePt6 X s (r+s*r')
section OneMod
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
/-- 核对zOnePt6对半径的影响 -/
theorem powInftyEq (i r):radius (zOnePt6 X i r) = radius (X.f 0) := by
  refine X.pow12 fun h => ?_
  cases i with
  | infty => simpa [ptVec] using congrArg (coordFn p 2) h
  | coe s => simpa [ptVec] using congrArg (coordFn p 1) h
/-- 逐点证使数乘与0:ZMod p相等 -/
theorem oneEqMod4: ∃ γ:GL (Fin 2) (ZMod p), γ • (OnePoint.infty:OnePoint (ZMod p)) = (0:ZMod p) ∧
    ∀ i, elimMod2 X (X.f 0) i = fun t => X.F (oneMod17 (ptVec i) (γ • t)) := by
  obtain ⟨γ, h₁, h₂, h₃⟩ := oneEqMod3 (p := p)
  refine ⟨γ, h₁, fun i => funext fun t => ?_⟩
  cases t with
  | infty => simp [h₁, elimMod2, oneMod17]
  | coe t =>
    rcases eq_or_ne t 0 with rfl | ht
    · simp [h₂, elimMod2, oneMod17, zOnePt6]
    · rw [h₃ t ht, ← X.F_smul t _ ht]
      simp [elimMod2, oneMod17, zOnePt6, smul_inv_smul₀ ht, add_comm]
/-- 逐点，把elimOnePt2化为X.F -/
theorem adj8 (r r':ZMod p) :
    elimOnePt2 X r r' = fun t => X.F (adjE (e p 1+r • e p 0) (e p 2+r' • e p 0) t) := by
  funext t
  cases t with
  | infty => simp [elimOnePt2, zOnePt6, adjE, ptVec]
  | coe t =>
    simp only [elimOnePt2, zOnePt6, adjE, ptVec, OnePoint.elim_some, map_add, map_smul, zMod10, add72]
    congr 1
    module
/-- 反证，将求和化为dist y y' -/
theorem dist147 (y y':M.F) (i): ∑ t, dist (elimMod2 X y i t) (elimMod2 X y' i t) = dist y y' := by
  rw [Finset.sum_eq_single OnePoint.infty _ (by simp)]
  · rfl
  · intro t _ ht
    cases t with
    | infty => exact absurd rfl ht
    | coe t => exact dist_self _
end OneMod
/-- 逐点，把mat54化为半径 -/
theorem mat692 (g:evGL p):mat54 (fun s => X.F (adjE (g.1 (e p 0)) (g.1 (e p 1)) s)) = radius X.oneInfty3 := by
  rw [mat427, ← appMat (fun s => X.F (ptVec s)) (a.hom g) (a.rank_hom_app g Unit)]
  refine congrArg mat54 (funext fun s => ?_)
  rw [← adjIdId3, ← rep8, ← X.smul_F g _ (valNeZero5 s), Action.smul]
/-- 把mat54化为半径 -/
theorem mat677 (r r':ZMod p):mat54 (elimOnePt2 X r r') = radius X.oneInfty3 := by
  obtain ⟨g, h₁, h₂⟩ := exDerE (u := e p 1+r • e p 0) (w := e p 2+r' • e p 0) (i := 1) (k := 2)
    (by simp) (by simp) (by simp) (by simp)
  rw [adj8, ← h₁, ← h₂, mat692]
namespace AtTopMes
variable {X} {j:ℕ} {c:TSmul M} {η:ℝ} (h:AtTopMes X j c η)
include h
/-- 核对arFm2对半径的影响 -/
theorem matModEq (i):radius (arFm2 X j c (ptVec i)) = radius X.oneInfty3 := by
  obtain ⟨g, hg⟩ := exInftyU i
  rw [← hg, ← h.appAEq g (valNeZero3 0), Action.smul, coneE4, matSumEq]
/-- 用mat54控制差 -/
theorem subLeMat8 (i):radius X.oneInfty3-η ≤ mat54 (elimMod2 X (((Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z) i) := by
  obtain ⟨γ, -, eq⟩ := oneEqMod4 X
  have evalBd := matBd36 (elimMod2 X (X.f 0) i) (elimMod2 X (((Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z) i)
  rw [dist147, dist_comm, eq, mat216 fun s => X.F (oneMod17 (ptVec i) s), ← mat211 _ j (0:K) c,
    ← arFm2, h.matModEq] at evalBd
  linarith [h.opTgt]
/-- 用η控制距离 -/
theorem distBd229 (i):dist ((univInvFun2 (elimMod2 X (((Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z) i)).sub12 j OnePoint.infty c)
    (arFm2 X j c (ptVec i)) ≤ η := by
  obtain ⟨γ, hγ, eq⟩ := oneEqMod4 X
  have fib:arFm2 X j c (ptVec i) = (univInvFun2 (elimMod2 X (X.f 0) i)).sub12 j OnePoint.infty c := by
    rw [eq, ← onePtE4 (p := p), subAppGt fun s => X.F (oneMod17 (ptVec i) s), hγ, zEqOnePt, arFm2]
  rw [fib]
  exact (monEnd.distBd68 ..).trans ((distBd118 ..).trans ((dist147 ..).trans_le h.opTgt))
/-- 用和控制半径 -/
theorem logHtLeBd:radius (APF.RMA.box (frobFp (fun i => (univInvFun2 (elimMod2 X (((Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z) i)).sub12 j OnePoint.infty c)
      OnePoint.infty) ((p:ℝ≥0) • ((Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z')) ≤
    mat54 (fun s => (APF.RMA.box (arFm2 X j c (ptVec s)) (((p:ℝ≥0)/(p+1)) • X.h 0)))+(2*p+1)*η := by
  set δ := ((Frobenius.ofPerfectRing K p).Q j)⁻¹
  set t:ℝ≥0 := p/(p+1)
  set H := fun i => (univInvFun2 (elimMod2 X (δ • c.z) i)).sub12 j OnePoint.infty c
  have ht:(p+1)*t = p := mul_div_cancel₀ _ (by positivity)
  have ht':((p:ℝ)+1)*t = p := by exact_mod_cast ht
  have topA:L2F.IsOpp (δ • c.z') (δ • c.z) := valEqZero12 ((boxMidEqL _ _).trans c.topA) δ
  have comapBdL (i):L2F.stepCan (δ • c.z') (δ • c.z) (H i) :=
    (topA.sEqStep _).2 (BindD.stepH (BindD.symm ((c.topA.sEqStep _).1 (monEnd.sMonBd _ _ _ _))) δ)
  have opTgt (i):dist (APF.RMA.box (H i) (t • δ • c.z')) (APF.RMA.box (arFm2 X j c (ptVec i)) (t • X.h 0)) ≤ η+t*η := by
    refine (distBd ..).trans (add_le_add (h.distBd229 i) ?_)
    rw [RMA.distE]
    exact mul_le_mul_of_nonneg_left h.valuationIff_2 t.2
  have keep := add201 H topA comapBdL t OnePoint.infty
  rw [ht] at keep
  rw [← keep, ← mat54]
  refine (matBd36 _ _).trans (add_le_add le_rfl ((Finset.sum_le_sum fun i _ => opTgt i).trans_eq ?_))
  rw [oneEqAdd, mul_add, ← mul_assoc, ht']; ring
/-- 清分母时用和控制mat54 -/
theorem matBd34:mat54 (fun s => (APF.RMA.box (arFm2 X j c (ptVec s)) (((p:ℝ≥0)/(p+1)) • X.h 0))) ≤
    (p+1)*radius X.oneInfty3+p*radius (X.f 0) := by
  have label (s):radius (APF.RMA.box (arFm2 X j c (ptVec s)) (((p:ℝ≥0)/(p+1)) • X.h 0)) ≤
      radius X.oneInfty3+p/(p+1)*radius (X.f 0) := by
    have := distBd (arFm2 X j c (ptVec s)) (((p:ℝ≥0)/(p+1)) • X.h 0) 0 0
    rw [boxEqTop, ← radius, ← radius, ← radius, h.matModEq, val3, X.matEqMatEq (evMono 0)] at this
    exact_mod_cast this
  refine (matLeSum2 _).trans ((Finset.sum_le_sum fun s _ => label s).trans_eq ?_)
  rw [oneEqAdd]; field_simp
/-- 用和控制积 -/
theorem finsuppEqAdd:(p^2+p+1)*(X.eval4-p*radius (X.f 0)^2) ≤
    mat54 (fun s => (APF.RMA.box (arFm2 X j c (ptVec s)) (((p:ℝ≥0)/(p+1)) • X.h 0)))^2 +
      ((p+1)*(2*η*radius X.oneInfty3)+p*(2*η*radius (X.f 0)+η^2) +
        2*((2*p+1)*η)*((p+1)*radius X.oneInfty3+p*radius (X.f 0))+((2*p+1)*η)^2) := by
  set δ := ((Frobenius.ofPerfectRing K p).Q j)⁻¹
  have count: ∑ i, radius (univInvFun2 (elimMod2 X (δ • c.z) i))^2 + ∑ r, ∑ r', radius (univInvFun2 (elimOnePt2 X r r'))^2 -
      p*(radius (δ • c.z)^2 + ∑ i, ∑ r, radius (zOnePt6 X i r)^2) ≤
      radius (APF.RMA.box (frobFp (fun i => (univInvFun2 (elimMod2 X (δ • c.z) i)).sub12 j OnePoint.infty c) OnePoint.infty) ((p:ℝ≥0) • δ • c.z'))^2 := ResGeo.finsuppEqAdd j c (zOnePt6 X) OnePoint.infty
  have hη := h.valNonneg3
  have hS := valNN X.oneInfty3
  have hf := valNN (X.f 0)
  have hp:(0:ℝ) ≤ p := by positivity
  have star (i):radius X.oneInfty3^2-2*η*radius X.oneInfty3 ≤ radius (univInvFun2 (elimMod2 X (δ • c.z) i))^2 := by
    have h₁ := h.subLeMat8 i
    rw [← mat188] at h₁
    nlinarith [valNN (univInvFun2 (elimMod2 X (δ • c.z) i)), sq_nonneg (radius X.oneInfty3-radius (univInvFun2 (elimMod2 X (δ • c.z) i)))]
  have stars := Finset.sum_le_sum fun i (_:i ∈ Finset.univ) => star i
  have label:radius (δ • c.z)^2 ≤ (radius (X.f 0)+η)^2 := by
    refine pow_le_pow_left₀ (valNN _) ?_ 2
    unfold radius
    linarith [dist_triangle (δ • c.z) (X.f 0) 0, h.opTgt]
  have upper := pow_le_pow_left₀ (valNN _) h.logHtLeBd 2
  have bound := mul_le_mul_of_nonneg_left h.matBd34 (show 0 ≤ 2*((2*p+1)*η) by positivity)
  simp only [mat188 (elimOnePt2 X _ _), mat677, powInftyEq, oneEqAdd] at count stars
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at count
  rw [eval4]
  nlinarith [mul_le_mul_of_nonneg_left label hp]
end AtTopMes
end PerfectInfty
end APF.ResGeo
end
end

/- P.M92897 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
open BinFm
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N:FMS.{0} K} {a:Action (evGL p) M} {b:Action (evGL p) N}
open PHM PerfectInfty
variable [IsAlgClosed K] (hM:M.mass = 1) (X:PHM a)
include hM
omit [IsAlgClosed K] in
/-- 使Φ.H与X.top22相等 -/
theorem icoEqTop {ε:ℝ} (hε:0 < ε): ∃ j₀ real75, ∀ j ≥ j₀, ∀ ϱ ≥ real75, ∀ θ ∈ Set.Ico (0:ℝ) 1,
    ∃ Φ:ZSig X ε, Φ.H = X.top22 j θ ϱ ∧ (∀ Z, Φ.ElimInr2 0 Z) ∧ (∀ Y, Φ.inrE ε Y) ∧ Φ.DerMid 0 := by
  have hS := valNN X.oneInfty3
  obtain ⟨η, hMulLeNonnegRight4, hMulLeNonnegRight3, hη⟩ := ((toSmBd3 (E := fun η => 4*(p+1)*η*radius X.oneInfty3)
    (by fun_prop) (by simp) hε).and ((toSmBd3 (E := fun η =>
      (p+1)*(2*η*radius X.oneInfty3)+p*(2*η*radius (X.f 0)+η^2) +
        2*((2*p+1)*η)*((p+1)*radius X.oneInfty3+p*radius (X.f 0))+((2*p+1)*η)^2)
    (by fun_prop) (by simp) hε).and self_mem_nhdsWithin)).exists
  have hη:0 < η := hη
  have hMulEqMulNonneg_7:2*η*radius X.oneInfty3 ≤ ε := by nlinarith [mul_nonneg hη.le hS, Nat.cast_nonneg (α := ℝ) p]
  have cellA:Tendsto (fun j:ℕ => 2/(p:ℝ)^j) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out:p.Prime).one_lt)).const_div_atTop 2
  obtain ⟨j₀, hMulLeAdd⟩ := eventually_atTop.1 (cellA.eventually (eventually_le_nhds (half_pos hη)))
  obtain ⟨real75, hEventuallyAtTop⟩ :=
    eventually_atTop.1 ((L2F.tendstoGtDist2 (X.f 0)).eventually (eventually_le_nhds (half_pos hη)))
  refine ⟨j₀, real75, fun j hj ϱ hLamBd3 θ hθ => ?_⟩
  have valBd2 := suppTop hM X j hθ ϱ
  have le:dist (X.f 0) ((X.f 0).truncate ϱ)+2/p^j ≤ η := by linarith [hMulLeAdd j hj, hEventuallyAtTop ϱ hLamBd3]
  have h:AtTopMes X j (suppMonomial3 p X.antipodal j θ ϱ) η := ⟨valBd2.inv, valBd2.comapBdL, valBd2.opTgt.trans le, valBd2.valuationIff_2.trans le⟩
  refine ⟨{ H := arFm2 X j (suppMonomial3 p X.antipodal j θ ϱ)
            hToMap := fun g _ => h.appAEq g
            smulTopEq := fun _ v hr => mulZeroEq X j _ hr v
            tail := fun A => by rw [dist79]; linarith
            norm := by rw [matSumEq, sub_self, abs_zero]; exact hε.le
            mean := by rw [valEqZero307, abs_zero]; exact hε.le
            comapBd := fun i hi => (h.comapBd i hi).trans hMulEqMulNonneg_7
            hMatBd5 := h.powLeMul7.trans hMulEqMulNonneg_7
            finsuppEqAdd := h.finsuppEqAdd.trans (add_le_add le_rfl hMulLeNonnegRight3) }, rfl, fun Z hZImpl => ?_, fun Y hY => ?_,
    fun N φ hφ n n' hn hk => ?_⟩
  · simpa using h.aId hZImpl
  · refine (h.exHt hY).trans (add_le_add le_rfl (hMulLeNonnegRight4.trans ?_))
    exact le_mul_of_one_le_right hε.le (one_le_pow₀ (le_add_of_nonneg_right (valNN _)))
  · simpa using appCone5 X j θ ϱ φ (hφ Unit) hn hk
omit [IsAlgClosed K] hM in
/-- 把APF.RMA.box化为sub12 -/
theorem topEqSetoid (j θ ϱ):(APF.RMA.box (X.top22 j θ ϱ (e p 0)) ((((p:ℝ≥0)+1)/2) • X.V')) =
    (univInvFun2 X.ptFil).sub12 j (0:K) (suppMonomial3 p X.antipodal j θ ϱ) := by
  have keep := add261 j (0:K) X.zeroNeOneSub (fun s => (X.topSmul.setoid5 s).1)
    (suppMonomial5 (p := p) X.antipodal j θ ϱ (topBox_2 X)) (suppMonomial5 X.antipodal j θ ϱ (topBox X)) (1/2)
  simp only [(X.setoid2 _).1, mul_one_div] at keep
  rw [top22, repModEq, keep]
omit [IsAlgClosed K] hM in
/-- 逐点，把数乘化为sub12 -/
theorem sgEqSetoid (h:L2F.IsOpp (X.h 1) (X.f 1)) (j θ ϱ) :
    a.smul (sgZMod5 p 0 1) (APF.RMA.box (X.evalE3.top22 j θ ϱ (e p 0)) ((((p:ℝ≥0)+1)/2) • X.evalE3.V')) =
      (univInvFun2 X.ptFil).sub12 j (0:K) (suppMonomial3 p h j θ ϱ) := by
  obtain ⟨γ, h₁, h₂⟩ := onePtE14 (p := p) (neg_ne_zero.2 one_ne_zero)
  have topA := (cone5 (a.hom (sgZMod5 p 0 1)) (a.rank_hom_app _ Unit)).2 X.evalE3.antipodal
  have cells := appMonomial (p := p) X.evalE3.antipodal j θ ϱ _ _ topA
  have hf:a.smul (sgZMod5 p 0 1) (X.evalE3.f 0) = X.h 1 := by rw [evalId, PerfectInfty.equiv3, Equiv.swap_apply_left]
  have hh:a.smul (sgZMod5 p 0 1) (X.evalE3.h 0) = X.f 1 := by rw [evalId3L, PerfectInfty.equiv2, Equiv.swap_apply_left]
  rw [suppMonomialE3 (p := p) topA h hf hh] at cells
  have setoidMem:(fun s => FMS.mapF (a.hom (sgZMod5 p 0 1)) (a.rank_hom_app _ Unit) (X.evalE3.ptFil s)) = fun s => X.ptFil (γ • s) :=
    funext (evalEqSetoid2 X h₁ h₂)
  rw [topEqSetoid, Action.smul, appHz2 _ _ _ _ _ _ _ cells.1 cells.2, setoidMem, ← zEqOnePt (p := p), subAppGt,
    h₂, mul_zero]
omit [IsAlgClosed K] in
/-- 选取η满足Φ'.DerMid -/
theorem ZSig.pderivEqAeval {ε:ℝ} (hε:0 < ε): ∃ η > 0, ∀ (Φ:ZSig X η) (c:BinFm.TSmul M),
    (∀ g, a.smul (valEqOne7 p succInj g) c.z = c.z ∧ a.smul (valEqOne7 p succInj g) c.z' = c.z') →
    (∀ i ≤ 1, L2F.stepCan c.z c.z' (X.f i) ∧ L2F.stepCan c.z c.z' (X.h i)) →
    ∃ Φ':ZSig X ε, (∀ v, Φ'.H v = c.valPolyLe.mapF (Φ.H v)) ∧ ∀ δ, Φ.DerMid δ → Φ'.DerMid δ := by
  obtain ⟨η, hMulLeNonnegRight4, hMulLeNonnegRight3, hη⟩ := ((toSmBd3 (E := fun η => 3*η) (by fun_prop) (by simp) hε).and
    ((toSmBd3 (E := fun η => η+2*((p+1) * √(2*η))*((p+1)*(radius X.oneInfty3+η+radius (X.f 0))))
      (by fun_prop) (by simp) hε).and self_mem_nhdsWithin)).exists
  have hη:0 < η := hη
  have le:η ≤ ε := by linarith
  refine ⟨η, hη, fun Φ c inv comapBdL => ?_⟩
  have h:ComputableSized X c := ⟨inv, comapBdL⟩
  have tail (A:ℝ≥0):dist (c.valPolyLe.mapF Φ.H₀) ((c.valPolyLe.mapF Φ.H₀).truncate A) = dist Φ.H₀ (Φ.H₀.truncate A) := by
    rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, L2F.distEqMax, L2F.distEqMax, matAntisymmEq2]
  refine ⟨{ H := fun v => c.valPolyLe.mapF (Φ.H v)
            hToMap := fun g v hvAux => by rw [h.infPEq, Φ.hToMap g v hvAux]
            smulTopEq := fun r v hr => by rw [Φ.smulTopEq r v hr]
            tail := fun A => (tail A).trans_le ((Φ.tail A).trans (add_le_add le_rfl le))
            norm := by rw [matWithEq]; exact Φ.norm.trans le
            mean := by rw [matAntisymmEq]; exact Φ.mean.trans le
            comapBd := fun i hi => (h.comapBd Φ i hi).trans le
            hMatBd5 := (h.powLeMul7 Φ).trans hMulLeNonnegRight4
            finsuppEqAdd := (h.finsuppEqAdd Φ hM).trans (add_le_add le_rfl hMulLeNonnegRight3) }, fun _ => rfl,
    fun δ midNumbers N φ hφ n n' hn hk => ?_⟩
  exact (midNumbers N φ hφ n n' hn hk).trans (appHz3 c φ (hφ Unit) hn hk _)
end APF.ResGeo
end
end

/- P.M76218 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.PerfectPos
open RMA CAT0
open BinFm
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N:FMS.{0} K} {a:Action (evGL p) M} {b:Action (evGL p) N}
open PHM PerfectInfty PerfectInf
section IntermediateFieldAlgebraicClosure
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X G:PHM a}
/-- 构造ComapStep所需见证 -/
theorem topEqOrNe (X:PHM a):ComapStep (X.f 0) (X.h 0) (X.f 1) (X.h 1) :=
  ⟨X.antipodal, eqNeElim X 1, eqNeInr2 X 1, eqNeInr X 1⟩
/-- 构造X.IsBalancedAt所需见证 -/
theorem eqNeInl (h:Compatible G X) (i:ℕ):X.IsBalancedAt 0 (G.f i) ∧ X.IsBalancedAt 0 (G.h i) := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨h.impTopSmulEq (evMono 0) (by simp) (valNeZero3 i) (.inl (by simp [hi.symm])), h.inl21 X hi⟩
/-- 构造X.IsBalancedAt所需见证 -/
theorem topStep (h:Compatible G X):X.IsBalancedAt 0 G.V ∧ X.IsBalancedAt 0 G.V' :=
  ⟨X.antipodal.stepA h.1 h.2.2.1, X.antipodal.stepA h.2.1 h.2.2.2⟩
/-- 用和控制polyMvP2 -/
theorem addBd209 (G:PHM a) (y:M.F) :
    polyMvP2 (G.f 1) (G.h 1) y ≤ polyMvP2 (G.f 0) (G.h 0) y+polyMvP2 G.V G.V' y := by
  rw [topTopBoxEq, topTopBoxEq2, polyMvP2, polyMvP2, polyMvP2]
  linarith [matBd y (G.h 0) G.V, matBd y (G.f 0) G.V']
/-- 改写验证d.lmIff -/
theorem posEq {d:ZCom a b} {X':PHM b} (h:d.NullH X X') :
    d.lmIff X.V = X'.V ∧ d.lmIff X.V' = X'.V' := by
  have f (i):d.toLaxHom.mapF (X.f i) = X'.f i := (h.F (valNeZero3 i)).symm
  have g (i):d.toLaxHom.mapF (X.h i) = X'.h i := (h.H (evMono i)).symm
  constructor
  · rw [V, V, ZCom.lmIff, antisymmBdEq _ (by rw [f, f, X.pairFF0, X'.pairFF0]), f, f]
  · rw [V', V', ZCom.lmIff, antisymmBdEq _ (by rw [g, g, X.conePairing_H_H_eq_zero, X'.conePairing_H_H_eq_zero]), g, g]
end IntermediateFieldAlgebraicClosure
/-- 用oneLab推出L2F.stepCan -/
theorem setoidA12 (X:PHM a) (t:OnePoint K):L2F.stepCan X.V X.V' ((univInvFun2 X.ptFil).rHBd t) := by
  rw [oneMatEq, smId2]
  exact oneLab p _ _ t X.zeroNeOneSub (memModMem fun s => by
    rw [leftInvInj]; exact (X.topSmul.setoid5 s).1)
variable {X G:PHM a} {ε:ℝ} {Φ:ZSig X ε}
/-- 推出Φ.ElimInr2 η' Z -/
theorem subLeLeftLeNonnegRight {η η':ℝ} {Z:M.F} (h:Φ.ElimInr2 η Z) (le:η ≤ η'):Φ.ElimInr2 η' Z := fun hZImpl =>
  (sub_le_sub_left (mul_le_mul_of_nonneg_right le (valNN Z)) _).trans (h hZImpl)
/-- 点与超平面中有Φ.DerMid η' -/
theorem subLeLeftLeNonnegRight2 {η η':ℝ} (h:Φ.DerMid η) (le:η ≤ η'):Φ.DerMid η' := fun N φ hφ n n' hn hk =>
  (sub_le_sub_left (mul_le_mul_of_nonneg_right le (valNN n)) _).trans (h N φ hφ n n' hn hk)
/-- 用和控制半径 -/
theorem addBd189 (Φ:ZSig X ε):radius Φ.H₀ ≤ radius X.oneInfty3+ε := by linarith [(abs_le.1 Φ.norm).2]
/-- 比较radius在Φ.b和Φ.H₀处 -/
theorem distValLe (Φ:ZSig X ε):radius Φ.b ≤ radius Φ.H₀ := Φ.elimNeZero.leLeNonnegLe
/-- 用和控制半径 -/
theorem addBd205 (Φ:ZSig X ε):radius Φ.fromBlocksE ≤ radius X.oneInfty3+ε+(p+1)/2*radius (X.f 0) := by
  have h := distBd Φ.b ((((p:ℝ≥0)+1)/2) • X.h 0) 0 0
  rw [boxEqTop, ← radius, ← radius, ← radius, val3, X.antipodal.amEqSupp] at h
  push_cast at h
  rw [ZSig.fromBlocksE]
  linarith [distValLe Φ, addBd189 Φ]
section Pos
variable (hΦ: ∀ Z, Φ.ElimInr2 0 Z)
include hΦ
/-- 线性组合证polyMvP2非正 -/
theorem valNonpos23 {n n':M.F} (hn:L2F.IsOpp n n') (h:X.IsBalancedAt 0 n ∧ X.IsBalancedAt 0 n')
    (star: ∀ s, L2F.stepCan n n' (X.F (ptVec s))):polyMvP2 n n' Φ.H₀ ≤ 0 := by
  have sum: ∑ s, cPair (X.F (ptVec s)) n + ∑ s, cPair (X.F (ptVec s)) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => (hn.sEqStep _).1 (star s)
  rw [polyMvP2]
  linarith [hΦ n h.1, hΦ n' h.2]
/-- 分情形证polyMvP2非正 -/
theorem valNonpos4 (hc:Compatible X G):polyMvP2 (G.f 2) (G.h 2) Φ.H₀ ≤ 0 :=
  valNonpos23 hΦ (eqNeElim G 2) (eqNeInl hc.symm 2) fun s =>
    hc.impTopSmulEq (evMono 2) (by simp) (valNeZero5 s) (.inl (by cases s <;> simp [ptVec]))
/-- 推出polyMvP2 G.V G.V' Φ.H₀≤0 -/
theorem valNonpos12 (hc:Compatible X G):polyMvP2 G.V G.V' Φ.H₀ ≤ 0 :=
  valNonpos23 hΦ G.zeroNeOneSub (topStep hc.symm) fun s => (hc.setoid5 s).2.1
end Pos
/-- 改写验证G.IsBalancedAt -/
theorem sgZMod45 {Ψ:ZSig X.evalE3 ε} (hΨ: ∀ Z, Ψ.ElimInr2 0 Z) (hc:Compatible X G) :
    G.IsBalancedAt 0 (a.smul (sgZMod5 p 0 1) Ψ.fromBlocksE) := by
  have h := act3 a (sgZMod5 p 0 1) (Ψ.stepStep hc.evalE3 (valNonpos4 hΨ hc.evalE3) 0).2
  rw [evalId, evalId3L, PerfectInfty.equiv2, PerfectInfty.equiv3, zero_add, Equiv.swap_apply_right] at h
  exact h.symm
end APF.ResGeo.PerfectPos
end
end

/- P.M75547 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.PerfectPos
open RMA CAT0
open BinFm
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N:FMS.{0} K} {a:Action (evGL p) M} {b:Action (evGL p) N}
open PHM PerfectInfty PerfectInf
variable {ι:Type} (𝒢:ι → PHM a) {X:PHM a}
/-- 要求SATopIdem含H₀及fix -/
structure SATopIdem {η ε:ℝ} (Φ:ZSig X η) (Φ':ZSig X ε) (D:FMS.LaxHom M M):Prop where
  H₀:Φ'.H₀ = D.mapF Φ.H₀
  fix: ∀ x, (∀ i, (𝒢 i).IsBalancedAt 0 x) → D.mapF x = x
  midNumbers: ∀ δ, Φ.DerMid δ → Φ'.DerMid δ
variable {𝒢}
namespace SATopIdem
variable {η η' ε:ℝ} {Φ:ZSig X η} {Φ₁:ZSig X η'} {Φ':ZSig X ε} {D D':FMS.LaxHom M M}
/-- 构造SATopIdem所需见证 -/
theorem reflA (Φ:ZSig X η):SATopIdem 𝒢 Φ Φ (ZApp.reflA a).valPolyLe.toLaxHom := ⟨rfl, fun _ _ => rfl, fun _ h => h⟩
/-- 改写传递SATopIdem条件 -/
theorem trans (h:SATopIdem 𝒢 Φ Φ₁ D) (h':SATopIdem 𝒢 Φ₁ Φ' D'):SATopIdem 𝒢 Φ Φ' (D'.comp D) where
  H₀ := by rw [h'.H₀, h.H₀, FMS.LaxHom.subAppEq]
  fix x hx := by rw [FMS.LaxHom.subAppEq, h.fix x hx, h'.fix x hx]
  midNumbers δ hδ := h'.midNumbers δ (h.midNumbers δ hδ)
variable (h:SATopIdem 𝒢 Φ Φ' D)
include h
/-- 推出cPair y x≤cPair (D.mapF y) x -/
theorem matNonpos {x:M.F} (hx: ∀ i, (𝒢 i).IsBalancedAt 0 x) (y:M.F):cPair y x ≤ cPair (D.mapF y) x := by
  simpa only [h.fix x hx] using matBd10 D y x
/-- 比较polyMvP2第3参数的影响 -/
theorem distLeMul8 {x x':M.F} (hx: ∀ i, (𝒢 i).IsBalancedAt 0 x ∧ (𝒢 i).IsBalancedAt 0 x') :
    polyMvP2 x x' Φ'.H₀ ≤ polyMvP2 x x' Φ.H₀ := by
  rw [polyMvP2, polyMvP2, h.H₀]
  linarith [h.matNonpos (fun i => (hx i).1) Φ.H₀, h.matNonpos (fun i => (hx i).2) Φ.H₀]
/-- 改写得Φ'.sig=D.mapF Φ.sig -/
theorem sig (hc: ∀ i, Compatible X (𝒢 i)) (hV:polyMvP2 X.V X.V' Φ.H₀ ≤ 0):Φ'.sig = D.mapF Φ.sig := by
  have V := h.fix X.V fun i => (topStep (hc i)).1
  have V' := h.fix X.V' fun i => (topStep (hc i)).2
  have comapBd := mat36 D (by rw [V, V']; exact X.zeroNeOneSub) (X.zeroNeOneSub.comapHA (neg_nonpos.1 hV))
  rw [ZSig.sig, ZSig.sig, antisymmBdEq D (by rw [matEq, matE2, matE2, comapBd.2.2]), matEq, V',
    h.H₀]
end SATopIdem
variable [IsAlgClosed K] (hM:M.mass = 1) (hc: ∀ i, Compatible X (𝒢 i))
include hM hc
omit [IsAlgClosed K] in
/-- 选取η控制polyMvP2 -/
theorem exCutSmall (i:ι) {ε δ:ℝ} (hε:0 < ε) (hδ:0 < δ): ∃ η > 0, ∀ Φ:ZSig X η,
    ∃ (Φ':ZSig X ε) (D:FMS.LaxHom M M), SATopIdem 𝒢 Φ Φ' D ∧ polyMvP2 ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  obtain ⟨η, hη, cut⟩ := ZSig.pderivEqAeval hM X hε
  obtain ⟨κ, small, hκ⟩ := ((toSmBd3 (E := fun κ => 2*κ*(radius X.oneInfty3+ε)) (by fun_prop) (by simp)
    hδ).and self_mem_nhdsWithin).exists
  have hκ:0 < κ := hκ
  have cellA:Tendsto (fun j:ℕ => 2/(p:ℝ)^j) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out:p.Prime).one_lt)).const_div_atTop 2
  obtain ⟨j, hj⟩ := (cellA.eventually (eventually_le_nhds (half_pos hκ))).exists
  obtain ⟨ϱ, hLamBd3⟩ := ((L2F.tendstoGtDist2 ((𝒢 i).f 0)).eventually (eventually_le_nhds (half_pos hκ))).exists
  have valBd2 := suppTop hM (𝒢 i) j (θ := 0) ⟨le_rfl, zero_lt_one⟩ ϱ
  set c := suppMonomial3 p (𝒢 i).antipodal j 0 ϱ
  refine ⟨η, hη, fun Φ => ?_⟩
  obtain ⟨Φ', hH, midNumbers⟩ := cut Φ c valBd2.inv fun n _ =>
    ⟨valBd2.comapBdL _ (eqNeInl (hc i) n).1, valBd2.comapBdL _ (eqNeInl (hc i) n).2⟩
  refine ⟨Φ', c.valPolyLe, ⟨hH _, fun x hx => yE11 c (valBd2.comapBdL x (hx i)), midNumbers⟩, ?_⟩
  have comapBd:L2F.stepCan c.z c.z' Φ'.H₀ := by
    rw [ZSig.H₀, hH]
    exact fun _ => c.topIntSub _
  refine (valBd2.distLeMul8 comapBd).trans (le_trans ?_ small)
  gcongr
  · exact valNN _
  · linarith
  · exact addBd189 Φ'
omit [IsAlgClosed K] in
/-- 选取η控制polyMvP2 -/
theorem exSubalgEndSubmSys (h: ∀ i k, Compatible (𝒢 i) (𝒢 k)) {δ:ℝ} (hδ:0 < δ) (s:Finset ι) {ε:ℝ} (hε:0 < ε) :
    ∃ η > 0, ∀ Φ:ZSig X η, ∃ (Φ':ZSig X ε) (D:FMS.LaxHom M M), SATopIdem 𝒢 Φ Φ' D ∧
      ∀ i ∈ s, polyMvP2 ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  induction s using Finset.cons_induction generalizing ε with
  | empty => exact ⟨ε, hε, fun Φ => ⟨Φ, _, .reflA Φ, by simp⟩⟩
  | cons i s _ ih =>
    obtain ⟨η₁, hη₁, last⟩ := exCutSmall hM hc i hε hδ
    obtain ⟨η, hη, first⟩ := ih hη₁
    refine ⟨η, hη, fun Φ => ?_⟩
    obtain ⟨Φ₁, D, cut, small⟩ := first Φ
    obtain ⟨Φ', D', hFilterIff, qNeAeval⟩ := last Φ₁
    refine ⟨Φ', _, cut.trans hFilterIff, (Finset.forall_mem_cons _ _).2 ⟨qNeAeval, fun k hk => ?_⟩⟩
    exact (hFilterIff.distLeMul8 fun m => eqNeInl (h k m) 0).trans (small k hk)
end APF.ResGeo.PerfectPos
end
end

/- P.M45001 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N:FMS.{0} K} {a:Action (evGL p) M} {b:Action (evGL p) N}
open PHM PerfectInfty PerfectInf PerfectPos
variable [IsAlgClosed K]
omit [IsAlgClosed K] in
/-- 选取Φ满足Φ.DerMid -/
theorem matBd54 (hM:M.mass = 1) {ι:Type} [Fintype ι] (𝒢:ι → PHM a)
    (h: ∀ i k, Compatible (𝒢 i) (𝒢 k)) (i₀:ι) {ε:ℝ} (hε:0 < ε) :
    ∃ (Φ:ZSig (𝒢 i₀) ε) (Ψ:ZSig (𝒢 i₀).evalE3 ε), Φ.DerMid ε ∧ (∀ i, Φ.AtTopH3 (𝒢 i) ε) ∧
      cPair Ψ.sig Ψ.fromBlocksE-ε ≤ cPair Φ.sig (a.smul (sgZMod5 p 0 1) Ψ.fromBlocksE) := by
  set X := 𝒢 i₀
  have hc: ∀ i, Compatible X (𝒢 i) := h i₀
  obtain ⟨η, hη, rkBd7⟩ := exSubalgEndSubmSys hM hc h hε Finset.univ hε
  obtain ⟨j₁, hFibre, fibre⟩ := icoEqTop hM X hη
  obtain ⟨j₂, hSrMem4, hEval82⟩ := icoEqTop hM X.evalE3 hε
  set B := radius X.evalE3.oneInfty3+ε+(p+1)/2*radius (X.evalE3.f 0)
  have hB:0 < B := add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (valNN _) hε)
    (mul_nonneg (by positivity) (valNN _))
  obtain ⟨ϱ, hLamBd3, j, hj, j', hj', θ', hIcoMem, opTgt⟩ := icoGe2 (p := p) hM (onePt7 p K) (onePt6 p X.ptFil) (topEqOrNe X)
    (eqNeElim X 1).symm (memModMem fun s => by rw [leftInvInj]; exact (X.topSmul.setoid5 s).1)
    (div_pos hε hB) (max j₁ j₂) (max hFibre hSrMem4)
  obtain ⟨Φ₀, H₀, pos, -, midNumbers⟩ := fibre j' (le_of_max_le_left hj') ϱ (le_of_max_le_left hLamBd3) 0 ⟨le_rfl, one_pos⟩
  obtain ⟨Ψ, hPosLeOfMaxLeRight, pos', -, -⟩ := hEval82 j (le_of_max_le_right hj) ϱ (le_of_max_le_right hLamBd3) θ' hIcoMem
  rw [← oneMatEq, ← topEqSetoid, ← sgEqSetoid, ← H₀, ← hPosLeOfMaxLeRight, ← ZSig.sig, ← ZSig.sig] at opTgt
  obtain ⟨Φ, D, cut, small⟩ := rkBd7 Φ₀
  refine ⟨Φ, Ψ, subLeLeftLeNonnegRight2 (cut.midNumbers 0 midNumbers) hε.le, fun i n hn => ?_, ?_⟩
  · have V := (cut.distLeMul8 fun k => topStep (h i k)).trans (valNonpos12 pos (hc i))
    have two := (cut.distLeMul8 fun k => eqNeInl (h i k) 2).trans (valNonpos4 pos (hc i))
    have zero := small i (Finset.mem_univ i)
    interval_cases n
    · exact zero
    · linarith [addBd209 (𝒢 i) Φ.H₀]
    · exact two.trans hε.le
  · set u := a.smul (sgZMod5 p 0 1) Ψ.fromBlocksE
    have comapBd: ∀ i, (𝒢 i).IsBalancedAt 0 u := fun i => sgZMod45 pos' (hc i)
    have subCard := hxTopLe _ (suppMonomial5 (p := p) X.antipodal j' 0 ϱ (comapBd i₀)) (a.smul (sgZMod5 p 0 1) Ψ.sig)
    have evalBd := matLeDist u ((suppMonomial3 p X.antipodal j' 0 ϱ).valPolyLe.mapF (a.smul (sgZMod5 p 0 1) Ψ.sig)) Φ₀.sig
    have err:radius u*dist ((suppMonomial3 p X.antipodal j' 0 ϱ).valPolyLe.mapF (a.smul (sgZMod5 p 0 1) Ψ.sig)) Φ₀.sig ≤ ε := by
      rw [dist_comm, coneActEq2]
      exact (mul_le_mul (addBd205 Ψ) opTgt dist_nonneg hB.le).trans_eq (mul_div_cancel₀ ε hB.ne')
    rw [matE u, matE u] at evalBd
    rw [cut.sig hc (valNonpos12 pos X.topSmul), ← mat104 a (sgZMod5 p 0 1)]
    linarith [cut.matNonpos comapBd Φ₀.sig]
omit [IsAlgClosed K] in
/-- 选取Φ满足Φ.ElimInr2 -/
theorem elimInrLeMat (hM:M.mass = 1) (d:ZCom a b) {X:PHM a} {X':PHM b} (hX:d.NullH X X')
    (z:N.F) (hz:L2F.stepCan X'.V X'.V' z) {ε:ℝ} (hε:0 < ε) :
    ∃ (Φ:ZSig X ε) (Ψ:ZSig X.evalE3 ε), (∀ Z, Φ.ElimInr2 ε Z) ∧ (∀ Y, Φ.inrE ε Y) ∧ (∀ Z, Ψ.ElimInr2 ε Z) ∧
      (∀ Y, Ψ.inrE ε Y) ∧ cPair (d.lmIff (a.smul (sgZMod5 p 0 1) Ψ.sig)) z-ε ≤ cPair (d.lmIff Φ.sig) z := by
  obtain ⟨hV, hV'⟩ := posEq hX
  obtain ⟨real75, equivFin7⟩ := icoGe hM (topEqOrNe X) (eqNeElim X 1).symm (univInvFun2 X.ptFil) (setoidA12 X) (0:K)
    d.toLaxHom (by change L2F.IsOpp (d.lmIff X.V) (d.lmIff X.V'); rw [hV,hV']; exact X'.zeroNeOneSub) z (by change L2F.stepCan (d.lmIff X.V) (d.lmIff X.V') z; rw [hV,hV']; exact hz) hε
  obtain ⟨j₁, hFibre, fibre⟩ := icoEqTop hM X hε
  obtain ⟨j₂, hSrMem4, hEval82⟩ := icoEqTop hM X.evalE3 hε
  obtain ⟨θ, hθ, θ', hIcoMem, le⟩ := equivFin7 (max real75 (max hFibre hSrMem4)) (le_max_left _ _) (max j₁ j₂)
  obtain ⟨Φ, hPosVar, pos, var, -⟩ := fibre _ (le_max_left j₁ j₂) _ (le_max_of_le_right (le_max_left hFibre hSrMem4)) θ hθ
  obtain ⟨Ψ, hPosLeOfMaxLeRight, pos', var', -⟩ := hEval82 _ (le_max_right j₁ j₂) _ (le_max_of_le_right (le_max_right hFibre hSrMem4)) θ' hIcoMem
  rw [← topEqSetoid, ← sgEqSetoid, ← hPosVar, ← hPosLeOfMaxLeRight] at le
  exact ⟨Φ, Ψ, fun Z => subLeLeftLeNonnegRight (pos Z) hε.le, var, fun Z => subLeLeftLeNonnegRight (pos' Z) hε.le, var', le⟩
end APF.ResGeo
end
end

/- P.M94964 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open PHM
/-- 用radius σ^2控制和 -/
private theorem powLeNorm {X:Type*} [MetricSpace X] [RMA X] [CAT0 X] {σ u w:X}
    (hu:radius u^2 ≤ cPair σ u) (hw:radius w^2 ≤ cPair σ w) (h:cPair u w ≤ 0):radius u^2+radius w^2 ≤ radius σ^2 := by
  have h₁ := matBd σ u w
  have h₂ := (le_abs_self _).trans (matLeMul σ (APF.RMA.box u w))
  have h₃ := powEqMat u w
  nlinarith [sq_nonneg (radius σ-radius (APF.RMA.box u w))]
open IsoRing in
/-- 选取O₂控制幂 -/
theorem powBd565 {valuationSubringRatFunc_4 O₁:FamInter K (evGL p)} (j:ZApp valuationSubringRatFunc_4.a O₁.a) (hc:SublatticeIsCompl valuationSubringRatFunc_4.a) {ι:Type} [Fintype ι]
    (𝒢:ι → PHM valuationSubringRatFunc_4.a) (h: ∀ i k, Compatible (𝒢 i) (𝒢 k)) (i₀:ι) :
    ∃ (O₂:FamInter K (evGL p)) (i:ZApp O₁.a O₂.a) (Φ:ZSig (((𝒢 i₀).topNull j).topNull i) 0),
      (∀ k, Φ.AtTopH3 (((𝒢 k).topNull j).topNull i) 0) ∧
      radius Φ.fromBlocksE^2 ≤ (((𝒢 i₀).topNull j).topNull i).S^2/2 := by
  let ε:ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have hε:Tendsto ε (hyperfilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Nat.hyperfilter_le_atTop)
  choose Φ Ψ midNumbers comapBd cut using fun n => matBd54 valuationSubringRatFunc_4.one 𝒢 h i₀ (ε := ε n) Nat.one_div_pos_of_nat
  have indep := fun n => ZSig.matLeMul5 valuationSubringRatFunc_4.one hc (Φ n) (midNumbers n) (Ψ n)
  obtain ⟨T, ⟨E⟩⟩ := exDiagAct (hyperfilter ℕ) O₁.dAt
  have one: ∀ _:ℕ, O₁.M.mass = 1 := fun _ => O₁.one
  obtain ⟨Φ', ⟨artinLSeries_15, hbl⟩, ⟨hArtinLSeries_8, hsigAux⟩, hK, -⟩ := ZSig.exLimSig E hε fun n => (Φ n).map valuationSubringRatFunc_4.one j
  obtain ⟨toAffinePoint_50, ⟨hSrc_11, hbq⟩, ⟨hSrc_8, hSrc_4⟩, -⟩ :=
    ZSig.exLimSig (E.rkBd (rankLeMinpoly p)) hε fun n => (Ψ n).map valuationSubringRatFunc_4.one (j.rkBd (rankLeMinpoly p))
  refine ⟨T.src, E.i, Φ', fun k => hK _ fun n => (Φ n).valInr valuationSubringRatFunc_4.one j (comapBd n k), ?_⟩
  simp only [ZSig.sigEqSigEq, ZSig.sigE, ZApp.rkBd6] at artinLSeries_15 hbl hArtinLSeries_8 hsigAux hSrc_11 hbq hSrc_8 hSrc_4
  replace hbq:toAffinePoint_50.fromBlocksE = E.U.lim fun n => j.lmIff (Ψ n).fromBlocksE := hbq
  replace hSrc_4:toAffinePoint_50.sig = E.U.lim fun n => j.lmIff (Ψ n).sig := hSrc_4
  obtain ⟨w, hw⟩: ∃ w, w = T.src.a.smul (sgZMod5 p 0 1) toAffinePoint_50.fromBlocksE := ⟨_, rfl⟩
  have hWEqLim:w = E.U.lim fun n => j.lmIff (valuationSubringRatFunc_4.a.smul (sgZMod5 p 0 1) (Ψ n).fromBlocksE) := by
    simp only [hw, hbq, E.srcEqLim _ hSrc_11, j.zModEq]
  have domDeg:valPrimes (hyperfilter ℕ) (N := fun _ => O₁.M) fun n => j.lmIff (valuationSubringRatFunc_4.a.smul (sgZMod5 p 0 1) (Ψ n).fromBlocksE) :=
    hSrc_11.valToNNRealCoe fun n => by rw [j.zModEq]; exact FMS.cone3 _ _ _
  have minAnalyticAt:radius w = radius toAffinePoint_50.fromBlocksE := hw ▸ PerfectInf.coneActEq2 _ _ _
  have suppE:cPair Φ'.fromBlocksE w ≤ 0 := by
    have lim := hε.mul (E.U.tendstoGtLam one hSrc_11)
    rw [zero_mul] at lim
    rw [hbl, hWEqLim]
    refine le_of_tendsto_of_tendsto' (E.U.tendstoGtLim one artinLSeries_15 domDeg) lim fun n => ?_
    simpa only [mat146, coneEqEq2] using indep n
  have col:radius w^2 ≤ cPair Φ'.sig w := by
    have lim := (E.U.tendstoGtLim one hSrc_8 hSrc_11).sub hε
    have lim' := E.U.tendstoGtLim one hArtinLSeries_8 domDeg
    rw [sub_zero, ← hSrc_4, ← hbq, toAffinePoint_50.matEqPow9, ← minAnalyticAt] at lim
    rw [← hsigAux, ← hWEqLim] at lim'
    refine le_of_tendsto_of_tendsto' lim lim' fun n => ?_
    simpa only [mat146] using cut n
  have sum := powLeNorm Φ'.matEqPow9.ge col suppE
  have low := toAffinePoint_50.powBd176 T.src.one
  rw [starConeEq O₁.one, starConeEq valuationSubringRatFunc_4.one, evalId16L valuationSubringRatFunc_4.one] at low
  rw [Φ'.sigEqPow T.src.one, minAnalyticAt] at sum
  rw [starConeEq O₁.one, starConeEq valuationSubringRatFunc_4.one] at sum ⊢
  linarith
/-- 选取O满足d.NullH -/
theorem algEqIsUnit (O:FamInter K (evGL p)) {ι:Type} [Fintype ι] (𝒢:ι → PHM O.a) (h: ∀ i k, Compatible (𝒢 i) (𝒢 k))
    (i₀:ι): ∃ (O':FamInter K (evGL p)) (d:ZCom O.a O'.a) (𝒢':ι → PHM O'.a) (P:PHM O'.a),
      (∀ i, d.NullH (𝒢 i) (𝒢' i)) ∧ (∀ i, Compatible (𝒢' i) P) ∧ ExpSym (𝒢' i₀) P := by
  obtain ⟨T, ⟨σ⟩⟩ := logBd8 succInj O.dAt
  obtain ⟨O₁, valuationSubringRatFunc_4, d₁, j, germ17, hc, h₁⟩ := exNull5 T.src (fun i => (𝒢 i).topNull σ.E.i)
    fun i k => (iffMat _).2 (h i k)
  have h₀: ∀ i k, Compatible (germ17 i) (germ17 k) := fun i k =>
    (iffMat j).1 ((h₁ i).topBoxH (h₁ k) ((iffMat _).2 (h i k))).1
  obtain ⟨O₂, i₂, Φ, hK, hb⟩ := powBd565 j hc germ17 h₀ i₀
  obtain ⟨hHbRkBd, c, b', hgr, hb'⟩ := exZFix (O₂.rkBd (valEqOne7 p succInj)) Φ.b Φ.filterIsClEq
  obtain ⟨Q, -, hfarAux, hstar, hdist, hG⟩ := Φ.appBd O₂.one hb c hgr hb'
  obtain ⟨sa273, rat4, P, hP, hG'⟩ := Q.exNull3 hHbRkBd hfarAux
  choose G₃ hOneBd47 hQ using fun k => hG _ (hK k)
  choose computable173 hcompHG hcomp using fun k => hG' _ (hQ k)
  have evalIff3: ∀ k, (σ.E'.i.valPolyLe.trans ((d₁.rkBd _).trans ((i₂.valPolyLe.rkBd _).trans (c.trans rat4)))).NullH
      (𝒢 k) (computable173 k) := fun k =>
    ((null7 σ.E'.i (𝒢 k)).congr ⟨rfl, rfl⟩ (σ.comapMap2 (𝒢 k))).trans
      (((h₁ k).rkBd succInj).trans (((null7 i₂ _).rkBd succInj).trans ((hOneBd47 k).trans (hcompHG k))))
  refine ⟨sa273, _, computable173, P, evalIff3, hcomp, leLeSq sa273.one (hcomp i₀)
    (x := (((germ17 i₀).topNull j).topNull i₂).S^2) ?_ ?_ ?_⟩
  · have h₂ := matSetoidLe (O₂.rkBd (valEqOne7 p succInj)).one ((hOneBd47 i₀).trans (hcompHG i₀))
    rw [rkBd9 O₂.one] at h₂
    exact pow_le_pow_left₀ dist_nonneg h₂ 2
  · have h₂ := matBd16 hHbRkBd.one rat4.toLaxHom fun s => Q.F (ptVec s)
    have h₃:P.eval4 = mat54 (fun s => rat4.toLaxHom.mapF (Q.F (ptVec s)))^2 := by
      simp only [eval4, oneInfty3, mat54, fun s => hP _ (valNeZero5 s)]; rfl
    have h₄:radius (P.f 0) = radius (Q.F (e p 0)) := by
      rw [f, hP _ (valNeZero3 0)]; exact matWithEq _ _
    rw [h₃, h₄]
    exact hstar.trans (pow_le_pow_left₀ dist_nonneg h₂ 2)
  · rw [← hdist, f, hP _ (valNeZero3 0), (hcompHG i₀).1, (hOneBd47 i₀).1, coeff10]
    refine pow_le_pow_left₀ dist_nonneg ?_ 2
    have h₂ := (lipschitzWith3 rat4.toLaxHom).dist_le_mul (Q.F (e p 0))
      ((((p:ℝ≥0)+1)/2) • c.lmIff ((((germ17 i₀).topNull j).topNull i₂).f 1))
    rw [matEq] at h₂
    simpa [ZCom.lmIff] using h₂
end APF.ResGeo
end
end

/- P.M33747 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.CompatRing2
open RMA CAT0 PHM
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime]
section Images
variable {M N:FMS.{0} K} {a:Action (evGL p) M} {b:Action (evGL p) N}
/-- 推出IsBoxSum X' Y' Z' -/
theorem box6 {d:ZCom a b} {X Y Z:PHM a} {X' Y' Z':PHM b} (h:IsBoxSum X Y Z)
    (hX:d.NullH X X') (hY:d.NullH Y Y') (hZImpl:d.NullH Z Z'):IsBoxSum X' Y' Z' := by
  have hc := (hX.topBoxH hY h.1).1
  have hb := hX.mprA hY h (boxCondBox hc)
  exact ⟨hc, hZImpl.1.trans hb.1.symm, hZImpl.2.trans hb.2.symm⟩
/-- 改写得d.DifferentiableIcc X -/
theorem matIdTop (d:ZCom a b) (X:PHM a) (h:cPair (d.lmIff (X.f 0)) (d.lmIff (X.h 0)) = -radius (X.f 0)^2) :
    d.DifferentiableIcc X := by
  refine valEqZero68 ?_ ?_
  · rw [ZCom.lmIff, ZCom.lmIff, matWithEq, matWithEq, (mat21 X.antipodal).1]
  · rw [h, ZCom.lmIff, matWithEq]
end Images
/-- 规定SMSInrDepth的归纳类型 -/
inductive SMSInrDepth:Type
  | comb (i j:ℕ) (s t:ℚ≥0)
  | adj (i:ℕ)
  deriving Countable
/-- 赋予SMSInrDepth非空性 -/
instance:Nonempty SMSInrDepth := ⟨.adj 0⟩
/-- 选取τ使τ n=t -/
theorem tE10: ∃ τ:ℕ → SMSInrDepth, ∀ t m, ∃ n ≥ m, τ n = t := by
  obtain ⟨f, hf⟩ := exists_surjective_nat SMSInrDepth
  refine ⟨fun n => f n.unpair.1, fun t m => ?_⟩
  obtain ⟨k, rfl⟩ := hf t
  exact ⟨k.pair m, Nat.right_le_pair k m, by simp only [Nat.unpair_pair]⟩
/-- mvP2含O及G -/
structure mvP2 (K:Type) [Field K] (p:ℕ) [Fact p.Prime] (n:ℕ):Type 1 where
  O:FamInter K (evGL p)
  G:ℕ → PHM O.a
  compat: ∀ i ≤ n, ∀ j ≤ n, Compatible (G i) (G j)
section Snoc
variable {M:FMS.{0} K} {a:Action (evGL p) M} {G:ℕ → PHM a} {n:ℕ} {W:PHM a}
/-- 给出点与超平面条件 -/
def iteEqLeftEqRight (G:ℕ → PHM a) (n:ℕ) (W:PHM a) (i:ℕ):PHM a := if i ≤ n then G i else W
/-- 推出iteEqLeftEqRight G n W i=G i -/
theorem iteEqLeftEqRightEq4 {i:ℕ} (h:i ≤ n):iteEqLeftEqRight G n W i = G i := ite_eq_left h
/-- 推出iteEqLeftEqRight G n W (n+1)=W -/
theorem addEqW2:iteEqLeftEqRight G n W (n+1) = W := ite_eq_right n.not_succ_le_self
/-- 分类传递Compatible条件 -/
theorem unfoldExacts4 (h: ∀ i ≤ n, ∀ j ≤ n, Compatible (G i) (G j)) (hW: ∀ i ≤ n, Compatible (G i) W) (i j:ℕ) :
    Compatible (iteEqLeftEqRight G n W i) (iteEqLeftEqRight G n W j) := by
  unfold iteEqLeftEqRight
  split_ifs with hi hj hj
  exacts [h i hi j hj, hW i hi, (hW j hj).symm, W.topSmul]
end Snoc
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
/-- 逐分支定义combBox -/
def combBox {M:FMS.{0} K} {a:Action (evGL p) M} (G:ℕ → PHM a) (n:ℕ):SMSInrDepth → Prop
  | .comb i j s t => i ≤ n → j ≤ n → IsBoxSum ((s:ℝ≥0) • G i) ((t:ℝ≥0) • G j) (G (n+1))
  | .adj i => i ≤ n → ExpSym (G i) (G (n+1))
/-- 选取T满足d.NullH -/
private theorem nullCondBd {n:ℕ} (S:mvP2 K p n) (W:PHM S.O.a) (hW: ∀ i ≤ n, Compatible (S.G i) W) (t:SMSInrDepth)
    (h:combBox (iteEqLeftEqRight S.G n W) n t) :
    ∃ (T:mvP2 K p (n+1)) (d:ZCom S.O.a T.O.a), (∀ i ≤ n, d.NullH (S.G i) (T.G i)) ∧ combBox T.G n t :=
  ⟨⟨S.O, iteEqLeftEqRight S.G n W, fun i _ j _ => unfoldExacts4 S.compat hW i j⟩, (ZApp.reflA _).valPolyLe,
    fun i hi => by simp only [iteEqLeftEqRightEq4 hi]; exact ⟨rfl, rfl⟩, h⟩
variable [IsAlgClosed K]
/-- 选取T满足d.NullH -/
theorem mvP2.polyE2 {n:ℕ} (S:mvP2 K p n) (t:SMSInrDepth) :
    ∃ (T:mvP2 K p (n+1)) (d:ZCom S.O.a T.O.a), (∀ i ≤ n, d.NullH (S.G i) (T.G i)) ∧ combBox T.G n t := by
  have idle: ∀ i ≤ n, Compatible (S.G i) (S.G 0) := fun i hi => S.compat i hi 0 n.zero_le
  cases t with
  | comb i j s t =>
    by_cases h:i ≤ n ∧ j ≤ n
    · have hs := boxCondBox ((S.compat i h.1 j h.2).smul s t)
      have left: ∀ (c:ℝ≥0), ∀ k ≤ n, ∀ l ≤ n, Compatible (c • S.G k) (S.G l) := fun c k hk l hl => by
        simpa only [PHM.xId5] using (S.compat k hk l hl).smul c 1
      refine nullCondBd S _ (fun k hk => (hs.topBoxH (left _ i h.1 k hk) (left _ j h.2 k hk)).symm) _ fun hi hj => ?_
      rwa [iteEqLeftEqRightEq4 hi, iteEqLeftEqRightEq4 hj, addEqW2]
    · exact nullCondBd S _ idle _ fun hi hj => absurd ⟨hi, hj⟩ h
  | adj i =>
    by_cases h:i ≤ n
    · obtain ⟨O', d, G', P, evalIff3, hP, hMem_6⟩ := algEqIsUnit S.O (fun k:Set.Iic n => S.G k)
        (fun k l => S.compat k k.2 l l.2) ⟨i, h⟩
      obtain ⟨G, hG⟩: ∃ G:ℕ → PHM O'.a, ∀ k:Set.Iic n, G' k = G k :=
        ⟨fun k => if hk:k ≤ n then G' ⟨k, hk⟩ else P, fun k => by simp [show k.1 ≤ n from k.2]⟩
      simp only [hG] at evalIff3 hP hMem_6
      have hc: ∀ k ≤ n, ∀ l ≤ n, Compatible (G k) (G l) := fun k hk l hl =>
        ((evalIff3 ⟨k, hk⟩).topBoxH (evalIff3 ⟨l, hl⟩) (S.compat k hk l hl)).1
      refine ⟨⟨O', iteEqLeftEqRight G n P, fun k _ l _ => unfoldExacts4 hc (fun k hk => hP ⟨k, hk⟩) k l⟩, d, fun k hk => ?_,
        fun _ => ?_⟩
      · simp only [iteEqLeftEqRightEq4 hk]
        exact evalIff3 ⟨k, hk⟩
      · change ExpSym (iteEqLeftEqRight G n P i) (iteEqLeftEqRight G n P (n+1))
        rwa [iteEqLeftEqRightEq4 h, addEqW2]
    · exact nullCondBd S _ idle _ fun hi => absurd hi h
end APF.ResGeo.CompatRing2
end
end

/- P.M98224 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.CompatRing2
open RMA CAT0 PHM
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime]
/-- 在点与超平面中选取Ω -/
theorem valuedLeMul (S: ∀ n, mvP2 K p n) (d: ∀ n, ZCom (S n).O.a (S (n+1)).O.a)
    (evalIff3: ∀ n, ∀ i ≤ n, (d n).NullH ((S n).G i) ((S (n+1)).G i)) :
    ∃ (Ω:FamInter K (evGL p)) (l: ∀ n, ZCom (S n).O.a Ω.a) (Y:ℕ → PHM Ω.a),
      ∀ n, ∀ i ≤ n, (l n).NullH ((S n).G i) (Y i) := by
  obtain ⟨Ω, l, comm, hip⟩ := evalEqTotalDeg (fun n => (S n).O) d
  have norm: ∀ i, ∀ n ≥ i, radius (((S n).G i).f 0) = radius (((S i).G i).f 0) := fun i n hn => by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [(evalIff3 n i hn).1, ZCom.lmIff, matWithEq, ih]
  have comapBdL: ∀ i, (l i).DifferentiableIcc ((S i).G i) := fun i =>
    matIdTop _ _ <| hip i (fun n => ((S n).G i).f 0) (fun n => ((S n).G i).h 0) _ fun n hn =>
      ⟨(evalIff3 n i hn).1, (evalIff3 n i hn).2, by rw [← norm i n hn]; exact (mat21 ((S n).G i).antipodal).2.1⟩
  refine ⟨Ω, l, fun i => ((S i).G i).map (l i) (comapBdL i), fun n i hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact null6 _ _
  | succ n hn ih => exact ⟨by rw [ih.1, (evalIff3 n i hn).1, comm], by rw [ih.2, (evalIff3 n i hn).2, comm]⟩
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
omit [IsAlgClosed K] in
/-- 分情形得combBox Y n t -/
theorem combBox.nullH {n:ℕ} {S:mvP2 K p (n+1)} {t:SMSInrDepth} (h:combBox S.G n t) {Ω:FamInter K (evGL p)}
    {l:ZCom S.O.a Ω.a} {Y:ℕ → PHM Ω.a} (hl: ∀ i ≤ n+1, l.NullH (S.G i) (Y i)):combBox Y n t := by
  cases t with
  | comb i j s t =>
    exact fun hi hj => box6 (h hi hj) ((hl i (Nat.le_succ_of_le hi)).smul _)
      ((hl j (Nat.le_succ_of_le hj)).smul _) (hl _ le_rfl)
  | adj i => exact fun hi => (h hi).nullH S.O.one (hl i (Nat.le_succ_of_le hi)) (hl _ le_rfl)
/-- 选取Ω满足d.NullH -/
theorem exSgNull (O:FamInter K (evGL p)) (X:PHM O.a) (τ:ℕ → SMSInrDepth) :
    ∃ (Ω:FamInter K (evGL p)) (d:ZCom O.a Ω.a) (Y:ℕ → PHM Ω.a), d.NullH X (Y 0) ∧
      (∀ i j, Compatible (Y i) (Y j)) ∧ ∀ n, combBox Y n (τ n) := by
  choose next d evalIff3 done using fun n (S:mvP2 K p n) => S.polyE2 (τ n)
  let S: ∀ n, mvP2 K p n := fun n => n.rec ⟨O, fun _ => X, fun _ _ _ _ => X.topSmul⟩ next
  obtain ⟨Ω, l, Y, hl⟩ := valuedLeMul S (fun n => d n (S n)) fun n => evalIff3 n (S n)
  refine ⟨Ω, l 0, Y, hl 0 0 le_rfl, fun i j => ?_, fun n => (done n (S n)).nullH (hl (n+1))⟩
  exact ((hl _ i (le_max_left i j)).topBoxH (hl _ j (le_max_right i j))
    ((S _).compat i (le_max_left i j) j (le_max_right i j))).1
end APF.ResGeo.CompatRing2
end
end

/- P.M10397 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.PerfectOnePt
open RMA CAT0 PHM
/-- 化简得cPair x y=0 -/
theorem matEqZero31 {L:Type*} [CRL L] {x y:L2F L} (h: ∀ t, cPair (L2F.ofLatEl (x.step t)) y = 0)
    (hy:y.mom1 = 0):cPair x y = 0 := by
  simp [L2F.integrableEqStep x y, h, hy]
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N:FMS.{0} K} {a:Action (evGL p) M} {b:Action (evGL p) N} {Y:PHM a} (Φ:ZSig Y 0)
/-- 由APF.RMA.box构造hat -/
def hat:M.F := (APF.RMA.box Φ.H₀ (((p:ℝ≥0)/(p+1)) • Y.h 0))
/-- 推出BindD (Y.f 0) (Y.h 0) Φ.H₀ -/
theorem topLeAntisymm:BindD (Y.f 0) (Y.h 0) Φ.H₀ := by
  have h₁ := Φ.comapBd 0 (by norm_num)
  have h₂ := Y.antipodal.matNonpos Φ.H₀
  rw [polyMvP2] at h₁
  exact le_antisymm h₂ (by linarith)
/-- 清分母，把积化为和 -/
theorem pow248:((p:ℝ)+1)^2*radius (hat Φ)^2 = (p+1)^2*Y.eval4 -
    2*p*(p+1)*((p+1)*radius (Y.f 0)^2/2+Φ.g)+p^2*radius (Y.f 0)^2 := by
  have h:cPair Φ.H₀ (Y.h 0) = -cPair Φ.H₀ (Y.f 0) := eq_neg_of_add_eq_zero_right (topLeAntisymm Φ)
  rw [hat, powEqMat, Φ.powEqEvalE, val3, matE2, h, Y.matEqMatEq (evMono 0), ZSig.g]
  push_cast
  field_simp
  ring
/-- 把数乘化为APF.RMA.box -/
theorem add368 (s:OnePoint (ZMod p)) :
    a.smul (valEqOne7 p succInj (oneMod29 s)) (hat Φ) = (APF.RMA.box (Φ.H (ptVec s)) (((p:ℝ≥0)/(p+1)) • Y.h 0)) := by
  have h₁ := Φ.hToMap (oneMod29 s) _ (valNeZero3 0)
  have h₂ := Y.smul_H (valEqOne7 p succInj (oneMod29 s)) _ (evMono 0)
  rw [oneModEq] at h₁
  rw [show _ ∘ₗ _ = _ from finsuppLapply5 succInj (oneMod29 s) (n := 0) (by simp)] at h₂
  rw [← h₁]
  conv_rhs => rw [h, ← h₂]
  rw [hat, Action.smul, coneE, cone2]
  rfl
variable {d:ZCom a b} {Y':PHM b} (hY:d.NullH Y Y')
include hY
/-- 改写证核对lmIff对cPair的影响 -/
theorem comapTopEq {u:N.F} (hu:L2F.stepCan (Y'.f 0) (Y'.h 0) u) (h0:cPair u (Y'.h 0) = 0) :
    cPair (d.lmIff (hat Φ)) u = cPair (d.lmIff Φ.H₀) u := by
  have h₁ := mat36 d.toLaxHom hY.comapBdL ((Y.antipodal.sEqStep _).2 (topLeAntisymm Φ))
  have h₂:d.lmIff (hat Φ) = (APF.RMA.box (d.lmIff Φ.H₀) (((p:ℝ≥0)/(p+1)) • Y'.h 0)) := by
    rw [hY.2, hat, ZCom.lmIff, antisymmBdEq, matEq]
    · rfl
    · rw [matEq, matE2, matE2, h₁.2.2]
  have h₃:L2F.stepCan (Y'.f 0) (Y'.h 0) (d.lmIff Φ.H₀) := by rw [hY.1, hY.2]; exact h₁.1
  have topA:(APF.RMA.box (Y'.h 0) (Y'.f 0)) = 0 := (boxMidEqL _ _).trans Y'.antipodal
  rw [matE, h₂, BindD.matBd (valEqZero12 topA _) ((BindD.symm ((Y'.antipodal.sEqStep _).1 h₃)).stepH _)
    ((BindD.symm ((Y'.antipodal.sEqStep _).1 hu)).stepH _), matE2, h0, mul_zero, add_zero, matE]
/-- 化简证核对lmIff对cPair的影响 -/
theorem add588 {W:PHM b} (hW:Compatible W Y') (i:ℕ) :
    cPair (d.lmIff (hat Φ)) (W.f (i+1)) = cPair (d.lmIff Φ.H₀) (W.f (i+1)) :=
  comapTopEq Φ hY (hW.impTopSmulEq (evMono 0) (by simp) (valNeZero3 _) (.inl (by simp)))
    ((hW.matEqInt2 (evMono 0) (valNeZero3 _)).trans (by simp))
/-- 化简证核对lmIff对cPair的影响 -/
theorem add517 {W:PHM b} (hW:Compatible W Y') (i:ℕ) :
    cPair (d.lmIff (hat Φ)) (W.h (i+1)) = cPair (d.lmIff Φ.H₀) (W.h (i+1)) := by
  refine comapTopEq Φ hY (hW.impTopLeftNeZeroSmul (evMono 0) (by simp) (evMono _) (.inl (by simp)))
    (hW.matEqZero29 (evMono _) (evMono 0) (LinearIndependent.pair_iff.2 fun s t h => ⟨?_, ?_⟩))
  · simpa using LinearMap.congr_fun h (e p (i+1))
  · simpa using LinearMap.congr_fun h (e p 0)
/-- 用cPair控制差 -/
theorem powBd706:(p+1)*radius (Y.f 0)^2/2-Φ.g ≤ cPair (d.lmIff (hat Φ)) (Y'.f 1) := by
  rw [add588 Φ hY Y'.topSmul 0, ← Φ.mat201, show Y'.f (0+1) = _ from hY.F (valNeZero3 1)]
  exact matBd10 _ _ _
omit hY
variable [IsAlgClosed K] (hM:M.mass = 1) (hN:N.mass = 1)
include hM in
omit [IsAlgClosed K] in
/-- 用幂控制积 -/
theorem boxGt:(p^2+p+1)*(Y.eval4-p*radius (Y.f 0)^2) ≤
    mat54 (exSmAt (b.comp (valEqOne7 p succInj)) (d.lmIff (hat Φ)))^2 := by
  have h₁ := matBd16 hM d.toLaxHom fun s => (APF.RMA.box (Φ.H (ptVec s)) (((p:ℝ≥0)/(p+1)) • Y.h 0))
  have h₂:exSmAt (b.comp (valEqOne7 p succInj)) (d.lmIff (hat Φ)) =
      fun s => d.toLaxHom.mapF (APF.RMA.box (Φ.H (ptVec s)) (((p:ℝ≥0)/(p+1)) • Y.h 0)) := funext fun s => by
    rw [exSmAt, Action.subAppEq, ← d.zModEq, add368, ZCom.lmIff]
  rw [h₂]
  exact (Φ.finsuppEqAdd.trans_eq (add_zero _)).trans (pow_le_pow_left₀ (valNN _) h₁ 2)
variable {X:PHM a} {X':PHM b} (hX:d.NullH X X') (B:SpectralRep X')
  (hK:polyMvP2 (X.f 2) (X.h 2) Φ.H₀ ≤ 0)
include hX hK in
omit [IsAlgClosed K] in
/-- 构造cPair所需见证 -/
theorem rkBd36 (δ):cPair (d.lmIff Φ.H₀) (((B.rkBd hN succInj).ofWt δ).f 1) = 0 ∧
    cPair (d.lmIff Φ.H₀) (((B.rkBd hN succInj).ofWt δ).h 1) = 0 := by
  have signE := fun t => (B.rkBd hN succInj).mat400 hN 1 ((d.lmIff Φ.H₀).step t) (fun v φ hφ h0 hvAux => by
    have hv':zMod14 succInj v ≠ 0 := fun h => hvAux (by rw [← zMod18 succInj, h, map_zero])
    have topA := X'.valEqZero32 (hφ.finsuppDom succInj) (d := zMod14 succInj v) (by rwa [zMod18])
    change L2F.PairingsAt (X'.F (zMod14 succInj v)) (X'.H (finsuppDom succInj φ)) _
    rw [hX.F hv', hX.H (hφ.finsuppDom succInj)] at topA ⊢
    exact (mat36 d.toLaxHom topA (Φ.zEqZero7 hK hφ (h0 0 one_pos) hvAux).1).1 t) δ (e p 1) (coordFn p 1)
    (evMono 1) (fun i hi => by simp [hi.ne']) (by simp)
  exact ⟨matEqZero31 (fun t => (signE t).1) (normE _ (valNeZero3 1)),
    matEqZero31 (fun t => (signE t).2) (valEqZero89 _ (evMono 1))⟩
include hM in
omit [IsAlgClosed K] in
/-- 以乘p的积约束liA -/
theorem powBd218 (d:ZCom a b) (B₁:SpectralRep (X'.rkBd succInj)) (c) :
    liA B₁ (exSmAt (b.comp (valEqOne7 p succInj)) (d.lmIff (hat Φ))) c ≤ p*((p+1)^2*radius (Y.f 0)^2/4+Y.S^2/2 -
      (p+1)*Φ.g-radius ((B₁.ofWt c).f 0)^2) := by
  have h₁ := boxGt Φ (d := d) hM
  rw [pow98, show radius (d.lmIff (hat Φ)) = _ from matWithEq _ _, pow248]
  rw [red5 hM] at h₁ ⊢
  linarith
variable {γ:BddWt (p := p)} (hγ:d.NullH Y (B.ofWt γ))
include hX hK hγ in
omit [IsAlgClosed K] in
/-- 构造InitH所需见证 -/
theorem initBd:InitH (B.rkBd hN succInj) (d.lmIff (hat Φ)) := fun δ => by
  have h := rkBd36 Φ hN hX B hK δ
  rw [B.rkBdId3, coeff10, rkBd2] at h ⊢
  exact ⟨(add588 Φ hγ (B.topBoxH δ γ) 1).trans h.1, (add517 Φ hγ (B.topBoxH δ γ) 1).trans h.2⟩
omit [IsAlgClosed K] in
/-- 核对f与(B.ofWt δ).f 1相等 -/
theorem rkBd47 (δ):((B.rkBd hN succInj).ofWt δ).f 0 = (B.ofWt δ).f 1 := by rw [B.rkBdId3, coeff10]; rfl
include hγ in
omit [IsAlgClosed K] in
/-- 环化简，将γ.mesPr化为和 -/
theorem rkBd29:γ.mesPr B.m = (p+1)^2*radius (Y.f 0)^2/2 -
    2*(p+1)*pairing ((B.rkBd hN succInj).ofWt γ) ((B.rkBd hN succInj).ofWt γ.prPr) +
      2*radius (((B.rkBd hN succInj).ofWt γ.prPr).f 0)^2 := by
  have h:radius (((B.rkBd hN succInj).ofWt γ).f 0) = radius (Y.f 0) := by
    rw [rkBd47, f, hγ.F (valNeZero3 1), ← Y.pow12 (valNeZero3 1)]
    exact matWithEq _ _
  rw [← B.rkBd5 hN succInj, ← (B.rkBd hN succInj).pow49 hN, ((B.rkBd hN succInj).unusedSubMem hN γ).eq,
    completionEqPow ((B.rkBd hN succInj).topBoxH _ _), h]
  ring
include hM hN hX hK hγ
/-- 双向比较得Y.S^2=γ.mesPr B.m -/
theorem tendstoTop4:Y.S^2 = γ.mesPr B.m := by
  refine le_antisymm ?_ ?_
  · rw [← B.pow49 hN]
    exact pow_le_pow_left₀ (valNN _) (matSetoidLe hM hγ) 2
  · have hp:(0:ℝ) < p := Nat.cast_pos.2 (Fact.out:p.Prime).pos
    have h₁ := le_of_mul_le_mul_left
      (((initBd Φ hN hX B hK hγ).exactsInlSmul hN γ).trans (powBd218 Φ hM d (B.rkBd hN succInj) γ.prPr)) hp
    have h₂ := mul_le_mul_of_nonneg_left (powBd706 Φ hγ) (show (0:ℝ) ≤ p+1 by positivity)
    rw [← rkBd47 hN] at h₂
    rw [rkBd29 hN B hγ]
    linarith
omit hγ in
/-- 线性组合合并幂与和的条件 -/
theorem constEqPow {l:ℝ≥0} (hl:LogbPr p B.m l) (hγ:d.NullH Y (B.ofWt (.const l))) :
    radius ((B.ofWt (BddWt.const l).prPr).f 1)^2 ≤ cPair (d.lmIff Φ.H₀) ((B.ofWt (BddWt.const l).prPr).f 1) ∧
      radius ((B.ofWt (BddWt.const l).prPr).f 1)^2 =
        (p+1)^2*radius (Y.f 0)^2/4+Y.S^2/2-(p+1)*Φ.g := by
  have hx := (tendstoTop4 Φ hM hN hX B hK hγ).trans (rkBd29 hN B hγ)
  have h := (initBd Φ hN hX B hK hγ).constEqZero5 hN (l := l) (by rwa [B.rkBd5])
    (E := (p+1)*radius (Y.f 0)^2/2-Φ.g -
      pairing ((B.rkBd hN succInj).ofWt (.const l)) ((B.rkBd hN succInj).ofWt (BddWt.const l).prPr))
    (by rw [rkBd47 hN B (.const l)]; linarith [powBd706 Φ hγ])
    ((powBd218 Φ hM d _ _).trans_eq (by rw [hx]; ring))
  rw [rkBd47, add588 Φ hγ (B.topBoxH _ _) 0] at h
  rw [rkBd47] at hx
  exact ⟨h.1, by linear_combination -hx/2-(p+1)*h.2⟩
end APF.ResGeo.PerfectOnePt
end
end

/- P.M42771 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.PerfectSig
open RMA CAT0 PHM PerfectInf
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N:FMS.{0} K} {a:Action (evGL p) M} {b:Action (evGL p) N} {d:ZCom a b} {X Y:PHM a}
  {X':PHM b} (Φ:ZSig Y 0) {B:SpectralRep X'} {γ:BddWt (p := p)}
/-- 把d.lmIff化为APF.RMA.box -/
theorem add419 {Y':PHM b} (hY:d.NullH Y Y') :
    d.lmIff Φ.fromBlocksE = (APF.RMA.box (d.lmIff Φ.b) ((((p:ℝ≥0)+1)/2) • Y'.h 0)) := by
  have h := mat36 d.toLaxHom hY.comapBdL (ZSig.AtTopH3.zEqMat Φ Φ.comapBd).1
  rw [hY.2, ZSig.fromBlocksE, ZCom.lmIff, ZCom.lmIff, ZCom.lmIff, antisymmBdEq, matEq]
  rw [matEq, matE2, matE2, h.2.2]
/-- 把d.lmIff化为APF.RMA.box -/
theorem sigEqAdd {Y':PHM b} (hY:d.NullH Y Y') :
    d.lmIff Φ.sig = (APF.RMA.box (d.lmIff Φ.H₀) ((((p:ℝ≥0)+1)/2) • Y'.V')) := by
  obtain ⟨h₁, h₂⟩ := tsubEqMinEq hY
  have topA:L2F.IsOpp (d.lmIff Y.V) (d.lmIff Y.V') := by rw [h₁,h₂]; exact Y'.zeroNeOneSub
  have h := mat36 d.toLaxHom topA Φ.atTopTop.1
  rw [← h₂, ZSig.sig, ZCom.lmIff, ZCom.lmIff, ZCom.lmIff, antisymmBdEq, matEq]
  rw [matEq, matE2, matE2, h.2.2]
variable [IsAlgClosed K] (hM:M.mass = 1) (hN:N.mass = 1)
include hN in
omit [IsAlgClosed K] in
/-- 构造NegZeroBox所需见证 -/
theorem signBd (hX:d.NullH X X') (hK:Φ.AtTopH3 X 0) (B:SpectralRep X') (i:ℕ) :
    NegZeroBox B (i+1) (d.lmIff Φ.b) := fun δ => by
  have signE := fun t => (B.rkBd hN succInj).comapBdL hN ((d.lmIff Φ.b).step t) (fun v φ hφ hvAux => by
    have topA := zMod_83 X' hφ hvAux
    change L2F.PairingsAt (X'.F (zMod14 succInj v)) (X'.H (finsuppDom succInj φ)) _
    rw [hX.F (zNeZero5 succInj (vNeZero2 hvAux)), hX.H (hφ.finsuppDom succInj)] at topA ⊢
    exact (mat36 d.toLaxHom topA ((hK.zEqMat Φ).2 v φ hφ hvAux).1).1 t) δ (e p i) (coordFn p i)
    (evMono i) (by simp)
  simp only [B.rkBdId3, coeff10, rkBd2, add72] at signE
  exact ⟨fun t => by rw [L2F.PairingsAt, (signE t).1, (signE t).2, add_zero],
    PerfectOnePt.matEqZero31 (fun t => (signE t).1) (normE _ (valNeZero3 _))⟩
include hM in
/-- 改写证radius对商的封闭性 -/
theorem powEqMat10 {P:N.F} (h0:cPair (d.lmIff Φ.b) P = 0) (h₁:radius P^2 ≤ cPair (d.lmIff Φ.H₀) P)
    (h₂:radius P^2 = (p+1)^2*radius (Y.f 0)^2/4+Y.S^2/2-(p+1)*Φ.g) :
    radius Φ.fromBlocksE^2 = Y.S^2/2 ∧ d.lmIff Φ.H₀ = (APF.RMA.box (d.lmIff Φ.b) P) ∧ cPair (d.lmIff Φ.H₀) (d.lmIff Φ.b) = cPair Φ.H₀ Φ.b := by
  have hH:radius (d.lmIff Φ.H₀)^2 = (p+1)^2*radius (Y.f 0)^2/2+Y.S^2 := by
    rw [ZCom.lmIff, matWithEq, Φ.powEqEvalE, red5 hM]
  have hw:radius (APF.RMA.box (d.lmIff Φ.b) P)^2 = radius Φ.b^2+radius P^2 := by
    rw [powEqMat, h0, ZCom.lmIff, matWithEq, mul_zero, add_zero]
  have hb:cPair Φ.H₀ Φ.b = radius Φ.b^2 := matEqPow2 Φ (valNeZero3 0)
  have h₃:cPair Φ.H₀ Φ.b ≤ cPair (d.lmIff Φ.H₀) (d.lmIff Φ.b) := matBd10 _ _ _
  have h₄ := matBd (d.lmIff Φ.H₀) (d.lmIff Φ.b) P
  have h₅ := Φ.pow130
  have h₆ := Φ.powBd176 hM
  have eq:d.lmIff Φ.H₀ = (APF.RMA.box (d.lmIff Φ.b) P) := xEqY (by linarith) (by linarith)
  rw [← eq] at hw
  rw [← eq, matEqPow] at h₄
  exact ⟨by linarith, eq, by linarith⟩
omit [IsAlgClosed K] in
/-- 把APF.RMA.box化为数乘 -/
theorem zMod8 {u:N.F} (h₁:NegZeroBox B 1 u) :
    (APF.RMA.box (APF.RMA.box u ((B.ofWt γ.prPr).f 1)) ((((p:ℝ≥0)+1)/2) • (B.ofWt γ).V')) =
      (APF.RMA.box (APF.RMA.box u ((((p:ℝ≥0)+1)/2) • (B.ofWt γ).h 0)) (B.subMemL γ.logbSmul γ.smulPr 1)) := by
  set t := ((p:ℝ≥0)+1)/2
  have hl := (subBox B γ zero_ne_one).smul t
  have o := (eqNeElim (B.ofWt γ) 1).symm
  have hSubGt_3 := eqNeElim (B.ofWt γ.prPr) 1
  have prVec2 := o.smulStepH (eqNeExacts (B.topBoxH γ.prPr γ) 1 1).symm t
  have comapBdL: ∀ {v}, NegZeroBox B 1 v → _ := fun h => o.smulStepH (h γ).1.symm t
  rw [← icoSmul, V', boxE, ← (o.smul t).elimShiftEq ((o.smul t).stepA (comapBdL h₁) prVec2) (comapBdL hl),
    ← (o.smul t).elimShiftEq (comapBdL (h₁.box hl)) prVec2, boxMidEqL _ (t • (B.ofWt γ).h 0),
    ← hSubGt_3.elimShiftEq (hl _).1 (h₁ _).1, boxMidEqL (t • (B.ofWt γ).h 0)]
include hM hN in
/-- 由sigEqAdd推得evalRHId -/
theorem evalRHId (hX:d.NullH X X') (hK:Φ.AtTopH3 X 0) (hγ:d.NullH Y (B.ofWt γ))
    (h₁:radius ((B.ofWt γ.prPr).f 1)^2 ≤ cPair (d.lmIff Φ.H₀) ((B.ofWt γ.prPr).f 1))
    (h₂:radius ((B.ofWt γ.prPr).f 1)^2 = (p+1)^2*radius (Y.f 0)^2/4+Y.S^2/2-(p+1)*Φ.g) :
    radius Φ.fromBlocksE^2 = Y.S^2/2 ∧ d.lmIff Φ.H₀ = (APF.RMA.box (d.lmIff Φ.b) ((B.ofWt γ.prPr).f 1)) ∧
      cPair (d.lmIff Φ.H₀) (d.lmIff Φ.b) = cPair Φ.H₀ Φ.b ∧ d.lmIff Φ.sig = (APF.RMA.box (d.lmIff Φ.fromBlocksE) (B.subMemL γ.logbSmul γ.smulPr 1)) ∧
      ∀ δ i, 1 ≤ i → (B.ofWt δ).IsBalancedAt i (d.lmIff Φ.fromBlocksE) ∧ cPair (d.lmIff Φ.fromBlocksE) ((B.ofWt δ).f i) = 0 := by
  have hb := signBd Φ hN hX hK B
  obtain ⟨e₁, e₂, e₃⟩ := powEqMat10 Φ hM (hb 0 γ.prPr).2 h₁ h₂
  have e₄ := add419 Φ hγ
  refine ⟨e₁, e₂, e₃, by rw [sigEqAdd Φ hγ, e₂, e₄, zMod8 (hb 0)], fun δ i hi => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact e₄ ▸ (hb i).box ((subBox B γ (Nat.succ_ne_zero i).symm).smul _) δ
end APF.ResGeo.PerfectSig
end
end

/- P.M25091 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open PHM
/-- SrCan含S及X -/
structure SrCan (K:Type) [Field K] (p:ℕ) [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] :
    Type 1 where
  S:MetDep K (evGL p)
  X:PHM S.src.a
  X':PHM S.tgt.a
  evalIff3:S.d.NullH X X'
  B:SpectralRep X'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] in
/-- 用congrArg推出T.d.NullH -/
theorem Ext.nullH {S T:MetDep K (evGL p)} (E:Ext S T) {X:PHM S.src.a} {X':PHM S.tgt.a}
    (h:S.d.NullH X X'):T.d.NullH (X.topNull E.i) (X'.topNull E.i') :=
  ⟨by rw [f, f, nullEq3, nullEq3, E.comm]; exact congrArg _ h.1,
   by rw [PHM.h, PHM.h, nullEq2, nullEq2, E.comm]; exact congrArg _ h.2⟩
namespace SrCan
variable (σ:SrCan K p)
/-- 以T为首项构造push -/
abbrev push {T:MetDep K (evGL p)} (E:Ext σ.S T):SrCan K p :=
  ⟨T, σ.X.topNull E.i, σ.X'.topNull E.i', E.nullH σ.evalIff3, σ.B.map σ.S.tgt.one E.i'⟩
/-- 组合SrCan数据得到evalE3 -/
abbrev evalE3:SrCan K p := ⟨σ.S.rkBd (rankLeMinpoly p), σ.X.evalE3, σ.X'.evalE3, σ.evalIff3.evalE3, σ.B.evalE3 σ.S.tgt.one⟩
/-- 要求SrcIffTgt含compat及evalIff3 -/
structure SrcIffTgt (Y:PHM σ.S.src.a) (γ:BddWt (p := p)):Prop where
  compat:Compatible σ.X Y
  evalIff3:σ.S.d.NullH Y (σ.B.ofWt γ)
omit [IsAlgClosed K] in
/-- 构造σ.SrcIffTgt所需见证 -/
theorem const3 (l:ℝ≥0):σ.SrcIffTgt (l • σ.X) (.const l) :=
  ⟨by simpa only [PHM.xId5] using σ.X.topSmul.smul 1 l,
    (σ.evalIff3.smul l).congr ⟨rfl, rfl⟩ ⟨(σ.B.constEqv l).1.symm, (σ.B.constEqv l).2.symm⟩⟩
omit [IsAlgClosed K] in
/-- 由evalBdEq推得push -/
theorem SrcIffTgt.push {σ:SrCan K p} {Y γ} (h:σ.SrcIffTgt Y γ) {T} (E:Ext σ.S T):(σ.push E).SrcIffTgt (Y.topNull E.i) γ :=
  ⟨(iffMat E.i).2 h.compat, by rw [SpectralRep.evalBdEq]; exact E.nullH h.evalIff3⟩
omit [IsAlgClosed K] in
/-- 推出σ.evalE3.SrcIffTgt Y.evalE3 γ -/
theorem SrcIffTgt.evalE3 {σ:SrCan K p} {Y γ} (h:σ.SrcIffTgt Y γ):σ.evalE3.SrcIffTgt Y.evalE3 γ :=
  ⟨h.compat.evalE3, by rw [SpectralRep.evalId9L]; exact h.evalIff3.evalE3⟩
/-- 推出Y.S^2=γ.mesPr σ.B.m -/
theorem tendstoTop4 {Y γ} (h:σ.SrcIffTgt Y γ) (Φ:ZSig Y 0) (hK:polyMvP2 (σ.X.f 2) (σ.X.h 2) Φ.H₀ ≤ 0) :
    Y.S^2 = γ.mesPr σ.B.m :=
  PerfectOnePt.tendstoTop4 Φ σ.S.src.one σ.S.tgt.one σ.evalIff3 σ.B hK h.evalIff3
/-- 由polyMvP2推得constEqPow -/
theorem constEqPow {l:ℝ≥0} (hl:LogbPr p σ.B.m l) (Φ:ZSig (l • σ.X) 0) :
    let P := σ.B.ofWt (BddWt.const l).prPr
    radius (P.f 1)^2 ≤ cPair (σ.S.d.lmIff Φ.H₀) (P.f 1) ∧
      radius (P.f 1)^2 = (p+1)^2*radius ((l • σ.X).f 0)^2/4+(l • σ.X).S^2/2-(p+1)*Φ.g := by
  refine PerfectOnePt.constEqPow Φ σ.S.src.one σ.S.tgt.one σ.evalIff3 σ.B ?_ hl (σ.const3 l).evalIff3
  have h := Φ.comapBd 2 le_rfl
  rw [polyMvP2, f, PHM.h, nullEq, smulEqEq, matE2, matE2, ← mul_add, ← mul_neg] at h
  exact nonpos_of_mul_nonpos_right h hl.1
/-- 由polyMvP2推得evalRHId -/
theorem evalRHId {l:ℝ≥0} (hl:LogbPr p σ.B.m l) (Φ:ZSig (l • σ.X) 0) :
    let γ:BddWt (p := p) := .const l
    radius Φ.fromBlocksE^2 = (l • σ.X).S^2/2 ∧
      σ.S.d.lmIff Φ.H₀ = (APF.RMA.box (σ.S.d.lmIff Φ.b) ((σ.B.ofWt γ.prPr).f 1)) ∧
      cPair (σ.S.d.lmIff Φ.H₀) (σ.S.d.lmIff Φ.b) = cPair Φ.H₀ Φ.b ∧
      σ.S.d.lmIff Φ.sig = (APF.RMA.box (σ.S.d.lmIff Φ.fromBlocksE) (σ.B.subMemL γ.logbSmul γ.smulPr 1)) ∧
      ∀ δ i, 1 ≤ i → (σ.B.ofWt δ).IsBalancedAt i (σ.S.d.lmIff Φ.fromBlocksE) ∧ cPair (σ.S.d.lmIff Φ.fromBlocksE) ((σ.B.ofWt δ).f i) = 0 := by
  refine PerfectSig.evalRHId Φ σ.S.src.one σ.S.tgt.one σ.evalIff3 (fun i hi => ?_) (σ.const3 l).evalIff3
    (σ.constEqPow hl Φ).1 (σ.constEqPow hl Φ).2
  have h := Φ.comapBd i hi
  rw [polyMvP2, f, PHM.h, nullEq, smulEqEq, matE2, matE2, ← mul_add, ← mul_neg] at h
  exact nonpos_of_mul_nonpos_right h hl.1
end SrCan
end APF.ResGeo
end
end

/- P.M77164 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open PHM PerfectSig PerfectInf
omit [IsAlgClosed K] in
/-- 选取T控制数乘 -/
theorem valLeMat (S:MetDep K (evGL p)) {X:PHM S.src.a} {X':PHM S.tgt.a} (hX:S.d.NullH X X')
    (z:S.tgt.M.F) (hz:L2F.stepCan X'.V X'.V' z) :
    ∃ (T:MetDep K (evGL p)) (E:Ext S T) (Φ:ZSig (X.topNull E.i) 0) (Ψ:ZSig (X.topNull E.i).evalE3 0), Φ.ValH E.i ∧
      cPair (T.d.lmIff (T.src.a.smul (sgZMod5 p 0 1) Ψ.sig)) (E.i'.lmIff z) ≤ cPair (T.d.lmIff Φ.sig) (E.i'.lmIff z) := by
  have hε:Tendsto (fun n:ℕ => 1/((n:ℝ)+1)) (Ultrafilter.of atTop:Ultrafilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  choose Φ Ψ pos var _ _ le using fun n:ℕ =>
    elimInrLeMat S.src.one S.d hX z hz (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨T, ⟨E⟩⟩ := exDiagAct (Ultrafilter.of atTop:Ultrafilter ℕ) S
  obtain ⟨Φ', -, ⟨hIdealE, hConeEquivFrame⟩, -, pos', var'⟩ := ZSig.exLimSig E hε Φ
  obtain ⟨Ψ₁, -, ⟨hRkEval, hMeanEq⟩, -⟩ := ZSig.exLimSig (E.rkBd (rankLeMinpoly p)) (X := X.evalE3) hε Ψ
  obtain ⟨toAffinePoint_50, hSig3, -⟩ := sig3 (evalId18 E.i X) Ψ₁
  refine ⟨T, E.toExt, Φ', toAffinePoint_50, ⟨fun Z => pos' Z fun n => pos n Z, fun Y => var' Y fun n => var n Y⟩, ?_⟩
  have hValPrimes:valPrimes (Ultrafilter.of atTop) fun n => S.src.a.smul (sgZMod5 p 0 1) (Ψ n).sig :=
    hRkEval.valToNNRealCoe fun n => by rw [Action.smul, FMS.mapF, L2F.stepIdEq]
  have lim: ∀ {x:ℕ → S.src.M.F}, valPrimes (Ultrafilter.of atTop) x → Tendsto (fun n => cPair (S.d.lmIff (x n)) z)
      (Ultrafilter.of atTop:Ultrafilter ℕ) (𝓝 (cPair (T.d.lmIff (E.U.lim x)) (E.i'.lmIff z))) := fun hx => by
    rw [E.lim5 hx, E.lim4]
    exact E.U'.tendstoGtLim (fun _ => S.tgt.one) (hx.valToNNRealCoe fun n => matAntisymmEq2 _ _) (valPrimes.const z)
  have h := le_of_tendsto_of_tendsto' ((lim hValPrimes).sub hε) (lim hIdealE) le
  rwa [sub_zero, ← E.srcEqLim _ hRkEval, ← hConeEquivFrame, ← show toAffinePoint_50.sig = E.U.lim _ from hSig3.trans hMeanEq] at h
namespace SrCan
variable (σ:SrCan K p)
/-- 改写得Y.S^2=γ.mesPr σ.B.m -/
theorem pow51 {Y γ} (h:σ.SrcIffTgt Y γ):Y.S^2 = γ.mesPr σ.B.m := by
  obtain ⟨T, E, Φ, -, good, -⟩ := valLeMat σ.S h.evalIff3 0
    (((σ.B.ofWt γ).zeroNeOneSub.sEqStep _).2 (by rw [matEqZero2, matEqZero2, add_zero]))
  have h₁ := (σ.push E).tendstoTop4 (h.push E) Φ
    (valNonpos11 (sumMatInl (h.push E).compat (good.1 (σ.X.f 2)) (good.1 (σ.X.h 2))))
  rwa [starConeEq σ.S.src.one, SpectralRep.evalIdEq] at h₁
/-- 把σ.S.d.lmIff化为数乘 -/
private theorem subMem20 {l:ℝ≥0} (hl:LogbPr p σ.B.m l) (Φ:ZSig (l • σ.X) 0) (Ψ:ZSig (l • σ.evalE3.X) 0)
    (h:cPair (σ.S.d.lmIff (σ.S.src.a.smul (sgZMod5 p 0 1) Ψ.sig)) (σ.B.subMemL (BddWt.const l).smulPr (BddWt.const l).logbSmul 0) ≤
      cPair (σ.S.d.lmIff Φ.sig) (σ.B.subMemL (BddWt.const l).smulPr (BddWt.const l).logbSmul 0)) :
    σ.S.d.lmIff Φ.fromBlocksE = σ.B.subMemL (BddWt.const l).smulPr (BddWt.const l).logbSmul 0 := by
  set γ:BddWt (p := p) := .const l
  obtain ⟨n₁, -, -, e₁, k₁⟩ := σ.evalRHId hl Φ
  obtain ⟨-, -, -, e₂, k₂⟩ := σ.evalE3.evalRHId (by rwa [SpectralRep.evalE19]) Ψ
  have flip: ∀ δ δ', σ.evalE3.B.subMemL δ δ' 1 = σ.B.subMemL δ' δ 1 := fun δ δ' => by
    rw [SpectralRep.subMemL, SpectralRep.evalId9L, SpectralRep.evalId9L, evalId, evalId3L, boxMidEqL, SpectralRep.subMemL]
  have h₁:cPair (σ.S.d.lmIff Ψ.fromBlocksE) (σ.B.subMemL γ.smulPr γ.logbSmul 1) = 0 :=
    flip _ _ ▸ (NegZeroBox.subMemL (fun δ => k₂ δ 1 le_rfl) γ.logbSmul γ.smulPr).2
  have h₂:radius (σ.B.subMemL γ.smulPr γ.logbSmul 0)^2 ≤
      cPair (σ.S.d.lmIff (σ.S.src.a.smul (sgZMod5 p 0 1) Ψ.sig)) (σ.B.subMemL γ.smulPr γ.logbSmul 0) := by
    rw [σ.S.d.zModEq, ← exReflEquiv, mat104, coneActEq2, show σ.S.d.lmIff Ψ.sig = _ from e₂, flip, matE, ← matEqPow]
    exact (zero_add _).ge.trans ((add_le_add_left ((matE _ _).trans h₁).ge _).trans (matBd _ _ _))
  obtain ⟨k₃, h₃⟩ := (subMem13 σ.B γ.smulPr γ.logbSmul zero_ne_one).subMemL γ.logbSmul γ.smulPr
  rw [e₁, matE (APF.RMA.box _ _), (σ.B.subMem7 _ _ 1).matBd (NegZeroBox.subMemL (fun δ => k₁ δ 1 le_rfl) _ _).1 k₃, h₃, add_zero,
    matE _ (σ.S.d.lmIff Φ.fromBlocksE)] at h
  refine xEqY (le_of_eq ?_) (h₂.trans h)
  rw [ZCom.lmIff, matWithEq, n₁, σ.pow51 (σ.const3 l), ← (σ.B.subMem7 _ _ 0).amEqSupp,
    σ.B.subMemE10]
/-- 选取T满足Φ.ValH -/
theorem valEqPush {l:ℝ≥0} (hl:LogbPr p σ.B.m l) :
    ∃ (T:MetDep K (evGL p)) (E:Ext σ.S T) (Φ:ZSig ((l • σ.X).topNull E.i) 0), Φ.ValH E.i ∧
      T.d.lmIff Φ.fromBlocksE = (σ.push E).B.subMemL (BddWt.const l).smulPr (BddWt.const l).logbSmul 0 := by
  set γ:BddWt (p := p) := .const l
  have keep := fun δ => (σ.B.topBoxH δ γ).setoid5
  have hz:L2F.stepCan (σ.B.ofWt γ).V (σ.B.ofWt γ).V' (σ.B.subMemL γ.smulPr γ.logbSmul 0) := (σ.B.ofWt γ).zeroNeOneSub.stepA
    (by simpa only [PerfectOnePt.zMod16] using (keep γ.smulPr (0:ZMod p)).2.1) (keep γ.logbSmul OnePoint.infty).2.2
  obtain ⟨T, E, Φ, Ψ, good, le⟩ := valLeMat σ.S (σ.const3 l).evalIff3 _ hz
  obtain ⟨Φ', hMvPEval, hTendstoIffDistTendstoZero⟩ := sig3 (evalBdEq2 E.i l σ.X) Φ
  obtain ⟨toAffinePoint_50, insertSubring, -⟩ := sig3 ((congrArg PHM.evalE3 (evalBdEq2 E.i l σ.X)).trans (evalE6 l _)) Ψ
  have subMemL:(σ.push E).B.subMemL γ.smulPr γ.logbSmul 0 = E.i'.lmIff (σ.B.subMemL γ.smulPr γ.logbSmul 0) := by
    rw [SpectralRep.subMemL, SpectralRep.evalBdEq, SpectralRep.evalBdEq]
    exact (coneE _ _ _ _).symm
  refine ⟨T, E, Φ, good, hTendstoIffDistTendstoZero ▸ (σ.push E).subMem20 (by rwa [SpectralRep.evalIdEq]) Φ' toAffinePoint_50 ?_⟩
  rwa [subMemL, hMvPEval, insertSubring]
omit [IsAlgClosed K] in
/-- 由同余性证明genEqEval -/
private theorem genEqEval {l:ℝ≥0} (hl:0 < l) {G γ} (h:σ.SrcIffTgt G γ) {C:ℝ≥0} (hG:PHM.Le G (C • σ.X)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ≥0), ∃ Y₁ Y₂, IsBoxSum (l • σ.X) (ε • G) Y₁ ∧ IsBoxSum (ε • G) Y₂ (l • σ.X) ∧
      σ.SrcIffTgt Y₁ ((BddWt.const l).add (γ.smul ε)) ∧ σ.SrcIffTgt Y₂ ((BddWt.const l).logbPr (γ.smul ε)) := by
  obtain ⟨R, hR⟩ := PerfectOnePt.ptsLeEval γ
  have small: ∀ c:ℝ≥0, ∀ᶠ ε in 𝓝[>] (0:ℝ≥0), ε*c ≤ l := fun c =>
    (((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).eventually_le_const hl).filter_mono nhdsWithin_le_nhds
  filter_upwards [small C, small R] with ε h₁ h₂
  have cG:Compatible (ε • G) σ.X := by simpa only [PHM.xId5] using h.compat.symm.smul ε 1
  have mvPBd4 := (σ.const3 l).compat.symm
  have c := h.compat.smul l ε
  have hNullEqEvalIff:σ.S.d.NullH (ε • G) (σ.B.ofWt (γ.smul ε)) := (h.evalIff3.smul ε).congr ⟨rfl, rfl⟩
    ⟨(σ.B.smul ε γ _ fun _ => rfl).1.symm, (σ.B.smul ε γ _ fun _ => rfl).2.symm⟩
  have le := hG.smul ε
  rw [PHM.mul29] at le
  obtain ⟨Y₂, s₂⟩ := le.trans (actSmul σ.X h₁) c.symm
  exact ⟨_, Y₂, boxCondBox c, s₂, ⟨((boxCondBox c).topBoxH mvPBd4 cG).symm,
      (σ.const3 l).evalIff3.mprA hNullEqEvalIff (boxCondBox c) (σ.B.add _ _ _ fun _ => rfl)⟩, (s₂.topBox2 cG mvPBd4).symm,
    hNullEqEvalIff.differentiableGtEval (σ.const3 l).evalIff3 s₂ (PerfectOnePt.icoBox σ.B fun μ hμ =>
      (add_tsub_cancel_of_le ((mul_le_mul_right (hR μ hμ) ε).trans h₂)).symm)⟩
/-- 分类得Φ.AtTopH3 (G.topNull i) 0 -/
theorem finSrc {l:ℝ≥0} (hl:LogbPr p σ.B.m l) {G γ} (h:σ.SrcIffTgt G γ) {C:ℝ≥0} (hG:PHM.Le G (C • σ.X))
    {N:FMS.{0} K} {a':Action (evGL p) N} (i:ZApp σ.S.src.a a') (Φ:ZSig ((l • σ.X).topNull i) 0) (hΦ:Φ.ValH i) :
    Φ.AtTopH3 (G.topNull i) 0 := by
  have := σ.B.fin
  have hN:N.mass = 1 := (subAppEq2 i.valPolyLe.toLaxHom).trans σ.S.src.one
  have c:Compatible (G.topNull i) ((l • σ.X).topNull i) :=
    (iffMat i).2 (by simpa only [PHM.xId5] using h.compat.symm.smul 1 l)
  have h₀:polyMvP2 ((G.topNull i).f 0) ((G.topNull i).h 0) Φ.H₀ ≤ 0 := by
    refine nonpos_of_mul_nonpos_right (cNonpos (D := 4*((p+1)*radius ((G.topNull i).f 0))^2)
      (tendstoConst σ.B.m σ.B.supp hl γ) ?_) (show (0:ℝ) < 2*(p+1) by positivity)
    filter_upwards [σ.genEqEval hl.1 h hG] with ε ⟨Y₁, Y₂, s₁, s₂, h₁, h₂⟩
    have le := powBd319 hN (box10 s₁ i) (box10 s₂ i) (hΦ.2 Y₁) (hΦ.2 Y₂)
    rw [starConeEq σ.S.src.one, starConeEq σ.S.src.one, starConeEq σ.S.src.one, σ.pow51 h₁, σ.pow51 h₂, σ.pow51 (σ.const3 l),
      evalBdEq2 i ε, polyMvP2, f, PHM.h, nullEq, smulEqEq, matE2, matE2, val3] at le
    rw [polyMvP2]
    linarith
  have hV:L2F.stepCan (G.topNull i).V (G.topNull i).V' Φ.H₀ :=
    sumStep c ((nullEq4 G i).1 ▸ hΦ.1 _) ((nullEq4 G i).2 ▸ hΦ.1 _)
  intro j hj
  interval_cases j
  · exact h₀
  · exact valNonpos11 (matBdMat ((eqNeElim _ 0).comapHA (neg_nonpos.1 h₀)) hV)
  · exact valNonpos11 (sumMatInl c (hΦ.1 (G.f 2)) (hΦ.1 (G.h 2)))
end SrCan
end APF.ResGeo
end
end

/- P.M15467 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open PHM
/-- 选取O满足d.NullH -/
theorem nullBox (O:FamInter K (evGL p)) (X:PHM O.a) :
    ∃ (O':FamInter K (evGL p)) (d:ZCom O.a O'.a) (X':PHM O'.a) (𝒟:Set (PHM O'.a)), d.NullH X X' ∧
      X' ∈ 𝒟 ∧ (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, Compatible Y Z) ∧
      (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t:ℚ≥0, ∃ W ∈ 𝒟, IsBoxSum ((s:ℝ≥0) • Y) ((t:ℝ≥0) • Z) W) ∧
      ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, ExpSym Y P := by
  obtain ⟨τ, hτ⟩ := CompatRing2.tE10
  obtain ⟨Ω, d, Y, evalIff3, compat, done⟩ := CompatRing2.exSgNull O X τ
  refine ⟨Ω, d, Y 0, Set.range Y, evalIff3, ⟨0, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact compat i j
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ s t
    obtain ⟨n, hn, e⟩ := hτ (.comb i j s t) (max i j)
    exact ⟨_, ⟨n+1, rfl⟩, (e ▸ done n:CompatRing2.combBox Y n (.comb i j s t)) (le_of_max_le_left hn)
      (le_of_max_le_right hn)⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn, e⟩ := hτ (.adj i) i
    exact ⟨_, ⟨n+1, rfl⟩, (e ▸ done n:CompatRing2.combBox Y n (.adj i)) hn⟩
/-- 验证值域满足Dense -/
private theorem dnsRange5:Dense (Set.range (NNRat.cast:ℚ≥0 → ℝ≥0)) := by
  refine dense_of_exists_between fun x y h => ?_
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  lift q to ℚ≥0 using by exact_mod_cast x.2.trans h₁.le
  exact ⟨q, ⟨q, rfl⟩, by exact_mod_cast h₁, by exact_mod_cast h₂⟩
section Mono
variable {M:FMS.{0} K} {a:Action (evGL p) M} (hM:M.mass = 1) {X Y P P':PHM a}
include hM
omit [IsAlgClosed K] in
/-- 由同余性得ExpSym Y P -/
private theorem compatPlace (h:ExpSym X P) (e:PHM.Eqv X Y):ExpSym Y P :=
  ⟨h.compat.congr e ⟨rfl, rfl⟩, h.placeA, by rw [← e.S hM, h.eq, completionE, completionE, e.setoidA]⟩
omit [IsAlgClosed K] in
/-- 改写得PHM.Le (c•P) (c'•P') -/
private theorem smulMul2 {l l' c c':ℝ≥0} (h:ExpSym (l • X) P) (h':ExpSym (l' • X) P') (hc:Compatible P P')
    (e:c*(p*l) = c'*l'):PHM.Le (c • P) (c' • P') := by
  have h₁ := (h.le hM).2.smul c
  have h₂ := (h'.le hM).1.smul c'
  rw [PHM.mul29, PHM.mul29, mul_assoc, e] at h₁
  rw [PHM.mul29] at h₂
  exact h₁.trans h₂ (hc.smul c c')
omit [IsAlgClosed K] in
/-- 用smulMul2推出PHM.Le -/
private theorem castNeZeroOutGe {l l':ℝ≥0} (h:ExpSym (l • X) P) (h':ExpSym (l' • X) P') (hc:Compatible P P')
    (sat: ∀ s t:ℚ≥0, ∃ Y Q:PHM a, IsBoxSum ((s:ℝ≥0) • P) ((t:ℝ≥0) • P') Y ∧ ExpSym Y Q ∧
      Compatible P Q ∧ Compatible P' Q)
    (h0:0 < l) (h₁:l < l') (h₂:l' < p*l):PHM.Le P P' ∧ PHM.Le P' ((p:ℝ≥0) • P) := by
  have hp:(p:ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero
  have h0Aux:0 < l' := h0.trans h₁
  have right: ∀ {W}, Compatible P W → Compatible ((p:ℝ≥0) • P) W := fun hW => by
    simpa only [PHM.xId5] using hW.smul p 1
  constructor
  · refine downSmul hM h'.placeA h.placeA hc sat (θ := l'/(p*l)) ?_ ?_
    · rwa [← mul_div_assoc, mul_div_mul_left _ _ hp, one_lt_div h0]
    · simpa only [PHM.xId5] using smulMul2 hM h h' hc (c := l'/(p*l)) (c' := 1)
        (by rw [div_mul_cancel₀ _ (mul_ne_zero hp h0.ne'), one_mul])
  · refine downSmul hM ((iffNeZeroOut hM).2 h.placeA) h'.placeA (right hc).symm (fun s t => ?_) (θ := l/l') ?_ ?_
    · obtain ⟨Y, Q, hY, hQ, c, c'⟩ := sat (t*p) s
      refine ⟨Y, Q, ?_, hQ, c', right c⟩
      rw [PHM.mul29]
      simpa using hY.symm
    · rwa [← mul_div_assoc, one_lt_div h0Aux]
    · exact smulMul2 hM h' h hc.symm (by field_simp)
end Mono
omit [IsAlgClosed K] in
/-- 由ex推得rangeNNRat -/
theorem rangeNNRat {M:FMS.{0} K} {a:Action (evGL p) M} (hM:M.mass = 1) {X:PHM a} {𝒟:Set (PHM a)}
    (hX:X ∈ 𝒟) (hc: ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, Compatible Y Z)
    (hs: ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t:ℚ≥0, ∃ W ∈ 𝒟, IsBoxSum ((s:ℝ≥0) • Y) ((t:ℝ≥0) • Z) W)
    (hP: ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, ExpSym Y P):Nonempty (DenseDenseBaseToNNRealCoeData X) := by
  have ex: ∀ l:ℝ≥0, ∃ P ∈ 𝒟, l ∈ Set.range (NNRat.cast:ℚ≥0 → ℝ≥0) → ExpSym (l • X) P := fun l => by
    by_cases hl:l ∈ Set.range (NNRat.cast:ℚ≥0 → ℝ≥0)
    · obtain ⟨q, rfl⟩ := hl
      obtain ⟨W, hW, sum⟩ := hs X hX X hX q 0
      obtain ⟨P, hP, hMem_6⟩ := hP W hW
      have e := box3 X q ((0:ℚ≥0):ℝ≥0)
      rw [show (q:ℝ≥0)+((0:ℚ≥0):ℝ≥0) = q by simp] at e
      exact ⟨P, hP, fun _ => compatPlace hM hMem_6 ⟨sum.2.1.trans e.2.1.symm, sum.2.2.trans e.2.2.symm⟩⟩
    · exact ⟨X, hX, fun h => absurd h hl⟩
  choose P mem hMem_6 using ex
  refine ⟨⟨Set.range NNRat.cast, dnsRange5, P, hMem_6, fun l _ => hc X hX _ (mem l),
    fun l _ l' _ => hc _ (mem l) _ (mem l'), fun l hl l' hl' => ?_⟩⟩
  refine castNeZeroOutGe hM (hMem_6 l hl) (hMem_6 l' hl') (hc _ (mem l) _ (mem l')) fun s t => ?_
  obtain ⟨W, hW, sum⟩ := hs _ (mem l) _ (mem l') s t
  obtain ⟨Q, hQ, hNNRat⟩ := hP W hW
  exact ⟨W, Q, sum, hNNRat, hc _ (mem l) _ hQ, hc _ (mem l') _ hQ⟩
/-- 选取O满足Nonempty -/
theorem exNull4 (O:FamInter K (evGL p)) (X:PHM O.a) :
    ∃ (O':FamInter K (evGL p)) (d:ZCom O.a O'.a) (X':PHM O'.a), d.NullH X X' ∧ Nonempty (SpectralRep X') := by
  obtain ⟨O', d, X', 𝒟, h, hX, hc, hs, hP⟩ := nullBox O X
  obtain ⟨P⟩ := rangeNNRat O'.one hX hc hs hP
  exact ⟨O', d, X', h, P.outPr O'.one⟩
end APF.ResGeo
end
end

/- P.M04885 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.PerfectSrc
open RMA CAT0
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime]
open PHM PerfectInf
/-- 化简证lmIff与box换序 -/
theorem matEqMatIdEq {M N:FMS.{0} K} {a:Action (evGL p) M} {b:Action (evGL p) N} (d:ZCom a b) {x x' z:M.F}
    (h:L2F.IsOpp (d.lmIff x) (d.lmIff x')) (hz:L2F.stepCan x x' z) (t:ℝ≥0) :
    d.lmIff (APF.RMA.box z (t • x)) = (APF.RMA.box (d.lmIff z) (t • d.lmIff x)) := by
  simp only [ZCom.lmIff]
  rw [antisymmBdEq, matEq]
  rw [matEq, matE2, matE2, (mat36 d.toLaxHom h hz).2.1]
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
/-- 要求SrcSrc含src2及fixed -/
structure SrcSrc (σ:SrCan K p) (l:ℝ≥0) (Φ:ZSig (l • σ.X) 0) (u:σ.S.src.M.F):Prop where
  src2:LogbPr p σ.B.m l
  fromBlocksE:σ.S.d.lmIff Φ.fromBlocksE = σ.B.subMemL (BddWt.const l).smulPr (BddWt.const l).logbSmul 0
  mulSumProdUnivTwo:σ.S.d.lmIff u = σ.B.subMemL (BddWt.const l).logbSmul (BddWt.const l).smulPr 0
  fixed: ∀ g, σ.S.src.a.smul (valEqOne7 p succInj g) u = u
  comapBd:σ.X.IsBalancedAt 0 u
/-- 由APF.RMA.box构造srcA -/
def srcA {σ:SrCan K p} (l:ℝ≥0) (u:σ.S.src.M.F):σ.S.src.M.F := (APF.RMA.box u ((((p:ℝ≥0)+1)/2) • (l • σ.X).h 0))
namespace SrcSrc
variable {σ:SrCan K p} {l:ℝ≥0} {Φ:ZSig (l • σ.X) 0} {u:σ.S.src.M.F} (h:SrcSrc σ l Φ u)
include h
omit [IsAlgClosed K] in
/-- 用subMem7推出L2F.IsOpp -/
theorem subSrc:L2F.IsOpp (σ.S.d.lmIff Φ.fromBlocksE) (σ.S.d.lmIff u) := by
  rw [h.fromBlocksE, h.mulSumProdUnivTwo]
  exact σ.B.subMem7 _ _ 0
omit [IsAlgClosed K] in
/-- 推出(l•σ.X).IsBalancedAt 0 u -/
theorem src4:(l • σ.X).IsBalancedAt 0 u := (eqNeElim σ.X 0).smulStepH h.comapBd l
omit h in
omit [IsAlgClosed K] in
/-- 核验点与超平面中的l -/
theorem srcFix (Φ:ZSig (l • σ.X) 0):(l • σ.X).IsBalancedAt 0 Φ.fromBlocksE :=
  (eqNeElim _ 0).stepA (ZSig.AtTopH3.zEqMat Φ Φ.comapBd).1 ((eqNeElim _ 0).smulStep (eqNeElim _ 0).constConst _)
omit [IsAlgClosed K] in
/-- 将smul值化为srcA l u -/
theorem srcIdL (g:evGL p):σ.S.src.a.smul (valEqOne7 p succInj g) (srcA l u) = srcA l u := by
  rw [srcA, coneActEq, PerfectInf.actE, h.fixed, zModEq2]
omit [IsAlgClosed K] in
/-- 改写验证L2F.IsOpp -/
theorem src3:L2F.IsOpp (σ.S.d.lmIff Φ.b) (σ.S.d.lmIff (srcA l u)) := by
  have o:L2F.IsOpp (σ.S.d.lmIff ((l • σ.X).f 0)) (σ.S.d.lmIff ((l • σ.X).h 0)) := (σ.const3 l).evalIff3.comapBdL
  rw [← Φ.add308, srcA, matEqMatIdEq _ o (srcFix Φ), matEqMatIdEq _ o.symm h.src4.symm]
  exact (o.smul _).box h.subSrc (o.smulStepH (mat36 _ o (srcFix Φ)).1 _)
    (o.smulStepH (mat36 _ o h.src4).1 _)
omit [IsAlgClosed K] in
/-- 推出L2F.IsOpp Φ.b (srcA l u) -/
theorem src6:L2F.IsOpp Φ.b (srcA l u) := matMatBd σ.S.d.toLaxHom h.src3
omit [IsAlgClosed K] in
/-- 用stepA推出L2F.stepCan -/
theorem src7 (δ:BddWt):L2F.stepCan (σ.S.d.lmIff Φ.b) (σ.S.d.lmIff (srcA l u)) ((σ.B.ofWt δ).f 1) := by
  have o := eqNeElim (σ.B.ofWt δ) 1
  have evalIff3 := (σ.const3 l).evalIff3
  have kf: ∀ γ, (σ.B.ofWt δ).IsBalancedAt 1 ((σ.B.ofWt γ).f 0) := fun γ =>
    (σ.B.topBoxH γ δ).impTopSmulEq (evMono 1) (by simp) (valNeZero3 0) (.inl (by simp))
  have hMap: ∀ γ, (σ.B.ofWt δ).IsBalancedAt 1 ((σ.B.ofWt γ).h 0) := fun γ => (σ.B.topBoxH γ δ).inl21 _ zero_ne_one
  refine (matNonposMat h.src3 o ?_ ?_).1
  · rw [← Φ.add308, matEqMatIdEq _ evalIff3.comapBdL (srcFix Φ), h.fromBlocksE, ← evalIff3.1]
    exact o.stepA (o.stepA (kf _) (hMap _)) (o.smulStep (kf _) _)
  · rw [srcA, matEqMatIdEq _ evalIff3.comapBdL.symm h.src4.symm, h.mulSumProdUnivTwo, ← evalIff3.2]
    exact o.stepA (o.stepA (kf _) (hMap _)) (o.smulStep (hMap _) _)
omit [IsAlgClosed K] in
/-- 用matNonposMat推出L2F.stepCan -/
theorem src5 {G:PHM σ.S.src.a} (hc:Compatible σ.X G) (hG:Φ.AtTopH3 G 0) (hu:G.IsBalancedAt 1 u) :
    L2F.stepCan Φ.b (srcA l u) (G.f 1) ∧ L2F.stepCan Φ.b (srcA l u) (G.h 1) := by
  have hc':Compatible (l • σ.X) G := by simpa only [PHM.xId5] using hc.smul l 1
  have o := eqNeElim G 1
  exact matNonposMat h.src6 o (Φ.stepStep hc' (hG 2 le_rfl) 0).1
    (o.stepA hu (o.smulStep (hc'.inl21 G zero_ne_one) _))
omit [IsAlgClosed K] in
/-- 构造L2F.stepCan所需见证 -/
theorem srcBd {z:σ.S.src.M.F} (hf:cPair z ((l • σ.X).f 0) = 0) (hh:cPair z ((l • σ.X).h 0) = 0)
    (h₁:0 ≤ cPair z Φ.fromBlocksE) (h₂:0 ≤ cPair z u):L2F.stepCan Φ.b (srcA l u) z ∧ 0 ≤ cPair z (srcA l u) := by
  have h₃ := matBd z Φ.fromBlocksE ((((p:ℝ≥0)+1)/2) • (l • σ.X).f 0)
  have h₄ := matBd z u ((((p:ℝ≥0)+1)/2) • (l • σ.X).h 0)
  rw [Φ.add308, matE2, hf, mul_zero, add_zero] at h₃
  rw [matE2, hh, mul_zero, add_zero] at h₄
  exact ⟨h.src6.comapHA (add_nonneg (h₁.trans h₃) (h₂.trans h₄)), h₂.trans h₄⟩
/-- 由同余性求T.d.lmIff的值 -/
theorem srcEqConst {T:MetDep K (evGL p)} (E:Ext (σ.S.rkBd (valEqOne7 p succInj)) T)
    {c:ZCom (σ.S.src.a.comp (valEqOne7 p succInj)) T.src.a} (hc:FMS.TopSuccLe c.toLaxHom Φ.b (E.i.lmIff (srcA l u)))
    (hd: ∀ x, cPair (σ.S.d.lmIff x) (σ.S.d.lmIff Φ.b) ≤ cPair x Φ.b →
      L2F.stepCan (σ.S.d.lmIff Φ.b) (σ.S.d.lmIff (srcA l u)) (σ.S.d.lmIff x) → T.d.lmIff (c.lmIff x) = E.i'.lmIff (σ.S.d.lmIff x)) :
    T.d.lmIff (APF.RMA.box (c.lmIff Φ.H₀) (E.i.lmIff (srcA l u))) = E.i'.lmIff ((σ.B.ofWt (BddWt.const l).prPr).f 1) := by
  obtain ⟨-, split, prod, -⟩ := σ.evalRHId h.src2 Φ
  have o := h.src3
  have prVec2 := h.src7 (BddWt.const l).prPr
  have trEqMul:L2F.stepCan (σ.S.d.lmIff Φ.b) (σ.S.d.lmIff (srcA l u)) (σ.S.d.lmIff Φ.H₀) :=
    split ▸ o.stepA o.constSmul prVec2
  have e₁ := hd _ prod.le trEqMul
  have e₂:T.d.lmIff (E.i.lmIff (srcA l u)) = E.i'.lmIff (σ.S.d.lmIff (srcA l u)) := E.comm _
  have zModIdentity:cPair (T.d.lmIff (c.lmIff Φ.H₀)) (T.d.lmIff (E.i.lmIff (srcA l u))) = cPair (c.lmIff Φ.H₀) (E.i.lmIff (srcA l u)) := by
    rw [e₁, e₂, ZApp.lmIff, ZApp.lmIff, mat20, o.mat61 trEqMul, prod]
    exact ((hc.topA.mat61 (hc.comapBdL _)).trans (congrArg _ (hc.lowE _))).symm
  refine (antisymmBdEq T.d.toLaxHom zModIdentity.le).trans ?_
  change (APF.RMA.box (T.d.lmIff _) (T.d.lmIff _)) = _
  rw [e₁, e₂, ZApp.lmIff, ZApp.lmIff, ← coneE, split, boxMidEqL (σ.S.d.lmIff Φ.b), o.xId4 prVec2]
  rfl
set_option maxHeartbeats 1200000 in
/-- 选取T控制0 -/
theorem appBd: ∃ (T:MetDep K (evGL p)) (E:Ext (σ.S.rkBd (valEqOne7 p succInj)) T) (Q:SubFlag T.src.a),
    (∀ v ≠ 0, T.d.lmIff (Q.F v) = E.i'.lmIff ((σ.B.ofWt (BddWt.const l).prPr).F (zMod14 succInj v))) ∧
    (p^2+1)*radius (Q.F (e p 0))^2 ≤ mat54 (fun s => Q.F (ptVec s))^2 ∧
    (∀ G, Compatible σ.X G → Φ.AtTopH3 G 0 → G.IsBalancedAt 1 u → Q.AtTopH3 ((G.rkBd succInj).topNull E.i)) ∧
    ∀ z, cPair z ((l • σ.X).f 0) = 0 → cPair z ((l • σ.X).h 0) = 0 → 0 ≤ cPair z Φ.H₀ → 0 ≤ cPair z Φ.fromBlocksE → 0 ≤ cPair z u →
      0 ≤ cPair (E.i.lmIff z) (Q.F (e p 0)) := by
  obtain ⟨T, E, c, hc, statement_eq_proof_type, hd⟩ :=
    exExtSrc (σ.S.rkBd (valEqOne7 p succInj)) Φ.b (srcA l u) h.src3 Φ.filterIsClEq h.srcIdL
  obtain ⟨Q, hQ, -, star, -, hG⟩ := Φ.appBd σ.S.src.one (σ.evalRHId h.src2 Φ).1.le c hc fun g => by
    rw [← E.i.zModEq, Action.subAppEq, h.srcIdL]
  refine ⟨T, E, Q, fun v hvAux => ?_, star, fun G hc' hK hu => ?_, fun z hf hh h₀ h₁ h₂ => ?_⟩
  · obtain ⟨g, rfl⟩ := zModE3 hvAux
    rw [← Q.subgroupZMod_4 g _ (valNeZero3 0), T.d.zModEq, hQ, h.srcEqConst E hc hd, ← E.i'.zModEq, Action.subAppEq, addEqMod2 _ g 0]
  · obtain ⟨G', evalIff3, comapBd⟩ := hG G hK
    obtain ⟨kf, hMap⟩ := h.src5 hc' hK hu
    have efA:c.lmIff ((G.rkBd succInj).f 0) = E.i.lmIff ((G.rkBd succInj).f 0) := by rw [coeff10]; exact statement_eq_proof_type _ kf
    have submoduleGt_4:c.lmIff ((G.rkBd succInj).h 0) = E.i.lmIff ((G.rkBd succInj).h 0) := by rw [rkBd2]; exact statement_eq_proof_type _ hMap
    rwa [SubFlag.AtTopH3, IsBalancedAt, IsBalancedAt, evalIff3.1, evalIff3.2, efA, submoduleGt_4] at comapBd
  · obtain ⟨mulLeCast, h₃⟩ := h.srcBd hf hh h₁ h₂
    rw [hQ]
    refine le_trans (add_nonneg ?_ ?_) (matBd _ _ _)
    · rw [← statement_eq_proof_type z mulLeCast]
      exact h₀.trans (matBd10 c.toLaxHom _ _)
    · rwa [ZApp.lmIff, ZApp.lmIff, mat20]
end SrcSrc
end APF.ResGeo.PerfectSrc
end
end

/- P.M45347 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.PerfectSrc
open RMA CAT0
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime]
open PHM
/-- 用外延性得i=j -/
theorem iEqJ10 {G:Type} [Group G] {M N:FMS.{0} K} {a:Action G M} {b:Action G N} {i j:ZApp a b}
    (h: ∀ ι [Fintype ι] A, i.hom.app ι A = j.hom.app ι A):i = j := by
  obtain ⟨φ, _, _⟩ := i
  obtain ⟨ψ, _, _⟩ := j
  obtain rfl:φ = ψ := SMS.Hom.ext h
  rfl
/-- 选取函数l满足DenseRange -/
theorem dnsRangeGe (m:Measure ℝ) [IsFiniteMeasure m] :
    ∃ l:ℕ → ℝ≥0, DenseRange l ∧ ∀ n, LogbPr p m (l n) := by
  have dense:Dense {l:ℝ≥0 | LogbPr p m l} := dense_iff_exists_between.2 fun s t h => by
    obtain ⟨x, hx, h₁, h₂⟩ := (((ctbleGe (p := p) m).image NNReal.toReal).dense_compl ℝ).exists_between
      (NNReal.coe_lt_coe.2 h)
    lift x to ℝ≥0 using s.2.trans h₁.le
    exact ⟨x, by_contra fun hn => hx ⟨x, hn, rfl⟩, h₁, h₂⟩
  obtain ⟨t, sub, count, ht⟩ := dense.exists_countable_dense_subset
  obtain ⟨l, rfl⟩ := count.exists_eq_range ht.nonempty
  exact ⟨l, ht, fun n => sub ⟨n, rfl⟩⟩
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
/-- 改写得ExpSym Y P -/
theorem sqEqNonneg {σ:SrCan K p} {Y P γ δ} (hY:σ.SrcIffTgt Y γ) (hP:σ.SrcIffTgt P δ) (hc:Compatible Y P) (hu:P.IsStarExtremal)
    (h:ExpSym (σ.B.ofWt γ) (σ.B.ofWt δ)):ExpSym Y P := by
  refine ⟨hc, hu, (sq_eq_sq₀ (valNN _) dist_nonneg).1 ?_⟩
  change Y.S^2 = completionE Y P^2
  rw [σ.pow51 hY, ← σ.B.pow49 σ.S.tgt.one, h.eq, completionEqPow h.compat, completionEqPow hc, (hY.evalIff3.topBoxH hP.evalIff3 hc).2,
    hY.evalIff3.1, hP.evalIff3.1, ZCom.lmIff, ZCom.lmIff, matWithEq, matWithEq]
/-- 要求Over含X及coneMemNe -/
structure Over (σ τ:SrCan K p) (E:Ext σ.S τ.S):Prop where
  X:τ.X = σ.X.topNull E.i
  coneMemNe: ∀ γ, τ.B.ofWt γ = (σ.B.ofWt γ).topNull E.i'
omit [IsAlgClosed K] in
/-- 按定义得Over σ (σ.push E) E -/
theorem overPush (σ:SrCan K p) {T} (E:Ext σ.S T):Over σ (σ.push E) E :=
  ⟨rfl, σ.B.evalBdEq σ.S.tgt.one _⟩
omit [IsAlgClosed K] in
/-- 推出τ.SrcIffTgt (Y.topNull E.i) γ -/
theorem Over.hasAux {σ τ:SrCan K p} {E:Ext σ.S τ.S} (h:Over σ τ E) {Y γ} (hY:σ.SrcIffTgt Y γ) :
    τ.SrcIffTgt (Y.topNull E.i) γ :=
  ⟨h.X ▸ (iffMat E.i).2 hY.compat, h.coneMemNe γ ▸ E.nullH hY.evalIff3⟩
omit [IsAlgClosed K] in
/-- 选取Ω满足Over -/
theorem extE (s:ℕ → SrCan K p) (E: ∀ n, Ext (s n).S (s (n+1)).S)
    (h: ∀ n, Over (s n) (s (n+1)) (E n)) :
    ∃ (Ω:SrCan K p) (L: ∀ n, Ext (s n).S Ω.S), (∀ n, Over (s n) Ω (L n)) ∧
      ∀ n (Y:PHM (s n).S.src.a), (Y.topNull (E n).i).topNull (L (n+1)).i = Y.topNull (L n).i := by
  obtain ⟨T, L, hL⟩ := extEqApp (fun n => (s n).S) E
  have src: ∀ n (Y:PHM (s n).S.src.a), (Y.topNull (E n).i).topNull (L (n+1)).i = Y.topNull (L n).i := fun n Y =>
    congrArg Y.topNull (iEqJ10 (i := (E n).i.trans (L (n+1)).i) (hL n).1)
  have tgt: ∀ n (Y:PHM (s n).S.tgt.a), (Y.topNull (E n).i').topNull (L (n+1)).i' = Y.topNull (L n).i' := fun n Y =>
    congrArg Y.topNull (iEqJ10 (i := (E n).i'.trans (L (n+1)).i') (hL n).2)
  refine ⟨(s 0).push (L 0), L, fun n => ?_, src⟩
  induction n with
  | zero => exact overPush _ _
  | succ n ih => exact ⟨by rw [ih.X, (h n).X, src], fun γ => by rw [ih.coneMemNe, (h n).coneMemNe, tgt]⟩
end APF.ResGeo.PerfectSrc
end
end

/- P.M93305 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open PHM
namespace SrCan
variable (σ:SrCan K p)
/-- 要求存在γ满足各项条件 -/
def ConstX (G:PHM σ.S.src.a):Prop := ∃ (γ:BddWt (p := p)) (C:ℝ≥0), σ.SrcIffTgt G γ ∧ PHM.Le G (C • σ.X)
omit [IsAlgClosed K] in
/-- 化简得σ.ConstX σ.X -/
theorem constX:σ.ConstX σ.X :=
  ⟨.const 1, 1, by simpa only [PHM.xId5] using σ.const3 1, by rw [PHM.xId5]; exact Le.reflA _⟩
omit [IsAlgClosed K] in
/-- 构造push的见证 -/
theorem ConstX.push {σ:SrCan K p} {G} (h:σ.ConstX G) {T} (E:Ext σ.S T):(σ.push E).ConstX (G.topNull E.i) :=
  let ⟨γ, C, hasAux, le⟩ := h
  ⟨γ, C, hasAux.push E, evalBdEq2 E.i C σ.X ▸ le.topNull E.i⟩
omit [IsAlgClosed K] in
/-- 推出σ.evalE3.ConstX G.evalE3 -/
theorem ConstX.evalE3 {σ:SrCan K p} {G} (h:σ.ConstX G):σ.evalE3.ConstX G.evalE3 :=
  let ⟨γ, C, hasAux, le⟩ := h
  ⟨γ, C, hasAux.evalE3, evalE6 C σ.X ▸ le.evalE3⟩
omit [IsAlgClosed K] in
/-- 推出Compatible σ.X G -/
private theorem ConstX.topBoxH {σ:SrCan K p} {G} (h:σ.ConstX G):Compatible σ.X G :=
  let ⟨_, _, hasAux, _⟩ := h
  hasAux.compat
/-- 选取T满足Φ.AtTopH3 -/
private theorem exSgExt3 {l:ℝ≥0} (hl:LogbPr p σ.B.m l) :
    ∃ (T:MetDep K (evGL p)) (E:Ext σ.S T) (Φ:ZSig (l • σ.X.topNull E.i) 0), Φ.ValH E.i ∧
      T.d.lmIff Φ.fromBlocksE = (σ.push E).B.subMemL (BddWt.const l).smulPr (BddWt.const l).logbSmul 0 ∧
      ∀ G, σ.ConstX G → Φ.AtTopH3 (G.topNull E.i) 0 := by
  obtain ⟨T, E, Φ, good, subMemL⟩ := σ.valEqPush hl
  refine ⟨T, E, ?_⟩
  rw [← evalBdEq2]
  exact ⟨Φ, good, subMemL, fun G ⟨_, _, hasAux, le⟩ => σ.finSrc hl hasAux le E.i Φ good⟩
/-- 选取T控制0 -/
theorem matBd221 {l:ℝ≥0} (hl:LogbPr p σ.B.m l) :
    ∃ (T:MetDep K (evGL p)) (E:Ext σ.S T) (u:T.src.M.F),
      T.d.lmIff u = (σ.push E).B.subMemL (BddWt.const l).logbSmul (BddWt.const l).smulPr 0 ∧
      (∀ g, T.src.a.smul (valEqOne7 p succInj g) u = u) ∧ (σ.X.topNull E.i).IsBalancedAt 0 u ∧
      (∀ G, σ.ConstX G → (G.topNull E.i).IsBalancedAt 1 u) ∧
      ∀ A:σ.S.src.M.Sub Unit,
        (∀ v ψ, coordFn p 2 v = 0 → NZFS p ψ → ψ v ≠ 0 → L2F.PairingsAt (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ cPair (L2F.ofLatEl (E.i.hom.app Unit A)) u := by
  obtain ⟨T, E, Φ, good, subMemL, comapBd⟩ := σ.evalE3.exSgExt3 (l := l) (by rwa [SpectralRep.evalE19])
  have f_eq: ∀ (G:PHM σ.S.src.a) i, (G.evalE3.topNull E.i).f i = (G.topNull E.extRkBd.i).h i :=
    fun G i => congrArg E.i.lmIff (G.evalId i)
  have h_eq: ∀ (G:PHM σ.S.src.a) i, (G.evalE3.topNull E.i).h i = (G.topNull E.extRkBd.i).f i :=
    fun G i => congrArg E.i.lmIff (G.evalId3L i)
  refine ⟨T.rkBd (rankLeMinpoly p), E.extRkBd, Φ.fromBlocksE, ?_, fun g => ?_, ?_, fun G hG => ?_, fun A hA => ?_⟩
  · refine subMemL.trans ((boxMidEqL _ _).trans ?_)
    simp only [SpectralRep.subMemL, SpectralRep.evalBdEq, SpectralRep.evalId9L]
    exact congrArg₂ _ (congrArg E.i'.lmIff (evalId3L _ 0)) (congrArg E.i'.lmIff (evalId _ 0))
  · exact (congrArg (T.src.a.smul · Φ.fromBlocksE) (rangeEq succInj g)).trans (Φ.isAlgVarsEq _)
  · have o := PerfectInf.eqNeElim (σ.X.evalE3.topNull E.i) 0
    have h := o.stepA (ZSig.AtTopH3.zEqMat Φ (comapBd _ σ.constX.evalE3)).1
      (o.smulStep (o.smulStep o.constConst l) (((p:ℝ≥0)+1)/2))
    rw [IsBalancedAt, ← f_eq, ← h_eq]
    exact h.symm
  · have hc:Compatible (l • σ.X.evalE3.topNull E.i) (G.evalE3.topNull E.i) := by
      simpa only [PHM.xId5] using ((iffMat E.i).2 hG.evalE3.topBoxH).smul l 1
    rw [IsBalancedAt, ← f_eq, ← h_eq]
    exact (Φ.stepStep hc (comapBd _ hG.evalE3 2 le_rfl) 0).2.symm
  · have h := PerfectSrc.matNonneg16 Φ good (z := L2F.ofLatEl A) ?_ fun v hvAux h₂ => ?_
    · rwa [ZApp.lmIff, coneEqApp2] at h
    · rw [PHM.h, smulEqEq, matE2, nullEq2, ZApp.lmIff, ZApp.lmIff, mat20, ← PHM.h, evalId3L,
        (PerfectSrc.mat268 σ.X hA (valNeZero3 0) (by simp)).1, mul_zero]
    · rw [nullEq, matE2, nullEq3, ZApp.lmIff, ZApp.lmIff, mat20, evalId12L, (PerfectSrc.mat268 σ.X hA hvAux h₂).2,
        mul_zero]
/-- 选取T控制0 -/
theorem appBd {l:ℝ≥0} (hl:LogbPr p σ.B.m l) :
    ∃ (T:MetDep K (evGL p)) (E:Ext σ.S T) (Q:SubFlag T.src.a),
      (∀ v ≠ 0, T.d.lmIff (Q.F v) = ((σ.push E).B.ofWt (BddWt.const l).prPr).F v) ∧
      (p^2+1)*radius (Q.F (e p 0))^2 ≤ mat54 (fun s => Q.F (ptVec s))^2 ∧
      (∀ G, σ.ConstX G → Q.AtTopH3 (G.topNull E.i)) ∧
      ∀ A:σ.S.src.M.Sub Unit,
        (∀ v ψ, coordFn p 1 v = 0 → NZFS p ψ → ψ v ≠ 0 → L2F.PairingsAt (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ cPair (L2F.ofLatEl (E.i.hom.app Unit A)) (Q.F (e p 0)) := by
  obtain ⟨T₀, ⟨sh⟩⟩ := logBd8 succInj σ.S
  obtain ⟨T₁, E₁, u, mulSumProdUnivTwo, fixed, kX, cover2, pos⟩ := (σ.push sh.E).matBd221 (l := l) (by rwa [SpectralRep.evalIdEq])
  obtain ⟨T₂, E₂, Φ, good, fromBlocksE, comapBd⟩ := ((σ.push sh.E).push E₁).exSgExt3 (l := l)
    (by rwa [SpectralRep.evalIdEq, SpectralRep.evalIdEq])
  have link:PerfectSrc.SrcSrc (((σ.push sh.E).push E₁).push E₂) l Φ (E₂.i.lmIff u) := by
    refine ⟨by rwa [SpectralRep.evalIdEq, SpectralRep.evalIdEq, SpectralRep.evalIdEq], fromBlocksE, ?_, fun g => ?_,
      (cone4 _ _).2 kX⟩
    · refine (E₂.comm u).trans ((congrArg _ mulSumProdUnivTwo).trans ((coneE _ _ _ _).trans ?_))
      simp only [SpectralRep.subMemL, SpectralRep.evalBdEq]
      rfl
    · exact (E₂.i.zModEq _ u).symm.trans (congrArg _ (fixed g))
  obtain ⟨T, E₃, Q, line, star, hG, hz⟩ := link.appBd
  refine ⟨T, (sh.E'.trans ((E₁.trans E₂).rkBd _)).trans E₃, Q, fun v hvAux => ?_, star, fun G succLeOfLtLtOfNeMem => ?_,
    fun A hA => ?_⟩
  · rw [line v hvAux]
    simp only [SpectralRep.evalBdEq]
    exact congrArg (fun x => E₃.i'.lmIff (E₂.i'.lmIff (E₁.i'.lmIff x))) ((sh.eqvRkBd _).F hvAux).symm
  · have hPush2 := (succLeOfLtLtOfNeMem.push sh.E).push E₁
    have h := hG _ (hPush2.push E₂).topBoxH (comapBd _ hPush2) ((cone4 _ _).2 (cover2 _ (succLeOfLtLtOfNeMem.push sh.E)))
    let j (x:T₀.src.M.F):T.src.M.F := E₃.i.lmIff (E₂.i.lmIff (E₁.i.lmIff x))
    have move (z):L2F.stepCan (j ((G.topNull sh.E'.i).f 0)) (j ((G.topNull sh.E'.i).h 0)) z =
        L2F.stepCan (j (((G.topNull sh.E.i).rkBd succInj).f 0)) (j (((G.topNull sh.E.i).rkBd succInj).h 0)) z := by
      rw [(sh.comapMap2 G).1, (sh.comapMap2 G).2]
    exact ⟨(move _).mpr h.1, (move _).mpr h.2⟩
  · have hA₀ := sh.appA2 σ.X 1 A hA
    set A₀ := sh.E'.i.hom.app Unit A
    have zero := fun v hvAux h₂ => PerfectSrc.mat268 (σ.X.topNull sh.E.i) hA₀ (v := v) hvAux h₂
    have hF: ∀ v ≠ 0, coordFn p 2 v = 0 → cPair (E₂.i.lmIff (E₁.i.lmIff (L2F.ofLatEl A₀)))
        ((l • ((σ.X.topNull sh.E.i).topNull E₁.i).topNull E₂.i).F v) = 0 := fun v hvAux h₂ => by
      rw [nullEq, matE2, nullEq3, nullEq3]
      simp only [ZApp.lmIff, mat20]
      rw [(zero v hvAux h₂).1, mul_zero]
    have hH:cPair (E₂.i.lmIff (E₁.i.lmIff (L2F.ofLatEl A₀))) ((l • ((σ.X.topNull sh.E.i).topNull E₁.i).topNull E₂.i).h 0) = 0 := by
      rw [PHM.h, smulEqEq, matE2, nullEq2, nullEq2]
      simp only [ZApp.lmIff, mat20]
      rw [← finsuppLapply3, (zero _ (valNeZero3 0) (by simp)).2, mul_zero]
    have h := hz _ (hF _ (valNeZero3 0) (by simp)) hH (PerfectSrc.matNonneg19 Φ good hH hF zero_ne_one) (PerfectSrc.matNonneg16 Φ good hH hF)
      ((pos A₀ hA₀).trans_eq ((mat20 _ _ _ _).trans (congrArg (cPair · u) (coneEqApp2 _ _ A₀))).symm)
    simp only [ZApp.lmIff, coneEqApp2] at h
    exact h
/-- 选取T满足Compatible -/
theorem exSgExt2 {l:ℝ≥0} (hl:LogbPr p σ.B.m l) :
    ∃ (T:MetDep K (evGL p)) (E:Ext σ.S T) (P:PHM T.src.a), (σ.push E).SrcIffTgt P (BddWt.const l).prPr ∧
      ExpSym (l • σ.X.topNull E.i) P ∧ ∀ G, σ.ConstX G → Compatible (G.topNull E.i) P := by
  set c:BddWt (p := p) := (BddWt.const l).prPr
  obtain ⟨T₁, E₁, R, hEvalAppBd2, -, hEvalBd, -⟩ := σ.evalE3.appBd (l := l) (by rwa [SpectralRep.evalE19])
  obtain ⟨T, E₂, Q, hStarPos, star, hStarPos_2, pos⟩ := (σ.push E₁.extRkBd).appBd (l := l) (by rwa [SpectralRep.evalIdEq])
  obtain ⟨Q', hQ'⟩ := PerfectSrc.exSmulEqMean R E₂.i.extRkBd
  set τ := σ.push (E₁.extRkBd.trans E₂)
  have coneMemNe:τ.B.ofWt c = ((σ.B.ofWt c).topNull E₁.extRkBd.i').topNull E₂.i' := (PerfectSrc.overPush σ _).coneMemNe c
  have hSrc:T.d.lmIff (Q.F (e p 0)) = (τ.B.ofWt c).f 0 := by
    rw [hStarPos _ (valNeZero3 0), coneMemNe]
    simp only [SpectralRep.evalBdEq]
    rfl
  have hSrc_2: ∀ i, T.d.lmIff (Q'.F (e p i)) = (τ.B.ofWt c).h i := fun i => by
    refine (congrArg _ (hQ' _)).trans ((E₂.comm _).trans ((congrArg _ (hEvalAppBd2 _ (valNeZero3 i))).trans ?_))
    simp only [coneMemNe, SpectralRep.evalBdEq, SpectralRep.evalId9L]
    exact congrArg (fun x => E₂.i'.lmIff (E₁.i'.lmIff x)) (evalId _ i)
  have hSrc_3: ∀ G, σ.ConstX G → ∀ i ≤ 1, (G.topNull E₁.extRkBd.i).IsBalancedAt 0 (R.F (e p i)) := fun G hG i hi => by
    have h := hEvalBd _ hG.evalE3
    rw [SubFlag.AtTopH3, IsBalancedAt, IsBalancedAt, f, PHM.h, nullEq3, nullEq2, ← f, ← PHM.h, evalId, evalId3L] at h
    interval_cases i
    exacts [h.1.symm, h.2.symm]
  have topA:L2F.IsOpp (Q.F (e p 0)) (Q'.F (e p 0)) :=
    matMatBd T.d.toLaxHom (x := Q.F _) (y := Q'.F _)
      ((congrArg₂ L2F.IsOpp hSrc (hSrc_2 0)).mpr (τ.B.ofWt c).antipodal)
  have suppE:cPair (Q.F (e p 0)) (Q'.F (e p 1)) = 0 := by
    refine le_antisymm ((matBd10 T.d.toLaxHom _ _).trans_eq ?_) ?_
    · exact (congrArg₂ cPair hSrc (hSrc_2 1)).trans (τ.B.ofWt c).conePairing_F_H_eq_zero
    · rw [matE, hQ']
      exact PerfectSrc.matNonneg11 Q.mean fun t => pos ((R.F (e p 1)).step t) fun v ψ hvAux hψ h =>
        PerfectSrc.actSmulEq _ (PerfectSrc.sgModEq2 R) (hSrc_3 _ σ.constX 1 le_rfl) hvAux hψ h t
  obtain ⟨P, hF, hH⟩ := exIteEqLeft Q Q' topA suppE
  have hh: ∀ i, P.h i = Q'.F (e p i) := fun i => by rw [PHM.h, hH _ (evMono i), injMono]
  have compat: ∀ G, σ.ConstX G → Compatible (G.topNull (E₁.extRkBd.trans E₂).i) P := fun G hG => by
    refine (hQA (fun i => hF _) hh (hStarPos_2 _ (hG.push E₁.extRkBd)) ?_).symm
    rw [SubFlag.AtTopH3, IsBalancedAt, IsBalancedAt, evalId, evalId3L, hQ', hQ']
    exact ⟨((cone4 _ _).2 (hSrc_3 G hG 0 zero_le_one)).symm, ((cone4 _ _).2 (hSrc_3 G hG 1 le_rfl)).symm⟩
  have hasAux:τ.SrcIffTgt P c := ⟨compat _ σ.constX, by rw [← hSrc, f, hF], by rw [← hSrc_2, hh]⟩
  refine ⟨T, E₁.extRkBd.trans E₂, P, hasAux, PerfectSrc.sqEqNonneg (τ.const3 l) hasAux ?_ ?_ (τ.B.unusedSubMem T.tgt.one _), compat⟩
  · simpa only [PHM.xId5] using hasAux.compat.smul l 1
  · refine redNull T.src.one ?_
    simpa only [eval4, oneInfty3, f, hF, mat54] using star
omit [IsAlgClosed K] in
/-- 推出τ.ConstX (G.topNull E.i) -/
private theorem ConstX.over {σ τ:SrCan K p} {E:Ext σ.S τ.S} (o:PerfectSrc.Over σ τ E) {G} (h:σ.ConstX G) :
    τ.ConstX (G.topNull E.i) :=
  let ⟨γ, C, hasAux, le⟩ := h
  ⟨γ, C, o.hasAux hasAux, o.X ▸ evalBdEq2 E.i C σ.X ▸ le.topNull E.i⟩
/-- 选取函数s满足Compatible -/
private theorem exExtSrc2 (l:ℕ → ℝ≥0) (hl: ∀ n, LogbPr p σ.B.m (l n)) :
    ∃ (s:ℕ → SrCan K p) (E: ∀ n, Ext (s n).S (s (n+1)).S) (P: ∀ n, PHM (s (n+1)).S.src.a),
      s 0 = σ ∧ ∀ n, PerfectSrc.Over (s n) (s (n+1)) (E n) ∧ (s (n+1)).SrcIffTgt (P n) (BddWt.const (l n)).prPr ∧
        ExpSym (l n • (s (n+1)).X) (P n) ∧ ∀ G, (s n).ConstX G → Compatible (G.topNull (E n).i) (P n) := by
  choose T E P hP using fun (n:ℕ) (τ:{τ:SrCan K p // τ.B.m = σ.B.m}) => τ.1.exSgExt2 (τ.2 ▸ hl n)
  let s:ℕ → {τ:SrCan K p // τ.B.m = σ.B.m} :=
    Nat.rec ⟨σ, rfl⟩ fun n τ => ⟨τ.1.push (E n τ), (τ.1.B.evalIdEq τ.1.S.tgt.one _).trans τ.2⟩
  exact ⟨fun n => (s n).1, fun n => E n (s n), fun n => P n (s n), rfl, fun n => ⟨PerfectSrc.overPush _ _, hP n (s n)⟩⟩
/-- 选取Ω满足PerfectSrc.Over -/
private theorem exExtSrc3 (l:ℕ → ℝ≥0) (hl: ∀ n, LogbPr p σ.B.m (l n)) :
    ∃ (Ω:SrCan K p) (E:Ext σ.S Ω.S) (P:ℕ → PHM Ω.S.src.a), PerfectSrc.Over σ Ω E ∧
      (∀ n, Ω.SrcIffTgt (P n) (BddWt.const (l n)).prPr ∧ ExpSym (l n • Ω.X) (P n)) ∧ ∀ m n, Compatible (P m) (P n) := by
  obtain ⟨s, E, P, rfl, h⟩ := σ.exExtSrc2 l hl
  obtain ⟨Ω, L, lim, comm⟩ := PerfectSrc.extE s E fun n => (h n).1
  have succLeOfLtLtOfNeMem: ∀ m n, m+1 ≤ n → ∃ G, (s n).ConstX G ∧ G.topNull (L n).i = (P m).topNull (L (m+1)).i := fun m n hn => by
    induction n, hn using Nat.le_induction with
    | base =>
      exact ⟨P m, ⟨_, p*l m, (h m).2.1,
        PHM.mul29 p (l m) (s (m+1)).X ▸ ((h m).2.2.1.le (s (m+1)).S.src.one).2⟩, rfl⟩
    | succ n _ ih =>
      obtain ⟨G, hG, e⟩ := ih
      exact ⟨_, hG.over (h n).1, (comm n G).trans e⟩
  have hSuppMem: ∀ m n, m < n → Compatible ((P m).topNull (L (m+1)).i) ((P n).topNull (L (n+1)).i) := fun m n hn => by
    obtain ⟨G, hG, e⟩ := succLeOfLtLtOfNeMem m n hn
    rw [← e, ← comm]
    exact (iffMat _).2 ((h n).2.2.2 G hG)
  refine ⟨Ω, L 0, fun n => (P n).topNull (L (n+1)).i, lim 0, fun n => ⟨(lim _).hasAux (h n).2.1, ?_⟩, fun m n => ?_⟩
  · rw [(lim (n+1)).X, ← evalBdEq2]
    exact (h n).2.2.1.nullH (s (n+1)).S.src.one (null7 _ _) (null7 _ _)
  · rcases lt_trichotomy m n with hn | rfl | hn
    exacts [hSuppMem m n hn, topSmul _, (hSuppMem n m hn).symm]
/-- 选取T满足Nonempty -/
theorem exSgExt: ∃ (T:MetDep K (evGL p)) (E:Ext σ.S T), Nonempty (DenseDenseBaseToNNRealCoeData (σ.X.topNull E.i)) := by
  have := σ.B.fin
  obtain ⟨l, dense, hl⟩ := PerfectSrc.dnsRangeGe (p := p) σ.B.m
  obtain ⟨Ω, E, P, lim, h, compat⟩ := σ.exExtSrc3 l hl
  have idx: ∀ t ∈ Set.range l, l (Function.invFun l t) = t := fun t ht => Function.invFun_eq ht
  refine ⟨Ω.S, E, lim.X ▸ ⟨⟨Set.range l, dense, fun t => P (Function.invFun l t), fun t ht => ?_,
    fun t _ => (h _).1.compat, fun _ _ _ _ => compat _ _, fun t ht t' ht' h₀ h₁ h₂ => ?_⟩⟩⟩
  · simpa only [idx t ht] using (h (Function.invFun l t)).2
  ·
    refine (PerfectSrc.sqEqNonneg (h _).1 (h _).1 (compat _ _) (h _).2.placeA ?_).le Ω.S.src.one
    rw [idx t ht, idx t' ht']
    exact Ω.B.constA7 Ω.S.tgt.one h₀ h₁ h₂
end SrCan
end APF.ResGeo
end
end

/- P.M79838 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N:FMS.{0} K} {a:Action (evGL p) M} {b:Action (evGL p) N}
/-- 点与超平面中SpectralRep非空 -/
theorem msEqIoc [IsAlgClosed K] (hM:M.mass = 1) (X:PHM a):Nonempty (SpectralRep X) := by
  obtain ⟨O', d, X', h, ⟨B⟩⟩ := exNull4 ⟨M, a, hM⟩ X
  obtain ⟨T, E, ⟨P⟩⟩ := SrCan.exSgExt ⟨⟨⟨M, a, hM⟩, O', d⟩, X, X', h, B⟩
  obtain ⟨B'⟩ := P.outPr T.src.one
  exact B'.szBd hM E.i X
end APF.ResGeo
end
end

/- P.M17649 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
namespace mvPS6
/-- 由单调性，将mono化为积 -/
lemma monoEqSm (i:ℕ) (σ:SignType) (h:ℤ):mono i (σ, h) = (σ:sm3)*mono i (1, h) := by
  rcases σ with _ | _ | _ <;> simp [mono]
/-- 由单调性，将mono值化为σ:sm3 -/
lemma monoEqSm2 (i:ℕ) (σ:SignType):mono i (σ, 0) = (σ:sm3) := by
  rw [monoEqSm, mono, Finsupp.single_zero]; exact mul_one _
/-- 由单调性得mono i (0,h)=0 -/
lemma monoEqZero (i:ℕ) (h:ℤ):mono i (0, h) = 0 := by simp [mono]
/-- 分类，将mono化为积 -/
lemma mono4 (i:ℕ) (p:Prop) {_:Decidable p} (a:SignType × ℤ) :
    mono i (if p then a else (0, 0)) = adjTop p*mono i a := by
  by_cases h:p <;> simp [h, monoEqZero]
/-- 定义SmMono -/
def SmMono (V:Val) (i:ℕ) {κ:Type} (ψ:(κ → F) → SignType × ℤ):Prop :=
  ∀ (ι:Type) [Nonempty ι] (g:(ι → F) → κ → F), (∀ k, CompH (g · k)) → sm14 1 fun x => mono i (ψ (g x))
/-- FinAttribute含κ及fin -/
structure FinAttribute where
  κ:Type
  [fin:Fintype κ]
  ψ:(κ → F) → SignType × ℤ
/-- 实现projectionType61实例 -/
instance gi597x34x0:projectionType61 @FinAttribute.fin := @FinAttribute.fin
/-- 选取φ控制绝对值 -/
lemma exCardMid {M:Type} [Fintype M] [Nonempty M] (hM:card M ≤ 256) (T:M → FinAttribute) {a R:ℕ}
    (ha: ∀ m, card (T m).κ ≤ a) (hR: ∀ m y, |((T m).ψ y).2| ≤ R) :
    ∃ φ:(Fin (a+8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧
      ∀ (V:Val) (i:ℕ), V.SrcIffTgt i φ → ∀ m, SmMono V i (T m).ψ := by
  obtain ⟨selA⟩:Nonempty (M ↪ (Fin 8 → F)) := Function.Embedding.nonempty_of_card_le (by simpa using hM)
  have e: ∀ m, (T m).κ ↪ Fin a := fun m =>
    (Function.Embedding.nonempty_of_card_le (by simpa using ha m)).some
  obtain ⟨dec, hd⟩: ∃ dec:(Fin 8 → F) → M, ∀ m, dec (selA m) = m := ⟨_, Function.leftInverse_invFun selA.injective⟩
  refine ⟨fun y => (T (dec fun k => y (Fin.natAdd a k))).ψ fun k => y (Fin.castAdd 8 (e _ k)), fun y => hR _ _,
    fun V i hV m ι _ g hg => ?_⟩
  refine sm40 (sm14.matEqEval hV (g := fun x => Fin.append (Function.extend (e m) (g x) 0) (selA m)) fun k => ?_)
    fun x => ?_
  · induction k using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
    · simp only [Function.extend_def]
      exact CompH.diteTrueFalseGt (fun _ => hg _) fun _ => CompH.const _
    · exact CompH.const _
  · have key: ∀ m', m' = m → (T m).ψ (g x) = (T m').ψ fun k =>
        Fin.append (Function.extend (e m) (g x) 0) (selA m) (Fin.castAdd 8 (e m' k)) := by
      rintro _ rfl
      simp only [Fin.append_left, (e _).injective.extend_apply]
    exact congrArg _ (key _ (by simp only [Fin.append_right, hd]))
/-- 按条件分段定义evalNeEqSm -/
def evalNeEqSm {sa5 E:Type} (f:(sa5 → F) → E → F) (y:sa5 ⊕ E → F):SignType × ℤ :=
  if (fun k => y (.inr k)) = f fun k => y (.inl k) then (1, 0) else (0, 0)
/-- 分类得(evalNeEqSm f y).2=0 -/
lemma valEqZero251 {sa5 E:Type} (f:(sa5 → F) → E → F) (y:sa5 ⊕ E → F):(evalNeEqSm f y).2 = 0 := by
  unfold evalNeEqSm; split_ifs <;> rfl
/-- 将mono值化为adjTop (a=f c) -/
lemma mono11 {sa5 E:Type} (i:ℕ) (f:(sa5 → F) → E → F) (c:sa5 → F) (a:E → F) :
    mono i (evalNeEqSm f (Sum.elim c a)) = adjTop (a = f c) :=
  (mono4 ..).trans (by rw [monoEqSm2]; exact mul_one _)
variable [V:Val] {ι sa5 E Bl J:Type} {s i:ℕ}
/-- 逐项传递sm14条件 -/
lemma smGtElim [Nonempty ι] [Fintype Bl] [Fintype E] {f:(sa5 → F) → E → F} (hf:SmMono V i (evalNeEqSm f))
    {cd:(ι → F) → Bl → sa5 → F} (hc: ∀ b k, CompH (cd · b k)) {Φ:(ι ⊕ Bl × E → F) → sm3} (h:sm14 s Φ) :
    sm14 (card (Bl × E)+(card Bl+s)) fun x => Φ (Sum.elim x fun p => f (cd x p.1) p.2) := by
  have h1 := smGtProd fun b:Bl => hf (ι ⊕ Bl × E)
    (fun x => Sum.elim (cd (fun j => x (.inl j)) b) fun k => x (.inr (b, k)))
    (by rintro (k | k); exacts [(hc b k).suppAlg Sum.inl, CompH.exHt _])
  refine sm40 (sm27 (smCard (h1.mul h)) (by simp)) fun x => ?_
  simp only [mono11, Sum.elim_inl, Sum.elim_inr, prodId]
  rw [← sum4 (fun p:Bl × E => f (cd x p.1) p.2) fun a => Φ (Sum.elim x a)]
  refine sum_congr rfl fun a _ => ?_
  simp only [funext_iff, Prod.forall]
/-- 构造sm14所需见证 -/
lemma smGt17 [Nonempty ι] [Fintype J] {a:(ι → F) → J → F} (ha: ∀ j, CompH (a · j)) (Q:ℕ → Prop) :
    sm14 (4000*(card J+1)) fun x => adjTop (Q (wt (a x))) := by
  have h1:card J < 2^(Nat.log 2 (card J)+1) := Nat.lt_pow_succ_log_self one_lt_two _
  have h2:2^(Nat.log 2 (card J)+1) ≤ 2*card J+2 := by
    rcases (card J).eq_zero_or_pos with h | h
    · simp [h]
    · have := Nat.pow_log_le_self 2 h.ne'
      rw [pow_succ]; omega
  have h3:Nat.log 2 (card J) ≤ card J := Nat.log_le_self _ _
  generalize Nat.log 2 (card J) = l at h1 h2 h3
  refine sm27 (smGt6 (smGt3 (smGt15 (w := l+1) (fun j => (ha j).suppAlg Sum.inl) fun k => CompH.exHt (.inr k))
    (smCard3 (fun k => CompH.exHt (.inr k)) fun o => adjTop (Q (fldNorm o)))) (fun x => valLeOne (l+1) (wt (a x))) fun x o => ?_)
    (by simp only [Fintype.card_fin]; omega)
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun h => ⟨aId2 h.1, h.1 ▸ h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  have:fldNorm (valLeOne (l+1) (wt (a x))) = wt (a x) := kId ((card_le_univ _).trans_lt h1)
  exact ⟨this, this.symm ▸ h⟩
/-- 用幂律证整数运算验证sm14 -/
lemma smGtOut [Fintype J] {O:Type} {N σ:ℕ} (ε:O ≃ Fin N) {act val:(ι → F) → J → F}
    {out:(ι → F) → O → F} (h:card J+N ≤ 2^σ) (ha: ∀ j, CompH (act · j)) (hvAux: ∀ j, CompH (val · j))
    (ho: ∀ j, CompH (out · j)):sm14 (10^5*(card J+N)*(σ+2)^3) fun x =>
      adjTop (∀ o, out x o = smGtAct (act x · = 1) (val x) (ε o)) := by
  refine sm40 (sm27 (actMat2 ι J Unit σ N act (fun x j _ => val x j) (fun x k _ => out x (ε.symm k)) h ha
    (fun j _ => hvAux j) fun j _ => ho _) ?_) fun x => propextExactsEq ?_
  · rw [pow_succ' (σ+2) 2]
    rw [mul_assoc (10^5*(card J+N)), Fintype.card_unit]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2))
  · simp only [funext_iff, unfoldExtendIffEq, ε.surjective.forall, Equiv.symm_apply_apply, forall_const]
omit V in
/-- 展开得smGtAct (a ·=1) v n=0 -/
lemma valEqZero265 [Fintype J] {a:J → F} {n:ℕ} (h:wt a ≤ n) (v:J → F):smGtAct (a · = 1) v n = 0 :=
  @valEqZero180 _ _ _ _ _ _ _ (by unfold wt at h; convert h)
omit V in
/-- 用量化式刻画smGtAct -/
lemma iffTransLe [Fintype J] {O:Type} {N:ℕ} (ε:O ≃ Fin N) {a:J → F} (hS:wt a ≤ N) (v v':J → F) :
    (∀ o, smGtAct (a · = 1) v (ε o) = smGtAct (a · = 1) v' (ε o)) ↔ ∀ j, a j = 1 → v j = v' j := by
  refine ⟨fun h j hj => ?_, fun h o => by rw [@unfoldExactsEq2 _ _ (a · = 1) _ _ h]⟩
  have := h (ε.symm ⟨rkLeMinpoly (a · = 1) j, (@cardLtFinLt _ _ (a · = 1) _ hj).trans_le (by unfold wt at hS; convert hS)⟩)
  simpa only [Equiv.apply_symm_apply, @difPosNegEq _ _ _ _ (a · = 1) _ _ hj] using this
end mvPS6
end
end APF.DCB
end

/- P.M21355 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
namespace mvPS6
/-- 核对ch.elim与condA2 v' b相等 -/
def SmBind (ch:Option Bool) (v v':Fin 4):Prop := ch.elim True fun b => condA2 v b = condA2 v' b
/-- 要求d v e=d v' e -/
def MaskH {E:Type} (m:Option Bool → E → F) (d:Fin 4 → E → F):Prop :=
  ∀ ch e, m ch e = 1 → ∀ v v', SmBind ch v v' → d v e = d v' e
/-- MaskedModel含mask及flag -/
structure MaskedModel (St E mid6 Y:Type) where
  mask:St → Option Bool → E → F
  flag:St → mid6 → F
  τ:Fin 4 → St → (Y → F) → (E → F) → SignType × ℤ
namespace MaskedModel
variable {St sg42 E mid6 Y Bl sa5 ι:Type} [Fintype E] [Fintype Bl] [Fintype mid6] (S:MaskedModel St E mid6 Y)
/-- 用有限和定义term -/
def term (i:ℕ) (st:St) (x:Fin 4 → Y → F):sm3 :=
  ∑ d:Fin 4 → E → F, adjTop (MaskH (S.mask st) d) * ∏ v, mono i (S.τ v st (x v) (d v))
/-- 要求二进循环中传递Q条件 -/
def IsAlgSubrCond (Q:mid6 → ℕ → Prop) (st:Bl → St):Prop := ∀ k, Q k (wt fun b => S.flag (st b) k)
/-- 用求和定义matNeAbs -/
def matNeAbs [Fintype St] (i:ℕ) (Q:mid6 → ℕ → Prop) (x:Bl → Fin 4 → Y → F):sm3 :=
  ∑ st:Bl → St, adjTop (S.IsAlgSubrCond Q st) * ∏ b, S.term i (st b) (x b)
/-- 取值为S.mask (st p.1) ch p.2 -/
def maskSm (st:Bl → St) (ch:Option Bool) (p:Bl × E):F := S.mask (st p.1) ch p.2
/-- 取二进循环中的连乘 -/
def trdegEqCardinal (i:ℕ) (v:Fin 4) (st:Bl → St) (x:Bl → Y → F) (d:Bl × E → F):sm3 :=
  ∏ b, mono i (S.τ v (st b) (x b) fun e => d (b, e))
omit [Fintype mid6] in
/-- 逐项，将权重展开为求和 -/
lemma maskEqMask (st:Bl → St) (ch):wt (S.maskSm st ch) = ∑ b, wt (S.mask (st b) ch) := by
  rw [wt, card_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun b _ => (card_filter ..).symm
omit [Fintype mid6] in
/-- 由同余性证F对积的封闭性 -/
lemma termSm (i:ℕ) (st:Bl → St) (x:Bl → Fin 4 → Y → F): ∏ b, S.term i (st b) (x b) =
    ∑ d:Fin 4 → Bl × E → F, adjTop (MaskH (S.maskSm st) d) * ∏ v, S.trdegEqCardinal i v st (x · v) (d v) := by
  simp only [term, ← sum8]
  refine Fintype.sum_equiv ⟨fun a v p => a p.1 v p.2, fun d b v e => d v (b, e), fun _ => rfl, fun _ => rfl⟩ _ _
    fun a => ?_
  rw [prod_mul_distrib, prodId, prod_comm]
  refine congrArg₂ _ (propextExactsEq ?_) rfl
  exact ⟨fun h ch p => h p.1 ch p.2, fun h b ch e => h ch (b, e)⟩
/-- 由c和c构造encodeBd2 -/
def encodeBd2 (enc:St → sg42) (dec:sg42 → St):MaskedModel sg42 E mid6 Y where
  mask c := S.mask (dec c)
  flag c := S.flag (dec c)
  τ v c x d := if enc (dec c) = c then S.τ v (dec c) x d else (0, 0)
omit [Fintype mid6] in
/-- 将matNeAbs写作S.matNeAbs值 -/
lemma encodeBdE [Fintype St] [Fintype sg42] {enc:St → sg42} {dec:sg42 → St} (h: ∀ st, dec (enc st) = st) (i Q)
    (x:Bl → Fin 4 → Y → F):(S.encodeBd2 enc dec).matNeAbs i Q x = S.matNeAbs i Q x := by
  refine (Fintype.sum_of_injective (fun st b => enc (st b)) (fun a a' e => funext fun b => ?_) _ _
    (fun c hc => ?_) fun st => ?_).symm
  · rw [← h (a b), ← h (a' b)]; exact congrArg dec (congrFun e b)
  · obtain ⟨b, hb⟩: ∃ b, enc (dec (c b)) ≠ c b := by
      by_contra hh
      exact hc ⟨fun b => dec (c b), funext fun b => by_contra fun k => hh ⟨b, k⟩⟩
    rw [prod_eq_zero (mem_univ b), mul_zero]
    simp [term, encodeBd2, hb, monoEqZero]
  · simp only [IsAlgSubrCond, term, encodeBd2, h, ite_true]
/-- 由S.τ构造signType3 -/
def signType3 (S:MaskedModel (sa5 → F) E mid6 Y) (v:Fin 4) (y:sa5 ⊕ Y ⊕ E → F):SignType × ℤ :=
  S.τ v (fun k => y (.inl k)) (fun k => y (.inr (.inl k))) fun k => y (.inr (.inr k))
/-- 要求MidMask含mask及flag -/
structure MidMask (S:MaskedModel (sa5 → F) E mid6 Y) (V:Val) (i:ℕ):Prop where
  mask: ∀ ch, SmMono V i (evalNeEqSm fun c => S.mask c ch)
  flag:SmMono V i (evalNeEqSm S.flag)
  τ: ∀ v, SmMono V i (S.signType3 v)
/-- 选取φ控制绝对值 -/
lemma rkEqVal [Fintype sa5] [Fintype Y] (S:MaskedModel (sa5 → F) E mid6 Y) {a R:ℕ} (h1:card sa5+card mid6 ≤ a)
    (h2:card sa5+(card Y+card E) ≤ a) (hR: ∀ v c x d, |(S.τ v c x d).2| ≤ R) :
    ∃ φ:(Fin (a+8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧ ∀ V i, V.SrcIffTgt i φ → S.MidMask V i := by
  obtain ⟨φ, k1A, k2A⟩ := exCardMid (M := Option Bool ⊕ Unit ⊕ Fin 4) (by simp)
    (Sum.elim (fun ch => ⟨_, evalNeEqSm fun c => S.mask c ch⟩) (Sum.elim (fun _ => ⟨_, evalNeEqSm S.flag⟩) fun v => ⟨_, S.signType3 v⟩))
    (a := a) (R := R) (by
      rintro (m | m | m)
      · exact (Fintype.card_sum.trans_le (by omega):card (sa5 ⊕ E) ≤ a)
      · exact (Fintype.card_sum.trans_le h1:card (sa5 ⊕ mid6) ≤ a)
      · exact (by simpa using h2:card (sa5 ⊕ Y ⊕ E) ≤ a)) (by
      rintro (m | m | m) y
      · exact (congrArg abs (valEqZero251 _ y)).trans_le (by simp)
      · exact (congrArg abs (valEqZero251 _ y)).trans_le (by simp)
      · exact hR ..)
  exact ⟨φ, k1A, fun V i h => ⟨fun ch => k2A V i h (.inl ch), k2A V i h (.inr (.inl ())),
    fun v => k2A V i h (.inr (.inr v))⟩⟩
section maskA
variable [V:Val] {S:MaskedModel (sa5 → F) E mid6 Y} {i:ℕ} [Nonempty ι] {cd:(ι → F) → Bl → sa5 → F}
omit [Fintype E] in
/-- 改写证多项式估算验证sm14 -/
lemma smGt22 (hS:S.MidMask V i) (hc: ∀ b k, CompH (cd · b k)) (Q:mid6 → ℕ → Prop) :
    sm14 (5000*(card mid6+1)*(card Bl+1)) fun x => adjTop (S.IsAlgSubrCond Q (cd x)) := by
  refine sm27 (smGtElim hS.flag hc (smGt fun k:mid6 => smGt17 (a := fun x b => x (.inr (b, k)))
    (fun b => CompH.exHt _) (Q k))) ?_
  rw [Fintype.card_prod]
  nlinarith [Nat.zero_le (card Bl*card mid6)]
omit [Fintype E] [Fintype mid6] in
/-- 化简验证sm14 -/
lemma smGt34 (hS:S.MidMask V i) (hc: ∀ b k, CompH (cd · b k)) (v:Fin 4) {y:(ι → F) → Bl → Y → F}
    (hy: ∀ b k, CompH (y · b k)) {d:(ι → F) → Bl × E → F} (hd: ∀ p, CompH (d · p)) :
    sm14 (card Bl) fun x => S.trdegEqCardinal i v (cd x) (y x) (d x) :=
  sm27 (smGtProd fun b => hS.τ v ι (fun x => Sum.elim (cd x b) (Sum.elim (y x b) fun e => d x (b, e)))
    (by rintro (k | k | k); exacts [hc _ _, hy _ _, hd _])) (by simp)
omit [Fintype mid6] in
/-- 构造sm14所需见证 -/
lemma smGtSm (hS:S.MidMask V i) (hc: ∀ b k, CompH (cd · b k)) {d:(ι → F) → Fin 4 → Bl × E → F}
    (hd: ∀ v p, CompH (d · v p)):sm14 (3*card Bl+51*card (Bl × E)) fun x => adjTop (MaskH (S.maskSm (cd x)) (d x)) := by
  have := smGt fun ch:Option Bool => smGtElim (hS.mask ch) hc (smGt fun p:Bl × E =>
    smGt fun v:Fin 4 => smGt fun v':Fin 4 => smGt2 (CompH.exHt (.inr p)) ((hd v p).suppAlg Sum.inl)
      ((hd v' p).suppAlg Sum.inl) fun m a b => m = 1 → SmBind ch v v' → a = b)
  refine sm40 (sm27 this (by simp only [Fintype.card_option, Fintype.card_bool, Fintype.card_fin]; omega))
    fun x => propextExactsEq ⟨fun h ch p v v' hm => h ch p hm v v', fun h ch p hm v v' => h ch p v v' hm⟩
/-- 逐项证多项式估算验证sm14 -/
lemma smGt23 [Fintype sa5] (hS:S.MidMask V i) (Q:mid6 → ℕ → Prop) {y:(ι → F) → Bl → Fin 4 → Y → F}
    (hy: ∀ b v k, CompH (y · b v k)):sm14 (card (Bl × sa5)+5000*(card mid6+2)*(card Bl+1)+55*card (Bl × E))
      fun x => S.matNeAbs i Q (y x) := by
  let A := (ι ⊕ Bl × sa5) ⊕ Fin 4 × Bl × E
  have h1:sm14 _ fun x:A → F => adjTop (MaskH (S.maskSm fun b k => x (.inl (.inr (b, k)))) fun v p => x (.inr (v, p))) *
      ∏ v, S.trdegEqCardinal i v (fun b k => x (.inl (.inr (b, k)))) (fun b => y (fun j => x (.inl (.inl j))) b v)
        fun p => x (.inr (v, p)) :=
    (smGtSm hS (fun _ _ => CompH.exHt _) fun _ _ => CompH.exHt _).mul (smGtProd fun v => smGt34 hS (fun _ _ => CompH.exHt _) v
      (fun b k => (hy b v k).suppAlg fun j => (.inl (.inl j):A)) fun _ => CompH.exHt _)
  have h2 := smCard ((smGt22 (ι := ι ⊕ Bl × sa5) (cd := fun x b k => x (.inr (b, k))) hS (fun _ _ => CompH.exHt _) Q).mul
    (smCard h1))
  refine sm40 (sm27 h2 ?_) fun x => ?_
  · rw [Fintype.card_prod (Fin 4)]
    simp only [Fintype.card_fin]
    nlinarith
  · simp only [matNeAbs, termSm, Sum.elim_inl, Sum.elim_inr]
    rw [← sum10]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum10 (A := Fin 4)]
end maskA
end MaskedModel
end mvPS6
end
end APF.DCB
end

/- P.M01060 -/
section
namespace APF.DCB.matSg
open Finset hPow7 Classical
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
variable [Val] {ι J B:Type} {D i s s':ℕ} {Φ Ψ:(ι → F) → sm3}
omit [Val] in
/-- 把求和化为和 -/
lemma sumEqAdd6 (f:(Unit → F) → sm3): ∑ b, f b = f (fun _ => 0)+f fun _ => 1 := by
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  exact Fin.sum_univ_two _
/-- 分类传递sm14条件 -/
lemma addGt87 {p:(ι → F) → Prop} (h:sm14 s fun x => adjTop (p x)):sm14 (10*s+11) fun x => adjTop (¬ p x) := by
  have v:CompH fun x:ι ⊕ Unit → F => x (.inr ()) := .exHt _
  refine (smCard (sm8 v (oneGt (s := 0)) ((sm14.val v v v fun _ _ _ => -1).mul (smGt5 h .inl)))).mono
    (by simp; omega) fun x => ?_
  rw [sumEqAdd6]
  by_cases q:p x <;> simp [q]
omit [Val] in
/-- 反证，将积展开为求和 -/
lemma sum419 [Fintype J] (f:J → sm3) :
    ∑ e:J → F, adjTop (∀ q:J × J, q.1 ≠ q.2 → e q.1 = 1 → e q.2 = 0)*adjTop (¬ ∀ j, e j = 0) *
      ∏ j, (if e j = 1 then f j else 1) = ∑ j, f j := by
  have one: ∀ p:Prop, (adjTop p:F) = 1 ↔ p := fun p => by by_cases q:p <;> simp [q]
  refine (Fintype.sum_of_injective (fun j k => (adjTop (k = j):F)) (fun j j' h => ?_) _ _ (fun e he => ?_)
    fun j => ?_).symm
  · exact (one _).1 ((congrFun h j).symm.trans (one2 rfl))
  · by_contra hNeA
    have h1 := prodIndep (left_ne_zero_of_mul (left_ne_zero_of_mul hNeA))
    obtain ⟨j, hj⟩ := not_forall.1 (prodIndep (right_ne_zero_of_mul (left_ne_zero_of_mul hNeA)))
    have hj := (aId3 _).resolve_left hj
    refine he ⟨j, funext fun k => ?_⟩
    beta_reduce
    by_cases q:k = j
    · rw [one2 q, q, hj]
    · rw [valEqZero9 q, h1 (j, k) (Ne.symm q) hj]
  · rw [one2, one2, one_mul, one_mul]
    · simp only [one, prod_ite_eq', mem_univ, ite_true]
    · exact fun h => one_ne_zero ((one2 rfl).symm.trans (h j))
    · exact fun q h1 h2 => valEqZero9 fun h3 => h1 (((one _).1 h2).trans h3.symm)
/-- 由单调性证求和保持sm14 -/
lemma cardGtSum3 [Fintype J] {Φ:J → (ι → F) → sm3} (h: ∀ j, sm14 s (Φ j)) :
    sm14 (card J*(card J+11+10*s)+11) fun x => ∑ j, Φ j x := by
  have v: ∀ j, CompH fun x:ι ⊕ J → F => x (.inr j) := fun j => .exHt _
  refine (smCard (((smGt fun q:J × J => smGt2 (v q.1) (v q.2) (v q.2) fun a b _ => q.1 ≠ q.2 → a = 1 → b = 0).mul
    (addGt87 (smGt fun j => smGt2 (v j) (v j) (v j) fun a _ _ => a = 0))).mul
    (smGtProd fun j => actOutMat _ _ _ _ (v j) (smGt5 (h j) .inl)))).mono (le_of_eq (by simp; ring)) fun x => ?_
  exact sum419 fun j => Φ j x
/-- 验证幂满足sm14 -/
def sg3 (D i s:ℕ) (Φ:(ι → F) → sm3):Prop :=
  sm14 s Φ ∧ ∀ y, CoeffSupp i (i+1) (Φ y) ∧ idealEqLog D (Φ y) ≤ 2^(2*s)
namespace sg3
/-- 由单调性得sg3 D i s' Ψ -/
lemma mono (h:sg3 D i s Φ) (hs:s ≤ s') (e: ∀ x, Φ x = Ψ x):sg3 D i s' Ψ :=
  ⟨h.1.mono hs e, fun y => e y ▸ ⟨(h.2 y).1, (h.2 y).2.trans (by gcongr; norm_num)⟩⟩
/-- 构造sg3所需见证 -/
lemma fderivBd {p:(ι → F) → Prop} (h:sm14 s fun x => adjTop (p x)):sg3 D i s fun x => adjTop (p x) :=
  ⟨h, fun _ => ⟨(SignExacts.adjTop _).epA, (oneBd3 _).trans (one_le_pow₀ one_le_two)⟩⟩
/-- 构造sg3所需见证 -/
lemma comp {κ:Type} (h:sg3 D i s Φ) {g:(κ → F) → ι → F} (hg: ∀ j, CompH fun x => g x j) :
    sg3 D i s fun x => Φ (g x) := ⟨h.1.comp hg, fun _ => h.2 _⟩
/-- 用幂律证sg3对积的封闭性 -/
lemma mul (h:sg3 D i s Φ) (h':sg3 D i s' Ψ):sg3 D i (s+s') fun x => Φ x*Ψ x :=
  ⟨h.1.mul h'.1, fun y => ⟨(h.2 y).1.mul (h'.2 y).1, mulLeCard.trans (by
    rw [mul_add, pow_add]
    exact mul_le_mul (h.2 y).2 (h'.2 y).2 (valNN ..) (by positivity))⟩⟩
omit [Val] in
/-- 推出idealEqLog D (∑j,f j)≤2^s' -/
private lemma sumLePow20 [Fintype J] {n:ℕ} (hn:card J ≤ 2^n) {f:J → sm3} (h: ∀ j, idealEqLog D (f j) ≤ 2^s)
    (hs:n+s ≤ s'):idealEqLog D (∑ j, f j) ≤ 2^s' :=
  calc idealEqLog D (∑ j, f j) ≤ card J*2^s := (sumBd2 ..).trans
        ((sum_le_card_nsmul _ _ _ fun j _ => h j).trans_eq (by simp))
    _ ≤ 2^n*2^s := by gcongr; exact_mod_cast hn
    _ ≤ 2^s' := by rw [← pow_add]; gcongr; norm_num
/-- 整数运算证求和保持sg3 -/
lemma mprA [Fintype B] {Φ:(ι ⊕ B → F) → sm3} (h:sg3 D i s Φ) :
    sg3 D i (card B+s) fun x => ∑ b:B → F, Φ (Sum.elim x b) :=
  ⟨h.1.mprA, fun _ => ⟨CoeffSupp.mprA fun _ _ => (h.2 _).1,
    sumLePow20 (n := card B) (by simp) (fun _ => (h.2 _).2) (by omega)⟩⟩
/-- 多项式估算证求和保持sg3 -/
lemma xGtCols [Fintype J] {Φ:J → (ι → F) → sm3} (h: ∀ j, sg3 D i s (Φ j)) :
    sg3 D i (card J*(card J+11+10*s)+11) fun x => ∑ j, Φ j x := by
  refine ⟨cardGtSum3 fun j => (h j).1, fun _ => ⟨CoeffSupp.mprA fun j _ => ((h j).2 _).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with q | q
  · simp
  · exact sumLePow20 (n := card J) Nat.lt_two_pow_self.le (fun j => ((h j).2 _).2)
      (by nlinarith [Fintype.card_pos (α := J)])
end sg3
end
end APF.DCB.matSg
end

/- P.M58801 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable {p:ℕ} [Fact p.Prime] {ι:Type} [Fintype ι] [DecidableEq ι] {dep natural37:ι → ℕ} {K:Type} [Field K]
variable (p K dep) in
/-- 用幂定义grpOver -/
def grpOver:MvPolynomial ι K →ₐ[K] psIdl K dep := aeval fun l => (aevalId p dep K l).coeff 0^p^(dep l-1)
/-- D p K I R属于idealDep -/
theorem idealDepMem2 {c:ℝ} {Q R:psIdl K dep} (h:R ∈ idealDep p c Q) (I:ProjH dep):D p K I R ∈ idealDep p (c+idlEqP p 1 I) Q :=
  FinsuppWt.idealDepMem h I
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
/-- 按定义，将grpOver化为幂 -/
private theorem grpEqDep (h0: ∀ l, 1 ≤ dep l) (l:ι) :
    grpOver p dep K (X l) = X (FinsuppWt.numEqOne h0 l)^p^(dep l-1) := by
  rw [grpOver, aeval_X, ← FinsuppWt.aevalIdEqZero (p := p) (FinsuppWt.numEqOne h0 l)]
  rfl
omit [Fintype ι] [DecidableEq ι] in
/-- 由同余性证grpOver属于smDep2 -/
theorem grpDep (h0: ∀ l, 1 ≤ dep l) {f:MvPolynomial ι K} {δ:ℕ} (hf:f.IsHomogeneous δ) :
    grpOver p dep K f ∈ smDep2 p dep K 1 δ := by
  refine depIffSupp2.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := FinsuppWt.bMonomial (grpEqDep h0) hb
  rw [FinsuppWt.depFinsupp h0]
  exact congrArg Nat.cast (hf (mem_support_iff.1 ha))
/-- 改写证R属于张成空间 -/
theorem rMemSm {c γ δ:ℝ} {Q R:psIdl K dep} (hQ:Q ∈ smDep2 p dep K 1 γ) (hR:R ∈ smDep2 p dep K 1 δ)
    (h:R ∈ idealDep p c Q) :
    R ∈ Submodule.span K {x | ∃ I:ProjH dep, idlEqP p 1 I ≤ c ∧ ∃ A ∈ smDep p dep K 1 δ, x = D p K I Q*A} := by
  have hc := FinsuppWt.depSm (δ := δ) hQ h 1
  rwa [mul_one, FinsuppWt.depEqQ2 hR] at hc
end APF.PPM.WCP
end
end
