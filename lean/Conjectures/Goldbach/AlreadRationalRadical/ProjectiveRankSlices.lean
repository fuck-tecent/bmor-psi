import Conjectures.Goldbach.AlreadRationalRadical.FrobeniusFiltrations
import Conjectures.Goldbach.AlreadRationalRadical.RenamingProjections

/-! 将三元齐次多项式按一个坐标的次数分层，使相应的矩阵作用化为二元情形。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M90152 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA BinFm
variable {K:Type} [Field K] {M:FMS.{0} K} (p:ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]
open Classical in
/-- 要求OneTopPlace含topA及placeA -/
structure OneTopPlace (L:OnePoint K → OneFil M):Prop where
  topA: ∀ s s', s ≠ s' → L2F.IsOpp (L (ptEmb p s)) (L (ptEmb p s'))
  placeA: ∀ s, frobLim p {((0:K):OnePoint K), ((1:K):OnePoint K), OnePoint.infty} L (ptEmb p s) = L (ptEmb p s)
/-- 验证点与超平面的L2F.stepCan -/
def OneInfty (L:OnePoint K → OneFil M) (y:OneFil M):Prop :=
  L2F.stepCan (L (0:K)) (L (1:K)) y ∧ L2F.stepCan (L (0:K)) (L OnePoint.infty) y ∧
    L2F.stepCan (L (1:K)) (L OnePoint.infty) y
/-- 要求点与超平面中rankMes为零 -/
def OnePt2 (L:OnePoint K → OneFil M):Prop := ∀ s a, (L (ptEmb p s)).rankMes {a} = 0
end APF.ResGeo
end
end

/- P.M05655 -/
section
open scoped BigOperators NNReal
noncomputable section
namespace APF.ResGeo.SubChooseEq
open BinFm FMS RMA
variable {K:Type} [Field K] {M:FMS.{0} K} (p:ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]
omit [CharP K p] [IsAlgClosed K] in
/-- 将ptEmb值化为0:K -/
theorem zEqOnePt:ptEmb (K := K) p (0:ZMod p) = (0:K) := congrArg OnePoint.some (map_zero (algebraMap (ZMod p) K))
omit [CharP K p] [IsAlgClosed K] in
/-- 将ptEmb值化为1:K -/
theorem eval34:ptEmb (K := K) p (1:ZMod p) = (1:K) := congrArg OnePoint.some (map_one (algebraMap (ZMod p) K))
omit [CharP K p] [IsAlgClosed K] in
/-- 将ptEmb值化为OnePoint.infty -/
theorem onePtE4:ptEmb (K := K) p OnePoint.infty = OnePoint.infty := rfl
variable {L:OnePoint K → OneFil M}
open Classical in
/-- 将frobLim化为数乘 -/
theorem oneEqPow (hL:OneTopPlace p L) (e:ℕ) :
    frobLim p {((0:K):OnePoint K), ((1:K):OnePoint K), OnePoint.infty} (fun v => (p:ℝ≥0)^e • L v) (1:K) =
      (p:ℝ≥0)^e • L (1:K) := by
  have nodes:({((0:ZMod p):OnePoint (ZMod p)), ((1:ZMod p):OnePoint (ZMod p)), OnePoint.infty} :
      Finset (OnePoint (ZMod p))).map (ptEmb p) = {((0:K):OnePoint K), ((1:K):OnePoint K), OnePoint.infty} := by
    rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton, zEqOnePt, eval34, onePtE4]
  have h := pow16 p L (ptEmb p (1:ZMod p))
    {((0:ZMod p):OnePoint (ZMod p)), ((1:ZMod p):OnePoint (ZMod p)), OnePoint.infty} e
  rwa [(inftyPow p e _).1, nodes, hL.placeA, eval34] at h
/-- 分类，把距离界分成两段 -/
theorem distBd21 (hL:OneTopPlace p L) (e:ℕ) (T:ComplIsRev M):dist (T.valLePow3.saturatedFil.fiber (1, 1)) ((p:ℝ≥0)^e • L (1:K)) ≤
    dist T.x₀ ((p:ℝ≥0)^e • L (0:K))+dist T.x₁ ((p:ℝ≥0)^e • L (1:K)) +
      dist T.x' ((p:ℝ≥0)^e • L OnePoint.infty) := by
  classical
  let z:OnePoint K → OneFil M := fun v => v.elim T.x' fun a => if a = 0 then T.x₀ else T.x₁
  have fib:frobLim p {((0:K):OnePoint K), ((1:K):OnePoint K), OnePoint.infty} z (1:K) =
      T.valLePow3.saturatedFil.fiber (1, 1) := by
    refine singleLeZeroLeEq p _ z _ T.valLePow3 ![(0:K), OnePoint.infty, (1:K)] (fun v => ?_) (fun v => ?_) fun v => ?_
    · simp
      tauto
    · fin_cases v <;> simp [Data.degNeEval, ComplIsRev.valLePow3, ComplIsRev.rangeBd, homCoords]
    · fin_cases v <;> simp [ComplIsRev.valLePow3, z]
  rw [← fib]
  conv_lhs => rw [← oneEqPow p hL e]
  refine (distBd8 p _ _ _ _).trans_eq ?_
  rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp), add_assoc]
  simp [z]
end APF.ResGeo.SubChooseEq
end
end

/- P.M65763 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.OneFlag
open RMA CAT0 BinFm
variable {K:Type} [Field K] {M:FMS.{0} K} (p:ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]
/-- 要求OneFibre含fibre及par -/
structure OneFibre (L:OnePoint K → OneFil M) (Y:Set (OneFil M)):Prop where
  fibre: ∀ (C:Finset (OnePoint (ZMod p))) (y:OnePoint K → OneFil M), (∀ v ∈ C, y (ptEmb p v) ∈ Y) →
    ∀ (ω:OnePoint (ZMod p) → ℝ≥0) (w:OnePoint K → ℝ≥0), (∀ v ∈ C, w (ptEmb p v) = ω v) → ∀ s,
      frobLim p (C.map (ptEmb p)) (fun v => (APF.RMA.box (w v • L v) (y v))) (ptEmb p s) =
        (APF.RMA.box (oneMod7 C ω • L (ptEmb p (oneMod14 C ω s))) (frobLim p (C.map (ptEmb p)) y (ptEmb p s)))
  par: ∀ y ∈ Y, ∀ s s', s ≠ s' → BindD (L (ptEmb p s)) (L (ptEmb p s')) y
/-- 要求IsHomSA含fibre及par -/
structure IsHomSA (L:OnePoint K → OneFil M) (Y:Set (OneFil M)) (ε:ℝ):Prop where
  fibre: ∀ (C:Finset (OnePoint (ZMod p))) (y:OnePoint K → OneFil M), (∀ v ∈ C, y (ptEmb p v) ∈ Y) →
    ∀ (ω:OnePoint (ZMod p) → ℝ≥0) (w:OnePoint K → ℝ≥0), (∀ v ∈ C, w (ptEmb p v) = ω v) → ∀ s,
      dist (frobLim p (C.map (ptEmb p)) (fun v => (APF.RMA.box (w v • L v) (y v))) (ptEmb p s))
        (APF.RMA.box (oneMod7 C ω • L (ptEmb p (oneMod14 C ω s))) (frobLim p (C.map (ptEmb p)) y (ptEmb p s))) ≤
        (∑ v ∈ C, (ω v:ℝ)+oneMod7 C ω)*ε
  par: ∀ y ∈ Y, ∀ s s', s ≠ s' → |cPair y (L (ptEmb p s))+cPair y (L (ptEmb p s'))| ≤ 2*radius y*ε
/-- 化简得x≤0 -/
private theorem rNonpos2 {x c:ℝ} (h: ∀ ε > 0, x ≤ c*ε):x ≤ 0 := by
  have lim:Tendsto (fun ε:ℝ => c*ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall h)
variable {p}
/-- 推出OneFibre p L Y -/
theorem OneFibre.algMap20 {L:OnePoint K → OneFil M} {Y:Set (OneFil M)} (h: ∀ ε > 0, IsHomSA p L Y ε):OneFibre p L Y :=
  ⟨fun C y hy ω w hw s => dist_le_zero.1 (rNonpos2 fun ε hε => (h ε hε).fibre C y hy ω w hw s),
    fun y hy s s' ne => abs_nonpos_iff.1 (rNonpos2 fun ε hε => (h ε hε).par y hy s s' ne)⟩
/-- 逐项比较得IsHomSA p L Y ε -/
theorem OneFibre.approx {L L':OnePoint K → OneFil M} {Y:Set (OneFil M)} {ε:ℝ} (h:OneFibre p L' Y)
    (opTgt: ∀ s, dist (L' (ptEmb p s)) (L (ptEmb p s)) ≤ ε):IsHomSA p L Y ε where
  fibre C y hy ω w hw s := by
    have box: ∀ (a:ℝ≥0) v z, dist (APF.RMA.box (a • L' (ptEmb p v)) z) (APF.RMA.box (a • L (ptEmb p v)) z) ≤ a*ε := fun a v z =>
      (distBd _ _ _ _).trans (by rw [dist_self, add_zero, RMA.distE]; gcongr; exact opTgt v)
    have evalBd := distBd8 p (C.map (ptEmb p)) (fun v => (APF.RMA.box (w v • L' v) (y v))) (fun v => (APF.RMA.box (w v • L v) (y v))) (ptEmb p s)
    rw [Finset.sum_map, h.fibre C y hy ω w hw s] at evalBd
    refine (dist_triangle_left _ _ _).trans (add_le_add (evalBd.trans ?_) (box _ _ _) |>.trans_eq (add_mul _ _ _).symm)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun v hvAux => hw v hvAux ▸ box _ _ _
  par y hy s s' ne := by
    have evalBd: ∀ v, |cPair y (L' (ptEmb p v))-cPair y (L (ptEmb p v))| ≤ radius y*ε := fun v =>
      (matLeDist2 _ _ _).trans (mul_le_mul_of_nonneg_left (opTgt v) (valNN y))
    have zero:cPair y (L' (ptEmb p s))+cPair y (L' (ptEmb p s')) = 0 := h.par y hy s s' ne
    rw [abs_le]
    constructor <;> linarith [abs_le.1 (evalBd s), abs_le.1 (evalBd s')]
/-- 化简得IsHomSA p L Y ε -/
theorem IsHomSA.appOnePt2 {M':FMS.{0} K} {φ:M.toSMS.Hom M'.toSMS}
    {hφ: ∀ A:M.Sub Unit, FMS.rank (M := M') (φ.app Unit A) = FMS.rank A} {L:OnePoint K → OneFil M} {Y:Set (OneFil M)}
    {ε:ℝ} (h:IsHomSA p (fun v => FMS.mapF φ hφ (L v)) (FMS.mapF φ hφ '' Y) ε):IsHomSA p L Y ε where
  fibre C y hy ω w hw s := by
    rw [← (FMS.isoCone φ hφ).dist_eq]
    simp only [← appRange, FMS.coneE, FMS.cone2]
    exact h.fibre C _ (fun v hvAux => ⟨_, hy v hvAux, rfl⟩) ω w hw s
  par y hy s s' ne := by
    have := h.par _ ⟨y, hy, rfl⟩ s s' ne
    rwa [FMS.mat43, FMS.mat43, radius, ← FMS.coneEqZero φ hφ, (FMS.isoCone φ hφ).dist_eq] at this
/-- 推出OneFibre p L Y' -/
theorem OneFibre.mono {L:OnePoint K → OneFil M} {Y Y':Set (OneFil M)} (h:OneFibre p L Y) (le:Y' ⊆ Y):OneFibre p L Y' :=
  ⟨fun C y hy => h.fibre C y fun v hvAux => le (hy v hvAux), fun y hy => h.par y (le hy)⟩
omit [Algebra (ZMod p) K] [CharP K p] [IsAlgClosed K] in
/-- 验证积满足oneMod7 -/
theorem pow286 (C:Finset (OnePoint (ZMod p))) (ω:OnePoint (ZMod p) → ℝ≥0) (j:ℕ) :
    oneMod7 C (fun v => p^j*ω v) = p^j*oneMod7 C ω ∧
      (0 < oneMod7 C ω → oneMod14 C (fun v => p^j*ω v) = oneMod14 C ω) := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨completionE, line⟩ := mul116 C fun v => p^j*ω v
    simp only [pow_succ', mul_assoc]
    refine ⟨by rw [completionE, ih.1], fun pos => (line ?_).trans (ih.2 pos)⟩
    rw [ih.1]
    exact mul_pos (pow_pos (Nat.cast_pos.2 (Fact.out:p.Prime).pos) j) pos
/-- 化简传递OneFibre条件 -/
theorem OneFibre.smulInv {L:OnePoint K → OneFil M} {Y:Set (OneFil M)} (h:OneFibre p L Y) (j:ℕ) :
    OneFibre p (fun v => ((p:ℝ≥0)^j)⁻¹ • L v) Y where
  fibre C y hy ω w hw s := by
    have ne:(p:ℝ≥0)^j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero)
    obtain ⟨completionE, line⟩ := pow286 C (fun v => ω v*((p:ℝ≥0)^j)⁻¹) j
    simp only [mul_comm (ω _), mul_inv_cancel_left₀ ne] at completionE line
    simp only [smul_smul, mul_comm (w _)]
    rw [h.fibre C y hy (fun v => ((p:ℝ≥0)^j)⁻¹*ω v) _ (fun v hvAux => by rw [hw v hvAux]) s, completionE, mul_comm (_^j),
      mul_inv_cancel_right₀ ne]
    rcases eq_zero_or_pos (oneMod7 C fun v => ((p:ℝ≥0)^j)⁻¹*ω v) with zero | pos
    · rw [zero, RMA.valEqZero3, RMA.valEqZero3]
    · rw [line pos]
  par y hy s s' ne := (h.par y hy s s' ne).stepH _
end APF.ResGeo.OneFlag
end
end

/- P.M81604 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 BinFm Matrix
variable {K:Type} [Field K] {M:FMS.{0} K} (p:ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]
/-- 用阶梯值控制sub3 -/
theorem OneTopPlace.stepBd2 {L:OnePoint K → OneFil M} (hL:OneTopPlace p L) (ha:OnePt2 p L) (j:ℕ) (G:SASupp2 M)
    (hG: ∀ i:ℤ, G.oneLeRk i = (L (0:K)).step (i/p^j) ∧ G.valStrictBd2 i = (L OnePoint.infty).step (-(i/p^j)))
    (n:ℕ) (β:ℝ) :
    ((L (1:K)).step β).sub3 (G.instMulIdCard (stab2 K (-1) (-1) n)) ≤ (L (1:K)).step (β-n/p^j) := by
  have topA:L2F.IsOpp (L (0:K)) (L OnePoint.infty) :=
    SubChooseEq.zEqOnePt (K := K) p ▸ hL.topA (0:ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have ha₀: ∀ a, (L (0:K)).rankMes {a} = 0 := SubChooseEq.zEqOnePt (K := K) p ▸ ha (0:ZMod p)
  let S:SubChooseEq.SrCan M := ⟨L (0:K), L OnePoint.infty, L (1:K), G, 1/p^j,
    fun a => FMS.isComplStep topA (ha₀ a), fun i => by rw [(hG i).1, mul_one_div],
    fun i => by rw [(hG i).2, mul_one_div]⟩
  rw [← mul_one_div]
  exact S.stepBd2 p rfl ha₀ (v := (1, 1)) (by simp) (SubChooseEq.distBd21 p hL) n β
omit [IsAlgClosed K] [Algebra (ZMod p) K] [CharP K p] in
/-- 构造subBd24的见证 -/
theorem subBd24 (G:SASupp2 M) (P:ℤ → M.Sub Unit) (anti:Antitone P)
    (h: ∀ (n:ℕ) j, (P j).sub3 (G.instMulIdCard (stab2 K (-1) (-1) n)) ≤ P (j-n)) :
    (∀ (n:ℕ) j, (P j).sub3 (G.instMulIdCard (stab2 K (-1) 0 n)) ≤ P (j-n)) ∧
      ∀ (n:ℕ) j, (P j).sub3 (G.instMulIdCard (stab2 K 1 1 n)) ≤ P (j-n) :=
  ⟨SubChooseEq.oneAckMem G anti h, SubChooseEq.strOne G h⟩
end APF.ResGeo
end
end

/- P.M69405 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.DiracFin
open RMA BinFm SMS FMS
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 逐点得rank (S⊓T)=rank S*rank T -/
theorem mul194 {𝒰 𝒰':Set (M.Sub Unit)} (h:BinFm.Indep 𝒰 𝒰') {S T:M.Sub Unit} (hS:S ∈ 𝒰) (hT:T ∈ 𝒰') :
    rank (S ⊓ T) = rank S*rank T := by
  have inj: ∀ x, arAct M.W (selA K fun _:Unit × Unit => ()) x = 0 → x = 0 := fun x hx =>
    funext fun _ => congrFun ((arAct7 _ x).symm.trans hx) ((), ())
  rw [← h S T (.gen hS) (.gen hT), ← sms12 _ inj]
  refine congrArg _ (Sub.ext fun x => Sub.selIff.trans (Iff.trans ⟨?_, fun hx => ?_⟩ iffSwap.symm))
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun _ => hy.1, fun _ => hy.2⟩
  · exact ⟨fun _ => x ((), ()), ⟨hx.1 (), hx.2 ()⟩, rfl⟩
/-- 构造IntStep所需见证 -/
theorem ceilNonposOne (U:M.Sub Unit):IntStep (L2F.ofLatEl U:M.F) 1 := by
  refine ⟨fun a => ?_, L2F.stepEqTop U (by norm_num), L2F.stepEqBot3 U (by norm_num)⟩
  have h₀:((⌈a⌉ : ℤ):ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁:((⌈a⌉ : ℤ):ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [L2F.stepEqBot2, h₀, h₁]
/-- 逐点证使arAct与c•y 0相等 -/
theorem arAct112 (v:OnePoint K): ∃ c:K, c ≠ 0 ∧ ∀ y:Fin 2 → M.W,
    arAct M.W (monomialRow (homCoords v) 2) (arAct M.W (symMat (toZeroMat v) 2) y) = fun _ => c • y 0 := by
  refine ⟨v.elim (-1) fun _ => 1, by cases v <;> simp, fun y => funext fun _ => ?_⟩
  rw [arAct4, mat38]
  cases v <;> simp [arEqSum, monomialRow, toZeroMat, homCoords]
/-- 用映射控制X -/
theorem xLeStep {X:M.Sub (Fin 2)} {U:M.Sub Unit} {v:OnePoint K} (h:X.map (monomialRow (homCoords v) 2) ≤ U) :
    X ≤ (piSp fun j:Fin 2 => (L2F.ofLatEl U).step ((1:ℕ)-j)).map (symMat (toZeroMat v) 2) := by
  intro x hx
  obtain ⟨c, hc, ev⟩ := arAct112 (M := M) v
  have unit := (matNeZero2 (g := toZeroMat v) (by simp [matEqOne2]) 2).isUnit
  have e:arAct M.W (symMat (toZeroMat v) 2) (arAct M.W (symMat (toZeroMat v) 2)⁻¹ x) = x := by
    rw [arAct4, Matrix.mul_nonsing_inv _ unit, arEqEval]
  refine ⟨_, (iffEquiv _ _).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩), e⟩
  · have := U.1.smul_mem c⁻¹ (h ⟨x, hx, rfl⟩)
    rw [← e, ev] at this
    simpa [L2F.stepEqS2, Pi.smul_def, hc] using this
  · simp [L2F.stepEqTop]
variable (p:ℕ) [Fact p.Prime] [CharP K p] [Infinite K] [PerfectRing K p]
/-- 用阶梯值控制映射 -/
theorem stepBd25 (N:Finset (OnePoint K)) (Λ:OnePoint K → M.Sub Unit) {X:M.Sub (Fin 2)}
    (h: ∀ v ∈ N, X.map (monomialRow (homCoords v) 2) ≤ Λ v) (s:OnePoint K) :
    X.map (monomialRow (homCoords s) 2) ≤ (frobLim p N (fun v => L2F.ofLatEl (Λ v)) s).step (N.card-1) := by
  set D := dPoints N (fun v => L2F.ofLatEl (Λ v)) 1
  have idx:D.sectionAt (N.card-1) = 2 := by
    have:D.sumR = N.card := by simp [D, Data.sumR, dPoints]
    rw [Data.sectionAt, this, Int.ceil_sub_one, Int.ceil_natCast]
    omega
  rw [rangeCondDEq p N _ s fun v _ => ceilNonposOne (Λ v), onePtD, Data.stepE4, idx, D.isSaturatedE 2 (valNeZero4 s)]
  refine Sub.monoE _ (le_trans (le_iInf fun v => ?_) (D.leMonotoneLe le_rfl))
  simpa only [D, dPoints, (ceilNonposOne _).zId] using xLeStep (h _ (N.equivFin.symm v).2)
omit [Infinite K] [PerfectRing K p] [CharP K p] [Fact p.Prime]
/-- 构造Subsub138 -/
def sub138 (M:FMS.{0} K):(finsuppEqAdd M).Sub (Fin 2) :=
  (flat (M := M.toSMS)).symm (Sub.colImage (fun q:Fin 2 × Fin 2 => if q.1 = q.2 then 1 else 0) ⊤)
/-- 用映射定义evNIdl -/
def evNIdl (M:FMS.{0} K) (s:OnePoint K):(finsuppEqAdd M).Sub Unit := (sub138 M).map (monomialRow (homCoords s) 2)
/-- 用向量定义inlE -/
def inlE (s:OnePoint K):Fin 2 → K := ![(homCoords s).2, (homCoords s).1]
/-- 用存在性刻画x -/
theorem inlIff2 {s:OnePoint K} {x:Unit → Fin 2 → M.W} :
    x ∈ (evNIdl M s).1 ↔ ∃ w:M.W, x = fun _ k => inlE s k • w := by
  have ev: ∀ (y:Fin 2 → Fin 2 → M.W) (w:M.W), ((fun q:Fin 2 × Fin 2 => y q.1 q.2) =
      fun q => (if q.1 = q.2 then (1:K) else 0) • w) →
      arAct (Fin 2 → M.W) (monomialRow (homCoords s) 2) y = fun _ k => inlE s k • w := fun y w e => by
    funext _ k
    have := fun i => congrFun e (i, k)
    fin_cases k <;> simp_all [arEqSum, monomialRow, inlE]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, -, e⟩ := Sub.scalarImIff.1 (flatIff.1 hy)
    exact ⟨w, ev y w e⟩
  · rintro ⟨w, rfl⟩
    exact ⟨fun i k => (if i = k then (1:K) else 0) • w, flatIff.2 (Sub.scalarImIff.2 ⟨w, trivial, rfl⟩),
      ev _ w rfl⟩
/-- 分情形证差非零 -/
theorem inlIdNeZero {s s':OnePoint K} (h:s ≠ s'):inlE s 0*inlE s' 1-inlE s 1*inlE s' 0 ≠ 0 := by
  cases s <;> cases s' <;> simp_all [inlE, homCoords, sub_eq_zero, eq_comm]
/-- 逐点得evNIdl M s⊓evNIdl M s'=⊥ -/
theorem bot20 {s s':OnePoint K} (h:s ≠ s'):evNIdl M s ⊓ evNIdl M s' = ⊥ := bot_unique fun x hx => by
  obtain ⟨w, rfl⟩ := inlIff2.1 hx.1
  obtain ⟨w', e⟩ := inlIff2.1 hx.2
  have:(inlE s 0*inlE s' 1-inlE s 1*inlE s' 0) • w = 0 := by
    rw [sub_smul, mul_comm, mul_comm (inlE s 1), mul_smul, mul_smul, congrFun₂ e () 0, congrFun₂ e () 1,
      smul_comm, sub_self]
  obtain rfl := (smul_eq_zero_iff_right (inlIdNeZero h)).1 this
  exact Sub.subIff3.2 (funext fun _ => funext fun _ => smul_zero _)
/-- 逐点得rank (evNIdl M s)=1/2 -/
theorem flatSubEq (hM:M.mass = 1) (s:OnePoint K):rank (evNIdl M s) = 1/2 := by
  have e:flat (M := M.toSMS) (κ := Fin 2) (evNIdl M s) = Sub.colImage (fun q => inlE s q.2) ⊤ := Sub.ext fun x => by
    refine flatIffElim.trans (inlIff2.trans (Iff.trans ?_ Sub.scalarImIff.symm))
    exact exists_congr fun w => ⟨fun h => ⟨trivial, funext fun q => congrFun₂ h q.1 q.2⟩, fun h => by rw [h.2]⟩
  refine (flat5 (evNIdl M s)).trans ?_
  rw [e, Sub.colImage, sms12, ← FMS.mass, hM]
  intro x hx
  obtain ⟨k, hk⟩: ∃ k, inlE s k ≠ 0 := by cases s <;> simp [inlE, homCoords]
  exact funext fun _ => by simpa [arEqSum, hk] using congrFun hx ((), k)
/-- 改写得(finsuppEqAdd M).mass=1 -/
theorem one43 (hM:M.mass = 1):(finsuppEqAdd M).mass = 1 := by
  rw [FMS.mass, ← (zMod33 M).appEqTop, zModApp, ← FMS.mass, hM]
/-- 按定义证明compLeftA -/
theorem compLeftA (f:Module.End K M.W) (s:OnePoint K):(evNIdl M s).DerMid (f.compLeft (Fin 2)) := by
  intro x hx
  obtain ⟨w, rfl⟩ := inlIff2.1 hx
  exact inlIff2.2 ⟨f w, funext fun _ => funext fun k => f.map_smul _ _⟩
end APF.ResGeo.DiracFin
end
end

/- P.M18442 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.DiracFin
open RMA BinFm SMS FMS
variable {K:Type} [Field K] {M:FMS.{0} K} (p:ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]
omit [CharP K p] [IsAlgClosed K] in
/-- 把ptEmb化为代数映射 -/
theorem oneMod33 (a:ZMod p):ptEmb (K := K) p (a:OnePoint (ZMod p)) = (algebraMap (ZMod p) K a:K) := rfl
omit [CharP K p] [IsAlgClosed K] in
/-- 将ptEmb值化为0:K -/
theorem zEqOnePt:ptEmb (K := K) p ((0:ZMod p):OnePoint (ZMod p)) = (0:K) := by rw [oneMod33, map_zero]
omit [CharP K p] [IsAlgClosed K] in
/-- 将ptEmb值化为1:K -/
theorem eval34:ptEmb (K := K) p ((1:ZMod p):OnePoint (ZMod p)) = (1:K) := by rw [oneMod33, map_one]
omit [CharP K p] [IsAlgClosed K] in
/-- 将ptEmb值化为OnePoint.infty -/
theorem onePtE4:ptEmb (K := K) p OnePoint.infty = OnePoint.infty := rfl
open Classical in
/-- 构造有限集rangeBd -/
abbrev rangeBd (K:Type) [Field K]:Finset (OnePoint K) := {((0:K):OnePoint K), ((1:K):OnePoint K), .infty}
omit [CharP K p] [IsAlgClosed K] in
/-- 把rangeBd K化为映射 -/
theorem rangeBdE9:rangeBd K = (rangeBd (ZMod p)).map (ptEmb p) := by
  classical
  rw [rangeBd, rangeBd, Finset.map_insert, Finset.map_insert, Finset.map_singleton, zEqOnePt, eval34, onePtE4]
/-- 化简得(rangeBd K).card=3 -/
theorem onePtE (K:Type) [Field K]:(rangeBd K).card = 3 := by
  classical
  exact Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩
/-- OneTopPlace对数乘的封闭性 -/
theorem powGt12 {L:OnePoint K → OneFil M} (hL:OneTopPlace p L) (i:ℕ) :
    OneTopPlace p fun s => ((p:ℝ≥0)^i)⁻¹ • L s where
  topA s s' h := valEqZero12 (hL.topA s s' h) _
  placeA s := by
    have ne:(p:ℝ≥0)^i ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero)
    have h := pow16 p (fun v => ((p:ℝ≥0)^i)⁻¹ • L v) (ptEmb p s) (rangeBd (ZMod p)) i
    simp only [← mul_smul, mul_inv_cancel₀ ne, one_smul, (inftyPow p i s).1, ← rangeBdE9] at h
    rw [← hL.placeA s, h, ← mul_smul, inv_mul_cancel₀ ne, one_smul]
omit [Algebra (ZMod p) K] in
/-- 分类证阶梯值为顶元 -/
theorem rangeBdEqTop {Λ:OnePoint K → M.Sub Unit} (h:Λ (0:K) ⊔ Λ .infty = ⊤) (s:OnePoint K) :
    (frobLim p (rangeBd K) (fun v => L2F.ofLatEl (Λ v)) s).step 1 = ⊤ := by
  classical
  let z:OnePoint K → OneFil M := fun v => if v = (1:K) then 0 else L2F.ofLatEl (Λ v)
  have drop:frobLim p (rangeBd K) z s = (APF.RMA.box (z (0:K)) (z .infty)) := by
    rw [← injInjEq p z s (by simp)]
    exact offRangeEq p z s (by simp [Finset.subset_iff]) (by simp [z])
  refine top_unique (le_trans ?_ (stepBd9 p (rangeBd K) z _ s (fun v _ a => ?_) 1))
  · rw [drop, ← h]
    refine sup_le ?_ ?_
    · simpa [z, L2F.stepEqS2, L2F.stepEqTop] using L2F.stepBd3 (z (0:K)) (z .infty) 1 0
    · simpa [z, L2F.stepEqS2, L2F.stepEqTop] using L2F.stepBd3 (z (0:K)) (z .infty) 0 1
  · by_cases hvAux:v = (1:K)
    · simp only [z, hvAux, ite_true, L2F.stepEqBot, L2F.stepEqBot2]
      split_ifs <;> simp
    · simp [z, hvAux]
variable (hM:M.mass = 1)
include hM
omit [Algebra (ZMod p) K] in
/-- 分类，把frobLim化为平移 -/
theorem rangeEqAbs (s:OnePoint K) :
    frobLim p (rangeBd K) (fun v => L2F.ofLatEl (evNIdl M v)) s = (L2F.ofLatEl (evNIdl M s)).shift 1 := by
  have sup:evNIdl M (0:K) ⊔ evNIdl M .infty = ⊤ := CRL.aEqTop <| by
    have := rankinf (evNIdl M (0:K)) (evNIdl M .infty)
    rw [bot20 (by simp), FMS.rank_bot, flatSubEq hM, flatSubEq hM] at this
    change (finsuppEqAdd M).mass ≤ rank _
    rw [one43 hM]
    linarith
  refine (L2F.xEqY5 (fun a => ?_) ?_).symm
  · rw [L2F.natAbsEqStep, L2F.stepEqBot2]
    split_ifs with h₁ h₂
    · exact (rangeBdEqTop p sup s).ge.trans (L2F.anti _ (by linarith))
    · refine (stepBd25 p (rangeBd K) (evNIdl M) (fun _ _ => le_rfl) s).trans (L2F.anti _ ?_)
      rw [onePtE]
      push_cast
      linarith
    · exact bot_le
  · have:APF.totalRank ((finsuppEqAdd M).Sub Unit) = 1 := one43 hM
    simp only [sum12, L2F.natAbsEqAdd, L2F.matIdEq, subCardEq, flatSubEq hM, this, Finset.sum_const, onePtE]
    norm_num
omit hM in
/-- 取值为mulReal (evNIdl M s) -/
def normLeN (M:FMS.{0} K) (s:OnePoint K):OneFil (finsuppEqAdd M) := mulReal (evNIdl M s)
omit [IsAlgClosed K] in
/-- 验证点与超平面的L2F.IsOpp -/
theorem valBotOne {s s':OnePoint K} (h:s ≠ s'):L2F.IsOpp (normLeN M s) (normLeN M s') :=
  valBot (L := OneCoordSub (finsuppEqAdd M)) (one43 hM) (flatSubEq hM s) (flatSubEq hM s') (bot20 h)
/-- 改写得OneTopPlace p (normLeN M) -/
theorem topInj:OneTopPlace p (normLeN M) where
  topA s s' h := valBotOne hM ((ptEmb p).injective.ne h)
  placeA s := by
    refine (natAbs7 p (rangeBd K) (fun v => L2F.ofLatEl (evNIdl M v)) (ptEmb p s) fun _ => -(1/2)).trans ?_
    rw [rangeEqAbs p hM, L2F.natAbsE, Finset.sum_const, onePtE, normLeN, mulReal]
    norm_num
omit [IsAlgClosed K] in
/-- 构造BinFm.Indep所需见证 -/
theorem indepEqStep:BinFm.Indep (Set.range ((zMod33 M).app Unit)) {U | ∃ s a, U = (normLeN M s).step a} := by
  refine indepRange hM ?_
  rintro f _ ⟨s, a, rfl⟩
  rw [normLeN, stepEqBot8]
  split_ifs
  · exact fun _ _ => trivial
  · exact compLeftA f s
  · exact (GeneratedBy.bot (𝒰 := ∅) Unit).midNumbers (by simp)
omit [IsAlgClosed K] in
/-- 用mat286推出L2F.stepCan -/
theorem zMod_98 (s s':OnePoint K) (x:OneFil M) :
    L2F.stepCan (normLeN M s) (normLeN M s') (mapF (zMod33 M) zModApp x) := fun a => by
  have meet: ∀ s, val (L := (finsuppEqAdd M).Sub Unit) ((zMod33 M).app Unit (x.step a) ⊓ evNIdl M s) =
      val (L := (finsuppEqAdd M).Sub Unit) ((zMod33 M).app Unit (x.step a))/2 := fun s => by
    have := mul194 (indepEqStep hM) ⟨x.step a, rfl⟩ (T := evNIdl M s) ⟨s, 0, by simp [normLeN, stepEqBot8]⟩
    rw [subCardEq, subCardEq, this, flatSubEq hM]
    ring
  exact mat286 (meet s) (meet s')
end APF.ResGeo.DiracFin
end
end

/- P.M70192 -/
section
open MeasureTheory
open scoped NNReal ENNReal BigOperators Measure
noncomputable section
namespace APF.ResGeo.DiracFin
open RMA BinFm SMS FMS
variable {K:Type} [Field K] {M:FMS.{0} K} (p:ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]
/-- 由APF.RMA.box构造coneMod4 -/
def coneMod4 (L:OnePoint K → OneFil M) (c:ℝ≥0) (s:OnePoint K):OneFil (finsuppEqAdd M) :=
  (APF.RMA.box (mapF (zMod33 M) zModApp (L s)) (c • normLeN M s))
section One
variable (hM:M.mass = 1) {L:OnePoint K → OneFil M} {c:ℝ≥0} {s s':OnePoint K}
include hM
omit [IsAlgClosed K]
/-- 验证点与超平面的BindD -/
theorem coneMod3 (h:s ≠ s') (c:ℝ≥0) (x:OneFil M) :
    BindD (c • normLeN M s) (c • normLeN M s') (mapF (zMod33 M) zModApp x) :=
  BindD.stepH (((valBotOne hM h).sEqStep _).1 (zMod_98 hM s s' x)) c
/-- 验证coneMod4满足L2F.IsOpp -/
theorem coneMod2 (h:s ≠ s') (o:L2F.IsOpp (L s) (L s')):L2F.IsOpp (coneMod4 L c s) (coneMod4 L c s') :=
  (matHnEq (valEqZero12 (valBotOne hM h) c) ((coneIff _ _).2 o) (coneMod3 hM h c _) (coneMod3 hM h c _)).1
/-- 验证coneMod4满足L2F.stepCan -/
theorem coneCone (h:s ≠ s') (o:L2F.IsOpp (L s) (L s')) {y:OneFil M} (k:L2F.stepCan (L s) (L s') y) :
    L2F.stepCan (coneMod4 L c s) (coneMod4 L c s') (mapF (zMod33 M) zModApp y) :=
  ((coneMod2 hM h o).sEqStep _).2 <|
    (matHnEq (valEqZero12 (valBotOne hM h) c) ((coneIff _ _).2 o) (coneMod3 hM h c _) (coneMod3 hM h c _)).2 _
      (coneMod3 hM h c y) ((((coneIff _ _).2 o).sEqStep _).1 (FMS.cone4 _ _ o k))
/-- 由coneMod4推得coneEqMul -/
theorem coneEqMul (hc:c ≠ 0) (s:OnePoint K):(coneMod4 L c s).rankMes = (L s).rankMes ∗ mes8 (c*(1/2)) := by
  have prod := L2F.prod14 (x := mapF (zMod33 M) zModApp (L s)) (y := c • normLeN M s) fun a b =>
    mul194 (indepEqStep hM) ⟨_, rfl⟩ ⟨s, _, L2F.stepBd hc _ b⟩
  rw [coneMod4, L2F.mes9, prod, mapF, L2F.stepIdEq,
    mes27 (x := normLeN M s) (subEqStep (L := OneCoordSub (finsuppEqAdd M)) (one43 hM) (flatSubEq hM s)) hc]
  rfl
/-- 将dist值化为c*(1/2) -/
theorem distEqMul10 (s:OnePoint K):dist (mapF (zMod33 M) zModApp (L s)) (coneMod4 L c s) = c*(1/2) := by
  rw [coneMod4, dist4, val3, normLeN, sqEqNonnegEq3 (L := OneCoordSub (finsuppEqAdd M)) (one43 hM) (flatSubEq hM s)]
end One
omit [CharP K p] [IsAlgClosed K] in
/-- 用L2F.stepCan刻画OneInfty L y -/
theorem zModIff7 {L:OnePoint K → OneFil M} {y:OneFil M}:OneInfty L y ↔
    L2F.stepCan (L (ptEmb p (0:ZMod p))) (L (ptEmb p (1:ZMod p))) y ∧
      L2F.stepCan (L (ptEmb p (0:ZMod p))) (L (ptEmb p .infty)) y ∧
        L2F.stepCan (L (ptEmb p (1:ZMod p))) (L (ptEmb p .infty)) y := by
  rw [zEqOnePt, eval34, onePtE4, OneInfty]
omit [CharP K p] [IsAlgClosed K] in
/-- 化简得OneInfty L' y' -/
theorem impA3 {M':FMS.{0} K} {L:OnePoint K → OneFil M} {L':OnePoint K → OneFil M'} {y:OneFil M} {y':OneFil M'}
    (h: ∀ s s', s ≠ s' → L2F.stepCan (L (ptEmb p s)) (L (ptEmb p s')) y → L2F.stepCan (L' (ptEmb p s)) (L' (ptEmb p s')) y')
    (k:OneInfty L y):OneInfty L' y' :=
  (zModIff7 p).2 (((zModIff7 p).1 k).imp (h _ _ (by simp)) (And.imp (h _ _ (by simp)) (h _ _ (by simp))))
/-- 改写传递OneTopPlace条件 -/
theorem coneGePow (hM:M.mass = 1) {L:OnePoint K → OneFil M} (hL:OneTopPlace p L) (i:ℕ) :
    OneTopPlace p (coneMod4 L ((p:ℝ≥0)^i)⁻¹) where
  topA s s' h := coneMod2 hM ((ptEmb p).injective.ne h) (hL.topA s s' h)
  placeA s := by
    have ne:((p:ℝ≥0)^i)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero))
    refine (tendstoNhdsUniqueHEGt p (rangeBd K) (fun v => mapF (zMod33 M) zModApp (L v)) (fun v => ((p:ℝ≥0)^i)⁻¹ • normLeN M v)
      (ptEmb p s) (indepEqStep hM) (fun v _ a => .gen ⟨_, rfl⟩) fun v _ a => .gen ⟨v, _, L2F.stepBd ne _ a⟩).trans ?_
    rw [appRange, hL.placeA s, (powGt12 p (topInj p hM) i).placeA s, coneMod4]
omit [IsAlgClosed K] in
/-- 作用保持秩 -/
theorem appSub6 {N P:FMS.{0} K} {φ:M.toSMS.Hom N.toSMS} (hφ: ∀ A, rank (M := N) (φ.app Unit A) = rank A)
    {ψ:N.toSMS.Hom P.toSMS} (hψ: ∀ A, rank (M := P) (ψ.app Unit A) = rank A) (A:M.Sub Unit) :
    rank (M := P) ((ψ.comp φ).app Unit A) = rank A := (hψ _).trans (hφ A)
omit [IsAlgClosed K] in
/-- 用外延性核对mapF的等式 -/
theorem cone43 {N P:FMS.{0} K} (φ:M.toSMS.Hom N.toSMS) (hφ) (ψ:N.toSMS.Hom P.toSMS) (hψ) (x:OneFil M) :
    mapF (ψ.comp φ) (appSub6 hφ hψ) x = mapF ψ hψ (mapF φ hφ x) := L2F.ext rfl
/-- MetDep含N及质量 -/
structure MetDep (L:OnePoint K → OneFil M) (r:ℝ) (ν:Measure ℝ) where
  N:FMS.{0} K
  mass:N.mass = 1
  φ:M.toSMS.Hom N.toSMS
  hApp2: ∀ A:M.Sub Unit, rank (M := N) (φ.app Unit A) = rank A
  T:OnePoint K → OneFil N
  setoidGt:OneTopPlace p T
  comapBdL: ∀ s s' y, s ≠ s' → L2F.stepCan (L (ptEmb p s)) (L (ptEmb p s')) y →
    L2F.stepCan (T (ptEmb p s)) (T (ptEmb p s')) (mapF φ hApp2 y)
  dist_le: ∀ s, dist (T s) (mapF φ hApp2 (L s)) ≤ r
  tail: ∀ s (A:ℝ≥0), ∃ y, L2F.LowS y (A+r) ∧ dist (T s) y ≤ dist (L s) ((L s).truncate A)
  law: ∀ s, (T s).rankMes = (L s).rankMes ∗ ν
variable {p} {L:OnePoint K → OneFil M} {r r':ℝ} {ν:Measure ℝ}
/-- 由N和mass构造aevalIff -/
def MetDep.aevalIff (hM:M.mass = 1) (hL:OneTopPlace p L):MetDep p L 0 (Measure.dirac 0) where
  N := M
  mass := hM
  φ := Hom.idA _
  hApp2 _ := rfl
  T := L
  setoidGt := hL
  comapBdL _ _ _ _ k := k
  dist_le s := (dist_self (L s)).le
  tail s A := ⟨_, (add_zero (A:ℝ)).symm ▸ L2F.lowEqLeft (L s) A, le_rfl⟩
  law _ := (Measure.conv_dirac_zero _).symm
/-- 以映射复合构造succA -/
def MetDep.succA [SFinite ν] (S:MetDep p L r ν) (i:ℕ) (h:r+(((p:ℝ≥0)^i)⁻¹:ℝ≥0)*(1/2) ≤ r') :
    MetDep p L r' (ν ∗ mes8 ((((p:ℝ≥0)^i)⁻¹:ℝ≥0)*(1/2))) where
  N := finsuppEqAdd S.N
  mass := one43 S.mass
  φ := (zMod33 S.N).comp S.φ
  hApp2 := appSub6 S.hApp2 zModApp
  T := coneMod4 S.T ((p:ℝ≥0)^i)⁻¹
  setoidGt := coneGePow p S.mass S.setoidGt i
  comapBdL s s' y ne k := by
    rw [cone43 S.φ S.hApp2 _ zModApp]
    exact coneCone S.mass ((ptEmb p).injective.ne ne) (S.setoidGt.topA s s' ne) (S.comapBdL s s' y ne k)
  dist_le s := by
    rw [cone43 S.φ S.hApp2 _ zModApp]
    refine (dist_triangle_left _ _ (mapF (zMod33 S.N) zModApp (S.T s))).trans ?_
    have := (isoCone (zMod33 S.N) zModApp).dist_eq (S.T s) (mapF S.φ S.hApp2 (L s))
    exact (add_le_add (distEqMul10 S.mass s).le (this.trans_le (S.dist_le s))).trans (by linarith)
  tail s A := by
    obtain ⟨y, hy, opTgt⟩ := S.tail s A
    refine ⟨APF.RMA.box (mapF (zMod33 S.N) zModApp y) (((p:ℝ≥0)^i)⁻¹ • normLeN S.N s),
      (LowS.box (LowS.isoOfDistEq _ _ _ hy) ((lowEqLeft2 _).smul _)).mono (by linarith), (distBd ..).trans ?_⟩
    rwa [dist_self, add_zero, (isoCone _ _).dist_eq]
  law s := by
    rw [coneEqMul S.mass (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero))), S.law,
      Measure.conv_assoc]
variable (p) in
/-- 定义saGt -/
def saGt (i₀ n:ℕ):ℝ := (((p:ℝ≥0)^(i₀+n))⁻¹:ℝ≥0)
/-- 展开得0<saGt p i₀ n -/
theorem saGtPos (i₀ n:ℕ):0 < saGt p i₀ n := by
  have := (Fact.out:p.Prime).pos
  unfold saGt
  positivity
/-- 用saGt p i₀ n控制乘2的积 -/
theorem saGtBd (i₀ n:ℕ):2*saGt p i₀ (n+1) ≤ saGt p i₀ n := by
  have two:(2:ℝ) ≤ p := by exact_mod_cast (Fact.out:p.Prime).two_le
  have e:saGt p i₀ n = p*saGt p i₀ (n+1) := by
    simp only [saGt, ← add_assoc, pow_succ]
    push_cast
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right two (saGtPos _ _).le
/-- 对n归纳证MetDep非空 -/
theorem saGt3 (hM:M.mass = 1) (hL:OneTopPlace p L) (i₀ n:ℕ) :
    Nonempty (MetDep p L (saGt p i₀ 0-saGt p i₀ n) (mes15 (saGt p i₀) n)) := by
  induction n with
  | zero => rw [sub_self]; exact ⟨MetDep.aevalIff hM hL⟩
  | succ n ih =>
    refine ⟨ih.some.succA (i₀+n) ?_⟩
    change _+saGt p i₀ n*_ ≤ _
    linarith [saGtBd (p := p) i₀ n]
end APF.ResGeo.DiracFin
end
end

/- P.M68778 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.PerfectLax
open RMA BinFm
variable {K:Type} [Field K] [Infinite K]
variable (p:ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N:Finset (OnePoint K)) (s:OnePoint K)
/-- 证明frobLim与数乘相容 -/
theorem powEqIm [DecidableEq (OnePoint K)] {M:FMS.{0} K} (w:OnePoint K → OneFil M) (e:ℕ) :
    frobLim p N (fun v => ((p:ℝ≥0)^e)⁻¹ • w v) s =
      ((p:ℝ≥0)^e)⁻¹ • frobLim p (N.image (pNeDeg p e)) (fun v => w ((Frobenius.ofPerfectRing K p).up e v)) (pNeDeg p e s) := by
  have hQ:(p:ℝ≥0)^e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero)
  have := imEqPow p N (fun v => ((p:ℝ≥0)^e)⁻¹ • w v) s e
  simp only [smul_smul, mul_inv_cancel₀ hQ, one_smul] at this
  rw [this, smul_smul, inv_mul_cancel₀ hQ, one_smul]
omit [Infinite K] in
/-- 由截断误差控制距离 -/
theorem distLeMul35 {M:FMS.{0} K} (x:M.F) {A Q:ℝ≥0} (hQ:Q ≠ 0) {R:ℕ} (hR:Q*A ≤ R) :
    dist x (Q⁻¹ • roundedTruncation R (Q • x.truncate A)) ≤ dist x (x.truncate A)+(Q⁻¹:ℝ≥0) * √M.mass := by
  refine (dist_triangle _ (x.truncate A) _).trans (add_le_add le_rfl ?_)
  have exComputableCase:(Q • x.truncate A).LowS (R:ℝ≥0) := ((L2F.lowEqLeft x A).smul Q).mono (by exact_mod_cast hR)
  have e:x.truncate A = Q⁻¹ • Q • x.truncate A := by rw [smul_smul, inv_mul_cancel₀ hQ, one_smul]
  rw [roundedTruncation, exComputableCase.lamE2]
  nth_rw 1 [e]
  rw [RMA.distE]
  exact mul_le_mul_of_nonneg_left ((L2F.distLeMul one_pos _).trans_eq (one_mul _)) (NNReal.coe_nonneg _)
omit [Infinite K] in
/-- 改写证R:ℝ≥0满足x.LowS -/
theorem lowTopLeIff {M:FMS.{0} K} {x:M.F} {R:ℕ} (h:IntStep x R):x.LowS (R:ℝ≥0) := by
  refine ⟨fun a ha => top_unique (h.2.1.ge.trans (x.anti ha)), fun a ha => bot_unique ?_⟩
  rw [h.1 a]
  refine (x.anti ?_).trans h.2.2.le
  exact_mod_cast Int.lt_ceil.2 (show ((R:ℤ):ℝ) < a from by exact_mod_cast ha)
variable {I:Type} {𝒰:Ultrafilter I} {M:I → FMS.{0} K} {M':FMS.{0} K} {U:FMS.UFProd 𝒰 M M'}
  {w:OnePoint K → ∀ i, (M i).F} {y:OnePoint K → OneFil M'} {R:ℕ}
/-- 逐点传递StepIci条件 -/
theorem intIffGt (hw: ∀ v ∈ N, ∀ i, IntStep (w v i) R) (hy: ∀ v ∈ N, StepIci U (w v) (y v)) :
    StepIci U (fun i => frobLim p N (fun v => w v i) s) (frobLim p N y s) := by
  have int: ∀ v ∈ N, IntStep (y v) R := fun v hvAux => (hy v hvAux).mulGeVal (hw v hvAux)
  rw [rangeCondDEq p N y s int, funext fun i => rangeCondDEq p N (fun v => w v i) s fun v hvAux => hw v hvAux i]
  refine stepIff2 (idealEqStep (D := fun i => dPoints N (fun v => w v i) R) (fun _ => rfl) (fun _ => rfl)
    (fun v a => ?_) (valNeZero4 s))
  have hvAux := (N.equivFin.symm v).2
  simp only [dPoints, fun i => (hw _ hvAux i).zId, (int _ hvAux).zId]
  exact (hy _ hvAux).idealEqIio (hw _ hvAux) a
/-- 化简传递StepIci条件 -/
theorem powGt19 (hw: ∀ v ∈ N, ∀ i, IntStep (w v i) R) (hy: ∀ v ∈ N, StepIci U (w v) (y v)) (e:ℕ) :
    StepIci U (fun i => frobLim p N (fun v => ((p:ℝ≥0)^e)⁻¹ • w v i) s)
      (frobLim p N (fun v => ((p:ℝ≥0)^e)⁻¹ • y v) s) := by
  classical
  have hQ:(p:ℝ≥0)^e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero)
  have mem: ∀ v ∈ N.image (pNeDeg p e), (Frobenius.ofPerfectRing K p).up e v ∈ N := fun v hvAux => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hvAux
    rwa [Frobenius.sId5]
  simp only [powEqIm]
  exact (intIffGt p _ _ (fun v hvAux => hw _ (mem v hvAux)) fun v hvAux => hy _ (mem v hvAux)).smul (inv_ne_zero hQ)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
/-- 选取e控制距离 -/
theorem tendstoE {C:ℝ} (hC: ∀ i, (M i).mass ≤ C) {x:OnePoint K → ∀ i, (M i).F} (hx: ∀ v ∈ N, FilterDist 𝒰 (x v))
    {ε:ℝ} (hε:0 < ε): ∃ (e R:ℕ) (w:OnePoint K → ∀ i, (M i).F), (∀ v i, IntStep (w v i) R) ∧
      ∀ᶠ i in (𝒰:Filter I), ∀ v ∈ N, dist (x v i) (((p:ℝ≥0)^e)⁻¹ • w v i) ≤ ε := by
  obtain ⟨A, hA⟩ := filterBd2 N hx (half_pos hε)
  have hp:(1:ℝ) < p := by exact_mod_cast (Fact.out:p.Prime).one_lt
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (√C/(ε/2)) hp
  have hQ:(p:ℝ≥0)^e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero)
  refine ⟨e, ⌈(p:ℝ≥0)^e*A⌉₊, fun v i => roundedTruncation _ ((p:ℝ≥0)^e • (x v i).truncate A),
    fun v i => rangeStep _ _, hA.mono fun i hi v hvAux => (distLeMul35 _ hQ (Nat.le_ceil _)).trans ?_⟩
  have small:((((p:ℝ≥0)^e)⁻¹:ℝ≥0):ℝ) * √(M i).mass ≤ ε/2 := by
    push_cast
    rw [inv_mul_le_iff₀ (by positivity)]
    exact (Real.sqrt_le_sqrt (hC i)).trans ((div_lt_iff₀ (half_pos hε)).1 he).le
  linarith [hi v hvAux]
end APF.ResGeo.PerfectLax
end
end

/- P.M83911 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
section
namespace ResGeo
end ResGeo
open APF.ResGeo
open RMA CAT0 BinFm
variable {K:Type} [Field K] [Infinite K] {M:FMS.{0} K}
variable (p:ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N:Finset (OnePoint K)) (z z':OnePoint K → OneFil M) (s:OnePoint K)
/-- 用和式控制cPair -/
theorem ResGeo.matBd185 {V:OneFil M} (h:cPair V (frobLim p N z s) ≤ ∑ v ∈ N, cPair V (z v)) (a:ℝ) :
    cPair (L2F.ofLatEl (V.step a)) (frobLim p N z s) ≤ ∑ v ∈ N, cPair (L2F.ofLatEl (V.step a)) (z v) :=
  L2F.matBd80 N (fun _ => PerfectLax.matBd63 p N z s _) (sum12 p N z s) h a
/-- 化简证stepH4与frobLim换序 -/
theorem ResGeo.stepCondId7 (C:M.AntiD)
    (h: ∀ j, cPair (L2F.ofLatEl (C.c j)) (frobLim p N z s) ≤ ∑ v ∈ N, cPair (L2F.ofLatEl (C.c j)) (z v)) :
    C.stepH4 (frobLim p N z s) = frobLim p N (fun v => C.stepH4 (z v)) s := by
  obtain ⟨ρ, hρ⟩ := castIffApp C
  refine L2F.xEqY5 (PerfectLax.stepBd31 p N z s _ ρ _ hρ (fun j => h _) _ fun _ _ => rfl) ?_
  have mean: ∀ x, (C.stepH4 x).mom1 = x.mom1 := fun x => L2F.msSndEq _ _ _ x
  simp only [sum12, mean, le_refl]
/-- 选取δ控制距离 -/
theorem ResGeo.distBd143 {ε:ℝ} (hε:0 < ε): ∃ δ > 0, ∀ O:OneCoordSub M, FMS.rank O ≤ δ →
    dist (frobLim p N (fun v => constRange ⊤ O le_top (z v)) s) (constRange ⊤ O le_top (frobLim p N z s)) ≤ ε := by
  obtain ⟨A, hA⟩ := PerfectLax.distBd29 N z (show 0 < ε/4 by positivity)
  obtain ⟨w, hw⟩: ∃ w:OnePoint K → OneFil M, w = fun v => (z v).truncate A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩: ∃ B:ℝ, B = 2*(N.card*A)*(2 * ∑ v ∈ N, radius (w v)) := ⟨_, rfl⟩
  have constZeroA:0 ≤ B := hB ▸ mul_nonneg (by positivity) (mul_nonneg two_pos.le (Finset.sum_nonneg fun _ _ => valNN _))
  refine ⟨((ε/2)^2/(B+1))^2, by positivity, fun O hO => ?_⟩
  have tail: ∑ v ∈ N, dist (z v) (w v) < ε/4 := hw ▸ hA
  have h₁ := (distBd8 p N (fun v => constRange ⊤ O le_top (z v)) (fun v => constRange ⊤ O le_top (w v)) s).trans
    (Finset.sum_le_sum fun v _ => distBd96 _ _ _ _ _)
  have h₂ := (distBd96 ⊤ O le_top _ _).trans (distBd8 p N z w s)
  have h₃:dist (constRange ⊤ O le_top (frobLim p N w s)) (frobLim p N (fun v => constRange ⊤ O le_top (w v)) s) ≤ ε/2 := by
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1
      ((PerfectLax.distLeCard14 p N w s A.coe_nonneg (fun v _ => hw ▸ L2F.lowEqLeft _ _) O).trans ?_)
    have root: √(FMS.rank O) ≤ (ε/2)^2/(B+1) := Real.sqrt_le_iff.2 ⟨by positivity, hO⟩
    rw [le_div_iff₀ (by positivity)] at root
    rw [← hB]
    nlinarith [Real.sqrt_nonneg (FMS.rank O)]
  have h₄ := dist_triangle4 (frobLim p N (fun v => constRange ⊤ O le_top (z v)) s)
    (frobLim p N (fun v => constRange ⊤ O le_top (w v)) s) (constRange ⊤ O le_top (frobLim p N w s)) (constRange ⊤ O le_top (frobLim p N z s))
  rw [dist_comm] at h₂ h₃
  linarith
/-- 由截断误差控制距离 -/
theorem ResGeo.distBd215 (A:ℝ≥0):dist (frobLim p N z s) ((frobLim p N z s).truncate (N.card*A)) ≤
    2 * ∑ v ∈ N, dist (z v) ((z v).truncate A) := by
  have exComputableCase:(frobLim p N (fun v => (z v).truncate A) s).LowS (N.card*A:ℝ≥0) := by
    simpa using PerfectLax.card58 p N (fun v => (z v).truncate A) s fun v _ => L2F.lowEqLeft (z v) A
  exact (L2F.distBd53 exComputableCase).trans (mul_le_mul_of_nonneg_left (distBd8 p N z _ s) two_pos.le)
section Ultra
variable {I:Type} {𝒰:Ultrafilter I} {M:I → FMS.{0} K} {M':FMS.{0} K} (U:FMS.UFProd 𝒰 M M') {C:ℝ}
  (hC: ∀ i, (M i).mass ≤ C) (x:OnePoint K → ∀ i, (M i).F)
include hC
omit hC in
/-- 由单调性传递FilterDist条件 -/
theorem ResGeo.filterCardGt (hx: ∀ v ∈ N, FilterDist 𝒰 (x v)):FilterDist 𝒰 fun i => frobLim p N (fun v => x v i) s := by
  intro ε hε
  obtain ⟨A, hA⟩ := filterBd2 N hx (show 0 < ε/(2*N.card+1) by positivity)
  refine ⟨N.card*A, hA.mono fun i hi => (distBd215 p N _ s A).trans ?_⟩
  have sum := Finset.sum_le_card_nsmul N _ _ hi
  have e:ε/(2*N.card+1)*(2*N.card+1) = ε := div_mul_cancel₀ _ (by positivity)
  rw [nsmul_eq_mul] at sum
  nlinarith [show 0 < ε/(2*N.card+1) by positivity]
/-- 由单调性传递StepIci条件 -/
theorem ResGeo.distCardGt (hx: ∀ v ∈ N, FilterDist 𝒰 (x v)) (y:OnePoint K → OneFil M') (hy: ∀ v ∈ N, StepIci U (x v) (y v)) :
    StepIci U (fun i => frobLim p N (fun v => x v i) s) (frobLim p N y s) := by
  obtain ⟨H, hH⟩ := (filterCardGt p N s x hx).exIntMs U hC
  suffices h: ∀ ε > 0, dist H (frobLim p N y s) ≤ 2*N.card*ε by
    have lim:Tendsto (fun ε:ℝ => 2*N.card*ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const_mul (2*N.card:ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    exact dist_le_zero.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall h)) ▸ hH
  intro ε hε
  obtain ⟨e, R, w, hw, opTgt⟩ := PerfectLax.tendstoE p N hC hx hε
  obtain ⟨Q, hQ⟩: ∃ Q:ℝ≥0, Q = ((p:ℝ≥0)^e)⁻¹ := ⟨_, rfl⟩
  have LatticeSubmoduleCondition:Q ≠ 0 := hQ ▸ inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero))
  choose W hW using fun v => (ofForallLam fun i => PerfectLax.lowTopLeIff (hw v i)).exIntMs U hC
  have lim := PerfectLax.powGt19 p N s (fun v _ => hw v) (fun v _ => hW v) e
  rw [← hQ] at opTgt lim
  have lamGt: ∀ v, FilterDist 𝒰 fun i => Q • w v i := fun v =>
    ofForallLam (R := Q*R) fun i => (PerfectLax.lowTopLeIff (hw v i)).smul Q
  have h₁:dist H (frobLim p N (fun v => Q • W v) s) ≤ N.card*ε :=
    hH.filterLeDist hC (filterCardGt p N s x hx) (filterCardGt p N s _ fun v _ => lamGt v) lim <| opTgt.mono fun i hi =>
      (distBd8 p N _ _ s).trans ((Finset.sum_le_card_nsmul N _ _ hi).trans_eq (nsmul_eq_mul _ _))
  have h₂:dist (frobLim p N y s) (frobLim p N (fun v => Q • W v) s) ≤ N.card*ε :=
    (distBd8 p N _ _ s).trans <| (Finset.sum_le_card_nsmul N _ _ fun v hvAux =>
      (hy v hvAux).filterLeDist hC (hx v hvAux) (lamGt v) ((hW v).smul LatticeSubmoduleCondition) (opTgt.mono fun i hi => hi v hvAux)).trans_eq
      (nsmul_eq_mul _ _)
  linarith [dist_triangle_right H (frobLim p N y s) (frobLim p N (fun v => Q • W v) s)]
omit hC [Infinite K] in
/-- 用y刻画StepIci U x y -/
theorem BinFm.iffKeySubmSys {x: ∀ i, (M i).F} (hx:L2F.FilterDist 𝒰 x) (y:M'.F):StepIci U x y ↔ y = U.mvPIffHyperfilter x := by
  have key: ∀ A:ℝ → (SMS.prodSubms fun i => (M i).toSMS).Sub Unit,
      (∀ b w, w ∈ (A b).1 ↔ ∀ i, (fun k => w k i) ∈ ((x i).step b).1) →
      ∀ b, U.hom.app Unit (A b) = U.idlInc fun i => (x i).step b := fun A hA b => by
    rw [show A b = SMS.prodSubmsSub fun i => (x i).step b from SMS.Sub.ext fun w => (hA b w).trans SMS.iffInf2.symm]; rfl
  constructor
  · intro h
    refine L2F.ext (funext fun a => ?_)
    rw [h (fun b => SMS.prodSubmsSub fun i => (x i).step b) (fun _ _ => SMS.iffInf2) a, (U.sub35 Unit).stepEqIio hx]
    rfl
  · rintro rfl A hA a
    rw [(U.sub35 Unit).stepEqIio hx]
    simp only [key A hA, FMS.UFProd.clsEqInc]
/-- frobLim与mvPIffHyperfilter换序 -/
theorem ResGeo.ultraUltrafilterGt (hx: ∀ v ∈ N, L2F.FilterDist 𝒰 (x v)) :
    frobLim p N (fun v => U.mvPIffHyperfilter (x v)) s = U.mvPIffHyperfilter fun i => frobLim p N (fun v => x v i) s :=
  (iffKeySubmSys U (filterCardGt p N s x hx) _).1
    (distCardGt p N s U hC x hx _ fun v hvAux => (iffKeySubmSys U (hx v hvAux) _).2 rfl)
end Ultra
/-- 逐点，把mapF化为frobLim -/
theorem ResGeo.appGtGt {I:Type} {𝒰:Ultrafilter I} (C:I → M.AntiD) {M':FMS.{0} K}
    (U:FMS.UFProd 𝒰 (fun i => (C i).grA) M') {V:OneFil M}
    (hC: ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t)
    (h:cPair V (frobLim p N z s) ≤ ∑ v ∈ N, cPair V (z v)) :
    (U.valPolyLe fun i => (C i).valPolyLe).mapF (frobLim p N z s) =
      frobLim p N (fun v => (U.valPolyLe fun i => (C i).valPolyLe).mapF (z v)) s := by
  simp only [U.appGt]
  rw [ultraUltrafilterGt p N s U (fun i => (C i).valPolyLe.eNNRealLeMetric.le) (fun v i => (C i).valPolyLe.mapF (z v))
    fun v _ => FMS.UFProd.ofForallGt _ _]
  congr 1
  funext i
  refine stepCondId7 p N z s (C i) fun j => ?_
  rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
  · simp only [L2F.topEqConst, L2F.matEqMul, one_mul, sum12, le_refl]
  · simp only [L2F.botEqZero, matEqZero2, Finset.sum_const_zero, le_refl]
  · exact matBd185 p N z s h t
end
end APF
end
end

/- P.M68785 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators Measure
noncomputable section
namespace APF.ResGeo.DiracFin
open RMA BinFm SMS FMS
section Ultra
universe u
variable {I:Type} {𝒰:Ultrafilter I} {L:I → Type u} [∀ i, CRL (L i)] {N:Type u} [CRL N]
  (U:CRL.UFProd 𝒰 L N) {x y z: ∀ i, L2F (L i)} (hx:L2F.FilterDist 𝒰 x)
include hx
/-- 逐点传递L2F.IsOpp条件 -/
theorem limConst (hy:L2F.FilterDist 𝒰 y) (h: ∀ i, L2F.IsOpp (x i) (y i)):L2F.IsOpp (U.mvPIffHyperfilter x) (U.mvPIffHyperfilter y) := by
  rw [L2F.IsOpp, ← (U.limE hx hy).2, funext h]
  exact (U.const4 0).2
/-- 化简传递L2F.stepCan条件 -/
theorem limUnique (hy:L2F.FilterDist 𝒰 y) (hz:L2F.FilterDist 𝒰 z) (o: ∀ i, L2F.IsOpp (x i) (y i))
    (h: ∀ i, L2F.stepCan (x i) (y i) (z i)):L2F.stepCan (U.mvPIffHyperfilter x) (U.mvPIffHyperfilter y) (U.mvPIffHyperfilter z) := by
  have lim := (U.tendstoGtLim hz hx).add (U.tendstoGtLim hz hy)
  simp only [fun i => ((o i).sEqStep (z i)).1 (h i)] at lim
  exact ((limConst U hx hy o).sEqStep _).2 (tendsto_nhds_unique lim tendsto_const_nhds)
/-- 用m控制rankMes -/
theorem mBd14 {g:ℝ} (hg:0 < g) {m:ℝ≥0∞} (hm:m ≠ ∞) (h: ∀ᶠ i in (𝒰:Filter I), UnivFilterH (x i).rankMes g m)
    (a:ℝ):(U.mvPIffHyperfilter x).rankMes {a} ≤ m := by
  have up:(U.mvPIffHyperfilter x).step a ≤ U.cls fun i => (x i).step (a-g/2) :=
    (U.stepEqIio hx a).trans_le (iInf₂_le _ (by simpa using hg))
  have low:(U.cls fun i => (x i).step (a-g/2+g)) ≤ (U.mvPIffHyperfilter x).step (a-g/2+g) := by
    rw [U.stepEqIio hx]
    exact le_iInf₂ fun b hb => OrderHomClass.mono U.cls fun i => (x i).anti (le_of_lt hb)
  have bound := le_of_tendsto (b := m.toReal) ((U.tendstoGtTop8 fun i => (x i).step (a-g/2)).sub
    (U.tendstoGtTop8 fun i => (x i).step (a-g/2+g))) (h.mono fun i hi => by
      rw [← realEqStep3 (x i) (by linarith)]
      exact ENNReal.toReal_mono hm (hi _))
  have sub:({a}:Set ℝ) ⊆ Set.Ico a (a-g/2+g) := by simp; linarith
  refine (measure_mono sub).trans ((ENNReal.toReal_le_toReal (measure_ne_top _ _) hm).1 ?_)
  rw [← measureReal_def, realEqStep3 _ (by linarith)]
  linarith [L2F.strictMonotoneLe up, L2F.strictMonotoneLe low]
end Ultra
variable {K:Type} [Field K] {M:FMS.{0} K} {p:ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K] {L:OnePoint K → OneFil M} {I:Type} {𝒰:Ultrafilter I} {r:I → ℝ} {ν:I → Measure ℝ}
  (S: ∀ i, MetDep p L (r i) (ν i)) {ρ:ℝ≥0} (hr: ∀ i, r i ≤ ρ)
include hr
/-- 构造L2F.FilterDist所需见证 -/
theorem evGeNhdsGt (s:OnePoint K):L2F.FilterDist 𝒰 fun i => (S i).T s := fun ε hε => by
  obtain ⟨A, hA⟩ := ((L2F.tendstoGtDist2 (L s)).eventually (ge_mem_nhds (half_pos hε))).exists
  refine ⟨A+ρ, .of_forall fun i => ?_⟩
  obtain ⟨y, hy, opTgt⟩ := (S i).tail s A
  have := L2F.distBd53 (x := (S i).T s) (R := A+ρ) (hy.mono (by push_cast; linarith [hr i]))
  linarith
include S in
/-- 选取M满足OneTopPlace -/
theorem valuedLeMul (cardBd: ∀ n:ℕ, ∃ g > 0, ∀ᶠ i in (𝒰:Filter I), UnivFilterH (ν i) g (2⁻¹^n))
    [∀ i, SFinite (ν i)] (hM:M.mass = 1): ∃ (M':FMS.{0} K) (φ:M.toSMS.Hom M'.toSMS)
      (hφ: ∀ A:M.Sub Unit, rank (M := M') (φ.app Unit A) = rank A) (L':OnePoint K → OneFil M'),
      OneTopPlace p L' ∧ OnePt2 p L' ∧ (∀ s, dist (L' s) (mapF φ hφ (L s)) ≤ ρ) ∧
      ∀ y, OneInfty L y → OneInfty L' (mapF φ hφ y) := by
  have hC: ∀ i, (S i).N.mass ≤ 1 := fun i => (S i).mass.le
  obtain ⟨M', ⟨U⟩⟩ := subGt 𝒰 (fun i => (S i).N) 1 hC
  have lamGt := evGeNhdsGt (𝒰 := 𝒰) S hr
  have hφ := U.monoInc (.of_forall fun i => appSupCongr (S i).φ (S i).hApp2) Unit
  have hHyperfilterLow: ∀ y, L2F.FilterDist 𝒰 fun i => mapF (S i).φ (S i).hApp2 y := fun y =>
    .boxLim (.of_forall fun i => L2F.stepIdEq _ _ _ y)
  have diag: ∀ y, mapF _ hφ y = U.mvPIffHyperfilter fun i => mapF (S i).φ (S i).hApp2 y := fun y =>
    (U.sub35 Unit).limFilterGt _ _ _ _ _ _ (fun _ => rfl) y
  refine ⟨M', _, hφ, fun s => U.mvPIffHyperfilter fun i => (S i).T s, ⟨fun s s' h => ?_, fun s => ?_⟩,
    fun s a => ?_, fun s => ?_, fun y => impA3 p fun s s' h k => ?_⟩
  · exact limConst _ (lamGt _) (lamGt _) fun i => (S i).setoidGt.topA s s' h
  · rw [ultraUltrafilterGt p _ _ U hC (fun v i => (S i).T v) fun v _ => lamGt v]
    simp only [fun i => (S i).setoidGt.placeA s]
  · have:IsProbabilityMeasure (L (ptEmb p s)).rankMes := isProbabilityMeasure_iff_real.2 ((L2F.rankuniv _).trans hM)
    refine le_zero_iff.1 (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by simp))
      fun n => ?_)
    obtain ⟨g, hg, h⟩ := cardBd n
    exact mBd14 _ (lamGt _) hg (by simp) (h.mono fun i hi => (S i).law _ ▸ hi.icoMono _) a
  · rw [diag]
    exact le_of_tendsto' ((U.sub35 Unit).tendstoGtDist (lamGt s) (hHyperfilterLow _)) fun i => ((S i).dist_le s).trans (hr i)
  · rw [diag]
    exact limUnique _ (lamGt _) (lamGt _) (hHyperfilterLow y) (fun i => (S i).setoidGt.topA s s' h) fun i => (S i).comapBdL s s' y h k
end APF.ResGeo.DiracFin
end
end

/- P.M40893 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K:Type} [Field K] {W:GsGeo K} {Γ Δ:Type}
/-- 分类，将coordPart化为并 -/
theorem valBd8 (A I:Finset MAI):coordPart (A \ I) = coordPart A ⊔ outsidePartL I := by
  refine le_antisymm (fun a b e => ?_) (sup_le (ElimH.valBdBd Finset.sdiff_subset) ElimH.memSdiffLe)
  refine (coordPart A ⊔ outsidePartL I).trans' (y := fun n => if n ∈ A then a n else b n)
    (le_sup_left (a := coordPart A) (ElimH.valBdIff.2 fun n hn => (ite_eq_left hn).symm))
    (le_sup_right (b := outsidePartL I) (ElimH.iffElim.2 fun n hn => ?_))
  split_ifs with h
  exacts [ElimH.valBdIff.1 e n (Finset.mem_sdiff.2 ⟨h, hn⟩), rfl]
/-- 分类，将outsidePartL化为交 -/
theorem valBdE20 (A I:Finset MAI):outsidePartL (A \ I) = coordPart I ⊓ outsidePartL A := by
  refine le_antisymm (le_inf (fun a b e => ElimH.valBdIff.2 fun n hn => ElimH.iffElim.1 e n (by simp [hn]))
    (ElimH.hnLeA Finset.sdiff_subset)) fun a b e => ElimH.iffElim.2 fun n hn => ?_
  by_cases hI:n ∈ I
  exacts [ElimH.valBdIff.1 e.1 n hI, ElimH.iffElim.1 e.2 n fun hA => hn (Finset.mem_sdiff.2 ⟨hA, hI⟩)]
/-- 用外延性，将coordPart化为交 -/
theorem valBdE3 (I J:Finset MAI):coordPart (I ∪ J) = coordPart I ⊓ coordPart J :=
  Setoid.ext fun _ _ => ElimH.valBdIff.trans (Finset.forall_mem_union.trans (and_congr ElimH.valBdIff ElimH.valBdIff).symm)
/-- 分类，将outsidePartL化为并 -/
theorem union7 (I J:Finset MAI):outsidePartL (I ∪ J) = outsidePartL I ⊔ outsidePartL J := by
  refine le_antisymm (fun a b e => ?_)
    (sup_le (ElimH.hnLeA Finset.subset_union_left) (ElimH.hnLeA Finset.subset_union_right))
  refine (outsidePartL I ⊔ outsidePartL J).trans' (y := fun n => if n ∈ I then b n else a n)
    (le_sup_left (a := outsidePartL I) (ElimH.iffElim.2 fun n hn => (ite_eq_right hn).symm))
    (le_sup_right (b := outsidePartL J) (ElimH.iffElim.2 fun n hn => ?_))
  split_ifs with h
  exacts [rfl, ElimH.iffElim.1 e n (by simp [h, hn])]
/-- 把move化为outsidePartL -/
theorem move14 {g:MixRen} {I I':Finset MAI} (hg:Renaming g.1 I') (hd:Disjoint I I') :
    (outsidePartL I).move g.1 = outsidePartL I := by
  have split:outsidePartL I = coordPart I' ⊓ outsidePartL (I ∪ I') := by
    rw [← valBdE20, Finset.union_sdiff_cancel_right hd]
  rw [split, SampPart.move7, hg.valBdE.1, (hg.mono Finset.subset_union_right).valBdE.2]
/-- 按定义，把阶梯值化为app -/
theorem stepEqAct2 (g:MixRen) (y:W.M.F) (t:ℝ):(g • y).step t = (W.act.hom g).app Unit (y.step t) := rfl
/-- 按定义证app属于stepSubspsOn -/
theorem actMem {g:MixRen} {J J':Finset MAI} (h₁:(coordPart J).move g.1 = coordPart J')
    (h₂:(outsidePartL J).move g.1 = outsidePartL J') {U:W.M.Sub Unit} (hU:U ∈ stepSubspsOn PathP.FSF W.F J) :
    (W.act.hom g).app Unit U ∈ stepSubspsOn PathP.FSF W.F J' := by
  obtain ⟨x, a, hx, on, rfl⟩ := hU
  exact ⟨_, a, hx.move g.2, on.move h₁ h₂, W.act_step_eq_step_move g x a hx⟩
/-- stepSubspsOn包含于stepSubspsOn -/
theorem moveSubset {I J:Finset MAI} (h:I ⊆ J):stepSubspsOn PathP.FSF W.F I ⊆ stepSubspsOn PathP.FSF W.F J :=
  fun _ ⟨x, a, hx, on, e⟩ => ⟨x, a, hx, on.elimFin h, e⟩
/-- 由单调性传递StepIntg2条件 -/
theorem StepIntg2.move {g:MixRen} {I I':Finset MAI} (h₁:(coordPart I').move g.1 = coordPart I)
    (h₂:(outsidePartL I').move g.1 = outsidePartL I) {ι:Type} [Fintype ι] {S:W.M.Sub ι} (h:StepIntg2 W I' S) :
    StepIntg2 W I ((W.act.hom g).app ι S) := by
  refine FMS.appMem2 (W.rank_act g ι) (𝒰 := sub66 W I') (fun U ⟨J, hd, hU⟩ => ?_) h
  obtain ⟨A, hg⟩ := g.2
  have keep := (hg.mono (Finset.subset_union_left (s₂ := J))).valBdE
  refine ⟨(A ∪ J) \ I, Finset.disjoint_sdiff, actMem (J := (A ∪ J) \ I') ?_ ?_
    (moveSubset (Finset.subset_sdiff.2 ⟨Finset.subset_union_right, hd.symm⟩) hU)⟩
  · rw [valBd8, valBd8, SampPart.move12, keep.1, h₂]
  · rw [valBdE20, valBdE20, SampPart.move7, keep.2, h₁]
/-- 推出StepIntg W I (g•y) -/
theorem StepIntg.move {g:MixRen} {I I':Finset MAI} (h₁:(coordPart I').move g.1 = coordPart I)
    (h₂:(outsidePartL I').move g.1 = outsidePartL I) {y:W.M.F} (h:StepIntg W I' y):StepIntg W I (g • y) :=
  fun t => (h t).move h₁ h₂
/-- 构造topBot7的见证 -/
theorem topBot7 (𝒰:Set (W.M.Sub Unit)):TopBotSupInfSubtype (W.M.genCl 𝒰 Unit) :=
  ⟨FMS.sMem3 (.top _), FMS.sMem3 (.bot _), (FMS.smsGt4 𝒰).sup, (FMS.smsGt4 𝒰).inf,
    fun _ => FMS.sMem9⟩
/-- 验证条件集满足BoxSum -/
theorem cl5 (I:Finset MAI):BoxSum {y | StepIntg W I y} ∧ IsClosed {y | StepIntg W I y} :=
  have h := topBot7 (sub66 W I)
  ⟨⟨h.stepEqBot, fun c _ => h.stepBd c, fun _ hx _ hy => h.stepEqIcc hx hy⟩, h.isClAuxL⟩
/-- 推出StepIntg W J y -/
theorem StepIntg.mono {I J:Finset MAI} {y:W.M.F} (h:StepIntg W I y) (hJA:J ⊆ I):StepIntg W J y :=
  fun t => FMS.impSubset (𝒰 := sub66 W I) (fun _ hU => hU.imp fun _ hU => ⟨hU.1.mono_left hJA, hU.2⟩) (h t)
/-- 推出StepIntg W I (g•y) -/
theorem StepIntg.g {I I':Finset MAI} {y:W.M.F} (h:StepIntg W I y) {g:MixRen} (hg:Renaming g.1 I')
    (hd:Disjoint I I'):StepIntg W I (g • y) :=
  h.move (hg.moveEqX hd.symm le_rfl) (move14 hg hd)
/-- 改写得RenamingDisjoint I (W.F x) -/
theorem move4 {I:Finset MAI} {x:PathP MAI} (h:x.IsFilOn I):RenamingDisjoint I (W.F x) := fun g _ hg hd => by
  rw [move2 g ⟨I, h⟩, h.moveEqX hg hd.symm]
/-- 选取I满足SMS.GeneratedBy -/
theorem exSubmSys {ι:Type} [Fintype ι] {S:W.M.Sub ι} (h:SMS.GeneratedBy W.stepSubsps ι S) :
    ∃ I, SMS.GeneratedBy (stepSubspsOn PathP.FSF W.F I) ι S := by
  have mono: ∀ {ι:Type} [Fintype ι] {S:W.M.Sub ι} {I J:Finset MAI}, I ⊆ J →
      SMS.GeneratedBy (stepSubspsOn PathP.FSF W.F I) ι S → SMS.GeneratedBy (stepSubspsOn PathP.FSF W.F J) ι S :=
    fun hIJ => SMS.GeneratedBy.mono fun _ hU => .gen (moveSubset hIJ hU)
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b =>
    exact a.elim fun I a => b.elim fun J b =>
      ⟨I ∪ J, (mono Finset.subset_union_left a).inf (mono Finset.subset_union_right b)⟩
  | sup _ _ a b =>
    exact a.elim fun I a => b.elim fun J b =>
      ⟨I ∪ J, (mono Finset.subset_union_left a).sup (mono Finset.subset_union_right b)⟩
  | map t _ a => exact a.imp fun _ a => a.map t
  | comap t _ a => exact a.imp fun _ a => a.comap t
variable [W.IsDense]
/-- 选取T控制RLat.rkDist -/
theorem smsStrictBd {ι:Type} [Fintype ι] (S:W.M.Sub ι) {ε:ℝ} (hε:0 < ε) :
    ∃ T, SMS.GeneratedBy W.stepSubsps ι T ∧ RLat.rkDist S T < ε :=
  (GsGeo.IsDense.dense (W := W) ι).ge (Set.mem_univ S) ε hε
/-- 选取有限集控制dist y y' -/
theorem distLeRange2 (y:W.M.F) {ε:ℝ} (hε:0 < ε): ∃ (I:Finset MAI) (y':W.M.F), dist y y' ≤ ε ∧
    (Set.range y'.step).Finite ∧ ∀ t, SMS.GeneratedBy (stepSubspsOn PathP.FSF W.F I) Unit (y'.step t) := by
  obtain ⟨z, hd, fin, unifEqRoot⟩ := Metric.dense_iff.1 (L2F.dnsMem (𝒟 := {S | SMS.GeneratedBy W.stepSubsps Unit S})
    (.top _) (.bot _) (fun _ a _ b => a.sup b) fun S _ => smsStrictBd S) y ε hε
  have on: ∀ S ∈ fin.toFinset, ∃ I, SMS.GeneratedBy (stepSubspsOn PathP.FSF W.F I) Unit S := fun S hS => by
    obtain ⟨t, rfl⟩ := fin.mem_toFinset.1 hS
    exact exSubmSys (unifEqRoot t)
  choose! I hI using on
  refine ⟨fin.toFinset.biUnion I, z, (Metric.mem_ball'.1 hd).le, fin, fun t => ?_⟩
  have mem:z.step t ∈ fin.toFinset := fin.mem_toFinset.2 ⟨t, rfl⟩
  exact (hI _ mem).mono fun _ hU => .gen (moveSubset (Finset.subset_biUnion_of_mem I mem) hU)
/-- 由同余性得StepIntg W I' y -/
theorem RenamingDisjoint.exMvPEval {I I':Finset MAI} {y:W.M.F} (h:RenamingDisjoint I y) (hd:Disjoint I' I) :
    StepIntg W I' y := by
  intro t ε hε
  obtain ⟨T, hT, opTgt⟩ := smsStrictBd (y.step t) hε
  obtain ⟨J, hJA⟩ := exSubmSys hT
  obtain ⟨σ, size, xE14, indepFunGt, fix⟩ := nId4 I' (I ∪ J)
  obtain ⟨g, hg, -, move⟩ := renamingEqBd σ (fun n => congrArg (· + 2) (size n)) _ fix
  let γ:MixRen := ⟨g, _, hg⟩
  have hy:γ • y = y := h γ _ hg (Finset.disjoint_union_right.2 ⟨hd.symm, indepFunGt.symm.mono_left (by grind)⟩)
  have hJ':Disjoint I' (J.image σ) := Finset.disjoint_left.2 fun n hn hn' => by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn'
    refine Finset.disjoint_left.1 indepFunGt (Finset.mem_image_of_mem σ hn) ?_
    rw [← Equiv.Perm.mul_apply, xE14, Equiv.Perm.one_apply]
    grind
  refine ⟨(W.act.hom γ).app Unit T, (W.act.hom γ).matNeAbs (fun U hU => .gen ?_) hJA, ?_⟩
  · exact ⟨_, hJ', actMem (move J).1 (move J).2 hU⟩
  · rw [← hy, stepEqAct2]
    exact (FMS.subApp (W.rank_act γ Unit) _ _).trans_lt opTgt
end APF.ResGeo
end
end

/- P.M53438 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {K:Type} [Field K]
/-- BelowA含M及φ -/
structure BelowA (W:GsGeo K) where
  M:FMS.{0} K
  φ:M.toSMS.Hom W.M.toSMS
  comapBdL:FMS.SubAppH φ
  F:PathP MAI → M.F
  map_F: ∀ x:PathP MAI, x.FSF → FMS.mapF φ (comapBdL Unit) (F x) = W.F x
  act:FMS.AppD (renamingGroup MAI) M
  map_act: ∀ g ι [Fintype ι] (S:M.Sub ι), φ.app ι ((act.hom g).app ι S) = (W.act.hom g).app ι (φ.app ι S)
namespace BelowA
variable {W:GsGeo K} (b:BelowA W)
/-- 将app值化为(W.F x).step a -/
theorem appEqStep {x:PathP MAI} (h:x.FSF) (a:ℝ):b.φ.app Unit ((b.F x).step a) = (W.F x).step a := by
  rw [← b.map_F x h, FMS.coneEqApp]
/-- 点与超平面中FMS.mapF为单射 -/
theorem injHom:Function.Injective (FMS.mapF b.φ (b.comapBdL Unit)) := (FMS.isoCone _ _).injective
/-- 点与超平面中有b.M.mass=1 -/
theorem eNNRealLeMetric:b.M.mass = 1 := b.comapBdL.eNNRealLeMetric.symm.trans W.mass
/-- 把app化为阶梯值 -/
theorem actEqMove (g:renamingGroup MAI) (x:PathP MAI) (a:ℝ) (h:x.FSF) :
    (b.act.hom g).app Unit ((b.F x).step a) = (b.F (x.move g.1)).step a := b.comapBdL.injMap <| by
  rw [b.map_act, b.appEqStep h, b.appEqStep (h.move g.2), W.act_step_eq_step_move g x a h]
/-- 将FMS.rank化为秩 -/
theorem stepComapBd {x x':PathP MAI} (h:x.FSF) (h':x'.FSF) (a a':ℝ) :
    FMS.rank (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') =
      FMS.rank (M := W.M) ((W.F x).step a ⊓ (W.F x').step a') := by
  rw [← b.comapBdL, b.φ.appE, b.appEqStep h, b.appEqStep h']
/-- 推出HasGsLaw PathP.FSF b.F -/
theorem differentialEqEval:HasGsLaw PathP.FSF b.F := fun I x x' h h' hc p q r hp hq hr a a' =>
  (b.stepComapBd h h' a a').trans (W.chain I x x' h h' hc p q r hp hq hr a a')
/-- 选取p实现FMS.rank等式 -/
theorem subEqSubmSys (x x':PathP MAI) (h:x.FSF) (h':x'.FSF): ∃ p q r, ∀ a a',
    FMS.rank (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') = bivariateTail p q r a a' := by
  simpa only [b.stepComapBd h h'] using W.normal x x' h h'
/-- 改写得b.F (x.dilate ξ)=ξ•b.F x -/
theorem evalIff (ξ:ℝ≥0) (x:PathP MAI) (hξ:ξ ≠ 0) (h:x.FSF):b.F (x.dilate ξ) = ξ • b.F x :=
  b.injHom <| by
    have plus:(x.dilate ξ).FSF := h.imp fun _ hI => hI.evalIff (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ))
    rw [FMS.cone2, b.map_F _ plus, b.map_F _ h, W.scale ξ x hξ h]
/-- 把路径和映到box组合 -/
theorem add (I I':Finset MAI) (x x':PathP MAI) (h:x.IsFilOn I) (h':x'.IsFilOn I') (hd:Disjoint I I') :
    b.F (x.add x') = (APF.RMA.box (b.F x) (b.F x')) := b.injHom <| by
  rw [FMS.coneE, b.map_F _ ⟨_, h.add h' hd⟩, b.map_F _ ⟨_, h⟩, b.map_F _ ⟨_, h'⟩, W.add I I' x x' h h' hd]
/-- 把b.F化为APF.RMA.box -/
theorem lift (ϱ:ℝ≥0) (I:Finset MAI) (x:PathP MAI) (h:x.IsFilOn I) :
    b.F (x.lift ϱ I) = (APF.RMA.box (ϱ • b.F (PathP.F (coordPart I))) (b.F x)) := b.injHom <| by
  rw [FMS.coneE, FMS.cone2, b.map_F _ ⟨_, h.lift ϱ.coe_nonneg⟩, b.map_F _ ⟨I, PathP.zeroLeOneMove le_rfl⟩,
    b.map_F _ ⟨_, h⟩, W.lift ϱ I x h]
/-- 将dist化为距离 -/
theorem dist42 {x x':PathP MAI} (h:x.FSF) (h':x'.FSF):dist (b.F x) (b.F x') = dist (W.F x) (W.F x') := by
  rw [← b.map_F x h, ← b.map_F x' h', (FMS.isoCone _ _).dist_eq]
/-- 将dist化为距离 -/
theorem dist24 (ϱ:ℝ≥0) (I:Finset MAI) (x x':PathP MAI) (h:x.IsFilOn I) (h':x'.IsFilOn I) :
    dist (b.F (x.lift ϱ I)) (b.F (x'.lift ϱ I)) = dist (b.F x) (b.F x') := by
  rw [b.dist42 ⟨_, h.lift ϱ.coe_nonneg⟩ ⟨_, h'.lift ϱ.coe_nonneg⟩, b.dist42 ⟨_, h⟩ ⟨_, h'⟩,
    W.dist_lift ϱ I x x' h h']
/-- 将FMS.rank化为秩 -/
theorem rel42 {ρ κ:Type} [Fintype ρ] (v:Matrix ρ κ K) {y:κ → PathP MAI} (h: ∀ i, (y i).FSF) (a:κ → ℝ) :
    FMS.rank (M := b.M) (⨆ i, SMS.Sub.colImage (fun r => v r i) ((b.F (y i)).step (a i))) =
      FMS.rank (M := W.M) (⨆ i, SMS.Sub.colImage (fun r => v r i) ((W.F (y i)).step (a i))) := by
  rw [← b.comapBdL, b.comapBdL.appE7]
  simp only [b.φ.app6, b.appEqStep (h _)]
/-- 比较rank第2个输入 -/
theorem exSubalgAlgIndep {m:ℕ} (c:BlockCopies m) {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ K)
    (x:κ → Fin m → PathP MAI) (a:κ → ℝ) (h: ∀ i j, (x i j).IsFilOn (c.I j)) :
    FMS.rank (M := b.M) (⨆ i, SMS.Sub.colImage (fun r => v r i) ((b.F (c.pow (x i))).step (a i))) =
      FMS.rank (M := b.M) (⨆ i, SMS.Sub.colImage (fun r => v r i)
        ((b.F (PathP.listSum (List.ofFn (x i)))).step (a i))) := by
  rw [b.rel42 v fun i => (c.ofFnA (h i)).1, b.rel42 v fun i => (c.ofFnA (h i)).2, W.power c v x a h]
/-- 由M和mass构造cardE -/
def cardE:GsGeo K where
  M := b.M
  mass := b.eNNRealLeMetric
  F := b.F
  act := b.act.toAction
  rank_act := b.act.logAbs
  act_step_eq_step_move := b.actEqMove
  chain := b.differentialEqEval
  normal := b.subEqSubmSys
  scale := b.evalIff
  add := b.add
  lift := b.lift
  dist_lift := b.dist24
  power := b.exSubalgAlgIndep
/-- 证明mapF与数乘相容 -/
theorem algMap43 (g:renamingGroup MAI) (y:b.cardE.M.F) :
    FMS.mapF b.φ (b.comapBdL Unit) (g • y) = g • FMS.mapF b.φ (b.comapBdL Unit) y :=
  L2F.ext (funext fun a => b.map_act g Unit (y.step a))
/-- 选取V使b.φ.app Unit V=U -/
theorem cardEqU: ∀ U ∈ W.stepSubsps, ∃ V ∈ b.cardE.stepSubsps, b.φ.app Unit V = U := by
  rintro _ ⟨x, a, h, rfl⟩
  exact ⟨(b.F x).step a, ⟨x, a, h, rfl⟩, b.appEqStep h a⟩
/-- 按定义，将genCl值化为Set.univ -/
theorem cardEqUniv {ι:Type} [Fintype ι] (h: ∀ S:b.M.Sub ι, b.φ.app ι S ∈ W.M.genCl W.stepSubsps ι) :
    b.cardE.M.genCl b.cardE.stepSubsps ι = Set.univ := Set.eq_univ_of_forall fun S ε hε => by
  obtain ⟨B, hB, d⟩ := h S ε hε
  obtain ⟨B', hB', rfl⟩ := FMS.smsEqB b.φ b.cardEqU hB
  exact ⟨B', hB', (b.comapBdL.inrLeCard S B').symm.trans_lt d⟩
end BelowA
/-- 选取b实现Set.range等式 -/
theorem asIdealE (W:GsGeo K) :
    ∃ b:BelowA W, ∀ (ι:Type) [Fintype ι], Set.range (b.φ.app ι) = W.M.genCl W.stepSubsps ι := by
  have filterLoc: ∀ x:PathP MAI, ∃ y:(W.M.gen W.stepSubsps).F, x.FSF →
      FMS.mapF (W.M.gen3 W.stepSubsps) (FMS.genA4 Unit) y = W.F x := fun x => by
    by_cases h:x.FSF
    · obtain ⟨y, hy⟩ := (FMS.rangeEqStep (M := W.M) (𝒰 := W.stepSubsps)).ge
        fun a => FMS.aMem7 (.gen ⟨x, a, h, rfl⟩)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose F hF using filterLoc
  obtain ⟨act, hact⟩ := FMS.AppD.appE2 (𝒰 := W.stepSubsps) ⟨W.act, W.rank_act⟩
    fun g _ hU => FMS.aMem7 (GsGeo.StepGen.arActA (.gen hU) g)
  exact ⟨⟨_, _, FMS.genA4, F, hF, act, hact⟩, fun _ _ => FMS.range31⟩
end APF.ResGeo
end
end

/- P.M46225 -/
section
open Polynomial
open scoped BigOperators
noncomputable section
namespace APF.BinFm
namespace FinCast
open SMS.Sub FMS
variable {K:Type} [Field K] {M:FMS.{0} K} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 逐点证arAct M.W t x属于piSp -/
theorem arActMem10 (t:Matrix κ ι K) {S:M.Sub Unit} {x:ι → M.W} (hx:x ∈ (piSp fun _:ι => S).1) :
    arAct M.W t x ∈ (piSp fun _:κ => S).1 := by
  refine (iffEquiv _ _).2 fun k => ?_
  have e:(fun _:Unit => arAct M.W t x k) = ∑ i, t k i • fun _:Unit => x i := by
    funext; simp [arEqSum]
  rw [e]
  exact S.1.sum_mem fun i _ => S.1.smul_mem _ ((iffEquiv _ _).1 hx i)
/-- 改写证x属于piSp -/
theorem xMem23 [DecidableEq ι] {t:Matrix ι ι K} (ht:t.det ≠ 0) {S:M.Sub Unit} {x:ι → M.W}
    (hx:arAct M.W t x ∈ (piSp fun _:ι => S).1):x ∈ (piSp fun _:ι => S).1 := by
  have := arActMem10 t⁻¹ hx
  rwa [arAct4, Matrix.nonsing_inv_mul t ht.isUnit, arEqEval] at this
/-- 用rank A控制秩 -/
theorem subBd3 (t:Matrix κ ι K) (A:M.Sub ι):rank (M := M) (A.map t) ≤ rank A := by
  rw [rankMapKer t A]
  exact le_add_of_nonneg_right (valNonneg5 _)
/-- 用和控制rank A -/
theorem comapSupLeLe (t:Matrix κ ι K) {A:M.Sub ι} {B Z:M.Sub κ} (h:A.map t ≤ B ⊔ Z) :
    rank A ≤ rank (M := M) (A ⊓ Z.comap t)+rank B := by
  have h₁ := rankMapKer t A
  have h₂ := rankMapKer t (A ⊓ Z.comap t)
  have h₃ := rankinf (M := M) (A.map t) Z
  have h₄ := rankinf B Z
  have h₅ := powSucc (M := M) (sup_le h le_sup_right)
  have h₆ := valNonneg5 (B ⊓ Z)
  rw [comapSm2, inf_assoc, inf_eq_right.2 (monotoneSetoid t (bot_le: ⊥ ≤ Z))] at h₂
  linarith
/-- 比较maxIdealMem在g和g'处 -/
theorem mulAssocLe {g g':Matrix (Fin 2) (Fin 2) K} (hg':g'.det ≠ 0) {c:K} (h:g 0 = c • g' 0)
    {A:ℕ → M.Sub Unit} (hA:Monotone A) (e:ℕ):sm28.maxIdealMem g A e ≤ sm28.maxIdealMem g' A e := by
  have hl:rowPoly g 0 = C c*rowPoly g' 0 := by simp [rowPoly, h, mul_add, mul_assoc]
  have := sm28.matBd27 g hg' LinearMap.id (e := e) (e' := e) id (fun _ _ hr => hA hr) fun i hi =>
    ⟨C c^i*rowPoly g 1^(e-1-i), sm28.degStrictBd (m := 0) (by rw [← C_pow, natDegree_C]) (sm28.degLtSub g hi) le_rfl, by
      simp only [sm28.liMemSm, hl, mul_pow, LinearMap.id_apply, id]; ring⟩
  rwa [sm28.matEqOne23, SMS.Sub.matEqS] at this
/-- 归纳时用和式控制rank (a e) -/
theorem rangeBd14 {a:GradedFam M} {p:K × K} (hp:p ≠ 0)
    (h: ∀ e, (a (e+1)).comap (linMat p.2 (-p.1) e) ≤ a e) (e:ℕ) :
    rank (a e) ≤ ∑ r ∈ Finset.range e, rank (M := M) ((a (r+1)).map (monomialRow p (r+1))) := by
  induction e with
  | zero => rw [sId2 (a 0) ⊥, FMS.rank_bot, Finset.sum_range_zero]
  | succ e ih =>
    rw [Finset.sum_range_succ, rankMapKer (monomialRow p (e+1)), smsSub2 hp, inf_comm, ← comapEqSub]
    linarith [subBd3 (linMat p.2 (-p.1) e) ((a (e+1)).comap (linMat p.2 (-p.1) e)), powSucc (h e)]
/-- 用外延性，把积化为数乘 -/
theorem mulEqEval2 (s:K) {q:K[X]} {e e':ℕ} (h:e+q.natDegree ≤ e') :
    monomialRow (s, 1) e'*polyMat q e e' = q.eval s • monomialRow (s, 1) e := by
  ext _ i
  have hd:(q*X^(i:ℕ)).natDegree < e' :=
    (natDegree_mul_le.trans (add_le_add le_rfl (natDegree_X_pow_le i))).trans_lt (by omega)
  have := eval_eq_sum_range' hd s
  rw [eval_mul, eval_pow, eval_X, Finset.sum_range] at this
  simp [Matrix.mul_apply, monomialRow, polyMat, this, mul_comm]
variable {k:ℕ} (D:Data M k)
/-- 用连乘定义matMat14 -/
def matMat14 (i:ℕ):K[X] := ∏ v, rowPoly (D.g v) 0^i
/-- 用s.card*i控制连乘 -/
theorem natLeCard (s:Finset (Fin k)) (i:ℕ):(∏ v ∈ s, rowPoly (D.g v) 0^i).natDegree ≤ s.card*i :=
  (Polynomial.natDegree_prod_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ i fun _ _ => sm28.natLeN _ 0 i).trans_eq (smul_eq_mul ..))
/-- 推出(matMat14 D i).natDegree≤k*i -/
theorem natLeMul (i:ℕ):(matMat14 D i).natDegree ≤ k*i := by
  simpa [matMat14] using natLeCard D Finset.univ i
/-- 用逆像定义domDeg -/
def domDeg (S:M.Sub Unit) (i:ℕ):GradedFam M := fun e =>
  (D.sections (k*i+e) ⊓ piSp fun _ => S).comap (polyMat (matMat14 D i) e (k*i+e))
/-- 整数运算得x∈(domDeg D S i e).1 -/
theorem xMem17 {S:M.Sub Unit} {i e:ℕ} {x:Fin e → M.W} (hS:x ∈ (piSp fun _ => S).1)
    (hx: ∀ v, x ∈ (sm28.maxIdealMem (D.g v) (fun r => (D.z v).step (D.R v-(i+r:ℕ))) e).1):x ∈ (domDeg D S i e).1 := by
  refine sysActIff.2 ⟨ComapEqTrunc.iffInf.2 fun v => ?_, arActMem10 _ hS⟩
  refine sm28.matBd27 (D.g v) (D.det v) (A' := fun r => (D.z v).step (D.R v-r))
    (LinearMap.mulLeft K (matMat14 D i)) (fun r => i+r) (fun r r' hr => (D.z v).anti ?_) (fun r hr => ?_)
    ⟨x, hx v, rfl⟩
  · exact sub_le_sub_left (by exact_mod_cast hr) _
  · have hd := natLeCard D (Finset.univ.erase v) i
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hd
    obtain ⟨k, rfl⟩: ∃ k', k = k'+1 := ⟨k-1, by have := v.2; omega⟩
    refine ⟨_, sm28.degStrictBd hd (sm28.degLtSub (D.g v) hr) (by simp only [add_mul, add_tsub_cancel_right]; omega), ?_⟩
    rw [LinearMap.mulLeft_apply, matMat14, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), sm28.liMemSm]
    ring
variable [Infinite K]
/-- 选取s使s≠0 -/
theorem evalNeZero10: ∃ s:K, ∀ v, (rowPoly (D.g v) 0).eval s ≠ 0 := by
  have h: ∏ v, rowPoly (D.g v) 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ h => D.det v (by
    have h₀ := congrArg (fun z : Polynomial K => z.coeff 0) h
    have h₁ := congrArg (fun z : Polynomial K => z.coeff 1) h
    simp only [rowPoly, coeff_add, coeff_C_mul, coeff_X_zero, coeff_X_one, coeff_C_zero, coeff_zero, coeff_C_succ,
      mul_zero, zero_add, mul_one, add_zero] at h₀ h₁
    simp [Matrix.det_fin_two, h₀, h₁])
  obtain ⟨s, hs⟩ := (finite_setOfPred_isRoot h).exists_notMem
  rw [Set.mem_ofPred_eq, IsRoot, eval_prod] at hs
  exact ⟨s, fun v => Finset.prod_ne_zero_iff.1 hs v (Finset.mem_univ v)⟩
/-- 用和式控制秩 -/
theorem rangeBd17 (S:M.Sub Unit) (i:ℕ) {p:K × K} (hp:p ≠ 0) (e:ℕ) :
    rank (domDeg D S i e) ≤ ∑ r ∈ Finset.range e, rank (M := M) (S ⊓ (D.saturatedFil.fiber p).step (D.sumR-(k*i+r:ℕ))) := by
  obtain ⟨s, hs⟩ := evalNeZero10 D
  have hs₀:((s, 1):K × K) ≠ 0 := by simp
  have hoff:D.saMvP (-s, -1) := ⟨by simp, fun v h => hs v (by
    simp only [Data.degNeEval] at h
    simp only [rowPoly, eval_add, eval_mul, eval_C, eval_X]
    linear_combination -h)⟩
  have hd := natLeMul D i
  refine (rangeBd14 hs₀ (fun e => ?_) e).trans (Finset.sum_le_sum fun r _ => ?_)
  · have comm:polyMat (matMat14 D i) (e+1) (k*i+e+1)*linMat 1 (-s) e =
        linMat 1 (-s) (k*i+e)*polyMat (matMat14 D i) e (k*i+e) := by
      have h₁:(C (1:K)*X+C (-s)).natDegree ≤ 1 := natDegree_linear_le
      simp only [mat30, sm28.mat180]
      rw [sm28.mat164 _ _ _ fun j hj => sm28.degStrictBd h₁ (sm28.degLtE2 hj) le_rfl,
        sm28.mat164 _ _ _ fun j hj => sm28.degStrictBd hd (sm28.degLtE2 hj) (by omega),
        ← LinearMap.mulLeft_mul, ← LinearMap.mulLeft_mul, mul_comm (matMat14 D i)]
    intro x hx
    have hx':arAct M.W (linMat 1 (-s) (k*i+e)) (arAct M.W (polyMat (matMat14 D i) e (k*i+e)) x) ∈
        (D.sections (k*i+e+1) ⊓ piSp fun _ => S).1 := by
      rw [arAct4, ← comm, ← arAct4]
      exact hx
    exact ⟨(D.comapSmId5 (α := 1) (β := -s) hoff _).le hx'.1, (GradedFam.famGt2 S 1 (-s) _ (by simp)).le hx'.2⟩
  · let 𝔟 := (D.saturatedHull (k*i+r+1)).degLeN (SatF.const S)
    have h₁:(domDeg D S i (r+1)).map (monomialRow (s, 1) (r+1)) ≤ 𝔟.fiber (s, 1) := by
      have hc:(matMat14 D i).eval s ≠ 0 := by
        rw [matMat14, eval_prod]
        exact Finset.prod_ne_zero_iff.2 fun v _ => by rw [eval_pow]; exact pow_ne_zero _ (hs v)
      rw [← smulSmulEq hc.isUnit, ← mulEqEval2 s (e' := k*i+(r+1)) (by omega), ← SMS.Sub.hIdL]
      refine le_iSup_of_le (k*i+r+1) (monoE _ ((comapLeB _ _).trans ?_))
      exact inf_le_inf_right _ (D.leMonotoneLe le_rfl)
    have h₂:𝔟.fiber p ≤ S ⊓ (D.saturatedFil.fiber p).step (D.sumR-(k*i+r:ℕ)) := by
      refine le_inf ((SatF.iSupMonoSubmSysLe (fun _ => inf_le_right) p).trans_eq (SatF.constEqS S p)) ?_
      have:D.sectionAt (D.sumR-(k*i+r:ℕ)) = k*i+r+1 := by
        rw [Data.sectionAt, Int.ceil_sub_natCast, Int.ceil_natCast]
        omega
      rw [Data.stepE4, this]
      exact SatF.iSupMonoSubmSysLe (fun _ => inf_le_left) p
    exact (powSucc h₁).trans (((𝔟.tendstoUniqueEq hs₀).trans (𝔟.tendstoUniqueEq hp).symm).trans_le (powSucc h₂))
end FinCast
end APF.BinFm
end
end

/- P.M63844 -/
section
open scoped BigOperators NNReal
noncomputable section
namespace APF.BinFm
namespace FinCast
open SMS.Sub FMS RMA
variable {K:Type} [Field K] {M:FMS.{0} K} (c:TSmul M)
/-- 用交定义sub30 -/
def sub30 (m:ℤ):M.Sub Unit := c.z.step m ⊓ c.z'.step (-m)
/-- 要求AddIsHom含mem及fix -/
structure AddIsHom (m:ℤ) (π:Module.End K M.W):Prop where
  mem: ∀ w, (fun _ => π w) ∈ (sub30 c m).1
  fix: ∀ w, (fun _ => w) ∈ (sub30 c m).1 → π w = w
  sub: ∀ w, (fun _ => w) ∈ (c.z.step m).1 → (fun _ => w-π w) ∈ (c.z.step (m+1)).1
  zero: ∀ w, (fun _ => w) ∈ (c.z.step (m+1)).1 → π w = 0
  keep: ∀ S:M.Sub Unit, L2F.PairingsAt c.z c.z' S → ∀ w, (fun _ => w) ∈ S.1 → (fun _ => π w) ∈ S.1
/-- 逐点得∃π,AddIsHom c m π -/
theorem tEqPoly (m:ℤ): ∃ π, AddIsHom c m π := by
  obtain ⟨π, idem, suppE, sum, evalNe, up, -, keep⟩ := c.iccIff
  have mulEqSub2: ∀ i w, (π i).1 ((π i).1 w) = (π i).1 w := fun i w =>
    LinearMap.congr_fun (congrArg Subtype.val (idem i)) w
  have hTrunc: ∀ i i', i ≠ i' → ∀ w, (π i).1 ((π i').1 w) = 0 := fun i i' h w =>
    LinearMap.congr_fun (congrArg Subtype.val (suppE i i' h)) w
  have mem: ∀ i w, (fun _ => (π i).1 w) ∈ (sub30 c i).1 := fun i w => (evalNe i).le ⟨fun _ => w, trivial, rfl⟩
  have kill: ∀ i n:ℤ, i < n → ∀ w, (fun _ => w) ∈ (c.z.step n).1 → (π i).1 w = 0 := fun i n h w hw => by
    have:c.z.step n ≤ sub3 (1-π i) ⊤ := (up n).trans_le <| iSup₂_le fun i' hi' => by
      rintro _ ⟨x, -, rfl⟩
      exact ⟨fun u => (π i').1 (x u), trivial, funext fun u => by simp [hTrunc i i' (by omega)]⟩
    obtain ⟨x, -, e⟩ := this hw
    rw [← congrFun e ()]
    simp [mulEqSub2]
  refine ⟨(π m).1, mem m, fun w hw => ?_, fun w hw => ?_, fun w hw => kill m (m+1) (by omega) w ?_,
    fun S hS w hw => (keep S).1 hS m ⟨_, hw, rfl⟩⟩
  · obtain ⟨x, -, e⟩ := (evalNe m).ge hw
    rw [← congrFun e ()]
    exact mulEqSub2 m _
  · have e:(fun _:Unit => w-(π m).1 w) =
        ∑ i ∈ Finset.Icc (-(c.R:ℤ)) c.R, fun _:Unit => (π i).1 (w-(π m).1 w) := by
      funext u
      simpa using (LinearMap.congr_fun (congrArg Subtype.val sum) (w-(π m).1 w)).symm
    rw [e]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases lt_trichotomy i m with h | rfl | h
    · rw [map_sub, kill i m h w hw, hTrunc i m h.ne, sub_zero]
      exact Submodule.zero_mem _
    · rw [map_sub, mulEqSub2, sub_self]
      exact Submodule.zero_mem _
    · exact c.z.anti (by exact_mod_cast h) (mem i _).1
  · exact_mod_cast hw
/-- 逐点证交为底元 -/
theorem stepEqBot17 (m:ℤ):c.z.step (m+1) ⊓ sub30 c m = ⊥ := by
  obtain ⟨π, hπ⟩ := tEqPoly c m
  exact le_bot_iff.1 fun x hx => subIff3.2 (funext fun _ => (hπ.fix _ hx.2).symm.trans (hπ.zero _ hx.1))
/-- 整数运算得sub30 c m=⊥ -/
theorem bot32 {m:ℤ} (h:m < -c.R):sub30 c m = ⊥ :=
  le_bot_iff.1 (inf_le_right.trans ((c.z'.anti (by exact_mod_cast (by omega:(c.R:ℤ)+1 ≤ -m))).trans
    c.isIntIff.2.2.le))
/-- 归纳时用rank T控制和式 -/
theorem rangeBd22 {T:M.Sub Unit} {Y:ℕ → M.Sub Unit} (N:ℕ) (hT: ∀ i < N, Y i ≤ T)
    (hY: ∀ i, Y i ≤ sub30 c (c.R-i)): ∑ i ∈ Finset.range N, rank (Y i) ≤ rank T := by
  have h: ∀ n ≤ N, ∑ i ∈ Finset.range n, rank (Y i) ≤ rank (M := M) (T ⊓ c.z.step ((c.R-n:ℤ)+1)) := by
    intro n hn
    induction n with
    | zero => simpa using valNonneg5 _
    | succ n ih =>
      have h₁ := rankinf (M := M) (T ⊓ c.z.step ((c.R-n:ℤ)+1)) (Y n)
      have h₂:T ⊓ c.z.step ((c.R-n:ℤ)+1) ⊓ Y n = ⊥ :=
        le_bot_iff.1 ((inf_le_inf inf_le_right (hY n)).trans (stepEqBot17 c _).le)
      have h₃:T ⊓ c.z.step ((c.R-n:ℤ)+1) ⊔ Y n ≤ T ⊓ c.z.step ((c.R-(n+1:ℕ):ℤ)+1) :=
        sup_le (inf_le_inf_left _ (c.z.anti (by push_cast; linarith)))
          (le_inf (hT n hn) ((hY n).trans (inf_le_left.trans (c.z.anti (by push_cast; linarith)))))
      rw [h₂, FMS.rank_bot] at h₁
      rw [Finset.sum_range_succ]
      linarith [ih (by omega), powSucc h₃]
  exact (h N le_rfl).trans (powSucc inf_le_left)
/-- 清分母时用阶梯值控制交 -/
theorem stepBd28 {x:M.F} {R q:ℕ} (hx:IntStep x R) (hq:q ≠ 0) (m a:ℤ) :
    sub30 c m ⊓ x.step a ≤ (APF.RMA.box x ((q:ℝ≥0) • c.z')).step (a-q*m:ℤ) := by
  rw [hx.stepEqIcc (c.isIntIff.smul q)]
  refine le_iSup_of_le a (le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans ?_)))
  rw [L2F.stepBd (by exact_mod_cast hq)]
  refine c.z'.anti (le_of_eq ?_)
  push_cast
  field_simp
  ring
/-- 分类证整数运算求arAct的值 -/
theorem arEqLE {q e:ℕ} (x:Fin e → M.W) (i:Fin q) :
    arAct M.W (trunc K q e) x i = if h:(i:ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [arEqSum]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => by simp [trunc, Fin.ext_iff.not.1 hj.symm]) (by simp)]
    simp [trunc]
  · exact Finset.sum_eq_zero fun j _ => by rw [trunc, ite_eq_right (by omega), zero_smul]
/-- 函数属于(𝔟.sub12 g c).1 -/
theorem AddIsHom.ltGeBotLeMem {𝔟:SatF M} {g:Matrix (Fin 2) (Fin 2) K} (_hg:g.det ≠ 0) {e:ℕ} {κ:Fin e → M.W}
    (hκ:arAct M.W (symMat g e) κ ∈ (𝔟.b e).1) {i:Fin e}
    (h: ∀ i':Fin e, (fun _ => κ i') ∈ (c.z.step (c.R-i'+if (i':ℕ) < i then 1 else 0)).1)
    {π} (hπ:AddIsHom c (c.R-i) π):(fun _ => π (κ i)) ∈ (𝔟.sub12 g c).1 := by
  rcases lt_or_ge (2*c.R) i with hi | hi
  · exact bot_le (a := 𝔟.sub12 g c) ((bot32 c (by omega)).le (hπ.mem _))
  have hcell:(fun _ => κ i) ∈ (𝔟.oneLeVal g c.z c.R i).1 := by
    refine le_sup_left (b := c.z.step (c.R-i+1)) (a := SMS.Sub.map _ _) ⟨arAct M.W (trunc K _ e) κ, ⟨?_, ?_⟩, ?_⟩
    · exact le_iSup (fun e => (((𝔟.b e).comap (symMat g e)).map (trunc K (2*c.R+1) e):M.Sub _)) e ⟨κ, hκ, rfl⟩
    · refine (iffEquiv _ _).2 fun i' => ?_
      rw [arEqLE]
      by_cases h₁:(i':ℕ) < e
      · rw [dite_eq_left h₁]
        exact h ⟨i', h₁⟩
      · rw [dite_eq_right h₁]
        exact Submodule.zero_mem _
    · funext _
      rw [arEqSum, Finset.sum_eq_single ⟨i, by omega⟩
        (fun j _ hj => by rw [coordA, ite_eq_right fun h => hj (Fin.ext h), zero_smul]) (by simp)]
      simp [coordA, arEqLE]
  rw [← SatF.step29 𝔟 c i hi] at hcell
  obtain ⟨y, hy, y', hy', e⟩ := addIff3.1 hcell
  rw [← congrFun e (), Pi.add_apply, map_add, hπ.zero (y' ()) (by simpa using hy'), add_zero]
  exact hπ.keep _ (SatF.sMonBd 𝔟 c) _ hy.1
/-- 归纳，把二重和化为有限和 -/
theorem range26 (f:ℕ → ℝ) (N:ℕ) :
    ∑ d ∈ Finset.range N, ∑ i ∈ Finset.range (d+1), f i = ∑ i ∈ Finset.range N, (N-i:ℝ)*f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc,
      ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring
variable {x:M.F} {R:ℕ}
/-- 由le_induction推得range28 -/
theorem range28 (hx:IntStep x R) {N:ℕ} (hN:2*R ≤ N) :
    ∑ i ∈ Finset.range N, rank (x.step (R-i)) = x.mom1+(N-R)*M.mass ∧
    ∑ i ∈ Finset.range N, (N-i:ℝ)*rank (x.step (R-i)) =
      (radius x^2+(2*(N-R)+1)*x.mom1+(N-R)*(N-R+1)*M.mass)/2 := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h₁ := hx.addEqRange
    have h₂ := hx.powEqRk
    have e: ∑ i ∈ Finset.range (2*R), ((2*R:ℕ)-i:ℝ)*rank (x.step (R-i)) =
        (∑ i ∈ Finset.range (2*R), (2*(R-i:ℝ)-1)*rank (x.step (R-i)) +
          (2*R+1) * ∑ i ∈ Finset.range (2*R), rank (x.step (R-i)))/2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [e, ← h₁, h₂]
    push_cast
    constructor <;> ring
  | succ N hN ih =>
    have top:rank (x.step (R-N)) = M.mass := by
      have:(2*R:ℝ) ≤ N := by exact_mod_cast hN
      rw [top_unique (hx.2.1.ge.trans (x.anti (by linarith)))]
      rfl
    rw [← range26] at ih ⊢
    rw [Finset.sum_range_succ _ N, Finset.sum_range_succ _ N, Finset.sum_range_succ _ N, ih.1, ih.2, top]
    push_cast
    constructor <;> ring
/-- 逐项时用和控制和式 -/
theorem rangeLeAdd4 (hx:IntStep x R) {a:ℝ} {s:ℕ} (ha:a+s = R) {n:ℕ} (hn:2*R ≤ n) :
    ∑ d ∈ Finset.range (n+1), ∑ i ∈ Finset.range (d+1), rank (x.step (a-i)) ≤
      ((n+2).choose 2:ℕ)*M.mass-(n+1)*ResGeo.onePt11 x a+ResGeo.onePt10 x a := by
  have h := (range28 hx (N := s+(n+1)) (by omega)).2
  have h₀:0 ≤ ∑ i ∈ Finset.range s, ((s+(n+1):ℕ)-i:ℝ)*rank (x.step (R-i)) :=
    Finset.sum_nonneg fun i hi => mul_nonneg
      (sub_nonneg.2 (by have := Finset.mem_range.1 hi; exact_mod_cast (by omega))) (valNonneg5 _)
  have e: ∑ i ∈ Finset.range (n+1), ((s+(n+1):ℕ)-(s+i:ℕ):ℝ)*rank (x.step (R-(s+i:ℕ))) =
      ∑ i ∈ Finset.range (n+1), ((n+1:ℕ)-i:ℝ)*rank (x.step (a-i)) :=
    Finset.sum_congr rfl fun i _ => by
      rw [show (R-(s+i:ℕ):ℝ) = a-i by push_cast; linarith]
      push_cast
      ring
  rw [Finset.sum_range_add, e, ← ha] at h
  rw [← ha] at h₀
  rw [range26, Nat.cast_choose_two, ResGeo.onePt11, ResGeo.onePt10]
  push_cast at h h₀ ⊢
  linarith
end FinCast
end APF.BinFm
end
end

/- P.M22760 -/
section
open scoped BigOperators
noncomputable section
namespace APF.ResGeo
namespace MvPCarrier
open BinFm MvPolynomial
variable {K:Type} [Field K] {n:ℕ}
/-- 将求和化为n -/
theorem pEqRange (m:ProjH n): ∑ i, m.1 i = n := (Finset.mem_piAntidiag.1 m.2).1
/-- 以a为首项构造mk -/
def mk (a:Fin 3 → ℕ) (h: ∑ i, a i = n):ProjH n := ⟨a, Finset.mem_piAntidiag.2 ⟨h, fun _ _ => Finset.mem_univ _⟩⟩
/-- 把函数写成有限支撑形式 -/
def eeA (m:ProjH n):Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm m.1
/-- 按定义得eeA m i=m.1 i -/
@[simp] theorem arEq2 (m:ProjH n) (i:Fin 3):eeA m i = m.1 i := rfl
/-- 用外延性证eeA为单射 -/
theorem inj21:Function.Injective (eeA:ProjH n → _) := fun _ _ h =>
  Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h)
/-- 改写得(eeA m).degree=n -/
theorem degEqN4 (m:ProjH n):(eeA m).degree = n := by
  rw [Finsupp.degree_eq_sum]; exact pEqRange m
/-- 换指标，将和写作n值 -/
theorem addEqN (σ:Equiv.Perm (Fin 3)) (m:ProjH n):m.1 (σ 0)+m.1 (σ 1)+m.1 (σ 2) = n := by
  have := pEqRange m
  rwa [← Equiv.sum_comp σ, Fin.sum_univ_three] at this
/-- 逐点，将f展开为系数和 -/
theorem fEqCoeff2 {f:MvPolynomial (Fin 3) K} (hf:f.IsHomogeneous n) :
    f = ∑ m:ProjH n, monomial (eeA m) (f.coeff (eeA m)) := by
  ext a
  rw [coeff_sum]
  by_cases ha:a.degree = n
  · let m:ProjH n := mk a (by rw [← ha, Finsupp.degree_eq_sum])
    have hm:eeA m = a := Finsupp.ext fun _ => rfl
    rw [Finset.sum_eq_single m (fun m' _ h => ?_) (by simp), hm, coeff_monomial, ite_eq_left rfl]
    rw [coeff_monomial, ite_eq_right fun e => h (inj21 (e.trans hm.symm))]
  · rw [hf.coeff_eq_zero ha]
    refine (Finset.sum_eq_zero fun m _ => ?_).symm
    rw [coeff_monomial, ite_eq_right fun e => ha (by rw [← e, degEqN4])]
/-- 用求和定义degNeEval -/
def degNeEval (g:Matrix (Fin 3) (Fin 3) K) (r:Fin 3):MvPolynomial (Fin 3) K := ∑ i, C (g r i)*X i
/-- 用连乘定义scalarIm -/
def scalarIm (g:Matrix (Fin 3) (Fin 3) K) (a:Fin 3 → ℕ):MvPolynomial (Fin 3) K := ∏ r, degNeEval g r^a r
/-- 按定义，把mat210化为系数 -/
theorem scalarIm8 (g:Matrix (Fin 3) (Fin 3) K) (m m':ProjH n) :
    mat210 g n m m' = (scalarIm g m'.1).coeff (eeA m) := rfl
/-- 推出(degNeEval g r).IsHomogeneous 1 -/
theorem isHom6 (g:Matrix (Fin 3) (Fin 3) K) (r:Fin 3):(degNeEval g r).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X K i).C_mul _
/-- 化简证明scalarIsHom -/
theorem scalarIsHom (g:Matrix (Fin 3) (Fin 3) K) (m:ProjH n):(scalarIm g m.1).IsHomogeneous n := by
  have := IsHomogeneous.prod Finset.univ (fun r => degNeEval g r^m.1 r) m.1 fun r _ => by
    simpa using (isHom6 g r).pow (m.1 r)
  rwa [pEqRange] at this
/-- 化简得degNeEval g r=X i -/
theorem sumEqSingleEq2 {g:Matrix (Fin 3) (Fin 3) K} {r i:Fin 3} (h:g r = Pi.single i 1):degNeEval g r = X i := by
  rw [degNeEval, Finset.sum_eq_single i (fun k _ hk => by simp [h, hk]) (by simp)]
  simp [h]
/-- 把幂乘积化为单项式 -/
theorem mvPEqMonomial3 (m:ProjH n):(∏ r, X r^m.1 r:MvPolynomial (Fin 3) K) = monomial (eeA m) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  rfl
/-- 逐点证mat210为一 -/
theorem matEqOne22:mat210 (1:Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  have: ∀ r, degNeEval (1:Matrix (Fin 3) (Fin 3) K) r = X r := fun r =>
    sumEqSingleEq2 (funext fun i => by simp [Matrix.one_apply, Pi.single_apply, eq_comm])
  simp [scalarIm8, scalarIm, this, mvPEqMonomial3, coeff_monomial, Matrix.one_apply, inj21.eq_iff, eq_comm]
/-- 把代数求值化为degNeEval -/
theorem eval103 (g γ:Matrix (Fin 3) (Fin 3) K) (r:Fin 3):aeval (degNeEval γ) (degNeEval g r) = degNeEval (g*γ) r := by
  simp only [degNeEval, map_sum, map_mul, aeval_C, aeval_X, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    algebraMap_eq, mul_assoc]
  exact Finset.sum_comm
/-- 逐点证mat210保持乘法 -/
theorem mul107 (g γ:Matrix (Fin 3) (Fin 3) K):mat210 (g*γ) n = mat210 γ n*mat210 g n := by
  ext m m'
  have e:scalarIm (g*γ) m'.1 = aeval (degNeEval γ) (scalarIm g m'.1) := by simp only [scalarIm, map_prod, map_pow, eval103]
  rw [scalarIm8, e, fEqCoeff2 (scalarIsHom g m'), map_sum, coeff_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aeval_monomial, algebraMap_eq, coeff_C_mul, Finsupp.prod_fintype _ _ (by simp), mul_comm]
  rfl
/-- 由mk构造up -/
def up (i:Fin 3) (m:ProjH n):ProjH (n+1) :=
  mk (m.1+Pi.single i 1) (by simp [Finset.sum_add_distrib, pEqRange])
/-- 核对(up i m).1 k与和相等 -/
theorem algMap54 (i:Fin 3) (m:ProjH n) (k:Fin 3):(up i m).1 k = m.1 k+if k = i then 1 else 0 := by
  simp [up, mk, Pi.single_apply]
/-- 用外延性证up为单射 -/
theorem inj8 (i:Fin 3):Function.Injective (up i:ProjH n → _) := fun _ _ h =>
  Subtype.ext (add_right_cancel (congrArg Subtype.val h))
/-- 逐点得∃m',up i m'=m -/
theorem neZeroLeLog {i:Fin 3} {m:ProjH (n+1)} (h:m.1 i ≠ 0): ∃ m', up i m' = m := by
  have hs := pEqRange m
  rw [Fin.sum_univ_three] at hs
  refine ⟨mk (fun k => m.1 k-if k = i then 1 else 0) ?_, Subtype.ext (funext fun k => ?_)⟩
  · rw [Fin.sum_univ_three]
    fin_cases i <;> simp at h ⊢ <;> omega
  · rw [algMap54]
    by_cases hk:k = i
    · subst hk
      simp only [mk, ite_true]
      omega
    · simp [mk, hk]
/-- 逐点核对mat210的等式 -/
theorem add621 {g:Matrix (Fin 3) (Fin 3) K} {r i:Fin 3} (h:g r = Pi.single i 1) (m m':ProjH n) :
    mat210 g (n+1) (up i m) (up r m') = mat210 g n m m' := by
  have e₁:scalarIm g (up r m').1 = X i*scalarIm g m'.1 := by
    simp only [scalarIm, algMap54, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true, sumEqSingleEq2 h, mul_comm]
  have e₂:eeA (up i m) = Finsupp.single i 1+eeA m := Finsupp.ext fun k => by
    simp [algMap54, Finsupp.single_apply, eq_comm, add_comm]
  rw [scalarIm8, scalarIm8, e₁, e₂, coeff_X_mul]
variable {W:Type} [AddCommGroup W] [Module K W]
/-- 反证，将复合写作arAct值 -/
theorem arAct64 {g:Matrix (Fin 3) (Fin 3) K} {r i:Fin 3} (h:g r = Pi.single i 1) {y:ProjH (n+1) → W}
    (hy: ∀ m, m.1 r = 0 → y m = 0):arAct W (mat210 g (n+1)) y ∘ up i = arAct W (mat210 g n) (y ∘ up r) := by
  funext m
  rw [Function.comp_apply, arEqSum, arEqSum]
  refine (Fintype.sum_of_injective (up r) (inj8 r) _ _ (fun m' hm' => ?_) fun m' => ?_).symm
  · rw [hy m' (by_contra fun h => hm' (neZeroLeLog h)), smul_zero]
  · rw [add621 h]; rfl
/-- 由mk构造slice -/
def slice (σ:Equiv.Perm (Fin 3)) {d:ℕ} (hd:d ≤ n) (r:Fin (d+1)):ProjH n :=
  mk (fun i => ![(r:ℕ), d-r, n-d] (σ.symm i)) (by
    rw [← Equiv.sum_comp σ, Fin.sum_univ_three]
    have := r.2
    simp
    omega)
section
variable (σ:Equiv.Perm (Fin 3)) {d:ℕ} (hd:d ≤ n) (r:Fin (d+1))
/-- 化简得(slice σ hd r).1 (σ 0)=r -/
theorem sliceEqR:(slice σ hd r).1 (σ 0) = r := by simp [slice, mk]
/-- 化简得(slice σ hd r).1 (σ 1)=d-r -/
theorem sliceEqSub2:(slice σ hd r).1 (σ 1) = d-r := by simp [slice, mk]
/-- 化简得(slice σ hd r).1 (σ 2)=n-d -/
theorem sliceEqSub:(slice σ hd r).1 (σ 2) = n-d := by simp [slice, mk]
end
/-- 逐点得m=m' -/
theorem mE21 (σ:Equiv.Perm (Fin 3)) {m m':ProjH n} (h₀:m.1 (σ 0) = m'.1 (σ 0))
    (h₂:m.1 (σ 2) = m'.1 (σ 2)):m = m' := by
  have := addEqN σ m
  have := addEqN σ m'
  refine Subtype.ext (funext fun i => ?_)
  obtain ⟨k, rfl⟩ := σ.surjective i
  fin_cases k
  exacts [h₀, by simp only [Fin.mk_one]; omega, h₂]
/-- 用外延性证slice σ hd为单射 -/
theorem injSlice (σ:Equiv.Perm (Fin 3)) {d:ℕ} (hd:d ≤ n):Function.Injective (slice σ hd) :=
  fun r r' h => Fin.ext (by rw [← sliceEqR σ hd r, h, sliceEqR])
/-- 整数运算得∃r,slice σ hd r=m -/
theorem isFinEqStep (σ:Equiv.Perm (Fin 3)) {d:ℕ} (hd:d ≤ n) {m:ProjH n} (h:m.1 (σ 2) = n-d) :
    ∃ r, slice σ hd r = m := by
  have := addEqN σ m
  exact ⟨⟨m.1 (σ 0), by omega⟩, mE21 σ (sliceEqR ..) (by rw [sliceEqSub, h])⟩
open Polynomial in
/-- 用代数求值定义aevalNeZero -/
def aevalNeZero (K:Type) [Field K] (τ:Equiv.Perm (Fin 3)):MvPolynomial (Fin 3) K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun i => ![Polynomial.C Polynomial.X, 1, Polynomial.X] (τ.symm i)
/-- 分类，将系数写作f.coeff值 -/
theorem coeff33 (τ:Equiv.Perm (Fin 3)) {f:MvPolynomial (Fin 3) K} (hf:f.IsHomogeneous n) (m:ProjH n) :
    ((aevalNeZero K τ f).coeff (m.1 (τ 2))).coeff (m.1 (τ 0)) = f.coeff (eeA m) := by
  have e: ∀ (a:ProjH n) (c:K), aevalNeZero K τ (monomial (eeA a) c) =
      Polynomial.monomial (a.1 (τ 2)) (Polynomial.monomial (a.1 (τ 0)) c) := fun a c => by
    rw [aevalNeZero, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), ← Equiv.prod_comp τ, Fin.prod_univ_three]
    simp [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc]
  conv_lhs => rw [fEqCoeff2 hf]
  simp only [map_sum, e, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
  rw [Finset.sum_eq_single m (fun a _ h => ?_) (by simp)]
  · simp
  · split_ifs with h₂
    · rw [Polynomial.coeff_monomial_apply, ite_eq_right fun h₀ => h (mE21 τ h₀ h₂)]
    · rfl
/-- 将g.submatrix化为矩阵 -/
def SubmatCond (g:Matrix (Fin 3) (Fin 3) K) (σ τ:Equiv.Perm (Fin 3)) (h:Matrix (Fin 2) (Fin 2) K):Prop :=
  g.submatrix σ τ = !![h 0 0, h 0 1, 0; h 1 0, h 1 1, 0; 0, 0, 1]
variable {g:Matrix (Fin 3) (Fin 3) K} {σ τ:Equiv.Perm (Fin 3)} {h:Matrix (Fin 2) (Fin 2) K}
/-- 把aevalNeZero化为单项式 -/
theorem SubmatCond.scalarEqPoly (hg:SubmatCond g σ τ h) (a:Fin 3 → ℕ):aevalNeZero K τ (scalarIm g a) =
    Polynomial.monomial (a (σ 2)) (rowPoly h 0^a (σ 0)*rowPoly h 1^a (σ 1)) := by
  have e: ∀ r, aevalNeZero K τ (degNeEval g (σ r)) = ![Polynomial.C (rowPoly h 0), Polynomial.C (rowPoly h 1), Polynomial.X] r := by
    intro r
    have hr: ∀ i, g (σ r) (τ i) = !![h 0 0, h 0 1, 0; h 1 0, h 1 1, 0; 0, 0, 1] r i := fun i =>
      congrFun (congrFun hg r) i
    rw [degNeEval, ← Equiv.sum_comp τ, Fin.sum_univ_three, hr, hr, hr]
    fin_cases r <;> simp [aevalNeZero, rowPoly]
  rw [scalarIm, ← Equiv.prod_comp σ, Fin.prod_univ_three]
  simp [e, ← Polynomial.C_mul_X_pow_eq_monomial]
/-- 逐点，将复合写作arAct值 -/
theorem SubmatCond.arAct45 (hg:SubmatCond g σ τ h) {d:ℕ} (hd:d ≤ n) (y:ProjH n → W) :
    arAct W (mat210 g n) y ∘ slice τ hd = arAct W (symMat h (d+1)) (y ∘ slice σ hd) := by
  funext r
  have e: ∀ m', mat210 g n (slice τ hd r) m' =
      if m'.1 (σ 2) = n-d then (rowPoly h 0^m'.1 (σ 0)*rowPoly h 1^m'.1 (σ 1)).coeff r else 0 := fun m' => by
    rw [scalarIm8, ← coeff33 τ (scalarIsHom g m'), hg.scalarEqPoly, sliceEqR, sliceEqSub,
      Polynomial.coeff_monomial_apply]
    split_ifs <;> rfl
  rw [Function.comp_apply, arEqSum, arEqSum]
  refine (Fintype.sum_of_injective (slice σ hd) (injSlice σ hd) _ _ (fun m' hm' => ?_) fun r' => ?_).symm
  · rw [e, ite_eq_right fun h => hm' (isFinEqStep σ hd h), zero_smul]
  · rw [e, ite_eq_left (sliceEqSub ..), sliceEqR, sliceEqSub2]
    rfl
end MvPCarrier
end APF.ResGeo
end
end

/- P.M53960 -/
section
open scoped BigOperators
noncomputable section
namespace APF.ResGeo
namespace FinCast
open BinFm BinFm.FinCast SMS.Sub FMS MvPCarrier
variable {K:Type} [Field K] {M:FMS.{0} K} {p:ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
/-- 改写得(onePt7 p K).card=p+1 -/
theorem oneEqAdd2:(onePt7 p K).card = p+1 := by
  have:Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [onePt7, Finset.card_map, Finset.card_univ, this, Fintype.card_option, ZMod.card]
/-- 把sumR化为积 -/
theorem oneEqAdd3 (z:OnePoint K → M.F) (R:ℕ):(dPoints (onePt7 p K) z R).sumR = (p+1)*R := by
  simp [Data.sumR, dPoints, oneEqAdd2]
/-- 改写证使g与toZeroMat相等 -/
theorem yId4 {y:OnePoint (ZMod p) → M.F} {R:ℕ} (hy: ∀ t, IntStep (y t) R) (v:Fin (onePt7 p K).card) :
    ∃ t, (dPoints (onePt7 p K) (onePt6 p y) R).g v = toZeroMat (ptEmb p t) ∧
      (dPoints (onePt7 p K) (onePt6 p y) R).z v = y t := by
  obtain ⟨t, -, ht⟩ := Finset.mem_map.1 ((onePt7 p K).equivFin.symm v).2
  refine ⟨t, congrArg toZeroMat ht.symm, ?_⟩
  change roundedTruncation R (y (Function.invFun (ptEmb p) ((onePt7 p K).equivFin.symm v).1)) = _
  rw [← ht, Function.leftInverse_invFun (ptEmb p).injective, (hy t).zId]
variable (K) in
/-- 由j.elim构造mat408 -/
def mat408 (j:OnePoint (ZMod p)):Matrix (Fin 2) (Fin 2) K :=
  j.elim !![0, 1; 1, 0] fun s => !![1, algebraMap _ K s; 0, 1]
/-- 用矩阵定义mvPDvdEval -/
def mvPDvdEval (a:K):Matrix (Fin 3) (Fin 3) K := !![1, a, 0; 0, 1, 0; 0, 0, 1]
/-- 分情形证行列式非零 -/
theorem matNeZero57 (j:OnePoint (ZMod p)):(mat408 K j).det ≠ 0 := by
  cases j <;> simp [mat408]
/-- 分情形证行列式非零 -/
theorem mat344 (j:OnePoint (ZMod p)) (a:ZMod p):(mat165 (K := K) p j a).det ≠ 0 := by
  cases j <;> simp [mat165, Matrix.det_fin_three]
/-- 将mat165值化为Pi.single 0 1 -/
theorem mat392 (j:OnePoint (ZMod p)) (a:ZMod p):mat165 (K := K) p j a 1 = Pi.single 0 1 := by
  funext i
  cases j <;> fin_cases i <;> simp [mat165]
/-- 用外延性，将mat165化为积 -/
theorem mat615 (j:OnePoint (ZMod p)) (a:ZMod p) :
    mat165 (K := K) p j a = mvPDvdEval (algebraMap _ K a)*mat165 p j 0 := by
  ext r i
  cases j <;> fin_cases r <;> fin_cases i <;> simp [mat165, mvPDvdEval, Matrix.mul_apply, Fin.sum_univ_three]
/-- 用外延性验证SubmatCond -/
theorem submatrixMat (j:OnePoint (ZMod p)) :
    SubmatCond (mat165 (K := K) p j 0) (Equiv.swap 1 2) (finRotate 3) (mat408 K j) := by
  ext r i
  cases j <;> fin_cases r <;> fin_cases i <;> simp [mat165, mat408, Equiv.swap_apply_def]
/-- 用外延性验证SubmatCond -/
theorem submatrixEquiv (a:K):SubmatCond (mvPDvdEval a) 1 (Equiv.swap 0 1) !![a, 1; 1, 0] := by
  ext r i
  fin_cases r <;> fin_cases i <;> simp [mvPDvdEval, Equiv.swap_apply_def]
/-- 将arAct值化为y -/
theorem arEqY2 {g:Matrix (Fin 3) (Fin 3) K} (hg:g.det ≠ 0) {n:ℕ} (y:ProjH n → M.W) :
    arAct M.W (mat210 g⁻¹ n) (arAct M.W (mat210 g n) y) = y := by
  rw [arAct4, ← mul107, Matrix.mul_nonsing_inv g hg.isUnit, matEqOne22, arEqEval]
variable (P:ComputableIrr p M) {n:ℕ}
/-- 化简证属于(P.E n).1的判据 -/
theorem stepIff {x:ProjH n → M.W}:x ∈ (P.E n).1 ↔ (∀ m:ProjH n, (fun _ => x m) ∈ (P.c.z.step (P.c.R-m.1 0)).1) ∧
    ∀ j a, x ∈ (sub63 (mat165 p j a) (P.z j a) P.c.R n).1 := by
  rw [ComputableIrr.E, iffIff, sub63, matEqOne22, SMS.Sub.matEqS, iffEquiv]
  simp only [ComapEqTrunc.iffInf]
/-- 取点与超平面中的交 -/
def differentialEqEval (n i:ℕ):M.Sub (ProjH n) :=
  P.E n ⊓ piSp fun m:ProjH n => P.c.z.step (P.c.R-m.1 0+if m.1 0 < i then 1 else 0)
/-- 化简证函数属于P.c.z.step -/
theorem stepSubLe {i:ℕ} {j:OnePoint (ZMod p)} {y:ProjH n → M.W}
    (hy:arAct M.W (mat210 (mat165 (K := K) p j 0) n) y ∈ (differentialEqEval P n i).1) (m:ProjH n) :
    (fun _ => y m) ∈ (P.c.z.step (P.c.R-m.1 1+if m.1 1 < i then 1 else 0)).1 := by
  have hm:m.1 1 ≤ n := by have := addEqN 1 m; simp at this; omega
  have hd:n-m.1 1 ≤ n := Nat.sub_le ..
  obtain ⟨r, hr⟩ := isFinEqStep (Equiv.swap 1 2) hd (m := m) (by simp; omega)
  have:y ∘ slice (Equiv.swap 1 2) hd ∈
      (piSp fun _ => P.c.z.step (P.c.R-m.1 1+if m.1 1 < i then 1 else 0)).1 := by
    refine xMem23 (matNeZero2 (matNeZero57 j) _) ?_
    rw [← (submatrixMat j).arAct45 hd]
    refine (iffEquiv _ _).2 fun r => ?_
    have e:(slice (finRotate 3) hd r).1 0 = m.1 1 := (sliceEqSub (finRotate 3) hd r).trans (by omega)
    simpa only [e, Function.comp_apply] using (iffEquiv _ _).1 hy.2 (slice (finRotate 3) hd r)
  simpa only [Function.comp_apply, hr] using (iffEquiv _ _).1 this r
/-- 由dPoints构造star -/
abbrev star (j:OnePoint (ZMod p)):Data M (onePt7 p K).card := dPoints (onePt7 p K) (onePt12 P.c.z P.z j) P.c.R
/-- 逐点证arAct属于star -/
theorem arMat2 {j:OnePoint (ZMod p)} {y:ProjH n → M.W}
    (hy:arAct M.W (mat210 (mat165 (K := K) p j 0) n) y ∈ (P.E n).1) {d:ℕ} (hd:d ≤ n) :
    arAct M.W (symMat (toZeroMat (K := K) OnePoint.infty) (d+1)) (y ∘ slice (Equiv.swap 0 1) hd) ∈
      ((star P j).sections (d+1)).1 := by
  refine ComapEqTrunc.iffInf.2 fun v => ?_
  obtain ⟨t, hg, hz⟩ := yId4 (y := fun t => t.elim P.c.z (P.z j)) (R := P.c.R)
    (fun t => by cases t; exacts [P.c.int, P.int j _]) v
  change _ ∈ (sm28.maxIdealMem ((star P j).g v) (fun r => ((star P j).z v).step (P.c.R-r)) (d+1)).1
  rw [show (star P j).g v = _ from hg, show (star P j).z v = _ from hz]
  cases t with
  | infty =>
    refine ⟨_, (iffEquiv _ _).2 fun r => ?_, rfl⟩
    have hy':arAct M.W (mat210 (mat165 (K := K) p j 0) n) y ∈ (differentialEqEval P n 0).1 :=
      ⟨hy, (iffEquiv _ _).2 fun m => by simpa using ((stepIff P).1 hy).1 m⟩
    have e:(slice (Equiv.swap 0 1) hd r).1 1 = r := sliceEqR (Equiv.swap 0 1) hd r
    simpa [e] using stepSubLe P hy' (slice (Equiv.swap 0 1) hd r)
  | coe a =>
    obtain ⟨y', hy', e⟩ := ((stepIff P).1 hy).2 j a
    rw [mat615, mul107, arActE] at e
    obtain rfl:arAct M.W (mat210 (mvPDvdEval (algebraMap _ K a)) n) y' = y := by
      rw [← arEqY2 (mat344 j 0) y, ← e, arEqY2 (mat344 j 0)]
    rw [(submatrixEquiv _).arAct45 hd, arAct4, ← matE16]
    refine mulAssocLe (c := -1) (by rw [matEqOne2]; exact one_ne_zero) ?_
      (fun r r' h => L2F.anti _ (sub_le_sub_left (by exact_mod_cast h) _)) _ ⟨_, (iffEquiv _ _).2 fun r => ?_, rfl⟩
    · funext i
      fin_cases i <;> simp [toZeroMat, ptEmb, Matrix.mul_apply, Fin.sum_univ_two]
    · have e:(slice 1 hd r).1 0 = r := sliceEqR 1 hd r
      simpa [e] using (iffEquiv _ _).1 hy' (slice 1 hd r)
variable [Infinite K]
/-- 按定义，把阶梯值化为sub12 -/
theorem stepEqStar (j:OnePoint (ZMod p)) (a:ℝ) :
    (P.H j).step a = ((star P j).saturatedHull ((star P j).sectionAt a)).sub12 (toZeroMat OnePoint.infty) P.c := rfl
/-- 推出IntStep (P.H j) ((p+1)*P.c.R) -/
theorem oneInfty5 (j:OnePoint (ZMod p)):IntStep (P.H j) ((p+1)*P.c.R) := by
  have hg:(toZeroMat (K := K) OnePoint.infty).det ≠ 0 := by rw [matEqOne2]; exact one_ne_zero
  rw [← oneEqAdd3 (K := K) (onePt12 P.c.z P.z j)]
  refine ⟨fun a => by simp only [stepEqStar, Data.sectionAt, Int.ceil_intCast], ?_, ?_⟩
  · have:(star P j).saturatedHull ((star P j).sectionAt (-(star P j).sumR)) = SatF.const ⊤ := SatF.ext (funext fun e =>
      (Data.top5 _ (by rw [Data.sectionAt, Int.ceil_neg, Int.floor_natCast]; omega) e).trans (SatF.constEqTop e).symm)
    rw [stepEqStar, this, SatF.const5 hg, TSmul.top13]
  · have h₀:(star P j).sectionAt ((star P j).sumR+1) = 0 := by
      rw [Data.sectionAt, Int.ceil_add_one, Int.ceil_natCast]; omega
    have:(star P j).saturatedHull 0 = SatF.const ⊥ :=
      SatF.ext (funext fun e => (Data.bot3 _ e).trans (SatF.constEqBot2 e).symm)
    rw [stepEqStar, h₀, this, SatF.const5 hg, TSmul.bot8]
/-- 整数运算证函数属于P.H -/
theorem stepEquiv {j:OnePoint (ZMod p)} {y:ProjH n → M.W} {m:ProjH n}
    (hy:arAct M.W (mat210 (mat165 (K := K) p j 0) n) y ∈ (differentialEqEval P n (m.1 1)).1) {π}
    (hπ:AddIsHom P.c (P.c.R-m.1 1) π) :
    (fun _ => π (y m)) ∈ ((P.H j).step (((p+1)*P.c.R:ℕ)-(m.1 1+m.1 0:ℕ))).1 := by
  have hm := addEqN 1 m
  simp only [Equiv.Perm.one_apply] at hm
  have hd:m.1 1+m.1 0 ≤ n := by omega
  obtain ⟨i, hi⟩ := isFinEqStep (Equiv.swap 0 1) hd (m := m) (by simp [Equiv.swap_apply_def]; omega)
  have e: ∀ r, (slice (Equiv.swap 0 1) hd r).1 1 = r := sliceEqR (Equiv.swap 0 1) hd
  have hi':m.1 1 = i := by rw [← e, hi]
  have idx:(star P j).sectionAt (((p+1)*P.c.R:ℕ)-(m.1 1+m.1 0:ℕ)) = m.1 1+m.1 0+1 := by
    rw [Data.sectionAt, Int.ceil_sub_natCast, Int.ceil_natCast, oneEqAdd3]
    omega
  rw [stepEqStar, idx]
  have := AddIsHom.ltGeBotLeMem P.c (𝔟 := (star P j).saturatedHull _) (by rw [matEqOne2]; exact one_ne_zero)
    ((star P j).leMonotoneLe le_rfl (arMat2 P hy.1 hd)) (i := i)
    (fun r => by simpa only [e, ← hi', Function.comp_apply] using stepSubLe P hy (slice (Equiv.swap 0 1) hd r))
    (hi' ▸ hπ)
  simpa only [Function.comp_apply, hi] using this
end FinCast
end APF.ResGeo
end
end

/- P.M88634 -/
section
open scoped BigOperators NNReal
noncomputable section
namespace APF.ResGeo
namespace FinCast
open BinFm BinFm.FinCast SMS.Sub FMS MvPCarrier RMA
variable {K:Type} [Field K] {M:FMS.{0} K} {p:ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
variable (P:ComputableIrr p M) {n:ℕ}
/-- 化简估计P.E n的上界 -/
theorem stepIffLe:P.E n ≤ differentialEqEval P n 0 := fun _ hx =>
  ⟨hx, (iffEquiv _ _).2 fun m => by simpa using ((stepIff P).1 hx).1 m⟩
/-- 化简得x m=0 -/
theorem valEqZero675 {x:ProjH n → M.W} (hx:x ∈ (differentialEqEval P n (n+1)).1) {m:ProjH n} (hm:m.1 0 = 0) :
    x m = 0 := by
  have := (iffEquiv _ _).1 hx.2 m
  simp only [hm, Nat.cast_zero, sub_zero, Nat.zero_lt_succ, ite_true, P.c.int.2.2] at this
  exact congrFun (subIff3.1 this) ()
/-- 逐点得differentialEqEval P 0 1=⊥ -/
theorem bot21:differentialEqEval P 0 1 = ⊥ := le_bot_iff.1 fun _ hx => subIff3.2 <| funext fun m =>
  valEqZero675 P hx (by have := addEqN 1 m; simp only [Equiv.Perm.one_apply] at this; omega)
/-- 逐点得x∘up 0∈(sub63 g z R n).1 -/
theorem singleMatMem {g:Matrix (Fin 3) (Fin 3) K} (hg:g.det ≠ 0) (h₁:g 1 = Pi.single 0 1) {z:M.F}
    {R:ℕ} {x:ProjH (n+1) → M.W} (hx:x ∈ (sub63 g z R (n+1)).1) (h₀: ∀ m, m.1 0 = 0 → x m = 0) :
    x ∘ up 0 ∈ (sub63 g z R n).1 := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hinv:g⁻¹ 0 = Pi.single 1 1 := funext fun i => by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 1) i
    rw [Matrix.mul_apply, h₁] at this
    simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using this
  have e := arAct64 hinv h₀
  rw [arEqY2 hg] at e
  refine ⟨y ∘ up 1, (iffEquiv _ _).2 fun m => ?_, ?_⟩
  · simpa [algMap54] using (iffEquiv _ _).1 hy (up 1 m)
  · rw [e, arAct4, ← mul107, Matrix.nonsing_inv_mul g hg.isUnit, matEqOne22, arEqEval]
/-- 比较rank第1参数的影响 -/
theorem addBd161:rank (differentialEqEval P (n+1) (n+2)) ≤ rank (P.E n) := by
  have ker:differentialEqEval P (n+1) (n+2) ⊓ comap (selA K (up 0)) (⊥ : M.Sub (ProjH n)) = ⊥ :=
    le_bot_iff.1 fun x hx => subIff3.2 <| funext fun m => by
      by_cases hm:m.1 0 = 0
      · exact valEqZero675 P hx.1 hm
      · obtain ⟨m', rfl⟩ := neZeroLeLog hm
        exact congrFun (subIff3.1 (comapSmIff2.1 hx.2)) m'
  rw [rankMapKer (selA K (up 0:ProjH n → _)), ker, FMS.rank_bot, add_zero]
  refine powSucc fun _ hy => ?_
  obtain ⟨x, hx, rfl⟩ := selIff.1 hy
  refine (stepIff P).2 ⟨fun m => ?_, fun j a => singleMatMem (mat344 j a) (mat392 j a)
    (((stepIff P).1 hx.1).2 j a) fun _ => valEqZero675 P hx⟩
  have hm:m.1 0 < n+1 := by have := addEqN 1 m; simp only [Equiv.Perm.one_apply] at this; omega
  simpa [algMap54, hm, ← sub_sub] using (iffEquiv _ _).1 hx.2 (up 0 m)
/-- 用积定义matGroup -/
def matGroup {k:ℕ} (D:Data M k):Data M k where
  g v := D.g v * !![1, 0; 0, -1]
  det v := by simpa using D.det v
  pairwise_point_ne v w h := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using D.pairwise_point_ne h
  z := D.z
  R := D.R
  int := D.int
variable [Infinite K]
/-- 由matGroup构造evNIdl -/
def evNIdl:Data M (onePt7 p K).card := matGroup (dPoints (onePt7 p K) (onePt6 p P.H) ((p+1)*P.c.R))
/-- 把saturatedFil化为onePtD -/
theorem onePt39:(evNIdl P).saturatedFil.fiber (1, 0) = onePtD (onePt7 p K) (onePt6 p P.H) ((p+1)*P.c.R) OnePoint.infty := by
  simpa [onePtD, homCoords] using add63 _ (evNIdl P) !![1, 0; 0, -1] (by simp) (fun _ => rfl) rfl (1, 0)
/-- 把sumR化为积 -/
theorem add535:(evNIdl P).sumR = (p+1)*((p+1)*P.c.R) := oneEqAdd3 (onePt6 p P.H) ((p+1)*P.c.R)
/-- 逐点证使mat408与数乘相等 -/
theorem mat638 (v:Fin (onePt7 p K).card) :
    ∃ j, ∃ c:K, mat408 K j 0 = c • (evNIdl P).g v 0 ∧ (evNIdl P).z v = P.H j := by
  obtain ⟨j, hg, hz⟩ := yId4 (oneInfty5 P) v
  refine ⟨j, j.elim (-1) fun _ => 1, funext fun i => ?_, hz⟩
  rw [evNIdl, matGroup]
  simp only [hg]
  cases j <;> fin_cases i <;> simp [mat408, toZeroMat, ptEmb, Algebra.algebraMap_eq_smul_one]
/-- 整数运算证函数属于domDeg -/
theorem sliceMemAdd {i:ℕ} (hi:i ≤ n) {x:ProjH n → M.W} (hx:x ∈ (differentialEqEval P n i).1) {π}
    (hπ:AddIsHom P.c (P.c.R-i) π):(fun r => π (x (slice (finRotate 3) (Nat.sub_le n i) r))) ∈
      (domDeg (evNIdl P) (sub30 P.c (P.c.R-i)) i (n-i+1)).1 := by
  refine xMem17 _ ((iffEquiv _ _).2 fun r => hπ.mem _) fun v => ?_
  obtain ⟨j, c, hg, hz⟩ := mat638 P v
  obtain ⟨y, -, rfl⟩ := ((stepIff P).1 hx.1).2 j 0
  refine mulAssocLe ((evNIdl P).det v) hg
    (fun r r' h => L2F.anti _ (sub_le_sub_left (by exact_mod_cast Nat.add_le_add_left h i) _)) _
    ⟨fun r => π (y (slice (Equiv.swap 1 2) (Nat.sub_le n i) r)), (iffEquiv _ _).2 fun r => ?_, ?_⟩
  · have e₀:(slice (Equiv.swap 1 2) (Nat.sub_le n i) r).1 0 = r := sliceEqR (Equiv.swap 1 2) _ r
    have e₁:(slice (Equiv.swap 1 2) (Nat.sub_le n i) r).1 1 = i :=
      (sliceEqSub (Equiv.swap 1 2) _ r).trans (by omega)
    have := stepEquiv P (m := slice (Equiv.swap 1 2) (Nat.sub_le n i) r) (e₁.symm ▸ hx) (e₁.symm ▸ hπ)
    rwa [e₀, e₁, ← hz] at this
  · rw [SMS.arAct32]
    exact funext fun r => congrArg π (congrFun ((submatrixMat j).arAct45 (Nat.sub_le n i) y).symm r)
/-- 分类时用和控制秩 -/
theorem addBd331 {i:ℕ} (hi:i ≤ n):rank (differentialEqEval P n i) ≤ rank (differentialEqEval P n (i+1)) +
    rank (domDeg (evNIdl P) (sub30 P.c (P.c.R-i)) i (n-i+1)) := by
  obtain ⟨π, hπ⟩ := tEqPoly P.c (P.c.R-i)
  have e: ∀ r, (slice (finRotate 3) (Nat.sub_le n i) r).1 0 = i := fun r =>
    (sliceEqSub (finRotate 3) _ r).trans (by omega)
  refine (comapSupLeLe (selA K (slice (finRotate 3) (Nat.sub_le n i)))
    (B := domDeg (evNIdl P) (sub30 P.c (P.c.R-i)) i (n-i+1))
    (Z := piSp fun _ => P.c.z.step ((P.c.R-i:ℤ)+1)) fun _ hy => ?_).trans
    (add_le_add (powSucc fun x hx => ⟨hx.1.1, (iffEquiv _ _).2 fun m => ?_⟩) le_rfl)
  · obtain ⟨x, hx, rfl⟩ := selIff.1 hy
    refine addIff3.2 ⟨_, sliceMemAdd P hi hx hπ, fun r => _-π _, (iffEquiv _ _).2 fun r => hπ.sub _ ?_,
      funext fun r => add_sub_cancel _ _⟩
    simpa [e] using (iffEquiv _ _).1 hx.2 (slice (finRotate 3) (Nat.sub_le n i) r)
  · by_cases hm:m.1 0 = i
    · obtain ⟨r, rfl⟩ := isFinEqStep (finRotate 3) (Nat.sub_le n i) (m := m) (hm.trans (by omega))
      simpa [e] using (iffEquiv _ _).1 (comapSmIff2.1 hx.2) r
    · simpa only [Nat.lt_succ_iff_lt_or_eq, hm, or_false] using (iffEquiv _ _).1 hx.1.2 m
/-- 化简验证IntStep -/
theorem oneInfty :
    IntStep (onePtD (onePt7 p K) (onePt6 p P.H) ((p+1)*P.c.R) OnePoint.infty) ((p+1)*((p+1)*P.c.R)) := by
  rw [← onePt39, ← add535]
  exact (evNIdl P).oneInfty (by simp)
/-- 用阶梯值控制交 -/
theorem stepBd60 (i r:ℕ) :
    sub30 P.c (P.c.R-i) ⊓ ((evNIdl P).saturatedFil.fiber (1, 0)).step ((evNIdl P).sumR-((onePt7 p K).card*i+r:ℕ)) ≤
      P.AddIsFm.step ((p^2+p+1)*P.c.R-(i+r:ℕ)) := by
  rw [add535, onePt39, oneEqAdd2]
  refine le_trans (inf_le_inf_left _ (L2F.anti _ (le_of_eq ?_))) ((stepBd28 P.c (oneInfty P)
    (Fact.out:p.Prime).ne_zero _ ((p+1)*((p+1)*P.c.R)-((p+1)*i+r))).trans (L2F.anti _ (le_of_eq ?_)))
  all_goals push_cast; ring
/-- 归纳时用和式控制秩 -/
theorem rangeBd12 (n:ℕ):rank (P.E n) ≤ rank (differentialEqEval P n (n+1)) +
    ∑ d ∈ Finset.range (n+1), rank (P.AddIsFm.step ((p^2+p+1)*P.c.R-d)) := by
  let Y:ℕ → ℕ → M.Sub Unit := fun i r =>
    sub30 P.c (P.c.R-i) ⊓ ((evNIdl P).saturatedFil.fiber (1, 0)).step ((evNIdl P).sumR-((onePt7 p K).card*i+r:ℕ))
  have h: ∀ N ≤ n+1, rank (P.E n) ≤ rank (differentialEqEval P n N) +
      ∑ i ∈ Finset.range N, ∑ r ∈ Finset.range (n+1-i), rank (Y i r) := fun N hN => by
    induction N with
    | zero => simpa using powSucc (stepIffLe P)
    | succ N ih =>
      rw [Finset.sum_range_succ, show n+1-N = n-N+1 by omega]
      linarith [ih (by omega), addBd331 P (n := n) (i := N) (by omega),
        rangeBd17 (evNIdl P) (sub30 P.c (P.c.R-N)) N (p := (1, 0)) (by simp) (n-N+1)]
  refine (h _ le_rfl).trans (add_le_add le_rfl ?_)
  rw [← Finset.sum_range_diag_flip (n+1) fun i r => rank (Y i r)]
  refine Finset.sum_le_sum fun d _ => rangeBd22 P.c _ (fun i hi => ?_) fun _ => inf_le_left
  simpa only [show i+(d-i) = d by omega] using stepBd60 P i (d-i)
end FinCast
end APF.ResGeo
end
end

/- P.M71121 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 BinFm
variable {K:Type} [Field K] [Infinite K] {M:FMS.{0} K} {p:ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
/-- 推出IntStep (P.H j) ((p+1)*P.c.R) -/
theorem ComputableIrr.oneInfty5 (P:ComputableIrr p M) (j:OnePoint (ZMod p)):IntStep (P.H j) ((p+1)*P.c.R) :=
  FinCast.oneInfty5 P j
/-- 由单调性验证IntStep -/
theorem ComputableIrr.boxSmul2 (P:ComputableIrr p M):IntStep P.AddIsFm ((p^2+3*p+1)*P.c.R) :=
  ((FinCast.oneInfty P).box (P.c.isIntIff.smul p)).mono (le_of_eq (by ring))
/-- 证rank对加法次可加 -/
theorem ComputableIrr.addLeRange5 (P:ComputableIrr p M) (n:ℕ):FMS.rank (P.E (n+1)) ≤ FMS.rank (P.E n) +
    ∑ i ∈ Finset.range (n+2), FMS.rank (P.AddIsFm.step ((p^2+p+1)*P.c.R-i)) :=
  (FinCast.rangeBd12 P (n+1)).trans (add_le_add (FinCast.addBd161 P) le_rfl)
/-- 对n归纳证最终满足和条件 -/
theorem ComputableIrr.logLeRk3 (P:ComputableIrr p M): ∀ᶠ n:ℕ in atTop, FMS.rank (P.E n) ≤
    ((n+2).choose 2:ℕ)*M.mass-(n+1)*onePt11 P.AddIsFm ((p^2+p+1)*P.c.R) +
      onePt10 P.AddIsFm ((p^2+p+1)*P.c.R) := by
  have sum: ∀ n, FMS.rank (P.E n) ≤ ∑ d ∈ Finset.range (n+1), ∑ i ∈ Finset.range (d+1),
      FMS.rank (P.AddIsFm.step ((p^2+p+1)*P.c.R-i)) := fun n => by
    induction n with
    | zero => simpa [FinCast.bot21, FMS.rank_bot] using FinCast.rangeBd12 P 0
    | succ n ih => exact ((P.addLeRange5 n).trans (add_le_add ih le_rfl)).trans_eq (Finset.sum_range_succ _ _).symm
  filter_upwards [eventually_ge_atTop (2*((p^2+3*p+1)*P.c.R))] with n hn
  exact (sum n).trans (BinFm.FinCast.rangeLeAdd4 P.boxSmul2 (s := 2*p*P.c.R) (by push_cast; ring) hn)
end APF.ResGeo
end
end

/- P.M99356 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
namespace CoeffEval
open RMA BinFm
variable {K:Type} [Field K] {M:FMS.{0} K} {p:ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
/-- 推出onePt6 p y (ptEmb p t)=y t -/
theorem leftInvInj (y:OnePoint (ZMod p) → M.F) (t:OnePoint (ZMod p)):onePt6 p y (ptEmb p t) = y t :=
  congrArg y (Function.leftInverse_invFun (ptEmb p).injective t)
/-- 把有限和化为求和 -/
theorem sum77 (g:OnePoint K → ℝ): ∑ v ∈ onePt7 p K, g v = ∑ t, g (ptEmb p t) := Finset.sum_map ..
/-- 把求和化为和 -/
theorem sumEqOnePt (g:OnePoint (ZMod p) → ℝ): ∑ t, g t = g OnePoint.infty + ∑ a:ZMod p, g a :=
  Fintype.sum_option g
/-- 环化简，将求和化为(p+1)*c -/
theorem oneEqAdd5 (c:ℝ): ∑ _:OnePoint (ZMod p), c = (p+1)*c := by
  rw [sumEqOnePt, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring
/-- 换指标证交换两重求和次序 -/
theorem oneEqSum (g:OnePoint (ZMod p) → ZMod p → ℝ) :
    ∑ a, ∑ b, (g OnePoint.infty b + ∑ s:ZMod p, g s (a+s*b)) = p * ∑ j, ∑ a, g j a := by
  have shift: ∀ s b:ZMod p, ∑ a, g s (a+s*b) = ∑ a, g s a := fun s b =>
    Equiv.sum_comp (Equiv.addRight (s*b)) (g s)
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_comm (f := fun a (s:ZMod p) => g s (a+s*_)), shift,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum, sumEqOnePt, mul_add]
variable [Infinite K]
/-- 将mom1展开为求和 -/
theorem oneEqSum2 {y:OnePoint (ZMod p) → M.F} {R:ℕ} (hy: ∀ t, IntStep (y t) R) (s:OnePoint K) :
    (onePtD (onePt7 p K) (onePt6 p y) R s).mom1 = ∑ t, (y t).mom1 := by
  have lab: ∀ v, (dPoints (onePt7 p K) (onePt6 p y) R).z v = onePt6 p y ((onePt7 p K).equivFin.symm v).1 := fun v =>
    (hy _).zId
  rw [onePtD, Data.sum3 _ (valNeZero4 s)]
  simp only [lab]
  rw [(onePt7 p K).equivFin.symm.sum_comp fun v => (onePt6 p y v.1).mom1,
    Finset.sum_coe_sort _ fun v => (onePt6 p y v).mom1, sum77]
  simp only [leftInvInj]
omit [Infinite K] in
/-- 由stepE7推得stepEq3 -/
theorem stepEq3 (b:SaturatedFil M) {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) (c:TSmul M) (s:OnePoint K) :
    (b.sub12 g hg c).mom1 = (b.fiber (homCoords s)).mom1 := by
  simp only [L2F.stepE7, SaturatedFil.sub12, SaturatedFil.fiber, IsL2Fil.stepEqApp, FMS.subCardEq, SatF.swapEq hg,
    SatF.tendstoUniqueEq _ (valNeZero4 s)]
variable (P:ComputableIrr p M)
/-- 分情形，把mom1化为和 -/
theorem sum435 (j:OnePoint (ZMod p)):(P.oneOnePt j).mom1 = P.c.z.mom1 + ∑ a, (P.z j a).mom1 :=
  (oneEqSum2 (fun t => by cases t; exacts [P.c.int, P.int j _]) _).trans (sumEqOnePt _)
/-- 分情形，把mom1化为和 -/
theorem onePt46 (a b:ZMod p) :
    (P.oneInfty2 a b).mom1 = (P.z OnePoint.infty b).mom1 + ∑ s:ZMod p, (P.z s (a+s*b)).mom1 :=
  (oneEqSum2 (fun t => by cases t <;> exact P.int _ _) _).trans (sumEqOnePt _)
/-- 把mom1化为和 -/
theorem valEqZero89 (j:OnePoint (ZMod p)):(P.H j).mom1 = P.c.z.mom1 + ∑ a, (P.z j a).mom1 :=
  (stepEq3 _ _ _ OnePoint.infty).trans (sum435 P j)
/-- 将P.AddIsFm.mom1化为和 -/
theorem sum158 (hH: ∀ j, IntStep (P.H j) ((p+1)*P.c.R)) :
    P.AddIsFm.mom1 = P.c.z.mom1 + ∑ j, ∑ a, (P.z j a).mom1 := by
  rw [ComputableIrr.AddIsFm, L2F.addE, oneEqSum2 hH, L2F.mul2]
  simp only [valEqZero89, Finset.sum_add_distrib, oneEqAdd5, NNReal.coe_natCast]
  linear_combination p*P.c.topA.addEqZero3
/-- 环化简，把求和化为积 -/
theorem sum128: ∑ j, (P.oneOnePt j).mom1 + ∑ a, ∑ b, (P.oneInfty2 a b).mom1 =
    (p+1)*(P.c.z.mom1 + ∑ j, ∑ a, (P.z j a).mom1) := by
  simp only [sum435, onePt46]
  rw [oneEqSum fun j a => (P.z j a).mom1, Finset.sum_add_distrib, oneEqAdd5]
  ring
end CoeffEval
end APF.ResGeo
end
end

/- P.M36193 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.PerfectOnePt
open RMA CAT0
section State
variable {K:Type} [Field K] {M N P:FMS.{0} K}
/-- 由app构造orderMapLe -/
def orderMapLe (M:FMS.{0} K):FMS.LaxHom M M where
  app _ _ := OrderHom.id
  rank_app _ _ _ := rfl
  app_top _ _ := rfl
  map_le _ _ := le_rfl
  le_comap _ _ := le_rfl
  app_directSum _ _ := rfl
/-- 以映射复合构造mapLeMono -/
def mapLeMono (d:FMS.LaxHom M N) (d':FMS.LaxHom N P):FMS.LaxHom M P where
  app ι _ := (d'.app ι).comp (d.app ι)
  rank_app ι _ A := (d'.rank_app ι _).trans (d.rank_app ι A)
  app_top ι _ := by simp [d.app_top, d'.app_top]
  map_le t A := (d'.map_le t _).trans ((d'.app _).mono (d.map_le t A))
  le_comap t B := ((d'.app _).mono (d.le_comap t B)).trans (d'.le_comap t _)
  app_directSum A B := by simp [d.app_directSum, d'.app_directSum]
/-- 按定义，将mapF写作d'.mapF值 -/
theorem leComapEq (d:FMS.LaxHom M N) (d':FMS.LaxHom N P) (x) :
    (mapLeMono d d').mapF x = d'.mapF (d.mapF x) := rfl
/-- MvPIsLeft含N及d -/
structure MvPIsLeft (𝒢:Set (M.F × M.F)):Type 1 where
  N:FMS.{0} K
  d:FMS.LaxHom M N
  topA: ∀ g ∈ 𝒢, L2F.IsOpp (d.mapF g.1) (d.mapF g.2)
variable {𝒢:Set (M.F × M.F)}
/-- 以M为首项构造init -/
abbrev MvPIsLeft.init (h: ∀ g ∈ 𝒢, L2F.IsOpp g.1 g.2):MvPIsLeft 𝒢 := ⟨M, orderMapLe M, h⟩
/-- 推出(MvPIsLeft.init h).d.mapF x=x -/
theorem MvPIsLeft.initEqX (h: ∀ g ∈ 𝒢, L2F.IsOpp g.1 g.2) (x):(MvPIsLeft.init h).d.mapF x = x := rfl
/-- 构造σ.d.mapF所需见证 -/
theorem MvPIsLeft.contContEq (σ:MvPIsLeft 𝒢) {n n' x:M.F} (h:(n, n') ∈ 𝒢) (hx:L2F.stepCan n n' x) :
    σ.d.mapF (APF.RMA.box x n) = (APF.RMA.box (σ.d.mapF x) (σ.d.mapF n)) ∧ σ.d.mapF (APF.RMA.box x n') = (APF.RMA.box (σ.d.mapF x) (σ.d.mapF n')) :=
  have h₁ := mat36 σ.d (σ.topA _ h) hx
  ⟨antisymmBdEq σ.d h₁.2.1.le, antisymmBdEq σ.d h₁.2.2.le⟩
/-- 选取τ控制cPair -/
theorem MvPIsLeft.mat320 (σ:MvPIsLeft 𝒢) {V:M.F} (hV: ∀ g ∈ 𝒢, L2F.stepCan g.1 g.2 V) :
    ∃ τ:MvPIsLeft 𝒢, (∀ x y, cPair (σ.d.mapF x) (σ.d.mapF y) ≤ cPair (τ.d.mapF x) (τ.d.mapF y)) ∧
      (∀ z, cPair (τ.d.mapF z) (τ.d.mapF V) = cPair (σ.d.mapF z) (σ.d.mapF V)) ∧
      ∀ z x, cPair (τ.d.mapF z) (APF.RMA.box (τ.d.mapF x) (τ.d.mapF V)) =
        cPair (τ.d.mapF z) (τ.d.mapF x)+cPair (τ.d.mapF z) (τ.d.mapF V) := by
  obtain ⟨N, c, V', hc⟩ := FMS.exExTriv σ.N (σ.d.mapF V)
  have topA: ∀ g ∈ 𝒢, L2F.IsOpp ((mapLeMono σ.d c).mapF g.1) ((mapLeMono σ.d c).mapF g.2) := fun g hg => by
    rw [leComapEq, leComapEq]
    exact (topDist hc (σ.topA g hg) (mat36 σ.d (σ.topA g hg) (hV g hg)).1).1
  refine ⟨⟨N, mapLeMono σ.d c, topA⟩, fun x y => ?_, fun z => ?_, fun z x => ?_⟩ <;> simp only [leComapEq]
  · exact matBd10 c _ _
  · exact hc.lowE _
  · exact BindD.matBd hc.topA ((hc.topA.sEqStep _).1 (hc.comapBdL (σ.d.mapF x)))
      ((hc.topA.sEqStep _).1 (hc.comapBdL (σ.d.mapF z)))
/-- 验证APF.RMA.box满足L2F.stepCan -/
theorem stepA {L:Type*} [CRL L] {n n' x y:L2F L} (h:L2F.IsOpp n n') (hx:L2F.stepCan n n' x)
    (hy:L2F.stepCan n n' y):L2F.stepCan n n' (APF.RMA.box x y) :=
  (h.sEqStep _).2 (BindD.box h ((h.sEqStep _).1 hx) ((h.sEqStep _).1 hy))
end State
section Frames
variable {p:ℕ} [Fact p.Prime]
/-- 逐分支定义evalEqZero13 -/
def evalEqZero13:OnePoint (ZMod p) → FpSpace p
  | OnePoint.infty => e p 0
  | (_:ZMod p) => -e p 1
/-- 逐分支定义oneMod36 -/
def oneMod36:OnePoint (ZMod p) → FpDual p
  | OnePoint.infty => coordFn p 1
  | (_:ZMod p) => coordFn p 0
/-- 归纳得ptCovec s (evalEqZero13 s)=1 -/
theorem one185 (s:OnePoint (ZMod p)):ptCovec s (evalEqZero13 s) = 1 := by
  induction s using OnePoint.rec <;> simp [ptCovec, evalEqZero13]
/-- 改写证ptCovec非零 -/
theorem valNeZero113 (s:OnePoint (ZMod p)):ptCovec s (evalEqZero13 s) ≠ 0 := by
  rw [one185]; exact one_ne_zero
/-- 改写证evalEqZero13非零 -/
theorem valNeZero135 (s:OnePoint (ZMod p)):evalEqZero13 s ≠ 0 := fun h => valNeZero113 s (by rw [h, map_zero])
/-- 按定义得ptCovec s (ptVec s)=0 -/
theorem valEqZero139 (s:OnePoint (ZMod p)):ptCovec s (ptVec s) = 0 := iffTop.2 rfl
/-- 将ptVec值化为e p 0 -/
theorem zMod16:ptVec ((0:ZMod p):OnePoint (ZMod p)) = e p 0 := by simp [ptVec]
/-- 使g.1 (e p 0)与ptVec s相等 -/
theorem exOneRec (s:OnePoint (ZMod p)) :
    ∃ g:evGL p, g.1 (e p 0) = ptVec s ∧ g.1 (e p 1) = evalEqZero13 s ∧ toLinOnePt g (coordFn p 1) = ptCovec s := by
  have hf:NZFS p (oneMod36 s) := by induction s using OnePoint.rec <;> exact evMono _
  obtain ⟨g, hg⟩ := evGL.derE ![ptVec s, evalEqZero13 s] ![oneMod36 s, ptCovec s]
    (fun i => by fin_cases i; exacts [hf, linZeroApply s]) (fun i j => by
      induction s using OnePoint.rec <;> fin_cases i <;> fin_cases j <;> simp [oneMod36, ptCovec, ptVec, evalEqZero13])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 1).2⟩
/-- 取oneMod29为(exOneRec s).choose -/
def oneMod29 (s:OnePoint (ZMod p)):evGL p := (exOneRec s).choose
/-- 推出(oneMod29 s).1 (e p 0)=ptVec s -/
theorem oneModEq (s:OnePoint (ZMod p)):(oneMod29 s).1 (e p 0) = ptVec s := (exOneRec s).choose_spec.1
/-- 核对oneMod29与evalEqZero13相等 -/
theorem oneModEq2 (s:OnePoint (ZMod p)):(oneMod29 s).1 (e p 1) = evalEqZero13 s := (exOneRec s).choose_spec.2.1
/-- 将toLinOnePt值化为ptCovec s -/
theorem finsuppLapply8 (s:OnePoint (ZMod p)):toLinOnePt (oneMod29 s) (coordFn p 1) = ptCovec s :=
  (exOneRec s).choose_spec.2.2
/-- 归纳，比较span第2个输入 -/
theorem sm76 (s:OnePoint (ZMod p)) :
    Submodule.span (ZMod p) {e p 0, e p 1} = Submodule.span (ZMod p) {ptVec s, evalEqZero13 s} := by
  induction s using OnePoint.rec with
  | infty => rw [Set.pair_comm]; rfl
  | coe s =>
    change _ = Submodule.span (ZMod p) {e p 0+s • e p 1, -e p 1}
    refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
      simp only [SetLike.mem_coe, Submodule.mem_span_pair]
    · exact ⟨⟨1, s, by simp⟩, ⟨0, -1, by simp⟩⟩
    · exact ⟨⟨1, s, by simp⟩, ⟨0, -1, by simp⟩⟩
/-- 由同余性证ZMod线性无关 -/
theorem liZMod9:LinearIndependent (ZMod p) ![e p 0, e p 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  exact ⟨by simpa using congrArg (coordFn p 0) h, by simpa using congrArg (coordFn p 1) h⟩
variable {K:Type} [Field K] {M:FMS.{0} K} {a:Action (evGL p) M}
open PHM
/-- 把X.V化为APF.RMA.box -/
theorem smEqvEq (X:PHM a) (s:OnePoint (ZMod p)):X.V = (APF.RMA.box (X.F (ptVec s)) (X.F (evalEqZero13 s))) :=
  X.smulEqCongEq liZMod9 (sm76 s)
/-- 改写得X.V=Y.V -/
theorem boxBoxEq {X Y:PHM a} (h:PHM.Eqv X Y):X.V = Y.V := by
  rw [V, V, f, f, h.F (valNeZero3 0), h.F (valNeZero3 1)]
/-- 推出(t•X).V=t•X.V -/
theorem flatMemEq (t:ℝ≥0) (X:PHM a):(t • X).V = t • X.V := (boxE t _ _).symm
/-- 分情形得Z.V=(APF.RMA.box X.V Y.V) -/
theorem topParEq {X Y Z:PHM a} (h:IsBoxSum X Y Z):Z.V = (APF.RMA.box X.V Y.V) := by
  have topA: ∀ i, L2F.IsOpp (Y.f i) (Y.h i) := fun i => Y.valEqZero32 (evMono i) (by simp)
  have par: ∀ {W:PHM a}, Compatible W Y → ∀ i j, BindD (Y.f i) (Y.h i) (W.f j) := fun hW i j =>
    ((topA i).sEqStep _).1 (hW.impTopSmulEq (evMono i) (by simp) (valNeZero3 j) (by
      rcases eq_or_ne i j with rfl | hij
      · exact .inr ⟨1, by simp⟩
      · exact .inl (by simp [hij])))
  have indep41: ∀ i, BindD (Y.f i) (Y.h i) (APF.RMA.box (X.f 0) (X.f 1)) := fun i => BindD.box (topA i) (par h.1 i 0) (par h.1 i 1)
  rw [V, V, V, f, f, h.F (valNeZero3 0), h.F (valNeZero3 1),
    ← BindD.elimA (topA 1) (BindD.box (topA 1) (par h.1 1 0) (par Y.topSmul 1 0)) (par h.1 1 1),
    ← BindD.elimA (topA 1) (indep41 1) (par Y.topSmul 1 0), boxMidEqL (APF.RMA.box (X.f 0) (Y.f 0)) (X.f 1),
    ← BindD.elimA (topA 0) (par h.1 0 1) (par h.1 0 0), boxMidEqL (X.f 1)]
/-- 以乘2的积约束距离 -/
theorem distLeReal2 {X Y:PHM a} (h:Compatible X Y):dist X.V Y.V ≤ 2*dist (X.f 0) (Y.f 0) := by
  have h₁:dist (X.f 1) (Y.f 1) = dist (X.f 0) (Y.f 0) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, intIoi, intIoi, X.pow12 (valNeZero3 1), Y.pow12 (valNeZero3 1),
      h.matEqInt (valNeZero3 1)]
  rw [V, V]
  linarith [distBd (X.f 0) (X.f 1) (Y.f 0) (Y.f 1)]
open Classical in
/-- 按定义，把幂化为商 -/
theorem setoidEqPow (X:PHM a) (s:OnePoint (ZMod p)):radius (X.ptFil s)^2 = radius (X.f 0)^2/2 := by
  rw [← matEqPow, X.topSmul.mat87, ite_eq_left rfl, pairing, matEqPow]
end Frames
end APF.ResGeo.PerfectOnePt
end
end

/- P.M86212 -/
section
open Finset
namespace APF.ForTranscendental.ProdType
open DCB
/-- 由sum_equiv推得sum155 -/
private theorem sum155 {β:Fin 4 → Type} [∀ e, Fintype (β e)] (f:β 0 → β 1 → β 2 → β 3 → ℤ) :
    ∑ y: ∀ e, β e, f (y 0) (y 1) (y 2) (y 3) = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  let e:(∀ e, β e) ≃ β 0 × β 1 × β 2 × β 3 :=
    { toFun := fun y => (y 0, y 1, y 2, y 3)
      invFun := fun w => Fin.cons w.1 (Fin.cons w.2.1 (Fin.cons w.2.2.1 (Fin.cons w.2.2.2 finZeroElim)))
      left_inv := fun y => funext fun i => by fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl
/-- 构造SignTypeH所需见证 -/
theorem finCases3 {X:Type} {p q:ℕ} (T:Fin 4 → X → Fin (2^p) → Fin (2^q) → SignType) :
    SignTypeH (curveSubm := fun _ => X) resultantIffRoots ![p, p, q, q] (signType2 T) := by
  refine ⟨fun v x y => T v x (![y 0, y 0, y 1, y 1] v) (![y 2, y 3, y 3, y 2] v), fun v x y y' h => ?_, fun x => ?_⟩
  · fin_cases v
    · simp [h 0 ⟨false, rfl⟩, h 2 ⟨false, rfl⟩]
    · simp [h 0 ⟨true, rfl⟩, h 3 ⟨false, rfl⟩]
    · simp [h 1 ⟨false, rfl⟩, h 3 ⟨true, rfl⟩]
    · simp [h 1 ⟨true, rfl⟩, h 2 ⟨true, rfl⟩]
  · simp only [Fin.prod_univ_four]
    exact (sum155 (β := fun e => Fin (2 ^ ![p, p, q, q] e)) fun i i' k k' =>
      (T 0 (x 0) i k:ℤ)*T 1 (x 1) i k'*T 2 (x 2) i' k'*T 3 (x 3) i' k).symm
end APF.ForTranscendental.ProdType
end
