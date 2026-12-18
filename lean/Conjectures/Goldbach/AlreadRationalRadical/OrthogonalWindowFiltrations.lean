import Conjectures.Goldbach.AlreadRationalRadical.FilteredCoordinateTranslations
import Conjectures.Goldbach.AlreadRationalRadical.WeightedWindowPairings

/-! 将窗口权分解为有限和，并证明指定坐标所生成的锥之间配对为零。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M82133 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA ResGeo
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {D:DigMod W}
/-- 用差定义sumSm2 -/
def sumSm2 (D:DigMod W) (n:ℕ):PPF W n := digitFil D n fun _ => 1-indicatorPr p
open APF.ResGeo.IndepIsDns in
/-- 化简证核对entF对cPair的影响 -/
private theorem mat88 [W.IsDense] {n j:ℕ} (hj:j ≤ n) {E:MSS → ZMod (p^n)} (hE:LocU E) {x:W.M.F}
    (hx:StabFix (lowDigits p j ∘ E) x):cPair (entF W E) x = cPair (entF W (lowDigits p j ∘ E)) x := by
  obtain ⟨B, hB⟩ := hE.exIndRange
  obtain ⟨B₁, B₂, split, h₁, h₂⟩ := exZRange hE hB (Finset.range_subset_range.2 hj)
  obtain ⟨u, u', ind⟩ := indepIff.1 (zModRange hE (Finset.range_subset_range.2 hj))
  have fix:StabFix (zMod30 p (Finset.range j) E) x :=
    hx.mono (zMod46 fun _ _ e => (polyIffMod hj).2 (by simpa using e))
  rw [← hB.top, split.topE.1, h₁.top, h₂.top, boxMidEqL,
    mat51 ind.symm (matH u'.1) (smMat3 u'.1) (smMat3 u.1) fix, ← polyEqMod2 hj]
namespace PrSys
variable (S:PrSys D)
/-- 用条件集定义rangeEqTop -/
def rangeEqTop (n:ℕ) (E:MSS → ZMod (p^n)):Set W.M.F :=
  {x | (∃ γ j, WinWt p γ ∧ j ≤ n ∧ x = S.G γ n j E) ∨ x = sumSm2 D n E ∨ x = entF W E}
/-- 由APF.RMA.box构造co -/
def co (γ:ℝ → ℝ≥0) (lam:ℝ≥0) (n:ℕ):PPF W n := fun E =>
  (APF.RMA.box (S.Z (lam • indicatorPr p-γ) n E) (lam • sumSm2 D n E))
variable [W.IsDense] {γ γ':ℝ → ℝ≥0} {n j j':ℕ} {E:MSS → ZMod (p^n)} {lam:ℝ≥0}
omit [GsGeo.IsDense W] in
/-- 逐点得S.G γ n n=S.Z γ n -/
theorem addFilterEq2 (γ:ℝ → ℝ≥0) (n:ℕ):S.G γ n n = S.Z γ n :=
  funext fun _ => congrArg (S.Z γ n) (funext fun _ => polyEqX _)
omit [GsGeo.IsDense W] in
/-- 推出(S.G γ j' j).up n=S.G γ n j -/
theorem addFilterEq (h:j ≤ j') (h':j' ≤ n):(S.G γ j' j).up n = S.G γ n j := PrP3.add22 h h' _
omit [GsGeo.IsDense W] in
/-- 素幂滤过中有S.G γ n 0 E=0 -/
theorem valEqZero21 (hγ:WinWt p γ) (hE:LocU E):S.G γ n 0 E = 0 := S.zero γ _ hγ (PrP3.poly4 n.zero_le hE)
omit [GsGeo.IsDense W] in
/-- 推出CtrEqv (S.G γ n j) -/
theorem eqvReflMat (hγ:WinWt p γ) (hj:j ≤ n):CtrEqv (S.G γ n j) := PrP3.eqvTop hj (S.ctrEqv γ j hγ)
omit [GsGeo.IsDense W] in
/-- 验证素幂滤过的StabFix -/
theorem smMatPoly (hγ:WinWt p γ) (hj:j ≤ n) (hE:LocU E):StabFix (lowDigits p j ∘ E) (S.G γ n j E) :=
  (S.ctrEqv γ j hγ).eqv.evalEqU (PrP3.poly4 hj hE)
omit [GsGeo.IsDense W] in
/-- 将G值化为S.G γ n j E -/
theorem mul30 (hγ:WinWt p γ) (hj:j ≤ n) (β:(ZMod (p^n))ˣ) (hE:LocU E) :
    S.G γ n j (fun ω => β*E ω) = S.G γ n j E := PrP3.mul112 hj (fun β' E' => S.unit γ j β' E' hγ) β hE
/-- 用matLow推出IsAsymptotic -/
theorem matGt6 (hγ:WinWt p γ) (hj:j ≤ n) (hE:LocU E) :
    IsAsymptotic (truncSum W n E) (S.G γ n j E) (digitFil D n (fun i => if i < j then γ else 0) E) := by
  have low := PrP3.poly4 hj hE
  rw [← spanRangeE5 hj (fun _ => hγ.1) hE]
  exact matLow hj hE (S.smMatPoly hγ hj hE) ((spanRange5 fun _ => hγ.1).eqv.evalEqU low) (S.isAsymptoticFil γ j _ hγ low)
/-- 将cPair值化为j*wtMass p γ -/
theorem matEqMul2 (hγ:WinWt p γ) (hj:j ≤ n) (hE:LocU E):cPair (entF W E) (S.G γ n j E) = j*wtMass p γ :=
  (mat88 hj hE (S.smMatPoly hγ hj hE)).trans (S.mass γ j _ hγ (PrP3.poly4 hj hE))
/-- 按条件分段定义lowWeight -/
private def lowWeight (γ:ℝ → ℝ≥0) (j:ℕ):ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0
omit [W.IsDense] in
/-- 分类得IsBddWt p (lowWeight γ j i) -/
private theorem lowInProof_2P1543 (hγ:WinWt p γ) (j i:ℕ):IsBddWt p (lowWeight γ j i) := by
  unfold lowWeight
  split_ifs
  exacts [hγ.1, IsDnsHj.constMes]
omit [W.IsDense] in
/-- 推出IsBddWt p (1-indicatorPr p) -/
private theorem isDnsFilter:IsBddWt p (1-indicatorPr p) := IsDnsHj.constBase.midFldGt (filterPr (p := p)).1.1
omit [W.IsDense] in
/-- 分类证积为零 -/
private theorem valEqZero388 (hγ:WinWt p γ) (μ:ℝ):(γ μ*(1-indicatorPr p:ℝ → ℝ≥0) μ:ℝ) = 0 := by
  by_cases hμ:μ ∈ windowRange p
  · simp [indicatorPr, hμ]
  · simp [hγ.2 μ hμ]
omit [W.IsDense] [Fact p.Prime] in
/-- 逐点证和为一 -/
private theorem addEqOne2:indicatorPr p+(1-indicatorPr p) = 1 := funext fun μ => by
  by_cases hμ:μ ∈ windowRange p <;> simp [indicatorPr, hμ]
omit [W.IsDense] in
/-- 分类得γ≤lam•indicatorPr p -/
private theorem coeffLeTop (hγ:WinWt p γ) (le: ∀ μ, γ μ ≤ lam):γ ≤ lam • indicatorPr p := fun μ => by
  by_cases hμ:μ ∈ windowRange p
  · simpa [indicatorPr, hμ] using le μ
  · simp [hγ.2 μ hμ]
omit [W.IsDense] in
/-- 素幂滤过中传递WinWt条件 -/
private theorem filterLam (hγ:WinWt p γ) (lam:ℝ≥0):WinWt p (lam • indicatorPr p-γ) := (filterPr.smul lam).midFldGt hγ.1.1
/-- 推出CtrEqv (sumSm2 D n) -/
theorem spanRange18 (n:ℕ):CtrEqv (sumSm2 D n) := spanRange5 fun _ => isDnsFilter
include S in
/-- 逐项，把配对展开为求和 -/
private theorem matrixEqMin_2P1543 (hγ:WinWt p γ) (hj:j ≤ n) (hE:LocU E) {δ:ℕ → ℝ → ℝ≥0} (hδ: ∀ i, IsBddWt p (δ i)) :
    cPair (digitFil D n (lowWeight γ j) E) (digitFil D n δ E) = ∑ i ∈ Finset.range j, wtInner p γ (δ i) := by
  rw [(spanRange (lowInProof_2P1543 hγ j) hδ 1 hE).2.2, D.mes2 (by have := S.seven_le; omega),
    ← Finset.sum_subset (Finset.range_mono hj) fun i _ hi => by simp [lowWeight, Finset.mem_range.not.1 hi]]
  exact Finset.sum_congr rfl fun i hi => by rw [lowWeight, ite_eq_left (Finset.mem_range.1 hi), wtInner]
include S in
/-- 逐项，将cPair化为积 -/
private theorem matEqMin3 (hγ:WinWt p γ) (hγ':WinWt p γ') (hj:j ≤ n) (hE:LocU E) :
    cPair (digitFil D n (lowWeight γ j) E) (digitFil D n (lowWeight γ' j') E) = (min j j':ℕ)*wtInner p γ γ' := by
  rw [S.matrixEqMin_2P1543 hγ hj hE (lowInProof_2P1543 hγ' j'), ← Finset.sum_subset (Finset.range_mono (min_le_left j j'))
    fun i hi hi' => by
      have: ¬i < j' := fun h => hi' (Finset.mem_range.2 (lt_min (Finset.mem_range.1 hi) h))
      simp [lowWeight, this, wtInner],
    Finset.sum_congr rfl fun i hi => by rw [lowWeight, ite_eq_left ((Finset.mem_range.1 hi).trans_le (min_le_right _ _))]]
  simp
include S in
/-- 化简证cPair为零 -/
private theorem matEqZero25 (hγ:WinWt p γ) (hj:j ≤ n) (hE:LocU E) :
    cPair (digitFil D n (lowWeight γ j) E) (sumSm2 D n E) = 0 := by
  rw [sumSm2, S.matrixEqMin_2P1543 hγ hj hE fun _ => isDnsFilter]
  simp only [wtInner, valEqZero388 hγ, MeasureTheory.integral_zero, Finset.sum_const_zero]
include S in
/-- 将cPair值化为j*wtMass p γ -/
private theorem matEqMul9 (hγ:WinWt p γ) (hj:j ≤ n) (hE:LocU E) :
    cPair (digitFil D n (lowWeight γ j) E) (entF W E) = j*wtMass p γ := by
  rw [← spanRange2 (D := D) hE, S.matrixEqMin_2P1543 hγ hj hE fun _ => IsDnsHj.constBase]
  simp [wtInner, wtMass]
/-- 给出素幂滤过归纳类型 -/
private inductive GeneralPositionA (S:PrSys D) (n:ℕ) (E:MSS → ZMod (p^n)):W.M.F → W.M.F → Prop
  | suppIdeal {γ:ℝ → ℝ≥0} {j:ℕ} (hγ:WinWt p γ) (hj:j ≤ n):GeneralPositionA S n E (S.G γ n j E) (digitFil D n (lowWeight γ j) E)
  | sumSm2:GeneralPositionA S n E (sumSm2 D n E) (sumSm2 D n E)
  | top:GeneralPositionA S n E (entF W E) (entF W E)
omit [W.IsDense] in
/-- 用存在性刻画Cone -/
private theorem coneIffSpan {x:W.M.F}:Cone (S.rangeEqTop n E) x ↔ ∃ y, Span (GeneralPositionA S n E) x y := by
  constructor
  · intro h
    induction h with
    | gen h =>
      obtain ⟨γ, j, hγ, hj, rfl⟩ | rfl | rfl := h
      exacts [⟨_, .gen (.suppIdeal hγ hj)⟩, ⟨_, .gen .sumSm2⟩, ⟨_, .gen .top⟩]
    | zero => exact ⟨_, .zero⟩
    | box _ _ ih ih' => exact ⟨_, ih.choose_spec.box ih'.choose_spec⟩
    | smul c _ ih => exact ⟨_, ih.choose_spec.smul c⟩
  · rintro ⟨y, h⟩
    induction h with
    | gen h =>
      cases h with
      | suppIdeal hγ hj => exact .gen (.inl ⟨_, _, hγ, hj, rfl⟩)
      | sumSm2 => exact .gen (.inr (.inl rfl))
      | top => exact .gen (.inr (.inr rfl))
    | zero => exact .zero
    | smul c _ ih => exact ih.smul c
    | box _ _ ih ih' => exact ih.box ih'
omit [W.IsDense] in
/-- 推出Le (S.G γ n j) (S.G γ n j') -/
private theorem hjA (hγ:WinWt p γ) (hj:j ≤ j') (hj':j' ≤ n):Le (S.G γ n j) (S.G γ n j') :=
  IsDnsHj.smIff11.1 (by simpa using S.sh γ n j j' 0 hγ (hj.trans hj') hj' hj)
/-- 分情形得StabFix E x -/
private theorem GeneralPositionA.evalEqU {S:PrSys D} (hE:LocU E) {x y:W.M.F} (h:GeneralPositionA S n E x y):StabFix E x := by
  cases h with
  | suppIdeal hγ hj => exact (S.eqvReflMat hγ hj).eqv.evalEqU hE
  | sumSm2 => exact (spanRange18 n).eqv.evalEqU hE
  | top => exact smMat3 hE.1
/-- 分情形比较cPair的取值 -/
private theorem matBd37 (hγ:WinWt p γ) (hj:j ≤ n) (hE:LocU E) {x y:W.M.F} (hx:GeneralPositionA S n E x y) :
    cPair (digitFil D n (lowWeight γ j) E) y ≤ cPair (S.G γ n j E) x := by
  have fix := hx.evalEqU hE
  cases hx with
  | suppIdeal hγ' hj' => exact ((S.matEqMin3 hγ hγ' hj hE).trans (S.gram _ _ n _ _ E hγ hγ' hj hj' hE).symm).le
  | sumSm2 =>
    exact (S.matEqZero25 hγ hj hE).trans_le (matNonneg (S.eqvReflMat hγ hj) (S.hjA hγ le_rfl hj) hE (fix.impMono hE.1))
  | top => rw [S.matEqMul9 hγ hj hE, matE, S.matEqMul2 hγ hj hE]
/-- 分情形得cPair y y'≤cPair x x' -/
private theorem matBd42 (hE:LocU E) {x y x' y':W.M.F} (hx:GeneralPositionA S n E x y) (hx':GeneralPositionA S n E x' y') :
    cPair y y' ≤ cPair x x' := by
  cases hx with
  | suppIdeal hγ hj => exact S.matBd37 hγ hj hE hx'
  | sumSm2 =>
    cases hx' with
    | suppIdeal hγ hj => rw [matE, matE (sumSm2 D n E)]; exact S.matBd37 hγ hj hE .sumSm2
    | sumSm2 => exact le_rfl
    | top => exact le_rfl
  | top =>
    cases hx' with
    | suppIdeal hγ hj => rw [matE, matE (entF W E)]; exact S.matBd37 hγ hj hE .top
    | sumSm2 => exact le_rfl
    | top => exact le_rfl
/-- 选取hyA2满足FlatSpan -/
private theorem exspanDim (hE:LocU E): ∃ hyA2, FlatSpan (truncSum W n E) hyA2 (IsDnsHj.spanRange7 D E) (GeneralPositionA S n E) := by
  obtain ⟨B, hB⟩ := hE.exIndRange
  obtain ⟨topA, -, -, comapBdL, -⟩ := matRange (D := D) hE hB
  refine ⟨spanRange15 W n B E, topA, IsDnsHj.spanRange9 hE, ?_, fun x y hx => ?_, fun x y hx => ?_,
    fun _ _ _ _ => S.matBd42 hE⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact comapBdL γ hγ
  · cases hx with
    | suppIdeal hγ hj => exact ⟨_, lowInProof_2P1543 hγ _, rfl⟩
    | sumSm2 => exact ⟨_, fun _ => isDnsFilter, rfl⟩
    | top => exact ⟨_, fun _ => IsDnsHj.constBase, (spanRange2 hE).symm⟩
  · cases hx with
    | suppIdeal hγ hj => exact S.matGt6 hγ hj hE
    | sumSm2 => exact IsAsymptotic.reflA _ _
    | top => exact IsAsymptotic.reflA _ _
/-- 化简得IsPolar x∧StabFix E x -/
theorem coneMat (hE:LocU E):SmulInfixl {x | Cone (S.rangeEqTop n E) x} ∧
    ∀ x, Cone (S.rangeEqTop n E) x → IsPolar x ∧ StabFix E x := by
  obtain ⟨_, G⟩ := S.exspanDim hE
  simp only [S.coneIffSpan]
  refine ⟨G.spanA5, fun x ⟨y, hx⟩ => ⟨?_, hx.isIntGtPow2 (smMatCl E).1 fun _ _ h => h.evalEqU hE⟩⟩
  obtain ⟨γ, hγ, rfl⟩ := G.smsMem hx
  simpa using ((G.genRefl hx).zMod3 hE (by have := S.seven_le; omega) hγ).1 0
/-- 逐点，把S.G化为APF.RMA.box -/
theorem add39 (hγ:WinWt p γ) (hγ':WinWt p γ') (hj:j ≤ n) (hE:LocU E) :
    S.G (γ+γ') n j E = (APF.RMA.box (S.G γ n j E) (S.G γ' n j E)) := by
  obtain ⟨_, G⟩ := S.exspanDim hE
  refine G.xE23 (.gen (.suppIdeal (hγ.add hγ') hj)) ?_
  rw [show lowWeight (γ+γ') j = lowWeight γ j+lowWeight γ' j from funext fun i => by by_cases h:i < j <;> simp [lowWeight, h],
    (spanRange (lowInProof_2P1543 hγ j) (lowInProof_2P1543 hγ' j) 1 hE).1]
  exact .box (.gen (.suppIdeal hγ hj)) (.gen (.suppIdeal hγ' hj))
/-- 证明G与数乘相容 -/
theorem pow10 (hγ:WinWt p γ) (c:ℝ≥0) (hj:j ≤ n) (hE:LocU E):S.G (c • γ) n j E = c • S.G γ n j E := by
  obtain ⟨_, G⟩ := S.exspanDim hE
  refine G.xE23 (.gen (.suppIdeal (hγ.smul c) hj)) ?_
  rw [show lowWeight (c • γ) j = c • lowWeight γ j from funext fun i => by by_cases h:i < j <;> simp [lowWeight, h],
    IsDnsHj.spanRange10 hE (lowInProof_2P1543 hγ j)]
  exact .smul c (.gen (.suppIdeal hγ hj))
omit [W.IsDense] in
/-- 构造Cone所需见证 -/
private theorem coneInProof_11P1543 (hγ:WinWt p γ) (hj:j ≤ n):Cone (S.rangeEqTop n E) (S.G γ n j E) :=
  .gen (.inl ⟨γ, j, hγ, hj, rfl⟩)
/-- 对s归纳，把和式化为boxSum -/
theorem sumEqSpan {ι:Type} {s:Finset ι} {f:ι → ℝ → ℝ≥0} (hf: ∀ i ∈ s, WinWt p (f i)) (hj:j ≤ n) (hE:LocU E) :
    S.G (∑ i ∈ s, f i) n j E = boxSum s fun i => S.G (f i) n j E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using S.pow10 WinWt.aevalIff 0 hj hE
  | insert a s ha ih =>
    have hs: ∀ i ∈ s, WinWt p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [span4 (S.coneMat hE).1 ha fun i hi => S.coneInProof_11P1543 (hf i hi) hj, Finset.sum_insert ha,
      S.add39 (hf a (Finset.mem_insert_self a s)) (WinWt.mprA hs) hj hE, ih hs]
/-- 将box值化为entF W E -/
theorem exSpanEqEqRingEq (hE:LocU E):(APF.RMA.box (S.G (indicatorPr p) n n E) (sumSm2 D n E)) = entF W E := by
  obtain ⟨_, G⟩ := S.exspanDim hE
  refine G.xE23 ?_ (.gen .top)
  have atTopA3:(APF.RMA.box (digitFil D n (lowWeight (indicatorPr p) n) E) (sumSm2 D n E)) = entF W E := by
    rw [sumSm2, ← (spanRange (lowInProof_2P1543 filterPr n) (fun _ => isDnsFilter) 1 hE).1, ← spanRange2 (D := D) hE]
    exact IsDnsHj.spanRangeEq (fun i hi => by rw [Pi.add_apply, lowWeight, ite_eq_left hi, addEqOne2]) E
  rw [← atTopA3]
  exact .box (.gen (.suppIdeal filterPr le_rfl)) (.gen .sumSm2)
/-- 素幂滤过中有Le x z -/
private theorem aLeExp {x y y' z:PPF W n} (hx:CtrEqv x) (hy:Eqv y) (hy':Eqv y') (h:Le x y)
    (hz: ∀ E, LocU E → (APF.RMA.box (y E) (y' E)) = z E):Le x z :=
  valIffComap.2 (iffIndepIff.2 fun E hE => hz E hE ▸ IndepDist.box hx (hy.evalEqU hE) (hy'.evalEqU hE) (iffIndepIff.1 (valIffComap.1 h) E hE))
/-- 推出Le (S.G γ n j) (S.G γ' n j') -/
theorem diffHj (hγ:WinWt p γ) (hγ':WinWt p γ') (le:γ ≤ γ') (hj:j ≤ j') (hj':j' ≤ n) :
    Le (S.G γ n j) (S.G γ' n j') := by
  have diff := hγ'.midFldGt hγ.1.1
  refine aLeExp (S.eqvReflMat hγ (hj.trans hj')) (S.eqvReflMat hγ hj').eqv (S.eqvReflMat diff hj').eqv (S.hjA hγ hj hj')
    fun E hE => ?_
  rw [← S.add39 hγ diff hj' hE, add_tsub_cancel_of_le le]
/-- 将box值化为lam•entF W E -/
private theorem lam34 (lam:ℝ≥0) (hE:LocU E) :
    (APF.RMA.box (S.G (lam • indicatorPr p) n n E) (lam • sumSm2 D n E)) = lam • entF W E := by
  rw [S.pow10 filterPr lam le_rfl hE, ← boxE, S.exSpanEqEqRingEq hE]
/-- 验证数乘满足Le -/
theorem lamGt2 (hγ:WinWt p γ) (le: ∀ μ, γ μ ≤ lam) (hj:j ≤ n):Le (S.G γ n j) fun E => lam • entF W E :=
  aLeExp (S.eqvReflMat hγ hj) (S.eqvReflMat (filterPr.smul lam) le_rfl).eqv ((spanRange18 n).eqv.smul lam)
    (S.diffHj hγ (filterPr.smul lam) (coeffLeTop hγ le) hj le_rfl) fun _ => S.lam34 lam
omit [GsGeo.IsDense W] in
/-- 按定义验证Cone -/
private theorem coneLam (hγ:WinWt p γ) (lam:ℝ≥0):Cone (S.rangeEqTop n E) (S.co γ lam n E) := by
  rw [co, ← S.addFilterEq2]
  exact (S.coneInProof_11P1543 (filterLam hγ lam) le_rfl).box (.smul lam (.gen (.inr (.inl rfl))))
/-- 推出CtrEqv (S.co γ lam n) -/
theorem lam15 (hγ:WinWt p γ) (lam:ℝ≥0) (n:ℕ):CtrEqv (S.co γ lam n) :=
  ⟨(S.ctrEqv _ n (filterLam hγ lam)).eqv.box ((spanRange18 n).eqv.smul lam),
    fun _ hE => ((S.coneMat hE).2 _ (S.coneLam hγ lam)).1⟩
/-- 将box值化为lam•entF W E -/
theorem lam10 (hγ:WinWt p γ) (le: ∀ μ, γ μ ≤ lam) (hE:LocU E) :
    (APF.RMA.box (S.G γ n n E) (S.co γ lam n E)) = lam • entF W E := by
  rw [co, ← S.addFilterEq2, ← (S.coneMat hE).1.elimA (S.coneInProof_11P1543 hγ le_rfl) (S.coneInProof_11P1543 (filterLam hγ lam) le_rfl)
    (Cone.smul lam (.gen (.inr (.inl rfl)))), ← S.add39 hγ (filterLam hγ lam) le_rfl hE,
    (add_tsub_cancel_of_le) (coeffLeTop hγ le), S.lam34 lam hE]
/-- 线性组合，将cPair化为积 -/
theorem matEqLam (hγ:WinWt p γ) (le: ∀ μ, γ μ ≤ lam) (hj:j ≤ n) (hE:LocU E) :
    cPair (S.G γ n j E) (S.co γ lam n E) = j*(lam*wtMass p γ-wtInner p γ γ) := by
  have add := (S.coneMat hE).1.add _ (S.coneInProof_11P1543 hγ le_rfl) _ (S.coneLam hγ lam) _ (S.coneInProof_11P1543 hγ hj)
  rw [S.lam10 hγ le hE, matE2, matE, S.matEqMul2 hγ hj hE, S.gram γ γ n j n E hγ hγ hj le_rfl hE,
    min_eq_left hj] at add
  linarith
/-- 选取ℒ满足SmulInfixl -/
theorem matEqZero5 {σ:Type} [Fintype σ] [DecidableEq σ] {E:σ → MSS → ZMod (p^n)}
    (hE:LocU fun ω α => E α ω): ∃ ℒ:Set W.M.F, SmulInfixl ℒ ∧ (∀ α x, Cone (S.rangeEqTop n (E α)) x → x ∈ ℒ) ∧
      (∀ x ∈ ℒ, IsPolar x ∧ StabFix (fun ω α => E α ω) x) ∧
      ∀ α α' x x', α ≠ α' → Cone (S.rangeEqTop n (E α)) x → Cone (S.rangeEqTop n (E α')) x' → cPair x x' = 0 := by
  obtain ⟨valE2, ind⟩ := iffIndep.1 hE
  have one := fun α => S.coneMat (valE2 α)
  obtain ⟨ℒ, flat, sub, hN, -⟩ := mat183 ind (fun α => (one α).1) fun α => (one α).2
  exact ⟨ℒ, flat, fun α x hx => sub α hx, hN, fun α α' x x' e hx hx' =>
    matEqZero3 (indepIff.1 (IsDnsHj.coordGt2 hE e)).2.2 ((one α).2 x hx).1 ((one α).2 x hx).2 ((one α').2 x' hx').2⟩
end PrSys
end APF.PPM
end
end

/- P.M28858 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA ResGeo
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {D:DigMod W}
namespace PrSys
variable (S:PrSys D)
/-- 用数乘定义evNIdl -/
def evNIdl (γ:ℝ → ℝ≥0) (n:ℕ) (a:Fin n → ℝ≥0):PPF W n := fun E =>
  boxSum Finset.univ fun j:Fin n => a j • S.G γ n (j+1) E
variable {γ γ':ℝ → ℝ≥0} {n:ℕ} {lam:ℝ≥0} {E:MSS → ZMod (p^n)}
/-- 推出S.evNIdl γ n 0 E=0 -/
theorem valEqZero95 (γ:ℝ → ℝ≥0) (E:MSS → ZMod (p^n)):S.evNIdl γ n 0 E = 0 :=
  spanEqZero3 fun _ _ => RMA.valEqZero3 _
/-- 证明evNIdl与数乘相容 -/
theorem spanSmulEq (γ:ℝ → ℝ≥0) (t:ℝ≥0) (a:Fin n → ℝ≥0) (E:MSS → ZMod (p^n)) :
    S.evNIdl γ n (t • a) E = t • S.evNIdl γ n a E := by
  rw [evNIdl, evNIdl, span3]
  exact spanE fun j _ => mul_smul _ _ _
/-- 构造Cone所需见证 -/
theorem cone11 (hγ:WinWt p γ) {j:ℕ} (hj:j ≤ n) (E:MSS → ZMod (p^n)):Cone (S.rangeEqTop n E) (S.G γ n j E) :=
  .gen (.inl ⟨γ, j, hγ, hj, rfl⟩)
/-- 验证滤过系的Cone -/
theorem wittMemAdd (hγ:WinWt p γ) (t:ℝ≥0) (j:Fin n) (E:MSS → ZMod (p^n)) :
    Cone (S.rangeEqTop n E) (t • S.G γ n (j+1) E) := .smul t (S.cone11 hγ j.2 E)
/-- 按定义验证Cone -/
theorem cone10 (E:MSS → ZMod (p^n)):Cone (S.rangeEqTop n E) (entF W E) := .gen (.inr (.inr rfl))
variable [W.IsDense]
/-- 验证滤过系的Cone -/
theorem cone12 (hγ:WinWt p γ) (hE:LocU E) (a:Fin n → ℝ≥0):Cone (S.rangeEqTop n E) (S.evNIdl γ n a E) :=
  (S.coneMat hE).1.spanMemL fun j _ => S.wittMemAdd hγ (a j) j E
/-- 把S.evNIdl化为APF.RMA.box -/
theorem add119 (hγ:WinWt p γ) (hE:LocU E) (a b:Fin n → ℝ≥0) :
    S.evNIdl γ n (a+b) E = (APF.RMA.box (S.evNIdl γ n a E) (S.evNIdl γ n b E)) := by
  rw [evNIdl, evNIdl, evNIdl, ← (S.coneMat hE).1.span5 (fun j _ => S.wittMemAdd hγ (a j) j E)
    fun j _ => S.wittMemAdd hγ (b j) j E]
  exact spanE fun j _ => (add5 _ _ _).symm
/-- 将S.evNIdl化为数乘 -/
theorem add106 (hγ:WinWt p γ) (hE:LocU E) {a:Fin n → ℝ≥0} (j:Fin n) (ha: ∀ j' ≠ j, a j' = 0) :
    S.evNIdl γ n a E = a j • S.G γ n (j+1) E :=
  (S.coneMat hE).1.span9 (Finset.mem_univ j) (S.wittMemAdd hγ (a j) j E) fun j' _ e => by
    rw [ha j' e, RMA.valEqZero3]
/-- 逐项，把配对展开为求和 -/
theorem matEqMin9 (hγ:WinWt p γ) (hγ':WinWt p γ') (hE:LocU E) (a b:Fin n → ℝ≥0) :
    cPair (S.evNIdl γ n a E) (S.evNIdl γ' n b E) =
      ∑ j:Fin n, ∑ j':Fin n, (a j:ℝ)*((min (j:ℕ) j'+1)*wtInner p γ γ')*b j' := by
  rw [evNIdl, evNIdl, (S.coneMat hE).1.matE76 (fun j _ => S.wittMemAdd hγ (a j) j E)
    fun j _ => S.wittMemAdd hγ' (b j) j E]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [mat4, matE2, S.gram γ γ' n _ _ E hγ hγ' j.2 j'.2 hE, Nat.succ_min_succ]
  push_cast
  ring
/-- 逐项证转换数域求cPair的值 -/
theorem matE307 (hγ:WinWt p γ) (hE:LocU E) (a:Fin n → ℝ≥0) :
    cPair (S.evNIdl γ n a E) (entF W E) = Ultralimits.eNNRealLeMetric n (wtMass p γ) a := by
  rw [matE, evNIdl, (S.coneMat hE).1.matBd2 (S.cone10 E) fun j _ => S.wittMemAdd hγ (a j) j E, Ultralimits.eNNRealLeMetric]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matE2, S.matEqMul2 hγ j.2 hE]
  push_cast
  ring
/-- 改写得CtrEqv (S.evNIdl γ n a) -/
theorem eqvSpan2 (hγ:WinWt p γ) (a:Fin n → ℝ≥0):CtrEqv (S.evNIdl γ n a) where
  eqv g E hE := by
    rw [evNIdl, span2]
    exact spanE fun j _ => by rw [smul_comm, (S.eqvReflMat hγ j.2).eqv g E hE]
  isCentered E hE := ((S.coneMat hE).2 _ (S.cone12 hγ hE a)).1
omit [GsGeo.IsDense W] in
/-- 比较evNIdl第4个输入 -/
theorem mul272 (hγ:WinWt p γ) (a:Fin n → ℝ≥0) (β:(ZMod (p^n))ˣ) (hE:LocU E) :
    S.evNIdl γ n a (fun ω => β*E ω) = S.evNIdl γ n a E :=
  spanE fun j _ => by rw [S.mul30 hγ j.2 β hE]
/-- 把box嵌套改为右结合 -/
private theorem shiftElimEq {E E':MSS → ZMod (p^n)} (hE:LocU (pairV E E')) {x x' y y':W.M.F}
    (hx:Cone (S.rangeEqTop n E) x) (hx':Cone (S.rangeEqTop n E) x') (hy:Cone (S.rangeEqTop n E') y)
    (hy':Cone (S.rangeEqTop n E') y'):(APF.RMA.box (APF.RMA.box x x') (APF.RMA.box y y')) = (APF.RMA.box (APF.RMA.box x y) (APF.RMA.box x' y')) := by
  obtain ⟨h₁, h₂, ind⟩ := indepIff.1 hE
  have sub := (S.coneMat h₁).2
  have sub' := (S.coneMat h₂).2
  exact (dist2 ind (sub _ hx).1 (sub _ hx').1 (sub _ (hx.box hx')).1 (sub _ hx).2 (sub _ hx').2
    (sub' _ hy).2 (sub' _ hy').2).2.2.symm
/-- 改写传递IsDnsHj.LeShift条件 -/
private theorem addBd27 (hγ:WinWt p γ) {χ:ZMod (p^n)} {a b a' b':Fin n → ℝ≥0}
    (s:IsDnsHj.LeShift χ (S.evNIdl γ n a) (S.evNIdl γ n b)) (s':IsDnsHj.LeShift χ (S.evNIdl γ n a') (S.evNIdl γ n b')) :
    IsDnsHj.LeShift χ (S.evNIdl γ n (a+a')) (S.evNIdl γ n (b+b')) := fun E E' hE => by
  have hEImpl := IsDnsHj.addGt4 hE χ
  obtain ⟨h₁, h₂, -⟩ := indepIff.1 hE
  have h₃ := (indepIff.1 hEImpl).1
  have m := fun {E:MSS → ZMod (p^n)} (hE:LocU E) => S.cone12 hγ hE
  rw [S.add119 hγ h₃, S.add119 hγ h₁, S.add119 hγ h₂, S.shiftElimEq hEImpl (m h₃ _) (m h₃ _) (m h₂ _) (m h₂ _),
    S.shiftElimEq hE (m h₁ _) (m h₁ _) (m h₂ _) (m h₂ _), s E E' hE, s' E E' hE]
/-- 用congrArg推出IsDnsHj.LeShift -/
theorem sm261 (hγ:WinWt p γ) (χ:ZMod (p^n)) {a b:Fin n → ℝ≥0} (hab: ∀ m, Ultralimits.subMemL a m ≤ Ultralimits.subMemL b m) :
    IsDnsHj.LeShift χ (S.evNIdl γ n a) (S.evNIdl γ n b) := by
  have single: ∀ (j:Fin n) t E, LocU E →
      S.evNIdl γ n (fun k => (Pi.single ((), j) t:Unit × Fin n → ℝ≥0) ((), k)) E = t • S.G γ n (j+1) E :=
    fun j t E hE => by rw [S.add106 hγ hE j fun _ e => by simp [e], Pi.single_eq_same]
  refine IsDnsHj.szInd (ι := Unit) 0
    (P := fun A B => IsDnsHj.LeShift χ (S.evNIdl γ n fun k => A ((), k)) (S.evNIdl γ n fun k => B ((), k)))
    (fun A B A' B' s s' => S.addBd27 hγ s s') (fun B E E' _ => ?_) (fun _ _ _ hj => absurd hj (Nat.not_lt_zero _))
    (fun _ j j' t hj => ?_) (A := fun q => a q.2) (B := fun q => b q.2) fun _ m => hab m
  · exact congrArg (fun t => APF.RMA.box t _) ((S.valEqZero95 γ _).trans (S.valEqZero95 γ _).symm)
  · have gen := (S.sh γ n (j+1) (j'+1) 0 hγ j.2 j'.2 (by simpa using hj)).mul χ
    rw [Fin.val_zero, pow_zero, one_mul] at gen
    exact (gen.smul t).congr (single j t) (single j' t)
/-- 验证数乘满足Le -/
theorem lamGt8 (hγ:WinWt p γ) (le: ∀ μ, γ μ ≤ lam) (a:Fin n → ℝ≥0) :
    Le (S.evNIdl γ n a) fun E => (lam * ∑ j, a j) • entF W E := by
  cases n with
  | zero => exact fun E E' _ => by simp [evNIdl]
  | succ m =>
    have top:IsDnsHj.LeShift 1 (S.evNIdl γ (m+1) a) fun E => (∑ j, a j) • S.G γ (m+1) (m+1) E := by
      refine (S.sm261 hγ 1 (b := Pi.single (Fin.last m) (∑ j, a j)) fun k => ?_).congr (fun _ _ => rfl)
        fun E hE => by rw [S.add106 hγ hE (Fin.last m) fun _ e => by simp [e], Pi.single_eq_same, Fin.val_last]
      refine le_of_le_of_eq ?_ (Finset.sum_eq_single (Fin.last m) (fun j _ e => by simp [e]) (by simp)).symm
      rw [Pi.single_eq_same, Fin.val_last]
      split_ifs with hk
      · exact Finset.sum_le_sum fun j _ => by split_ifs <;> simp
      · exact (Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hk (h.trans j.is_le)).le
    have eqvRefl := S.eqvReflMat hγ (le_refl (m+1))
    have mid:CtrEqv fun E => (∑ j, a j) • S.G γ (m+1) (m+1) E :=
      ⟨fun g E hE => by rw [smul_comm, eqvRefl.eqv g E hE], fun E hE => (eqvRefl.isCentered E hE).smul _⟩
    have last := (S.lamGt2 hγ le (le_refl (m+1))).smul (∑ j, a j)
    simp only [smul_smul, mul_comm (∑ j, a j)] at last
    exact (IsDnsHj.smIff11.1 top).trans (S.eqvSpan2 hγ a).eqv mid
      (fun g E hE => by rw [smul_comm, eqvSm g E hE]) last

omit [W.IsDense] in
/-- 分类得IsBddWt p (lowWeight γ j i) -/
private theorem lowInProof_2P2258 (hγ:WinWt p γ) (j i:ℕ):IsBddWt p (lowWeight γ j i) := by
  unfold lowWeight
  split_ifs
  exacts [hγ.1, IsDnsHj.constMes]
include S in
/-- 逐项，将cPair化为积 -/
private theorem matrixEqMin_2P2258 (hγ:WinWt p γ) (hE:LocU E) {j j':ℕ} (hj:j ≤ n) :
    cPair (digitFil D n (lowWeight γ j) E) (digitFil D n (lowWeight γ j') E) = (min j j':ℕ)*wtInner p γ γ := by
  rw [(spanRange (lowInProof_2P2258 hγ j) (lowInProof_2P2258 hγ j') 1 hE).2.2, D.mes2 (le_trans (by norm_num) S.seven_le),
    ← Finset.sum_subset (Finset.range_mono ((min_le_left j j').trans hj)) fun i _ hi => by
      rcases min_le_iff.1 (not_lt.1 (Finset.mem_range.not.1 hi)) with h | h <;> simp [lowWeight, h.not_gt],
    Finset.sum_congr rfl (g := fun _ => wtInner p γ γ) fun i hi => by
      obtain ⟨h, h'⟩ := lt_min_iff.1 (Finset.mem_range.1 hi)
      simp [lowWeight, h, h', wtInner]]
  simp
/-- 选取函数δ满足IsAsymptotic -/
theorem matGe (hγ:WinWt p γ) (hE:LocU E) (a:Fin n → ℝ≥0) :
    ∃ δ:ℕ → ℝ → ℝ≥0, (∀ i, IsBddWt p (δ i)) ∧ IsAsymptotic (truncSum W n E) (S.evNIdl γ n a E) (digitFil D n δ E) := by
  obtain ⟨E', -, ind⟩ := isRatLeSqrt Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.rangeE ind.symm
  obtain ⟨topA, -, -, comapBdL, -⟩ := matRange (D := D) hE hB
  have G:FlatSpan (truncSum W n E) (spanRange15 W n B E) (IsDnsHj.spanRange7 D E)
      fun x y => ∃ j ≤ n, x = S.G γ n j E ∧ y = digitFil D n (lowWeight γ j) E := by
    refine ⟨topA, IsDnsHj.spanRange9 hE, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact comapBdL δ hδ
    · rintro _ _ ⟨j, -, -, rfl⟩
      exact ⟨_, lowInProof_2P2258 hγ j, rfl⟩
    · rintro _ _ ⟨j, hj, rfl, rfl⟩
      exact S.matGt6 hγ hj hE
    · rintro _ _ _ _ ⟨j, hj, rfl, rfl⟩ ⟨j', hj', rfl, rfl⟩
      rw [S.matrixEqMin_2P2258 hγ hE hj, S.gram γ γ n j j' E hγ hγ hj hj' hE]
  have span:Span _ (S.evNIdl γ n a E) _ :=
    Span.spanA fun (j:Fin n) _ => .smul (a j) (.gen (S := fun x y =>
      ∃ j ≤ n, x = S.G γ n j E ∧ y = digitFil D n (lowWeight γ j) E) ⟨j+1, j.2, rfl, rfl⟩)
  obtain ⟨δ, hδ, e⟩ := G.smsMem span
  exact ⟨δ, hδ, e ▸ G.genRefl span⟩
end PrSys
end APF.PPM
end
end

/- P.M33960 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA ResGeo
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} {D:DigMod W}
namespace PrSys
variable (S:PrSys D)
/-- 用数乘定义gramEqDet -/
def gramEqDet (γ:ℝ → ℝ≥0) (n:ℕ):Ultralimits.BotCases W n := fun E a =>
  boxSum Finset.univ fun α => boxSum Finset.univ fun j:Fin n => a (α, j) • S.G γ n (j+1) (E α)
variable [W.IsDense] {γ γ':ℝ → ℝ≥0} {n:ℕ} {lam:ℝ≥0} {σ:Type} [Fintype σ] [DecidableEq σ]
  {E:σ → MSS → ZMod (p^n)}
omit [W.IsDense] [DecidableEq σ] in
omit [NeZero p] in
/-- 把S.gramEqDet化为boxSum -/
private theorem sm36 (γ:ℝ → ℝ≥0) (E:σ → MSS → ZMod (p^n)) (a:σ × Fin n → ℝ≥0) :
    S.gramEqDet γ n E a = boxSum Finset.univ fun α => S.evNIdl γ n (fun j => a (α, j)) (E α) := rfl
omit [W.IsDense] in
omit [NeZero p] in
/-- 把S.gramEqDet化为S.evNIdl -/
private theorem smUniqueGt (γ:ℝ → ℝ≥0) (E:MSS → ZMod (p^n)) (a:Unit × Fin n → ℝ≥0) :
    S.gramEqDet γ n (fun _:Unit => E) a = S.evNIdl γ n (fun j => a ((), j)) E := by
  rw [sm36, Finset.univ_unique, span8]
omit [W.IsDense] [DecidableEq σ] in
omit [NeZero p] in
/-- 证明gramEqDet与数乘相容 -/
private theorem spanEq (γ:ℝ → ℝ≥0) (E:σ → MSS → ZMod (p^n)) (t:ℝ≥0) (a:σ × Fin n → ℝ≥0) :
    S.gramEqDet γ n E (t • a) = t • S.gramEqDet γ n E a := by
  rw [sm36, sm36, span3]
  exact spanE fun α _ => S.spanSmulEq γ t _ _
/-- 把S.gramEqDet化为APF.RMA.box -/
private theorem add7 (hγ:WinWt p γ) (hE:LocU fun ω α => E α ω) (a b:σ × Fin n → ℝ≥0) :
    S.gramEqDet γ n E (a+b) = (APF.RMA.box (S.gramEqDet γ n E a) (S.gramEqDet γ n E b)) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.matEqZero5 hE
  have valE2 := (iffIndep.1 hE).1
  rw [sm36, sm36, sm36, ← flat.span5 (fun α _ => mem α _ (S.cone12 hγ (valE2 α) _))
    fun α _ => mem α _ (S.cone12 hγ (valE2 α) _)]
  exact spanE fun α _ => S.add119 hγ (valE2 α) _ _
/-- 逐点，把S.gramEqDet化为S.G -/
theorem finsupp3 (hγ:WinWt p γ) (hE:LocU fun ω α => E α ω) (α:σ) (j:Fin n) :
    S.gramEqDet γ n E (Pi.single (α, j) 1) = S.G γ n (j+1) (E α) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.matEqZero5 hE
  have valE2 := (iffIndep.1 hE).1
  rw [sm36, flat.span9 (Finset.mem_univ α) (mem α _ (S.cone12 hγ (valE2 α) _)) fun β _ e => by
    rw [← S.valEqZero95 γ (E β)]
    exact congrArg (S.evNIdl γ n · (E β)) (funext fun k => by simp [e]),
    S.add106 hγ (valE2 α) j fun k e => by simp [e], Pi.single_eq_same, one_smul]
/-- 逐项，把配对展开为求和 -/
private theorem matE95 (hγ:WinWt p γ) (hγ':WinWt p γ') (hE:LocU fun ω α => E α ω) (a b:σ × Fin n → ℝ≥0) :
    cPair (S.gramEqDet γ n E a) (S.gramEqDet γ' n E b) = ∑ x, ∑ y, (a x:ℝ)*Ultralimits.cardEqT σ n (wtInner p γ γ') x y*b y := by
  obtain ⟨ℒ, flat, mem, -, suppE⟩ := S.matEqZero5 hE
  have valE2 := (iffIndep.1 hE).1
  rw [sm36, sm36, flat.matE76 (fun α _ => mem α _ (S.cone12 hγ (valE2 α) _))
    fun α _ => mem α _ (S.cone12 hγ' (valE2 α) _), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single_of_mem α (Finset.mem_univ α) fun β _ e =>
    suppE α β _ _ e.symm (S.cone12 hγ (valE2 α) _) (S.cone12 hγ' (valE2 β) _), S.matEqMin9 hγ hγ' (valE2 α)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem α (Finset.mem_univ α) fun β _ e => by
    simp [Ultralimits.cardEqT, e.symm]]
  simp [Ultralimits.cardEqT]
/-- 构造IsPolar所需见证 -/
private theorem matCondGt2 (hγ:WinWt p γ) (hE:LocU fun ω α => E α ω) (a:σ × Fin n → ℝ≥0) :
    IsPolar (S.gramEqDet γ n E a) ∧ StabFix (fun ω α => E α ω) (S.gramEqDet γ n E a) :=
  let ⟨_, flat, mem, hN, _⟩ := S.matEqZero5 hE
  hN _ (flat.spanMemL fun α _ => mem α _ (S.cone12 hγ ((iffIndep.1 hE).1 α) _))
/-- 逐点核对S.gramEqDet的等式 -/
private theorem flatMemGt2 (hγ:WinWt p γ) (hE:LocU fun ω α => E α ω) {τ:Type} [Fintype τ] (i:τ ↪ σ)
    {a:σ × Fin n → ℝ≥0} (ha: ∀ q, q.1 ∉ Set.range i → a q = 0) :
    S.gramEqDet γ n E a = S.gramEqDet γ n (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.matEqZero5 hE
  exact flat.spanE19 (u := fun α => S.evNIdl γ n (fun j => a (α, j)) (E α)) i
    (fun α => mem α _ (S.cone12 hγ ((iffIndep.1 hE).1 α) _)) fun α hα => by
      rw [show (fun j => a (α, j)) = 0 from funext fun j => ha (α, j) hα, valEqZero95]
/-- 把S.gramEqDet化为APF.RMA.box -/
private theorem span52 (hγ:WinWt p γ) (hE:LocU fun ω α => E α ω) {α β:σ} (e:α ≠ β) (a:σ × Fin n → ℝ≥0) :
    S.gramEqDet γ n E a = (APF.RMA.box (APF.RMA.box (S.evNIdl γ n (fun j => a (α, j)) (E α)) (S.evNIdl γ n (fun j => a (β, j)) (E β))) (boxSum ((Finset.univ.erase α).erase β) fun δ => S.evNIdl γ n (fun j => a (δ, j)) (E δ))) :=
  let ⟨_, flat, mem, _⟩ := S.matEqZero5 hE
  flat.span6 (u := fun δ => S.evNIdl γ n (fun j => a (δ, j)) (E δ)) e fun δ =>
    mem δ _ (S.cone12 hγ ((iffIndep.1 hE).1 δ) _)
/-- 核对update对gramEqDet的影响 -/
private theorem comb8 (hγ:WinWt p γ) (hE:LocU fun ω α => E α ω) (a:σ × Fin n → ℝ≥0) {α β:σ} (e:α ≠ β)
    (u:(ZMod (p^n))ˣ) (χ:ZMod (p^n))
    (ha: ∀ m, Ultralimits.subMemL (fun j => a (α, j)) m ≤ Ultralimits.subMemL (fun j => a (β, j)) m) :
    S.gramEqDet γ n (Function.update E α fun ω => u*E α ω+χ*E β ω) a = S.gramEqDet γ n E a := by
  have two := IsDnsHj.coordGt2 hE e
  rw [S.span52 hγ (IsDnsHj.updateGt2 hE e u χ) e, S.span52 hγ hE e, Function.update_self,
    Function.update_of_ne e.symm, S.sm261 hγ χ ha _ _ (by simpa using IsDnsHj.updateGt two u 0),
    S.mul272 hγ _ u (indepIff.1 two).1]
  refine congrArg _ (spanE fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]
/-- 选取Ξ满足IsAsymptotic -/
private theorem spanGe2 (hγ:WinWt p γ) (hE:LocU fun ω α => E α ω) (a:σ × Fin n → ℝ≥0) :
    ∃ (Ξ:W.M.F) (δ:σ → ℕ → ℝ → ℝ≥0), (∀ α i, IsBddWt p (δ α i)) ∧
      IsAsymptotic Ξ (S.gramEqDet γ n E a) (boxSum Finset.univ fun α => digitFil D n (δ α) (E α)) := by
  have valE2 := (iffIndep.1 hE).1
  have hp:3 ≤ p := le_trans (by norm_num) S.seven_le
  cases n with
  | zero =>
    refine ⟨0, 0, fun _ _ => IsDnsHj.constMes, iffHy.2 (spanE fun α _ => ?_)⟩
    rw [digitFil, Finset.univ_eq_empty, spanEqZero, Finset.range_zero, spanEqZero]
  | succ m =>
    have one: ∀ α, APF.ResGeo.degNeEval ((1:Matrix σ σ (ZMod (p^(m+1)))) α) E = E α := fun α => funext fun ω => by
      simp [APF.ResGeo.degNeEval, Matrix.one_apply]
    have zEqOne2: ∀ α i, smZMod14 i ((1:Matrix σ σ (ZMod (p^(m+1)))) α) E = digitAt p i ∘ E α := fun α i => by
      have:Fact (1 < p^(m+1)) := ⟨Nat.one_lt_pow m.succ_ne_zero (by omega)⟩
      have d₀:digitAt p 0 (0:ZMod (p^(m+1))) = 0 := by simp [digitAt]
      have d₁:digitAt p 0 (1:ZMod (p^(m+1))) = 1 := by simp [digitAt, ZMod.val_one]
      funext ω
      simp [smZMod14, APF.ResGeo.degNeEval, Matrix.one_apply, apply_ite (digitAt p 0), d₀, d₁]
    choose δ coneMemNe opTgt using fun α => S.matGe hγ (valE2 α) fun j => a (α, j)
    have := chartA hE 1 isUnit_one δ coneMemNe (fun α => S.evNIdl γ (m+1) (fun j => a (α, j)) (E α))
      (fun α => by rw [one]; exact (S.eqvSpan2 hγ _).eqv.evalEqU (valE2 α)) (fun α => by rw [one]; exact opTgt α) hp
    simp only [zEqOne2] at this
    exact ⟨_, δ, coneMemNe, this⟩
/-- 构造SubEqCases所需见证 -/
theorem spanGeDigits (hγ:WinWt p γ) (hE:LocU fun ω α => E α ω) (a:σ × Fin n → ℝ≥0) :
    SubEqCases (S.gramEqDet γ n E a) := by
  obtain ⟨Ξ, δ, hδ, opTgt⟩ := S.spanGe2 hγ hE a
  have digits := IsDnsHj.zModGt hE
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun q:σ × Fin n => digitAt p q.2 ∘ E q.1) digits
  have outPr := spanGtIndicator2 D (le_trans (by norm_num) S.seven_le) (E := fun q:σ × Fin n => digitAt p q.2 ∘ E q.1) digits
    (fun q => δ q.1 q.2) fun q => hδ _ _
  rw [flat.span15 fun q => mem _ q (hδ _ _)] at outPr
  rw [spanE (u := fun α => digitFil D n (δ α) (E α)) fun α _ =>
    flat.span38 fun i hi => mem _ (α, ⟨i, hi⟩) (hδ α i)] at opTgt
  rwa [SubEqCases, opTgt.castGtNeSec.1, opTgt.castGtNeSec.2.1]
/-- 由spanE推得lam3 -/
theorem lam3 (hγ:WinWt p γ) (le: ∀ μ, γ μ ≤ lam):Ultralimits.SmOnePt (S.gramEqDet γ n) (wtInner p γ γ) (wtMass p γ) lam where
  add _ a b hE := S.add7 hγ hE a b
  smul E t a _ := S.spanEq γ E t a
  gram _ a b hE := S.matE95 hγ hγ hE a b
  sub _ i _ hE ha := S.flatMemGt2 hγ hE i ha
  zMod_5 E a g hE := by
    rw [sm36, span2]
    exact spanE fun α _ => (S.eqvSpan2 hγ _).eqv g _ ((iffIndep.1 hE).1 α)
  mvPDvdEval E a α β u χ e hu hE ha := by
    obtain ⟨u, rfl⟩ := hu
    exact S.comb8 hγ hE a e u χ ha
  submoduleZMod_22 E Z f a hE ind ha := by
    rw [smUniqueGt, smUniqueGt]
    have eqv := (S.eqvSpan2 hγ fun j => a ((), j)).eqv
    exact add10 eqv ((S.lamGt8 hγ le _).exAddLeAddGt eqv (mul_le_of_le_one_right' ha)) hE ind f
  mod E E' a hE hEImpl := by
    rw [smUniqueGt, smUniqueGt]
    simpa using distLeAdd (S.eqvSpan2 hγ _).eqv (valIffComap.1 (S.lamGt8 hγ le fun j => a ((), j))) hE hEImpl
  submoduleZMod_45 E Z a hE ind := by
    have mem := S.cone12 hγ hE fun j => a ((), j)
    have sub := (S.coneMat hE).2
    have prod := dist2 ind (sub _ mem).1 (matH hE.1) (sub _ (mem.box (S.cone10 E))).1 (sub _ mem).2
      (smMat3 hE.1) (smMatCl Z).1.zero (smMat3 ind.2.1)
    rw [Ultralimits.lab, one_smul, smUniqueGt, ← S.matE307 hγ hE]
    refine (congrArg _ (entropyindep ind).1).trans ?_
    simpa using prod.2.1
  yMembership _ _ _ _ := GsGeo.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod _ _ a b _ _ hE ind hy hy' :=
    (dist2 ind (S.matCondGt2 hγ hE a).1 (S.matCondGt2 hγ hE b).1 (S.add7 hγ hE a b ▸ (S.matCondGt2 hγ hE _).1)
      (S.matCondGt2 hγ hE a).2 (S.matCondGt2 hγ hE b).2 hy.2 hy'.2).1
  mean _ a hE := (S.matCondGt2 hγ hE a).1.eNNRealLeBall
  tail _ a A hE := by
    obtain ⟨int, bound⟩ := (S.spanGeDigits hγ hE a).spanGtIndicator 2
    refine (Ultralimits.CombToNNRealThry.distLeInt _ A int).trans (bound.trans_eq ?_)
    norm_num [Nat.doubleFactorial]
/-- 归纳得∃a,x=S.gramEqDet γ n E a -/
theorem xE46 (hγ:WinWt p γ) (hE:LocU fun ω α => E α ω) {x:W.M.F}
    (hx:Cone {y | ∃ α j, j ≤ n ∧ y = S.G γ n j (E α)} x): ∃ a, x = S.gramEqDet γ n E a := by
  have zero:0 = S.gramEqDet γ n E 0 := (spanEqZero3 fun α _ => S.valEqZero95 γ (E α)).symm
  induction hx with
  | gen h =>
    obtain ⟨α, _ | j, hj, rfl⟩ := h
    · exact ⟨0, (S.valEqZero21 hγ ((iffIndep.1 hE).1 α)).trans zero⟩
    · exact ⟨_, (S.finsupp3 hγ hE α ⟨j, hj⟩).symm⟩
  | zero => exact ⟨0, zero⟩
  | box _ _ ih ih' =>
    obtain ⟨a, rfl⟩ := ih
    obtain ⟨b, rfl⟩ := ih'
    exact ⟨a+b, (S.add7 hγ hE a b).symm⟩
  | smul c _ ih =>
    obtain ⟨a, rfl⟩ := ih
    exact ⟨c • a, (S.spanEq γ E c a).symm⟩
omit [Fintype σ] in
/-- 分类时用n*κ控制cardEqT -/
private theorem mulBd152 {κ:ℝ} (hκ:0 ≤ κ) (x y:σ × Fin n):Ultralimits.cardEqT σ n κ x y ≤ n*κ := by
  rw [Ultralimits.cardEqT]
  split_ifs
  · have:min (x.2:ℕ) y.2+1 ≤ n := (min_le_left _ _).trans_lt x.2.2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hκ
  · positivity
/-- 逐项相加控制距离 -/
theorem distLeSum (hγ:WinWt p γ) (hγ':WinWt p γ') (hE:LocU fun ω α => E α ω) (a:σ × Fin n → ℝ≥0) :
    dist (S.gramEqDet γ n E a) (S.gramEqDet γ' n E a)^2 ≤ n*(∑ q, (a q:ℝ))^2*hasGtSum p γ γ' := by
  have nonneg:0 ≤ hasGtSum p γ γ' := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have gram: ∀ x y, Ultralimits.cardEqT σ n (hasGtSum p γ γ') x y =
      Ultralimits.cardEqT σ n (wtInner p γ γ) x y+Ultralimits.cardEqT σ n (wtInner p γ' γ') x y-2*Ultralimits.cardEqT σ n (wtInner p γ γ') x y := fun x y => by
    simp only [Ultralimits.cardEqT, mesPr3 hγ.1 hγ'.1]
    split_ifs <;> ring
  calc dist (S.gramEqDet γ n E a) (S.gramEqDet γ' n E a)^2
      = ∑ x, ∑ y, (a x:ℝ)*Ultralimits.cardEqT σ n (hasGtSum p γ γ') x y*a y := by
        rw [intIoi, ← matEqPow, ← matEqPow, S.matE95 hγ hγ hE, S.matE95 hγ' hγ' hE, S.matE95 hγ hγ' hE]
        simp only [gram, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ ≤ ∑ x, ∑ y, (a x:ℝ)*(n*hasGtSum p γ γ')*a y := by
        gcongr with x _ y _
        exact mulBd152 nonneg x y
    _ = n*(∑ q, (a q:ℝ))^2*hasGtSum p γ γ' := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        ring
/-- 对s归纳，将𝒥.comb化为数乘 -/
private theorem combEqSpan {η:ℝ} {Λ:Finset ℝ} (hΛ: ∀ l ∈ Λ, window η l ⊆ windowRange p) (𝒥:ExpSr W n η Λ)
    (h: ∀ (l:Λ) (j:Fin n) E, LocU E → 𝒥.comb (fun _:Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (winInd η l) n (j+1) E)
    (hE:LocU fun ω α => E α ω) (w:σ × Λ × Fin n → ℝ≥0) :
    𝒥.comb E w = boxSum Finset.univ fun q => w q • S.G (winInd η q.2.1) n (q.2.2+1) (E q.1) := by
  classical
  obtain ⟨ℒ, flat, mem, -⟩ := S.matEqZero5 hE
  have single: ∀ (q:σ × Λ × Fin n) (t:ℝ≥0),
      𝒥.comb E (Pi.single q t) = t • S.G (winInd η q.2.1) n (q.2.2+1) (E q.1) := fun ⟨α, l, j⟩ t => by
    rw [← h l j _ ((iffIndep.1 hE).1 α), show Pi.single (α, l, j) t = t • (Pi.single (α, l, j) 1:_ → ℝ≥0) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], 𝒥.spanEq E t _ hE,
      𝒥.sub E ⟨fun _:Unit => α, fun _ _ _ => rfl⟩ _ hE fun q hq => Pi.single_eq_of_ne
        (fun e => hq ⟨(), (congrArg Prod.fst e).symm⟩) _]
    congr 2
    funext q
    change (Pi.single (α, l, j) 1:σ × Λ × Fin n → ℝ≥0) (α, q.2) = _
    simp [Pi.single_apply]
  have part: ∀ s:Finset (σ × Λ × Fin n), 𝒥.comb E (∑ q ∈ s, Pi.single q (w q)) =
      boxSum s fun q => w q • S.G (winInd η q.2.1) n (q.2.2+1) (E q.1) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using 𝒥.spanEq E 0 0 hE
    | insert q s hq ih =>
      rw [Finset.sum_insert hq, 𝒥.add7 E _ _ hE, ih, single, span4 flat hq fun q _ =>
        mem q.1 _ (S.wittMemAdd (filterBase (hΛ _ q.2.1.2)) _ _ _)]
  rw [← part, Finset.univ_sum_single]
/-- 核对limNe与S.gramEqDet相等 -/
theorem toNNRealId5 {η:ℝ} {Λ:Finset ℝ} (hΛ: ∀ l ∈ Λ, window η l ⊆ windowRange p) (𝒥:ExpSr W n η Λ)
    (h: ∀ (l:Λ) (j:Fin n) E, LocU E → 𝒥.comb (fun _:Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (winInd η l) n (j+1) E)
    (hE:LocU fun ω α => E α ω) (a:σ × Fin n → ℝ≥0) :
    Ultralimits.limNe 𝒥 E a = S.gramEqDet (∑ l ∈ Λ, (lo η l).toNNReal • winInd η l) n E a := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.matEqZero5 hE
  have valE2 := (iffIndep.1 hE).1
  have pf: ∀ l:Λ, WinWt p (winInd η l) := fun l => filterBase (hΛ l l.2)
  have term: ∀ α (l:Λ) (j:Fin n) (t:ℝ≥0), t • S.G (winInd η l) n (j+1) (E α) ∈ ℒ := fun α l j t =>
    mem α _ (S.wittMemAdd (pf l) t j _)
  rw [Ultralimits.limNe, S.combEqSpan hΛ 𝒥 h hE, flat.span15 fun q:σ × Λ × Fin n => term q.1 q.2.1 q.2.2 _, gramEqDet]
  refine spanE fun α _ => ?_
  rw [flat.span15 fun q:Λ × Fin n => term α q.1 q.2 _, flat.span33 fun l _ j _ => term α l j _]
  refine spanE fun j _ => ?_
  rw [← Finset.sum_coe_sort Λ, S.sumEqSpan (fun (l:Λ) _ => (pf l).smul _) j.2 (valE2 α), span3]
  exact spanE fun l _ => by rw [S.pow10 (pf l) _ j.2 (valE2 α), mul_smul]
end PrSys
end APF.PPM
end
end

/- P.M37994 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA ResGeo
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {D:DigMod W} [W.IsDense] (S:PrSys D) {γ:ℝ → ℝ≥0}
  {n i j j':ℕ}
namespace PrSys
/-- 用sh推出IsDnsHj.LeShift -/
private theorem smZMod85 (hγ:WinWt p γ) (hj:j ≤ n) (hj':j' ≤ n) (h:j ≤ j'+i) :
    IsDnsHj.LeShift ((p:ZMod (p^n))^i) (S.G γ n j) (S.G γ n j') := by
  induction i generalizing j' with
  | zero => exact S.sh γ n j j' 0 hγ hj hj' h
  | succ i ih =>
    rw [pow_succ]
    rcases le_or_gt j (j'+i) with le | lt
    · exact (ih hj' le).mul p
    · have mid:j'+1 ≤ n := by omega
      have step:IsDnsHj.LeShift ((p:ZMod (p^n))^1) (S.G γ n (j'+1)) (S.G γ n j') :=
        S.sh γ n (j'+1) j' 1 hγ mid hj' le_rfl
      rw [pow_one] at step
      exact TripleA.smAux185 (S.eqvReflMat hγ hj) (S.eqvReflMat hγ mid) (S.eqvReflMat hγ hj').eqv (ih mid (by omega)) step
/-- 验证滤过系的IsDnsHj.LeShift -/
theorem smZMod25 (hγ:WinWt p γ) (hj:j ≤ n) (hj':j' ≤ n) (h:j ≤ j'+i) (χ:ZMod (p^n)) :
    IsDnsHj.LeShift ((p:ZMod (p^n))^i*χ) (S.G γ n j) (S.G γ n j') := (S.smZMod85 hγ hj hj' h).mul χ
/-- 将stabProj值化为S.G γ n j E -/
theorem poly13 (hγ:WinWt p γ) (hj:j+1 ≤ n) {E:MSS → ZMod (p^n)} (hE:LocU E) :
    stabProj (lowDigits p j ∘ E) (S.G γ n (j+1) E) = S.G γ n j E := by
  have hMulLeAdd:j ≤ n := j.le_succ.trans hj
  have hL:LocU (lowDigits p (j+1) ∘ E) := hE.comp (polyMod hj)
  have low:lowDigits p j ∘ lowDigits p (j+1) ∘ E = lowDigits p j ∘ E := funext fun ω => poly5 j.le_succ hj _
  have upper := TripleA.polyIdBd2 (D := D) (fun _ => hγ.1) hL ((S.ctrEqv γ (j+1) hγ).eqv.evalEqU hL) (S.isAsymptoticFil γ _ _ hγ hL)
  rw [low, ← (S.isAsymptoticFil γ j _ hγ (hE.comp (polyMod hMulLeAdd))).castGtNeSec.2.1] at upper
  have lower := (projE (smMatCl _).1 (smMatCl _).2 (S.G γ n (j+1) E)).2.2.1 _ (S.smMatPoly hγ hMulLeAdd hE)
  have sq := S.gram γ γ n _ _ E hγ hγ hMulLeAdd hMulLeAdd hE
  rw [min_self, matEqPow] at sq
  rw [S.gram γ γ n _ _ E hγ hγ hj hMulLeAdd hE, min_eq_right j.le_succ, ← sq] at lower
  exact IsDnsEqv2.xEqY upper lower
end PrSys
end APF.PPM
end
end

/- P.M15305 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.InsertMinSelf
open RMA ResGeo
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {D:DigMod W} {γ γ':ℝ → ℝ≥0}
/-- 选取lam使γ μ≤lam -/
theorem ptsLeEval (h:WinWt p γ): ∃ lam:ℝ≥0, ∀ μ, γ μ ≤ lam := by
  obtain ⟨lam, hlam⟩ := h.1.computableGtFac
  refine ⟨lam, fun μ => ?_⟩
  by_cases hμ:μ ∈ windowRange p
  · have pos:(0:ℝ) ≤ p := Nat.cast_nonneg p
    exact hlam μ ⟨by linarith [hμ.1], by linarith [hμ.2, hμ.1]⟩
  · exact (h.2 μ hμ).trans_le zero_le
/-- 归纳证求和保持IndepDist -/
theorem sumGt20 {Γ Δ σ:Type} [Fintype Γ] [AddCommGroup Γ] {x:(MSS → Γ) → W.M.F} {Z:MSS → Δ} {y:W.M.F}
    {s:Finset σ} {f:σ → Δ → Γ} (h: ∀ l ∈ s, IndepDist 0 x Z (f l) y) :
    IndepDist 0 x Z (fun z => ∑ l ∈ s, f l z) y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun E _ _ => by simp
  | insert a s ha ih =>
    intro E hE ind
    obtain ⟨hEImpl, algebraicIndependentNeZero⟩ := DependsA.shift hE ind fun z => ∑ l ∈ s, f l z
    have first := dist_le_zero.1 (ih (fun l hl => h l (Finset.mem_insert_of_mem hl)) E hE ind)
    have second := dist_le_zero.1 (h a (Finset.mem_insert_self a s) _ hEImpl algebraicIndependentNeZero)
    simp only [Finset.sum_insert ha, add_comm (f a _), ← add_assoc]
    rw [second, first, dist_self]
variable (S:PrSys D) [W.IsDense] {n i:ℕ} {σ:Type} [Fintype σ] [DecidableEq σ] {Z:σ → MSS → ZMod (p^n)}
  {j j':σ → ℕ}
omit [W.IsDense] in
/-- 构造Cone所需见证 -/
theorem cone11 (hγ:WinWt p γ) (hi:i ≤ n) (E:MSS → ZMod (p^n)):Cone (S.rangeEqTop n E) (S.G γ n i E) :=
  .gen (.inl ⟨γ, i, hγ, hi, rfl⟩)
omit [W.IsDense] in
/-- 按定义验证Cone -/
theorem cone25 (E:MSS → ZMod (p^n)):Cone (S.rangeEqTop n E) (entF W E) := .gen (.inr (.inr rfl))
variable (hZImpl:LocU fun ω l => Z l ω)
include hZImpl
/-- 逐项，把配对展开为求和 -/
theorem mat448 {x y:σ → W.M.F} (hx: ∀ l, Cone (S.rangeEqTop n (Z l)) (x l)) (hy: ∀ l, Cone (S.rangeEqTop n (Z l)) (y l)) :
    cPair (boxSum Finset.univ x) (boxSum Finset.univ y) = ∑ l, cPair (x l) (y l) := by
  obtain ⟨ℒ, flat, mem, -, suppE⟩ := S.matEqZero5 hZImpl
  rw [flat.matE76 (fun l _ => mem l _ (hx l)) fun l _ => mem l _ (hy l)]
  exact Finset.sum_congr rfl fun l _ =>
    Finset.sum_eq_single l (fun k _ e => suppE l k _ _ e.symm (hx l) (hy k)) (by simp)
/-- 逐项，把配对展开为求和 -/
theorem matEqMin8 (hγ:WinWt p γ) (hγ':WinWt p γ') (hj: ∀ l, j l ≤ n) (hj': ∀ l, j' l ≤ n) :
    cPair (boxSum Finset.univ fun l => S.G γ n (j l) (Z l)) (boxSum Finset.univ fun l => S.G γ' n (j' l) (Z l)) =
      wtInner p γ γ' * ∑ l, ((min (j l) (j' l):ℕ):ℝ) := by
  rw [mat448 S hZImpl (fun l => cone11 S hγ (hj l) _) fun l => cone11 S hγ' (hj' l) _, mul_comm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => S.gram _ _ _ _ _ _ hγ hγ' (hj l) (hj' l) ((iffIndep.1 hZImpl).1 l)
/-- 逐项，把配对展开为求和 -/
theorem matEqSum7 (hγ:WinWt p γ) (hj: ∀ l, j l ≤ n) :
    cPair (entF W fun ω l => Z l ω) (boxSum Finset.univ fun l => S.G γ n (j l) (Z l)) = wtMass p γ * ∑ l, (j l:ℝ) := by
  rw [span18 hZImpl Finset.univ fun _ _ => by simp [funext_iff],
    mat448 S hZImpl (fun l => cone25 S _) fun l => cone11 S hγ (hj l) _, mul_comm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => S.matEqMul2 hγ (hj l) ((iffIndep.1 hZImpl).1 l)
/-- 构造IsPolar所需见证 -/
theorem spanGtMat (hγ:WinWt p γ) (hj: ∀ l, j l ≤ n):IsPolar (boxSum Finset.univ fun l => S.G γ n (j l) (Z l)) ∧
    StabFix (fun ω l => Z l ω) (boxSum Finset.univ fun l => S.G γ n (j l) (Z l)) :=
  let ⟨_, flat, mem, hN, _⟩ := S.matEqZero5 hZImpl
  hN _ (flat.spanMemL fun l _ => mem l _ (cone11 S hγ (hj l) _))
/-- 改写核对boxSum的等式 -/
theorem span60 (hγ:WinWt p γ) (hj: ∀ l, j l ≤ n) {τ:Type} [Fintype τ] (e:τ ↪ σ)
    (h0: ∀ l ∉ Set.range e, j l = 0):(boxSum Finset.univ fun l => S.G γ n (j l) (Z l)) =
      boxSum Finset.univ fun k => S.G γ n (j (e k)) (Z (e k)) :=
  let ⟨_, flat, mem, _⟩ := S.matEqZero5 hZImpl
  flat.spanE19 e (fun l => mem l _ (cone11 S hγ (hj l) _)) fun l hl => by
    rw [h0 l hl, S.valEqZero21 hγ ((iffIndep.1 hZImpl).1 l)]
/-- 用smZMod25推出IndepDist -/
theorem spanGt7 (hγ:WinWt p γ) (hj: ∀ l, j l ≤ n) (hi:i ≤ n) (l:σ) {c:ZMod (p^n)}
    (hc:(p:ZMod (p^n))^(i-j l) ∣ c):IndepDist 0 (S.G γ n i) (fun ω l => Z l ω) (fun z => c*z l)
      (boxSum Finset.univ fun k => S.G γ n (j k) (Z k)) := by
  obtain ⟨ℒ, flat, mem, hN, -⟩ := S.matEqZero5 hZImpl
  have mem': ∀ k, S.G γ n (j k) (Z k) ∈ ℒ := fun k => mem k _ (cone11 S hγ (hj k) _)
  obtain ⟨χ, rfl⟩ := hc
  rw [← Finset.insert_erase (Finset.mem_univ l), span4 flat (Finset.notMem_erase l _) fun k _ => mem' k]
  refine IndepDist.box (S.eqvReflMat hγ hi) (hN _ (mem' l)).2 (hN _ (flat.spanMemL fun k _ => mem' k)).2
    fun E hE ind => dist_le_zero.2 ?_
  exact S.smZMod25 hγ hi (hj l) (by omega) χ E (Z l) (indepIff.2 ⟨hE, (iffIndep.1 hZImpl).1 l,
    ind.mono (DependsA.smInjSm E) fun _ _ e => congrFun e l⟩)
/-- 用和式控制乘i的积 -/
theorem mulLeMat4 (hγ:WinWt p γ) (hj: ∀ l, j l ≤ n) (hi:i ≤ n) {c:σ → ZMod (p^n)}
    (hc: ∀ l, (p:ZMod (p^n))^(i-j l) ∣ c l) (hA:LocU fun ω => ∑ l, c l*Z l ω) :
    i*wtInner p γ γ ≤ cPair (S.G γ n i fun ω => ∑ l, c l*Z l ω) (boxSum Finset.univ fun l => S.G γ n (j l) (Z l)) := by
  obtain ⟨lam, hlam⟩ := ptsLeEval hγ
  have key := powLeMat (S.eqvReflMat hγ hi) (S.lamGt2 hγ hlam hi) hZImpl.1 (f := fun z => ∑ l, c l*z l) hA
    (spanGtMat S hZImpl hγ hj).2 (sumGt20 fun l _ => spanGt7 S hZImpl hγ hj hi l (hc l))
  have norm := S.gram _ _ _ _ _ _ hγ hγ hi hi hA
  rw [min_self, matEqPow] at norm
  rw [zero_mul, sub_zero] at key
  exact norm.ge.trans key
end APF.PPM.InsertMinSelf
end
end

/- P.M33825 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA ResGeo
variable {p m:ℕ} [Fact p.Prime] {W:ResGG p} {D:DigMod W}
namespace PrSys
variable (S:PrSys D) (γ:ℝ → ℝ≥0) (ι:ℕ ↪ ℕ)
/-- 由boxSum构造fderivEqZero2 -/
def fderivEqZero2 (g:stabPow p m) {d:ℕ} (j:Fin d → ℕ):W.M.F :=
  boxSum Finset.univ fun l:Fin d => S.G γ (m+1) (j l) (isHomE ι (ResGeo.column g l))
open Classical in
/-- 按条件分段定义wittVec4 -/
def wittVec4 (N:sr5 p m):W.M.F :=
  if h: ∃ q:stabPow p m × Σ d, Fin d → ℕ, (∀ l, q.2.2 l ≤ m+1) ∧ N = wittVec3 q.1 q.2.2 then
    S.fderivEqZero2 γ ι h.choose.1 h.choose.2.2 else 0
variable {γ} {ι} [W.IsDense] (hγ:WinWt p γ) {g:stabPow p m} {d:ℕ} {j:Fin d → ℕ} {N N':sr5 p m}
include hγ
/-- 分类核对S.fderivEqZero2的等式 -/
private theorem spanEmbLt (hj: ∀ l, j l ≤ m+1) {d':ℕ} (h:d ≤ d') :
    S.fderivEqZero2 γ ι g j = S.fderivEqZero2 γ ι g fun l:Fin d' => if hl:(l:ℕ) < d then j ⟨l, hl⟩ else 0 := by
  refine Eq.symm ((InsertMinSelf.span60 S (matModGt g d') hγ (fun l => ?_) (Fin.castLEEmb h) fun l hl => ?_).trans
    (spanE fun l _ => by simp))
  · split_ifs
    exacts [hj _, Nat.zero_le _]
  · exact dite_eq_right fun lt => hl ⟨⟨l, lt⟩, rfl⟩
/-- 分类时用cPair控制乘i的积 -/
theorem mulLeMat13 (hj: ∀ l, j l ≤ m+1) {a:VecPow p m} (ha:SgRk a) {i:ℕ} (hi:i ≤ m+1)
    (h:isHomMap a i ≤ wittVec3 g j):i*wtInner p γ γ ≤ cPair (S.G γ (m+1) i (isHomE ι a)) (S.fderivEqZero2 γ ι g j) := by
  obtain ⟨d₀, hd₀⟩ := lowIff.1 (Submodule.fg_span_singleton (g.1.symm a))
  have low:g.1.symm a ∈ low p m (max d d₀) := InsertMinSelf.valEqZero244.2 fun l hl =>
    InsertMinSelf.valEqZero244.1 (hd₀ (Submodule.mem_span_singleton_self _)) l ((le_max_right d d₀).trans hl)
  rw [transLeLt (le_max_left d d₀)] at h
  rw [S.spanEmbLt hγ hj (le_max_left d d₀)]
  have hj': ∀ l:Fin (max d d₀), (if hl:(l:ℕ) < d then j ⟨l, hl⟩ else 0) ≤ m+1 := fun l => by
    split_ifs
    exacts [hj _, Nat.zero_le _]
  have valE2 := lowDepends (ι := ι) ha
  rw [InsertMinSelf.rk11 low] at valE2 ⊢
  exact InsertMinSelf.mulLeMat4 S (matModGt g _) hγ hj' hi ((zModDvd hj' hi).1 h).1 valE2
/-- 把幂化为积 -/
theorem powEqVec2 (hj: ∀ l, j l ≤ m+1):radius (S.fderivEqZero2 γ ι g j)^2 = wtInner p γ γ*logbSg (wittVec3 g j) ⊥ := by
  rw [← matEqPow, botEqSum hj, fderivEqZero2, InsertMinSelf.matEqMin8 S (matModGt g d) hγ hγ hj hj]
  simp only [min_self]
/-- 用cPair控制积 -/
private theorem wittLeMat {g':stabPow p m} {d':ℕ} {j':Fin d' → ℕ} (hj: ∀ l, j l ≤ m+1)
    (hj': ∀ l, j' l ≤ m+1) (le:wittVec3 g j ≤ wittVec3 g' j') :
    wtInner p γ γ*logbSg (wittVec3 g j) ⊥ ≤ cPair (S.fderivEqZero2 γ ι g j) (S.fderivEqZero2 γ ι g' j') := by
  rw [matE, botEqSum hj, mul_comm, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (matBd2 _ _ _)
  rw [matE]
  exact S.mulLeMat13 hγ hj' (rk4 g l) (hj l) ((le_iSup (fun l:Fin d => isHomMap (ResGeo.column g l) (j l)) l).trans le)
/-- 改写求S.fderivEqZero2的值 -/
private theorem distEqZeroEqZeroIffEq {g':stabPow p m} {d':ℕ} {j':Fin d' → ℕ} (hj: ∀ l, j l ≤ m+1)
    (hj': ∀ l, j' l ≤ m+1) (e:wittVec3 g j = wittVec3 g' j'):S.fderivEqZero2 γ ι g j = S.fderivEqZero2 γ ι g' j' := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [intIoi, S.powEqVec2 hγ hj, S.powEqVec2 hγ hj', ← e]
  linarith [S.wittLeMat (ι := ι) hγ hj hj' e.le]
/-- 按定义求S.wittVec4的值 -/
theorem wittVecE6 (hj: ∀ l, j l ≤ m+1):S.wittVec4 γ ι (wittVec3 g j) = S.fderivEqZero2 γ ι g j := by
  have ex: ∃ q:stabPow p m × Σ d, Fin d → ℕ, (∀ l, q.2.2 l ≤ m+1) ∧ wittVec3 g j = wittVec3 q.1 q.2.2 :=
    ⟨(g, ⟨d, j⟩), hj, rfl⟩
  rw [wittVec4, dite_eq_left ex]
  exact S.distEqZeroEqZeroIffEq hγ ex.choose_spec.1 hj ex.choose_spec.2.symm
/-- 改写证S.wittVec4为零 -/
theorem wittEqZero:S.wittVec4 γ ι (⊥ : sr5 p m) = 0 := by
  rw [show (⊥ : sr5 p m) = wittVec3 1 (Fin.elim0:Fin 0 → ℕ) from (iSup_of_empty _).symm,
    S.wittVecE6 hγ fun l => l.elim0, fderivEqZero2, Finset.univ_eq_empty, spanEqZero]
/-- 按定义，把S.wittVec4化为S.G -/
theorem wittEqAdd {a:VecPow p m} (ha:SgRk a) {i:ℕ} (hi:i ≤ m+1) :
    S.wittVec4 γ ι (isHomMap a i) = S.G γ (m+1) i (isHomE ι a) := by
  obtain ⟨g, rfl⟩ := ha
  have line:isHomMap (ResGeo.column g 0) i = wittVec3 g fun _:Fin 1 => i :=
    (iSup_unique (f := fun l:Fin 1 => isHomMap (ResGeo.column g l) i)).symm
  rw [line, S.wittVecE6 hγ fun _ => hi, fderivEqZero2, Finset.univ_unique, span8]
  rfl
/-- 验证积满足IsPolar -/
theorem matCondEqBot (h:N.FG):IsPolar (S.wittVec4 γ ι N) ∧ StabFix (smZMod58 ι N) (S.wittVec4 γ ι N) ∧
    radius (S.wittVec4 γ ι N)^2 = wtInner p γ γ*logbSg N ⊥ := by
  obtain ⟨g, d, j, hj, rfl⟩ := InsertMinSelf.addEqVec2 h
  rw [S.wittVecE6 hγ hj]
  refine ⟨(InsertMinSelf.spanGtMat S (matModGt g d) hγ hj).1, (smMatCl _).1.spanA fun l _ => ?_, S.powEqVec2 hγ hj⟩
  exact (S.smMatPoly hγ (hj l) (lowDepends (rk4 g l))).mono fun ω ω' e =>
    congrFun ((smGtPoly hj).2 ω ω' e) l
/-- 将数乘写作S.wittVec4值 -/
theorem matEqVec (h:N.FG) (g:stabPow p m):stabRenaming _ ι g • S.wittVec4 γ ι N = S.wittVec4 γ ι (valStrictBd g N) := by
  obtain ⟨g', d, j, hj, rfl⟩ := InsertMinSelf.addEqVec2 h
  rw [mul282, S.wittVecE6 hγ hj, S.wittVecE6 hγ hj, fderivEqZero2, span2]
  refine spanE fun l _ => ?_
  rw [(S.eqvReflMat hγ (hj l)).eqv _ _ (lowDepends (rk4 g' l)), loc17]
  rfl
/-- 用cPair控制积 -/
theorem botLeMat (h:N'.FG) (le:N ≤ N'):wtInner p γ γ*logbSg N ⊥ ≤ cPair (S.wittVec4 γ ι N) (S.wittVec4 γ ι N') := by
  obtain ⟨g, d, j, hj, rfl⟩ := InsertMinSelf.addEqVec2 (leLowIff h le)
  obtain ⟨g', d', j', hj', rfl⟩ := InsertMinSelf.addEqVec2 h
  rw [S.wittVecE6 hγ hj, S.wittVecE6 hγ hj']
  exact S.wittLeMat hγ hj hj' le
/-- 将cPair化为积 -/
theorem matEqBot2 {γ':ℝ → ℝ≥0} (hγ':WinWt p γ') (le:N ≤ low p m d) :
    cPair (S.wittVec4 γ ι N) (S.wittVec4 γ' ι (low p m d)) = wtInner p γ γ'*logbSg N ⊥ := by
  obtain ⟨g, j, hg, hg', hj, rfl⟩ := tendstoBd2 le
  rw [InsertMinSelf.lowEqAdd hg hg', S.wittVecE6 hγ hj, S.wittVecE6 hγ' fun _ => le_rfl, botEqSum hj, fderivEqZero2, fderivEqZero2,
    InsertMinSelf.matEqMin8 S (matModGt g d) hγ hγ' hj fun _ => le_rfl]
  simp only [min_eq_left (hj _)]
/-- 改写证cPair非负 -/
theorem matNonneg23 (h:N.FG) {u:W.M.F} (hu:SmSz u):0 ≤ cPair (S.wittVec4 γ ι N) u := by
  obtain ⟨g, d, j, hj, rfl⟩ := InsertMinSelf.addEqVec2 h
  rw [S.wittVecE6 hγ hj, matE]
  refine le_trans (Finset.sum_nonneg fun l _ => ?_) (matBd2 _ _ _)
  rw [matE]
  exact matNonneg (S.eqvReflMat hγ (hj l)) (S.diffHj hγ hγ le_rfl le_rfl (hj l)) (lowDepends (rk4 g l)) hu
/-- 按定义，将cPair化为积 -/
theorem matEqBot3 (h:N ≤ low p m d) :
    cPair (entF W (smSz (coordIndices (p^(m+1)) ι d))) (S.wittVec4 γ ι N) = wtMass p γ*logbSg N ⊥ := by
  obtain ⟨g, j, hg, hg', hj, rfl⟩ := tendstoBd2 h
  rw [S.wittVecE6 hγ hj, botEqSum hj, leBdEq (InsertMinSelf.smGtRk hg hg').1 (InsertMinSelf.smGtRk hg hg').2, fderivEqZero2,
    InsertMinSelf.matEqSum7 S (matModGt g d) hγ hj]
end PrSys
end APF.PPM
end
end

/- P.M95491 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA ResGeo
variable {p m:ℕ} [Fact p.Prime] {W:ResGG p} {D:DigMod W} [W.IsDense] (S:PrSys D) {γ:ℝ → ℝ≥0}
  {ι:ℕ ↪ ℕ} (hγ:WinWt p γ) {N N':sr5 p m}
/-- 验证滤过系的Indep -/
private theorem indepInr (g:stabPow p m) {d:ℕ} (l:Fin d) :
    Indep (fun ω (k:{k:Fin d // k ≠ l}) => isHomE ι (ResGeo.column g k.1) ω) (isHomE ι (ResGeo.column g l)) :=
  (indepIff.1 (ExpDep.smIndep (matModGt (ι := ι) g d) (Equiv.funSplitAt l _))).2.2.symm
namespace PrSys
include hγ
/-- 构造S.fderivEqZero2所需见证 -/
private theorem span113 {g:stabPow p m} {d:ℕ} {j:Fin d → ℕ} (hj: ∀ k, j k ≤ m+1) (l:Fin d) :
    S.fderivEqZero2 γ ι g j = (APF.RMA.box (boxSum (Finset.univ.erase l) fun k => S.G γ (m+1) (j k) (isHomE ι (ResGeo.column g k))) (S.G γ (m+1) (j l) (isHomE ι (ResGeo.column g l)))) ∧
    IsPolar (boxSum (Finset.univ.erase l) fun k => S.G γ (m+1) (j k) (isHomE ι (ResGeo.column g k))) := by
  obtain ⟨ℒ, flat, sub, top2, -⟩ := S.matEqZero5 (E := fun k:Fin d => isHomE ι (ResGeo.column g k)) (matModGt g d)
  have mem: ∀ k:Fin d, S.G γ (m+1) (j k) (isHomE ι (ResGeo.column g k)) ∈ ℒ := fun k =>
    sub k _ (.gen (.inl ⟨γ, j k, hγ, hj k, rfl⟩))
  refine ⟨?_, (top2 _ (flat.spanMemL fun k _ => mem k)).1⟩
  rw [boxMidEqL, ← span4 flat (Finset.notMem_erase l _) fun k _ => mem k,
    Finset.insert_erase (Finset.mem_univ l), fderivEqZero2]
/-- 用外延性求stabProj的值 -/
private theorem smMod22 {g:stabPow p m} {d:ℕ} {j:Fin d → ℕ} (hj: ∀ k, j k ≤ m+1) {l:Fin d} (hl:j l ≤ m) :
    stabProj (smZMod58 ι (wittVec3 g j)) (S.fderivEqZero2 γ ι g (Function.update j l (j l+1))) = S.fderivEqZero2 γ ι g j := by
  have valE2: ∀ k:Fin d, LocU (isHomE ι (ResGeo.column g k)) := fun k => lowDepends (rk4 g k)
  have hl':j l+1 ≤ m+1 := Nat.succ_le_succ hl
  have hj': ∀ k, Function.update j l (j l+1) k ≤ m+1 := Function.forall_update_iff j (fun _ i => i ≤ m+1) |>.2
    ⟨hl', fun k _ => hj k⟩
  obtain ⟨split, top2⟩ := S.span113 (ι := ι) (g := g) hγ hj l
  let Z₁:MSS → ∀ k:{k:Fin d // k ≠ l}, ZMod (p^j k.1) := fun ω k => lowDigits p (j k.1) (isHomE ι (ResGeo.column g k.1) ω)
  obtain ⟨fn, submoduleIntermediateField⟩ := smGtPoly (ι := ι) (g := g) hj
  have toPair:DetBy (smZMod58 ι (wittVec3 g j)) (pairV Z₁ (lowDigits p (j l) ∘ isHomE ι (ResGeo.column g l))) := fun ω ω' e =>
    fn ω ω' (funext fun k => (eq_or_ne k l).elim (fun h => h ▸ congrArg Prod.snd e)
      fun h => congrFun (congrArg Prod.fst e) ⟨k, h⟩)
  have bombieriLangHeightsAbcStatement:DetBy (pairV Z₁ (lowDigits p (j l) ∘ isHomE ι (ResGeo.column g l))) (smZMod58 ι (wittVec3 g j)) := fun ω ω' e =>
    Prod.ext (funext fun k => congrFun (submoduleIntermediateField ω ω' e) k.1) (congrFun (submoduleIntermediateField ω ω' e) l)
  have ind:Indep Z₁ (isHomE ι (ResGeo.column g l)) :=
    (indepInr g l).mono (fun _ _ e => funext fun k => congrArg (lowDigits p (j k.1)) (congrFun e k)) fun _ _ e => e
  have fix:StabFix Z₁ (boxSum (Finset.univ.erase l) fun k => S.G γ (m+1) (j k) (isHomE ι (ResGeo.column g k))) :=
    (smMatCl Z₁).1.spanA fun k hk => (S.smMatPoly hγ (hj k) (valE2 k)).mono
      fun _ _ e => congrFun e ⟨k, Finset.ne_of_mem_erase hk⟩
  rw [(S.span113 hγ hj' l).1, Function.update_self,
    spanE fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)], projMonoEq toPair bombieriLangHeightsAbcStatement,
    distUEq (Z := lowDigits p (j l) ∘ isHomE ι (ResGeo.column g l)) ind (fun _ _ e => congrArg (lowDigits p (j l)) e) top2 fix
      ((S.eqvReflMat hγ hl').eqv.evalEqU (valE2 l)),
    S.poly13 hγ hl' (valE2 l), split]
/-- 比较cPair第1参数的影响 -/
private theorem matBd167 (h:N'.FG) (le:N ≤ N') {u:W.M.F} (hu:StabFix (smZMod58 ι N) u) :
    cPair (S.wittVec4 γ ι N') u ≤ cPair (S.wittVec4 γ ι N) u := by
  refine chainClear h le (P := fun B => cPair (S.wittVec4 γ ι B) u ≤ cPair (S.wittVec4 γ ι N) u) le_rfl
    fun g d j l hj hl hN ih => le_trans ?_ ih
  have hj': ∀ k, Function.update j l (j l+1) k ≤ m+1 := Function.forall_update_iff j (fun _ i => i ≤ m+1) |>.2
    ⟨Nat.succ_le_succ hl, fun k _ => hj k⟩
  rw [S.wittVecE6 hγ hj, S.wittVecE6 hγ hj', ← S.smMod22 hγ hj hl]
  exact (projE (smMatCl _).1 (smMatCl _).2 _).2.2.1 u (hu.mono (smZMod76 hN))
/-- 双向比较，将cPair化为积 -/
private theorem matEqPr4 (h:N'.FG) (le:N ≤ N') :
    cPair (S.wittVec4 γ ι N) (S.wittVec4 γ ι N') = wtInner p γ γ*logbSg N ⊥ := by
  obtain ⟨-, fix, norm⟩ := S.matCondEqBot (ι := ι) hγ (leLowIff h le)
  refine le_antisymm ?_ (S.botLeMat hγ h le)
  rw [matE, ← norm, ← matEqPow]
  exact S.matBd167 hγ h le fix
/-- 把stabProj化为S.wittVec4 -/
theorem smEqVec (h:N'.FG) (le:N ≤ N'):stabProj (smZMod58 ι N) (S.wittVec4 γ ι N') = S.wittVec4 γ ι N := by
  obtain ⟨-, fix, norm⟩ := S.matCondEqBot (ι := ι) hγ (leLowIff h le)
  obtain ⟨mem, self, -, -, opTgt⟩ := projE (smMatCl (smZMod58 ι N)).1 (smMatCl _).2 (S.wittVec4 γ ι N')
  have close := opTgt _ fix
  have up := S.matBd167 hγ h le mem
  have dist_eq := intIoi (S.wittVec4 γ ι N) (stabProj (smZMod58 ι N) (S.wittVec4 γ ι N'))
  rw [matE, S.matEqPr4 hγ h le, ← norm] at close
  rw [self] at up
  refine (eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  rw [stabProj] at dist_eq ⊢
  linarith
/-- 用积控制cPair -/
private theorem matLePr (h:N.FG) (h':N'.FG) :
    cPair (S.wittVec4 γ ι N) (S.wittVec4 γ ι N') ≤ wtInner p γ γ*logbSg (N ⊓ N') ⊥ := by
  have pr:stabProj (smZMod58 ι N) (S.wittVec4 γ ι N') = S.wittVec4 γ ι (N ⊓ N') := by
    rw [mvPNeEval (smZMod82 h h') (smZMod76 inf_le_left) (S.matCondEqBot hγ h').2.1, S.smEqVec hγ h' inf_le_right]
  rw [← S.matEqPr4 (ι := ι) hγ h inf_le_left, ← pr, matE]
  exact (projE (smMatCl _).1 (smMatCl _).2 _).2.2.1 _ (S.matCondEqBot hγ h).2.1
/-- 验证积满足cPair -/
private theorem matEqPr3 (h:N.FG) (h':N'.FG) :
    cPair (S.wittVec4 γ ι N) (S.wittVec4 γ ι N') = wtInner p γ γ*logbSg (N ⊓ N') ⊥ ∧
    (APF.RMA.box (S.wittVec4 γ ι N) (S.wittVec4 γ ι N')) = (APF.RMA.box (S.wittVec4 γ ι (N ⊔ N')) (S.wittVec4 γ ι (N ⊓ N'))) := by
  have hs:(N ⊔ N').FG := h.sup h'
  have len := congrArg (wtInner p γ γ * ·) (bot10 h h')
  have left := powEqMat (S.wittVec4 γ ι N) (S.wittVec4 γ ι N')
  have right := powEqMat (S.wittVec4 γ ι (N ⊔ N')) (S.wittVec4 γ ι (N ⊓ N'))
  rw [(S.matCondEqBot hγ h).2.2, (S.matCondEqBot hγ h').2.2] at left
  rw [(S.matCondEqBot hγ hs).2.2, (S.matCondEqBot hγ (leLowIff h inf_le_left)).2.2, matE,
    S.matEqPr4 hγ hs inf_le_sup] at right
  have prod := matBd (APF.RMA.box (S.wittVec4 γ ι (N ⊔ N')) (S.wittVec4 γ ι (N ⊓ N'))) (S.wittVec4 γ ι N) (S.wittVec4 γ ι N')
  have hMatBd4 := matBd (S.wittVec4 γ ι N) (S.wittVec4 γ ι (N ⊔ N')) (S.wittVec4 γ ι (N ⊓ N'))
  have hMatBd6 := matBd (S.wittVec4 γ ι N') (S.wittVec4 γ ι (N ⊔ N')) (S.wittVec4 γ ι (N ⊓ N'))
  rw [S.matEqPr4 hγ hs le_sup_left, matE, S.matEqPr4 hγ h inf_le_left, matE] at hMatBd4
  rw [S.matEqPr4 hγ hs le_sup_right, matE, S.matEqPr4 hγ h' inf_le_right, matE] at hMatBd6
  have le := S.matLePr (ι := ι) hγ h h'
  have dist_eq := intIoi (APF.RMA.box (S.wittVec4 γ ι (N ⊔ N')) (S.wittVec4 γ ι (N ⊓ N'))) (APF.RMA.box (S.wittVec4 γ ι N) (S.wittVec4 γ ι N'))
  have nonneg := sq_nonneg (dist (APF.RMA.box (S.wittVec4 γ ι (N ⊔ N')) (S.wittVec4 γ ι (N ⊓ N'))) (APF.RMA.box (S.wittVec4 γ ι N) (S.wittVec4 γ ι N')))
  simp only [mul_add] at len
  exact ⟨by linarith,
    (eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) nonneg))).symm⟩
/-- 以交的值计算配对 -/
theorem matEqPr2 (h:N.FG) (h':N'.FG):cPair (S.wittVec4 γ ι N) (S.wittVec4 γ ι N') = wtInner p γ γ*logbSg (N ⊓ N') ⊥ :=
  (S.matEqPr3 hγ h h').1
/-- 用交与并展开box -/
theorem wittVec15 (h:N.FG) (h':N'.FG) :
    (APF.RMA.box (S.wittVec4 γ ι N) (S.wittVec4 γ ι N')) = (APF.RMA.box (S.wittVec4 γ ι (N ⊔ N')) (S.wittVec4 γ ι (N ⊓ N'))) :=
  (S.matEqPr3 hγ h h').2
end PrSys
end APF.PPM
end
end

/- P.M95453 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.IioEqUniv
open RMA ResGeo SuppIsDns
variable {p m:ℕ} [Fact p.Prime] {W:ResGG p} {D:DigMod W} {γ:ℝ → ℝ≥0} {lam:ℝ≥0} {ι:ℕ ↪ ℕ} {d:ℕ}
  {N C C':sr5 p m}
omit [Fact (Nat.Prime p)] in
/-- 用外延性，将low化为和 -/
theorem lowEqAdd (d:ℕ):low p m d = wittVec3 (1:stabPow p m) fun _:Fin d => m+1 := by
  ext a
  rw [valEqZero195 fun _ => le_rfl, low, Finsupp.mem_supported']
  simp only [Nat.sub_self, pow_zero, one_dvd, implies_true, true_and, Set.mem_Iio, not_lt]
  rfl
omit [Fact (Nat.Prime p)] in
/-- 比较low在d和d'处 -/
theorem lowBd3 {d d':ℕ} (h:d ≤ d'):low p m d ≤ low p m d' :=
  Finsupp.supported_mono (Set.Iio_subset_Iio h)
omit [Fact (Nat.Prime p)] in
/-- 按定义证明disjointLow -/
theorem disjointLow (d:ℕ):Disjoint (low p m d) (.span _ {bVec d}) :=
  (isComplLow d).disjoint.mono_right (Submodule.span_mono (by rintro _ rfl; exact ⟨d, Set.self_mem_Ici, rfl⟩))
omit [Fact (Nat.Prime p)] in
/-- 用交与并展开C -/
theorem lowEqSpan (h:bVec d ∈ C):C ⊓ low p m (d+1) = .span _ {bVec d} ⊔ C ⊓ low p m d := by
  have e:low p m (d+1) = .span _ {bVec d} ⊔ low p m d := by
    rw [low, low, show Set.Iio (d+1) = {d} ∪ Set.Iio d by ext; simp, Finsupp.supported_union,
      Finsupp.supported_eq_span_single _ {d}, Set.image_singleton]
  rw [e, inf_comm, sup_inf_assoc_of_le _ ((Submodule.span_singleton_le_iff_mem _ _).2 h), inf_comm]
omit [Fact (Nat.Prime p)] in
/-- 用交与并展开交 -/
theorem low10 (h: ∀ l, d ≤ l → bVec l ∈ C) (h': ∀ l, d ≤ l → bVec l ∈ C') :
    (C ⊔ C') ⊓ low p m d = C ⊓ low p m d ⊔ C' ⊓ low p m d := by
  have e:C ⊔ C' = (C ⊓ low p m d ⊔ C' ⊓ low p m d) ⊔ signE 1 d := by
    rw [sup_sup_distrib_right, ← cEqLow h, ← cEqLow h']
  rw [e, sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right), (isComplLow d).symm.inf_eq_bot, sup_bot_eq]
/-- 将logbSg化为差 -/
theorem bot24 (h:N.FG) (C:sr5 p m):logbSg N C = logbSg N ⊥ - logbSg (N ⊓ C) ⊥ := by
  rw [nE11 bot_le (inf_le_left:N ⊓ C ≤ N) (.inl h), addInfLeftEq, add_sub_cancel_right]
/-- 将logbSg的顶元值化为logbSg -/
theorem topEqLow (h: ∀ l, d ≤ l → bVec l ∈ C):logbSg ⊤ C = logbSg (low p m d) ⊥ - logbSg (C ⊓ low p m d) ⊥ := by
  have top:low p m d ⊔ C = ⊤ :=
    top_le_iff.1 ((isComplLow d).sup_eq_top.ge.trans (sup_le_sup_left (le_sup_right.trans (cEqLow h).ge) _))
  rw [← top, smSupSgEq, bot24 (lowA d), inf_comm]
/-- 逐点，把和化为积 -/
theorem mesEqLam (hγ:WinWt p γ) (le: ∀ μ, γ μ ≤ lam) :
    wtInner p γ γ+wtInner p γ (lam • indicatorPr p-γ) = lam*wtMass p γ := by
  rw [← mesPrE hγ.1 ((filterPr.smul lam).midFldGt hγ.1.1).1 hγ.1, wtInner, wtMass, ← MeasureTheory.integral_const_mul]
  refine congrArg _ (funext fun μ => ?_)
  by_cases hμ:μ ∈ windowRange p
  · simp [indicatorPr, hμ, add_tsub_cancel_of_le (le μ), mul_comm]
  · simp [hγ.2 μ hμ]
/-- 验证滤过系的LocU -/
theorem smSF (l:ℕ):LocU (isHomE ι (bVec l:VecPow p m)) := rkId8 ι 1 l
/-- 验证滤过系的MutuallyIndep -/
theorem submSubfldGt (s:Finset ℕ):MutuallyIndep fun l:s => isHomE ι (bVec l:VecPow p m) :=
  (iffIndep.1 (RenamingSubset.embSubtyGt ι (1:stabPow p m) s)).2
/-- 由单调性传递StabFix条件 -/
theorem smMatSz2 {l:ℕ} (h:l < d) {y:W.M.F} (hy:StabFix (isHomE ι (bVec l:VecPow p m)) y) :
    StabFix (smSz (coordIndices (p^(m+1)) ι d)) y :=
  hy.mono (smSz2 (dependsIm ι (Finsupp.support_single_subset.trans (by simpa using h))))
/-- 将coordIndices化为并 -/
theorem rangeImE (q d:ℕ):coordIndices q ι (d+1) = coordIndices q ι d ∪ imInj q ι {d} := by
  rw [coordIndices, coordIndices, ← Finset.image_union, Finset.range_add_one, Finset.insert_eq, Finset.union_comm]
/-- 化简证明disjointIm -/
theorem disjointIm (q d:ℕ):Disjoint (coordIndices q ι d) (imInj q ι {d}) := disjointInj (by simp)
omit [Fact (Nat.Prime p)] in
/-- 验证滤过系的Indep -/
theorem indepSF (d:ℕ):Indep (isHomE ι (bVec d:VecPow p m)) (smSz (coordIndices (p^(m+1)) ι d)) :=
  indepA (dependsInj ι (s := {d}) Finsupp.support_single_subset) (dependsSz _)
    (disjointIm _ d).symm
/-- 改写证核对isHomE对entF的影响 -/
theorem smEqSz (d:ℕ):entF W (isHomE ι (bVec d:VecPow p m)) = entF W (smSz (imInj (p^(m+1)) ι {d})) := by
  rw [smEqSpan2, SuppIsDns.span8, isHomE, finsuppEqCoord, ← (coordAuxL (logLeLog p m) _).top, topEqSz2]
variable [W.IsDense]
/-- 把box嵌套改为左结合 -/
theorem elimStepEq {I:Finset MAI} {x y:W.M.F} (hx:RenamingDisjoint I x) (hy:RenamingDisjoint I y) (c:ℝ≥0) :
    (APF.RMA.box x (APF.RMA.box y (c • negFil W I))) = (APF.RMA.box (APF.RMA.box x y) (c • negFil W I)) :=
  (RMA.BindD.elimA (valEqZero12 (spanRangeEqZero I) c) ((smSz6 hx).stepH c) ((smSz6 hy).stepH c)).symm
/-- 构造IsPolar所需见证 -/
theorem matSpan2 {x:ℕ → W.M.F} (hx: ∀ l, IsPolar (x l) ∧ StabFix (isHomE ι (bVec l:VecPow p m)) (x l)) (d:ℕ) :
    IsPolar (boxSum (Finset.range d) x) ∧ StabFix (smSz (coordIndices (p^(m+1)) ι d)) (boxSum (Finset.range d) x) :=
  ⟨(matEqMat2 (Z := fun l => isHomE ι (bVec l:VecPow p m)) (submSubfldGt _) fun l _ => matCondSm (hx l).1 (hx l).2).1,
    (smMatCl _).1.spanA fun l hl => smMatSz2 (Finset.mem_range.1 hl) (hx l).2⟩
variable (S:PrSys D) (hγ:WinWt p γ)
include hγ
/-- 由单调性验证StabFix -/
theorem smMatSz (h:N ≤ low p m d):StabFix (smSz (coordIndices (p^(m+1)) ι d)) (S.wittVec4 γ ι N) :=
  (S.matCondEqBot hγ (leLowIff (lowA d) h)).2.1.mono (smSz2 (dependsMod h))
/-- 验证滤过系的RenamingDisjoint -/
theorem rangeVec (h:N ≤ low p m d):RenamingDisjoint (coordIndices (p^(m+1)) ι d) (S.wittVec4 γ ι N) :=
  (smMatSz S hγ h).renamingZ (dependsSz _)
omit [GsGeo.IsDense W] in
/-- 构造IsPolar所需见证 -/
theorem cone11 {n:ℕ} {E:MSS → ZMod (p^n)} (hE:LocU E):IsPolar (S.G γ n n E) ∧ StabFix E (S.G γ n n E) :=
  ⟨(S.eqvReflMat hγ le_rfl).isCentered E hE, (S.eqvReflMat hγ le_rfl).eqv.evalEqU hE⟩
/-- 构造IsPolar所需见证 -/
theorem coneLam {n:ℕ} {E:MSS → ZMod (p^n)} (hE:LocU E) (lam:ℝ≥0) :
    IsPolar (S.co γ lam n E) ∧ StabFix E (S.co γ lam n E) :=
  ⟨(S.lam15 hγ lam n).isCentered E hE, (S.lam15 hγ lam n).eqv.evalEqU hE⟩
/-- 构造SmTopFix所需见证 -/
theorem lam25 (le: ∀ μ, γ μ ≤ lam) {n:ℕ} {E:MSS → ZMod (p^n)} (hE:LocU E) :
    SmTopFix E (S.G γ n n E) (S.co γ lam n E) :=
  ⟨(cone11 S hγ hE).1, (coneLam S hγ hE lam).1, S.lam10 hγ le hE ▸ (matH hE.1).smul lam, (cone11 S hγ hE).2,
    (coneLam S hγ hE lam).2⟩
/-- 按定义，把S.wittVec4化为boxSum -/
theorem wittEqSpan (d:ℕ):S.wittVec4 γ ι (low p m d) =
    boxSum (Finset.range d) fun l => S.G γ (m+1) (m+1) (isHomE ι (bVec l:VecPow p m)) := by
  have flat:FixH (Finset.range d) fun l => S.G γ (m+1) (m+1) (isHomE ι (bVec l:VecPow p m)) :=
    flatMem (Z := fun l => isHomE ι (bVec l:VecPow p m)) (submSubfldGt _) fun l _ => cone11 S hγ (smSF l)
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ] at flat ⊢
  rw [flat.map, lowEqAdd, S.wittVecE6 hγ fun _ => le_rfl]
  rfl
/-- 把S.wittVec4化为APF.RMA.box -/
theorem wittEqSF (h:N ≤ low p m d) :
    S.wittVec4 γ ι (.span _ {bVec d} ⊔ N) = (APF.RMA.box (S.G γ (m+1) (m+1) (isHomE ι (bVec d:VecPow p m))) (S.wittVec4 γ ι N)) := by
  rw [← S.wittEqAdd hγ (show SgRk (bVec d:VecPow p m) from rk4 1 d) le_rfl, addEqSpan,
    S.wittVec15 hγ (Submodule.fg_span_singleton _) (leLowIff (lowA d) h),
    ((disjointLow d).symm.mono_right h).eq_bot, S.wittEqZero hγ, boxEqTop]
/-- 将APF.RMA.box化为数乘 -/
theorem wittEqLam (le: ∀ μ, γ μ ≤ lam) (d:ℕ) :
    (APF.RMA.box (S.wittVec4 γ ι (low p m d)) (boxSum (Finset.range d) (fun l => S.co γ lam (m+1) (isHomE ι (bVec l:VecPow p m))))) =
      lam • entF W (smSz (coordIndices (p^(m+1)) ι d)) := by
  rw [wittEqSpan S hγ, smEqSpan ι (smEqElim d:stabGL.ActsBelow (1:stabPow p m) d), span3,
    (matEqMat2 (Z := fun l => isHomE ι (bVec l:VecPow p m)) (submSubfldGt _) fun l _ => lam25 S hγ le (smSF l)).2.2]
  exact SuppIsDns.spanE fun l _ => S.lam10 hγ le (smSF l)
/-- 用cPair控制积 -/
theorem mesLeMat (h:N ≤ low p m d):wtInner p γ (lam • indicatorPr p-γ)*logbSg N ⊥ ≤
    cPair (S.wittVec4 γ ι N) (boxSum (Finset.range d) fun l => S.co γ lam (m+1) (isHomE ι (bVec l:VecPow p m))) := by
  have hγ':WinWt p (lam • indicatorPr p-γ) := (filterPr.smul lam).midFldGt hγ.1.1
  have evalMemPow_2: ∀ l, IsPolar (lam • sumSm2 D (m+1) (isHomE ι (bVec l:VecPow p m))) ∧
      StabFix (isHomE ι (bVec l:VecPow p m)) (lam • sumSm2 D (m+1) (isHomE ι (bVec l:VecPow p m))) := fun l =>
    ⟨((PrSys.spanRange18 (D := D) _).isCentered _ (smSF l)).smul lam,
      (smMatCl _).1.smul lam _ ((PrSys.spanRange18 (D := D) _).eqv.evalEqU (smSF l))⟩
  have add11: ∀ E, (APF.RMA.box (S.G (lam • indicatorPr p-γ) (m+1) (m+1) E) (lam • sumSm2 D (m+1) E)) = S.co γ lam (m+1) E :=
    fun E => by rw [S.addFilterEq2]; rfl
  have split := (matEqMat2 (s := Finset.range d) (Z := fun l => isHomE ι (bVec l:VecPow p m)) (submSubfldGt _) fun l _ =>
    ⟨(cone11 S hγ' (smSF l)).1, (evalMemPow_2 l).1, add11 _ ▸ (coneLam S hγ (smSF l) lam).1,
      (cone11 S hγ' (smSF l)).2, (evalMemPow_2 l).2⟩).2.2
  simp only [add11] at split
  rw [← split, ← wittEqSpan S hγ', ← S.matEqBot2 hγ hγ' h]
  exact (le_add_of_nonneg_right
    (S.matNonneg23 hγ (leLowIff (lowA d) h) ⟨_, (matSpan2 evalMemPow_2 d).2⟩)).trans (matBd _ _ _)
end APF.PPM.IioEqUniv
end
end

/- P.M23717 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA ResGeo
variable {p m:ℕ} [Fact p.Prime] {W:ResGG p} {D:DigMod W}
/-- 要求SrLam含pf及le -/
structure SrLam (p:ℕ) [Fact p.Prime] (γ:ℝ → ℝ≥0) (lam:ℝ≥0):Prop where
  pf:WinWt p γ
  le: ∀ μ, γ μ ≤ lam
  pos:0 < wtInner p γ γ
namespace PrSys
variable (S:PrSys D) (γ:ℝ → ℝ≥0) (lam:ℝ≥0) (ι:ℕ ↪ ℕ)
/-- 由APF.RMA.box构造spanRange6 -/
def spanRange6 (m d:ℕ):W.M.F :=
  (APF.RMA.box (boxSum (Finset.range d) (fun l => S.co γ lam (m+1) (isHomE ι (bVec l:VecPow p m)))) (lam • negFil W (coordIndices (p^(m+1)) ι d)))
open Classical in
/-- 按条件分段定义wittLow -/
def wittLow (N:sr5 p m):W.M.F :=
  if N.FG then S.wittVec4 γ ι N else
    if h: ∃ d, ∀ l, d ≤ l → bVec l ∈ N then (APF.RMA.box (S.wittVec4 γ ι (N ⊓ low p m h.choose)) (S.spanRange6 γ lam ι m h.choose)) else 0
variable {γ lam ι} {N C:sr5 p m} {d:ℕ}
/-- 把S.wittLow化为S.wittVec4 -/
theorem lamEqVec (h:N.FG):S.wittLow γ lam ι N = S.wittVec4 γ ι N := ite_eq_left h
variable [W.IsDense] (ok:SrLam p γ lam)
include ok
open SuppIsDns IioEqUniv
omit ok in
/-- 验证滤过系的IsPolar -/
private theorem spanGtLam (hγ:WinWt p γ) (m d:ℕ) :
    IsPolar (boxSum (Finset.range d) fun l => S.co γ lam (m+1) (isHomE ι (bVec l:VecPow p m))) ∧
      StabFix (smSz (coordIndices (p^(m+1)) ι d)) (boxSum (Finset.range d) fun l => S.co γ lam (m+1) (isHomE ι (bVec l:VecPow p m))) :=
  matSpan2 (fun l => IioEqUniv.coneLam S hγ (smSF l) lam) d
/-- 构造L2F.stepCan所需见证 -/
private theorem lamLeMat2 (m d:ℕ):L2F.IsOpp (S.wittVec4 γ ι (low p m d)) (S.spanRange6 γ lam ι m d) ∧
    IsPolar (S.spanRange6 γ lam ι m d) ∧ RenamingDisjoint (coordIndices (p^(m+1)) ι d) (S.spanRange6 γ lam ι m d) ∧
    ∀ u, RenamingDisjoint (coordIndices (p^(m+1)) ι d) u → lam*cPair u (entF W (smSz (coordIndices (p^(m+1)) ι d))) ≤
      cPair u (S.wittVec4 γ ι (low p m d)) +
        cPair u (boxSum (Finset.range d) fun l => S.co γ lam (m+1) (isHomE ι (bVec l:VecPow p m))) →
      L2F.stepCan (S.wittVec4 γ ι (low p m d)) (S.spanRange6 γ lam ι m d) u := by
  obtain ⟨cN, cF⟩ := S.spanGtLam (lam := lam) (ι := ι) ok.pf m d
  have := ptMat (B := .cardLeMul (coordIndices (p^(m+1)) ι d)) ⟨cN, srIff3.2 (cF.renamingZ (dependsSz _))⟩
    (srIff3.2 (rangeVec S ok.pf le_rfl)) (wittEqLam S ok.pf ok.le d)
  simpa only [spanRange6, oneSrEq, srIff3, topEqSz2] using this
/-- 验证滤过系的L2F.IsOpp -/
theorem wittLow2 (m d:ℕ):L2F.IsOpp (S.wittVec4 γ ι (low p m d)) (S.spanRange6 γ lam ι m d) ∧ IsPolar (S.spanRange6 γ lam ι m d) ∧
    RenamingDisjoint (coordIndices (p^(m+1)) ι d) (S.spanRange6 γ lam ι m d) :=
  (S.lamLeMat2 ok m d).imp_right fun h => h.imp_right And.left
/-- 改写验证L2F.stepCan -/
theorem wittLow3 (h:N ≤ low p m d) :
    L2F.stepCan (S.wittVec4 γ ι (low p m d)) (S.spanRange6 γ lam ι m d) (S.wittVec4 γ ι N) := by
  refine (S.lamLeMat2 ok m d).2.2.2 _ (rangeVec S ok.pf h) ?_
  rw [matE, S.matEqBot3 ok.pf h, S.matEqBot2 ok.pf ok.pf h, ← mul_assoc, ← mesEqLam ok.pf ok.le, add_mul]
  exact add_le_add_right (mesLeMat S ok.pf h) _
/-- 改写证核对wittVecE58的box变换 -/
private theorem wittVecE58 (h:bVec d ∈ C):(APF.RMA.box (S.wittVec4 γ ι (C ⊓ low p m (d+1))) (S.spanRange6 γ lam ι m (d+1))) =
    (APF.RMA.box (S.wittVec4 γ ι (C ⊓ low p m d)) (S.spanRange6 γ lam ι m d)) := by
  have hRange9 := lam25 S ok.pf ok.le (smSF (ι := ι) (m := m) d)
  have f₁ := smMatSz (ι := ι) S ok.pf (inf_le_right:C ⊓ low p m d ≤ _)
  have f₂ := (S.spanGtLam (lam := lam) (ι := ι) ok.pf m d).2
  have hBoxE := rangeVec (ι := ι) S ok.pf (inf_le_right:C ⊓ low p m (d+1) ≤ _)
  have hLam9 := (S.spanGtLam (lam := lam) (ι := ι) ok.pf m (d+1)).2.renamingZ (dependsSz _)
  have flat:FixH (insert d (Finset.range d)) fun l => S.co γ lam (m+1) (isHomE ι (bVec l:VecPow p m)) :=
    flatMem (Z := fun l => isHomE ι (bVec l:VecPow p m)) (submSubfldGt _) fun l _ => IioEqUniv.coneLam S ok.pf (smSF l) lam
  have hBox2 := (((smMatCl _).1.box _ f₁ _ f₂).renamingZ (dependsSz _)).mono
    ((rangeImE _ d).ge.trans' Finset.subset_union_left)
  have hSmul17 := ((clA _).1.smul lam _ ((smMat3 (W := W) ⟨_, dependsSz _⟩).renamingZ (dependsSz _))).mono
    ((rangeImE (ι := ι) (p^(m+1)) d).ge.trans' Finset.subset_union_right)
  rw [spanRange6, spanRange6, elimStepEq hBoxE hLam9, elimStepEq (f₁.renamingZ (dependsSz _)) (f₂.renamingZ (dependsSz _)),
    lowEqSpan h, wittEqSF S ok.pf inf_le_right, Finset.range_add_one, flat.insertUpdate Finset.notMem_range_self,
    (dist2 (indepSF d) hRange9.top2 hRange9.mat13 hRange9.box hRange9.fix hRange9.fix' f₁ f₂).2.2,
    S.lam10 ok.pf ok.le (smSF d), smEqSz, boxMidEqL (lam • entF W _), ← elimStepEq hBox2 hSmul17, ← boxE,
    rangeImE, ← unionE (disjointIm _ d)]
/-- 归纳证核对wittVec122的box变换 -/
private theorem wittVec122 (h: ∀ l, d ≤ l → bVec l ∈ C) {d':ℕ} (hd:d ≤ d') :
    (APF.RMA.box (S.wittVec4 γ ι (C ⊓ low p m d')) (S.spanRange6 γ lam ι m d')) = (APF.RMA.box (S.wittVec4 γ ι (C ⊓ low p m d)) (S.spanRange6 γ lam ι m d)) := by
  induction d', hd using Nat.le_induction with
  | base => rfl
  | succ d' hd ih => rw [S.wittVecE58 ok (h d' hd), ih]
/-- 把S.wittLow化为APF.RMA.box -/
theorem lamEqVec2 (h: ∀ l, d ≤ l → bVec l ∈ C) :
    S.wittLow γ lam ι C = (APF.RMA.box (S.wittVec4 γ ι (C ⊓ low p m d)) (S.spanRange6 γ lam ι m d)) := by
  have ex: ∃ d, ∀ l, d ≤ l → bVec l ∈ C := ⟨d, h⟩
  rw [wittLow, ite_eq_right (AtTopH4.notIffMem (eventually_atTop.2 ex)), dite_eq_left ex,
    ← S.wittVec122 ok ex.choose_spec (le_max_left _ d), S.wittVec122 ok h (le_max_right _ d)]
/-- 构造IsPolar所需见证 -/
theorem lamIm (h:ModulesH N) :
    IsPolar (S.wittLow γ lam ι N) ∧ ∃ d, RenamingDisjoint (coordIndices (p^(m+1)) ι d) (S.wittLow γ lam ι N) := by
  rcases h with h | h
  · obtain ⟨d, hd⟩ := lowIff.1 h
    rw [S.lamEqVec h]
    exact ⟨(S.matCondEqBot ok.pf h).1, d, rangeVec S ok.pf hd⟩
  · obtain ⟨d, hd⟩ := eventually_atTop.1 h
    obtain ⟨topA, top2, on⟩ := S.wittLow2 (ι := ι) ok m d
    rw [S.lamEqVec2 ok hd]
    refine ⟨?_, d, (clA _).1.box _ (rangeVec S ok.pf inf_le_right) _ on⟩
    simpa using (mat5 topA ⟨(S.matCondEqBot ok.pf (lowA d)).1, _, rangeVec S ok.pf le_rfl⟩ ⟨top2, _, on⟩
      (S.matCondEqBot ok.pf (leLowIff (lowA d) inf_le_right)).1 (S.wittLow3 ok inf_le_right) 1).2
/-- 滤过系中APF.RMA.box为零 -/
private theorem spanRangeEqZero (m d:ℕ):(APF.RMA.box (S.spanRange6 γ lam ι m d) (S.wittVec4 γ ι (low p m d))) = 0 := (S.wittLow2 ok m d).1.symm
/-- 验证滤过系的RMA.BindD -/
private theorem spanLam2 (h:N ≤ low p m d) :
    RMA.BindD (S.spanRange6 γ lam ι m d) (S.wittVec4 γ ι (low p m d)) (S.wittVec4 γ ι N) :=
  ((S.wittLow2 ok m d).1.iffStepComm.1 (S.wittLow3 ok h)).symm
/-- 将cPair化为相反数 -/
private theorem matEqBot7 (h:N ≤ low p m d):cPair (S.wittVec4 γ ι N) (S.spanRange6 γ lam ι m d) = -(wtInner p γ γ*logbSg N ⊥) := by
  rw [← S.matEqBot2 ok.pf ok.pf h]
  exact eq_neg_of_add_eq_zero_left (S.spanLam2 ok h)
omit ok [W.IsDense] in
/-- 选取d控制N -/
private theorem cMem6 (hN:N.FG) (hC:AtTopH4 C): ∃ d, N ≤ low p m d ∧ ∀ l, d ≤ l → bVec l ∈ C := by
  obtain ⟨d, hd⟩ := lowIff.1 hN
  obtain ⟨d', hd'⟩ := eventually_atTop.1 hC
  exact ⟨max d d', hd.trans (lowBd3 (le_max_left _ _)), fun l hl => hd' l (le_of_max_le_right hl)⟩
omit ok [Fact p.Prime] [W.IsDense] in
/-- 选取d使d≤l -/
private theorem exEvTop {C':sr5 p m} (hC:AtTopH4 C) (hC':AtTopH4 C') :
    ∃ d, (∀ l, d ≤ l → bVec l ∈ C) ∧ ∀ l, d ≤ l → bVec l ∈ C' :=
  (eventually_atTop.1 (hC.and hC')).imp fun _ hd => ⟨fun l hl => (hd l hl).1, fun l hl => (hd l hl).2⟩
/-- 用交与并展开box -/
private theorem lam40 (hN:N.FG) (hC:AtTopH4 C) :
    (APF.RMA.box (S.wittLow γ lam ι N) (S.wittLow γ lam ι C)) = (APF.RMA.box (S.wittLow γ lam ι (N ⊔ C)) (S.wittLow γ lam ι (N ⊓ C))) := by
  obtain ⟨d, hd, signE⟩ := cMem6 hN hC
  have inf:N ⊓ (C ⊓ low p m d) = N ⊓ C := by rw [← inf_assoc, inf_eq_left.2 (inf_le_left.trans hd)]
  have sup:N ⊔ C ⊓ low p m d ≤ low p m d := sup_le hd inf_le_right
  rw [S.lamEqVec hN, S.lamEqVec (leLowIff hN inf_le_left), S.lamEqVec2 ok signE,
    S.lamEqVec2 ok fun l hl => Submodule.mem_sup_right (signE l hl), sup_inf_assoc_of_le _ hd,
    ← RMA.BindD.elimA (S.spanRangeEqZero ok m d) (S.spanLam2 ok hd) (S.spanLam2 ok inf_le_right),
    S.wittVec15 ok.pf hN (leLowIff (lowA d) inf_le_right), inf, boxMidEqL (S.wittVec4 γ ι (N ⊔ _)),
    RMA.BindD.elimA (S.spanRangeEqZero ok m d) (S.spanLam2 ok (inf_le_left.trans hd)) (S.spanLam2 ok sup), boxMidEqL]
/-- 用交与并展开box -/
private theorem lam57 {C':sr5 p m} (hC:AtTopH4 C) (hC':AtTopH4 C') :
    (APF.RMA.box (S.wittLow γ lam ι C) (S.wittLow γ lam ι C')) = (APF.RMA.box (S.wittLow γ lam ι (C ⊔ C')) (S.wittLow γ lam ι (C ⊓ C'))) := by
  obtain ⟨d, signE, hMvPEqLeTrans⟩ := exEvTop hC hC'
  have topA := S.spanRangeEqZero (ι := ι) ok m d
  have two: ∀ {A A':sr5 p m}, A ≤ low p m d → A' ≤ low p m d →
      (APF.RMA.box (APF.RMA.box (S.wittVec4 γ ι A) (S.spanRange6 γ lam ι m d)) (APF.RMA.box (S.wittVec4 γ ι A') (S.spanRange6 γ lam ι m d))) =
        (APF.RMA.box (APF.RMA.box (S.wittVec4 γ ι A) (S.wittVec4 γ ι A')) (APF.RMA.box (S.spanRange6 γ lam ι m d) (S.spanRange6 γ lam ι m d))) := fun hA hA' =>
    (UnionSdiff.elimHxEq topA topA (S.spanLam2 ok hA) (S.spanLam2 ok hA') (S.spanLam2 ok hA) (S.spanLam2 ok hA')
      (matSmul topA)).symm
  rw [S.lamEqVec2 ok signE, S.lamEqVec2 ok hMvPEqLeTrans, S.lamEqVec2 ok fun l hl => Submodule.mem_sup_left (signE l hl),
    S.lamEqVec2 ok fun l hl => Submodule.mem_inf.2 ⟨signE l hl, hMvPEqLeTrans l hl⟩, two inf_le_right inf_le_right,
    two inf_le_right inf_le_right, low10 signE hMvPEqLeTrans, inf_inf_distrib_right,
    S.wittVec15 ok.pf (leLowIff (lowA d) inf_le_right) (leLowIff (lowA d) inf_le_right)]
/-- 环化简，将cPair化为相反数 -/
private theorem matEqMul10 (hN:N.FG) (hC:AtTopH4 C) :
    cPair (S.wittLow γ lam ι N) (S.wittLow γ lam ι C) = -(wtInner p γ γ*logbSg N C) := by
  obtain ⟨d, hd, signE⟩ := cMem6 hN hC
  rw [S.lamEqVec hN, S.lamEqVec2 ok signE,
    RMA.BindD.matBd (S.spanRangeEqZero ok m d) (S.spanLam2 ok inf_le_right) (S.spanLam2 ok hd), S.matEqBot7 ok hd,
    S.matEqPr2 ok.pf hN (leLowIff (lowA d) inf_le_right), bot24 hN C, ← inf_assoc,
    inf_eq_left.2 (inf_le_left.trans hd)]
  ring
/-- 环化简，将cPair化为积 -/
private theorem matEqTop {C':sr5 p m} (hC:AtTopH4 C) (hC':AtTopH4 C') :
    cPair (S.wittLow γ lam ι C) (S.wittLow γ lam ι C') = wtInner p γ γ*logbSg ⊤ (C ⊔ C') := by
  obtain ⟨d, signE, hMvPEqLeTrans⟩ := exEvTop hC hC'
  have topA := S.spanRangeEqZero (ι := ι) ok m d
  have fg: ∀ A:sr5 p m, (A ⊓ low p m d).FG := fun _ => leLowIff (lowA d) inf_le_right
  have par: ∀ A:sr5 p m, RMA.BindD (S.spanRange6 γ lam ι m d) (S.wittVec4 γ ι (low p m d)) (S.wittVec4 γ ι (A ⊓ low p m d)) :=
    fun _ => S.spanLam2 ok inf_le_right
  have self:cPair (S.spanRange6 γ lam ι m d) (S.spanRange6 γ lam ι m d) = wtInner p γ γ*logbSg (low p m d) ⊥ := by
    rw [eq_neg_of_add_eq_zero_left (matSmul topA), matE, S.matEqBot7 ok le_rfl, neg_neg]
  rw [S.lamEqVec2 ok signE, S.lamEqVec2 ok hMvPEqLeTrans, RMA.BindD.matBd topA (par C') ((par C).box topA (matSmul topA)),
    matE, matE (APF.RMA.box _ _), RMA.BindD.matBd topA (par C) (par C'), RMA.BindD.matBd topA (par C) (matSmul topA),
    self, matE (S.spanRange6 γ lam ι m d), S.matEqBot7 ok inf_le_right, S.matEqBot7 ok inf_le_right,
    S.matEqPr2 ok.pf (fg C') (fg C), topEqLow fun l hl => Submodule.mem_sup_left (signE l hl), low10 signE hMvPEqLeTrans,
    inf_comm (C' ⊓ _), eq_sub_of_add_eq (bot10 (fg C) (fg C'))]
  ring
/-- 用lam40推出SFSrModules -/
theorem lam23:SFSrModules m (wtInner p γ γ) (S.wittLow γ lam ι) where
  mass := W.mass
  pos := ok.pos
  bot := (S.lamEqVec Submodule.fg_bot).trans (S.wittEqZero ok.pf)
  top := by
    rw [S.lamEqVec2 ok (d := 0) fun _ _ => Submodule.mem_top, top_inf_eq]
    exact (S.wittLow2 ok m 0).1
  mod N N' hN hN' := by
    rcases hN with hN | hN <;> rcases hN' with hN' | hN'
    · rw [S.lamEqVec hN, S.lamEqVec hN', S.lamEqVec (hN.sup hN'), S.lamEqVec (leLowIff hN inf_le_left), S.wittVec15 ok.pf hN hN']
    · exact S.lam40 ok hN hN'
    · rw [boxMidEqL, sup_comm, inf_comm, S.lam40 ok hN' hN]
    · exact S.lam57 ok hN hN'
  hMatEqBot N N' hN hN' := by rw [S.lamEqVec hN, S.lamEqVec hN', S.matEqPr2 ok.pf hN hN']
  matEqMul10 N C hN hC := S.matEqMul10 ok hN hC
  matEqTop C C' hC hC' := S.matEqTop ok hC hC'
end PrSys
end APF.PPM
end
end

/- P.M04117 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA ResGeo
/-- 验证条件集满足BoxSum -/
theorem Cone.coneGen {L:Type} [CRL L] (gen:Set (L2F L)):BoxSum {y | Cone gen y} :=
  ⟨.zero, fun c _ hy => .smul c hy, fun _ hy _ hy' => .box hy hy'⟩
/-- 对hy归纳得y∈𝒦 -/
theorem Cone.zModIff {L:Type} [CRL L] {gen 𝒦:Set (L2F L)} (h:BoxSum 𝒦) (sub:gen ⊆ 𝒦) {y:L2F L}
    (hy:Cone gen y):y ∈ 𝒦 := by
  induction hy with
  | gen hy => exact sub hy
  | zero => exact h.zero
  | box _ _ ih ih' => exact h.box _ ih _ ih'
  | smul c _ ih => exact h.smul c _ ih
variable {p m:ℕ} [Fact p.Prime] {W:ResGG p} {D:DigMod W} (S:PrSys D) {γ:ℝ → ℝ≥0} {lam:ℝ≥0}
  {ι:ℕ ↪ ℕ} {g:stabPow p m} {d:ℕ}
/-- 验证滤过系的signE -/
def SignVec (g:stabPow p m) (d:ℕ):Prop := signE g d = signE 1 d ∧ (wittVec3 g fun _:Fin d => m+1) = low p m d
omit [Fact (Nat.Prime p)] in
/-- 由单调性证最终有SignVec g d -/
theorem atTop13 (g:stabPow p m): ∀ᶠ d in atTop, SignVec g d := (lowE7 g).mono fun _ h => h.2
omit [Fact (Nat.Prime p)] in
/-- 用low p m d控制isHomMap -/
theorem SignVec.rkLeMinpoly2 (mulEqCard:SignVec g d) (l:Fin d) {j:ℕ} (hj:j ≤ m+1):isHomMap (ResGeo.column g l) j ≤ low p m d :=
  mulEqCard.2 ▸ (powDvdModLe _ hj).trans (le_iSup (fun l:Fin d => isHomMap (ResGeo.column g l) (m+1)) l)
omit [Fact p.Prime] in
/-- 按定义得bVec l∈signE g d -/
theorem SignVec.signMem (mulEqCard:SignVec g d) {l:ℕ} (hl:d ≤ l):bVec l ∈ signE g d :=
  mulEqCard.1 ▸ Submodule.subset_span ⟨l, hl, rfl⟩
namespace PrSys
/-- 用条件集定义matNeZero -/
def matNeZero (γ:ℝ → ℝ≥0) (ι:ℕ ↪ ℕ) (g:stabPow p m) (d:ℕ):Set W.M.F :=
  {x | Cone {y | ∃ (l:Fin d) (j:ℕ), j ≤ m+1 ∧ y = S.G γ (m+1) j (isHomE ι (ResGeo.column g l))} x}
/-- 用条件集定义fmA -/
def fmA (γ:ℝ → ℝ≥0) (lam:ℝ≥0) (ι:ℕ ↪ ℕ) (g:stabPow p m) (d:ℕ):Set W.M.F :=
  {y | ∃ z ∈ S.matNeZero γ ι g d, ∃ b:ℝ≥0, y = (APF.RMA.box z (b • S.spanRange6 γ lam ι m d))}
variable [W.IsDense] (ok:SrLam p γ lam)
include ok
/-- 改写证S.wittVec4属于S.matNeZero -/
theorem wittVecMem5 {j:Fin d → ℕ} (hj: ∀ l, j l ≤ m+1):S.wittVec4 γ ι (wittVec3 g j) ∈ S.matNeZero γ ι g d := by
  rw [S.wittVecE6 ok.pf hj]
  exact (Cone.coneGen _).spanA fun l _ => .gen ⟨l, j l, hj l, rfl⟩
/-- 用mem推出SmulInfixl -/
theorem flatMem2:SmulInfixl (S.matNeZero γ ι g d) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.matEqZero5 (matModGt (ι := ι) g d)
  refine flat.elimCone (Cone.coneGen _) fun x hx => Cone.zModIff flat.coneGen ?_ hx
  rintro _ ⟨l, j, hj, rfl⟩
  exact mem l _ (.gen (.inl ⟨γ, j, ok.pf, hj, rfl⟩))
/-- 按定义得SubEqCases z -/
theorem xE102 {z:W.M.F} (hz:z ∈ S.matNeZero γ ι g d):SubEqCases z := by
  obtain ⟨a, rfl⟩ := S.xE46 ok.pf (matModGt (ι := ι) g d) hz
  exact S.spanGeDigits ok.pf (matModGt g d) a
/-- 用wittLow3推出L2F.stepCan -/
theorem lowLam (mulEqCard:SignVec g d) {z:W.M.F} (hz:z ∈ S.matNeZero γ ι g d) :
    L2F.stepCan (S.wittVec4 γ ι (low p m d)) (S.spanRange6 γ lam ι m d) z := by
  have o := (S.wittLow2 (ι := ι) ok m d).1
  refine Cone.zModIff (𝒦 := {z | L2F.stepCan (S.wittVec4 γ ι (low p m d)) (S.spanRange6 γ lam ι m d) z})
    ⟨o.iffStepComm.2 (evalIff_2 _ _), fun c _ hx => o.smulStep hx c, fun _ hx _ hy => o.stepA hx hy⟩ ?_ hz
  rintro _ ⟨l, j, hj, rfl⟩
  rw [← S.wittEqAdd ok.pf (rk4 g l) hj]
  exact S.wittLow3 ok (mulEqCard.rkLeMinpoly2 l hj)
/-- 验证滤过系的SmulInfixl -/
theorem fmLam (mulEqCard:SignVec g d):SmulInfixl (S.fmA γ lam ι g d) :=
  have o := (S.wittLow2 (ι := ι) ok m d).1.symm
  (S.flatMem2 ok).shift o fun _ hz => o.iffStepComm.1 (S.lowLam ok mulEqCard hz).symm
/-- 按定义得SubEqCases y -/
theorem topLow (mulEqCard:SignVec g d) {y:W.M.F} (hy:y ∈ S.fmA γ lam ι g d):SubEqCases y := by
  obtain ⟨z, hz, b, rfl⟩ := hy
  have top:S.wittVec4 γ ι (low p m d) ∈ S.matNeZero γ ι g d := mulEqCard.2 ▸ S.wittVecMem5 ok fun _ => le_rfl
  exact commSmul (S.wittLow2 ok m d).1 (S.lowLam ok mulEqCard hz)
    (fun a c => S.xE102 (ι := ι) (g := g) (d := d) ok (.box (.smul a hz) (.smul c top))) b
/-- 分情形证明lamFm -/
theorem lamFm {N:sr5 p m} (h:ArH g N): ∀ᶠ d in atTop, S.wittLow γ lam ι N ∈ S.fmA γ lam ι g d := by
  obtain ⟨d₀, j, hj, e⟩ := h
  filter_upwards [atTop13 g, eventually_ge_atTop d₀] with d mulEqCard hd
  have bound: ∀ c ≤ m+1, ∀ l:Fin d, (if hl:(l:ℕ) < d₀ then j ⟨l, hl⟩ else c) ≤ m+1 := fun c hc l => by
    split_ifs
    exacts [hj _, hc]
  rcases e with rfl | rfl
  · refine ⟨_, S.wittVecMem5 ok (bound 0 (Nat.zero_le _)), 0, ?_⟩
    rw [S.lamEqVec (smSup g j), ← transLeLt hd, RMA.valEqZero3, boxEqTop]
  · refine ⟨_, S.wittVecMem5 ok (bound _ le_rfl), 1, ?_⟩
    rw [add208 hd, S.lamEqVec2 ok fun l hl => Submodule.mem_sup_right (mulEqCard.signMem hl), ← mulEqCard.2,
      add229 (bound _ le_rfl), one_smul]
/-- 由单调性证明yMemFm -/
theorem yMemFm {y:W.M.F} (h:Cone (S.wittLow γ lam ι '' {N | ArH g N}) y) :
    ∀ᶠ d in atTop, y ∈ S.fmA γ lam ι g d := by
  have flat := (atTop13 g).mono fun d mulEqCard => S.fmLam (ι := ι) ok mulEqCard
  induction h with
  | gen hy =>
    obtain ⟨N, hN, rfl⟩ := hy
    exact S.lamFm ok hN
  | zero => exact flat.mono fun _ h => h.zero
  | box _ _ ih ih' => filter_upwards [flat, ih, ih'] with d h hy hy' using h.box _ hy _ hy'
  | smul c _ ih => filter_upwards [flat, ih] with d h hy using h.smul c _ hy
end PrSys
end APF.PPM
end
end

/- P.M75316 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA ResGeo
variable {p m:ℕ} [Fact p.Prime]
/-- 构造剩余类logLeRk3 -/
def logLeRk3 (p n j:ℕ) (x:ZMod (p^n)):ZMod (p^(n-j)) := ((x.val/p^j:ℕ):ZMod (p^(n-j)))
/-- 由同余性证函数为双射 -/
theorem bijGtPoly {n j:ℕ} (h:j ≤ n) :
    Function.Bijective fun x:ZMod (p^n) => (lowDigits p j x, logLeRk3 p n j x) := by
  have pow:p^n = p^j*p^(n-j) := by rw [← pow_add, Nat.add_sub_cancel' h]
  have val: ∀ x:ZMod (p^n), (logLeRk3 p n j x).val = x.val/p^j := fun x =>
    ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (pow ▸ x.val_lt))
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ?_, by simpa using pow⟩
  have low:x.val % p^j = y.val % p^j := by
    simpa only [lowDigits, ZMod.val_natCast] using congrArg (fun q => q.1.val) e
  have high:x.val/p^j = y.val/p^j := by
    simpa only [val] using congrArg (fun q => q.2.val) e
  refine ZMod.val_injective _ ?_
  rw [← Nat.div_add_mod x.val (p^j), low, high, Nat.div_add_mod]
variable {ι:ℕ ↪ ℕ} {l d:ℕ} {N:sr5 p m}
/-- 由coordIdx构造elimBind -/
abbrev elimBind (p m:ℕ) (ι:ℕ ↪ ℕ) (l:ℕ):MAI := coordIdx (p^(m+1)) (ι l)
/-- 用删点集定义elimInr4 -/
def elimInr4 (p m:ℕ) (ι:ℕ ↪ ℕ) (l d:ℕ):Finset MAI := (coordIndices (p^(m+1)) ι d).erase (elimBind p m ι l)
omit [Fact p.Prime] in
/-- 验证disjointBind -/
theorem disjointBind:Disjoint {elimBind p m ι l} (elimInr4 p m ι l d) :=
  Finset.disjoint_singleton_left.2 (Finset.notMem_erase _ _)
omit [Fact p.Prime] in
/-- 按定义证elimBind属于elimInr4 -/
theorem elimBindInr {k:ℕ} (hk:k < d) (ne:k ≠ l):elimBind p m ι k ∈ elimInr4 p m ι l d :=
  Finset.mem_erase.2 ⟨fun e => ne (ι.injective (RenamingSubset.iffBoth.1 e)), RenamingSubset.iffRight.2 ⟨k, hk, rfl⟩⟩
omit [Fact p.Prime] in
/-- 将并写作coordIndices值 -/
theorem elimInrEqIm (hl:l < d):elimInr4 p m ι l d ∪ {elimBind p m ι l} = coordIndices (p^(m+1)) ι d := by
  rw [Finset.union_comm, ← Finset.insert_eq]
  exact Finset.insert_erase (RenamingSubset.iffRight.2 ⟨l, hl, rfl⟩)
omit [Fact p.Prime] in
/-- 用dependsCoord2推出DependsOn -/
theorem dependsSF {I:Finset MAI} (h:elimBind p m ι l ∈ I):DependsOn (isHomE ι (bVec l:VecPow p m)) (I:Set MAI) := by
  rw [isHomE, bVec, finsuppEqCoord]
  exact RenamingSubset.dependsCoord2 h
omit [Fact p.Prime] in
/-- 按定义得a l=0 -/
theorem valEqZero529 {a:VecPow p m} (h:a ∈ hyp 1 l):a l = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (Finsupp.lapply l))).2 ?_ h
  rintro _ ⟨k, hk, rfl⟩
  exact Finsupp.single_eq_of_ne' hk
omit [Fact p.Prime] in
/-- 由同余性验证DependsOn -/
theorem dependsInr (h:N ≤ low p m d) (h':N ≤ hyp 1 l) :
    DependsOn (smZMod58 ι N) (elimInr4 p m ι l d:Set MAI) := fun ω ω' e => funext fun a => by
  simp only [smZMod58, isHomE, linearForm]
  refine Finsupp.sum_congr fun k hk => congrArg (a.1 k * ·) (RenamingSubset.dependsCoord2 (elimBindInr ?_ ?_) e)
  · exact (Finsupp.mem_supported _ _).1 (h a.2) hk
  · rintro rfl
    exact Finsupp.mem_support_iff.1 hk (valEqZero529 (h' a.2))
/-- 由coordAuxL推得elimSF -/
theorem elimSF:(InrD.cardLeMul {elimBind p m ι l}).Is (isHomE ι (bVec l:VecPow p m)) := by
  rw [isHomE, bVec, finsuppEqCoord]
  exact coordAuxL (Nat.one_lt_pow m.succ_ne_zero (Fact.out:p.Prime).one_lt) _
/-- 验证滤过系的SgRk -/
theorem smSF7:SgRk (bVec l:VecPow p m) := rk4 1 l
/-- 验证滤过系的LocU -/
theorem smSF:LocU (isHomE ι (bVec l:VecPow p m)) := lowDepends smSF7
variable {W:ResGG p} {D:DigMod W} [W.IsDense] (S:PrSys D) {γ:ℝ → ℝ≥0} {lam:ℝ≥0} (ok:SrLam p γ lam)
namespace PrSys
include ok
/-- 选取y满足IsPolar -/
theorem exCommuteStab {n j:ℕ} (hj:j ≤ n) {E:MSS → ZMod (p^n)} (hE:LocU E): ∃ y, IsPolar y ∧ StabFix E y ∧
    (APF.RMA.box (S.G γ n j E) y) = lam • entF W E ∧
    ∀ j' ≤ j, lam*cPair (S.G γ n j' E) (entF W E) ≤ cPair (S.G γ n j' E) (S.G γ n j E)+cPair (S.G γ n j' E) y := by
  have bij := bijGtPoly (p := p) hj
  have two:LocU (pairV (lowDigits p j ∘ E) (logLeRk3 p n j ∘ E)) := ExpDep.smIndep hE (.ofBijective _ bij)
  obtain ⟨u₁, lamSm, ind⟩ := indepIff.1 two
  have co := S.lam15 ok.pf lam j
  have hLamEqSm:IsPolar (lam • entF W (logLeRk3 p n j ∘ E)) := (matH lamSm.1).smul lam
  have submoduleZMod_2:StabFix (logLeRk3 p n j ∘ E) (lam • entF W (logLeRk3 p n j ∘ E)) := (smMatCl _).1.smul lam _ (smMat3 lamSm.1)
  have low: ∀ j' ≤ j, S.G γ n j' E = S.G γ j j' (lowDigits p j ∘ E) := fun j' h => by rw [← S.addFilterEq h hj]
  have eqvRefl := fun j' (h:j' ≤ j) => S.eqvReflMat ok.pf h
  refine ⟨(APF.RMA.box (S.co γ lam j (lowDigits p j ∘ E)) (lam • entF W (logLeRk3 p n j ∘ E))),
    (polyIffMat ind (co.isCentered _ u₁) (co.eqv.evalEqU u₁) submoduleZMod_2).2 hLamEqSm,
    (smMatCl E).1.box _ ((co.eqv.evalEqU u₁).mono (ExpDep.dependsGt E _)) _ (submoduleZMod_2.mono (ExpDep.dependsGt E _)), ?_,
    fun j' h => ?_⟩
  · rw [low j le_rfl, boxMidEqL, boxMidEqL (S.co _ _ _ _),
      ← (dist3 ind.symm hLamEqSm submoduleZMod_2 (co.eqv.evalEqU u₁) ((eqvRefl j le_rfl).eqv.evalEqU u₁)).2, boxMidEqL (S.co _ _ _ _),
      S.lam10 ok.pf ok.le u₁, ← boxE, boxMidEqL, ← (entropyindep ind).1]
    exact congrArg _ (leBdEq (ExpDep.dependsGt E fun x => (lowDigits p j x, logLeRk3 p n j x))
      fun _ _ e => bij.1 e)
  · have lower := matBd (S.G γ n j' E) (S.co γ lam j (lowDigits p j ∘ E)) (lam • entF W (logLeRk3 p n j ∘ E))
    have gram := S.gram γ γ n j' j E ok.pf ok.pf (h.trans hj) hj hE
    rw [min_eq_left h] at gram
    rw [matE _ (entF W E), S.matEqMul2 ok.pf (h.trans hj) hE, gram]
    nth_rw 1 2 [low j' h] at lower
    rw [S.matEqLam ok.pf ok.le h u₁, matEqZero3 ind ((eqvRefl j' h).isCentered _ u₁) ((eqvRefl j' h).eqv.evalEqU u₁) submoduleZMod_2] at lower
    linarith
/-- 选取o满足L2F.IsOpp -/
theorem submSubfldBd (l:ℕ) {j:ℕ} (hj:j ≤ m+1): ∃ o,
    L2F.IsOpp (S.G γ (m+1) j (isHomE ι (bVec l:VecPow p m))) o ∧ IsPolar o ∧ RenamingDisjoint {elimBind p m ι l} o ∧
      ∀ j' ≤ j, L2F.stepCan (S.G γ (m+1) j (isHomE ι (bVec l:VecPow p m))) o (S.G γ (m+1) j' (isHomE ι (bVec l:VecPow p m))) := by
  obtain ⟨y, hN, fix, sum, prod⟩ := S.exCommuteStab ok hj (smSF (ι := ι) (l := l))
  have on := fun j' (h:j' ≤ j) =>
    ((S.eqvReflMat ok.pf (h.trans hj)).eqv.evalEqU (smSF (ι := ι) (l := l))).on elimSF.ge
  obtain ⟨topA, hN', hcovA, comapBdL⟩ := ptMat ⟨hN, fix.on elimSF.ge⟩ (on j le_rfl) (by rw [sum, elimSF.top])
  refine ⟨_, topA, hN', by simpa [InrD.sr3, InrD.cardLeMul] using hcovA, fun j' h => comapBdL _ (on j' h) ?_⟩
  rw [elimSF.top]
  exact prod j' h
/-- 把boxSum化为APF.RMA.box -/
theorem spanEqLam (hl:l < d) :
    (boxSum (Finset.range d) fun k => S.co γ lam (m+1) (isHomE ι (bVec k:VecPow p m))) =
      (APF.RMA.box (S.co γ lam (m+1) (isHomE ι (bVec l:VecPow p m))) (boxSum ((Finset.range d).erase l) fun k => S.co γ lam (m+1) (isHomE ι (bVec k:VecPow p m)))) := by
  have co := S.lam15 ok.pf lam (m+1)
  obtain ⟨𝒦, flat, mem, -⟩ := matCondMem (iffIndep.1 (matModGt (ι := ι) (1:stabPow p m) d)).2
    (x := fun k:Fin d => S.co γ lam (m+1) (isHomE ι (bVec k:VecPow p m))) fun k => ⟨co.isCentered _ smSF, co.eqv.evalEqU smSF⟩
  have ins := Finset.insert_erase (Finset.mem_range.2 hl)
  nth_rw 1 [← ins]
  exact span4 flat (Finset.notMem_erase l _) fun k hk => mem ⟨k, Finset.mem_range.1 (ins ▸ hk)⟩
/-- 构造RenamingDisjoint所需见证 -/
theorem elimInrLam (hl:l < d) (signE: ∀ k, d ≤ k → bVec k ∈ N) (mem:bVec l ∈ N) :
    RenamingDisjoint (elimInr4 p m ι l d) (S.wittLow γ lam ι N) := by
  set N₀ := N ⊓ low p m d ⊓ hyp 1 l with hN₀
  set J := elimInr4 p m ι l d
  set E := isHomE ι (bVec l:VecPow p m)
  have hLow8:N₀.FG := leLowIff (lowA d) (inf_le_left.trans inf_le_right)
  have line:isHomMap (bVec l) (m+1) ≤ N ⊓ low p m d := by
    rw [addEqSpan, Submodule.span_singleton_le_iff_mem]
    exact ⟨mem, Finsupp.single_mem_supported _ _ hl⟩
  have compl:IsCompl (isHomMap (bVec l:VecPow p m) (m+1)) (hyp 1 l) := addEqSpan (bVec l:VecPow p m) ▸ isComplSpan 1 l
  have split:S.wittVec4 γ ι (N ⊓ low p m d) = (APF.RMA.box (S.G γ (m+1) (m+1) E) (S.wittVec4 γ ι N₀)) := by
    rw [← S.wittEqAdd ok.pf smSF7 le_rfl, S.wittVec15 ok.pf (smSingleton _ _) hLow8,
      (compl.disjoint.mono_right inf_le_right).eq_bot, S.wittEqZero ok.pf, boxEqTop, hN₀, inf_comm _ (hyp 1 l),
      ← sup_inf_assoc_of_le _ line, compl.sup_eq_top, top_inf_eq]
  have co := S.lam15 ok.pf lam (m+1)
  have top := S.eqvReflMat ok.pf (le_refl (m+1))
  have sum := S.lam10 ok.pf ok.le (smSF (ι := ι) (l := l) (m := m))
  have submoduleMatrixEvalIdentity:StabFix (smSz J) (S.wittVec4 γ ι N₀) := (S.matCondEqBot ok.pf hLow8).2.1.mono
    (UnionSdiff.submSize7 (dependsInr (inf_le_left.trans inf_le_right) inf_le_right))
  set C := boxSum ((Finset.range d).erase l) fun k => S.co γ lam (m+1) (isHomE ι (bVec k:VecPow p m))
  have isCartanEqC:StabFix (smSz J) C := (smMatCl _).1.spanA fun k hk => (co.eqv.evalEqU smSF).mono
    (UnionSdiff.submSize7 (dependsSF
      (elimBindInr (Finset.mem_range.1 (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk))))
  have hSmEqSmul:DependsOn E ({elimBind p m ι l}:Finset MAI) := dependsSF (Finset.mem_singleton_self _)
  have ind:Indep E (smSz J) := indepA hSmEqSmul (ExpDep.dependsSz J) disjointBind
  have o := ((smSz3 (W := W) (coordIndices (p^(m+1)) ι d)).smul lam).symm
  have vId4: ∀ {y:W.M.F}, StabFix E y → RenamingDisjoint (coordIndices (p^(m+1)) ι d) y := fun h =>
    (h.renamingZ hSmEqSmul).mono (elimInrEqIm hl ▸ Finset.subset_union_right)
  have hAddEqFromBlocks: ∀ {y:W.M.F}, StabFix (smSz J) y → RenamingDisjoint (coordIndices (p^(m+1)) ι d) y := fun h =>
    (h.renamingZ (ExpDep.dependsSz J)).mono (Finset.erase_subset _ _)
  have comapBd := fun {y:W.M.F} (h:RenamingDisjoint (coordIndices (p^(m+1)) ι d) y) =>
    ((smSz3 _).smulStepH h.comapBdL lam).symm
  have cone := (clA (X := W.M.F) (coordIndices (p^(m+1)) ι d)).1
  have succPowSuccEq := (smMatCl _).1.box _ submoduleMatrixEvalIdentity _ isCartanEqC
  have zMemF:StabFix E (lam • entF W E) := (smMatCl _).1.smul lam _ (smMat3 ⟨_, hSmEqSmul⟩)
  have drop:negFil W J = (APF.RMA.box (entF W E) (negFil W (coordIndices (p^(m+1)) ι d))) := by
    rw [unionE disjointBind.symm, elimInrEqIm hl, ← elimSF.top]
    rfl
  rw [S.lamEqVec2 ok signE, split, spanRange6, S.spanEqLam ok hl,
    ← o.elimShiftEq (comapBd (cone.box _ (vId4 (top.eqv.evalEqU smSF)) _ (hAddEqFromBlocks submoduleMatrixEvalIdentity)))
      (comapBd (cone.box _ (vId4 (co.eqv.evalEqU smSF)) _ (hAddEqFromBlocks isCartanEqC))),
    (dist2 ind (top.isCentered _ smSF) (co.isCentered _ smSF) (sum ▸ (matH ⟨_, hSmEqSmul⟩).smul lam)
      (top.eqv.evalEqU smSF) (co.eqv.evalEqU smSF) submoduleMatrixEvalIdentity isCartanEqC).2.2, sum, boxMidEqL (lam • entF W E),
    o.elimShiftEq (comapBd (hAddEqFromBlocks succPowSuccEq)) (comapBd (vId4 zMemF)), ← boxE, ← drop]
  exact (clA J).1.box _ (succPowSuccEq.renamingZ (ExpDep.dependsSz J)) _
    ((clA J).1.smul lam _ (UnionSdiff.leTopMat J))
/-- 选取d满足RenamingDisjoint -/
theorem exElimInrLam (h:RkH 1 l N): ∃ d, RenamingDisjoint (elimInr4 p m ι l d) (S.wittLow γ lam ι N) := by
  rcases h with ⟨fg, le⟩ | ⟨cof, mem⟩
  · obtain ⟨d, hd⟩ := lowIff.1 fg
    exact ⟨d, S.lamEqVec fg ▸ (S.matCondEqBot ok.pf fg).2.1.renamingZ (dependsInr hd le)⟩
  · obtain ⟨d, signE, hl⟩ := ((eventually_forall_ge_atTop.2 cof).and (eventually_gt_atTop l)).exists
    exact ⟨d, S.elimInrLam ok hl signE mem⟩
end PrSys
end APF.PPM
end
end

/- P.M81277 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA ResGeo
variable {p m:ℕ} [Fact p.Prime] {W:ResGG p} {D:DigMod W} [W.IsDense] (S:PrSys D) {γ:ℝ → ℝ≥0} {lam:ℝ≥0}
  {ι:ℕ ↪ ℕ} (ok:SrLam p γ lam)
namespace PrSys
include ok
/-- 验证条件集满足SmulInfixl -/
theorem coneLam2 (g:stabPow p m):SmulInfixl {y | Cone (S.wittLow γ lam ι '' {N | ArH g N}) y} := by
  refine ⟨.zero, fun c _ hx => .smul c hx, fun _ hx _ hy => .box hx hy, fun x hx y hy z hz => ?_⟩
  obtain ⟨d, mulEqCard, hx, hy, hz⟩ := ((atTop13 g).and ((S.yMemFm ok hx).and
    ((S.yMemFm ok hy).and (S.yMemFm ok hz)))).exists
  exact (S.fmLam ok mulEqCard).add x hx y hy z hz
/-- 滤过系中有SubEqCases y -/
theorem atTopAnd (g:stabPow p m) (y:W.M.F) (h:Cone (S.wittLow γ lam ι '' {N | ArH g N}) y):SubEqCases y :=
  let ⟨_, mulEqCard, hy⟩ := ((atTop13 g).and (S.yMemFm ok h)).exists
  S.topLow ok mulEqCard hy
/-- 选取o满足L2F.stepCan -/
theorem lamEqRk (l:ℕ) {j:ℕ} (hj:j ≤ m+1): ∃ o, L2F.IsOpp (S.wittLow γ lam ι (isHomMap (ResGeo.column (1:stabPow p m) l) j)) o ∧
    ∀ N, (∃ j' ≤ j, N = isHomMap (ResGeo.column (1:stabPow p m) l) j') ∨ RkH 1 l N →
      L2F.stepCan (S.wittLow γ lam ι (isHomMap (ResGeo.column (1:stabPow p m) l) j)) o (S.wittLow γ lam ι N) := by
  have line: ∀ j' ≤ j, S.wittLow γ lam ι (isHomMap (ResGeo.column (1:stabPow p m) l) j') = S.G γ (m+1) j' (isHomE ι (bVec l:VecPow p m)) :=
    fun j' h => (S.lamEqVec (smSingleton _ _)).trans (S.wittEqAdd ok.pf smSF7 (h.trans hj))
  obtain ⟨o, topA, hN, on, comapBdL⟩ := S.submSubfldBd (ι := ι) ok l hj
  rw [line j le_rfl]
  refine ⟨o, topA, ?_⟩
  rintro N (⟨j', h, rfl⟩ | off)
  · exact line j' h ▸ comapBdL j' h
  · obtain ⟨d, hd⟩ := S.exElimInrLam (ι := ι) ok off
    have eqvRefl := S.eqvReflMat ok.pf hj
    have hEqvRefl := (eqvRefl.eqv.evalEqU (smSF (ι := ι) (l := l))).renamingZ (dependsSF (Finset.mem_singleton_self _))
    rw [topA.sEqStep, matE, matEqZero6 disjointBind (eqvRefl.isCentered _ smSF) hEqvRefl hd, matE,
      matEqZero6 disjointBind hN on hd, add_zero]
open Classical in
/-- 由单调性证明lamEqVec3 -/
private theorem lamEqVec3 {N:sr5 p m} (h:ModulesH N): ∀ᶠ d in atTop, S.wittLow γ lam ι N =
    if N.FG then S.wittVec4 γ ι (N ⊓ low p m d) else (APF.RMA.box (S.wittVec4 γ ι (N ⊓ low p m d)) (S.spanRange6 γ lam ι m d)) := by
  rcases h with fg | cof
  · obtain ⟨d₀, le⟩ := lowIff.1 fg
    filter_upwards [eventually_ge_atTop d₀] with d hd
    have mono:low p m d₀ ≤ low p m d := Finsupp.supported_mono (Set.Iio_subset_Iio hd)
    rw [ite_eq_left fg, S.lamEqVec fg, inf_eq_left.2 (le.trans mono)]
  · filter_upwards [eventually_forall_ge_atTop.2 cof] with d signE
    rw [ite_eq_right cof.notIffMem, S.lamEqVec2 ok signE]
/-- 由matEqVec推得matGtSingle -/
theorem matGtSingle:SupportedEqSingle.Mat17 (fun N:{N:sr5 p m // ModulesH N} => S.wittLow γ lam ι N.1)
    fun (g:stabPow p m) N => ⟨valStrictBd g N.1, N.2.valStrictBd g⟩ := by
  classical
  intro g σ κ _ _ t a α
  obtain ⟨d, ⟨fix, -⟩, dAt⟩ := ((lowE7 g).and (eventually_all.2 fun i =>
    (S.lamEqVec3 (ι := ι) ok (a i).2).and (S.lamEqVec3 (ι := ι) ok ((a i).2.valStrictBd g)))).exists
  have move: ∀ N:sr5 p m, stabRenaming _ ι g • S.wittVec4 γ ι (N ⊓ low p m d) = S.wittVec4 γ ι (valStrictBd g N ⊓ low p m d) := fun N => by
    rw [S.matEqVec ok.pf (leLowIff (lowA d) inf_le_right), smInfEq, fix]
  have top:stabRenaming _ ι g • S.wittVec4 γ ι (low p m d) = S.wittVec4 γ ι (low p m d) := by rw [S.matEqVec ok.pf (lowA d), fix]
  have comapBdL := fun N:sr5 p m => S.wittLow3 (ι := ι) (N := N ⊓ low p m d) ok inf_le_right
  simp only [fun i => (dAt i).1, fun i => (dAt i).2, iffInvCancel]
  exact SupportedEqSingle.appCone2 (W.act.hom (stabRenaming _ ι g)) (W.rank_act _) (S.wittLow2 ok m d).1 top
    (fun i => move _) (fun i => move _)
    (fun i => ⟨comapBdL _, comapBdL _⟩) (fun i => ⟨comapBdL _, comapBdL _⟩) _ t α
end PrSys
end APF.PPM
end
end

/- P.M76112 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.SrcSrc
open RMA DependsA
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {n:ℕ} {η l:ℝ}
/-- 把toNNRealAux10化为normLeFn -/
theorem toNNRealId4 (x y:PPF W n) {α:ℝ} (hα:0 ≤ α) (E:MSS → ZMod (p^n)) :
    toNNRealAux10 α (x E) (y E) = normLeFn x y α.toNNReal E := by
  lift α to ℝ≥0 using hα
  rw [toNNRealAux10, normLeFn, Real.toNNReal_coe]
  rfl
/-- 逐点得normLeFn x y 1=y -/
theorem yIdL (x y:PPF W n):normLeFn x y 1 = y := funext fun E => by simp [normLeFn]
/-- 选取E使LocU (pairV E E') -/
theorem algEqDep {E:MSS → ZMod (p^n)} (hE:LocU E): ∃ E':MSS → ZMod (p^n), LocU (pairV E E') :=
  let ⟨E', u, ind⟩ := isRatLeSqrt (ZMod (p^n)) hE.1
  ⟨E', indepIff.2 ⟨hE, u, ind.symm⟩⟩
variable [W.IsDense] {D:DigMod W}
/-- 化简证0:W.M.F满足IntgFac -/
theorem finsuppEmpty (D:DigMod W) (hp:3 ≤ p):IntgFac (0:W.M.F) := by
  obtain ⟨E, -, -, hE, -⟩ := finsuppE (Empty → ZMod p) ∅
  simpa [boxSum] using D.spanGtIndicator hp (E := fun α ω => E ω α) hE (fun _ => 0) fun α => α.elim
/-- 把幂化为和 -/
theorem powEqMatE {x y:PPF W n} (hx:CtrEqv x) (hy:Eqv y) {E₁ E₂:MSS → ZMod (p^n)} (hE:LocU (pairV E₁ E₂))
    (s:ℤ):radius (APF.RMA.box (x (isHomMap E₁ E₂ s)) (y E₂))^2 = radius (x E₁)^2+radius (y E₂)^2 := by
  obtain ⟨u₁, lamSm, ind⟩ := indepIff.1 (shiftMod hE s)
  rw [powEqMat, matEqZero3 ind (hx.isCentered _ u₁) (hx.eqv.evalEqU u₁) (hy.evalEqU lamSm),
    conjHEEq hx.eqv u₁ (indepIff.1 hE).1, mul_zero, add_zero]
variable (T:SubRead D n η l) {j:ℕ}
/-- 推出IntgFac (T.G j E) -/
theorem hELeRfl (hp:3 ≤ p) (hj:j ≤ n) {E:MSS → ZMod (p^n)} (hE:LocU E):IntgFac (T.G j E) := by
  obtain _ | j := j
  · exact T.valEqZero21 E ▸ finsuppEmpty D hp
  · obtain ⟨E', hEImpl⟩ := algEqDep hE
    exact yIdL (T.G j) (T.G (j+1)) ▸ (T.spanGtIndicator j hj 1 le_rfl E E' hEImpl).1
variable (hj:j < n)
include hj
omit [W.IsDense] in
/-- 验证积满足IntgFac -/
theorem toNNRealEqPow (h:WinOK p η l) {α:ℝ} (hα:α ∈ Set.Icc (0:ℝ) 1) {E:MSS → ZMod (p^n)} (hE:LocU E) :
    IntgFac (toNNRealAux10 α (T.G j E) (T.G (j+1) E)) ∧ radius (toNNRealAux10 α (T.G j E) (T.G (j+1) E))^2 ≤ (j+1)*winMass η ∧
      dist (toNNRealAux10 α (T.G j E) (T.G (j+1) E)) (T.G (j+1) E)^2 = (1-α)^2*winMass η := by
  have le:α.toNNReal ≤ 1 := Real.toNNReal_le_one.2 hα.2
  have w₀:0 ≤ winMass η := by linarith [h.expBd2.1, h.eta_pos]
  obtain ⟨E', hEImpl⟩ := algEqDep hE
  have self := T.matEqAdd6 j hj _ le _ le E hE
  have top := T.matEqAdd6 j hj _ le 1 le_rfl E hE
  rw [matEqPow, Real.coe_toNNReal _ hα.1] at self
  rw [yIdL, Real.coe_toNNReal _ hα.1, NNReal.coe_one] at top
  rw [toNNRealId4 _ _ hα.1, intIoi, self, top, (T.matEqMul2 (j+1) hj E hE).2]
  refine ⟨(T.spanGtIndicator j hj _ le E E' hEImpl).1, mul_le_mul_of_nonneg_right ?_ w₀, ?_⟩
  · nlinarith [hα.1, hα.2]
  · push_cast
    ring
variable {E₁ E₂:MSS → ZMod (p^n)} (hE:LocU (pairV E₁ E₂))
include hE
omit [W.IsDense] in
/-- 由exMvIdeal推得toNNRealSubm4 -/
theorem toNNRealSubm4 (hp:7 ≤ p) {r:PPF W n} (hr:r = T.f j ∨ r = T.G (j+1)) :
    let x := fun v:Fin 3 => (APF.RMA.box (l.toNNReal • r (isHomMap E₁ E₂ (toNNRealSubm v))) (l.toNNReal • T.G j E₂))
    let u := hZImpl p (fun v => (toNNRealSubm v:ℤ)) x 6
    IsPolar u ∧ evRange W (toNNRealSubm3 η l) u = (APF.RMA.box (T.q j (isHomMap E₁ E₂ 6)) (hiN η l • T.G j E₂)) ∧
    ∀ {Δ:Type} (Z:MSS → Δ) (y:Fin 3 → W.M.F), Indep (pairV E₁ E₂) Z → (∀ v, StabFix Z (y v)) →
      hZImpl p (fun v => (toNNRealSubm v:ℤ)) (fun v => (APF.RMA.box (x v) (y v))) 6 = (APF.RMA.box u (hZImpl p (fun v => (toNNRealSubm v:ℤ)) y 6)) := by
  intro x u
  have shift:OnePt r (T.G j) := by
    rcases hr with rfl | rfl
    exacts [T.add44 j hj, T.hLt4 j hj]
  have label: ∀ v, lab (PPF.mul l.toNNReal r) (PPF.mul l.toNNReal (T.G j)) E₁ E₂ (exMvIdeal p (toNNRealSubm v)) = x v := fun v =>
    (shift.smul l.toNNReal).lab2 hE _
  have powEqDet:exMvIdeal p 6 = (6:ZMod p) := by simp [exMvIdeal]
  obtain ⟨split, top2, cut⟩ := T.labToNNReal j hj r hr E₁ E₂ hE
  have hu := univ3 label 6
  refine ⟨?_, ?_, fun Z y hZImpl hy => ?_⟩
  · rwa [← rangeBdE, ← powEqDet, ← hu] at top2
  · rwa [← rangeBdE, ← powEqDet, ← hu, OnePt.lab2 (T.hLt3 j hj) hE] at cut
  · have ext := (injGtOnePt (injGtMod3 hp)).extend_apply y fun _ => 0
    rw [univ3 (w := fun v => (APF.RMA.box _ _)) fun v => congrArg₂ APF.RMA.box (label v) (ext v), univ3 ext]
    refine (split Z _ _ _ hZImpl fun v hvAux => ?_).trans (congrArg (fun t => APF.RMA.box t _) hu.symm)
    obtain ⟨i, rfl⟩: ∃ i, exMvIdeal p (toNNRealSubm i) = v := by simpa [rangeBd] using hvAux
    exact (ext i).symm ▸ hy i
variable {k:ℕ} {c:Fin k → ℤ} (hk:3 ≤ k) (hc:Function.Injective fun i => (c i:ZMod p))
include hk hc
/-- 由le_trans推得toNNRealDist -/
theorem toNNRealDist (h:WinOK p η l) {α:ℝ} (hα:2*Real.exp (winMass η)/k ≤ α) (hα₁:α ≤ 1) (s:ℤ) :
    let x := fun v:Fin k =>
      toNNRealSubm2 η l • (APF.RMA.box (toNNRealAux10 α (T.G j (isHomMap E₁ E₂ (c v))) (T.G (j+1) (isHomMap E₁ E₂ (c v)))) (T.G j E₂))
    (∀ v, (k*radius (x v))^2-radius (hZImpl p c x s)^2 ≤ 2*k*lo η l*(hiEnd η l-lo η l)) ∧
    dist (((k:ℝ≥0)*toNNRealSubm2 η l)⁻¹ • hZImpl p c x s)
      (APF.RMA.box (toNNRealAux10 (α-1/k) (T.G j (isHomMap E₁ E₂ s)) (T.G (j+1) (isHomMap E₁ E₂ s))) (toNNRealAux10 (1/k) (T.G j E₂) (T.G (j+1) E₂))) ≤ η * √(2*winMass η)/k := by
  intro x
  have k₃:(3:ℝ) ≤ k := by exact_mod_cast hk
  have k₀:(0:ℝ) < k := by linarith
  have isLocalHom8:0 ≤ lo η l := mul_nonneg (by linarith [h.two_le_l]) (by linarith [h.eta_lt])
  have hLabel:lo η l ≤ hiEnd η l := by rw [lo, hiEnd]; nlinarith [h.eta_pos, h.two_le_l]
  have inv:1/k ≤ α := by
    refine le_trans (div_le_div_of_nonneg_right ?_ k₀.le) hα
    linarith [Real.one_le_exp (show 0 ≤ winMass η by linarith [h.expBd2.1, h.eta_pos])]
  have inv₀:(0:ℝ) ≤ 1/k := by positivity
  lift α to ℝ≥0 using inv₀.trans inv
  have le:α ≤ 1 := by exact_mod_cast hα₁
  have coe_inv:(1/k:ℝ) = ((k:ℝ≥0)⁻¹:ℝ≥0) := by simp
  have inv':(k:ℝ≥0)⁻¹ ≤ α := by rwa [coe_inv, NNReal.coe_le_coe] at inv
  obtain ⟨eqvRefl, -, -⟩ := T.zModGt2 j hj α le
  have low := T.eqvReflMat j hj.le
  have label: ∀ t, lab (normLeFn (T.G j) (T.G (j+1)) α) (T.G j) E₁ E₂ (exMvIdeal p t) =
      (APF.RMA.box (normLeFn (T.G j) (T.G (j+1)) α (isHomMap E₁ E₂ t)) (T.G j E₂)) := OnePt.lab2 (T.add101 j hj α le) hE
  have hx: ∀ v, x v = toNNRealSubm2 η l • (APF.RMA.box (normLeFn (T.G j) (T.G (j+1)) α (isHomMap E₁ E₂ (c v))) (T.G j E₂)) := fun v => by
    simp only [x, toNNRealId4 _ _ α.coe_nonneg, Real.toNNReal_coe]
  obtain ⟨norm, -, opTgt⟩ := T.zeroGe j hj α le (rangeBd p c) E₁ E₂ (exMvIdeal p s) hE
    (by rw [onePtE hc, mul_comm (k:ℝ)]; exact (div_le_iff₀ k₀).1 hα)
  rw [← univ3 (z := x) fun v => by rw [hx, label]; rfl, onePtE hc] at norm opTgt
  refine ⟨fun v => ?_, ?_⟩
  · have statement_eq_proof_type:radius (x v)^2 = radius ((lo η l).toNNReal •
        lab (normLeFn (T.G j) (T.G (j+1)) α) (T.G j) E₁ E₂ (exMvIdeal p s))^2 := by
      rw [hx, label, val3, val3, mul_pow, mul_pow, powEqMatE eqvRefl low.eqv hE, powEqMatE eqvRefl low.eqv hE, toNNRealSubm2]
    have completionE:0 ≤ 2*k*lo η l*(hiEnd η l-lo η l) := by have := sub_nonneg.2 hLabel; positivity
    rw [mul_pow, statement_eq_proof_type, norm]
    nlinarith [mul_le_mul_of_nonneg_left hα₁ completionE, pow_le_pow_left₀ isLocalHom8 hLabel 2]
  · obtain ⟨hTsubLeSelf, -, -⟩ := T.zModGt2 j hj (α-(k:ℝ≥0)⁻¹) (tsub_le_self.trans le)
    obtain ⟨hAboveInv, -, above⟩ := T.zModGt2 j hj (k:ℝ≥0)⁻¹ (inv'.trans le)
    have shift := OnePt.trans (T.add101 j hj _ (tsub_le_self.trans le)) hTsubLeSelf.eqv low hAboveInv.eqv above
    rw [shift.lab2 hE] at opTgt
    rwa [coe_inv, ← NNReal.coe_sub inv', toNNRealId4 _ _ (NNReal.coe_nonneg _), toNNRealId4 _ _ (NNReal.coe_nonneg _),
      Real.toNNReal_coe, Real.toNNReal_coe]
omit [W.IsDense] in
/-- 以平方根项估计距离 -/
theorem distLeMul6 (s:ℤ):dist (hZImpl p c (fun v => (APF.RMA.box (T.q j (isHomMap E₁ E₂ (c v))) (hiN η l • T.G j E₂))) s)
    ((k:ℝ≥0) • (APF.RMA.box (T.q j (isHomMap E₁ E₂ s)) (hiN η l • T.G j E₂))) ≤ 7*l * √(winMass η) := by
  have label := OnePt.lab2 (y := PPF.mul (hiEndNNReal η l) (T.G j)) (T.hLt3 j hj) hE
  have opTgt := T.labDist j hj (rangeBd p c) E₁ E₂ (exMvIdeal p s) hE ((onePtE hc).symm ▸ hk)
  dsimp only at opTgt
  rwa [← univ3 fun v => label (c v), onePtE hc, label] at opTgt
end APF.ResGeo.SrcSrc
end
end

/- P.M99009 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 IsDnsHj
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {D:DigMod W} {n:ℕ} {η:ℝ} {Λ:Finset ℝ}
variable [W.IsDense] (h: ∀ l ∈ Λ, WinOK p η l) (hd: ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd η l ≤ lo η l')
  (T: ∀ l:Λ, SubRead D n η l)
include h hd
omit h hd in
/-- 由comb和hE构造matNeZero -/
private def matNeZero [NeZero p] (h:ParSpan p η Λ) (hp:3 ≤ p):ExpSr W n η Λ where
  comb := gramEqDet T
  add7 _ a b hE := add18 T h hE a b
  spanEq E t a _ := by
    rw [gramEqDet, gramEqDet, span3]
    exact spanE fun α _ => spanEq T t _ _
  gram _ a b hE := matEqMin5 T h hE a b
  sub _ i _ hE ha := flatMemGt T h hE i ha
  zMod_5 E a g hE := by
    rw [gramEqDet, span2]
    exact spanE fun α _ => (eqvSpan T h _).eqv g _ ((iffIndep.1 hE).1 α)
  spanEqTop _ _ _ _ _ e := spanE fun α _ => spanEqNeEq T _ (e α)
  mvPDvdEval _ a _ _ β χ i e hE ha := updateE T h hE a β χ i e ha
  submoduleZMod_22 E Z κ a ϱ hE ind ha := by
    rw [smUniqueGt, smUniqueGt]
    exact add10 (eqvSpan T h _).eqv (spanUnivGt T h _ ha) hE ind κ
  mass E a hE := by rw [smUniqueGt, matEqSum4 T hE h]
  submoduleZMod_40 E Z a hE ind := by
    have x := matMat hE h (addIcc T E fun q => a ((), q))
    have prod := dist2 ind x.1 (matH hE.1) (matMat hE h ((cone14 T hE h).box _ (addIcc T E _) _
      (cone10 T E))).1 x.2 (smMat3 hE.1) (smMatCl Z).1.zero (smMat3 ind.2.1)
    rw [smUniqueGt, (entropyindep ind).1, ← matEqSum4 T hE h fun q => a ((), q)]
    simpa using prod.2.1
  yMembership _ _ _ _ := GsGeo.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod _ _ a b _ _ hE ind hy hy' := dist52 T h hE ind a b hy.2 hy'.2
  pos E Z a y hE hZImpl hy := by
    rw [smUniqueGt]
    exact matNonneg (eqvSpan T h _) (spanUniv22 T h _) hE (hy.2.impMono hZImpl)
  moment _ a k hE := intgLeFac T h hE hp a k
  powDivisibility_3 E E' a ϱ hE hEImpl ha := by
    rw [smUniqueGt, smUniqueGt]
    simpa using distLeAdd (eqvSpan T h _).eqv (valIffComap.1 (spanUnivGt T h _ ha)) hE hEImpl
  mean _ a hE := (matGt T h hE a).1.eNNRealLeBall
  unit _ _ β hE := spanE fun α _ => mul97 T _ (β α) ((iffIndep.1 hE).1 α)
omit h hd in
/-- 用外延性，把poly2化为lab -/
private theorem dist55 [NeZero p] (h:ParSpan p η Λ) (hp:3 ≤ p) (l:Λ) (j:Fin n) {E₁ E₂:MSS → ZMod (p^n)}
    (hE:LocU (pairV E₁ E₂)) (s:OnePoint (ZMod p)) :
    (matNeZero T h hp).poly2 l j E₁ E₂ s = lab ((T l).G (j+1)) ((T l).G j) E₁ E₂ s := by
  classical
  have line := (zInfty hE s).1
  obtain ⟨h₁, h₂, -⟩ := indepIff.1 line
  have two:LocU fun ω α => ![oneMod E₁ E₂ s, oneMod2 E₁ E₂ s] α ω := by
    convert line.comp (uniqueSymmApply (finTwoArrowEquiv _).symm) using 3 with ω α
    fin_cases α <;> rfl
  have e:(matNeZero T h hp).poly2 l j E₁ E₂ s = gramEqDet T ![oneMod E₁ E₂ s, oneMod2 E₁ E₂ s]
      fun q => if q.2.1 = l ∧ (q.2.2:ℕ)+q.1 = j then 1 else 0 := by cases s <;> rfl
  rw [e, spanUniv2 T h two zero_ne_one, show (Finset.univ.erase (0:Fin 2)).erase 1 = ∅ by decide, spanEqZero,
    boxEqTop, lab, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
  congr 1
  · rw [finsupp3 T h₁ h (l, j) fun q hq => ite_eq_right fun e => hq (Prod.ext e.1 (Fin.ext e.2))]
    simp
  · obtain ⟨_ | m, hm⟩ := j
    · rw [(T l).valEqZero21, ← combEqZero T]
      simp only [Fin.val_one, Nat.succ_ne_zero, and_false, ite_false]
      rfl
    · rw [finsupp3 T h₂ h (l, ⟨m, by omega⟩) fun q hq => ite_eq_right fun e =>
        hq (Prod.ext e.1 (Fin.ext (Nat.succ_injective e.2)))]
      simp
omit h hd in
/-- 逐点得(matNeZero T h hp).SmMod2 -/
private theorem parNonneg [NeZero p] (h:ParSpan p η Λ) (hp:3 ≤ p):(matNeZero T h hp).SmMod2 := by
  intro l j E₁ E₂ N s hE hN
  have par := h.par l l.2
  have existsToAlgebraIsIntegral:0 ≤ lo η l := mul_nonneg (by linarith [par.two_le_l]) (by linarith [par.eta_lt])
  have card:(3:ℝ) ≤ N.card := by exact_mod_cast hN
  have hZeroGeE := (T l).zeroGe j j.2 1 le_rfl N E₁ E₂ s hE (by
    rw [NNReal.coe_one]; linarith [par.expBd2.2.2, par.eta_lt])
  have one:normLeFn ((T l).G j) ((T l).G (j+1)) 1 = (T l).G (j+1) := funext fun E => by simp [normLeFn]
  obtain ⟨h₁, h₂, ind⟩ := indepIff.1 (zInfty hE s).1
  have top := (T l).eqvReflMat (j+1) j.2
  have low := (T l).eqvReflMat j j.2.le
  have norm:radius (lab ((T l).G (j+1)) ((T l).G j) E₁ E₂ s)^2 = (2*j+1)*winMass η := by
    rw [lab, powEqMat, matEqZero3 ind (top.isCentered _ h₁) (top.eqv.evalEqU h₁) (low.eqv.evalEqU h₂),
      ((T l).matEqMul2 _ j.2 _ h₁).2, ((T l).matEqMul2 _ j.2.le _ h₂).2]
    push_cast
    ring
  simp only [one, val3, mul_pow, norm, Real.coe_toNNReal _ existsToAlgebraIsIntegral, NNReal.coe_one, mul_one, smul_smul] at hZeroGeE
  simp only [dist55 T h hp l j hE]
  exact ⟨hZeroGeE.1.trans (by ring), hZeroGeE.2.1⟩
open Classical in
/-- 化简证使𝒥.comb与G相等 -/
theorem combEqAdd [NeZero p] (hp:7 ≤ p) (_hη:0 < η ∧ η < 1/4): ∃ 𝒥:ExpSr W n η Λ, 𝒥.SmMod2 ∧
    ∀ (l:Λ) (j:Fin n) E, LocU E →
      𝒥.comb (fun _:Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = (T l).G (j+1) E := by
  refine ⟨matNeZero T ⟨h, hd⟩ (by omega), parNonneg T _ _, fun l j E hE => ?_⟩
  simp only [matNeZero]
  rw [smUniqueGt, finsupp3 T hE ⟨h, hd⟩ (l, j) fun q hq => ite_eq_right hq, ite_eq_left rfl, one_smul]
end APF.ResGeo
end
end

/- P.M40200 -/
section
noncomputable section
namespace APF.ResGeo
variable {p:ℕ} [Fact p.Prime] [NeZero p]
/-- 选取α使α≠0∧α≠1 -/
theorem exAlgClosZMod (p:ℕ) [Fact p.Prime]: ∃ α:AlgebraicClosure (ZMod p), α ≠ 0 ∧ α ≠ 1 := by
  classical
  obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1}:Finset (AlgebraicClosure (ZMod p)))
  exact ⟨α, by simpa using hα⟩
end APF.ResGeo
end
end

/- P.M22769 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.SrcSrc
open RMA CAT0 ResGeo
variable {p:ℕ} [Fact p.Prime] {W:ResGG p}
open PrP3 in
/-- 选取T实现T'.G j等式 -/
theorem prLeIcc [W.IsDense] {D:DigMod W} {η l:ℝ} (h:ResGeo.WinOK p η l) (T:GoodTower D η l) (n:ℕ) :
    ∃ T':SubRead D n η l, ∀ j, T'.G j = (T.G j).up n := by
  choose O hG' hq opTgt using T.step
  have hG := T.good
  have hf := fun j => (O j).lift5 h (hG j)
  exact ⟨{
    G j := (T.G j).up n
    f j := (lowExt (T.G j)).up n
    q j := (T.q j).up n
    valEqZero21 E := by rw [T.zero]
    eqvReflMat j hj := eqvTop hj (hG j).ctrEqv
    zMod_24 j hj E E' := eqvTopEq hj _
    mul30 j hj β E := mul112 hj (hG j).unit β
    diffHj j j' := T.xLePow3 h
    lamGt2 j hj := oneEqv hj (hG j).ctrEqv.eqv ((hG j).succHG h)
    matEqMul2 j hj E hE := ⟨((hG j).matGtBase h hj).2.2.2.2.1 E hE, (hG j).powEqRk h (poly4 hj hE)⟩
    matGt6 j hj := ((hG j).matGtBase h hj).2.2.2.2.2
    hLt4 j hj L L' hL := by simpa only [one_smul] using valEqExp h (hG j) hj (hG' j) hL
    eqvInd j hj := eqvTop hj (hf j).ctrEqv
    eqvEqv j hj := oneEqv hj (hf j).ctrEqv.eqv ((hG j).eqvEqv h)
    hPowEqLog j hj E hE := ((hG j).matEqLog h (poly4 hj hE)).2
    zMod_85 j hj E E' := eqvTopEq hj _
    eqvEqv2 j hj := PrP3.xLePow3 hj ((hG j).eqvEqv2 h)
    add44 j hj L L' hL := by simpa only [one_smul] using valEqExp h (hG j) hj (hf j) hL
    hLt7 j hj := PrP3.xLePow3 hj ((hG' j).mono h (hG j) (hf j) le_rfl fun μ _ =>
      Set.indicator_le_self' (fun _ _ => zero_le_one) μ)
    hLt2 j hj := eqvTop hj (hq j).ctrEqv
    zMod_116 j hj E E' := eqvTopEq hj _
    isUnitIdeal_2 j hj β E := mul112 hj (fun β _ => (hq j).mvPE h (hG j) β) β
    hLt6 j hj := PrP3.xLePow3 hj ((hq j).mono h (hG j) (hq j) le_rfl fun _ _ => le_rfl)
    diagonalLePow j hj := polyGtGt hj (hq j).ctrEqv.eqv (hq j).le
    hLamBd j hj E hE := lamBd20 h (hG j) (hq j) hj.le (poly4 hj hE)
    hLt3 j hj L L' := valEqExp h (hG j) hj (hq j)
    zModGt2 j hj α := zModGt2 h (hG j) hj (hG' j)
    matEqAdd6 j hj α hα α' hα' E := matEqAdd6 h (hG j) hj (hG' j) hα hα'
    add101 j hj α hα L L' := add101 h (hG j) hj (hG' j) hα
    spanGtIndicator j hj α hα E E' := spanGtIndicator h (hG j) hj (hG' j) (hq j) hα
    labToNNReal j hj x hx E₁ E₂ := labToNNReal h (hG j) hj (hG' j) (hq j) hx
    toNNRealLePow j hj ρ hρ := toNNRealLePow h (hG j) hj (hq j) hρ (opTgt j ρ hρ)
    submoduleZMod_38 j hj c ϱ hLamBd3 E E' := add171 h (hG j) hj hLamBd3
    zeroGe j hj α hα C E₁ E₂ s := zeroGe h (hG j) hj (hG' j) hα C s
    labDist j hj C E₁ E₂ s := labDist h (hG j) hj (hq j) C s }, fun _ => rfl⟩
end APF.PPM.SrcSrc
end
end
