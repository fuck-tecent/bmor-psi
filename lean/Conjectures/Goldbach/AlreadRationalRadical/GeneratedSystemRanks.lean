import Conjectures.Goldbach.AlreadRationalRadical.BinaryFormCoordinates

/-! 比较生成子系统中表达式的相对秩，考察有限生成近似的收敛。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType27 {T:Sort*} (_:T) := T

/- P.M48915 -/
section
open Matrix
noncomputable section
namespace APF.FromEval
open SMS SMS.Sub
universe u
/-- MatCols含fromCols4及fromCols3 -/
structure MatCols (R A ι:Type):Type 1 where
  {ν μ:Type}
  [fromCols4:Fintype ν]
  [fromCols3:Fintype μ]
  a:ν → A
  k:Matrix μ ν R
  p:Matrix ι ν R
/-- 实现projectionType27实例 -/
instance gi1772x20x0:projectionType27 @MatCols.fromCols4 := @MatCols.fromCols4
/-- 实现projectionType27实例 -/
instance gi1772x20x1:projectionType27 @MatCols.fromCols3 := @MatCols.fromCols3
namespace MatCols
variable {R:Type} [CommRing R] {A ι κ:Type} [Fintype ι] [Fintype κ] {M:SMS.{u} R}
/-- 用映射定义eval -/
def eval (d:MatCols R A ι) (U:A → M.Sub Unit):M.Sub ι :=
  ((Sub.pi fun j => U (d.a j)).comap (selA R Prod.snd) ⊓ comap d.k ⊥).map d.p
/-- 要求存在x满足各项条件 -/
def ValFinty (d:MatCols R A ι):Prop := ∀ y z, ∃ x, arAct R d.k x = y ∧ arAct R d.p x = z
/-- 组合MatCols数据得到gen -/
def gen (a:A):MatCols R A Unit := ⟨fun _:Unit => a, (0:Matrix Empty Unit R), 1⟩
/-- 组合MatCols数据得到numEqOne -/
def numEqOne (ι:Type):MatCols R A ι := ⟨(Empty.elim:Empty → A), (0:Matrix Empty Empty R), 0⟩
open Classical in
/-- 组合MatCols数据得到pow -/
def pow (a:A) (ι:Type) [Fintype ι]:MatCols R A ι := ⟨fun _:ι => a, (0:Matrix Empty ι R), 1⟩
/-- 以d.a为首项构造map -/
def map (t:Matrix κ ι R) (d:MatCols R A ι):MatCols R A κ := ⟨d.a, d.k, t*d.p⟩
/-- 按分块矩阵组合数据 -/
def smEqTop (d d':MatCols R A ι):MatCols R A ι := ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromCols d.p d'.p⟩
/-- 按分块矩阵组合数据 -/
def dirSubmodules (d:MatCols R A ι) (d':MatCols R A κ):MatCols R A (ι ⊕ κ) :=
  ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromBlocks d.p 0 0 d'.p⟩
/-- 按分块矩阵组合数据 -/
def elimRows (t:Matrix κ ι R) (d:MatCols R A ι) (d':MatCols R A κ):MatCols R A ι :=
  ⟨Sum.elim d.a d'.a, fromRows (fromBlocks d.k 0 0 d'.k) (fromCols (t*d.p) (-d'.p)), fromCols d.p 0⟩
section Eval
variable (U:A → M.Sub Unit)
/-- 化简证属于(d.eval U).1的判据 -/
theorem evalIffAct {d:MatCols R A ι} {y}:y ∈ (d.eval U).1 ↔
    ∃ x, (∀ j, (fun _ => x j) ∈ (U (d.a j)).1) ∧ arAct M.W d.k x = 0 ∧ arAct M.W d.p x = y := by
  simp only [eval, specIffTop, iffIff, smsIff, sysActIff, arAct7, subIff3, and_assoc]
  rfl
/-- 化简得Sum.elim f g=0↔f=0∧g=0 -/
private theorem elimIff2 {α β:Type} {f:α → M.W} {g:β → M.W}:Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
  simp [funext_iff]
/-- 用外延性得(gen a).eval U=U a -/
theorem gen9 (a:A):(gen a).eval U = U a := Sub.ext fun y => by
  simp only [evalIffAct, gen, arEqZero, arEqEval]
  exact ⟨fun ⟨x, hx, _, e⟩ => e ▸ hx (), fun hy => ⟨y, fun _ => hy, trivial, rfl⟩⟩
/-- 推出(numEqOne ι).eval U=⊥ -/
theorem evalEqBot:(numEqOne ι).eval U = ⊥ := matEqBot _
/-- 推出(pow a ι).eval U=(U a).pow ι -/
theorem eval100 (a:A):(pow a ι).eval U = (U a).pow ι := Sub.ext fun y => by
  simp only [evalIffAct, pow, arEqZero, arEqEval, evalSm3]
  exact ⟨fun ⟨x, hx, _, e⟩ => e ▸ hx, fun hy => ⟨y, hy, trivial, rfl⟩⟩
/-- 把求值化为映射 -/
theorem eval17 (t:Matrix κ ι R) (d:MatCols R A ι):(d.map t).eval U = (d.eval U).map t :=
  (Sub.hIdL ..).symm
/-- 用外延性，把求值化为并 -/
theorem eval23 (d d':MatCols R A ι):(d.smEqTop d').eval U = d.eval U ⊔ d'.eval U := Sub.ext fun y => by
  simp only [addIff3, evalIffAct, smEqTop, arEqElim2, arAct6, arEqZero, zero_add, add_zero, elimIff2]
  constructor
  · rintro ⟨x, hx, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨_, fun j => hx (.inl j), hk, rfl⟩, _, ⟨_, fun j => hx (.inr j), hk', rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨hk, hk'⟩, rfl⟩
/-- 逐点，把求值化为直和 -/
theorem dirEqEval (d:MatCols R A ι) (d':MatCols R A κ):(d.dirSubmodules d').eval U = (d.eval U).directSum (d'.eval U) :=
  Sub.ext fun y => by
    simp only [dirIffInl, evalIffAct, dirSubmodules, arEqElim2, arEqZero, zero_add, add_zero, elimIff2]
    constructor
    · rintro ⟨x, hx, ⟨hk, hk'⟩, rfl⟩
      exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, _, fun j => hx (.inr j), hk', rfl⟩
    · rintro ⟨⟨x, hx, hk, e⟩, x', hx', hk', e'⟩
      exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨hk, hk'⟩, funext (Sum.forall.2 ⟨congrFun e, congrFun e'⟩)⟩
/-- 用外延性，把求值化为交 -/
theorem eval123 (t:Matrix κ ι R) (d:MatCols R A ι) (d':MatCols R A κ) :
    (d.elimRows t d').eval U = d.eval U ⊓ (d'.eval U).comap t := Sub.ext fun y => by
  simp only [iffIff, sysActIff, evalIffAct, elimRows, arEqElim, arEqElim2, arAct6, arEqZero, arAct11,
    arActE, zero_add, add_zero, elimIff2, add_neg_eq_zero]
  constructor
  · rintro ⟨x, hx, ⟨⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, _, fun j => hx (.inr j), hk', e.symm⟩
  · rintro ⟨⟨x, hx, hk, rfl⟩, x', hx', hk', e⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Eval
section PlaneOcticParametrization
/-- 逐点证明genA7 -/
theorem genA7 (a:A):(gen a:MatCols R A Unit).ValFinty := fun _ z => ⟨z, funext Empty.rec, arEqEval z⟩
omit [Fintype κ] in
/-- 按定义得(d.map t).ValFinty -/
theorem ValFinty.map {t:Matrix κ ι R} (ht:Function.Surjective (arAct R t)) {d:MatCols R A ι} (h:d.ValFinty) :
    (d.map t).ValFinty := fun y z => by
  obtain ⟨z, rfl⟩ := ht z
  obtain ⟨x, hk, rfl⟩ := h y z
  exact ⟨x, hk, arActE ..⟩
omit [Fintype ι] [Fintype κ] in
/-- 推出(d.dirSubmodules d').ValFinty -/
theorem ValFinty.dirSubmodules {d:MatCols R A ι} {d':MatCols R A κ} (h:d.ValFinty) (h':d'.ValFinty):(d.dirSubmodules d').ValFinty := by
  change ∀ y z, ∃ x, arAct R (fromBlocks d.k 0 0 d'.k) x = y ∧ arAct R (fromBlocks d.p 0 0 d'.p) x = z
  simp only [arEqElim2, arEqZero, zero_add, add_zero]
  intro y z
  obtain ⟨x, hk, hp⟩ := h (y ∘ .inl) (z ∘ .inl)
  obtain ⟨x', hk', hp'⟩ := h' (y ∘ .inr) (z ∘ .inr)
  refine ⟨Sum.elim x x', ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, hk, hk', hp, hp', Sum.elim_comp_inl_inr, and_self]
/-- 化简得(d.elimRows t d').ValFinty -/
theorem ValFinty.elimRows (t:Matrix κ ι R) {d:MatCols R A ι} {d':MatCols R A κ} (h:d.ValFinty) (h':d'.ValFinty) :
    (d.elimRows t d').ValFinty := by
  change ∀ y z, ∃ x, arAct R (fromRows (fromBlocks d.k 0 0 d'.k) (fromCols (t*d.p) (-d'.p))) x = y ∧
    arAct R (fromCols d.p (0:Matrix ι d'.ν R)) x = z
  simp only [arEqElim, arEqElim2, arAct6, arEqZero, arAct11, arActE, zero_add, add_zero]
  intro y z
  obtain ⟨x, hk, hp⟩ := h ((y ∘ .inl) ∘ .inl) z
  obtain ⟨x', hk', hp'⟩ := h' ((y ∘ .inl) ∘ .inr) (arAct R t z-y ∘ .inr)
  refine ⟨Sum.elim x x', ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, hk, hk', hp, hp', neg_sub, add_sub_cancel, Sum.elim_comp_inl_inr, and_self]
end PlaneOcticParametrization
/-- 逐点证使d.eval U与映射相等 -/
theorem subE9 (d:MatCols R A ι) :
    ∃ (n m:ℕ) (a:Fin n → A) (k:Matrix (Fin m) (Unit × Fin n) R) (p:Matrix ι (Unit × Fin n) R),
      (d.ValFinty → Function.Surjective (arAct R (fromRows k p))) ∧ ∀ (M:SMS.{u} R) (U:A → M.Sub Unit),
        d.eval U = (Sub.pi (fun j => U (a j)) ⊓ comap k ⊥).map p := by
  let a := (Fintype.equivFin d.ν).symm
  let b := (Fintype.equivFin d.μ).symm
  let e:Unit × Fin (Fintype.card d.ν) ≃ d.ν := (Equiv.uniqueProd _ _).trans a
  have back: ∀ {W:Type _} (x:d.ν → W), (x ∘ e) ∘ e.symm = x := fun x =>
    funext fun j => congrArg x (e.apply_symm_apply j)
  refine ⟨_, _, d.a ∘ a, d.k.submatrix b e, d.p.submatrix id e, fun h y => ?_, fun M U => Sub.ext fun y => ?_⟩
  · obtain ⟨x, hk, hp⟩ := h ((y ∘ .inl) ∘ b.symm) (y ∘ .inr)
    refine ⟨x ∘ e, ?_⟩
    simp only [arEqElim, arAct18, Function.comp_assoc, e.self_comp_symm, b.symm_comp_self, hk, hp,
      Function.comp_id, Sum.elim_comp_inl_inr]
  · have kernel: ∀ z:d.μ → M.W, z ∘ b = 0 ↔ z = 0 := fun z =>
      ⟨fun hz => funext (b.surjective.forall.2 (congrFun hz)), fun hz => hz ▸ rfl⟩
    simp only [evalIffAct, specIffTop, iffIff, smsIff, sysActIff, arAct18, subIff3, kernel, Function.comp_id]
    constructor
    · rintro ⟨x, hx, hk, rfl⟩
      exact ⟨x ∘ e, ⟨fun j => hx (a j), by rwa [back]⟩, by rw [back]⟩
    · rintro ⟨x, ⟨hx, hk⟩, rfl⟩
      refine ⟨x ∘ e.symm, a.surjective.forall.2 fun j => ?_, hk, rfl⟩
      exact Set.mem_of_eq_of_mem (funext fun _ => congrArg x (e.symm_apply_apply ((), j))) (hx j)
end MatCols
/-- 将logIdx的底元值化为logIdx -/
theorem int21 {R:Type} [CommRing R] (N:LatSys.{u} R) {ι κ μ:Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S:N.toSMS.Sub μ) (k:Matrix κ μ R) (p:Matrix ι μ R) (h:S.map (fromRows k p) ∈ N.L (κ ⊕ ι)) :
    N.logIdx ((S ⊓ comap k ⊥).map p) = N.logIdx (S.map (fromRows k p))-N.logIdx (S.map k) := by
  classical
  have split := LatSys.intEqDeg (μ := ι) (κ := κ) (fromRows 0 1) (fromCols 1 0) (fromCols 0 1) (fromRows 1 0)
    (by simp [fromCols_mul_fromRows]) (by simp [fromCols_mul_fromRows])
    (by rw [fromRows_mul_fromCols, fromRows_mul_fromCols]; simp [fromBlocks_add])
    (by simp [fromCols_mul_fromRows]) h
  have sub:(S.map (fromRows k p)).comap (fromRows 0 1) = (S ⊓ comap k ⊥).map p := Sub.ext fun y => by
    simp only [sysActIff, specIffTop, iffIff, subIff3, arEqElim, arEqZero, arEqEval, Sum.elim_eq_iff, and_assoc]
  rw [split, sub, Sub.hIdL, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, add_sub_cancel_right]
/-- 将rank的底元值化为rank -/
theorem subEqMat {R:Type} [CommRing R] {M:FMS.{u} R} {ι κ μ:Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S:M.Sub μ) (k:Matrix κ μ R) (p:Matrix ι μ R) :
    FMS.rank ((S ⊓ comap k ⊥).map p:M.Sub ι) =
      FMS.rank (S.map (fromRows k p):M.Sub _)-FMS.rank (S.map k:M.Sub κ) := by
  have kernel:comap (fromRows k p) (⊥ : M.Sub _) = comap k ⊥ ⊓ comap p ⊥ := Sub.ext fun x => by
    simp [arEqElim, funext_iff]
  have h₁ := FMS.rankMapKer k S
  have h₂ := FMS.rankMapKer (fromRows k p) S
  have h₃ := FMS.rankMapKer p (S ⊓ comap k ⊥)
  rw [kernel, ← inf_assoc] at h₂
  linarith
end APF.FromEval
end
end

/- P.M90956 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
/-- 取matZ为t.map (↑) -/
abbrev matZ (R:Type) [CommRing R] {ι κ:Type} (t:Matrix κ ι ℤ):Matrix κ ι R := t.map (↑)
/-- 要求存在矩阵满足等式 -/
def ValFinty {R:Type} [CommRing R] {ρ κ:Type} [Fintype κ] (v:Matrix ρ κ R):Prop :=
  ∃ s:Matrix κ ρ R, ∀ j j', (v*s) j j' = open Classical in if j = j' then 1 else 0
/-- 用存在性刻画ValFinty -/
private theorem matIff26 {R:Type} [CommRing R] {ρ κ:Type} [Fintype κ] [DecidableEq ρ] {v:Matrix ρ κ R} :
    ValFinty v ↔ ∃ s:Matrix κ ρ R, v*s = 1 :=
  exists_congr fun s => by simp only [← Matrix.ext_iff, Matrix.one_apply]; congr!
/-- 用Surjective刻画ValFinty v -/
private theorem surjIff4 {R:Type} [CommRing R] {ρ κ:Type} [Fintype ρ] [Fintype κ]
    {v:Matrix ρ κ R}:ValFinty v ↔ Function.Surjective (arAct R v) := by
  classical
  exact matIff26.trans Matrix.mulVec_surjective_iff_exists_right_inverse.symm
/-- 化简传递ValFinty条件 -/
private theorem ValFinty.detNeZero2 {R:Type} [CommRing R] {ρ κ:Type} [Fintype κ] {t:Matrix ρ (Unit × κ) R}
    (h:ValFinty t):ValFinty (Matrix.of fun r j => t r ((), j)) :=
  let ⟨s, hs⟩ := h
  ⟨Matrix.of fun j r => s ((), j) r, fun r r' => by simpa [Matrix.mul_apply, Fintype.sum_prod_type] using hs r r'⟩
/-- 一般位置中有ValFinty k -/
private theorem ValFinty.logLeRk3 {R:Type} [CommRing R] {ρ ρ' κ:Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]
    {k:Matrix ρ κ R} {p:Matrix ρ' κ R} (h:ValFinty (Matrix.fromRows k p)):ValFinty k :=
  surjIff4.2 fun y =>
    let ⟨x, hx⟩ := surjIff4.1 h (Sum.elim y 0)
    ⟨x, (Sum.elim_eq_iff.1 ((arEqElim k p x).symm.trans hx)).1⟩
namespace SMS
variable {R:Type} [CommRing R] {M:SMS.{u} R}
/-- 用上确界定义isUnitGtElim -/
def Sub.isUnitGtElim {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ R) (U:κ → M.Sub Unit):M.Sub ρ :=
  Finset.univ.sup fun i => Sub.colImage (fun j => v j i) (U i)
/-- 将Sub.isUnitGtElim化为映射 -/
theorem Sub.sub17 {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ R) (U:κ → M.Sub Unit) :
    Sub.isUnitGtElim v U = (Sub.pi U).map fun j (p:Unit × κ) => v j p.2 :=
  Subtype.ext (((Sub.supId2L ..).trans (Finset.sup_univ_eq_iSup _)).trans (RelEdist.sms2 v U))
/-- 将映射写作Sub.isUnitGtElim值 -/
theorem Sub.algSm3 {ρ ρ' κ:Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p:Matrix ρ' ρ R)
    (v:Matrix ρ κ R) (U:κ → M.Sub Unit):(Sub.isUnitGtElim v U).map p = Sub.isUnitGtElim (p*v) U := by
  rw [Sub.sub17, Sub.sub17]
  exact Sub.hIdL ..
/-- 将映射写作Sub.isUnitGtElim值 -/
private theorem Sub.sub144 {ρ κ:Type} [Fintype ρ] [Fintype κ] (t:Matrix ρ (Unit × κ) R)
    (U:κ → M.Sub Unit):(Sub.pi U).map t = Sub.isUnitGtElim (Matrix.of fun r j => t r ((), j)) U :=
  (Sub.sub17 (Matrix.of fun r j => t r ((), j)) U).symm
end SMS
/-- 核对isUnitGtElim与上确界相等 -/
theorem FMS.sms7 {R:Type} [CommRing R] {M:FMS.{u} R} {ρ κ:Type} [Fintype ρ] [Fintype κ]
    (v:Matrix ρ κ R) (U:κ → M.Sub Unit) :
    (SMS.Sub.isUnitGtElim v U:M.Sub ρ) = ⨆ i, SMS.Sub.colImage (fun j => v j i) (U i) :=
  Finset.sup_univ_eq_iSup (β := M.Sub ρ) _
/-- 规定sm72的归纳类型 -/
inductive sm72 (R:Type) [CommRing R] (A:Type): ∀ (ι:Type) [Fintype ι], Type 1
  | gen (a:A):sm72 R A Unit
  | bot (ι:Type) [Fintype ι]:sm72 R A ι
  | inf {ι:Type} [Fintype ι] (w w':sm72 R A ι):sm72 R A ι
  | sup {ι:Type} [Fintype ι] (w w':sm72 R A ι):sm72 R A ι
  | map {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) (w:sm72 R A ι):sm72 R A κ
  | comap {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) (w:sm72 R A κ):sm72 R A ι
/-- 规定GenCases的归纳类型 -/
inductive GenCases (R:Type) [CommRing R] (A:Type): ∀ (ι:Type) [Fintype ι], Type 1
  | gen (a:A):GenCases R A Unit
  | dirSubmodules {ι κ:Type} [Fintype ι] [Fintype κ] (e:GenCases R A ι) (e':GenCases R A κ):GenCases R A (ι ⊕ κ)
  | map {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) (h:ValFinty t) (e:GenCases R A ι):GenCases R A κ
  | elimRows {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) (e:GenCases R A ι) (e':GenCases R A κ) :
      GenCases R A ι
variable {R:Type} [CommRing R] {A:Type}
/-- 逐分支定义eval -/
def sm72.eval {M:SMS.{u} R} (U:A → M.Sub Unit): ∀ {ι:Type} [Fintype ι], sm72 R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @sm72.bot _ _ _ _ _ => ⊥
  | _, _, @sm72.inf _ _ _ _ _ w w' => w.eval U ⊓ w'.eval U
  | _, _, @sm72.sup _ _ _ _ _ w w' => w.eval U ⊔ w'.eval U
  | _, _, @sm72.map _ _ _ _ _ _ _ t w => (w.eval U).map t
  | _, _, @sm72.comap _ _ _ _ _ _ _ t w => (w.eval U).comap t
/-- 逐分支定义eval -/
def GenCases.eval {M:SMS.{u} R} (U:A → M.Sub Unit): ∀ {ι:Type} [Fintype ι], GenCases R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @GenCases.dirSubmodules _ _ _ _ _ _ _ e e' => (e.eval U).directSum (e'.eval U)
  | _, _, @GenCases.map _ _ _ _ _ _ _ t _ e => (e.eval U).map t
  | _, _, @GenCases.elimRows _ _ _ _ _ _ _ t e e' => e.eval U ⊓ (e'.eval U).comap t
/-- 用存在性刻画GeneratedBy -/
theorem SMS.smsIffSm {M:SMS.{u} R} (U:A → M.Sub Unit) {ι:Type} [Fintype ι] (S:M.Sub ι) :
    SMS.GeneratedBy (Set.range U) ι S ↔ ∃ w:sm72 R A ι, w.eval U = S := by
  constructor
  · intro h
    induction h with
    | gen hU => obtain ⟨a, rfl⟩ := hU; exact ⟨.gen a, rfl⟩
    | bot ι => exact ⟨.bot ι, rfl⟩
    | inf _ _ a b => obtain ⟨w, rfl⟩ := a; obtain ⟨w', rfl⟩ := b; exact ⟨w.inf w', rfl⟩
    | sup _ _ a b => obtain ⟨w, rfl⟩ := a; obtain ⟨w', rfl⟩ := b; exact ⟨w.sup w', rfl⟩
    | map t _ a => obtain ⟨w, rfl⟩ := a; exact ⟨w.map t, rfl⟩
    | comap t _ a => obtain ⟨w, rfl⟩ := a; exact ⟨w.comap t, rfl⟩
  · rintro ⟨w, rfl⟩
    induction w with
    | gen a => exact .gen ⟨a, rfl⟩
    | bot ι => exact .bot ι
    | inf _ _ a b => exact a.inf b
    | sup _ _ a b => exact a.sup b
    | map t _ a => exact a.map t
    | comap t _ a => exact a.comap t
/-- 选取d实现w.eval U等式 -/
private theorem sm72.subEqEval5 {ι:Type} [Fintype ι] (w:sm72 R A ι): ∃ d:FromEval.MatCols R (Option A) ι,
    ∀ (M:SMS.{u} R) (U:A → M.Sub Unit), w.eval U = d.eval fun o => o.elim ⊤ U := by
  classical
  induction w with
  | gen a => exact ⟨.gen (some a), fun M U => by rw [FromEval.MatCols.gen9]; rfl⟩
  | bot ι => exact ⟨.numEqOne ι, fun M U => by rw [FromEval.MatCols.evalEqBot]; rfl⟩
  | inf _ _ a b =>
    obtain ⟨d, hd⟩ := a
    obtain ⟨d', hd'⟩ := b
    exact ⟨d.elimRows 1 d', fun M U => by rw [FromEval.MatCols.eval123, SMS.Sub.comapIffVal4, sm72.eval, hd, hd']⟩
  | sup _ _ a b =>
    obtain ⟨d, hd⟩ := a
    obtain ⟨d', hd'⟩ := b
    exact ⟨d.smEqTop d', fun M U => by rw [FromEval.MatCols.eval23, sm72.eval, hd, hd']⟩
  | map t _ a =>
    obtain ⟨d, hd⟩ := a
    exact ⟨d.map t, fun M U => by rw [FromEval.MatCols.eval17, sm72.eval, hd]⟩
  | comap t _ a =>
    obtain ⟨d, hd⟩ := a
    exact ⟨(FromEval.MatCols.pow none _).elimRows t d, fun M U => by
      rw [FromEval.MatCols.eval123, FromEval.MatCols.eval100, Option.elim_none, SMS.Sub.subEqTop3, top_inf_eq, sm72.eval, hd]⟩
/-- 归纳证使e.eval U与d.eval U相等 -/
private theorem GenCases.subEqEval5 {ι:Type} [Fintype ι] (e:GenCases R A ι): ∃ d:FromEval.MatCols R A ι, d.ValFinty ∧
    ∀ (M:SMS.{u} R) (U:A → M.Sub Unit), e.eval U = d.eval U := by
  induction e with
  | gen a => exact ⟨.gen a, FromEval.MatCols.genA7 a, fun M U => by rw [FromEval.MatCols.gen9]; rfl⟩
  | dirSubmodules _ _ a b =>
    obtain ⟨d, h, hd⟩ := a
    obtain ⟨d', h', hd'⟩ := b
    exact ⟨d.dirSubmodules d', h.dirSubmodules h', fun M U => by rw [FromEval.MatCols.dirEqEval, GenCases.eval, hd, hd']⟩
  | map t ht _ a =>
    obtain ⟨d, h, hd⟩ := a
    exact ⟨d.map t, h.map (surjIff4.1 ht), fun M U => by rw [FromEval.MatCols.eval17, GenCases.eval, hd]⟩
  | elimRows t _ _ a b =>
    obtain ⟨d, h, hd⟩ := a
    obtain ⟨d', h', hd'⟩ := b
    exact ⟨d.elimRows t d', h.elimRows t h', fun M U => by rw [FromEval.MatCols.eval123, GenCases.eval, hd, hd']⟩
/-- 选取矩阵实现w.eval U等式 -/
theorem sm72.subEqSubmSys {ι:Type} [Fintype ι] (w:sm72 R A ι) :
    ∃ (n m:ℕ) (a:Fin n → Option A) (k:Matrix (Fin m) (Unit × Fin n) R) (p:Matrix ι (Unit × Fin n) R),
      ∀ (M:SMS.{u} R) (U:A → M.Sub Unit),
        w.eval U = (SMS.Sub.pi (fun j => (a j).elim ⊤ U) ⊓ SMS.Sub.comap k ⊥).map p :=
  let ⟨d, hd⟩ := w.subEqEval5
  let ⟨n, m, a, k, p, _, h⟩ := d.subE9
  ⟨n, m, a, k, p, fun M U => (hd M U).trans (h M _)⟩
/-- 选取n满足ValFinty -/
theorem GenCases.subEqSubmSys {ι:Type} [Fintype ι] (e:GenCases R A ι) :
    ∃ (n m:ℕ) (a:Fin n → A) (k:Matrix (Fin m) (Unit × Fin n) R) (p:Matrix ι (Unit × Fin n) R),
      ValFinty (Matrix.fromRows k p) ∧ ∀ (M:SMS.{u} R) (U:A → M.Sub Unit),
        e.eval U = (SMS.Sub.pi (fun j => U (a j)) ⊓ SMS.Sub.comap k ⊥).map p :=
  let ⟨d, gEqInl, hd⟩ := e.subEqEval5
  let ⟨n, m, a, k, p, surj, h⟩ := d.subE9
  ⟨n, m, a, k, p, surjIff4.2 (surj gEqInl), fun M U => (hd M U).trans (h M U)⟩
/-- 选取矩阵实现FMS.rank等式 -/
theorem sm72.exMatSub {ι:Type} [Fintype ι] (w:sm72 R A ι) :
    ∃ (n m:ℕ) (a:Fin n → Option A) (v:Matrix (Fin m ⊕ ι) (Fin n) R) (v':Matrix (Fin m) (Fin n) R),
      ∀ (M:FMS.{u} R) (U:A → M.Sub Unit), FMS.rank (M := M) (w.eval U) =
        FMS.rank (M := M) (SMS.Sub.isUnitGtElim v fun j => (a j).elim ⊤ U) -
          FMS.rank (M := M) (SMS.Sub.isUnitGtElim v' fun j => (a j).elim ⊤ U) := by
  obtain ⟨n, m, a, k, p, h⟩ := w.subEqSubmSys
  refine ⟨n, m, a, .of fun r j => Matrix.fromRows k p r ((), j), .of fun r j => k r ((), j), fun M U => ?_⟩
  rw [h, FromEval.subEqMat, SMS.Sub.sub144, SMS.Sub.sub144]
/-- 化简证明tendstoGt9 -/
theorem sm72.tendstoGt9 {I:Type*} (l:Filter I) (M:I → FMS.{u} R) (U: ∀ i, A → (M i).Sub Unit)
    (N:FMS.{u} R) (V:A → N.Sub Unit)
    (h: ∀ {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ R) (a:κ → Option A),
      Tendsto (fun i => FMS.rank (M := M i) (SMS.Sub.isUnitGtElim v fun j => (a j).elim ⊤ (U i))) l
        (𝓝 (FMS.rank (M := N) (SMS.Sub.isUnitGtElim v fun j => (a j).elim ⊤ V))))
    {ι:Type} [Fintype ι] (w:sm72 R A ι) :
    Tendsto (fun i => FMS.rank (M := M i) (w.eval (U i))) l (𝓝 (FMS.rank (M := N) (w.eval V))) := by
  obtain ⟨n, m, a, v, v', e⟩ := sm72.exMatSub.{u} w
  simp only [e]
  exact (h v a).sub (h v' a)
/-- 选取l控制RLat.rkDist -/
theorem sm72.exSub6 {ι:Type} [Fintype ι] (w:sm72 R A ι): ∃ (l:List A), ∀ (M:FMS.{u} R)
    (U V:A → M.Sub Unit), RLat.rkDist (L := M.Sub ι) (w.eval U) (w.eval V) ≤
      (l.map fun a => RLat.rkDist (U a) (V a)).sum := by
  induction w with
  | gen a => exact ⟨[a], fun M U V => by simp [sm72.eval]⟩
  | bot ι => exact ⟨[], fun M U V => (RLat.valEqZero30 _).le⟩
  | inf w w' a b =>
    obtain ⟨l, h⟩ := a
    obtain ⟨l', h'⟩ := b
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    refine (RLat.relBd4 _ (w.eval V ⊓ w'.eval U) _).trans (add_le_add ((RLat.relLeAddLe ..).trans (h ..)) ?_)
    rw [sm72.eval, inf_comm, inf_comm (w.eval V)]
    exact (RLat.relLeAddLe ..).trans (h' ..)
  | sup w w' a b =>
    obtain ⟨l, h⟩ := a
    obtain ⟨l', h'⟩ := b
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    refine (RLat.relBd4 _ (w.eval V ⊔ w'.eval U) _).trans (add_le_add ((RLat.relLeAddLe2 ..).trans (h ..)) ?_)
    rw [sm72.eval, sup_comm, sup_comm (w.eval V)]
    exact (RLat.relLeAddLe2 ..).trans (h' ..)
  | map t _ a =>
    obtain ⟨l, h⟩ := a
    exact ⟨l, fun M U V => (FMS.subBd7 ..).trans (h ..)⟩
  | comap t _ a =>
    obtain ⟨l, h⟩ := a
    exact ⟨l, fun M U V => (FMS.comapSmBd ..).trans (h ..)⟩
/-- 比较isUnitGtElim第1个输入 -/
theorem subEqSubmSys3 {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℚ) :
    ∃ v':Matrix ρ κ ℤ, ∀ (M:SMS.{u} ℚ) (U:κ → M.Sub Unit), SMS.Sub.isUnitGtElim v U = SMS.Sub.isUnitGtElim (matZ ℚ v') U := by
  refine ⟨v.num, fun M U => ?_⟩
  have unit:IsUnit (v.den:ℚ)⁻¹ := (inv_ne_zero (Nat.cast_ne_zero.2 v.den_ne_zero)).isUnit
  rw [SMS.Sub.sub17, SMS.Sub.sub17, ← SMS.Sub.smulSmulEq unit (fun j p => matZ ℚ v.num j _)]
  congr 1
  funext j p
  exact (congrFun₂ v.inv_denom_smul_num j p.2).symm
namespace LatSys
variable (N:LatSys.{u} R)
/-- 推出S.map t∈N.L κ -/
private theorem matIffMemMem {ι κ:Type} [Fintype ι] [Fintype κ] {t:Matrix κ ι R} (h:ValFinty t)
    {S:N.toSMS.Sub ι} (hS:S ∈ N.L ι):S.map t ∈ N.L κ := by
  classical
  obtain ⟨s, hs⟩ := matIff26.1 h
  exact (N.map_mem' t s hs).1 S hS
/-- 对e归纳得e.eval U∈N.L ι -/
theorem evalBd2 {U:A → N.toSMS.Sub Unit} (hU: ∀ a, U a ∈ N.L Unit) {ι:Type} [Fintype ι]
    (e:GenCases R A ι):e.eval U ∈ N.L ι := by
  induction e with
  | gen a => exact hU a
  | dirSubmodules _ _ a b => exact N.directSum_mem _ a _ b
  | map t ht _ a => exact N.matIffMemMem ht a
  | elimRows t _ _ a b => exact N.inf_comap_mem t _ a _ b
/-- 化简证isUnitGtElim属于N.L ρ -/
theorem smsMem {ρ κ:Type} [Fintype ρ] [Fintype κ] {v:Matrix ρ κ R} (hvAux:ValFinty v)
    {U:κ → N.toSMS.Sub Unit} (hU: ∀ i, U i ∈ N.L Unit):SMS.Sub.isUnitGtElim v U ∈ N.L ρ := by
  obtain ⟨s, hs⟩ := hvAux
  rw [SMS.Sub.sub17]
  refine N.matIffMemMem (t := .of fun r p => v r p.2) ⟨.of fun p r => s p.2 r, fun r r' => ?_⟩ (comapMem hU)
  simpa [Matrix.mul_apply, Fintype.sum_prod_type] using hs r r'
/-- 要求存在e控制和 -/
def GeneralPositionA (U:A → N.toSMS.Sub Unit):Prop :=
  (∀ a, U a ∈ N.L Unit) ∧ ∀ (ι:Type) [Fintype ι], ∀ S ∈ N.L ι, ∀ ε:ℝ≥0∞, 0 < ε →
    ∃ e:GenCases R A ι, N.rel S (e.eval U)+N.rel (e.eval U) S < ε
end LatSys
/-- 选取n满足ValFinty -/
theorem GenCases.subEqIntE {ι:Type} [Fintype ι] (e:GenCases R A ι) :
    ∃ (n m:ℕ) (a:Fin n → A) (v:Matrix (Fin m ⊕ ι) (Fin n) R) (v':Matrix (Fin m) (Fin n) R),
      ValFinty v ∧ ValFinty v' ∧ ∀ (N:LatSys.{u} R) (U:A → N.toSMS.Sub Unit), (∀ a, U a ∈ N.L Unit) →
        N.logIdx (e.eval U) = N.logIdx (SMS.Sub.isUnitGtElim v fun j => U (a j))-N.logIdx (SMS.Sub.isUnitGtElim v' fun j => U (a j)) := by
  obtain ⟨n, m, a, k, p, gEqInl, h⟩ := e.subEqSubmSys
  refine ⟨n, m, a, _, _, gEqInl.detNeZero2, gEqInl.logLeRk3.detNeZero2, fun N U hU => ?_⟩
  rw [h, FromEval.int21 N _ k p (N.matIffMemMem gEqInl (LatSys.comapMem fun j => hU (a j))),
    SMS.Sub.sub144, SMS.Sub.sub144]
/-- 改写证N'.logIdx对积的封闭性 -/
theorem GenCases.int7 (N N':LatSys.{u} R) (U:A → N.toSMS.Sub Unit) (U':A → N'.toSMS.Sub Unit)
    (hU: ∀ a, U a ∈ N.L Unit) (hU': ∀ a, U' a ∈ N'.L Unit) (c:ℝ≥0)
    (h: ∀ {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ R) (a:κ → A), ValFinty v →
      N'.logIdx (SMS.Sub.isUnitGtElim v fun j => U' (a j)) = c*N.logIdx (SMS.Sub.isUnitGtElim v fun j => U (a j)))
    {ι:Type} [Fintype ι] (e e':GenCases R A ι):N'.logIdx (e.eval U') = c*N.logIdx (e.eval U) ∧
      N'.rel (e.eval U') (e'.eval U') = c*N.rel (e.eval U) (e'.eval U) := by
  classical
  have intE: ∀ e:GenCases R A ι, N'.logIdx (e.eval U') = c*N.logIdx (e.eval U) := fun e => by
    obtain ⟨n, m, a, v, v', hvAux, hv', value⟩ := e.subEqIntE
    rw [value N U hU, value N' U' hU', h v a hvAux, h v' a hv', mul_sub]
  have rel: ∀ (P:LatSys.{u} R) (V:A → P.toSMS.Sub Unit), (∀ a, V a ∈ P.L Unit) → P.rel (e.eval V) (e'.eval V) =
      ENNReal.ofReal (P.logIdx (e.eval V)-P.logIdx ((e.elimRows 1 e').eval V)) := fun P V hV => by
    rw [GenCases.eval, SMS.Sub.comapIffVal4]
    exact LatSys.relEqReal2 ⟨_, P.evalBd2 hV e⟩ ⟨_, P.evalBd2 hV e'⟩
  refine ⟨intE e, ?_⟩
  rw [rel N U hU, rel N' U' hU', intE, intE, ← mul_sub, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
end APF
end
end

/- P.M52314 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
/-- CSys含C及L_le_C -/
structure CSys extends LatSys.{0} ℤ where
  C: ∀ (ι:Type) [Fintype ι], Sublattice (toSMS.Sub ι)
  L_le_C: ∀ ι [Fintype ι], L ι ≤ C ι
  bot_mem': ∀ ι [Fintype ι], ⊥ ∈ C ι
  map_mem_C: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι ℤ), ∀ S ∈ C ι, S.map t ∈ C κ
  inf_comap_mem_C: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι ℤ), ∀ S ∈ C ι, ∀ T ∈ C κ, S ⊓ T.comap t ∈ C ι
  directSum_mem_C: ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ C ι, ∀ T ∈ C κ, S.directSum T ∈ C (ι ⊕ κ)
  scale:ℝ → ∀ {ι:Type} [Fintype ι], toSMS.Sub ι → toSMS.Sub ι
  scaleC: ∀ t {ι} [Fintype ι], ∀ S ∈ C ι, scale t S ∈ C ι
  scale_eq_shift_neg: ∀ t {ι} [Fintype ι] (A:L ι), scale t A.1 = (shift (-t) ι A).1
  scale_le: ∀ t, 0 ≤ t → ∀ {ι} [Fintype ι], ∀ S ∈ C ι, scale t S ≤ S
  scale_sup_scale: ∀ t φ {ι} [Fintype ι], ∀ S ∈ C ι, scale t S ⊔ scale φ (o.pow ι) = scale t (S ⊔ scale (φ-t) (o.pow ι))
  sup_scale_mem_L: ∀ φ {ι} [Fintype ι], ∀ S ∈ C ι, S ⊔ scale φ (o.pow ι) ∈ L ι
  rel_eq_iSup_rel_sup_scale: ∀ {ι} [Fintype ι], ∀ S ∈ C ι, ∀ T ∈ C ι,
    rel S T = ⨆ φ:ℕ, rel (S ⊔ T ⊔ scale φ (o.pow ι)) (T ⊔ scale φ (o.pow ι))
  limit: ∀ {ι} [Fintype ι] (S:ℕ → toSMS.Sub ι), (∀ n, S n ∈ L ι) →
    (∀ n, S n = S (n+1) ⊔ scale n (o.pow ι)) → ∃ T ∈ C ι, ∀ n:ℕ, T ⊔ scale n (o.pow ι) = S n
  tails: ∀ {ι} [Fintype ι], ∀ A ∈ L ι, Tendsto (fun φ:ℝ =>
    rel A (scale (-φ) (o.pow ι))+rel (scale φ (o.pow ι)) A) atTop (𝓝 0)
namespace CSys
variable (T:CSys) {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 取Sub为T.toSMS.Sub ι -/
abbrev Sub (ι:Type) := T.toSMS.Sub ι
/-- 取X为T.toLatSys.X -/
abbrev X := T.toLatSys.X
/-- 把交化为缩放 -/
def IsPure (S:T.toSMS.Sub ι):Prop :=
  S ∈ T.C ι ∧ S ≤ T.o.pow ι ∧ ∀ t, 0 ≤ t → S ⊓ T.scale t (T.o.pow ι) = T.scale t S
/-- 用实数值定义locRank -/
def locRank (S:T.toSMS.Sub ι):ℝ := (T.rel S (T.scale 1 (T.o.pow ι))).toReal
/-- 用差定义comapNe -/
def comapNe (S S':T.toSMS.Sub ι):ℝ := (T.rel S S').toReal-(T.rel S' S).toReal
/-- 用并定义subA -/
def subA (φ:ℝ) (S:T.Sub ι):T.Sub ι := S ⊔ T.scale φ (T.o.pow ι)
/-- 用实数值定义normLeN -/
def normLeN (S:T.Sub ι) (φ:ℝ):ℝ := (T.rel S (T.scale φ (T.o.pow ι))).toReal
/-- 要求B≤S -/
def Sub4 (s:Set (T.Sub ι)) (S:T.Sub ι):Prop :=
  S ∈ T.C ι ∧ (∀ A ∈ s, S ≤ A) ∧ ∀ B ∈ T.C ι, (∀ A ∈ s, B ≤ A) → B ≤ S
/-- 要求S≤B -/
def SubSub (s:Set (T.Sub ι)) (S:T.Sub ι):Prop :=
  S ∈ T.C ι ∧ (∀ A ∈ s, A ≤ S) ∧ ∀ B ∈ T.C ι, (∀ A ∈ s, A ≤ B) → S ≤ B
open Classical in
/-- 按条件分段定义sub56 -/
def sub56 (s:Set (T.Sub ι)):T.Sub ι := if h: ∃ S, T.Sub4 s S then h.choose else ⊥
open Classical in
/-- 按条件分段定义sub81 -/
def sub81 (s:Set (T.Sub ι)):T.Sub ι := if h: ∃ S, T.SubSub s S then h.choose else ⊥
/-- 由T.sub81构造inrBd -/
def inrBd (S:T.Sub ι):T.Sub ι := T.sub81 (Set.range fun t:ℝ≥0 => T.o.pow ι ⊓ T.scale (-t) S)
/-- 将SMS.Sub.map化为缩放 -/
def SMSSub (ℓ:ℕ):Prop := ∀ {ι:Type} [Fintype ι] [DecidableEq ι], ∀ S ∈ T.C ι, ∀ q:ℤ, q ≠ 0 →
  SMS.Sub.map (q • (1:Matrix ι ι ℤ)) S = T.scale (padicValInt ℓ q) S
/-- 将映射写作S值 -/
def SMSSub2:Prop := ∀ {ι:Type} [Fintype ι] [DecidableEq ι], ∀ S ∈ T.C ι, ∀ q:ℤ, q ≠ 0 →
  SMS.Sub.map (q • (1:Matrix ι ι ℤ)) S = S
end CSys
end APF
end
end

/- P.M65676 -/
section
open Filter Topology
open scoped ENNReal
noncomputable section
namespace APF.StrictSupLeSupRight
open CSys
variable {T:CSys} {ι κ:Type} [Fintype ι] [Fintype κ] {S S':T.Sub ι}
/-- 核对T.scale t S与T.shift相等 -/
theorem shift9 (t:ℝ) (hS:S ∈ T.L ι):T.scale t S = (T.shift (-t) ι ⟨S, hS⟩).1 := T.scale_eq_shift_neg t ⟨S, hS⟩
/-- 改写得T.scale t S∈T.L ι -/
theorem hSTendstoMem (t:ℝ) (hS:S ∈ T.L ι):T.scale t S ∈ T.L ι := by
  rw [shift9 t hS]
  exact Subtype.prop _
/-- 把scale的加法改为迭代 -/
theorem add191 (s t:ℝ) (hS:S ∈ T.L ι):T.scale (s+t) S = T.scale s (T.scale t S) := by
  rw [shift9 _ hS, shift9 t hS, T.scale_eq_shift_neg, neg_add, T.shift_add]
/-- 改写得T.scale 0 S=S -/
theorem sE23 (hS:S ∈ T.L ι):T.scale 0 S = S := by
  have h:T.shift 0 ι ⟨S, hS⟩ = ⟨S, hS⟩ := (T.shift 0 ι).injective (by rw [← T.shift_add, add_zero])
  rw [shift9 _ hS, neg_zero, h]
/-- 改写得T.scale t S≤T.scale t S' -/
theorem shiftIdHSLe (t:ℝ) (hS:S ∈ T.L ι) (hS':S' ∈ T.L ι) (h:S ≤ S'):T.scale t S ≤ T.scale t S' := by
  rw [shift9 t hS, shift9 t hS']
  exact (T.shift (-t) ι).monotone (show (⟨S, hS⟩:T.L ι) ≤ ⟨S', hS'⟩ from h)
/-- 改写证缩放保持T.rel -/
theorem rel47 (t:ℝ) (hS:S ∈ T.L ι) (hS':S' ∈ T.L ι):T.rel (T.scale t S) (T.scale t S') = T.rel S S' := by
  rw [shift9 t hS, shift9 t hS', T.rel_shift_shift]
/-- 证明scale保持并 -/
theorem shiftMatEq (t:ℝ) (g:Matrix κ ι ℤ) (hS:S ∈ T.L ι) {B:T.Sub κ} (hB:B ∈ T.L κ) :
    T.scale t (S.map g ⊔ B) = (T.scale t S).map g ⊔ T.scale t B := by
  rw [shift9 t (T.map_sup_mem g S hS B hB), shift9 t hS, shift9 t hB]
  exact T.shift_map_sup (-t) g ⟨S, hS⟩ ⟨B, hB⟩
/-- 缩放属于T.L ι -/
theorem hSMem2 (φ:ℝ):T.scale φ (T.o.pow ι) ∈ T.L ι := hSTendstoMem φ (T.pow_mem ι)
/-- 改写证合并两次scale运算 -/
theorem add61 (t φ:ℝ):T.scale t (T.scale (φ-t) (T.o.pow ι)) = T.scale φ (T.o.pow ι) := by
  rw [← add191 _ _ (T.pow_mem ι), add_sub_cancel]
/-- 比较scale在φ'和φ处 -/
theorem subBdLe {φ φ':ℝ} (h:φ ≤ φ'):T.scale φ' (T.o.pow ι) ≤ T.scale φ (T.o.pow ι) := by
  rw [← add61 (φ'-φ) φ', sub_sub_cancel]
  exact T.scale_le _ (sub_nonneg.2 h) _ (T.L_le_C ι (hSMem2 φ))
/-- 用缩放控制映射 -/
theorem supEqRightSubmSysLe (φ:ℝ) (g:Matrix κ ι ℤ):(T.scale φ (T.o.pow ι)).map g ≤ T.scale φ (T.o.pow κ) := by
  have h := shiftMatEq φ g (T.pow_mem ι) (T.pow_mem κ)
  rw [sup_eq_right.2 (SMS.Sub.arMemLe g T.o)] at h
  exact le_sup_left.trans h.ge
/-- 推出T.subA φ S∈T.L ι -/
theorem hSMem (φ:ℝ) (hS:S ∈ T.C ι):T.subA φ S ∈ T.L ι := T.sup_scale_mem_L φ S hS
/-- 子模系中有S≤T.subA φ S -/
theorem admReflLe (φ:ℝ) (S:T.Sub ι):S ≤ T.subA φ S := le_sup_left
/-- 用T.subA φ S控制缩放 -/
theorem leSupRightLe4 (φ:ℝ) (S:T.Sub ι):T.scale φ (T.o.pow ι) ≤ T.subA φ S := le_sup_right
/-- 比较subA在S和S'处 -/
theorem supLeSupRightLe (φ:ℝ) (h:S ≤ S'):T.subA φ S ≤ T.subA φ S' := sup_le_sup_right h _
/-- 比较subA在φ'和φ处 -/
theorem shiftMonotoneLe {φ φ':ℝ} (h:φ ≤ φ') (S:T.Sub ι):T.subA φ' S ≤ T.subA φ S := sup_le_sup_left (subBdLe h) _
/-- 将subA值化为T.subA φ S -/
theorem supSupEqRightEq2 {φ φ':ℝ} (h:φ ≤ φ') (S:T.Sub ι):T.subA φ (T.subA φ' S) = T.subA φ S := by
  rw [subA, subA, subA, sup_assoc, sup_eq_right.2 (subBdLe h)]
/-- subA与缩放换序 -/
theorem sub22 (t φ:ℝ) (hS:S ∈ T.C ι):T.subA φ (T.scale t S) = T.scale t (T.subA (φ-t) S) := T.scale_sup_scale t φ S hS
/-- 将T.subA化为并 -/
theorem monotoneSubmSysEq (φ:ℝ) (g:Matrix κ ι ℤ) (S:T.Sub ι) :
    T.subA φ (S.map g) = (T.subA φ S).map g ⊔ T.scale φ (T.o.pow κ) := by
  rw [subA, subA, SMS.Sub.subSubmodules, sup_assoc, sup_eq_right.2 (supEqRightSubmSysLe φ g)]
/-- 把T.rel S S'化为上确界 -/
theorem rel25 (hS:S ∈ T.C ι) (hS':S' ∈ T.C ι) :
    T.rel S S' = ⨆ n:ℕ, T.rel (T.subA n S) (T.subA n S') := by
  rw [T.rel_eq_iSup_rel_sup_scale S hS S' hS']
  refine iSup_congr fun n => ?_
  rw [← T.toMSys.relE (T.subA n S), subA, subA, ← sup_sup_distrib_right]
/-- 改写证函数单调 -/
theorem monotoneGtRel (S S':T.Sub ι):Monotone fun φ:ℝ => T.rel (T.subA φ S) (T.subA φ S') := fun φ φ' h => by
  have := T.toMSys.relLeReal (T.subA φ' S) (T.subA φ' S') (T.scale φ (T.o.pow ι))
  change T.rel (T.subA φ (T.subA φ' S)) (T.subA φ (T.subA φ' S')) ≤ _ at this
  rwa [supSupEqRightEq2 h, supSupEqRightEq2 h] at this
/-- 改写得S≤S' -/
theorem sBd (hS:S ∈ T.C ι) (hS':S' ∈ T.C ι) (h: ∀ n:ℕ, S ≤ T.subA n S'):S ≤ S' := by
  refine T.strict ?_
  rw [rel25 hS hS', ENNReal.iSup_eq_zero]
  exact fun n => T.rel_eq_zero_of_le (sup_le (h n) (leSupRightLe4 _ _))
/-- 双向比较得S=S' -/
theorem sE16 (hS:S ∈ T.C ι) (hS':S' ∈ T.C ι) (h: ∀ φ:ℝ, T.subA φ S = T.subA φ S'):S = S' :=
  le_antisymm (sBd hS hS' fun n => (admReflLe _ S).trans (h n).le)
    (sBd hS' hS fun n => (admReflLe _ S').trans (h n).ge)
end APF.StrictSupLeSupRight
end
end

/- P.M72382 -/
section
open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.StrictSupLeSupRight
open CSys
variable {T:CSys} {ι:Type} [Fintype ι] {S U X Y:T.Sub ι} {A B:ℕ → T.Sub ι}
/-- 子模系中有X≤Y -/
theorem xLeY3 (h:Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (hX: ∀ n, X ≤ A n)
    (hY: ∀ n, B n ≤ Y):X ≤ Y :=
  T.strict <| le_zero_iff.1 <| ge_of_tendsto' h fun n =>
    (T.toMSys.relBd3 (hX n) Y).trans (T.toMSys.relBd _ (hY n))
/-- 子模系中极限为零 -/
theorem tendstoGtRel19 (h:Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (X:T.Sub ι) :
    Tendsto (fun n => T.rel (A n ⊔ X) (B n ⊔ X)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun _ => T.toMSys.relLeReal _ _ _
/-- 选取B控制B -/
theorem tendstoBd16 (hA: ∀ n, A n ∈ T.L ι) (anti:Antitone A) {c:ℝ≥0∞} (hc:c ≠ ∞)
    (bdd: ∀ n, T.rel (A 0) (A n) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, B ≤ A n) ∧ Tendsto (fun n => T.rel (A n) B) atTop (𝓝 0) := by
  obtain ⟨B, h₀, hB⟩ := T.complete.down A anti (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h₀, add_zero] using hB), fun n => T.strict (h₀ n), hB⟩
/-- 选取B控制A n -/
theorem tendstoBd18 (hA: ∀ n, A n ∈ T.L ι) (mono:Monotone A) {c:ℝ≥0∞} (hc:c ≠ ∞)
    (bdd: ∀ n, T.rel (A n) (A 0) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, A n ≤ B) ∧ Tendsto (fun n => T.rel B (A n)) atTop (𝓝 0) := by
  obtain ⟨B, h₀, hB⟩ := T.complete.up A mono (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h₀, zero_add] using hB), fun n => T.strict (h₀ n), hB⟩
/-- 子模系中T.rel与∞不等 -/
theorem relNe4 (φ:ℝ) (hS:S ∈ T.C ι):T.rel (T.subA φ S) (T.scale φ (T.o.pow ι)) ≠ ∞ :=
  LatSys.relNe (N := T.toLatSys) ⟨_, hSMem φ hS⟩ ⟨_, hSMem2 φ⟩
/-- 将并写作T.subA值 -/
theorem add608 (n:ℕ) (S:T.Sub ι):T.subA (n+1:ℕ) S ⊔ T.scale n (T.o.pow ι) = T.subA n S :=
  supSupEqRightEq2 (Nat.cast_le.2 n.le_succ) S
/-- 选取S控制T.subA n S -/
theorem tendstoBd22 (hA: ∀ k, A k ∈ T.C ι) (anti:Antitone A): ∃ S ∈ T.C ι, ∀ n:ℕ,
    (∀ k, T.subA n S ≤ T.subA n (A k)) ∧ Tendsto (fun k => T.rel (T.subA n (A k)) (T.subA n S)) atTop (𝓝 0) := by
  choose B mem le lim using fun n:ℕ => tendstoBd16 (A := fun k => T.subA n (A k))
    (fun k => hSMem n (hA k)) (fun k k' h => supLeSupRightLe n (anti h)) (relNe4 n (hA 0))
    fun k => T.toMSys.relBd _ (leSupRightLe4 n _)
  obtain ⟨S, hS, e⟩ := T.limit B mem fun n => le_antisymm
    (xLeY3 (tendstoGtRel19 (lim (n+1)) _) (fun k => (le n k).trans (add608 n _).ge) fun _ => le_rfl)
    (xLeY3 (lim n) (fun k => (sup_le_sup_right (le (n+1) k) _).trans (add608 n _).le)
      fun _ => le_rfl)
  refine ⟨S, hS, fun n => ?_⟩
  rw [show T.subA n S = B n from e n]
  exact ⟨le n, lim n⟩
/-- 选取S控制T.subA -/
theorem tendstoBd25 (hA: ∀ k, A k ∈ T.C ι) (mono:Monotone A) (hU:U ∈ T.C ι) (hAU: ∀ k, A k ≤ U) :
    ∃ S ∈ T.C ι, ∀ n:ℕ,
      (∀ k, T.subA n (A k) ≤ T.subA n S) ∧ Tendsto (fun k => T.rel (T.subA n S) (T.subA n (A k))) atTop (𝓝 0) := by
  choose B mem le lim using fun n:ℕ => tendstoBd18 (A := fun k => T.subA n (A k))
    (fun k => hSMem n (hA k)) (fun k k' h => supLeSupRightLe n (mono h)) (relNe4 n hU)
    fun k => (T.toMSys.relBd3 (supLeSupRightLe n (hAU k)) _).trans
      (T.toMSys.relBd _ (leSupRightLe4 n _))
  obtain ⟨S, hS, e⟩ := T.limit B mem fun n => le_antisymm
    (xLeY3 (lim n) (fun _ => le_rfl)
      fun k => (add608 n _).ge.trans (sup_le_sup_right (le (n+1) k) _))
    (xLeY3 (tendstoGtRel19 (lim (n+1)) _) (fun _ => le_rfl) fun k => (add608 n _).le.trans (le n k))
  refine ⟨S, hS, fun n => ?_⟩
  rw [show T.subA n S = B n from e n]
  exact ⟨le n, lim n⟩
/-- 改写证双向比较得T.sub56 s=S -/
theorem sE39 {s:Set (T.Sub ι)} (h:T.Sub4 s S):T.sub56 s = S := by
  have ex: ∃ S, T.Sub4 s S := ⟨S, h⟩
  have h' := ex.choose_spec
  rw [sub56, dite_eq_left ex]
  exact le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)
/-- 改写证双向比较得T.sub81 s=S -/
theorem sE25 {s:Set (T.Sub ι)} (h:T.SubSub s S):T.sub81 s = S := by
  have ex: ∃ S, T.SubSub s S := ⟨S, h⟩
  have h' := ex.choose_spec
  rw [sub81, dite_eq_left ex]
  exact le_antisymm (h'.2.2 _ h.1 h.2.1) (h.2.2 _ h'.1 h'.2.1)
/-- 选取S满足Tendsto -/
theorem subGtRel {A:ℝ → T.Sub ι} (hA: ∀ t, A t ∈ T.C ι) (anti:Antitone A) :
    ∃ S, T.Sub4 (Set.range A) S ∧ ∀ φ, Tendsto (fun t => T.rel (A t) (T.subA φ S)) atTop (𝓝 0) := by
  obtain ⟨S, hS, h⟩ := tendstoBd22 (A := fun k => A k) (fun k => hA k)
    fun k k' hk => anti (Nat.cast_le.2 hk)
  refine ⟨S, ⟨hS, Set.forall_mem_range.2 fun t => sBd hS (hA t) fun n => ?_,
    fun B hB le => sBd hB hS fun n => ?_⟩, fun φ => ?_⟩
  · exact (admReflLe n S).trans (((h n).1 ⌈t⌉₊).trans (supLeSupRightLe n (anti (Nat.le_ceil t))))
  · exact xLeY3 (h n).2 (fun k => (le _ ⟨k, rfl⟩).trans (admReflLe n _)) fun _ => le_rfl
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((h ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact (T.toMSys.relBd3 ((anti (Nat.floor_le ht)).trans (admReflLe _ _)) _).trans
      (T.toMSys.relBd _ (shiftMonotoneLe (Nat.le_ceil φ) S))
/-- 选取S满足T.SubSub -/
theorem rangeGtRel3 {A:ℝ≥0 → T.Sub ι} (hA: ∀ t, A t ∈ T.C ι) (mono:Monotone A) (hU:U ∈ T.C ι)
    (hAU: ∀ t, A t ≤ U) :
    ∃ S, T.SubSub (Set.range A) S ∧ ∀ φ, Tendsto (fun t => T.rel S (T.subA φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, h⟩ := tendstoBd25 (A := fun k => A k) (fun k => hA k)
    (fun k k' hk => mono (Nat.cast_le.2 hk)) hU fun k => hAU k
  refine ⟨S, ⟨hS, Set.forall_mem_range.2 fun t => sBd (hA t) hS fun n => ?_,
    fun B hB le => sBd hS hB fun n => ?_⟩, fun φ => ?_⟩
  · exact ((mono (Nat.le_ceil t)).trans (admReflLe n _)).trans ((h n).1 ⌈t⌉₊)
  · exact xLeY3 (h n).2 (fun _ => admReflLe n S) fun k => supLeSupRightLe n (le _ ⟨k, rfl⟩)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((h ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (fun _ => zero_le) fun t => ?_
    exact (T.toMSys.relBd3 (admReflLe _ S) _).trans (T.toMSys.relBd _
      ((shiftMonotoneLe (Nat.le_ceil φ) _).trans (supLeSupRightLe φ (mono (Nat.floor_le zero_le)))))
/-- 推出T.rel S (T.o.pow ι)≠∞ -/
theorem relNe3 (hS:S ∈ T.C ι):T.rel S (T.o.pow ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (hSMem 0 hS)).1 (T.toMSys.relBd3 (admReflLe 0 S) _)
/-- 改写证双向比较得S∈T.L ι -/
theorem sMem11 (hS:S ∈ T.C ι) (h:T.rel (T.o.pow ι) S ≠ ∞):S ∈ T.L ι := by
  obtain ⟨B, hB, le, lim⟩ := tendstoBd16 (A := fun n => T.subA n S) (fun n => hSMem n hS)
    (fun n n' hn => shiftMonotoneLe (Nat.cast_le.2 hn) S) (ENNReal.add_ne_top.2 ⟨(T.fin _ (hSMem (0:ℕ) hS)).1, h⟩)
    fun n => (T.relBd2 _ (T.o.pow ι) _).trans
      (add_le_add_right (T.toMSys.relBd _ (admReflLe n S)) _)
  rwa [le_antisymm (xLeY3 lim (fun n => admReflLe n S) fun _ => le_rfl) (sBd (T.L_le_C ι hB) hS le)]
end APF.StrictSupLeSupRight
end
end

/- P.M35134 -/
section
noncomputable section
namespace APF
namespace InfRows
open SMS SMS.Sub Matrix
universe u
section Calculus
variable {R:Type} [CommRing R] {M:SMS.{u} R} {ι κ μ ι' κ':Type}
/-- 用外延性得matZ ℤ t=t -/
theorem tId6 (t:Matrix κ ι ℤ):matZ ℤ t = t := by ext; simp
/-- 子模系中matZ为一 -/
theorem matEqOne10 [DecidableEq ι]:matZ R (1:Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
/-- 子模系中matZ为零 -/
theorem matEqZero103:matZ R (0:Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
/-- 用外延性得matZ R (-t)=-matZ R t -/
theorem selSelEq (t:Matrix κ ι ℤ):matZ R (-t) = -matZ R t := by ext; simp
/-- 推出matZ R (selA ℤ f)=selA R f -/
theorem sel2 (f:κ → ι):matZ R (selA ℤ f) = selA R f := mulLin2 (Int.castRingHom R) f
/-- 证明matZ保持乘法 -/
theorem mul45 [Fintype κ] (s:Matrix μ κ ℤ) (t:Matrix κ ι ℤ):matZ R (s*t) = matZ R s*matZ R t :=
  Matrix.map_mul (f := Int.castRingHom R)
/-- matZ与fromRows换序 -/
theorem fromRows4 (s:Matrix κ ι ℤ) (t:Matrix μ ι ℤ) :
    matZ R (fromRows s t) = fromRows (matZ R s) (matZ R t) := fromRows_map ..
/-- matZ与fromCols换序 -/
theorem mat406 (s:Matrix ι κ ℤ) (t:Matrix ι μ ℤ) :
    matZ R (fromCols s t) = fromCols (matZ R s) (matZ R t) := fromCols_map ..
/-- 改写证matZ与fromBlocks换序 -/
theorem fromBlocks14 (s:Matrix κ ι ℤ) (t:Matrix κ' ι' ℤ) :
    matZ R (fromBlocks s 0 0 t) = fromBlocks (matZ R s) 0 0 (matZ R t) := by
  rw [matZ, fromBlocks_map, Matrix.map_zero _ Int.cast_zero, Matrix.map_zero _ Int.cast_zero]
/-- 选取c满足IsUnit -/
theorem isUnit4 [Fintype ι] [Fintype κ] (t:Matrix κ ι ℚ) :
    ∃ (c:ℚ) (t':Matrix κ ι ℤ), IsUnit c ∧ t = c • matZ ℚ t' :=
  ⟨(t.den:ℚ)⁻¹, t.num, (inv_ne_zero (Nat.cast_ne_zero.2 t.den_ne_zero)).isUnit, t.inv_denom_smul_num.symm⟩
variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']
/-- 将comap的底元值化为comap -/
theorem sub33 (s:Matrix κ ι R) (t:Matrix μ ι R) :
    comap (fromRows s t) (⊥ : M.Sub (κ ⊕ μ)) = comap s ⊥ ⊓ comap t ⊥ :=
  aEqB fun x => by simp [arEqElim, funext_iff]
/-- 推出isUnitGtElim v U≤V.pow ι -/
theorem supLeLe (v:Matrix ι κ R) {U:κ → M.Sub Unit} {V:M.Sub Unit} (h: ∀ i, U i ≤ V) :
    isUnitGtElim v U ≤ V.pow ι :=
  Finset.sup_le fun i _ => (monoE _ ((h i).trans (nId V).ge)).trans (arMemLe _ V)
/-- 按定义，将isUnitGtElim化为并 -/
theorem matEqInl (v:Matrix ι κ R) (v':Matrix ι κ' R) (U:κ → M.Sub Unit) (U':κ' → M.Sub Unit) :
    isUnitGtElim (fromCols v v') (Sum.elim U U') = isUnitGtElim v U ⊔ isUnitGtElim v' U' := by
  refine eq_of_forall_ge_iff fun B => ?_
  simp only [isUnitGtElim, Finset.sup_le_iff, Finset.mem_univ, forall_true_left, Sum.forall, sup_le_iff]
  rfl
/-- 把isUnitGtElim化为直和 -/
theorem fromEqSubmodules2 (v:Matrix ι κ R) (v':Matrix ι' κ' R) (U:κ → M.Sub Unit) (U':κ' → M.Sub Unit) :
    isUnitGtElim (fromBlocks v 0 0 v') (Sum.elim U U') = (isUnitGtElim v U).directSum (isUnitGtElim v' U') := by
  classical
  have e:(1:Matrix (ι ⊕ ι') (ι ⊕ ι') R) = fromCols (fromRows 1 0) (fromRows 0 1) := by
    rw [fromCols_fromRows_eq_fromBlocks, fromBlocks_one]
  rw [← Sub.matEqS (Sub.directSum _ _), e, directSumSubmsId, algSm3, algSm3, ← matEqInl, fromRows_mul, fromRows_mul,
    fromCols_fromRows_eq_fromBlocks]
  simp only [Matrix.one_mul, Matrix.zero_mul]
/-- 把Sub.pi U化为isUnitGtElim -/
theorem subEqSel (U:κ → M.Sub Unit):Sub.pi U = isUnitGtElim (selA R Prod.snd) U := by
  classical
  have e:(fun j p:Unit × κ => selA R Prod.snd j p.2) = (1:Matrix (Unit × κ) (Unit × κ) R) := by
    ext j p
    simp [selA, Matrix.one_apply, Prod.ext_iff, eq_comm]
  rw [sub17, e, Sub.matEqS]
/-- 按定义，把映射化为交 -/
theorem dirEqComap5 (X:M.Sub ι) (X':M.Sub ι') (k:Matrix κ ι R) (k':Matrix κ' ι' R) (p:Matrix μ ι R)
    (p':Matrix μ ι' R) :
    (X.directSum X' ⊓ comap (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) ⊥).map (fromCols p 0) =
      (X ⊓ comap k ⊥).map p ⊓ (X' ⊓ comap k' ⊥).map p' := by
  refine aEqB fun y => ?_
  have elim: ∀ (a:κ → M.W) (b:κ' → M.W), Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := fun a b => by simp [funext_iff]
  simp only [sub33, specIffTop, iffIff, dirIffInl, sysActIff, subIff3, arEqElim2, arAct6, arEqZero,
    arAct11, add_zero, zero_add, add_neg_eq_zero, elim]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, ⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, ⟨h, hk⟩, rfl⟩, _, ⟨h', hk'⟩, e.symm⟩
  · rintro ⟨⟨x, ⟨h, hk⟩, rfl⟩, x', ⟨h', hk'⟩, e⟩
    exact ⟨Sum.elim x x', ⟨⟨h, h'⟩, ⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Calculus
/-- PosLocally含finIdx15及key5 -/
structure PosLocally (A ι:Type):Type 1 where
  (ρ κ μ:Type)
  [finIdx15:Fintype ρ]
  [key5:Fintype κ]
  [fromRows3:Fintype μ]
  v:Matrix ρ κ ℤ
  a:κ → A
  k:Matrix μ ρ ℤ
  p:Matrix ι ρ ℤ
/-- 实现projectionType27实例 -/
instance gi1775x90x0:projectionType27 @PosLocally.finIdx15 := @PosLocally.finIdx15
/-- 实现projectionType27实例 -/
instance gi1775x90x1:projectionType27 @PosLocally.key5 := @PosLocally.key5
/-- 实现projectionType27实例 -/
instance gi1775x90x2:projectionType27 @PosLocally.fromRows3 := @PosLocally.fromRows3
namespace PosLocally
variable {A ι κ:Type} [Fintype ι] [Fintype κ] {R:Type} [CommRing R] {M:SMS.{u} R}
/-- 用映射定义eval -/
def eval (d:PosLocally A ι) (U:A → M.Sub Unit):M.Sub ι :=
  (isUnitGtElim (matZ R d.v) (fun i => U (d.a i)) ⊓ comap (matZ R d.k) ⊥).map (matZ R d.p)
/-- 以Unit为首项构造gen -/
def gen (a:A):PosLocally A Unit := ⟨Unit, Unit, Unit, 1, fun _ => a, 0, 1⟩
/-- 以d.ρ为首项构造map -/
def map (t:Matrix κ ι ℤ) (d:PosLocally A ι):PosLocally A κ := ⟨d.ρ, d.κ, d.μ, d.v, d.a, d.k, t*d.p⟩
/-- 按分块矩阵组合数据 -/
def degLeN (d d':PosLocally A ι):PosLocally A ι :=
  ⟨d.ρ ⊕ d'.ρ, d.κ ⊕ d'.κ, (d.μ ⊕ d'.μ) ⊕ ι, fromBlocks d.v 0 0 d'.v, Sum.elim d.a d'.a,
    fromRows (fromBlocks d.k 0 0 d'.k) (fromCols d.p (-d'.p)), fromCols d.p 0⟩
variable (U:A → M.Sub Unit)
/-- 改写得(gen a).eval U=U a -/
theorem gen9 (a:A):(gen a).eval U = U a := by
  change (isUnitGtElim (matZ R (1:Matrix Unit Unit ℤ)) (fun _ => U a) ⊓ comap (matZ R (0:Matrix Unit Unit ℤ)) ⊥).map
    (matZ R (1:Matrix Unit Unit ℤ)) = U a
  rw [matEqOne10, matEqZero103, comapEqTop, inf_top_eq, Sub.matEqS, isUnitGtElim, Finset.univ_unique, Finset.sup_singleton]
  exact Sub.matEqS _
/-- 按定义，把求值化为映射 -/
theorem eval17 (t:Matrix κ ι ℤ) (d:PosLocally A ι):(d.map t).eval U = (d.eval U).map (matZ R t) := by
  rw [eval, eval, Sub.hIdL, ← mul45]; rfl
/-- 分情形，把求值化为交 -/
theorem eval20 (d d':PosLocally A ι):(d.degLeN d').eval U = d.eval U ⊓ d'.eval U := by
  have e:(fun i => U (Sum.elim d.a d'.a i)) = Sum.elim (fun i => U (d.a i)) fun i => U (d'.a i) := by
    funext i; cases i <;> rfl
  rw [eval, eval, eval, ← dirEqComap5, ← fromEqSubmodules2, ← e, ← fromBlocks14, ← fromBlocks14, ← selSelEq,
    ← mat406, ← fromRows4, ← matEqZero103, ← mat406]
  rfl
/-- 选取d使d.eval U=S -/
theorem evalEqX {M:SMS.{u} ℚ} {U:A → M.Sub Unit} (top: ∃ a, U a = ⊤) {S:M.Sub ι}
    (h:GeneratedBy (Set.range U) ι S): ∃ d:PosLocally A ι, d.eval U = S := by
  obtain ⟨n, m, W, k, p, hW, rfl⟩ := h.subEqSubmSys
  choose a ha using fun j => show ∃ a, U a = W j from (hW j).elim id fun e => e ▸ top
  obtain ⟨c, k', hc, rfl⟩ := isUnit4 k
  obtain ⟨c', p', hc', rfl⟩ := isUnit4 p
  refine ⟨⟨Unit × Fin n, Fin n, Fin m, selA ℤ Prod.snd, a, k', p'⟩, ?_⟩
  rw [smulSmulEq hc', comapSm6 hc, subEqSel, ← funext ha, ← sel2 (R := ℚ)]
  rfl
/-- 线性组合，将FMS.rank化为差 -/
theorem exMatSub {M:FMS.{u} R} (U:A → M.Sub Unit) (d:PosLocally A ι):FMS.rank (M := M) (d.eval U) =
    FMS.rank (M := M) (isUnitGtElim (matZ R (fromRows d.k d.p*d.v)) fun i => U (d.a i)) -
      FMS.rank (M := M) (isUnitGtElim (matZ R (d.k*d.v)) fun i => U (d.a i)) := by
  set X:M.Sub d.ρ := isUnitGtElim (matZ R d.v) fun i => U (d.a i)
  have h₁ := FMS.rankMapKer (matZ R d.k) X
  have h₂ := FMS.rankMapKer (matZ R (fromRows d.k d.p)) X
  have h₃ := FMS.rankMapKer (matZ R d.p) (X ⊓ comap (matZ R d.k) ⊥)
  rw [inf_assoc, ← sub33, ← fromRows4] at h₃
  rw [mul45, mul45, ← algSm3, ← algSm3, eval]
  linarith
end PosLocally
end InfRows
end APF
end
end

/- P.M38715 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
namespace CSys
variable {T:CSys} {ι κ:Type} [Fintype ι] [Fintype κ] {S S' U:T.Sub ι}
/-- 推出T.o.pow ι∈T.C ι -/
theorem hSSIdMem:T.o.pow ι ∈ T.C ι := T.L_le_C ι (T.pow_mem ι)
/-- 高斯模型中有S≤S' -/
theorem sBd (hS:S ∈ T.C ι) (hS':S' ∈ T.C ι) (h: ∀ φ:ℕ, S ≤ T.subA φ S'):S ≤ S' :=
  StrictSupLeSupRight.sBd hS hS' h
/-- 改写得T.scale 0 S=S -/
theorem sId (hS:S ∈ T.C ι):T.scale 0 S = S :=
  StrictSupLeSupRight.sE16 (T.scaleC 0 S hS) hS fun φ => by
    rw [StrictSupLeSupRight.sub22 0 φ hS, StrictSupLeSupRight.sE23 (StrictSupLeSupRight.hSMem _ hS), sub_zero]
/-- 把scale的加法改为迭代 -/
theorem singleEqMul (s t:ℝ) (hS:S ∈ T.C ι):T.scale (s+t) S = T.scale s (T.scale t S) :=
  StrictSupLeSupRight.sE16 (T.scaleC _ S hS) (T.scaleC s _ (T.scaleC t S hS)) fun φ => by
    rw [StrictSupLeSupRight.sub22 _ φ hS, StrictSupLeSupRight.sub22 s φ (T.scaleC t S hS), StrictSupLeSupRight.sub22 t _ hS,
      StrictSupLeSupRight.add191 s t (StrictSupLeSupRight.hSMem _ hS), sub_sub]
/-- 改写得T.scale (-t) (T.scale t S)=S -/
private theorem aE33 (t:ℝ) (hS:S ∈ T.C ι):T.scale (-t) (T.scale t S) = S := by
  rw [← singleEqMul _ _ hS, neg_add_cancel, sId hS]
/-- 改写得T.scale t (T.scale (-t) S)=S -/
private theorem sE65 (t:ℝ) (hS:S ∈ T.C ι):T.scale t (T.scale (-t) S) = S := by
  rw [← singleEqMul _ _ hS, add_neg_cancel, sId hS]
/-- 改写得T.scale t S≤T.scale t S' -/
private theorem sBdHSLe (t:ℝ) (hS:S ∈ T.C ι) (hS':S' ∈ T.C ι) (h:S ≤ S'):T.scale t S ≤ T.scale t S' :=
  sBd (T.scaleC t S hS) (T.scaleC t S' hS') fun n => (StrictSupLeSupRight.admReflLe n _).trans <| by
    rw [StrictSupLeSupRight.sub22 t _ hS, StrictSupLeSupRight.sub22 t _ hS']
    exact StrictSupLeSupRight.shiftIdHSLe t (StrictSupLeSupRight.hSMem _ hS) (StrictSupLeSupRight.hSMem _ hS') (StrictSupLeSupRight.supLeSupRightLe _ h)
/-- 化简证T.scale的等价判据 -/
theorem monotoneA (t:ℝ) (hS:S ∈ T.C ι) (hS':S' ∈ T.C ι):T.scale t S ≤ T.scale t S' ↔ S ≤ S' := by
  refine ⟨fun h => ?_, sBdHSLe t hS hS'⟩
  simpa only [aE33 t hS, aE33 t hS'] using sBdHSLe (-t) (T.scaleC t S hS) (T.scaleC t S' hS') h
/-- 用S刻画T.scale t S≤S' -/
private theorem iffHS (t:ℝ) (hS:S ∈ T.C ι) (hS':S' ∈ T.C ι):T.scale t S ≤ S' ↔ S ≤ T.scale (-t) S' := by
  rw [← monotoneA t hS (T.scaleC _ S' hS'), sE65 t hS']
/-- 用缩放刻画S≤T.scale t S' -/
private theorem iffHS2 (t:ℝ) (hS:S ∈ T.C ι) (hS':S' ∈ T.C ι):S ≤ T.scale t S' ↔ T.scale (-t) S ≤ S' := by
  rw [← monotoneA t (T.scaleC _ S hS) hS', sE65 t hS]
/-- 改写得T.scale t S≤T.scale s S -/
theorem subNonnegLe {s t:ℝ} (h:s ≤ t) (hS:S ∈ T.C ι):T.scale t S ≤ T.scale s S := by
  rw [← sub_add_cancel t s, singleEqMul _ _ hS]
  exact T.scale_le _ (sub_nonneg.2 h) _ (T.scaleC s S hS)
/-- 改写证缩放为底元 -/
theorem subEqBot4 (t:ℝ):T.scale t (⊥ : T.Sub ι) = ⊥ :=
  StrictSupLeSupRight.sE16 (T.scaleC t _ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => by
    rw [StrictSupLeSupRight.sub22 t φ (T.bot_mem' ι), subA, subA, bot_sup_eq, bot_sup_eq, StrictSupLeSupRight.add61]
/-- 证明scale保持并 -/
theorem supMemHSEq (t:ℝ) (hS:S ∈ T.C ι) (hS':S' ∈ T.C ι):T.scale t (S ⊔ S') = T.scale t S ⊔ T.scale t S' := by
  have hs := (T.C ι).sup_mem hS hS'
  have ht := (T.C ι).sup_mem (T.scaleC t S hS) (T.scaleC t S' hS')
  exact le_antisymm
    ((iffHS t hs ht).2 (sup_le ((iffHS t hS ht).1 le_sup_left) ((iffHS t hS' ht).1 le_sup_right)))
    (sup_le (sBdHSLe t hS hs le_sup_left) (sBdHSLe t hS' hs le_sup_right))
/-- 证明scale保持交 -/
theorem infMemHSEq (t:ℝ) (hS:S ∈ T.C ι) (hS':S' ∈ T.C ι):T.scale t (S ⊓ S') = T.scale t S ⊓ T.scale t S' := by
  have hs := (T.C ι).inf_mem hS hS'
  have ht := (T.C ι).inf_mem (T.scaleC t S hS) (T.scaleC t S' hS')
  exact le_antisymm (le_inf (sBdHSLe t hs hS inf_le_left) (sBdHSLe t hs hS' inf_le_right))
    ((iffHS2 t ht hs).2 (le_inf ((iffHS2 t ht hS).1 inf_le_left) ((iffHS2 t ht hS').1 inf_le_right)))
/-- 把缩放化为映射 -/
theorem mapEqUnits (t:ℝ) (g:Matrix κ ι ℤ) (hS:S ∈ T.C ι):T.scale t (S.map g) = (T.scale t S).map g := by
  have hg := T.map_mem_C g S hS
  refine StrictSupLeSupRight.sE16 (T.scaleC t _ hg) (T.map_mem_C g _ (T.scaleC t S hS)) fun φ => ?_
  rw [StrictSupLeSupRight.sub22 t φ hg, StrictSupLeSupRight.monotoneSubmSysEq, StrictSupLeSupRight.shiftMatEq t g (StrictSupLeSupRight.hSMem _ hS) (StrictSupLeSupRight.hSMem2 _), StrictSupLeSupRight.add61,
    StrictSupLeSupRight.monotoneSubmSysEq, StrictSupLeSupRight.sub22 t φ hS]
/-- 证明scale保持交 -/
theorem comapSm8 (t:ℝ) (g:Matrix κ ι ℤ) (hS:S ∈ T.C ι) {B:T.Sub κ} (hB:B ∈ T.C κ) :
    T.scale t (S ⊓ B.comap g) = T.scale t S ⊓ (T.scale t B).comap g := by
  have hs := T.inf_comap_mem_C g S hS B hB
  have ht := T.inf_comap_mem_C g _ (T.scaleC t S hS) _ (T.scaleC t B hB)
  refine le_antisymm (le_inf (sBdHSLe t hs hS inf_le_left) (SMS.Sub.comapSmIff.1 ?_))
    ((iffHS2 t ht hs).2 (le_inf ((iffHS2 t ht hS).1 inf_le_left) (SMS.Sub.comapSmIff.1 ?_)))
  · rw [← mapEqUnits t g hs]
    exact sBdHSLe t (T.map_mem_C g _ hs) hB (SMS.Sub.comapSmIff.2 inf_le_right)
  · rw [← mapEqUnits _ g ht]
    exact (iffHS2 t (T.map_mem_C g _ ht) hB).1 (SMS.Sub.comapSmIff.2 inf_le_right)
/-- 把缩放化为直和 -/
theorem dirSubmodules7 (t:ℝ) (hS:S ∈ T.C ι) {B:T.Sub κ} (hB:B ∈ T.C κ) :
    T.scale t (S.directSum B) = (T.scale t S).directSum (T.scale t B) := by
  classical
  have e: ∀ (X:T.Sub ι) (Y:T.Sub κ), X.directSum Y = X.map (Matrix.fromRows 1 0) ⊔ Y.map (Matrix.fromRows 0 1) :=
    fun X Y => by
      rw [← SMS.Sub.directSumSubmsId, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, SMS.Sub.matEqS]
  rw [e, e, supMemHSEq t (T.map_mem_C _ S hS) (T.map_mem_C _ B hB), mapEqUnits t _ hS, mapEqUnits t _ hB]
/-- 推出s.sup A∈T.C ι -/
private theorem supMem {J:Type} (s:Finset J) {A:J → T.Sub ι} (h: ∀ j, A j ∈ T.C ι) :
    s.sup A ∈ T.C ι :=
  Finset.sup_induction (T.bot_mem' ι) (fun _ ha _ hb => (T.C ι).sup_mem ha hb) fun j _ => h j
/-- 归纳证缩放与上确界换序 -/
private theorem supE19 (t:ℝ) {J:Type} (s:Finset J) {A:J → T.Sub ι} (h: ∀ j, A j ∈ T.C ι) :
    T.scale t (s.sup A) = s.sup fun j => T.scale t (A j) := by
  induction s using Finset.cons_induction with
  | empty => exact subEqBot4 t
  | cons j s _ ih => rw [Finset.sup_cons, Finset.sup_cons, supMemHSEq t (h j) (supMem s h), ih]
/-- 把n.pow ι化为上确界 -/
private theorem univ12 (n:T.Sub Unit) :
    n.pow ι = Finset.univ.sup fun j:ι => n.map (mat76 ℤ fun _:Unit => j).transpose := by
  classical
  refine le_antisymm (le_trans (Finset.le_inf fun j _ x hx => SMS.Sub.comapSmIff4.2 (SMS.Sub.evalSm3.1 hx j))
    (SMS.Sub.univLeB _ _ (matEqOne16 ℤ ι) fun j =>
      Finset.le_sup (f := fun j:ι => n.map (mat76 ℤ fun _:Unit => j).transpose) (Finset.mem_univ j)))
    (Finset.sup_le fun j _ => ?_)
  simpa only [SMS.Sub.nId] using SMS.Sub.arMemLe (mat76 ℤ fun _:Unit => j).transpose n
/-- 改写得n.pow ι∈T.C ι -/
theorem comapLinMap {n:T.Sub Unit} (h:n ∈ T.C Unit):n.pow ι ∈ T.C ι := by
  rw [univ12]
  exact supMem _ fun _ => T.map_mem_C _ n h
/-- 推出n.pow ι∈T.L ι -/
theorem subUnivMem {n:T.Sub Unit} (h:n ∈ T.L Unit):n.pow ι ∈ T.L ι := LatSys.comapLinMap h
/-- 将T.scale化为幂 -/
theorem univSupEq (t:ℝ) {n:T.Sub Unit} (h:n ∈ T.C Unit):T.scale t (n.pow ι) = (T.scale t n).pow ι := by
  rw [univ12, univ12, supE19 t _ fun _ => T.map_mem_C _ n h]
  simp only [mapEqUnits t _ h]
/-- 高斯模型中有n.pow Unit=n -/
theorem nId (n:T.Sub Unit):n.pow Unit = n := SMS.Sub.nId n
/-- isUnitGtElim属于T.C ι -/
theorem smsMem2 (v:Matrix ι κ ℤ) {V:κ → T.Sub Unit} (h: ∀ i, V i ∈ T.C Unit) :
    SMS.Sub.isUnitGtElim v V ∈ T.C ι := supMem _ fun i => T.map_mem_C _ _ (h i)
/-- 缩放与isUnitGtElim换序 -/
theorem sms24 (t:ℝ) (v:Matrix ι κ ℤ) {V:κ → T.Sub Unit} (h: ∀ i, V i ∈ T.C Unit) :
    T.scale t (SMS.Sub.isUnitGtElim v V) = SMS.Sub.isUnitGtElim v fun i => T.scale t (V i) :=
  (supE19 t _ fun i => T.map_mem_C _ _ (h i)).trans (Finset.sup_congr rfl fun i _ => mapEqUnits t _ (h i))
/-- 推出T.scale t S∈T.L ι -/
theorem hSTendstoMem (t:ℝ) (hS:S ∈ T.L ι):T.scale t S ∈ T.L ι := StrictSupLeSupRight.hSTendstoMem t hS
/-- 由rel25推得tendstoGtRel20 -/
private theorem tendstoGtRel20 (hS:S ∈ T.C ι) (hS':S' ∈ T.C ι) :
    Tendsto (fun φ:ℝ => T.rel (T.subA φ S) (T.subA φ S')) atTop (𝓝 (T.rel S S')) := by
  have mono := StrictSupLeSupRight.monotoneGtRel S S'
  rw [StrictSupLeSupRight.rel25 hS hS', ← iSup_eq_iSup_subseq_of_monotone mono tendsto_natCast_atTop_atTop]
  exact tendsto_atTop_iSup mono
/-- 由同余性证缩放保持T.rel -/
theorem relEqReal (t:ℝ) (hS:S ∈ T.C ι) (hS':S' ∈ T.C ι):T.rel (T.scale t S) (T.scale t S') = T.rel S S' := by
  refine tendsto_nhds_unique (tendstoGtRel20 (T.scaleC t S hS) (T.scaleC t S' hS'))
    (((tendstoGtRel20 hS hS').comp (tendsto_atTop_add_const_right _ (-t) tendsto_id)).congr fun φ => ?_)
  rw [StrictSupLeSupRight.sub22 t φ hS, StrictSupLeSupRight.sub22 t φ hS', StrictSupLeSupRight.rel47 t (StrictSupLeSupRight.hSMem _ hS) (StrictSupLeSupRight.hSMem _ hS'), sub_eq_add_neg]
  rfl
/-- 改写证核对logIdx与差相等 -/
theorem intE6 (t:ℝ) (hS:S ∈ T.L ι) :
    T.toLatSys.logIdx (T.scale t S) = T.toLatSys.logIdx S-t*Fintype.card ι := by
  rw [StrictSupLeSupRight.shift9 t hS, LatSys.int9, neg_mul, sub_eq_add_neg]
/-- 用T.rel刻画S∈T.L ι -/
theorem relIff (hS:S ∈ T.C ι):S ∈ T.L ι ↔ T.rel (T.o.pow ι) S ≠ ∞ :=
  ⟨fun h => (T.fin S h).2, StrictSupLeSupRight.sMem11 hS⟩
/-- 推出T.rel S (T.o.pow ι)≠∞ -/
theorem relNe3 (hS:S ∈ T.C ι):T.rel S (T.o.pow ι) ≠ ∞ := StrictSupLeSupRight.relNe3 hS
/-- 由toReal_zero推得tendstoGtInt -/
theorem tendstoGtInt (hS:S ∈ T.L ι) :
    Tendsto (fun φ:ℝ => T.toLatSys.logIdx (T.subA φ S)) atTop (𝓝 (T.toLatSys.logIdx S)) := by
  have tail:Tendsto (fun φ:ℝ => T.rel (T.scale φ (T.o.pow ι)) S) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails S hS) (fun _ => zero_le)
      fun _ => le_add_self
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp tail).const_add (T.toLatSys.logIdx S)
  rw [ENNReal.toReal_zero, add_zero] at lim
  refine lim.congr fun φ => ?_
  have h := LatSys.intEqRel (N := T.toLatSys) ⟨_, StrictSupLeSupRight.hSMem φ (T.L_le_C ι hS)⟩ ⟨S, hS⟩
  rw [T.rel_eq_zero_of_le (StrictSupLeSupRight.admReflLe φ S), ENNReal.toReal_zero, sub_zero] at h
  rw [Function.comp_apply, ← T.toMSys.rel7 _ S]
  exact (sub_eq_iff_eq_add'.1 h).symm
/-- 验证tendstoGtRel2 -/
theorem tendstoGtRel2 (hS:S ∈ T.C ι) (hS':S' ∈ T.C ι) :
    Tendsto (fun φ:ℝ => T.rel (T.subA φ S) (T.subA φ S')) atTop (𝓝 (T.rel S S')) := tendstoGtRel20 hS hS'
/-- 将T.comapNe化为差 -/
theorem comapNeEqInt (hS:S ∈ T.L ι) (hS':S' ∈ T.L ι) :
    T.comapNe S S' = T.toLatSys.logIdx S-T.toLatSys.logIdx S' :=
  (LatSys.intEqRel (N := T.toLatSys) ⟨S, hS⟩ ⟨S', hS'⟩).symm
/-- 环化简，将T.comapNe化为差 -/
private theorem comapNeEqRel4 {D:T.Sub ι} (h:D ≤ S) (h':D ≤ S') (fin:T.rel S D ≠ ∞) (powLeAck:T.rel S' D ≠ ∞) :
    T.comapNe S S' = (T.rel S D).toReal-(T.rel S' D).toReal := by
  have e := T.rel_add (le_inf h h') inf_le_left
  have e' := T.rel_add (le_inf h' h) inf_le_left
  rw [T.rel_inf] at e e'
  rw [e, ENNReal.add_ne_top] at fin
  rw [e', ENNReal.add_ne_top] at powLeAck
  rw [comapNe, e, e', ENNReal.toReal_add fin.1 fin.2, ENNReal.toReal_add powLeAck.1 powLeAck.2, inf_comm S' S]
  ring
/-- 环化简，将T.comapNe化为和 -/
theorem comapNe2 (h₁:T.rel S S' ≠ ∞) (h₂:T.rel S' S ≠ ∞) (h₃:T.rel S' U ≠ ∞) (h₄:T.rel U S' ≠ ∞) :
    T.comapNe S U = T.comapNe S S'+T.comapNe S' U := by
  have powLeAck:T.rel S' (S ⊓ S' ⊓ U) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h₂, h₃⟩) ((T.relBd2 _ (S ⊓ S') _).trans (add_le_add ?_ ?_))
    · rw [inf_comm, T.rel_inf]
    · rw [T.rel_inf]
      exact T.toMSys.relBd3 inf_le_right U
  have fin: ∀ X, T.rel X S' ≠ ∞ → T.rel X (S ⊓ S' ⊓ U) ≠ ∞ := fun X hX =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hX, powLeAck⟩) (T.relBd2 _ S' _)
  have l₁:S ⊓ S' ⊓ U ≤ S := inf_le_left.trans inf_le_left
  have l₂:S ⊓ S' ⊓ U ≤ S' := inf_le_left.trans inf_le_right
  rw [comapNeEqRel4 l₁ inf_le_right (fin S h₁) (fin U h₄), comapNeEqRel4 l₁ l₂ (fin S h₁) powLeAck,
    comapNeEqRel4 l₂ inf_le_right powLeAck (fin U h₄)]
  ring
/-- 构造T.Sub4所需见证 -/
theorem rangeGtRel {A:ℝ → T.Sub ι} (hA: ∀ t, A t ∈ T.C ι) (anti:Antitone A) :
    T.Sub4 (Set.range A) (T.sub56 (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (A t) (T.subA φ (T.sub56 (Set.range A)))) atTop (𝓝 0) := by
  obtain ⟨S, hS, lim⟩ := StrictSupLeSupRight.subGtRel hA anti
  rw [StrictSupLeSupRight.sE39 hS]
  exact ⟨hS, lim⟩
/-- 构造T.SubSub所需见证 -/
theorem rangeGtRel2 {A:ℝ≥0 → T.Sub ι} (hA: ∀ t, A t ∈ T.C ι) (mono:Monotone A) (hU:U ∈ T.C ι)
    (le: ∀ t, A t ≤ U):T.SubSub (Set.range A) (T.sub81 (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (T.sub81 (Set.range A)) (T.subA φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, lim⟩ := StrictSupLeSupRight.rangeGtRel3 hA mono hU le
  rw [StrictSupLeSupRight.sE25 hS]
  exact ⟨hS, lim⟩
end CSys
end APF
end
end

/- P.M35296 -/
section
open Filter Topology
open scoped ENNReal
noncomputable section
namespace APF.SAIsRing
open CSys
variable {T:CSys} {ι κ:Type} [Fintype ι] [Fintype κ] {S S' B:T.Sub ι}
/-- 缩放属于T.C ι -/
theorem toRealAddMem (φ:ℝ):T.scale φ (T.o.pow ι) ∈ T.C ι := T.scaleC φ _ hSSIdMem
/-- 合并两次scale运算 -/
theorem add61 (s t:ℝ):T.scale s (T.scale t (T.o.pow ι)) = T.scale (s+t) (T.o.pow ι) := (CSys.singleEqMul s t hSSIdMem).symm
/-- 把T.rel化为基数 -/
theorem relEqReal13 {φ:ℝ} (h:0 ≤ φ) :
    T.rel (T.o.pow ι) (T.scale φ (T.o.pow ι)) = ENNReal.ofReal (φ*Fintype.card ι) := by
  rw [← relEqReal (-φ) hSSIdMem (toRealAddMem φ), add61, neg_add_cancel, sId hSSIdMem,
    T.scale_eq_shift_neg (-φ) ⟨_, T.pow_mem ι⟩, neg_neg]
  exact (T.pow_le_shift_and_rel_eq φ ι h).2
/-- 用基数控制T.rel -/
theorem relLeReal7 (ho:S ≤ T.o.pow ι) {φ:ℝ} (h:0 ≤ φ) :
    T.rel S (T.scale φ (T.o.pow ι)) ≤ ENNReal.ofReal (φ*Fintype.card ι) :=
  (T.relBd3 ho _).trans (relEqReal13 h).le
/-- 高斯模型中T.rel与∞不等 -/
theorem relNe2 (ho:S ≤ T.o.pow ι) {φ:ℝ} (h:0 ≤ φ):T.rel S (T.scale φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (relLeReal7 ho h)
/-- 把实数嵌入化为T.rel -/
theorem eNNRealId3 (ho:S ≤ T.o.pow ι) {φ:ℝ} (h:0 ≤ φ) :
    ENNReal.ofReal (T.normLeN S φ) = T.rel S (T.scale φ (T.o.pow ι)) := ENNReal.ofReal_toReal (relNe2 ho h)
/-- 推出0≤T.normLeN S φ -/
theorem valNonneg34 (S:T.Sub ι) (φ:ℝ):0 ≤ T.normLeN S φ := ENNReal.toReal_nonneg
/-- 比较normLeN在S和S'处 -/
theorem eNNRealToRealMonoLe (ho:S' ≤ T.o.pow ι) (le:S ≤ S') {φ:ℝ} (h:0 ≤ φ):T.normLeN S φ ≤ T.normLeN S' φ :=
  ENNReal.toReal_mono (relNe2 ho h) (T.relBd3 le _)
/-- 将T.rel化为和 -/
theorem rel18 (le:B ≤ S) (φ:ℝ) :
    T.rel S (T.scale φ (T.o.pow ι)) = T.rel S (T.subA φ B)+T.rel B (T.scale φ (T.o.pow ι)) := by
  rw [← T.relE S, T.rel_add (le_sup_right:_ ≤ T.subA φ B) (sup_le_sup_right le _), subA, T.relE,
    sup_comm S, T.rel9 le_sup_right]
/-- 由T.rel构造evalEqZero2 -/
def evalEqZero2 (S:T.Sub ι) (φ ϑ:ℝ):ℝ≥0∞ := T.rel (S ⊓ T.scale φ (T.o.pow ι)) (T.scale (φ+ϑ) (T.o.pow ι))
/-- 将T.rel化为和 -/
theorem rel72 (S:T.Sub ι) (φ:ℝ) {ϑ:ℝ} (h:0 ≤ ϑ) :
    T.rel S (T.scale (φ+ϑ) (T.o.pow ι)) = T.rel S (T.scale φ (T.o.pow ι))+evalEqZero2 S φ ϑ := by
  have le:T.scale (φ+ϑ) (T.o.pow ι) ≤ T.scale φ (T.o.pow ι) := subNonnegLe (le_add_of_nonneg_right h) hSSIdMem
  rw [← T.rel_inf, T.rel_add (inf_le_inf_left S le) inf_le_left, T.rel_inf, evalEqZero2]
  congr 1
  exact T.rel3 (by rw [← inf_assoc, inf_right_comm S _ S, inf_idem])
/-- 用基数控制evalEqZero2 -/
theorem eNNRealBd29 (S:T.Sub ι) (φ:ℝ) {ϑ:ℝ} (h:0 ≤ ϑ):evalEqZero2 S φ ϑ ≤ ENNReal.ofReal (ϑ*Fintype.card ι) := by
  refine (T.relBd3 inf_le_right _).trans_eq ?_
  rw [← add61, relEqReal φ hSSIdMem (toRealAddMem ϑ), relEqReal13 h]
/-- 推出evalEqZero2 S φ ϑ≠∞ -/
theorem neTopLeNeTopRealNe (S:T.Sub ι) (φ:ℝ) {ϑ:ℝ} (h:0 ≤ ϑ):evalEqZero2 S φ ϑ ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eNNRealBd29 S φ h)
/-- 把差化为实数值 -/
theorem addEqReal (ho:S ≤ T.o.pow ι) {φ ϑ:ℝ} (hφ:0 ≤ φ) (hValuePos_4:0 ≤ ϑ) :
    T.normLeN S (φ+ϑ)-T.normLeN S φ = (evalEqZero2 S φ ϑ).toReal := by
  rw [normLeN, rel72 S φ hValuePos_4, ENNReal.toReal_add (relNe2 ho hφ) (neTopLeNeTopRealNe S φ hValuePos_4), normLeN,
    (add_sub_cancel_left)]
/-- 比较evalEqZero2在φ和δ+φ处 -/
theorem addBd363 (hS:S ∈ T.C ι) (φ ϑ:ℝ) {δ:ℝ} (hδ:0 ≤ δ):evalEqZero2 S φ ϑ ≤ evalEqZero2 S (δ+φ) ϑ := by
  rw [evalEqZero2, evalEqZero2, ← relEqReal δ ((T.C ι).inf_mem hS (toRealAddMem φ)) (toRealAddMem _), infMemHSEq δ hS (toRealAddMem φ),
    add61, add61, add_assoc]
  exact T.relBd3 (inf_le_inf_right _ (T.scale_le δ hδ S hS)) _
/-- 把evalEqZero2化为T.rel -/
theorem srId4 (hS:S ∈ T.C ι) (φ ϑ:ℝ) :
    evalEqZero2 S φ ϑ = T.rel (T.o.pow ι ⊓ T.scale (-φ) S) (T.scale ϑ (T.o.pow ι)) := by
  have hφ := T.scaleC (-φ) S hS
  rw [← relEqReal φ ((T.C ι).inf_mem hSSIdMem hφ) (toRealAddMem _), infMemHSEq φ hSSIdMem hφ, ← CSys.singleEqMul _ _ hS,
    (add_neg_cancel), sId hS, add61, inf_comm, evalEqZero2]
/-- 线性组合证T.normLeN连续 -/
theorem contIci (ho:S ≤ T.o.pow ι):ContinuousOn (T.normLeN S) (Set.Ici 0) := by
  refine (LipschitzOnWith.of_le_add_mul (Fintype.card ι) fun x hx y hy => ?_).continuousOn
  rcases le_total x y with h | h
  · have := addEqReal ho hx (sub_nonneg.2 h)
    rw [add_sub_cancel] at this
    have h₁:0 ≤ ((Fintype.card ι:NNReal):ℝ)*dist x y := by positivity
    linarith [ENNReal.toReal_nonneg (a := evalEqZero2 S x (y-x))]
  · have := addEqReal ho hy (sub_nonneg.2 h)
    have h₁ := ENNReal.toReal_le_of_le_ofReal (by positivity [sub_nonneg.2 h]) (eNNRealBd29 S y (sub_nonneg.2 h))
    rw [add_sub_cancel] at this
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h), NNReal.coe_natCast]
    linarith
/-- 改写证线性组合验证ConvexOn -/
theorem convexIci (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι):ConvexOn ℝ (Set.Ici 0) (T.normLeN S) := by
  refine convexIci2 (contIci ho) fun c h h₀ hc => ?_
  have h₁ := addEqReal ho hc h₀
  have h₂ := addEqReal ho (show 0 ≤ c by linarith) h₀
  have h₃ := ENNReal.toReal_mono (neTopLeNeTopRealNe S _ h₀) (addBd363 hS (c-h) h h₀)
  rw [add_sub_cancel] at h₃
  rw [sub_add_cancel] at h₁
  linarith
/-- 由congr'推得tendstoGtTop47 -/
theorem tendstoGtTop47 (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι) {t:ℝ} (ht:0 ≤ t) :
    Tendsto (fun φ => evalEqZero2 S φ t) atTop (𝓝 (T.rel S (T.scale t S))) := by
  have lim := (tendstoGtRel2 hS (T.scaleC t S hS)).comp (tendsto_atTop_add_const_right atTop t tendsto_id)
  refine lim.congr' ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have e := rel18 (T.scale_le t ht S hS) (φ+t)
  rw [rel72 S φ ht, add_comm φ t, ← add61, relEqReal t hS (toRealAddMem φ), add_comm] at e
  change T.rel (T.subA (φ+t) S) (T.subA (φ+t) (T.scale t S)) = evalEqZero2 S φ t
  rw [(ENNReal.add_left_inj (relNe2 ho hφ)).1 e, add_comm φ t, subA, sup_comm, subA,
    T.rel9 le_sup_right]
/-- 推出T.rel S (T.scale t S)≠∞ -/
theorem relNe27 (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι) {t:ℝ} (ht:0 ≤ t) :
    T.rel S (T.scale t S) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_of_tendsto' (tendstoGtTop47 hS ho ht) fun φ => eNNRealBd29 S φ ht)
variable (T) in
/-- 用实数值定义matZMod -/
def matZMod (S:T.Sub ι):ℝ := (T.rel S (T.scale 1 S)).toReal
/-- 高斯模型中有0≤matZMod T S -/
theorem matZNonneg (S:T.Sub ι):0 ≤ matZMod T S := ENNReal.toReal_nonneg
/-- 把T.rel化为实数嵌入 -/
theorem relEqReal23 (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι) {t:ℝ} (ht:0 ≤ t) :
    T.rel S (T.scale t S) = ENNReal.ofReal (t*matZMod T S) := by
  have lin := mul277 (l := fun a => (T.rel S (T.scale a S)).toReal) (fun a b ha hb => ?_)
    (fun _ _ => ENNReal.toReal_nonneg) ht
  · rw [matZMod, ← lin, ENNReal.ofReal_toReal (relNe27 hS ho ht)]
  · rw [← ENNReal.toReal_add (relNe27 hS ho ha) (relNe27 hS ho hb),
      T.rel_add (subNonnegLe (le_add_of_nonneg_right hb) hS) (T.scale_le a ha S hS), CSys.singleEqMul a b hS,
      relEqReal a hS (T.scaleC b S hS)]
/-- 由relEqReal23推得tendstoGtTop60 -/
theorem tendstoGtTop60 (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι) {t:ℝ} (ht:0 ≤ t) :
    Tendsto (fun φ => T.normLeN S (φ+t)-T.normLeN S φ) atTop (𝓝 (t*matZMod T S)) := by
  have lim := (ENNReal.tendsto_toReal (relNe27 hS ho ht)).comp (tendstoGtTop47 hS ho ht)
  rw [relEqReal23 hS ho ht, ENNReal.toReal_ofReal (mul_nonneg ht (matZNonneg S))] at lim
  exact lim.congr' ((eventually_ge_atTop 0).mono fun φ hφ => (addEqReal ho hφ ht).symm)
/-- 由relEqReal23推得tendstoGtTop43 -/
theorem tendstoGtTop43 (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι) :
    Tendsto (fun φ => T.normLeN S φ/φ) atTop (𝓝 (matZMod T S)) := by
  refine tendstoGtTop28 (convexIci hS ho) (valNonneg34 S) (fun φ hφ => ?_)
    (by simpa using tendstoGtTop60 hS ho zero_le_one)
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hφ (matZNonneg S)) ?_
  rw [← relEqReal23 hS ho hφ]
  exact T.relBd S ((monotoneA φ hS hSSIdMem).2 ho)
/-- 比较matZMod在S和S'处 -/
theorem matZBd (hS:S ∈ T.C ι) (hS':S' ∈ T.C ι) (ho:S' ≤ T.o.pow ι) (le:S ≤ S'):matZMod T S ≤ matZMod T S' :=
  le_of_tendsto_of_tendsto (tendstoGtTop43 hS (le.trans ho)) (tendstoGtTop43 hS' ho)
    ((eventually_ge_atTop 0).mono fun _ hφ => div_le_div_of_nonneg_right (eNNRealToRealMonoLe ho le hφ) hφ)
/-- 改写证matZMod保持加法 -/
theorem matMod15 (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι) (hS':S' ∈ T.C ι) (ho':S' ≤ T.o.pow ι) :
    matZMod T (S ⊔ S')+matZMod T (S ⊓ S') = matZMod T S+matZMod T S' := by
  have e := T.rel5 (T.scale_le 1 zero_le_one S hS) (T.scale_le 1 zero_le_one S' hS')
  rw [← supMemHSEq 1 hS hS', ← infMemHSEq 1 hS hS'] at e
  rw [matZMod, matZMod, matZMod, matZMod, ← ENNReal.toReal_add (relNe27 hS ho zero_le_one)
    (relNe27 hS' ho' zero_le_one), e, ENNReal.toReal_add
    (relNe27 ((T.C ι).sup_mem hS hS') (sup_le ho ho') zero_le_one)
    (relNe27 ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho) zero_le_one)]
/-- 推出S.map g≤T.o.pow κ -/
theorem monoLe (g:Matrix κ ι ℤ) (ho:S ≤ T.o.pow ι):S.map g ≤ T.o.pow κ :=
  (SMS.Sub.monoE g ho).trans (SMS.Sub.arMemLe g _)
/-- 推出S⊓SMS.Sub.comap g⊥∈T.C ι -/
theorem smsMem3 (g:Matrix κ ι ℤ) (hS:S ∈ T.C ι):S ⊓ SMS.Sub.comap g ⊥ ∈ T.C ι :=
  T.inf_comap_mem_C g S hS ⊥ (T.bot_mem' κ)
/-- 将matZMod化为和 -/
theorem matMod17 (g:Matrix κ ι ℤ) (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι) :
    matZMod T S = matZMod T (S.map g)+matZMod T (S ⊓ SMS.Sub.comap g ⊥) := by
  have e:T.rel (S ⊓ SMS.Sub.comap g ⊥) (T.scale 1 S) =
      T.rel (S ⊓ SMS.Sub.comap g ⊥) (T.scale 1 (S ⊓ SMS.Sub.comap g ⊥)) := by
    rw [comapSm8 1 g hS (T.bot_mem' κ), subEqBot4]
    exact T.rel3 (by rw [inf_comm (T.scale 1 S), ← inf_assoc, inf_right_idem])
  rw [matZMod, T.rel8 g (T.scale_le 1 zero_le_one S hS), e, ← mapEqUnits 1 g hS, ENNReal.toReal_add
    (relNe27 (T.map_mem_C g S hS) (monoLe g ho) zero_le_one)
    (relNe27 (smsMem3 g hS) (inf_le_left.trans ho) zero_le_one), matZMod, matZMod]
/-- 改写证核对scale对rel的影响 -/
theorem rel17 (h:T.IsPure S) {t:ℝ} (ht:0 ≤ t) :
    T.rel S (T.scale t (T.o.pow ι)) = T.rel S (T.scale t S) := by rw [← h.2.2 t ht, T.rel_inf]
/-- 改写得T.locRank S=matZMod T S -/
theorem matMod12 (h:T.IsPure S):T.locRank S = matZMod T S := by rw [locRank, rel17 h zero_le_one, matZMod]
/-- 把T.rel化为实数嵌入 -/
theorem relEqReal6 (h:T.IsPure S) {t:ℝ} (ht:0 ≤ t) :
    T.rel S (T.scale t S) = ENNReal.ofReal (t*T.locRank S) := by rw [relEqReal23 h.1 h.2.1 ht, matMod12 h]
end APF.SAIsRing
end
end

/- P.M42445 -/
section
open Filter Topology
open scoped ENNReal
noncomputable section
namespace APF.SAIsRing
open CSys
variable {T:CSys} {ι:Type} [Fintype ι] {S S':T.Sub ι}
/-- 把T.rel S S'化为实数嵌入 -/
theorem relEqReal12 (hS:S ∈ T.L ι) (hS':S' ∈ T.L ι) (le:S' ≤ S) :
    T.rel S S' = ENNReal.ofReal (T.toLatSys.logIdx S-T.toLatSys.logIdx S') := by
  have fin:T.rel S S' ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin S hS).1, (T.fin S' hS').2⟩) (T.relBd2 _ _ _)
  rw [← comapNeEqInt hS hS', comapNe, T.rel_eq_zero_of_le le, ENNReal.toReal_zero, sub_zero, ENNReal.ofReal_toReal fin]
/-- 比较logIdx在S'和S处 -/
theorem intIdBd (hS:S ∈ T.L ι) (hS':S' ∈ T.L ι) (le:S' ≤ S):T.toLatSys.logIdx S' ≤ T.toLatSys.logIdx S :=
  (T.toLatSys.strictGtInt ι).monotone (show (⟨S', hS'⟩:T.L ι) ≤ ⟨S, hS⟩ from le)
/-- 取b作上确界 -/
theorem isLUBEqV {a:ℕ → T.Sub ι} (ha: ∀ n, a n ∈ T.L ι) (mono:Monotone a) {v:ℝ}
    (lim:Tendsto (fun n => T.toLatSys.logIdx (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsLUB (Set.range a) b ∧ T.toLatSys.logIdx b = v := by
  obtain ⟨b, le, lim'⟩ := T.toLatSys.tendstoBd12 ι (fun n => ⟨a n, ha n⟩) mono lim.bddAbove_range
  refine ⟨b, b.2, ⟨Set.forall_mem_range.2 le, fun U hU => T.eLeDeg (l := atTop) (.tendstoLeLe
    (by simpa using ENNReal.tendsto_ofReal (lim'.const_sub (T.toLatSys.logIdx b.1))) (.of_forall fun n => ?_))⟩,
    tendsto_nhds_unique lim' lim⟩
  exact (T.relBd _ (hU ⟨n, rfl⟩)).trans_eq (relEqReal12 b.2 (ha n) (le n))
/-- 取b作下确界 -/
theorem isGLBEqV {a:ℕ → T.Sub ι} (ha: ∀ n, a n ∈ T.L ι) (anti:Antitone a) {v:ℝ}
    (lim:Tendsto (fun n => T.toLatSys.logIdx (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsGLB (Set.range a) b ∧ T.toLatSys.logIdx b = v := by
  obtain ⟨b, le, lim'⟩ := T.toLatSys.tendstoBd7 ι (fun n => ⟨a n, ha n⟩) anti lim.bddBelow_range
  refine ⟨b, b.2, ⟨Set.forall_mem_range.2 le, fun U hU => T.eLeDeg (l := atTop) (.tendstoLeLe
    (by simpa using ENNReal.tendsto_ofReal (lim'.sub_const (T.toLatSys.logIdx b.1))) (.of_forall fun n => ?_))⟩,
    tendsto_nhds_unique lim' lim⟩
  exact (T.relBd3 (hU ⟨n, rfl⟩) _).trans_eq (relEqReal12 (ha n) b.2 (le n))
/-- 按定义得∃N∈T.L ι,IsLUB G N -/
theorem exIsLUB {G:Set (T.Sub ι)} (hG: ∀ g ∈ G, g ∈ T.C ι) {φ:ℝ} (hφ:T.scale φ (T.o.pow ι) ∈ G)
    (hS:S ∈ T.L ι) (le:S ∈ upperBounds G): ∃ N ∈ T.L ι, IsLUB G N := by
  let s:Set (T.L ι) := {J | J.1 ∈ lowerBounds (upperBounds G)}
  have subA: ∀ g (hg:g ∈ G), (⟨_, T.sup_scale_mem_L φ g (hG g hg)⟩:T.L ι) ∈ s :=
    fun g hg U hU => sup_le (hU hg) (hU hφ)
  obtain ⟨N, hN, hvAux⟩ := RLat.exIsLUB (s := s)
    (fun J hJA J' hJ' => ⟨J ⊔ J', fun U hU => sup_le (hJA hU) (hJ' hU), le_sup_left, le_sup_right⟩)
    ⟨_, subA _ hφ⟩ ⟨_, Set.forall_mem_image.2 fun J hJA => intIdBd hS J.2 (hJA le)⟩
  refine ⟨N, N.2, fun g hg => le_sup_left.trans (show _ ≤ N.1 from hN.1 (subA g hg)),
    fun U hU => T.aLeB3 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hMvPEqMul⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hδ₀:0 < δ := ENNReal.ofReal_pos.1 hMvPEqMul.1
  obtain ⟨_, ⟨J, hJA, rfl⟩, lt, -⟩ := hvAux.exists_between (sub_lt_self _ hδ₀)
  refine (T.relBd _ (hJA hU)).trans ((relEqReal12 N.2 J.2 (hN.1 hJA)).trans_le ?_)
  exact (ENNReal.ofReal_le_ofReal (sub_le_comm.1 lt.le)).trans hMvPEqMul.2.le
end APF.SAIsRing
end
end

/- P.M68443 -/
section
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace APF.SAIsRing
open CSys
variable {T:CSys} {ι:Type} [Fintype ι] {A:ℝ → T.Sub ι}
/-- 用插入集定义algMapIff -/
def algMapIff (A:ℝ → T.Sub ι) (a c:ℝ):Set (T.Sub ι) :=
  insert (T.scale (-a) (T.o.pow ι)) ((fun b => T.scale (-b) (A b)) '' Set.Iic c)
/-- 化简证属于upperBounds的判据 -/
theorem upperBdIff {a c:ℝ} {U:T.Sub ι} :
    U ∈ upperBounds (algMapIff A a c) ↔ T.scale (-a) (T.o.pow ι) ≤ U ∧ ∀ b ≤ c, T.scale (-b) (A b) ≤ U := by
  simp only [algMapIff, mem_upperBounds, Set.forall_mem_insert, Set.forall_mem_image, Set.mem_Iic]
/-- 缩放属于upperBounds -/
theorem upperBdMem (hA: ∀ b, T.IsPure (A b)) {a c d:ℝ} (ha:a ≤ d) (hc:c ≤ d) :
    T.scale (-d) (T.o.pow ι) ∈ upperBounds (algMapIff A a c) :=
  upperBdIff.2 ⟨subNonnegLe (neg_le_neg ha) hSSIdMem, fun b hb =>
    ((monotoneA _ (hA b).1 hSSIdMem).2 (hA b).2.1).trans (subNonnegLe (neg_le_neg (hb.trans hc)) hSSIdMem)⟩
/-- 取N作上确界 -/
theorem exIsLUB4 (hA: ∀ b, T.IsPure (A b)) (a c:ℝ): ∃ N ∈ T.L ι, IsLUB (algMapIff A a c) N := by
  refine exIsLUB ?_ (Set.mem_insert _ _) (hSTendstoMem _ (T.pow_mem ι))
    (upperBdMem hA (le_max_left a c) (le_max_right a c))
  rintro _ (rfl | ⟨b, -, rfl⟩)
  exacts [toRealAddMem _, T.scaleC _ _ (hA b).1]
section Window
variable {a:ℝ} {N:ℝ → T.Sub ι}
/-- 由单调性证N单调 -/
theorem monotone32 (hN: ∀ c, IsLUB (algMapIff A a c) (N c)):Monotone N := fun _ y h =>
  (hN _).mono (hN y) (Set.insert_subset_insert (Set.image_mono (Set.Iic_subset_Iic.2 h)))
/-- 用T.rel控制实数嵌入 -/
theorem eNNRealLeRel_5 (hA: ∀ b, T.IsPure (A b)) (hN: ∀ c, IsLUB (algMapIff A a c) (N c)) {x y:ℝ} (hx:a ≤ x)
    (h:x ≤ y):ENNReal.ofReal ((y-x)*T.locRank (A y)) ≤ T.rel (N y) (N x) := by
  rw [← relEqReal6 (hA y) (sub_nonneg.2 h), ← rel17 (hA y) (sub_nonneg.2 h),
    ← relEqReal (-y) (hA y).1 (toRealAddMem _), add61, show -y+(y-x) = -x by ring]
  exact (T.relBd3 ((upperBdIff.1 (hN y).1).2 y le_rfl) _).trans
    (T.relBd _ ((hN x).2 (upperBdMem hA hx le_rfl)))
/-- 用实数嵌入控制T.rel -/
theorem relLeReal8 (hA: ∀ b, T.IsPure (A b)) (anti:Antitone A) (hN: ∀ c, IsLUB (algMapIff A a c) (N c)) {x y:ℝ}
    (h:x ≤ y):T.rel (N y) (N x) ≤ ENNReal.ofReal ((y-x)*T.locRank (A x)) := by
  obtain ⟨h₁, h₂⟩ := upperBdIff.1 (hN x).1
  have le:N y ≤ N x ⊔ T.scale (-y) (A x) := by
    refine (hN y).2 (upperBdIff.2 ⟨le_sup_of_le_left h₁, fun b hb => ?_⟩)
    rcases le_total b x with hbx | hbx
    · exact le_sup_of_le_left (h₂ b hbx)
    · exact le_sup_of_le_right
        (((monotoneA _ (hA b).1 (hA x).1).2 (anti hbx)).trans (subNonnegLe (neg_le_neg hb) (hA x).1))
  rw [← relEqReal6 (hA x) (sub_nonneg.2 h), ← relEqReal (-y) (hA x).1 (T.scaleC _ _ (hA x).1),
    ← CSys.singleEqMul _ _ (hA x).1, show -y+(y-x) = -x by ring]
  exact (T.relBd3 le _).trans ((T.rel7 _ _).trans_le (T.relBd _ (h₂ x le_rfl)))
/-- 高斯模型中函数反单调 -/
theorem antitoneGt7 (hA: ∀ b, T.IsPure (A b)) (anti:Antitone A):Antitone fun b => T.locRank (A b) :=
  fun x _ h => eNNRealToRealMonoLe (hA x).2.1 (anti h) zero_le_one
/-- 核对logIdx与和相等 -/
theorem intEqCard2 (hA: ∀ b, T.IsPure (A b)) (anti:Antitone A) (hL: ∀ c, N c ∈ T.L ι)
    (hN: ∀ c, IsLUB (algMapIff A a c) (N c)) {c:ℝ} (hc:a ≤ c) :
    T.toLatSys.logIdx (N c) = a*Fintype.card ι + ∫ b in a..c, T.locRank (A b) := by
  have start:N a = T.scale (-a) (T.o.pow ι) :=
    le_antisymm ((hN a).2 (upperBdMem hA le_rfl le_rfl)) ((hN a).1 (Set.mem_insert _ _))
  have main := subEqIntg (V := fun c => T.toLatSys.logIdx (N c)) (antitoneGt7 hA anti) hc
    fun x y hx h => by
      have h₁ := eNNRealLeRel_5 hA hN hx h
      have h₂ := relLeReal8 hA anti hN h
      rw [relEqReal12 (hL y) (hL x) (monotone32 hN h)] at h₁ h₂
      exact ⟨(ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (intIdBd (hL y) (hL x) (monotone32 hN h)))).1 h₁,
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.2 h) ENNReal.toReal_nonneg)).1 h₂⟩
  rw [start, intE6 _ (T.pow_mem ι), LatSys.intEqZero] at main
  linarith
end Window
/-- 由单调性，将积分化为-a*m -/
theorem stepEqIoc {a c m:ℝ} (ha:a ≤ 0) (hc:0 ≤ c) (anti:Antitone fun b:ℝ => if b < 0 then m else 0) :
    ∫ b in a..c, (if b < 0 then m else 0) = -a*m := by
  have h₁: ∫ b in a..0, (if b < 0 then m else 0) = ∫ _ in a..0, m :=
    intervalIntegral.integral_congr_ae ((Measure.ae_ne volume (0:ℝ)).mono fun b hb hb' => by
      rw [Set.uIoc_of_le ha] at hb'
      exact ite_eq_left (lt_of_le_of_ne hb'.2 hb))
  have h₂: ∫ b in (0:ℝ)..c, (if b < 0 then m else 0) = ∫ _ in (0:ℝ)..c, (0:ℝ) :=
    intervalIntegral.integral_congr fun b hb => by
      rw [Set.uIcc_of_le hc] at hb
      exact ite_eq_right hb.1.not_gt
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) anti.intervalIntegrable anti.intervalIntegrable,
    h₁, h₂]
  simp
/-- 取M作上确界 -/
theorem isLUBEqIoi (hA: ∀ b, T.IsPure (A b)) (anti:Antitone A)
    (int:Integrable fun b => T.locRank (A b)-if b < 0 then (Fintype.card ι:ℝ) else 0) {a:ℝ} (ha:a ≤ 0) :
    ∃ M ∈ T.L ι, IsLUB (insert (T.scale (-a) (T.o.pow ι)) (Set.range fun b => T.scale (-b) (A b))) M ∧
      T.toLatSys.logIdx M = ∫ b in Set.Ioi a, (T.locRank (A b)-if b < 0 then (Fintype.card ι:ℝ) else 0) := by
  choose N hL hN using exIsLUB4 hA a
  have step:Antitone fun b:ℝ => if b < 0 then (Fintype.card ι:ℝ) else 0 := fun x y h => by
    by_cases hy:y < 0
    · simp [hy, h.trans_lt hy]
    · simp only [hy, ite_false]
      positivity
  have lim := intervalIntegral_tendsto_integral_Ioi a int.integrableOn tendsto_natCast_atTop_atTop
  obtain ⟨M, hM, lub, intE⟩ := isLUBEqV (a := fun j:ℕ => N j) (fun j => hL j)
    ((monotone32 hN).comp Nat.mono_cast) (lim.congr fun j => by
      rw [intEqCard2 hA anti hL hN (ha.trans j.cast_nonneg), intervalIntegral.integral_sub
        (antitoneGt7 hA anti).intervalIntegrable step.intervalIntegrable, stepEqIoc ha j.cast_nonneg step]
      ring)
  refine ⟨M, hM, ⟨?_, fun U hU => lub.2 (Set.forall_mem_range.2 fun j => (hN j).2
    (upperBounds_mono_set (Set.insert_subset_insert (Set.image_subset_range _ _)) hU))⟩, intE⟩
  rintro _ (rfl | ⟨b, rfl⟩)
  · exact ((hN (0:ℕ)).1 (Set.mem_insert _ _)).trans (lub.1 ⟨0, rfl⟩)
  · exact ((upperBdIff.1 (hN ⌈b⌉₊).1).2 b (Nat.le_ceil b)).trans (lub.1 ⟨_, rfl⟩)
/-- 选取n满足T.SubSub -/
theorem rangeEqCard (hA: ∀ b, T.IsPure (A b)) (anti:Antitone A)
    (int:Integrable fun b => T.locRank (A b)-if b < 0 then (Fintype.card ι:ℝ) else 0) :
    ∃ n ∈ T.L ι, T.SubSub (Set.range fun b => T.scale (-b) (A b)) n ∧
      T.toLatSys.logIdx n = ∫ b, (T.locRank (A b)-if b < 0 then (Fintype.card ι:ℝ) else 0) := by
  choose M hL hM intE using fun k:ℕ => isLUBEqIoi hA anti int (neg_nonpos.2 k.cast_nonneg)
  simp only [neg_neg] at hM
  have up: ∀ k b, T.scale (-b) (A b) ≤ M k := fun k b => (hM k).1 (Set.mem_insert_of_mem _ ⟨b, rfl⟩)
  have sFinA:Antitone M := fun k k' h => (hM k').2 <| by
    rintro _ (rfl | ⟨b, rfl⟩)
    exacts [(subNonnegLe (Nat.cast_le.2 h) hSSIdMem).trans ((hM k).1 (Set.mem_insert _ _)), up k b]
  have lim := (aecover_Ioi (μ := volume) (tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).integral_tendsto_of_countably_generated int
  obtain ⟨n, hn, ballContinuousAt, hScale_7⟩ := isGLBEqV hL sFinA (lim.congr fun k => (intE k).symm)
  refine ⟨n, hn, ⟨T.L_le_C ι hn, Set.forall_mem_range.2 fun b => ballContinuousAt.2 (Set.forall_mem_range.2 fun k => up k b),
    fun B hB le => sBd (T.L_le_C ι hn) hB fun k => (ballContinuousAt.1 ⟨k, rfl⟩).trans ((hM k).2 ?_)⟩, hScale_7⟩
  rintro _ (rfl | hb)
  exacts [le_sup_right, le_sup_of_le_left (le _ hb)]
end APF.SAIsRing
end
end

/- P.M09312 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 SAIsRing
universe u
namespace CSys
variable {T:CSys} {ι κ:Type} [Fintype ι] [Fintype κ] {S S' U:T.Sub ι}
/-- 验证高斯模型的ConvexOn -/
theorem convexIci (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι):ConvexOn ℝ (Set.Ici 0) (T.normLeN S) :=
  SAIsRing.convexIci hS ho
/-- 把T.rel化为实数嵌入 -/
private theorem IsPure.relEqReal26 (h:T.IsPure S) {φ:ℝ} (hφ:0 ≤ φ) :
    T.rel S (T.scale φ (T.o.pow ι)) = ENNReal.ofReal (φ*T.locRank S) :=
  (rel17 h hφ).trans (relEqReal6 h hφ)
/-- 高斯模型中有0≤T.locRank S -/
private theorem valNonneg36 (S:T.Sub ι):0 ≤ T.locRank S := ENNReal.toReal_nonneg
/-- 双向比较得T.IsPure S -/
private theorem matUnique (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι) {r:ℝ} (h: ∀ φ, 0 ≤ φ → T.normLeN S φ = φ*r) :
    T.IsPure S := by
  have hr:matZMod T S = r := tendsto_nhds_unique (tendstoGtTop43 hS ho)
    (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun φ hφ => by
      simp only [h φ hφ.le, mul_div_cancel_left₀ _ hφ.ne']))
  refine ⟨hS, ho, fun t ht => ?_⟩
  have le:T.scale t S ≤ S ⊓ T.scale t (T.o.pow ι) := le_inf (T.scale_le t ht S hS) ((monotoneA t hS hSSIdMem).2 ho)
  have e := T.rel_add le inf_le_left
  rw [T.rel_inf, relEqReal23 hS ho ht, ← eNNRealId3 ho ht, h t ht, hr] at e
  exact le_antisymm (T.strict ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (by rw [← e, add_zero]))) le
/-- 用量化式刻画T.IsPure S -/
theorem mul63 (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι) :
    T.IsPure S ↔ ∀ φ, 0 ≤ φ → T.normLeN S φ = φ*T.locRank S :=
  ⟨fun h φ hφ => by rw [normLeN, h.relEqReal26 hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (valNonneg36 S))],
    matUnique hS ho⟩
/-- 构造T.IsPure所需见证 -/
theorem card5:T.IsPure (T.o.pow ι) ∧ T.locRank (T.o.pow ι) = Fintype.card ι :=
  ⟨⟨hSSIdMem, le_rfl, fun t ht => inf_eq_right.2 (T.scale_le t ht _ hSSIdMem)⟩, by
    rw [locRank, relEqReal13 zero_le_one, one_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]⟩
/-- 构造T.IsPure所需见证 -/
theorem subEqZero3:T.IsPure (⊥ : T.Sub ι) ∧ T.locRank (⊥ : T.Sub ι) = 0 :=
  ⟨⟨T.bot_mem' ι, bot_le, fun t _ => by rw [bot_inf_eq, subEqBot4]⟩, by
    rw [locRank, T.rel_eq_zero_of_le bot_le, ENNReal.toReal_zero]⟩
/-- 改写得T.IsPure (S⊓S') -/
theorem IsPure.degLeN (h:T.IsPure S) (h':T.IsPure S'):T.IsPure (S ⊓ S') :=
  ⟨(T.C ι).inf_mem h.1 h'.1, inf_le_left.trans h.2.1, fun t ht => by
    rw [infMemHSEq t h.1 h'.1, ← h.2.2 t ht, ← h'.2.2 t ht, inf_inf_distrib_right]⟩
/-- 取逆像保持T.IsPure -/
theorem IsPure.comapSubm2 (h:T.IsPure S) (g:Matrix κ ι ℤ) {B:T.Sub κ} (hB:T.IsPure B) :
    T.IsPure (S ⊓ B.comap g) := by
  refine ⟨T.inf_comap_mem_C g S h.1 B hB.1, inf_le_left.trans h.2.1, fun t ht => ?_⟩
  have le:T.scale t (T.o.pow ι) ≤ (T.scale t (T.o.pow κ)).comap g := by
    rw [← SMS.Sub.comapSmIff, ← mapEqUnits t g hSSIdMem]
    exact (monotoneA t (T.map_mem_C g _ hSSIdMem) hSSIdMem).2 (monoLe g le_rfl)
  rw [comapSm8 t g h.1 hB.1, ← h.2.2 t ht, ← hB.2.2 t ht, SMS.Sub.comapSmId3, ← inf_assoc, inf_right_comm S,
    inf_eq_left.2 (inf_le_left.trans (inf_le_right.trans le))]
/-- 取直和保持T.IsPure -/
theorem IsPure.dirSubmodules (h:T.IsPure S) {B:T.Sub κ} (hB:T.IsPure B) :
    T.IsPure (S.directSum B) ∧ T.locRank (S.directSum B) = T.locRank S+T.locRank B := by
  have e: ∀ t, T.scale t (T.o.pow (ι ⊕ κ)) = (T.scale t (T.o.pow ι)).directSum (T.scale t (T.o.pow κ)) := fun t => by
    rw [SMS.Sub.dirSubmodules2, dirSubmodules7 t hSSIdMem hSSIdMem]
  refine ⟨⟨T.directSum_mem_C S h.1 B hB.1, ?_, fun t ht => ?_⟩, ?_⟩
  · rw [SMS.Sub.dirSubmodules2]
    exact SMS.Sub.dirBd h.2.1 hB.2.1
  · rw [e, SMS.Sub.dirSubmodules3, h.2.2 t ht, hB.2.2 t ht, dirSubmodules7 t h.1 hB.1]
  · rw [locRank, e, T.rel13, ENNReal.toReal_add (relNe2 h.2.1 zero_le_one)
      (relNe2 hB.2.1 zero_le_one), locRank, locRank]
/-- 把T.rel化为实数嵌入 -/
private theorem IsPure.relEqReal47 (h:T.IsPure S) (h':T.IsPure S') (le:S' ≤ S) {φ:ℝ} (hφ:0 ≤ φ) :
    T.rel S (T.subA φ S') = ENNReal.ofReal (φ*(T.locRank S-T.locRank S')) := by
  have e := rel18 le φ
  rw [h.relEqReal26 hφ, h'.relEqReal26 hφ] at e
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hφ (valNonneg36 S')), e,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
/-- 改写证双向比较得S=S' -/
theorem IsPure.sId3 (h:T.IsPure S) (h':T.IsPure S') (le:S ≤ S') (e:T.locRank S' ≤ T.locRank S):S = S' :=
  le_antisymm le <| sBd h'.1 h.1 fun φ => T.strict <| by
    rw [h'.relEqReal47 h le φ.cast_nonneg]
    exact ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos φ.cast_nonneg (sub_nonpos.2 e))
/-- 把T.rel化为实数嵌入 -/
theorem IsPure.relEqReal (h:T.IsPure S) {t:ℝ} (ht:0 ≤ t) :
    T.rel S (T.scale t S) = ENNReal.ofReal (t*T.locRank S) := relEqReal6 h ht
/-- 用实数嵌入控制T.rel -/
theorem IsPure.relLeReal2 (h:T.IsPure S) (h':T.IsPure S') {φ:ℝ} (hφ:0 ≤ φ) :
    T.rel S (T.subA φ S') ≤ ENNReal.ofReal (φ*(T.locRank S-T.locRank (S ⊓ S'))) :=
  (T.relBd S (sup_le_sup_right inf_le_right _)).trans_eq (h.relEqReal47 (h.degLeN h') inf_le_left hφ)
/-- 验证高斯模型的T.SubSub -/
private theorem rangeGeInrBd (hS:S ∈ T.C ι) :
    T.SubSub (Set.range fun t:ℝ≥0 => T.o.pow ι ⊓ T.scale (-t) S) (T.inrBd S) ∧
      ∀ φ, Tendsto (fun t:ℝ≥0 => T.rel (T.inrBd S) (T.subA φ (T.o.pow ι ⊓ T.scale (-t) S))) atTop (𝓝 0) :=
  rangeGtRel2 (fun _ => (T.C ι).inf_mem hSSIdMem (T.scaleC _ S hS))
    (fun _ _ h => inf_le_inf_left _ (subNonnegLe (neg_le_neg (NNReal.coe_le_coe.2 h)) hS)) hSSIdMem fun _ => inf_le_left
/-- 由同余性核对T.rel的等式 -/
private theorem rel65 (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι) {φ:ℝ} (hφ:0 ≤ φ) :
    T.rel (T.inrBd S) (T.scale φ (T.o.pow ι)) = T.rel S (T.scale φ S) := by
  have lim := ((rangeGeInrBd hS).2 φ).add ((tendstoGtTop47 hS ho hφ).comp (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [zero_add] at lim
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun t => ?_) lim
  rw [Function.comp_apply, srId4 hS]
  exact rel18 ((rangeGeInrBd hS).1.2.1 _ ⟨t, rfl⟩) φ
/-- 将locRank值化为matZMod T S -/
private theorem inrEqMod (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι):T.locRank (T.inrBd S) = matZMod T S := by
  rw [locRank, rel65 hS ho zero_le_one, matZMod]
/-- 构造T.IsPure所需见证 -/
theorem inrBdBd (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι):T.IsPure (T.inrBd S) ∧ S ≤ T.inrBd S ∧
    Tendsto (fun φ => T.normLeN S φ/φ) atTop (𝓝 (T.locRank (T.inrBd S))) := by
  obtain ⟨mem, up, least⟩ := (rangeGeInrBd hS).1
  refine ⟨matUnique mem (least _ hSSIdMem (Set.forall_mem_range.2 fun _ => inf_le_left)) (r := matZMod T S)
    fun φ hφ => ?_, le_trans ?_ (up _ ⟨0, rfl⟩), inrEqMod hS ho ▸ tendstoGtTop43 hS ho⟩
  · rw [normLeN, rel65 hS ho hφ, relEqReal23 hS ho hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (matZNonneg S))]
  · simpa only [NNReal.coe_zero, neg_zero, sId hS, le_inf_iff, le_refl, and_true] using ho
/-- 改写得T.inrBd S≤S' -/
theorem inrBdBd2 (hS:S ∈ T.C ι) (h':T.IsPure S') (le:S ≤ S'):T.inrBd S ≤ S' := by
  refine (rangeGeInrBd hS).1.2.2 S' h'.1 (Set.forall_mem_range.2 fun t => ?_)
  have ht := T.scaleC (-t) S hS
  rw [← monotoneA t ((T.C ι).inf_mem hSSIdMem ht) h'.1, infMemHSEq t hSSIdMem ht, ← singleEqMul _ _ hS, add_neg_cancel,
    sId hS, ← h'.2.2 t t.2, inf_comm]
  exact inf_le_inf_right _ le
/-- 证明inrBd保持交 -/
theorem inrBdE4 (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι) (hS':S' ∈ T.C ι) (ho':S' ≤ T.o.pow ι) :
    T.inrBd (S ⊓ S') = T.inrBd S ⊓ T.inrBd S' := by
  obtain ⟨p, le, -⟩ := inrBdBd hS ho
  obtain ⟨p', le', -⟩ := inrBdBd hS' ho'
  have hi := (T.C ι).inf_mem hS hS'
  refine (inrBdBd hi (inf_le_left.trans ho)).1.sId3 (p.degLeN p') (inrBdBd2 hi (p.degLeN p') (inf_le_inf le le')) ?_
  have e := matMod15 p.1 p.2.1 p'.1 p'.2.1
  rw [← matMod12 p, ← matMod12 p', inrEqMod hS ho, inrEqMod hS' ho', ← matMod15 hS ho hS' ho'] at e
  rw [inrEqMod hi (inf_le_left.trans ho), matMod12 (p.degLeN p')]
  linarith [matZBd ((T.C ι).sup_mem hS hS') ((T.C ι).sup_mem p.1 p'.1) (sup_le p.2.1 p'.2.1) (sup_le_sup le le')]
/-- 改写证合并两次inrBd运算 -/
theorem inrBdE5 (g:Matrix κ ι ℤ) (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι) :
    T.inrBd ((T.inrBd S).map g) = T.inrBd (S.map g) := by
  obtain ⟨p, le, -⟩ := inrBdBd hS ho
  obtain ⟨q, le', -⟩ := inrBdBd (T.map_mem_C g _ p.1) (monoLe g p.2.1)
  have hg := T.map_mem_C g S hS
  refine ((inrBdBd hg (monoLe g ho)).1.sId3 q (inrBdBd2 hg q ((SMS.Sub.monoE g le).trans le')) ?_).symm
  have e := matMod17 g p.1 p.2.1
  rw [← matMod12 p, inrEqMod hS ho, matMod17 g hS ho] at e
  rw [inrEqMod hg (monoLe g ho), inrEqMod (T.map_mem_C g _ p.1) (monoLe g p.2.1)]
  linarith [matZBd (smsMem3 g hS) (smsMem3 g p.1) (inf_le_left.trans p.2.1) (inf_le_inf_right _ le)]
/-- 将T.locRank化为和 -/
theorem inrBd2 (g:Matrix κ ι ℤ) (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι) :
    T.locRank (T.inrBd S) = T.locRank (T.inrBd (S.map g))+T.locRank (T.inrBd (S ⊓ SMS.Sub.comap g ⊥)) := by
  rw [inrEqMod hS ho, inrEqMod (T.map_mem_C g S hS) (monoLe g ho), inrEqMod (smsMem3 g hS) (inf_le_left.trans ho),
    matMod17 g hS ho]
/-- 改写证locRank保持加法 -/
theorem inrBd3 (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι) (hS':S' ∈ T.C ι) (ho':S' ≤ T.o.pow ι) :
    T.locRank (T.inrBd (S ⊔ S'))+T.locRank (T.inrBd (S ⊓ S')) = T.locRank (T.inrBd S)+T.locRank (T.inrBd S') := by
  rw [inrEqMod hS ho, inrEqMod hS' ho', inrEqMod ((T.C ι).sup_mem hS hS') (sup_le ho ho'),
    inrEqMod ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho), matMod15 hS ho hS' ho']
/-- 选取n满足T.SubSub -/
theorem rangeEqCard {A:ℝ → T.Sub ι} (hA: ∀ b, T.IsPure (A b)) (anti:Antitone A)
    (int:Integrable fun b => T.locRank (A b)-if b < 0 then (Fintype.card ι:ℝ) else 0) :
    ∃ n ∈ T.L ι, T.SubSub (Set.range fun b => T.scale (-b) (A b)) n ∧
      T.toLatSys.logIdx n = ∫ b, (T.locRank (A b)-if b < 0 then (Fintype.card ι:ℝ) else 0) :=
  SAIsRing.rangeEqCard hA anti int
/-- 改写证Set.range为上确界 -/
theorem isLUBGt_2 {A:ℝ → T.Sub ι} (hA: ∀ b, T.IsPure (A b)) (_anti:Antitone A)
    (top: ∃ b, A b = T.o.pow ι) {n:T.Sub ι} (h:T.SubSub (Set.range fun b => T.scale (-b) (A b)) n)
    (hn:n ∈ T.L ι):IsLUB (Set.range fun b => T.scale (-b) (A b)) n := by
  obtain ⟨b, hb⟩ := top
  obtain ⟨N, hN, lub⟩ := exIsLUB (Set.forall_mem_range.2 fun b => T.scaleC (-b) _ (hA b).1)
    (φ := -b) ⟨b, by rw [← hb]⟩ hn h.2.1
  exact ⟨h.2.1, fun U hU => (h.2.2 N (T.L_le_C ι hN) lub.1).trans (lub.2 hU)⟩
end CSys
end APF
end
end

/- P.M97063 -/
section
open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace SMS.Sub
variable {R:Type} [CommRing R] {M:SMS.{u} R} {ρ κ κ':Type} [Fintype ρ] [Fintype κ] [Fintype κ']
/-- 把U.colImage化为映射 -/
theorem scalarEqMat (q:R) (U:M.Sub Unit):U.colImage (fun _:Unit => q) = U.map (q • (1:Matrix Unit Unit R)) := by
  rw [colImage]
  congr 1
  ext
  simp
/-- 将colImage值化为U -/
theorem smsEqU (U:M.Sub Unit):U.colImage (fun _:Unit => 1) = U := by rw [scalarEqMat, one_smul, matEqS]
/-- 将isUnitGtElim化为并 -/
theorem scalarIm4 (v:Matrix ρ Bool R) (U:Bool → M.Sub Unit) :
    isUnitGtElim v U = (U false).colImage (fun j => v j false) ⊔ (U true).colImage fun j => v j true := by
  simp [isUnitGtElim, sup_comm]
/-- 将isUnitGtElim值化为U -/
theorem matEqU (U:M.Sub Unit):isUnitGtElim (1:Matrix Unit Unit R) (fun _ => U) = U := by
  simpa [isUnitGtElim] using smsEqU U
/-- 按定义，将isUnitGtElim化为并 -/
theorem matEqInl (v:Matrix ρ κ R) (v':Matrix ρ κ' R) (U:κ → M.Sub Unit) (U':κ' → M.Sub Unit) :
    isUnitGtElim (fromCols v v') (Sum.elim U U') = isUnitGtElim v U ⊔ isUnitGtElim v' U' := by
  simp only [isUnitGtElim, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl
/-- 将isUnitGtElim值化为U.pow ρ -/
theorem mat133 [DecidableEq ρ] (U:M.Sub Unit):isUnitGtElim (1:Matrix ρ ρ R) (fun _ => U) = U.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) fun x hx => ?_
  · exact (monoE _ (nId U).ge).trans (arMemLe _ U)
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine (Finset.le_sup (f := fun i => colImage (fun j => (1:Matrix ρ ρ R) j i) U) (Finset.mem_univ i) :) ?_
    refine scalarImIff.2 ⟨x i, evalSm3.1 hx i, funext fun j => ?_⟩
    simp [Pi.single_apply,Matrix.one_apply,ite_smul]
end SMS.Sub
/-- 选取e使e'.eval V=e.eval U -/
theorem GenCases.polyEqMap {R:Type} [CommRing R] {A B:Type} {M:SMS.{u} R} {U:A → M.Sub Unit}
    {V:B → M.Sub Unit} (h: ∀ a, ∃ e:GenCases R B Unit, e.eval V = U a) {ι:Type} [Fintype ι] (e:GenCases R A ι) :
    ∃ e':GenCases R B ι, e'.eval V = e.eval U := by
  induction e with
  | gen a => exact h a
  | dirSubmodules _ _ ih ih' =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ih'
    exact ⟨a.dirSubmodules b, by simp only [GenCases.eval, ha, hb]⟩
  | map t ht _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨a.map t ht, by simp only [GenCases.eval, ha]⟩
  | elimRows t _ _ ih ih' =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ih'
    exact ⟨a.elimRows t b, by simp only [GenCases.eval, ha, hb]⟩
/-- 选取e使e.eval U=U a⊔U b -/
theorem GenCases.lId3 {R:Type} [CommRing R] {A:Type} {M:SMS.{u} R} (U:A → M.Sub Unit) (a b:A) :
    ∃ e:GenCases R A Unit, e.eval U = U a ⊔ U b := by
  refine ⟨((GenCases.gen a).dirSubmodules (.gen b)).map (fromCols 1 1) ⟨fromRows 1 0, fun _ _ => ?_⟩, ?_⟩
  · simp [fromCols_mul_fromRows]
  · simp only [GenCases.eval, SMS.Sub.directSumSubmsId, SMS.Sub.matEqS]
namespace CSys
variable {T:CSys} {ι:Type} [Fintype ι] {S S':T.Sub ι}
/-- 推出T.rel S S'≠∞ -/
theorem relNe6 (hS:S ∈ T.L ι) (hS':S' ∈ T.L ι):T.rel S S' ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin S hS).1, (T.fin S' hS').2⟩) (T.relBd2 S _ S')
/-- 把实数值化为差 -/
theorem rel4 (hS:S ∈ T.L ι) (hS':S' ∈ T.L ι) :
    (T.rel S S').toReal = T.toLatSys.logIdx (S ⊔ S')-T.toLatSys.logIdx S' := by
  rw [← comapNeEqInt ((T.L ι).sup_mem hS hS') hS', comapNe, T.relE, T.rel_eq_zero_of_le le_sup_right]
  simp
/-- 反证得S=S' -/
theorem sE17 (hS:S ∈ T.L ι) (hS':S' ∈ T.L ι) (le:S ≤ S')
    (h:T.toLatSys.logIdx S' ≤ T.toLatSys.logIdx S):S = S' := by
  by_contra hNeA
  exact (T.toLatSys.strictGtInt ι (show (⟨S, hS⟩:T.L ι) < ⟨S', hS'⟩ from le.lt_of_ne hNeA)).not_ge h
/-- 推出T.subA φ S∈T.L ι -/
theorem isomMem (φ:ℝ) (hS:S ∈ T.C ι):T.subA φ S ∈ T.L ι := T.sup_scale_mem_L φ S hS
/-- 推出T.subA φ S∈T.C ι -/
theorem subLeSupLeftMem (φ:ℝ) (hS:S ∈ T.C ι):T.subA φ S ∈ T.C ι := T.L_le_C ι (isomMem φ hS)
/-- 高斯模型中有S≤T.subA φ S -/
theorem admReflLe (φ:ℝ) (S:T.Sub ι):S ≤ T.subA φ S := le_sup_left
/-- 比较subA在φ'和φ处 -/
theorem shiftMonotoneLe {φ φ':ℝ} (h:φ ≤ φ') (S:T.Sub ι):T.subA φ' S ≤ T.subA φ S :=
  sup_le_sup_left (subNonnegLe h hSSIdMem) S
/-- 改写证线性组合得S∈T.L ι -/
theorem sMem8 (hS:S ∈ T.C ι) {c:ℝ} (h: ∀ φ, c ≤ T.toLatSys.logIdx (T.subA φ S)):S ∈ T.L ι := by
  rw [relIff hS, T.rel_eq_iSup_rel_sup_scale _ hSSIdMem S hS]
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (T.toLatSys.logIdx (T.subA 0 S)-c)) ENNReal.ofReal_ne_top
    (iSup_le fun φ => ?_)
  have le:T.subA φ S ≤ T.subA 0 S := shiftMonotoneLe φ.cast_nonneg S
  have e:T.o.pow ι ⊔ S ⊔ T.scale φ (T.o.pow ι) ≤ T.subA 0 S :=
    sup_le (sup_le (le_sup_of_le_right (sId hSSIdMem).ge) le_sup_left) (le_sup_right.trans le)
  refine (T.relBd3 e _).trans ?_
  have h₀ := isomMem 0 hS
  have h₁ := isomMem φ hS
  refine (ENNReal.le_ofReal_iff_toReal_le (relNe6 h₀ h₁) (sub_nonneg.2 (h 0))).2 ?_
  refine (rel4 h₀ h₁).trans_le ?_
  rw [sup_eq_left.2 le]
  linarith [h φ]
end CSys
end APF
end
end

/- P.M33814 -/
section
open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF
namespace InfRows
open SMS SMS.Sub CSys
variable {T:CSys} {ι κ:Type} [Fintype ι] [Fintype κ] {S S':T.Sub ι}
/-- 子模系中T.rel与∞不等 -/
theorem relNe2 (hS:S ∈ T.C ι) (φ:ℝ):T.rel S (T.scale φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨relNe3 hS, (T.fin _ (hSTendstoMem φ (T.pow_mem ι))).2⟩)
    (T.relBd2 _ _ _)
/-- 比较normLeN在S和S'处 -/
theorem eNNRealToRealMonoLe (hS':S' ∈ T.C ι) (h:S ≤ S') (φ:ℝ):T.normLeN S φ ≤ T.normLeN S' φ :=
  ENNReal.toReal_mono (relNe2 hS' φ) (T.relBd3 h _)
/-- 比较locRank在S和S'处 -/
theorem hSLe (hS':S' ∈ T.C ι) (h:S ≤ S'):T.locRank S ≤ T.locRank S' := eNNRealToRealMonoLe hS' h 1
/-- 双向比较得T.inrBd S=S -/
theorem inrEqS (hS:T.IsPure S):T.inrBd S = S :=
  le_antisymm (inrBdBd2 hS.1 hS le_rfl) (inrBdBd hS.1 hS.2.1).2.1
/-- 推出S.map t≤T.o.pow κ -/
theorem monoLe (t:Matrix κ ι ℤ) (h:S ≤ T.o.pow ι):S.map t ≤ T.o.pow κ :=
  (monoE t h).trans (arMemLe t T.o)
/-- 用和控制T.normLeN -/
theorem relBd51 (hS:S ∈ T.C ι) (hS':S' ∈ T.C ι) (φ:ℝ) :
    T.normLeN S φ ≤ (T.rel S (T.subA φ S')).toReal+T.normLeN S' φ := by
  have h := T.relBd2 S (T.subA φ S') (T.scale φ (T.o.pow ι))
  rw [subA, T.relE] at h
  have fin:T.rel S (T.subA φ S') ≠ ∞ :=
    ne_top_of_le_ne_top (relNe2 hS φ) (T.relBd S le_sup_right)
  rw [normLeN, normLeN, ← ENNReal.toReal_add fin (relNe2 hS' φ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, relNe2 hS' φ⟩) h
/-- 由同余性传递T.IsPure条件 -/
theorem tendstoGt32 {α:Type} {l:Filter α} [l.NeBot] {A:α → T.Sub ι} (hA: ∀ x, T.IsPure (A x))
    (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι) (h: ∀ φ, Tendsto (fun x => T.normLeN (A x) φ) l (𝓝 (T.normLeN S φ))) :
    T.IsPure S ∧ Tendsto (fun x => T.locRank (A x)) l (𝓝 (T.locRank S)) := by
  refine ⟨(mul63 hS ho).2 fun φ hφ => tendsto_nhds_unique (h φ) ?_, h 1⟩
  exact ((h 1).const_mul φ).congr fun x => ((mul63 (hA x).1 (hA x).2.1).1 (hA x) φ hφ).symm
/-- 选取S满足T.IsPure -/
theorem tendstoBd20 {A:ℕ → T.Sub ι} (hA: ∀ n, T.IsPure (A n)) (mono:Monotone A) :
    ∃ S, T.IsPure S ∧ (∀ n, A n ≤ S) ∧ Tendsto (fun n => T.locRank (A n)) atTop (𝓝 (T.locRank S)) := by
  obtain ⟨⟨hS, le, lub⟩, lim⟩ := rangeGtRel2 (A := fun t:ℝ≥0 => A ⌊t⌋₊) (fun _ => (hA _).1)
    (mono.comp Nat.floor_mono) hSSIdMem fun _ => (hA _).2.1
  set S := T.sub81 (Set.range fun t:ℝ≥0 => A ⌊t⌋₊)
  have le': ∀ n, A n ≤ S := fun n => le _ ⟨n, by simp⟩
  have ho:S ≤ T.o.pow ι := lub _ hSSIdMem (by rintro _ ⟨t, rfl⟩; exact (hA _).2.1)
  refine (fun h => ⟨S, h.1, le', h.2⟩) (tendstoGt32 hA hS ho fun φ => ?_)
  have lim':Tendsto (fun n => (T.rel S (T.subA φ (A n))).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((lim φ).comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using lim'.const_sub (T.normLeN S φ)) tendsto_const_nhds
    (fun n => ?_) fun n => eNNRealToRealMonoLe hS (le' n) φ
  exact sub_le_iff_le_add'.2 (relBd51 hS (hA n).1 φ)
/-- 选取S满足T.IsPure -/
theorem tendstoBd21 {A:ℕ → T.Sub ι} (hA: ∀ n, T.IsPure (A n)) (anti:Antitone A) :
    ∃ S, T.IsPure S ∧ (∀ n, S ≤ A n) ∧ Tendsto (fun n => T.locRank (A n)) atTop (𝓝 (T.locRank S)) := by
  obtain ⟨⟨hS, le, -⟩, lim⟩ := rangeGtRel (A := fun t:ℝ => A ⌊t⌋₊) (fun _ => (hA _).1)
    (anti.comp_monotone Nat.floor_mono)
  set S := T.sub56 (Set.range fun t:ℝ => A ⌊t⌋₊)
  have le': ∀ n, S ≤ A n := fun n => le _ ⟨n, by simp⟩
  refine (fun h => ⟨S, h.1, le', h.2⟩) (tendstoGt32 hA hS ((le' 0).trans (hA 0).2.1) fun φ => ?_)
  have lim':Tendsto (fun n => (T.rel (A n) (T.subA φ S)).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((lim φ).comp tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using lim'.add_const (T.normLeN S φ))
    (fun n => eNNRealToRealMonoLe (hA n).1 (le' n) φ) fun n => relBd51 (hA n).1 hS φ
variable (T ι) in
/-- 取满足T.IsPure S的子型 -/
def SubCarrier:Type := {S:T.Sub ι // T.IsPure S}
/-- 定义subCarrier2 -/
def subCarrier2 (S:T.Sub ι) (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι):SubCarrier T ι := ⟨T.inrBd S, (inrBdBd hS ho).1⟩
/-- 为SubCarrier给出SemilatticeInf -/
instance:SemilatticeInf (SubCarrier T ι) := Subtype.semilatticeInf fun _ _ => IsPure.degLeN
/-- 推出S≤(subCarrier2 S hS ho).1 -/
theorem sLeCarrier (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι):S ≤ (subCarrier2 S hS ho).1 := (inrBdBd hS ho).2.1
/-- 赋予SubCarrier T ι格结构 -/
instance:Lattice (SubCarrier T ι) where
  sup X Y := subCarrier2 (X.1 ⊔ Y.1) ((T.C ι).sup_mem X.2.1 Y.2.1) (sup_le X.2.2.1 Y.2.2.1)
  le_sup_left _ _ := le_sup_left.trans (sLeCarrier _ _)
  le_sup_right _ _ := le_sup_right.trans (sLeCarrier _ _)
  sup_le X Y Z h h' := inrBdBd2 ((T.C ι).sup_mem X.2.1 Y.2.1) Z.2 (sup_le h h')
  __ := (inferInstance:SemilatticeInf (SubCarrier T ι))
/-- 改写证locRank保持加法 -/
theorem add152 (X Y:SubCarrier T ι):T.locRank (X ⊔ Y).1+T.locRank (X ⊓ Y).1 = T.locRank X.1+T.locRank Y.1 := by
  have e := inrBd3 X.2.1 X.2.2.1 Y.2.1 Y.2.2.1
  rwa [inrEqS X.2, inrEqS Y.2, inrEqS (X.2.degLeN Y.2)] at e
/-- 用外延性证函数严格单调 -/
theorem strictMonoGt:StrictMono fun X:SubCarrier T ι => T.locRank X.1 := fun X Y h =>
  lt_of_not_ge fun h' => h.ne (Subtype.ext (X.2.sId3 Y.2 h.le h'))
/-- 为SubCarrier T ι给出RLat -/
instance:RLat (SubCarrier T ι) where
  val X := T.locRank X.1
  val_sup_add_val_inf := add152
  strict := strictMonoGt
  up A h _ := (tendstoBd20 (fun n => (A n).2) h).elim fun S hS => ⟨⟨S, hS.1⟩, hS.2⟩
  down A h _ := (tendstoBd21 (fun n => (A n).2) h).elim fun S hS => ⟨⟨S, hS.1⟩, hS.2⟩
/-- 由subCarrier2构造subCarrier -/
def subCarrier (t:Matrix κ ι ℤ) (X:SubCarrier T ι):SubCarrier T κ :=
  subCarrier2 (X.1.map t) (T.map_mem_C t _ X.2.1) (monoLe t X.2.2.1)
/-- 子模系中subCarrier单调 -/
theorem monotoneCarrier (t:Matrix κ ι ℤ):Monotone (subCarrier (T := T) t) := fun X Y h =>
  inrBdBd2 (T.map_mem_C t _ X.2.1) (subCarrier t Y).2 ((monoE t h).trans (sLeCarrier _ _))
/-- 将T.locRank化为和 -/
theorem inrBd8 (hS:T.IsPure S) (t:Matrix κ ι ℤ) :
    T.locRank S = T.locRank (T.inrBd (S.map t))+T.locRank (S ⊓ Sub.comap t ⊥) := by
  have e := inrBd2 t hS.1 hS.2.1
  rwa [inrEqS hS, inrEqS (hS.comapSubm2 t subEqZero3.1)] at e
/-- 用RLat.rkDist X Y控制RLat.rkDist -/
theorem subCarrierBd (t:Matrix κ ι ℤ) (X Y:SubCarrier T ι):RLat.rkDist (subCarrier t X) (subCarrier t Y) ≤ RLat.rkDist X Y := by
  refine RLat.subLeLeSupLe (monotoneCarrier t) (fun X Y h => ?_) X Y
  have h':T.locRank (Y.1 ⊓ Sub.comap t ⊥) ≤ T.locRank (X.1 ⊓ Sub.comap t ⊥) :=
    hSLe (X.2.comapSubm2 t subEqZero3.1).1 (inf_le_inf_right _ h)
  change T.locRank (T.inrBd (X.1.map t))-T.locRank (T.inrBd (Y.1.map t)) ≤ T.locRank X.1-T.locRank Y.1
  linarith [inrBd8 X.2 t, inrBd8 Y.2 t]
end InfRows
end APF
end
end

/- P.M29283 -/
section
open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace APF
namespace SMS.Sub
variable {R:Type} [CommRing R] {M:SMS.{0} R} {ι κ:Type} [Fintype ι] [Fintype κ]
open Classical in
/-- 取smul为S.map (q•1) -/
def smul (q:R) (S:M.Sub ι):M.Sub ι := S.map (q • 1)
/-- 把数乘化为映射 -/
theorem smulEqMat [DecidableEq ι] (q:R) (S:M.Sub ι):S.smul q = S.map (q • (1:Matrix ι ι R)) := by
  unfold smul
  congr!
/-- 化简证属于(S.smul q).1的判据 -/
theorem smulIff {q:R} {S:M.Sub ι} {y}:y ∈ (S.smul q).1 ↔ ∃ x ∈ S.1, q • x = y := by
  simp only [smul, specIffTop, actE, arEqEval]
/-- 高斯模型中有S.smul q≤S -/
theorem smulLeS (q:R) (S:M.Sub ι):S.smul q ≤ S := fun _ hy =>
  let ⟨_, hx, e⟩ := smulIff.1 hy
  e ▸ S.1.smul_mem q hx
/-- 把smul化为并 -/
theorem smul12 (q:R) (S S':M.Sub ι):(S ⊔ S').smul q = S.smul q ⊔ S'.smul q := subSubmodules _ S S'
/-- 改写得S.smul 1=S -/
theorem smulEqS (S:M.Sub ι):S.smul 1 = S := by classical rw [smulEqMat, one_smul, matEqS]
/-- 推出S.smul (p*q)=(S.smul q).smul p -/
theorem smul13 (p q:R) (S:M.Sub ι):S.smul (p*q) = (S.smul q).smul p := by
  classical simp only [smulEqMat, hIdL, Matrix.smul_mul, Matrix.one_mul, smul_smul]
/-- 把smul化为映射 -/
theorem smul8 (q:R) (t:Matrix κ ι R) (S:M.Sub ι):(S.map t).smul q = (S.smul q).map t := by
  classical simp only [smulEqMat, hIdL, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
/-- 把smul化为直和 -/
theorem dirEqSmul (q:R) (S:M.Sub ι) (B:M.Sub κ):(S.directSum B).smul q = (S.smul q).directSum (B.smul q) := by
  classical
  rw [smulEqMat, smulEqMat, smulEqMat, ← dirSubmodules6, ← fromBlocks_one, fromBlocks_smul, smul_zero, smul_zero]
/-- 逐点，把smul化为幂 -/
theorem smul11 (q:R) (U:M.Sub Unit):(U.pow ι).smul q = (U.smul q).pow ι := by
  refine aEqB fun y => ?_
  simp only [smulIff, evalSm3]
  refine ⟨fun ⟨x, hx, e⟩ i => ⟨_, hx i, e ▸ rfl⟩, fun h => ?_⟩
  choose x hx e using h
  exact ⟨fun i => x i (), hx, funext fun i => congrFun (e i) ()⟩
/-- 把smul化为交 -/
theorem comapEqSmul [DecidableEq κ] {q:R} (t:Matrix κ ι R) {S:M.Sub ι} {B:M.Sub κ}
    (h:(S.map t ⊔ B) ⊓ comap (q • (1:Matrix κ κ R)) ⊥ = ⊥) :
    (S ⊓ B.comap t).smul q = S.smul q ⊓ (B.smul q).comap t := by
  refine aEqB fun y => ?_
  simp only [smulIff, iffIff, sysActIff]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, _, hx', (map_smul _ _ _).symm⟩
  · rintro ⟨⟨x, hx, rfl⟩, b, hb, e⟩
    have:arAct M.W t x-b ∈ (⊥ : M.Sub κ).1 := h ▸ iffIff.2
      ⟨Submodule.sub_mem_sup ⟨x, hx, rfl⟩ hb, sysActIff.2 (subIff3.2 (by
        rw [actE, arEqEval, smul_sub, e, map_smul, sub_self]))⟩
    exact ⟨x, ⟨hx, sub_eq_zero.1 (subIff3.1 this) ▸ hb⟩, rfl⟩
/-- 改写得S≤S.smul p⊔S.smul q -/
theorem sLeSmul {p q:R} (h:IsCoprime p q) (S:M.Sub ι):S ≤ S.smul p ⊔ S.smul q := by
  obtain ⟨a, b, e⟩ := h
  refine fun x hx => addIff3.2
    ⟨_, smulIff.2 ⟨_, S.1.smul_mem a hx, rfl⟩, _, smulIff.2 ⟨_, S.1.smul_mem b hx, rfl⟩, ?_⟩
  rw [smul_smul, smul_smul, ← add_smul, mul_comm p, mul_comm q, e, one_smul]
end SMS.Sub
namespace CSys
open SMS.Sub
variable {T:CSys} {ι κ:Type} [Fintype ι] [Fintype κ] {S S':T.Sub ι} {q:ℤ} {t:ℝ}
/-- 推出S.smul q∈T.C ι -/
theorem smulMem (q:ℤ) (hS:S ∈ T.C ι):S.smul q ∈ T.C ι := T.map_mem_C _ S hS
/-- 将T.scale化为smul -/
theorem smulE (t:ℝ) (q:ℤ) (hS:S ∈ T.C ι):T.scale t (S.smul q) = (T.scale t S).smul q := mapEqUnits t _ hS
variable (T q t) in
/-- 要求LocSm2含mem及eq -/
structure LocSm2 (S:T.Sub ι):Prop where
  mem:S ∈ T.C ι
  eq:S.smul q = T.scale t S
namespace LocSm2
/-- 改写得T.LocSm2 q t (T.scale s S) -/
theorem rkEqSm (h:T.LocSm2 q t S) (s:ℝ):T.LocSm2 q t (T.scale s S) :=
  ⟨T.scaleC s S h.mem, by rw [← smulE s q h.mem, h.eq, ← singleEqMul _ _ h.mem, ← singleEqMul _ _ h.mem, add_comm]⟩
/-- 改写得T.LocSm2 q t (S⊔S') -/
theorem smEqTop (h:T.LocSm2 q t S) (h':T.LocSm2 q t S'):T.LocSm2 q t (S ⊔ S') :=
  ⟨(T.C ι).sup_mem h.mem h'.mem, by rw [smul12, h.eq, h'.eq, supMemHSEq t h.mem h'.mem]⟩
/-- 改写证映射保持T.LocSm2 -/
theorem map (h:T.LocSm2 q t S) (g:Matrix κ ι ℤ):T.LocSm2 q t (S.map g) :=
  ⟨T.map_mem_C g S h.mem, by rw [smul8, h.eq, mapEqUnits t g h.mem]⟩
/-- 取直和保持T.LocSm2 -/
theorem dirSubmodules (h:T.LocSm2 q t S) {B:T.Sub κ} (h':T.LocSm2 q t B):T.LocSm2 q t (S.directSum B) :=
  ⟨T.directSum_mem_C S h.mem B h'.mem, by rw [dirEqSmul, h.eq, h'.eq, dirSubmodules7 t h.mem h'.mem]⟩
/-- 改写得T.LocSm2 q t (U.pow ι) -/
theorem pow {U:T.Sub Unit} (h:T.LocSm2 q t U) (ι:Type) [Fintype ι]:T.LocSm2 q t (U.pow ι) :=
  ⟨comapLinMap h.mem, by rw [SMS.Sub.smul11, h.eq, univSupEq t h.mem]⟩
variable (ho:T.LocSm2 q t T.o)
include ho
/-- 改写证交为底元 -/
theorem comapEqBot7 [DecidableEq ι] (h:T.LocSm2 q t S):S ⊓ SMS.Sub.comap (q • (1:Matrix ι ι ℤ)) ⊥ = ⊥ := by
  refine le_bot_iff.1 (sBd (T.inf_comap_mem_C _ S h.mem ⊥ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => ?_)
  have hB := (ho.pow ι).rkEqSm φ
  have hS := h.smEqTop hB
  have e := T.rel8 (q • (1:Matrix ι ι ℤ)) (le_sup_right:T.scale φ (T.o.pow ι) ≤ S ⊔ _)
  rw [← smulEqMat, ← smulEqMat, hB.eq, hS.eq, relEqReal t hS.mem hB.mem] at e
  have fin := relNe6 (isomMem φ h.mem) (hSTendstoMem φ (T.pow_mem ι))
  have e₀ := (ENNReal.add_right_inj fin).1 ((add_zero _).trans e)
  exact (inf_le_inf_right _ le_sup_left).trans ((T.strict e₀.symm).trans le_sup_right)
/-- 取逆像保持T.LocSm2 -/
theorem comapSubm2 (h:T.LocSm2 q t S) (g:Matrix κ ι ℤ) {B:T.Sub κ} (h':T.LocSm2 q t B) :
    T.LocSm2 q t (S ⊓ B.comap g) := by
  classical
  exact ⟨T.inf_comap_mem_C g S h.mem B h'.mem, by
    rw [comapEqSmul g (ho.comapEqBot7 ((h.map g).smEqTop h')), h.eq, h'.eq, comapSm8 t g h.mem h'.mem]⟩
/-- 对e归纳得T.LocSm2 q t (e.eval U) -/
theorem eval {A:Type} {U:A → T.Sub Unit} (hU: ∀ a, T.LocSm2 q t (U a)) (e:GenCases ℤ A ι) :
    T.LocSm2 q t (e.eval U) := by
  induction e with
  | gen a => exact hU a
  | dirSubmodules _ _ ih ih' => exact ih.dirSubmodules ih'
  | map g _ _ ih => exact ih.map g
  | elimRows g _ _ ih ih' => exact ho.comapSubm2 ih g ih'
/-- 双向比较得T.LocSm2 q t S -/
theorem leGen {A:Type} {U:A → T.Sub Unit} (gen:T.toLatSys.GeneralPositionA U) (hU: ∀ a, T.LocSm2 q t (U a))
    (hS:S ∈ T.L ι):T.LocSm2 q t S := by
  have hC := T.L_le_C ι hS
  refine ⟨hC, le_antisymm ?_ ?_⟩
  all_goals
    refine T.aLeB3 fun ε hε => ?_
    obtain ⟨e, he⟩ := gen.2 ι S hS ε hε
    have hE := ho.eval hU e
    refine (T.relBd2 _ ((e.eval U).smul q) _).trans (le_trans (add_le_add ?_ ?_) he.le)
  · exact T.relBd5 _ _ _
  · rw [hE.eq, relEqReal t hE.mem hC]
  · rw [hE.eq, relEqReal t hC hE.mem]
  · exact T.relBd5 _ _ _
/-- 双向比较得T.LocSm2 q t S -/
theorem smulGen {A:Type} {U:A → T.Sub Unit} (gen:T.toLatSys.GeneralPositionA U) (hU: ∀ a, T.LocSm2 q t (U a))
    (hS:S ∈ T.C ι):T.LocSm2 q t S := by
  have hw: ∀ φ, (T.subA φ S).smul q = T.scale t (T.subA φ S) := fun φ => (ho.leGen gen hU (isomMem φ hS)).eq
  have hq := smulMem q hS
  have ht := T.scaleC t S hS
  refine ⟨hS, le_antisymm (sBd hq ht fun φ => ?_) (sBd ht hq fun φ => ?_)⟩
  · rw [subA, T.scale_sup_scale t φ S hS, ← subA, ← hw]
    exact monoE _ (admReflLe _ S)
  · refine ((monotoneA t hS (subLeSupLeftMem φ hS)).2 (admReflLe φ S)).trans ?_
    rw [← hw, subA, smul12]
    exact sup_le_sup_left (smulLeS _ _) _
end LocSm2
/-- 化简证环化简证极限为零 -/
theorem tendstoGtRel11 (hS:S ∈ T.C ι) (φ:ℝ) :
    Tendsto (fun k:ℕ => T.rel (T.scale k S) (T.scale φ (T.o.pow ι))) atTop (𝓝 0) := by
  have h := (T.tails _ (isomMem 0 hS)).comp
    (tendsto_atTop_add_const_right _ (-φ) (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun k => ?_
  refine le_trans ?_ le_self_add
  rw [show φ = k + -(k + -φ) by ring, singleEqMul _ _ hSSIdMem, relEqReal _ hS (T.scaleC _ _ hSSIdMem)]
  simpa using T.relBd3 (admReflLe 0 S) _
section Prime
variable {ℓ:ℕ} (h: ∀ {ι:Type} [Fintype ι], ∀ S ∈ T.C ι, S.smul (ℓ:ℤ) = T.scale 1 S)
include h
/-- 归纳，将smul值化为T.scale k S -/
theorem smul16 (hS:S ∈ T.C ι) (k:ℕ):S.smul ((ℓ:ℤ)^k) = T.scale k S := by
  induction k with
  | zero => rw [pow_zero, SMS.Sub.smulEqS, Nat.cast_zero, sId hS]
  | succ k ih => rw [pow_succ', SMS.Sub.smul13, ih, h _ (T.scaleC _ S hS), ← singleEqMul _ _ hS, Nat.cast_succ, add_comm]
/-- 改写证双向比较得S.smul q=S -/
theorem smulEqS2 (hq:IsCoprime q ℓ) (hS:S ∈ T.C ι):S.smul q = S := by
  refine le_antisymm (smulLeS q S) (sBd hS (smulMem q hS) fun φ => T.strict (le_zero_iff.1 ?_))
  refine ge_of_tendsto' (tendstoGtRel11 hS φ) fun k => ?_
  have e := sLeSmul (hq.pow_right (n := k)) S
  rw [smul16 h hS] at e
  refine (T.relBd3 e _).trans ((T.relBd9 _ _ _ _).trans ?_)
  rw [T.relEqZero2, zero_add]
/-- 用幂律得T.SMSSub ℓ -/
theorem padicDvdHq (hℓ:ℓ.Prime):T.SMSSub ℓ := fun {ι} _ _ S hS q hq => by
  have := Fact.mk hℓ
  obtain ⟨q', e⟩ := padicValInt_dvd (p := ℓ) q
  have hq':IsCoprime q' ℓ := ((Nat.prime_iff_prime_int.1 hℓ).coprime_iff_not_dvd.2 fun ⟨c, hc⟩ => by
    have:(ℓ:ℤ)^(padicValInt ℓ q+1) ∣ q := ⟨c, by rw [pow_succ, mul_assoc, ← hc, ← e]⟩
    simpa [hq] using (padicValInt_dvd_iff _ q).1 this).symm
  rw [← smulEqMat, ← smul16 h hS]
  nth_rw 1 [e]
  rw [SMS.Sub.smul13, smulEqS2 h hq' hS]
end Prime
end CSys
end APF
end
end

/- P.M00142 -/
section
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace APF.ToLeLeLeInf
open CSys SAIsRing
/-- 分类证函数反单调 -/
theorem antitoneGt3 {m:ℝ} (hm:0 ≤ m):Antitone fun b:ℝ => if b < 0 then m else 0 := fun x y h => by
  by_cases hy:y < 0
  · simp [hy, h.trans_lt hy]
  · simp only [hy, ite_false]
    positivity
/-- 以乘φ的积约束积分 -/
theorem intLeMul5 {V l:ℝ → ℝ} {B φ:ℝ} (mono:Monotone V) (le: ∀ t, V t ≤ B) (hφ:0 ≤ φ)
    (anti:Antitone l) (inc: ∀ t, l t ≤ V t-V (t-φ)) {a c:ℝ} (h:a ≤ c) :
    ∫ t in a..c, l t ≤ φ*(B-V (a-φ)) := by
  have int: ∀ x y, IntervalIntegrable V volume x y := fun _ _ => mono.intervalIntegrable
  have isIntIff:IntervalIntegrable (fun t => V (t-φ)) volume a c :=
    Monotone.intervalIntegrable fun _ _ h => mono (sub_le_sub_right h φ)
  have sum := intervalIntegral.integral_mono_on h anti.intervalIntegrable ((int a c).sub isIntIff) fun t _ => inc t
  rw [intervalIntegral.integral_sub (int a c) isIntIff, intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm (int _ _) (int _ _) (int _ _),
    intervalIntegral.integral_symm (a-φ) a, intervalIntegral.integral_symm (c-φ) c] at sum
  have top := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self c hφ) (int _ _) intervalIntegrable_const
    fun t _ => le t
  have bottomA := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self a hφ) intervalIntegrable_const
    (int _ _) fun t ht => mono ht.1
  rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at top bottomA
  linarith
/-- 用B控制积分 -/
theorem intLeB2 {V l:ℝ → ℝ} {B φ m:ℝ} (mono:Monotone V) (le: ∀ t, V t ≤ B)
    (hφ:0 < φ) (hm:0 ≤ m) (tail:Tendsto (fun t => V (-t)+t*m) atTop (𝓝 0)) (anti:Antitone l)
    (inc: ∀ t, l t ≤ V t-V (t-φ)) (int:Integrable fun t => l t/φ-if t < 0 then m else 0) :
    (∫ t, (l t/φ-if t < 0 then m else 0))-m*φ ≤ B := by
  have lim := intervalIntegral_tendsto_integral int tendsto_neg_atTop_atBot tendsto_id
  have lim' := (tail.comp (tendsto_atTop_add_const_right _ φ tendsto_id)).const_sub (B+m*φ)
  rw [sub_zero] at lim'
  refine sub_le_iff_le_add.2 (le_of_tendsto_of_tendsto lim lim' ((eventually_ge_atTop 0).mono fun c hc => ?_))
  have hc': -c ≤ 0 := neg_nonpos.2 hc
  have main := intLeMul5 mono le hφ.le anti inc (hc'.trans hc)
  rw [← div_le_iff₀' hφ, ← neg_add'] at main
  simp only [id, Function.comp_apply]
  rw [intervalIntegral.integral_sub (anti.intervalIntegrable.div_const φ) (antitoneGt3 hm).intervalIntegrable,
    stepEqIoc hc' hc (antitoneGt3 hm), intervalIntegral.integral_div]
  linarith
variable {T:CSys} {ι:Type} [Fintype ι] {n S:T.Sub ι}
/-- 通过logIdx构造int33 -/
private def int33 (n:T.Sub ι) (t:ℝ):ℝ := T.toLatSys.logIdx (n ⊓ T.scale (-t) (T.o.pow ι))
/-- 交属于T.L ι -/
private theorem infMemMem (hn:n ∈ T.L ι) (t:ℝ):n ⊓ T.scale t (T.o.pow ι) ∈ T.L ι :=
  (T.L ι).inf_mem hn (hSTendstoMem t (T.pow_mem ι))
/-- 高斯模型中int33 n单调 -/
private theorem monotone38 (hn:n ∈ T.L ι):Monotone (int33 n) := fun _ _ h =>
  intIdBd (infMemMem hn _) (infMemMem hn _) (inf_le_inf_left n (subNonnegLe (neg_le_neg h) hSSIdMem))
/-- 用差控制T.normLeN -/
private theorem subBd47 (hn:n ∈ T.L ι) (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι) {t φ:ℝ}
    (le:T.scale (-t) S ≤ n) (hφ:0 ≤ φ):T.normLeN S φ ≤ int33 n t-int33 n (t-φ) := by
  have low:T.scale (-(t-φ)) (T.o.pow ι) ≤ T.scale (-t) (T.o.pow ι) := subNonnegLe (by linarith) hSSIdMem
  refine ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (monotone38 hn (sub_le_self t hφ))) ?_
  rw [int33, int33, ← relEqReal12 (infMemMem hn _) (infMemMem hn _) (inf_le_inf_left n low),
    ← relEqReal (-t) hS (toRealAddMem φ), add61, show -t+φ = -(t-φ) by ring]
  refine (T.relBd3 (le_inf le ((monotoneA _ hS hSSIdMem).2 ho)) _).trans_eq (T.rel3 ?_)
  rw [← inf_assoc, inf_right_comm n _ n, inf_idem]
/-- 环化简证极限为零 -/
private theorem tendstoGtCard3 (hn:n ∈ T.L ι) :
    Tendsto (fun t => int33 n (-t)+t*Fintype.card ι) atTop (𝓝 0) := by
  have lim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails n hn) (fun _ => zero_le)
      fun _ => le_add_self)
  simpa only [ENNReal.toReal_zero, neg_zero] using lim.neg.congr fun t => by
    have ht := hSTendstoMem t (T.pow_mem ι)
    rw [Function.comp_apply, ← T.rel_inf, inf_comm, relEqReal12 ht (infMemMem hn t) inf_le_right,
      ENNReal.toReal_ofReal (sub_nonneg.2 (intIdBd ht (infMemMem hn t) inf_le_right)), intE6 t (T.pow_mem ι),
      LatSys.intEqZero, int33, neg_neg]
    ring
/-- 用logIdx控制差 -/
theorem cardBd73 (hn:n ∈ T.L ι) {A:ℝ → T.Sub ι} (hA: ∀ b, A b ∈ T.C ι)
    (ho: ∀ b, A b ≤ T.o.pow ι) (anti:Antitone A) (le: ∀ b, T.scale (-b) (A b) ≤ n) {φ:ℝ} (hφ:0 < φ)
    (int:Integrable fun b => T.normLeN (A b) φ/φ-if b < 0 then (Fintype.card ι:ℝ) else 0) :
    (∫ b, (T.normLeN (A b) φ/φ-if b < 0 then (Fintype.card ι:ℝ) else 0))-Fintype.card ι*φ ≤
      T.toLatSys.logIdx n :=
  intLeB2 (monotone38 hn) (fun _ => intIdBd hn (infMemMem hn _) inf_le_left) hφ
    (Nat.cast_nonneg _) (tendstoGtCard3 hn) (fun x _ h => eNNRealToRealMonoLe (ho x) (anti h) hφ.le)
    (fun b => subBd47 hn (hA b) (ho b) (le b) hφ.le) int
end APF.ToLeLeLeInf
end
end

/- P.M68834 -/
section
open MeasureTheory ProbabilityTheory
noncomputable section
namespace APF
open RMA
/-- 线性组合求bivariateTail的值 -/
theorem lawCombinationEq {p q r p' q' r':ℝ} (h₁:p^2 = p'^2) (h₂:p*q = p'*q')
    (h₃:q^2+r^2 = q'^2+r'^2) (a b:ℝ):bivariateTail p q r a b = bivariateTail p' q' r' a b := by
  have law:mes5 p q r = mes5 p' q' r' := by
    refine mesDualEq (mesAux9 _ _ _) (mesAux9 _ _ _) fun s _ t _ => ?_
    rw [exp24, exp24]
    congr 2
    linear_combination s^2*h₁+2*s*t*h₂+t^2*h₃
  rw [← real2, law, real2]
/-- 化简得∫ z,z.1^2∂mes5 p q r=p^2 -/
theorem intEqPow3 (p q r:ℝ): ∫ z, z.1^2 ∂mes5 p q r = p^2 := by
  have h := intEqPow p 0 0
  rw [intEqReal _ _ _ (by fun_prop)] at h ⊢
  simpa using h
/-- 将积分化为q^2+r^2 -/
theorem intEqPow2 (p q r:ℝ): ∫ z, z.2^2 ∂mes5 p q r = q^2+r^2 := by
  have h := intEqPow 0 q r
  rw [intEqReal _ _ _ (by fun_prop)] at h ⊢
  simpa only [zero_mul, zero_sub, neg_sq] using h
/-- 环化简合并幂与和的条件 -/
theorem L2F.powEqMat3 {L:Type*} [CRL L] {x y:L2F L} {p q r:ℝ}
    (h: ∀ a b, val (x.step a ⊓ y.step b) = bivariateTail p q r a b) :
    radius x^2 = p^2 ∧ cPair x y = p*q ∧ radius y^2 = q^2+r^2 := by
  have law:L2F.rankMeas x y = mes5 p q r :=
    L2F.mesE _ _ fun a b => (real2 p q r a b).trans (h a b).symm
  have fst:radius x^2 = p^2 := by
    rw [L2F.powEqInt, ← L2F.mapMes x y, integral_map (by fun_prop) (by fun_prop), law,
      intEqPow3]
  have snd:radius y^2 = q^2+r^2 := by
    rw [L2F.powEqInt, ← L2F.mapsndMes x y, integral_map (by fun_prop) (by fun_prop), law,
      intEqPow2]
  refine ⟨fst, ?_, snd⟩
  rw [cPair, fst, snd, L2F.distsub, law, intEqPow]
  ring
end APF
end
end
