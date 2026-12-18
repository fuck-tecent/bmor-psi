import Conjectures.Goldbach.AlreadRationalRadical.ProjectiveExtensions

/-! 通过有限支撑函数的取值与总质量比较测度，分析素数剩余域上的加权模型。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M13756 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable (p:ℕ) [Fact p.Prime]
/-- 定义PFC -/
abbrev PFC:Type := AlgebraicClosure (ZMod p)
/-- 要求渐近几何中γ可测 -/
def IsBddWt (γ:ℝ → ℝ≥0):Prop := Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)
/-- 用逆元定义logMes -/
def logMes:Measure ℝ := (volume.restrict (Set.Ico (1:ℝ) p)).withDensity fun μ => ENNReal.ofReal μ⁻¹
/-- 由frobLim构造fibZMod -/
def fibZMod {M:FMS.{0} (PFC p)} (N:Finset (OnePoint (ZMod p))) (z:OnePoint (ZMod p) → M.F)
    (s:OnePoint (ZMod p)):M.F :=
  frobLim p (N.map (ptEmb p)) (fun v => z (Function.invFun (ptEmb p) v)) (ptEmb p s)
/-- 要求d.support⊆Finset.range i -/
def IsSuppBelow (i:ℕ) (d:FpSpace p):Prop := d.support ⊆ Finset.range i
/-- 要求φ (Finsupp.single l 1)=0 -/
def FinsuppSingle2 (i:ℕ) (φ:FpDual p):Prop := ∀ l < i, φ (Finsupp.single l 1) = 0
/-- 逐分支定义oneMod9 -/
def oneMod9 (d d':FpSpace p):OnePoint (ZMod p) → FpSpace p
  | OnePoint.infty => d'
  | (s:ZMod p) => d+s • d'
/-- WtModel含M₀及质量 -/
structure WtModel (M:FMS.{0} (PFC p)) where
  M₀:FMS.{0} (PFC p)
  mass:M₀.mass = 1
  a:Action (evGL p) M₀
  X:PHM a
  B:SpectralRep X
  φ:M₀.toSMS.Hom M.toSMS
  rank_app: ∀ (ι:Type) [Fintype ι] (S:M₀.Sub ι), FMS.rank (M := M) (φ.app ι S) = FMS.rank S
variable {p} {M M':FMS.{0} (PFC p)}
/-- 要求ConeCone含cone及closed -/
structure ConeCone (𝒦:Set M.F):Prop where
  cone:BoxSum 𝒦
  closed:IsClosed 𝒦
  fib: ∀ N z s, (∀ v ∈ N, z v ∈ 𝒦) → fibZMod p N z s ∈ 𝒦
/-- 要求SmulCone含zero及smul -/
structure SmulCone (𝒦:Set (M.F × M'.F)):Prop where
  zero:(0, 0) ∈ 𝒦
  smul: ∀ (c:ℝ≥0) x x', (x, x') ∈ 𝒦 → (c • x, c • x') ∈ 𝒦
  box: ∀ x x' y y', (x, x') ∈ 𝒦 → (y, y') ∈ 𝒦 → ((APF.RMA.box x y), (APF.RMA.box x' y')) ∈ 𝒦
  closed:IsClosed 𝒦
  fib: ∀ N z z' s, (∀ v ∈ N, (z v, z' v) ∈ 𝒦) → (fibZMod p N z s, fibZMod p N z' s) ∈ 𝒦
/-- 验证条件集满足ConeCone -/
theorem matBd58 (_hM:M.mass = 1) (u:M.F):ConeCone {x | 0 ≤ cPair u x} where
  cone := (matBd29 u).1
  closed := (matBd29 u).2
  fib N z s hz := by
    refine le_trans ?_ ((matBd6 p _ _ _ u).trans_eq (matE _ _))
    refine Finset.sum_nonneg fun v hvAux => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hvAux
    rw [Function.leftInverse_invFun (ptEmb p).injective, matE]
    exact hz w hw
/-- 验证条件集满足ConeCone -/
theorem coneSmul (_hM:M.mass = 1) {n n':M.F} (h:L2F.IsOpp n n'):ConeCone {x | L2F.stepCan n n' x} where
  cone := ⟨(h.sEqStep _).2 (evalIff_2 n n'), fun c x hx => (h.sEqStep _).2 (BindD.smul ((h.sEqStep x).1 hx) c),
    fun x hx y hy => (h.sEqStep _).2 (BindD.box h ((h.sEqStep x).1 hx) ((h.sEqStep y).1 hy))⟩
  closed := (smulStep2 h).closed
  fib N z s hz := oneLab p _ _ _ h fun v hvAux => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hvAux
    rw [Function.leftInverse_invFun (ptEmb p).injective]
    exact hz w hw
/-- 验证条件集满足SmulCone -/
private theorem ConeCone.computableGt {𝒦:Set M.F} (h:ConeCone 𝒦):SmulCone {x:M.F × M'.F | x.1 ∈ 𝒦} :=
  ⟨h.cone.zero, fun c x _ => h.cone.smul c x, fun _ _ _ _ hx hy => h.cone.box _ hx _ hy,
    h.closed.preimage continuous_fst, fun N z _ s => h.fib N z s⟩
/-- 渐近几何中有ClPair p 𝒦 -/
private theorem SmulCone.clSmul2 {𝒦:Set (M.F × M'.F)} (h:SmulCone 𝒦):ClPair p 𝒦 :=
  ⟨h.closed, fun c x => h.smul c x.1 x.2, fun _ hx _ hy => h.box _ _ _ _ hx hy,
    fun z z' s hz => h.fib Finset.univ z z' s fun v _ => hz v⟩
section flat16
omit [Fact (Nat.Prime p)] in
/-- 验证渐近几何的IsBddWt -/
theorem IsBddWt.const (c:ℝ≥0):IsBddWt p fun _ => c := BddWt.msGtAbove c
omit [Fact (Nat.Prime p)] in
/-- 推出IsBddWt p (γ+γ') -/
theorem IsBddWt.add {γ γ':ℝ → ℝ≥0} (h:IsBddWt p γ) (h':IsBddWt p γ'):IsBddWt p (γ+γ') :=
  BddWt.msAbove2 ⟨γ, h⟩ ⟨γ', h'⟩
omit [Fact (Nat.Prime p)] in
/-- 按定义得IsBddWt p (γ*γ') -/
theorem IsBddWt.mul {γ γ':ℝ → ℝ≥0} (h:IsBddWt p γ) (h':IsBddWt p γ'):IsBddWt p (γ*γ') := by
  obtain ⟨C, hC⟩ := h.2
  obtain ⟨C', hC'⟩ := h'.2
  refine ⟨h.1.mul h'.1, C*C', ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact mul_le_mul' (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)
omit [Fact (Nat.Prime p)] in
/-- 推出IsBddWt p (c•γ) -/
theorem IsBddWt.smul {γ:ℝ → ℝ≥0} (h:IsBddWt p γ) (c:ℝ≥0):IsBddWt p (c • γ) := BddWt.msAbove c ⟨γ, h⟩
omit [Fact p.Prime] in
/-- 按定义得IsBddWt p γ' -/
private theorem IsBddWt.lam2 {γ γ':ℝ → ℝ≥0} (h:IsBddWt p γ) (h':Measurable γ') (le: ∀ μ, γ' μ ≤ γ μ) :
    IsBddWt p γ' := by
  obtain ⟨C, hC⟩ := h.2
  refine ⟨h', C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (le μ).trans (hC ⟨μ, hμ, rfl⟩)
omit [Fact (Nat.Prime p)] in
/-- 推出IsBddWt p (γ-γ') -/
theorem IsBddWt.midFldGt {γ γ':ℝ → ℝ≥0} (h:IsBddWt p γ) (h':Measurable γ'):IsBddWt p (γ-γ') :=
  h.lam2 (h.1.sub h') fun _ => tsub_le_self
omit [Fact (Nat.Prime p)] in
/-- 推出IsBddWt p (γ⊓γ') -/
theorem IsBddWt.min {γ γ':ℝ → ℝ≥0} (h:IsBddWt p γ) (h':Measurable γ'):IsBddWt p (γ ⊓ γ') :=
  h.lam2 (h.1.inf h') fun _ => inf_le_left
omit [Fact (Nat.Prime p)] in
/-- 推出IsBddWt p (I.indicator γ) -/
theorem IsBddWt.indicatorA {γ:ℝ → ℝ≥0} (h:IsBddWt p γ) {I:Set ℝ} (hI:MeasurableSet I) :
    IsBddWt p (I.indicator γ) := h.lam2 (h.1.indicator hI) (Set.indicator_le_self I γ)
omit [Fact (Nat.Prime p)] in
/-- 按定义得IsBddWt p Real.toNNReal -/
theorem IsBddWt.idA:IsBddWt p Real.toNNReal := by
  refine ⟨measurable_real_toNNReal, Real.toNNReal p, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_le_toNNReal hμ.2.le
/-- 以γ为首项构造cone30 -/
private def IsBddWt.cone30 {γ:ℝ → ℝ≥0} (h:IsBddWt p γ):BddWt (p := p) := ⟨γ, h⟩
end flat16
namespace WtModel
variable (B:WtModel p M)
open Classical in
/-- 按条件分段定义F -/
def F (γ:ℝ → ℝ≥0) (d:FpSpace p):M.F :=
  if h:IsBddWt p γ then FMS.mapF B.φ (B.rank_app Unit) ((B.B.ofWt ⟨γ, h⟩).F d) else 0
open Classical in
/-- 按条件分段定义H -/
def H (γ:ℝ → ℝ≥0) (φ:FpDual p):M.F :=
  if h:IsBddWt p γ then FMS.mapF B.φ (B.rank_app Unit) ((B.B.ofWt ⟨γ, h⟩).H φ) else 0
/-- 取m为B.B.m -/
def m:Measure ℝ := B.B.m
/-- 验证B.m测度有限 -/
instance:IsFiniteMeasure B.m := B.B.fin
/-- 渐近几何中补集为零 -/
theorem icoEqZero:B.m (Set.Ico 1 (p:ℝ))ᶜ = 0 := B.B.supp
include B in
/-- 由同余性得M.mass=1 -/
theorem matEqRange:M.mass = 1 := by
  rw [← B.mass, FMS.mass, FMS.mass, ← B.rank_app Unit ⊤]
  exact congrArg FMS.rank (B.φ.app Unit).map_top'.symm
/-- 把B.F γ d化为FMS.mapF -/
private theorem diteEqLeftConstEq2 {γ} (hγ:IsBddWt p γ) (d) :
    B.F γ d = FMS.mapF B.φ (B.rank_app Unit) ((B.B.ofWt hγ.cone30).F d) := dite_eq_left hγ
/-- 把B.H γ φ化为FMS.mapF -/
private theorem diteEqLeftConstEq {γ} (hγ:IsBddWt p γ) (φ) :
    B.H γ φ = FMS.mapF B.φ (B.rank_app Unit) ((B.B.ofWt hγ.cone30).H φ) := dite_eq_left hγ
/-- 把B.F 1 d化为FMS.mapF -/
theorem allE {d} (hd:d ≠ 0):B.F 1 d = FMS.mapF B.φ (B.rank_app Unit) (B.X.F d) :=
  (B.diteEqLeftConstEq2 (IsBddWt.const 1) d).trans (congrArg _ (B.B.one.F hd))
/-- 把B.H 1 φ化为FMS.mapF -/
theorem range17 {φ} (hφ:NZFS p φ):B.H 1 φ = FMS.mapF B.φ (B.rank_app Unit) (B.X.H φ) :=
  (B.diteEqLeftConstEq (IsBddWt.const 1) φ).trans (congrArg _ (B.B.one.H hφ))
variable {γ γ':ℝ → ℝ≥0} (hγ:IsBddWt p γ) (hγ':IsBddWt p γ')
include hγ
/-- 改写得B.F γ (c•d)=B.F γ d -/
theorem smulEqSmulEq {c:ZMod p} (hc:c ≠ 0) (d):B.F γ (c • d) = B.F γ d := by
  rw [B.diteEqLeftConstEq2 hγ, B.diteEqLeftConstEq2 hγ, PHM.F_smul _ c d hc]
/-- 证明F与数乘相容 -/
theorem smulEq (c:ℝ≥0) {d} (hd:d ≠ 0):B.F (c • γ) d = c • B.F γ d := by
  rw [B.diteEqLeftConstEq2 (hγ.smul c), B.diteEqLeftConstEq2 hγ, (B.B.smul c hγ.cone30 (hγ.smul c).cone30 fun _ => rfl).F hd,
    PHM.nullEq, cone2]
/-- 证明H与数乘相容 -/
theorem smulTopEq (c:ℝ≥0) {φ} (hφ:NZFS p φ):B.H (c • γ) φ = c • B.H γ φ := by
  rw [B.diteEqLeftConstEq (hγ.smul c), B.diteEqLeftConstEq hγ, (B.B.smul c hγ.cone30 (hγ.smul c).cone30 fun _ => rfl).H hφ,
    PHM.smulEqEq, cone2]
/-- 用valEqZero32推出L2F.IsOpp -/
theorem topA {d φ} (hφ:NZFS p φ) (h:φ d ≠ 0):L2F.IsOpp (B.F γ d) (B.H γ φ) := by
  rw [B.diteEqLeftConstEq2 hγ, B.diteEqLeftConstEq hγ, cone5]
  exact PHM.valEqZero32 _ hφ h
/-- 化简证替换box第1项B.F γ d -/
theorem add9 {d d'} (h:LinearIndependent (ZMod p) ![d, d']) :
    (APF.RMA.box (B.F γ (d+d')) (B.F γ d')) = (APF.RMA.box (B.F γ d) (B.F γ d')) := by
  simp only [B.diteEqLeftConstEq2 hγ, ← coneE, PHM.add303 _ h]
include hγ'
/-- 按定义，把B.F化为APF.RMA.box -/
theorem add13 {d} (hd:d ≠ 0):B.F (γ+γ') d = (APF.RMA.box (B.F γ d) (B.F γ' d)) := by
  rw [B.diteEqLeftConstEq2 (hγ.add hγ'), B.diteEqLeftConstEq2 hγ, B.diteEqLeftConstEq2 hγ', ← coneE,
    (B.B.add hγ.cone30 hγ'.cone30 (hγ.add hγ').cone30 fun _ => rfl).F hd]
/-- 按定义，把B.H化为APF.RMA.box -/
theorem add121 {φ} (hφ:NZFS p φ):B.H (γ+γ') φ = (APF.RMA.box (B.H γ φ) (B.H γ' φ)) := by
  rw [B.diteEqLeftConstEq (hγ.add hγ'), B.diteEqLeftConstEq hγ, B.diteEqLeftConstEq hγ', ← coneE,
    (B.B.add hγ.cone30 hγ'.cone30 (hγ.add hγ').cone30 fun _ => rfl).H hφ]
/-- 按定义，将cPair展开为积分 -/
theorem matEqInt {d} (hd:d ≠ 0):cPair (B.F γ d) (B.F γ' d) = ∫ μ, (γ μ*γ' μ:ℝ) ∂B.m := by
  rw [B.diteEqLeftConstEq2 hγ, B.diteEqLeftConstEq2 hγ', mat20, (B.B.topBoxH _ _).matEqInt hd, B.B.pairing_ofWeight_eq_integral]
  rfl
/-- 改写证cPair为零 -/
theorem matEqZero7 {d d'} (h:LinearIndependent (ZMod p) ![d, d']):cPair (B.F γ d) (B.F γ' d') = 0 := by
  rw [B.diteEqLeftConstEq2 hγ, B.diteEqLeftConstEq2 hγ', mat20, (B.B.topBoxH _ _).matEqZero26 h]
/-- 按定义，把cPair化为积分 -/
theorem matEqInt2 {d φ} (hφ:NZFS p φ) (h:φ d ≠ 0) :
    cPair (B.F γ d) (B.H γ' φ) = -∫ μ, (γ μ*γ' μ:ℝ) ∂B.m := by
  have hd:d ≠ 0 := fun h0 => h (by rw [h0, map_zero])
  rw [B.diteEqLeftConstEq2 hγ, B.diteEqLeftConstEq hγ', mat20, (B.B.topBoxH _ _).matEqInt2 hφ hd, ite_eq_right h, B.B.pairing_ofWeight_eq_integral]
  rfl
/-- 改写证cPair为零 -/
theorem matEqZero13 {d φ} (hφ:NZFS p φ) (hd:d ≠ 0) (h:φ d = 0):cPair (B.F γ d) (B.H γ' φ) = 0 := by
  rw [B.diteEqLeftConstEq2 hγ, B.diteEqLeftConstEq hγ', mat20, (B.B.topBoxH _ _).matEqInt2 hφ hd, ite_eq_left h]
/-- 按定义，将cPair展开为积分 -/
theorem matEqInt3 {φ} (hφ:NZFS p φ):cPair (B.H γ φ) (B.H γ' φ) = ∫ μ, (γ μ*γ' μ:ℝ) ∂B.m := by
  rw [B.diteEqLeftConstEq hγ, B.diteEqLeftConstEq hγ', mat20, (B.B.topBoxH _ _).matEqInt3 hφ, B.B.pairing_ofWeight_eq_integral]
  rfl
/-- 改写证cPair为零 -/
theorem matEqZero48 {φ φ'} (hφ:NZFS p φ) (hφ':NZFS p φ') (h:LinearIndependent (ZMod p) ![φ, φ']) :
    cPair (B.H γ φ) (B.H γ' φ') = 0 := by
  rw [B.diteEqLeftConstEq hγ, B.diteEqLeftConstEq hγ', mat20, (B.B.topBoxH _ _).matEqZero29 hφ hφ' h]
/-- 改写得B.F γ d=B.F γ' d -/
theorem monoIcoEq (h:γ =ᵐ[B.m] γ') {d} (hd:d ≠ 0):B.F γ d = B.F γ' d := by
  rw [B.diteEqLeftConstEq2 hγ, B.diteEqLeftConstEq2 hγ', (B.B.eqv24 (γ := hγ.cone30) (γ' := hγ'.cone30) h).F hd]
omit hγ hγ'
/-- 选取𝒦满足L2F.stepCan -/
theorem flatE {σ:Type} [Fintype σ] [DecidableEq σ] (d:σ → FpSpace p) (φ:σ → FpDual p)
    (hφ: ∀ α, NZFS p (φ α)) (h: ∀ α β, φ α (d β) = if α = β then 1 else 0): ∃ 𝒦:Set M.F, SmulInfixl 𝒦 ∧
      (∀ γ α, IsBddWt p γ → B.F γ (d α) ∈ 𝒦 ∧ B.H γ (φ α) ∈ 𝒦) ∧
      ∀ γ α, IsBddWt p γ → ∀ x ∈ 𝒦, L2F.stepCan (B.F γ (d α)) (B.H γ (φ α)) x := by
  have hd: ∀ α, φ α (d α) ≠ 0 := fun α => by simp [h]
  have comm:L2F.TopConst (fun q:BddWt (p := p) × σ => B.F q.1.1 (d q.2)) fun q => B.H q.1.1 (φ q.2) := by
    refine ⟨fun q => B.topA q.1.2 (hφ _) (hd _), fun ⟨γ, α⟩ ⟨γ', β⟩ => ?_⟩
    simp only [B.diteEqLeftConstEq2 γ.2, B.diteEqLeftConstEq2 γ'.2, B.diteEqLeftConstEq γ.2, B.diteEqLeftConstEq γ'.2, cone4]
    refine ⟨(B.B.topBoxH _ _).impTopSmulEq (hφ α) (hd α) (fun h0 => hd β (by rw [h0, map_zero])) ?_,
      (B.B.topBoxH _ _).impTopLeftNeZeroSmul (hφ α) (hd α) (hφ β) ?_⟩
    all_goals obtain rfl | hNeA := eq_or_ne α β
    · exact .inr ⟨1, (one_smul _ _).symm⟩
    · exact .inl (by simp [h, hNeA])
    · exact .inr ⟨1, (one_smul _ _).symm⟩
    · exact .inl (by simp [h, hNeA.symm])
  obtain ⟨𝒦, h₁, h₂, h₃⟩ := comm.exTopComapBd
  exact ⟨𝒦, h₁, fun γ α hγ => h₂ (⟨γ, hγ⟩, α), fun γ α hγ => h₃ (⟨γ, hγ⟩, α)⟩
/-- 用条件集定义pull -/
private def pull (B':WtModel p M') (𝒦:Set (M.F × M'.F)) (g:evGL p):Set (B.M₀.F × B'.M₀.F) :=
  {x | (FMS.mapF B.φ (B.rank_app Unit) (B.a.smul 1 x.1), FMS.mapF B'.φ (B'.rank_app Unit) (B'.a.smul g x.2)) ∈ 𝒦}
/-- 推出ClPair p (B.pull B' 𝒦 g) -/
private theorem pull21 (B':WtModel p M') {𝒦:Set (M.F × M'.F)} (span19:SmulCone 𝒦) (g:evGL p) :
    ClPair p (B.pull B' 𝒦 g) := (span19.clSmul2.comapSm B.φ (B.rank_app Unit) B'.φ (B'.rank_app Unit)).arActA 1 g
/-- 化简证属于B.pull的判据 -/
private theorem pullIff6 (B':WtModel p M') {𝒦:Set (M.F × M'.F)} (g:evGL p) {γ} (hγ:IsBddWt p γ) {d}
    (hd:d ≠ 0):((B.B.ofWt hγ.cone30).F d, (B'.B.ofWt hγ.cone30).F d) ∈ B.pull B' 𝒦 g ↔
      (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦 := by
  simp only [pull, Set.mem_ofPred_eq, Action.xId9, PHM.smul_F _ g d hd, diteEqLeftConstEq2 _ hγ]
/-- 化简证属于B.pull的判据 -/
private theorem pullIff5 (B':WtModel p M') {𝒦:Set (M.F × M'.F)} (g:evGL p) {γ} (hγ:IsBddWt p γ) {φ}
    (hφ:NZFS p φ):((B.B.ofWt hγ.cone30).H φ, (B'.B.ofWt hγ.cone30).H φ) ∈ B.pull B' 𝒦 g ↔
      (B.H γ φ, B'.H γ (toLinOnePt g φ)) ∈ 𝒦 := by
  simp only [pull, Set.mem_ofPred_eq, Action.xId9, PHM.smul_H _ g φ hφ, diteEqLeftConstEq _ hγ]
/-- 改写证B.X.F属于B.pull -/
private theorem pullMem2 (B':WtModel p M') {𝒦:Set (M.F × M'.F)} (g:evGL p) {d} (hd:d ≠ 0)
    (h:(B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦):(B.X.F d, B'.X.F d) ∈ B.pull B' 𝒦 g := by
  rw [← B.B.one.F hd, ← B'.B.one.F hd]
  exact (B.pullIff6 B' g (IsBddWt.const 1) hd).2 h
/-- 改写证B.X.H属于B.pull -/
private theorem pullMem4 (B':WtModel p M') {𝒦:Set (M.F × M'.F)} (g:evGL p) {φ} (hφ:NZFS p φ)
    (h:(B.H 1 φ, B'.H 1 (toLinOnePt g φ)) ∈ 𝒦):(B.X.H φ, B'.X.H φ) ∈ B.pull B' 𝒦 g := by
  rw [← B.B.one.H hφ, ← B'.B.one.H hφ]
  exact (B.pullIff5 B' g (IsBddWt.const 1) hφ).2 h
/-- 化简证B.H属于𝒦 -/
private theorem cone28 (B':WtModel p M') {𝒦:Set (M.F × M'.F)} (span19:SmulCone 𝒦) (g:evGL p) (i:ℕ)
    (hF: ∀ d, ¬ IsSuppBelow p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH: ∀ φ, NZFS p φ → FinsuppSingle2 p i φ → (B.H 1 φ, B'.H 1 (toLinOnePt g φ)) ∈ 𝒦) {γ} (hγ:IsBddWt p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, NZFS p φ → FinsuppSingle2 p i φ → (B.H γ φ, B'.H γ (toLinOnePt g φ)) ∈ 𝒦 := by
  obtain ⟨h₁, h₂⟩ := (B.pull21 B' span19 g).all B.mass B'.mass B.B B'.B (i := i)
    (fun φ hφ hi => B.pullMem4 B' g hφ (hH φ hφ hi))
    (fun d hd => B.pullMem2 B' g (fun h0 => hd (by simp [h0])) (hF d hd)) hγ.cone30
  exact ⟨fun d hd => (B.pullIff6 B' g hγ hd).1 (h₁ d hd), fun φ hφ hi => (B.pullIff5 B' g hγ hφ).1 (h₂ φ hφ hi)⟩
/-- 推出B.H γ φ∈𝒦 -/
theorem coneA {𝒦:Set M.F} (span19:ConeCone 𝒦) (i:ℕ) (hF: ∀ d, ¬ IsSuppBelow p i d → B.F 1 d ∈ 𝒦)
    (hH: ∀ φ, NZFS p φ → FinsuppSingle2 p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ:IsBddWt p γ) :
    (∀ d, d ≠ 0 → B.F γ d ∈ 𝒦) ∧ ∀ φ, NZFS p φ → FinsuppSingle2 p i φ → B.H γ φ ∈ 𝒦 :=
  B.cone28 B span19.computableGt 1 i hF hH hγ
/-- 反证得B.F γ d₀∈𝒦 -/
theorem pullIffPullMem {𝒦:Set M.F} (span19:ConeCone 𝒦) (i:ℕ) (d₀:FpSpace p) (h₀:d₀ ≠ 0) (hi:IsSuppBelow p i d₀)
    (hF: ∀ (c:ZMod p) (d:FpSpace p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) → B.F 1 (c • d₀+d) ∈ 𝒦)
    (hH: ∀ φ, NZFS p φ → FinsuppSingle2 p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ:IsBddWt p γ):B.F γ d₀ ∈ 𝒦 := by
  refine (B.pullIff6 B (𝒦 := {x | x.1 ∈ 𝒦}) 1 hγ h₀).1 ?_
  refine (B.pull21 B span19.computableGt 1).evNIdl B.mass B.mass B.B B.B (i := i)
    (fun φ hφ hi => B.pullMem4 B 1 hφ (hH φ hφ hi)) h₀ hi
    (fun c d hd hd' => B.pullMem2 B 1 (fun h0 => ?_) (hF c d hd hd')) hγ.cone30
  obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
  have hl₀:d₀ l = 0 := by
    by_contra h
    exact (Finset.mem_range.1 (hi (Finsupp.mem_support_iff.2 h))).not_ge (hd' l hl)
  exact Finsupp.mem_support_iff.1 hl (by simpa [hl₀] using DFunLike.congr_fun h0 l)
/-- B.H属于𝒦 -/
theorem toLinMapMem (B':WtModel p M') {𝒦:Set (M.F × M'.F)} (span19:SmulCone 𝒦) (g:evGL p) (i:ℕ)
    (hF: ∀ d, ¬ IsSuppBelow p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH: ∀ φ, NZFS p φ → FinsuppSingle2 p i φ → (B.H 1 φ, B'.H 1 (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦) {γ} (hγ:IsBddWt p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, NZFS p φ → FinsuppSingle2 p i φ → (B.H γ φ, B'.H γ (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦 :=
  B.cone28 B' span19 g i hF hH hγ
/-- 验证渐近几何的L2F.stepCan -/
def SuccCond (y:M.F):Prop := ∀ d φ, NZFS p φ → φ d ≠ 0 → L2F.stepCan (B.F 1 d) (B.H 1 φ) y
/-- 对n归纳证succAdd与mapF换序 -/
private theorem succSuccGt (x:ℕ → B.M₀.F) (n:ℕ) :
    succAdd (fun i => FMS.mapF B.φ (B.rank_app Unit) (x i)) n = FMS.mapF B.φ (B.rank_app Unit) (succAdd x n) := by
  induction n with
  | zero => exact (coneEqZero _ _).symm
  | succ n ih => rw [succAdd, succAdd, ih, coneE]
/-- 线性组合得cPair y (B.H 1 φ)=0 -/
private theorem SuccCond.ackMem {B:WtModel p M} {y:M.F} (h:B.SuccCond y) :
    (∀ d, d ≠ 0 → cPair y (B.F 1 d) = 0) ∧ ∀ φ, NZFS p φ → cPair y (B.H 1 φ) = 0 := by
  have sum: ∀ d φ, NZFS p φ → φ d ≠ 0 → cPair y (B.F 1 d)+cPair y (B.H 1 φ) = 0 := fun d φ hφ hd =>
    ((B.topA (IsBddWt.const 1) hφ hd).sEqStep y).1 (h d φ hφ hd)
  have diag: ∀ n, cPair y (B.F 1 (e p n))+cPair y (B.H 1 (coordFn p n)) = 0 := fun n =>
    sum _ _ (evMono n) (by simp)
  have statement_eq_proof_type: ∀ n, cPair y (B.F 1 (e p n)) = cPair y (B.F 1 (e p 0)) := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · rfl
    have h₀:(coordFn p 0+coordFn p n) (e p 0) ≠ 0 := by simp [hn]
    have hφ:NZFS p (coordFn p 0+coordFn p n) := ⟨fun h0 => h₀ (by simp [h0]), by
      filter_upwards [eventually_gt_atTop n] with m hm
      simp [hm.ne, (Nat.zero_lt_of_lt hm).ne]⟩
    linarith [sum _ _ hφ h₀, sum (e p n) _ hφ (by simp [hn.symm])]
  have normEqPow_5 := B.X.pow44 (Function.Embedding.refl ℕ)
  have le:cPair y (B.F 1 (e p 0)) ≤ 0 := by
    refine tNonpos (x := fun i => B.F 1 (e p i)) (ξ := y) (C := radius (B.X.f 0)^2) (fun n => ?_)
      fun i => by rw [matE _ y, statement_eq_proof_type i]
    simp only [B.allE (valNeZero3 _), B.succSuccGt, coneE4]
    exact (normEqPow_5 n).1.le
  have ge: -cPair y (B.F 1 (e p 0)) ≤ 0 := by
    refine tNonpos (x := fun i => B.H 1 (coordFn p i)) (ξ := y) (C := radius (B.X.f 0)^2) (fun n => ?_)
      fun i => by rw [matE _ y]; linarith [statement_eq_proof_type i, diag i]
    simp only [B.range17 (evMono _), B.succSuccGt, coneE4]
    exact (normEqPow_5 n).2.le
  refine ⟨fun d hd => ?_, fun φ hφ => ?_⟩
  · obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
    linarith [sum d _ (evMono l) (Finsupp.mem_support_iff.1 hl), diag l, statement_eq_proof_type l]
  · obtain ⟨l, hl⟩ := hφ.univLeAdd
    linarith [sum _ φ hφ hl, statement_eq_proof_type l]
/-- 构造L2F.stepCan所需见证 -/
theorem SuccCond.coneMemNe {B:WtModel p M} {y:M.F} (h:B.SuccCond y) {γ} (hγ:IsBddWt p γ) :
    (∀ d, d ≠ 0 → cPair y (B.F γ d) = 0) ∧ (∀ φ, NZFS p φ → cPair y (B.H γ φ) = 0) ∧
      ∀ d φ, NZFS p φ → φ d ≠ 0 → L2F.stepCan (B.F γ d) (B.H γ φ) y := by
  obtain ⟨h₁, h₂⟩ := B.coneA (matBd58 B.matEqRange y) 0 (fun d hd => (h.ackMem.1 d fun h0 => hd (by simp [IsSuppBelow, h0])).ge)
    (fun φ hφ _ => (h.ackMem.2 φ hφ).ge) hγ
  have zero: ∀ d φ, NZFS p φ → φ d ≠ 0 → cPair y (B.F γ d) = 0 ∧ cPair y (B.H γ φ) = 0 := fun d φ hφ hd => by
    have hF:0 ≤ cPair y (B.F γ d) := h₁ d fun h0 => hd (by rw [h0, map_zero])
    have hH:0 ≤ cPair y (B.H γ φ) := h₂ φ hφ fun l hl => absurd hl l.not_lt_zero
    constructor <;> linarith [(B.topA hγ hφ hd).matNonpos y]
  refine ⟨fun d hd => ?_, fun φ hφ => ?_, fun d φ hφ hd => ((B.topA hγ hφ hd).sEqStep y).2 ?_⟩
  · obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
    exact (zero d _ (evMono l) (Finsupp.mem_support_iff.1 hl)).1
  · obtain ⟨l, hl⟩ := hφ.univLeAdd
    exact (zero _ φ hφ hl).2
  · rw [(zero d φ hφ hd).1, (zero d φ hφ hd).2, add_zero]
/-- 改写证双向比较得B.SuccCond y -/
theorem succ4 {y:M.F} (hF: ∀ d, d ≠ 0 → 0 ≤ cPair y (B.F 1 d)) (hH: ∀ φ, NZFS p φ → 0 ≤ cPair y (B.H 1 φ)) :
    B.SuccCond y := fun d φ hφ hd => by
  have topA := B.topA (IsBddWt.const 1) hφ hd
  exact (topA.sEqStep y).2 (le_antisymm (topA.matNonpos y)
    (add_nonneg (hF d fun h0 => hd (by rw [h0, map_zero])) (hH φ hφ)))
/-- 验证条件集满足ConeCone -/
theorem succH:ConeCone {y | B.SuccCond y} := by
  have h: ∀ d φ, NZFS p φ → φ d ≠ 0 → ConeCone {y | L2F.stepCan (B.F 1 d) (B.H 1 φ) y} := fun d φ hφ hd =>
    coneSmul B.matEqRange (B.topA (IsBddWt.const 1) hφ hd)
  refine ⟨⟨fun d φ hφ hd => (h d φ hφ hd).cone.zero,
    fun c x hx d φ hφ hd => (h d φ hφ hd).cone.smul c x (hx d φ hφ hd),
    fun x hx y hy d φ hφ hd => (h d φ hφ hd).cone.box x (hx d φ hφ hd) y (hy d φ hφ hd)⟩, ?_,
    fun N z s hz d φ hφ hd => (h d φ hφ hd).fib N z s fun v hvAux => hz v hvAux d φ hφ hd⟩
  simp only [SuccCond, Set.ofPred_forall]
  exact isClosed_iInter fun d => isClosed_iInter fun φ => isClosed_iInter fun hφ => isClosed_iInter fun hd =>
    (h d φ hφ hd).closed
/-- 用幂定义univFinsupp -/
def univFinsupp (l:ℝ≥0):ℝ :=
  radius (fibZMod p Finset.univ (fun v => l • B.F 1 (oneMod9 p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) OnePoint.infty)^2
/-- 推出B.univFinsupp l=(l•B.X).eval4 -/
private theorem univEqEval (l:ℝ≥0):B.univFinsupp l = (l • B.X).eval4 := by
  have line: ∀ v, oneMod9 p (Finsupp.single 0 1) (Finsupp.single 1 1) v = ptVec v := fun v => by
    induction v using OnePoint.rec <;> rfl
  rw [PHM.eval4, PHM.oneInfty3, ← coneE4 B.φ (B.rank_app Unit), ← appOnePt3]
  simp only [univFinsupp, line, B.allE (valNeZero5 _), PHM.nullEq, cone2]
  rfl
/-- 环化简，将B.univFinsupp化为和 -/
theorem univFinsuppEqReal {l:ℝ≥0} (hl:0 < l):B.univFinsupp l = (p+1)^2*l^2/2*B.m.real Set.univ +
    ∫ μ, 2*((p+1)*l/2-μ*(p:ℝ) ^ ⌈Real.logb p (l/μ)⌉)^2 ∂B.m := by
  have mass:radius (B.X.f 0)^2 = B.m.real Set.univ := by
    rw [← B.B.one.1, ← matEqPow]
    simpa [BddWt.const, m] using B.B.pairing_ofWeight_eq_integral (.const 1) (.const 1)
  rw [univEqEval, PHM.red5 B.mass, ← PHM.star11 B.mass B.X l OnePoint.infty,
    B.B.starEqLogb B.mass l hl, PHM.f, PHM.nullEq, val3, mul_pow, mass, m]
  ring
/-- 改写得B.m=B'.m -/
theorem mesRealEq (B':WtModel p M') (hm:B.m Set.univ = B'.m Set.univ) (h: ∀ l, B.univFinsupp l ≤ B'.univFinsupp l) :
    B.m = B'.m := by
  refine mId3 B.icoEqZero B'.icoEqZero hm fun l hl => ?_
  have le := h l
  rwa [B.univFinsuppEqReal hl, B'.univFinsuppEqReal hl, Measure.real, Measure.real, hm, add_le_add_iff_left] at le
end WtModel
end APF.ResGeo
end
end

/- P.M47207 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.OnePtMeasRealToNNRealThry
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {M:FMS.{0} (PFC p)}
section Curves
variable (N:Finset (OnePoint (ZMod p))) {z z':OnePoint (ZMod p) → M.F} (s:OnePoint (ZMod p))
/-- 将invFun值化为v -/
@[simp] theorem invEqU (v:OnePoint (ZMod p)):Function.invFun (ptEmb (K := PFC p) p) (ptEmb p v) = v :=
  Function.leftInverse_invFun (ptEmb p).injective v
/-- 化简证z换成z'不改变fibZMod -/
theorem memInvFunEq (h: ∀ v ∈ N, z v = z' v):fibZMod p N z s = fibZMod p N z' s :=
  rangeOnePtEq p _ _ _ _ (Finset.forall_mem_map.2 fun v hvAux => by simpa using h v hvAux)
/-- 逐项相加控制距离 -/
theorem distBd33:dist (fibZMod p N z s) (fibZMod p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) :=
  (distBd8 p _ _ _ _).trans_eq (by simp)
/-- 渐近几何中fibZMod为零 -/
theorem valEqZero38:fibZMod p N (fun _ => (0:M.F)) s = 0 := valEqZero45 p _ _
/-- 核对fibZMod对半径的影响 -/
theorem forallCardEq (s'):radius (fibZMod p N z s) = radius (fibZMod p N z s') := sqEqNonnegEq p _ _ _ _
variable {n n':M.F} (hn:L2F.IsOpp n n') (hk: ∀ v ∈ N, BindD n n' (z v))
include hn hk
/-- 化简得BindD n n' (fibZMod p N z s) -/
theorem invCard:BindD n n' (fibZMod p N z s) :=
  (hn.sEqStep _).1 (oneLab p _ _ _ hn (Finset.forall_mem_map.2 fun v hvAux => by
    simpa using (hn.sEqStep _).2 (hk v hvAux)))
/-- 化简证fibZMod与box换序 -/
theorem card36 (c:ℝ≥0):fibZMod p N (fun v => (APF.RMA.box (z v) (c • n))) s = (APF.RMA.box (fibZMod p N z s) ((N.card*c) • n)) := by
  have := sum6 p (N.map (ptEmb p)) (fun v => z (Function.invFun (ptEmb p) v)) (ptEmb p s) hn
    (Finset.forall_mem_map.2 fun v hvAux => by simpa using (hn.sEqStep _).2 (hk v hvAux)) fun _ => c
  simpa [fibZMod] using this
end Curves
section PrNeZero
variable {s t:OnePoint (ZMod p)}
/-- 按定义得ptCovec s (ptVec s)=0 -/
theorem valEqZero139 (s:OnePoint (ZMod p)):ptCovec s (ptVec s) = 0 := iffTop.2 rfl
/-- 渐近几何中ptCovec非零 -/
theorem valNeZero72 (h:s ≠ t):ptCovec s (ptVec t) ≠ 0 := mt iffTop.1 h
/-- 由同余性证ZMod线性无关 -/
theorem liZMod5 (h:s ≠ t):LinearIndependent (ZMod p) ![ptVec s, ptVec t] :=
  LinearIndependent.pair_iff.2 fun a b e => by
    have h₁ := congrArg (ptCovec s) e
    have h₂ := congrArg (ptCovec t) e
    simp only [map_add, map_smul, valEqZero139, smul_eq_mul, mul_zero, zero_add, add_zero, map_zero] at h₁ h₂
    exact ⟨(mul_eq_zero.1 h₂).resolve_right (valNeZero72 h.symm), (mul_eq_zero.1 h₁).resolve_right (valNeZero72 h)⟩
/-- 化简证ZMod线性无关 -/
theorem liZMod10 (h:s ≠ t):LinearIndependent (ZMod p) ![ptCovec s, ptCovec t] :=
  LinearIndependent.pair_iff.2 fun a b e => by
    have h₁ := LinearMap.congr_fun e (ptVec s)
    have h₂ := LinearMap.congr_fun e (ptVec t)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, valEqZero139, smul_eq_mul, mul_zero, zero_add, add_zero,
      LinearMap.zero_apply] at h₁ h₂
    exact ⟨(mul_eq_zero.1 h₂).resolve_right (valNeZero72 h), (mul_eq_zero.1 h₁).resolve_right (valNeZero72 h.symm)⟩
end PrNeZero
variable (B:WtModel p M)
/-- 取degNeEval为B.F γ (ptVec s) -/
abbrev degNeEval (γ:ℝ → ℝ≥0) (s:OnePoint (ZMod p)):M.F := B.F γ (ptVec s)
/-- 取hyp为B.H γ (ptCovec s) -/
abbrev hyp (γ:ℝ → ℝ≥0) (s:OnePoint (ZMod p)):M.F := B.H γ (ptCovec s)
/-- 由APF.RMA.box构造V -/
def V (γ:ℝ → ℝ≥0):M.F := (APF.RMA.box (B.F γ (e p 0)) (B.F γ (e p 1)))
/-- 由APF.RMA.box构造V' -/
def V' (γ:ℝ → ℝ≥0):M.F := (APF.RMA.box (B.H γ (coordFn p 0)) (B.H γ (coordFn p 1)))
/-- 用数乘定义setoidA -/
def setoidA (γ:ℝ → ℝ≥0) (s:OnePoint (ZMod p)):M.F := (1/2:ℝ≥0) • (APF.RMA.box (degNeEval B γ s) (hyp B γ s))
/-- 由FMS.mapF构造matMass -/
abbrev matMass (x:B.M₀.F):M.F := FMS.mapF B.φ (B.rank_app Unit) x
include B in
/-- 由同余性得M.mass=1 -/
theorem matE7:M.mass = 1 := by
  rw [← B.mass, FMS.mass, FMS.mass, ← B.rank_app Unit ⊤]
  exact congrArg _ (B.φ.app Unit).map_top'.symm
variable {γ γ':ℝ → ℝ≥0} (hγ:IsBddWt p γ) (hγ':IsBddWt p γ') {s t:OnePoint (ZMod p)}
include hγ
/-- 把B.F γ d化为matMass -/
theorem diteEqLeftConstEq2 (d):B.F γ d = matMass B ((B.B.ofWt ⟨γ, hγ⟩).F d) := dite_eq_left hγ
/-- 把B.H γ φ化为matMass -/
theorem diteEqLeftConstEq (φ):B.H γ φ = matMass B ((B.B.ofWt ⟨γ, hγ⟩).H φ) := dite_eq_left hγ
/-- 按定义，把V B γ化为matMass -/
theorem smEqvEq:V B γ = matMass B (B.B.ofWt ⟨γ, hγ⟩).V := by rw [V, diteEqLeftConstEq2 B hγ, diteEqLeftConstEq2 B hγ, ← coneE]; rfl
/-- 按定义，把V' B γ化为matMass -/
theorem setoidEq:V' B γ = matMass B (B.B.ofWt ⟨γ, hγ⟩).V' := by rw [V', diteEqLeftConstEq B hγ, diteEqLeftConstEq B hγ, ← coneE]; rfl
/-- 按定义，把setoidA化为matMass -/
theorem setoid16 (s):setoidA B γ s = matMass B ((B.B.ofWt ⟨γ, hγ⟩).ptFil s) := by
  rw [setoidA, degNeEval, hyp, diteEqLeftConstEq2 B hγ, diteEqLeftConstEq B hγ, ← coneE, ← cone2]; rfl
/-- 改写得L2F.IsOpp (V B γ) (V' B γ) -/
theorem zeroNeOneSub:L2F.IsOpp (V B γ) (V' B γ) := by
  rw [smEqvEq B hγ, setoidEq B hγ]
  exact (cone5 _ _).2 (PHM.zeroNeOneSub _)
/-- 改写验证L2F.IsOpp -/
theorem setoid14 (h:s ≠ t):L2F.IsOpp (setoidA B γ s) (setoidA B γ t) := by
  rw [setoid16 B hγ, setoid16 B hγ]
  exact (cone5 _ _).2 (PHM.setoid4 _ h)
/-- 由setoid16推得setoid2 -/
theorem setoid2 (s):(APF.RMA.box (setoidA B γ s) ((1/2:ℝ≥0) • V B γ)) = degNeEval B γ s ∧
    (APF.RMA.box (setoidA B γ s) ((1/2:ℝ≥0) • V' B γ)) = hyp B γ s := by
  rw [setoid16 B hγ, smEqvEq B hγ, setoidEq B hγ, degNeEval, hyp, diteEqLeftConstEq2 B hγ, diteEqLeftConstEq B hγ, ← cone2, ← cone2, ← coneE,
    ← coneE, (PHM.setoid2 _ s).1, (PHM.setoid2 _ s).2]
  exact ⟨rfl, rfl⟩
include hγ' in
/-- 构造BindD所需见证 -/
theorem setoid7 (s):BindD (V B γ) (V' B γ) (setoidA B γ' s) ∧ BindD (V B γ) (V' B γ) (degNeEval B γ' s) ∧
    BindD (V B γ) (V' B γ) (hyp B γ' s) := by
  have h := (B.B.topBoxH ⟨γ', hγ'⟩ ⟨γ, hγ⟩).setoid5 s
  simp only [BindD, ← (zeroNeOneSub B hγ).sEqStep]
  rw [smEqvEq B hγ, setoidEq B hγ, setoid16 B hγ', degNeEval, hyp, diteEqLeftConstEq2 B hγ', diteEqLeftConstEq B hγ']
  exact ⟨(cone4 _ _).2 h.1, (cone4 _ _).2 h.2.1, (cone4 _ _).2 h.2.2⟩
/-- 改写验证V -/
theorem setoidSetoidEq (h:s ≠ t):V B γ = (APF.RMA.box (degNeEval B γ s) (degNeEval B γ t)) ∧ V' B γ = (APF.RMA.box (hyp B γ s) (hyp B γ t)) := by
  have o:(APF.RMA.box (V B γ) (V' B γ)) = 0 := zeroNeOneSub B hγ
  have o':(APF.RMA.box (V' B γ) (V B γ)) = 0 := (boxMidEqL _ _).trans o
  have setoidMem:(APF.RMA.box (setoidA B γ s) (setoidA B γ t)) = 0 := setoid14 B hγ h
  have flipCondition := (setoid7 B hγ hγ s).1
  have kt := (setoid7 B hγ hγ t).1
  rw [← (setoid2 B hγ s).1, ← (setoid2 B hγ t).1, ← (setoid2 B hγ s).2, ← (setoid2 B hγ t).2,
    add130 _ _ _ (BindD.matE15 o flipCondition kt), add130 _ _ _ (BindD.matE15 o' flipCondition.symm kt.symm), setoidMem]
  norm_num
section Products
open Classical
include hγ'
/-- 分类，把cPair化为积分 -/
theorem matEqInt4 (s t) :
    cPair (degNeEval B γ s) (degNeEval B γ' t) = if s = t then ∫ μ, (γ μ*γ' μ:ℝ) ∂B.m else 0 := by
  split_ifs with h
  exacts [h ▸ B.matEqInt hγ hγ' (valNeZero5 s), B.matEqZero7 hγ hγ' (liZMod5 h)]
/-- 分类，把cPair化为积分 -/
theorem matEqInt6 (s t) :
    cPair (degNeEval B γ s) (hyp B γ' t) = if s = t then 0 else -∫ μ, (γ μ*γ' μ:ℝ) ∂B.m := by
  split_ifs with h
  exacts [B.matEqZero13 hγ hγ' (linZeroApply t) (valNeZero5 s) (iffTop.2 h.symm),
    B.matEqInt2 hγ hγ' (linZeroApply t) (valNeZero72 (Ne.symm h))]
/-- 分类，把cPair化为积分 -/
theorem matEqInt5 (s t) :
    cPair (hyp B γ s) (hyp B γ' t) = if s = t then ∫ μ, (γ μ*γ' μ:ℝ) ∂B.m else 0 := by
  split_ifs with h
  exacts [h ▸ B.matEqInt3 hγ hγ' (linZeroApply s),
    B.matEqZero48 hγ hγ' (linZeroApply s) (linZeroApply t) (liZMod10 h)]
/-- 化简验证cPair -/
theorem mat327 (h0: ∀ μ, γ μ*γ' μ = 0) (s t):cPair (degNeEval B γ s) (degNeEval B γ' t) = 0 ∧
    cPair (degNeEval B γ s) (hyp B γ' t) = 0 ∧ cPair (hyp B γ s) (hyp B γ' t) = 0 := by
  have: ∫ μ, (γ μ*γ' μ:ℝ) ∂B.m = 0 := by simp only [← NNReal.coe_mul, h0, NNReal.coe_zero, integral_zero]
  simp [matEqInt4 B hγ hγ', matEqInt6 B hγ hγ', matEqInt5 B hγ hγ', this]
end Products
omit hγ in
/-- 定义ElimInr2 -/
def ElimInr2 (γ:ℝ → ℝ≥0) (y:M.F):Prop := ∀ s, 0 ≤ cPair y (degNeEval B γ s) ∧ 0 ≤ cPair y (hyp B γ s)
variable {B} {y y':M.F}
/-- 渐近几何中有ElimInr2 B γ y -/
theorem matBox (h:B.SuccCond y):ElimInr2 B γ y := fun s =>
  ⟨((h.coneMemNe hγ).1 _ (valNeZero5 s)).ge, ((h.coneMemNe hγ).2.1 _ (linZeroApply s)).ge⟩
include hγ' in
/-- 构造ElimInr2所需见证 -/
theorem matBox2 (h0: ∀ μ, γ μ*γ' μ = 0) (s):ElimInr2 B γ' (degNeEval B γ s) := fun t =>
  ⟨(mat327 B hγ hγ' h0 s t).1.ge, (mat327 B hγ hγ' h0 s t).2.1.ge⟩
omit hγ in
/-- 化简传递ElimInr2条件 -/
theorem ElimInr2.box (h:ElimInr2 B γ y) (h':ElimInr2 B γ y'):ElimInr2 B γ (APF.RMA.box y y') := fun s => by
  simp only [matE (APF.RMA.box y y')]
  exact ⟨matNonneg5 (matE y _ ▸ (h s).1) (matE y' _ ▸ (h' s).1),
    matNonneg5 (matE y _ ▸ (h s).2) (matE y' _ ▸ (h' s).2)⟩
/-- 改写得BindD (V B γ) (V' B γ) y -/
theorem ElimInr2.setoid7 (h:ElimInr2 B γ y):BindD (V B γ) (V' B γ) y := by
  have pair := setoidSetoidEq B hγ (OnePoint.coe_ne_infty (0:ZMod p))
  refine leNonpos (zeroNeOneSub B hγ) ?_ ?_
  · rw [pair.1]; exact matNonneg5 (h _).1 (h _).1
  · rw [pair.2]; exact matNonneg5 (h _).2 (h _).2
/-- 验证渐近几何的BindD -/
theorem ElimInr2.topSetoid (h:ElimInr2 B γ y) (hst:t ≠ s):BindD (degNeEval B γ s) (hyp B γ t) y :=
  leNonpos (B.topA hγ (linZeroApply t) (valNeZero72 hst)) (h s).1 (h t).2
/-- 用mul_nonneg推出L2F.stepCan -/
theorem ElimInr2.setoidA9 (h:ElimInr2 B γ y) (hst:s ≠ t):L2F.stepCan (setoidA B γ s) (setoidA B γ t) y := by
  have pos: ∀ u, 0 ≤ cPair y (setoidA B γ u) := fun u => by
    rw [setoidA, matE2]
    exact mul_nonneg (NNReal.coe_nonneg _) (matNonneg5 (h u).1 (h u).2)
  exact ((setoid14 B hγ hst).sEqStep y).2 (leNonpos (setoid14 B hγ hst) (pos s) (pos t))
/-- 构造OneTopPlace所需见证 -/
theorem setoidGt {I:Set ℝ} (hI:γ = I.indicator Real.toNNReal) :
    OneTopPlace p fun v => setoidA B γ (Function.invFun (ptEmb p) v) where
  topA s s' h := by simpa only [invEqU] using setoid14 B hγ h
  placeA s := by
    classical
    let T:Finset (OnePoint (ZMod p)) := {((0:ZMod p):OnePoint _), ((1:ZMod p):OnePoint _), OnePoint.infty}
    have card:T.card = 3 := Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩
    have three := (B.B.isStarExtremal_indicator I ⟨γ, hγ⟩ (congrFun hI)).eval8 T card s
    simp only [invEqU, setoid16 B hγ]
    rw [appRange, ← three]
    congr 2
    ext v
    simp [T, ptEmb]
/-- 构造OneInfty所需见证 -/
theorem ElimInr2.setoidGt2 (h:ElimInr2 B γ y):OneInfty (fun v => setoidA B γ (Function.invFun (ptEmb p) v)) y := by
  have h₀:((0:PFC p):OnePoint (PFC p)) = ptEmb p (0:ZMod p) := by simp [ptEmb]
  have h₁:((1:PFC p):OnePoint (PFC p)) = ptEmb p (1:ZMod p) := by simp [ptEmb]
  have h₂:(OnePoint.infty:OnePoint (PFC p)) = ptEmb p OnePoint.infty := by simp [ptEmb]
  simp only [OneInfty, h₀, h₁]
  rw [h₂]
  simp only [invEqU]
  exact ⟨h.setoidA9 hγ (by simp), h.setoidA9 hγ (by simp), h.setoidA9 hγ (by simp)⟩
omit hγ in
/-- 改写证核对elimHyEq的box变换 -/
theorem elimHyEq {n n':M.F} (hn:L2F.IsOpp n n') (hy:BindD n n' y) (hy':BindD n n' y') (c:ℝ≥0) :
    (APF.RMA.box (APF.RMA.box y (c • n)) y') = (APF.RMA.box (APF.RMA.box y y') (c • n)) := by
  rw [boxMidEqL _ y', boxMidEqL y y', BindD.elimA (valEqZero12 hn c) (hy'.stepH c) (hy.stepH c)]
/-- 化简证fibZMod与box换序 -/
theorem card65 {I:Set ℝ} (hI:γ = I.indicator Real.toNNReal) (ω:ℝ≥0) (N:Finset (OnePoint (ZMod p)))
    {y:OnePoint (ZMod p) → M.F} (hy: ∀ v ∈ N, ElimInr2 B γ (y v)) (s) :
    fibZMod p N (fun v => (APF.RMA.box (ω • degNeEval B γ v) (y v))) s =
      (APF.RMA.box (APF.RMA.box (((N.card*ω-oneMod10 N ω)/2) • V B γ) (oneMod10 N ω • degNeEval B γ (exMatTr N ω s))) (fibZMod p N y s)) := by
  have o := zeroNeOneSub B hγ
  have real67 := fun v => (setoid7 B hγ hγ v).1
  have grpOverEqSpan := fun v hvAux => (hy v hvAux).setoid7 hγ
  have split: ∀ (c:ℝ≥0) v, c • degNeEval B γ v = (APF.RMA.box (c • setoidA B γ v) ((c/2) • V B γ)) := fun c v => by
    rw [← (setoid2 B hγ v).1, boxE, ← mul_smul, mul_one_div]
  have oneInf: ∀ v ∈ N, (APF.RMA.box (ω • degNeEval B γ v) (y v)) = (APF.RMA.box (APF.RMA.box (ω • setoidA B γ v) (y v)) ((ω/2) • V B γ)) := fun v hvAux => by
    rw [split, elimHyEq o ((real67 v).smul ω) (grpOverEqSpan v hvAux)]
  have S:fibZMod p N (fun v => (APF.RMA.box (ω • setoidA B γ v) (y v))) s = (APF.RMA.box (oneMod10 N ω • setoidA B γ (exMatTr N ω s)) (fibZMod p N y s)) := by
    have := hLFibreGt p (matE7 B) (setoidGt hγ hI) N (fun v => y (Function.invFun (ptEmb p) v))
      (fun v hvAux => by simpa using (hy v hvAux).setoidGt2 hγ) (fun _ => ω) (fun _ => ω) (fun _ _ => rfl) s
    simpa only [invEqU, fibZMod] using this
  have weights:oneMod10 N ω/2+(N.card*ω-oneMod10 N ω)/2 = N.card*(ω/2) := by
    rw [← add_div, add_tsub_cancel_of_le (by simpa using sumBd6 N fun _ => ω), mul_div_assoc]
  rw [memInvFunEq N s oneInf, card36 N s o fun v hvAux => BindD.box o ((real67 v).smul ω) (grpOverEqSpan v hvAux), S,
    ← elimHyEq o ((real67 _).smul _) (invCard N s o grpOverEqSpan), split, boxMidEqL (_ • V B γ), add28, weights]
end APF.ResGeo.OnePtMeasRealToNNRealThry
end
end

/- P.M06631 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.OnePtMeasRealToNNRealThry
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {M:FMS.{0} (PFC p)} (B:WtModel p M)
section flat16
variable {γ γ':ℝ → ℝ≥0} (hγ:IsBddWt p γ) (hγ':IsBddWt p γ') {d:FpSpace p} (hd:d ≠ 0)
omit [Fact p.Prime] in
/-- μ属于Set.Ico -/
theorem evalAdj2 {m:Measure ℝ} (h:m (Set.Ico 1 (p:ℝ))ᶜ = 0): ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p:ℝ) := h
include hγ
omit [Fact p.Prime] in
/-- 证明γ μ:ℝ可积 -/
theorem intgGt3 {m:Measure ℝ} [IsFiniteMeasure m] (h:m (Set.Ico 1 (p:ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ:ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ((evalAdj2 h).mono fun μ hμ => ?_)
  simpa using hC ⟨μ, hμ, rfl⟩
include hγ' in
omit [Fact (Nat.Prime p)] in
/-- 证明γ μ*γ' μ:ℝ可积 -/
theorem intgGtReal {m:Measure ℝ} [IsFiniteMeasure m] (h:m (Set.Ico 1 (p:ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ*γ' μ:ℝ)) m := intgGt3 (hγ.mul hγ') h
include hd
include hγ' in
/-- 由单调性得B.F γ d=B.F γ' d -/
theorem monoIcoEq (h: ∀ μ ∈ Set.Ico 1 (p:ℝ), γ μ = γ' μ):B.F γ d = B.F γ' d :=
  B.monoIcoEq hγ hγ' ((evalAdj2 B.icoEqZero).mono h) hd
/-- 化简得B.F γ d=0 -/
theorem valEqZero121 (h: ∀ μ ∈ Set.Ico 1 (p:ℝ), γ μ = 0):B.F γ d = 0 := by
  rw [monoIcoEq B hγ (hγ.smul 0) hd fun μ hμ => by simp [h μ hμ], B.smulEq hγ 0 hd, RMA.valEqZero3]
include hγ' in
/-- 以平方根项估计距离 -/
theorem distLeReal {ε:ℝ} (hε:0 ≤ ε) (h: ∀ μ ∈ Set.Ico 1 (p:ℝ), |(γ μ:ℝ)-γ' μ| ≤ ε) :
    dist (B.F γ d) (B.F γ' d) ≤ ε * √(B.m.real Set.univ) := by
  have i₁ := intgGtReal hγ hγ B.icoEqZero
  have i₂ := intgGtReal hγ' hγ' B.icoEqZero
  have i₃ := (intgGtReal hγ hγ' B.icoEqZero).const_mul 2
  have i₄:Integrable (fun μ => (γ μ*γ μ+γ' μ*γ' μ:ℝ)) B.m := i₁.add i₂
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [intIoi, ← matEqPow, ← matEqPow, B.matEqInt hγ hγ hd, B.matEqInt hγ' hγ' hd, B.matEqInt hγ hγ' hd,
    ← integral_const_mul, ← integral_add i₁ i₂, ← integral_sub i₄ i₃, mul_pow,
    Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_ae (i₄.sub i₃) (integrable_const _) ((evalAdj2 B.icoEqZero).mono fun μ hμ => ?_)
  have := sq_le_sq' (abs_le.1 (h μ hμ)).1 (abs_le.1 (h μ hμ)).2
  beta_reduce
  linarith
end flat16
section Frame
variable {s t:OnePoint (ZMod p)} {γ γ':ℝ → ℝ≥0} (hγ:IsBddWt p γ) (hγ':IsBddWt p γ')
/-- 选取𝒦满足SmulInfixl -/
theorem exFinDual (h:s ≠ t): ∃ 𝒦:Set M.F, SmulInfixl 𝒦 ∧ ∀ γ, IsBddWt p γ → degNeEval B γ s ∈ 𝒦 ∧ degNeEval B γ t ∈ 𝒦 := by
  obtain ⟨φ, fin, dual⟩ := ringEqSm _ (liZMod5 h)
  obtain ⟨𝒦, flat, mem, -⟩ := B.flatE _ φ fin dual
  exact ⟨𝒦, flat, fun γ hγ => ⟨(mem γ 0 hγ).1, (mem γ 1 hγ).1⟩⟩
/-- 由t.elim构造oneMod15 -/
def oneMod15 (t:OnePoint (ZMod p)):OnePoint (ZMod p) := t.elim (0:ZMod p) fun _ => OnePoint.infty
/-- 对t归纳得oneMod15 t≠t -/
theorem tNe (t:OnePoint (ZMod p)):oneMod15 t ≠ t := by induction t <;> simp [oneMod15]
include hγ
/-- 证明V与数乘相容 -/
theorem flatMemEq (c:ℝ≥0):V B (c • γ) = c • V B γ := by
  rw [V, V, B.smulEq hγ c (valNeZero3 0), B.smulEq hγ c (valNeZero3 1), boxE]
include hγ'
/-- 改写证合并两次box运算 -/
theorem add254 {β β'} (hβ:IsBddWt p β) (hβ':IsBddWt p β') (h:s ≠ t) :
    (APF.RMA.box (APF.RMA.box (degNeEval B γ s) (degNeEval B γ' t)) (APF.RMA.box (degNeEval B β s) (degNeEval B β' t))) = (APF.RMA.box (degNeEval B (γ+β) s) (degNeEval B (γ'+β') t)) := by
  obtain ⟨𝒦, flat, mem⟩ := exFinDual B h
  rw [flat.elimBoxEq2 (mem _ hγ).1 (mem _ hγ').2 (mem _ hβ).1 (mem _ hβ').2,
    ← B.add13 hγ hβ (valNeZero5 s), ← B.add13 hγ' hβ' (valNeZero5 t)]
/-- 核对V B (γ+γ')与box相等 -/
theorem add312:V B (γ+γ') = (APF.RMA.box (V B γ) (V B γ')) := by
  have h := tNe (p := p) OnePoint.infty
  rw [(setoidSetoidEq B (hγ.add hγ') h).1, (setoidSetoidEq B hγ h).1, (setoidSetoidEq B hγ' h).1, add254 B hγ hγ hγ' hγ' h]
/-- 将cPair展开为积分 -/
theorem intId24 (t):cPair (degNeEval B γ t) (V B γ') = ∫ μ, (γ μ*γ' μ:ℝ) ∂B.m := by
  obtain ⟨𝒦, flat, mem⟩ := exFinDual B (tNe t)
  rw [(setoidSetoidEq B hγ' (tNe t)).1, flat.add _ (mem _ hγ').1 _ (mem _ hγ').2 _ (mem _ hγ).2,
    matEqInt4 B hγ hγ', matEqInt4 B hγ hγ']
  simp [(tNe t).symm]
/-- 以平方根项估计距离 -/
theorem distLeReal2 {ε:ℝ} (hε:0 ≤ ε) (h: ∀ μ ∈ Set.Ico 1 (p:ℝ), |(γ μ:ℝ)-γ' μ| ≤ ε) :
    dist (V B γ) (V B γ') ≤ 2*(ε * √(B.m.real Set.univ)) := by
  have h₀ := distLeReal B hγ hγ' (valNeZero3 0) hε h
  have h₁ := distLeReal B hγ hγ' (valNeZero3 1) hε h
  exact (distBd _ _ _ _).trans (by linarith)
end Frame
/-- 用条件集定义oneMod30 -/
def oneMod30 (σ:ℝ → OnePoint (ZMod p)):Set (M.F × M.F) :=
  {q | ∃ a, IsBddWt p a ∧ q = (V B a, V' B a)} ∪
    {q | ∃ b t, IsBddWt p b ∧ (∀ μ, b μ ≠ 0 → σ μ = t) ∧ q = (degNeEval B b t, hyp B b (oneMod15 t))}
/-- 反证得CommuteMvP (oneMod30 B σ) -/
theorem topExacts (σ:ℝ → OnePoint (ZMod p)):CommuteMvP (oneMod30 B σ) where
  topA := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
    exacts [zeroNeOneSub B ha, B.topA hb (linZeroApply _) (valNeZero72 (tNe t))]
  comapBdL := by
    have ne := tNe (p := p) OnePoint.infty
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, hσ, rfl⟩)
    · refine forall₂_and.1 ?_
      rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', -, rfl⟩)
      · rw [(setoidSetoidEq B ha ne).1, (setoidSetoidEq B ha ne).2]
        exact ⟨BindD.box (zeroNeOneSub B ha') (setoid7 B ha' ha _).2.1 (setoid7 B ha' ha _).2.1,
          BindD.box (zeroNeOneSub B ha') (setoid7 B ha' ha _).2.2 (setoid7 B ha' ha _).2.2⟩
      · have o := B.topA hb' (linZeroApply _) (valNeZero72 (tNe t'))
        have k := matNonposMat o (zeroNeOneSub B ha) (((zeroNeOneSub B ha).sEqStep _).2 (setoid7 B ha hb' t').2.1)
          (((zeroNeOneSub B ha).sEqStep _).2 (setoid7 B ha hb' (oneMod15 t')).2.2)
        exact ⟨(o.sEqStep _).1 k.1, (o.sEqStep _).1 k.2⟩
    · refine forall₂_and.1 ?_
      rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', hσ', rfl⟩)
      · exact ⟨(setoid7 B ha' hb t).2.1, (setoid7 B ha' hb _).2.2⟩
      rcases eq_or_ne t t' with rfl | h
      · simp [BindD, matEqInt4 B hb hb', matEqInt6 B hb hb', matEqInt5 B hb hb', matE (hyp B b _) (degNeEval B b' t),
          matEqInt6 B hb' hb, (tNe t).symm, mul_comm]
      · have h0: ∀ μ, b μ*b' μ = 0 := fun μ => by_contra fun e =>
          h ((hσ μ (left_ne_zero_of_mul e)).symm.trans (hσ' μ (right_ne_zero_of_mul e)))
        have h0Aux: ∀ μ, b' μ*b μ = 0 := fun μ => mul_comm (b μ) _ ▸ h0 μ
        simp [BindD, mat327 B hb hb' h0, matE (hyp B b _) (degNeEval B b' t'), mat327 B hb' hb h0Aux]
/-- 按定义得AtTopH3 (oneMod30 B σ) y -/
theorem exacts2 {B:WtModel p M} {y:M.F} (h:B.SuccCond y) (σ):AtTopH3 (oneMod30 B σ) y := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
  exacts [(matBox ha h).setoid7 ha, (matBox hb h).topSetoid hb (tNe t)]
/-- 由APF.RMA.box构造field -/
def field (a:ℝ → ℝ≥0) (b:OnePoint (ZMod p) → ℝ → ℝ≥0):M.F :=
  (APF.RMA.box (V B a) (boxSum Finset.univ fun t => degNeEval B (b t) t))
/-- 用和定义oneMod23 -/
def oneMod23 (a:ℝ≥0) (b:OnePoint (ZMod p) → ℝ≥0):ℝ := 2*(a*a) + ∑ t, (2*(b t*a)+b t*b t:ℝ)
/-- 要求SignVec含base及supp -/
structure SignVec (σ:ℝ → OnePoint (ZMod p)) (a:ℝ → ℝ≥0) (b:OnePoint (ZMod p) → ℝ → ℝ≥0):Prop where
  base:IsBddWt p a
  completionE: ∀ t, IsBddWt p (b t)
  supp: ∀ t μ, b t μ ≠ 0 → σ μ = t
namespace SignVec
variable {σ:ℝ → OnePoint (ZMod p)} {a a':ℝ → ℝ≥0} {b b':OnePoint (ZMod p) → ℝ → ℝ≥0} (h:SignVec σ a b)
  {s t:OnePoint (ZMod p)}
include h
/-- 推出V B a∈AlgMap3 (oneMod30 B σ) -/
theorem topInlMem:V B a ∈ AlgMap3 (oneMod30 B σ) := (topExacts B σ).zModIff (.inl ⟨a, h.base, rfl⟩)
/-- 按定义证degNeEval属于AlgMap3 -/
theorem addLifts (t):degNeEval B (b t) t ∈ AlgMap3 (oneMod30 B σ) :=
  (topExacts B σ).zModIff (.inr ⟨b t, t, h.completionE t, h.supp t, rfl⟩)
/-- field B a b属于AlgMap3 -/
theorem zModIff:field B a b ∈ AlgMap3 (oneMod30 B σ) :=
  (topExacts B σ).evalIffSmul5.box _ (h.topInlMem B) _ ((topExacts B σ).evalIffSmul5.spanMemL fun t _ => h.addLifts B t)
/-- 把field化为APF.RMA.box -/
theorem fld5 (h':SignVec σ a' b'):field B (a+a') (b+b') = (APF.RMA.box (field B a b) (field B a' b')) := by
  have flat := (topExacts B σ).evalIffSmul5
  rw [field, field, field, flat.elimBoxEq2 (h.topInlMem B) (flat.spanMemL fun t _ => h.addLifts B t) (h'.topInlMem B)
    (flat.spanMemL fun t _ => h'.addLifts B t), add312 B h.base h'.base,
    ← flat.span5 (fun t _ => h.addLifts B t) fun t _ => h'.addLifts B t]
  exact congrArg _ (spanE fun t _ => B.add13 (h.completionE t) (h'.completionE t) (valNeZero5 t))
/-- 线性组合证cPair为零 -/
theorem fldEqZero {y:M.F} (hy:B.SuccCond y):cPair y (field B a b) = 0 := by
  have cone := (topExacts B σ).mat363 (exacts2 hy σ)
  have mul41: ∀ γ, IsBddWt p γ → ∀ t, cPair y (degNeEval B γ t) = 0 := fun γ hγ t => (hy.coneMemNe hγ).1 _ (valNeZero5 t)
  refine (cone.box _ ⟨h.topInlMem B, ?_⟩ _ (cone.spanA fun t _ => ⟨h.addLifts B t, mul41 _ (h.completionE t) t⟩)).2
  have pos := matBox h.base hy
  have pair := setoidSetoidEq B h.base (tNe OnePoint.infty)
  have h₁:0 ≤ cPair y (V B a) := pair.1 ▸ matNonneg5 (pos _).1 (pos _).1
  have h₂:0 ≤ cPair y (V' B a) := pair.2 ▸ matNonneg5 (pos _).2 (pos _).2
  linarith [(zeroNeOneSub B h.base).matNonpos y]
open Classical in
/-- 把field B a b化为APF.RMA.box -/
theorem fldEqSpan (hst:s ≠ t):field B a b = (APF.RMA.box (APF.RMA.box (degNeEval B (a+b s) s) (degNeEval B (a+b t) t)) (boxSum ((Finset.univ.erase s).erase t) fun u => degNeEval B (b u) u)) := by
  have flat := (topExacts B σ).evalIffSmul5
  rw [field, flat.span6 hst (h.addLifts B), ← flat.elimA (h.topInlMem B)
    (flat.box _ (h.addLifts B s) _ (h.addLifts B t)) (flat.spanMemL fun u _ => h.addLifts B u),
    (setoidSetoidEq B h.base hst).1, add254 B h.base h.base (h.completionE s) (h.completionE t) hst]
/-- 把field B a b化为APF.RMA.box -/
theorem fldEqAdd (hst:s ≠ t) (h0: ∀ u, u ≠ s → u ≠ t → ∀ μ ∈ Set.Ico 1 (p:ℝ), b u μ = 0) :
    field B a b = (APF.RMA.box (degNeEval B (a+b s) s) (degNeEval B (a+b t) t)) := by
  rw [h.fldEqSpan B hst, spanEqZero3, boxEqTop]
  intro u hu
  simp only [Finset.mem_erase] at hu
  exact valEqZero121 B (h.completionE u) (valNeZero5 u) (h0 u hu.2.1 hu.1)
/-- 把field B a b化为APF.RMA.box -/
theorem fld8 (h0: ∀ u, u ≠ s → ∀ μ ∈ Set.Ico 1 (p:ℝ), b u μ = 0) :
    field B a b = (APF.RMA.box (V B a) (degNeEval B (b s) s)) := by
  rw [field, (topExacts B σ).evalIffSmul5.span9 (u := fun t => degNeEval B (b t) t) (Finset.mem_univ s) (h.addLifts B s)
    fun u _ hu => valEqZero121 B (h.completionE u) (valNeZero5 u) (h0 u hu)]
/-- 以平方根项估计距离 -/
theorem distLeCard13 {σ'} (h':SignVec σ' a' b') {ε:ℝ} (hε:0 ≤ ε)
    (ha: ∀ μ ∈ Set.Ico 1 (p:ℝ), |(a μ:ℝ)-a' μ| ≤ ε)
    (hb: ∀ t, ∀ μ ∈ Set.Ico 1 (p:ℝ), |(b t μ:ℝ)-b' t μ| ≤ ε):dist (field B a b) (field B a' b') ≤
      (2+Fintype.card (OnePoint (ZMod p)))*(ε * √(B.m.real Set.univ)) := by
  rw [add_mul]
  refine (distBd _ _ _ _).trans (add_le_add (distLeReal2 B h.base h'.base hε ha) ((distBd7 _ _ _).trans ?_))
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  exact Finset.sum_le_card_nsmul _ _ _ fun t _ => distLeReal B (h.completionE t) (h'.completionE t) (valNeZero5 t) hε (hb t)
/-- 渐近几何中oneMod23可积 -/
theorem intgGt4 {m:Measure ℝ} [IsFiniteMeasure m] (hm:m (Set.Ico 1 (p:ℝ))ᶜ = 0) :
    Integrable (fun μ => oneMod23 (a μ) fun t => b t μ) m :=
  ((intgGtReal h.base h.base hm).const_mul 2).add (integrable_finsetSum _ fun t _ =>
    ((intgGtReal (h.completionE t) h.base hm).const_mul 2).add (intgGtReal (h.completionE t) (h.completionE t) hm))
/-- 以积分表示半径平方 -/
theorem fldEqInt:radius (field B a b)^2 = ∫ μ, oneMod23 (a μ) (fun t => b t μ) ∂B.m := by
  classical
  have flat := (topExacts B σ).evalIffSmul5
  have mem := fun t (_:t ∈ Finset.univ) => h.addLifts B t
  have VVA:cPair (V B a) (V B a) = 2 * ∫ μ, (a μ*a μ:ℝ) ∂B.m := by
    have pair := (setoidSetoidEq B h.base (tNe OnePoint.infty)).1
    have add := BindD.matE15 (zeroNeOneSub B h.base) (setoid7 B h.base h.base (oneMod15 OnePoint.infty)).2.1
      (setoid7 B h.base h.base OnePoint.infty).2.1
    rw [← pair, matE _ (degNeEval B a _), matE _ (degNeEval B a _), intId24 B h.base h.base,
      intId24 B h.base h.base] at add
    rw [add, two_mul]
  have pAux: ∀ t, cPair (boxSum Finset.univ fun u => degNeEval B (b u) u) (degNeEval B (b t) t) = ∫ μ, (b t μ*b t μ:ℝ) ∂B.m :=
    fun t => by simp [matE _ (degNeEval B (b t) t), flat.matBd2 (h.addLifts B t) mem, matEqInt4 B (h.completionE t) (h.completionE _)]
  have nonUnitalNonAssocRingLeftDistrib: ∀ t, cPair (V B a) (degNeEval B (b t) t) = ∫ μ, (b t μ*a μ:ℝ) ∂B.m :=
    fun t => by rw [matE, intId24 B (h.completionE t) h.base]
  have i₁ := (intgGtReal h.base h.base B.icoEqZero).const_mul 2
  have i₂ := fun t => (intgGtReal (h.completionE t) h.base B.icoEqZero).const_mul 2
  have i₃ := fun t => intgGtReal (h.completionE t) (h.completionE t) B.icoEqZero
  have i₄: ∀ t, Integrable (fun μ => (2*(b t μ*a μ)+b t μ*b t μ:ℝ)) B.m := fun t => (i₂ t).add (i₃ t)
  rw [field, powEqMat, ← matEqPow, ← matEqPow, VVA, flat.matBd2 (flat.spanMemL mem) mem,
    flat.matBd2 (h.topInlMem B) mem]
  simp only [pAux, nonUnitalNonAssocRingLeftDistrib, oneMod23]
  rw [integral_add i₁ (integrable_finsetSum _ fun t _ => i₄ t), integral_finsetSum _ fun t _ => i₄ t]
  simp only [integral_add (i₂ _) (i₃ _), integral_const_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring
end SignVec
end APF.ResGeo.OnePtMeasRealToNNRealThry
end
end

/- P.M82173 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.OnePtMeasRealToNNRealThry
variable {p:ℕ} [Fact p.Prime]
/-- 用积定义hom -/
def hom (f:ℝ≥0 → ℝ≥0) (γ:ℝ → ℝ≥0) (μ:ℝ):ℝ≥0 := μ.toNNReal*f (γ μ/μ.toNNReal)
/-- 要求EvalThree含zero及evalBd -/
structure EvalThree (k:ℝ≥0) (f:ℝ≥0 → ℝ≥0):Prop where
  zero:f 0 = 0
  evalBd: ∀ ω ω', |(f ω:ℝ)-f ω'| ≤ k * |(ω:ℝ)-ω'|
variable {k:ℝ≥0} {f:ℝ≥0 → ℝ≥0} {γ γ':ℝ → ℝ≥0} {μ:ℝ}
/-- 将hom化为积 -/
theorem toNNRealId3 (hμ:0 ≤ μ):(hom f γ μ:ℝ) = μ*f (γ μ/μ.toNNReal) := by
  rw [hom, NNReal.coe_mul, Real.coe_toNNReal μ hμ]
/-- 核对μ.toNNReal与t/μ相等 -/
theorem toNNRealId6 (hμ:0 ≤ μ) (t:ℝ≥0):((t/μ.toNNReal:ℝ≥0):ℝ) = t/μ := by
  rw [NNReal.coe_div, Real.coe_toNNReal μ hμ]
/-- 逐点，将hom化为数乘 -/
theorem indicatorE10 (f:ℝ≥0 → ℝ≥0) (h0:f 0 = 0) (ω:ℝ≥0) (I:Set ℝ) :
    hom f (ω • I.indicator Real.toNNReal) = f ω • I.indicator Real.toNNReal := by
  funext μ
  by_cases hI:μ ∈ I
  · rcases eq_or_ne μ.toNNReal 0 with e | e
    · simp [hom, hI, e]
    · simp [hom, hI, e, mul_comm]
  · simp [hom, hI, h0]
namespace EvalThree
variable (h:EvalThree k f)
include h
/-- 渐近几何中f连续 -/
theorem contA:Continuous f :=
  (LipschitzWith.of_dist_le_mul fun ω ω' => h.evalBd ω ω').continuous
/-- 化简得hom f γ μ=0 -/
theorem valEqZero83 (h0:γ μ = 0):hom f γ μ = 0 := by simp [hom, h0, h.zero]
/-- 清分母时用差控制两项之差 -/
theorem subLeMul4 (hμ:0 < μ): |(hom f γ μ:ℝ)-hom f γ' μ| ≤ k * |(γ μ:ℝ)-γ' μ| := by
  rw [toNNRealId3 hμ.le, toNNRealId3 hμ.le, ← mul_sub, abs_mul, abs_of_pos hμ]
  refine (mul_le_mul_of_nonneg_left (h.evalBd _ _) hμ.le).trans_eq ?_
  rw [toNNRealId6 hμ.le, toNNRealId6 hμ.le, ← sub_div, abs_div, abs_of_pos hμ]
  field_simp
omit [Fact p.Prime] in
/-- 化简得IsBddWt p (hom f γ) -/
theorem measRealToNNRealCont (hγ:IsBddWt p γ):IsBddWt p (hom f γ) := by
  refine ⟨measurable_real_toNNReal.mul (h.contA.measurable.comp (hγ.1.div measurable_real_toNNReal)), ?_⟩
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨k*C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  have evalBd := h.subLeMul4 (γ := γ) (γ' := 0) (zero_lt_one.trans_le hμ.1)
  rw [h.valEqZero83 (γ := 0) rfl] at evalBd
  simp only [NNReal.coe_zero, sub_zero, Pi.zero_apply, NNReal.abs_eq] at evalBd
  exact (NNReal.coe_le_coe.1 evalBd).trans (mul_le_mul_right (hC ⟨μ, hμ, rfl⟩) k)
/-- 逐点证hom保持加法 -/
theorem add176 (h0: ∀ μ, γ μ*γ' μ = 0):hom f (γ+γ') = hom f γ+hom f γ' := by
  funext μ
  rcases mul_eq_zero.1 (h0 μ) with e | e <;> simp [hom, e, h.zero]
/-- 逐点证hom与indicator换序 -/
theorem indicatorE6 (S:Set ℝ):hom f (S.indicator γ) = S.indicator (hom f γ) := by
  funext μ
  by_cases hS:μ ∈ S <;> simp [hom, hS, h.zero]
end EvalThree
variable (N:Finset (OnePoint (ZMod p))) (s t:OnePoint (ZMod p))
/-- 用商定义algMap -/
def algMap (ω:ℝ≥0):ℝ≥0 := (N.card*ω-oneMod10 N ω)/2
open Classical in
/-- 按条件分段定义completionE -/
def completionE (ω:ℝ≥0):ℝ≥0 := if exMatTr N ω s = t then oneMod10 N ω else 0
/-- 化简得oneMod10 N ω≤N.card*ω -/
theorem cardBd84 (ω:ℝ≥0):oneMod10 N ω ≤ N.card*ω := by simpa using sumBd6 N fun _ => ω
/-- 化简得oneMod10 N 0=0 -/
theorem valEqZero167:oneMod10 N 0 = 0 := by simpa using cardBd84 N 0
/-- 用差控制两项之差 -/
theorem subLeCard7 (ω ω':ℝ≥0): |(oneMod10 N ω:ℝ)-oneMod10 N ω'| ≤ N.card * |(ω:ℝ)-ω'| := by
  simpa using subLeSum N (fun _ => ω) fun _ => ω'
/-- 将algMap化为商 -/
theorem card12 (ω:ℝ≥0):(algMap N ω:ℝ) = (N.card*ω-oneMod10 N ω)/2 := by
  simp [algMap, NNReal.coe_sub (cardBd84 N ω)]
/-- 化简得EvalThree N.card (algMap N) -/
theorem card22:EvalThree N.card (algMap N) where
  zero := by simp [algMap]
  evalBd ω ω' := by
    have h₁ := abs_le.1 (subLeCard7 N ω ω')
    have h₂: |N.card*((ω:ℝ)-ω')| = N.card * |(ω:ℝ)-ω'| := by rw [abs_mul, Nat.abs_cast]
    have h₃ := abs_le.1 h₂.le
    rw [card12, card12, abs_le, NNReal.coe_natCast]
    constructor <;> linarith [h₁.1, h₁.2, h₃.1, h₃.2]
/-- 分情形时用差控制oneMod10 -/
theorem cardBd184 {ω ω':ℝ≥0} (h:exMatTr N ω s ≠ exMatTr N ω' s):(oneMod10 N ω:ℝ) ≤ N.card * |(ω:ℝ)-ω'| := by
  have evalBd := (abs_le.1 (subLeCard7 N ω ω')).2
  rcases minEqSum N (fun _ => ω) (fun _ => ω') (fun e => h (congrFun e s)) with e | e
  · rcases min_eq_bot.1 e with e | e
    · rw [oneMod10, e]; positivity
    · rwa [show oneMod10 N ω' = 0 from e, NNReal.coe_zero, sub_zero] at evalBd
  · simp only [Finset.sum_const, nsmul_eq_mul] at e
    exact (le_add_of_nonneg_right (NNReal.coe_nonneg _)).trans e
/-- 验证基数满足EvalThree -/
theorem cardCompletion:EvalThree N.card (completionE N s t) where
  zero := by simp [completionE, valEqZero167]
  evalBd ω ω' := by
    unfold completionE
    split_ifs with h h' h'
    · exact subLeCard7 N ω ω'
    · simpa using cardBd184 N s fun e => h' (e ▸ h)
    · simpa [abs_sub_comm] using cardBd184 N s fun e => h (e ▸ h')
    · simp only [sub_self, abs_zero]; positivity
/-- 反证传递γ条件 -/
theorem toNNRealDistinct (h:hom (completionE N s t) γ μ ≠ 0):γ μ ≠ 0 ∧ exMatTr N (γ μ/μ.toNNReal) s = t :=
  ⟨fun e => h ((cardCompletion N s t).valEqZero83 e), by_contra fun e => h (by simp [hom, completionE, e])⟩
/-- 化简得completionE N s u ω=0 -/
theorem completionEqZero2 {ω:ℝ≥0} (h:0 < oneMod10 N ω → exMatTr N ω s = t) :
    completionE N s t ω = oneMod10 N ω ∧ ∀ u, u ≠ t → completionE N s u ω = 0 := by
  rcases eq_zero_or_pos (oneMod10 N ω) with e | e
  · simp [completionE, e]
  · exact ⟨by simp [completionE, h e], fun u hu => by simp [completionE, h e, hu.symm]⟩
/-- 验证和满足hom -/
theorem completion3 (hμ:1 ≤ μ) (h:γ μ = 0 ∨ 2*μ ≤ N.card*(γ μ:ℝ) ∧ (γ μ:ℝ) ≤ μ) :
    hom (algMap N) γ μ = {μ | γ μ ≠ 0}.indicator Real.toNNReal μ ∧ (∀ u, u ≠ s → hom (completionE N s u) γ μ = 0) ∧
      hom (algMap N) γ μ+hom (completionE N s s) γ μ = N.card*γ μ-μ.toNNReal := by
  have pos:0 < μ := zero_lt_one.trans_le hμ
  rcases h with h | h
  · simp [(card22 N).valEqZero83 h, (cardCompletion N s _).valEqZero83 h, h]
  have ne:γ μ ≠ 0 := fun e => by simp only [e, NNReal.coe_zero, mul_zero] at h; linarith [h.1]
  have r := cardA21 N (γ μ/μ.toNNReal) (by rw [toNNRealId6 pos.le, ← mul_div_assoc, le_div_iff₀ pos]; exact h.1)
    (by rw [← NNReal.coe_le_coe, toNNRealId6 pos.le, NNReal.coe_one, div_le_one pos]; exact h.2)
  have g := completionEqZero2 N s s fun e => congrFun (r.2 e) s
  have b:hom (algMap N) γ μ = μ.toNNReal := by
    have:algMap N (γ μ/μ.toNNReal) = 1 := NNReal.coe_injective (by rw [card12, r.1]; simp)
    rw [hom, this, mul_one]
  refine ⟨by simp [b, ne], fun u hu => by simp [hom, g.2 u hu], ?_⟩
  refine eq_tsub_of_add_eq (NNReal.coe_injective ?_)
  rw [b, NNReal.coe_add, NNReal.coe_add, toNNRealId3 pos.le, g.1, r.1, toNNRealId6 pos.le, Real.coe_toNNReal μ pos.le]
  push_cast
  field_simp
  ring
section Three
variable (hp:7 ≤ p)
include hp
/-- 渐近几何中a:ZMod p与b不等 -/
theorem zModNeB {a b:ℕ} (h:a ≠ b) (ha:a < 7) (hb:b < 7):(a:ZMod p) ≠ b := fun e =>
  h (((ZMod.natCast_eq_natCast_iff a b p).1 e).eq_of_lt_of_lt (ha.trans_le hp) (hb.trans_le hp))
/-- 转换数域得(oneMod5 p).card=3 -/
theorem card4:(oneMod5 p).card = 3 := by
  rw [oneMod5, Finset.card_map]
  exact Finset.card_eq_three.2 ⟨0, 2, 3,
    by exact_mod_cast zModNeB hp (a := 0) (b := 2) (by simp) (by simp) (by simp),
    by exact_mod_cast zModNeB hp (a := 0) (b := 3) (by simp) (by simp) (by simp),
    by exact_mod_cast zModNeB hp (a := 2) (b := 3) (by simp) (by simp) (by simp), by congr⟩
/-- 转换数域证ZMod与2:ZMod p不等 -/
theorem zModNe:((6:ZMod p):OnePoint (ZMod p)) ≠ (2:ZMod p) := fun e =>
  zModNeB hp (a := 6) (b := 2) (by simp) (by simp) (by simp) (by exact_mod_cast OnePoint.coe_injective e)
/-- 分情形证completionE为零 -/
theorem completionIdEqZero (ω:ℝ≥0) :
    completionE (oneMod5 p) (6:ZMod p) (6:ZMod p) ω+completionE (oneMod5 p) (6:ZMod p) (2:ZMod p) ω = oneMod10 (oneMod5 p) ω ∧
      ∀ u:OnePoint (ZMod p), u ≠ (6:ZMod p) → u ≠ (2:ZMod p) → completionE (oneMod5 p) (6:ZMod p) u ω = 0 := by
  rcases eq_zero_or_pos (oneMod10 (oneMod5 p) ω) with e | e
  · simp [completionE, e]
  rcases zModE66 ω hp e with h | h
  · have g := completionEqZero2 _ _ _ fun _ => h
    exact ⟨by rw [g.1, g.2 _ (zModNe hp).symm, add_zero], fun u hu _ => g.2 u hu⟩
  · have g := completionEqZero2 _ _ _ fun _ => h
    exact ⟨by rw [g.1, g.2 _ (zModNe hp), zero_add], fun u _ hu => g.2 u hu⟩
/-- 由coe_pos推得logPos -/
theorem logPos {ω:ℝ≥0} (h₁:2 < 3*(ω:ℝ)) (h₂:3*(ω:ℝ) < 4) (s:OnePoint (ZMod p)) :
    (oneMod10 (oneMod5 p) ω:ℝ) = min (3*ω-2:ℝ) (4-3*ω) ∧ exMatTr (oneMod5 p) ω s = s := by
  have card := card4 hp
  rcases le_total ω 1 with h | h
  · have r := cardA21 (oneMod5 p) ω (by rw [card]; exact_mod_cast h₁.le) h
    have h':(ω:ℝ) ≤ 1 := h
    rw [card, Nat.cast_ofNat] at r
    exact ⟨by rw [r.1, min_eq_left (by linarith)], congrFun (r.2 (by rw [← NNReal.coe_pos, r.1]; linarith)) s⟩
  · have r := minEqRightCardLt (oneMod5 p) ω card h (by exact_mod_cast h₂.le)
    have h':(1:ℝ) ≤ ω := h
    exact ⟨by rw [r.1, min_eq_right (by linarith)], congrFun (r.2 (by rw [← NNReal.coe_pos, r.1]; linarith)) s⟩
/-- 用3*ω控制乘5的积 -/
theorem mulBd43 {ω:ℝ≥0} (lo:2 < p*(ω:ℝ)) (hi:2*(ω:ℝ) ≤ p) (h: ¬ (2 < 3*(ω:ℝ) ∧ 3*(ω:ℝ) < 4)) :
    5*(oneMod10 (oneMod5 p) ω:ℝ) ≤ 3*ω := by
  have hp1:(1:ℝ) ≤ p := by exact_mod_cast (by omega:1 ≤ p)
  refine mod_cast mulBd48 (oneMod5 p) ω (card4 hp) fun i hi' => ?_
  rcases lt_trichotomy i 0 with neg | rfl | pos
  · have:(p:ℝ)^(i+1) ≤ 1 := zpow_le_one_of_nonpos₀ hp1 (by omega)
    rw [zpow_add_one₀ (by positivity)] at this
    nlinarith [hi'.2]
  · simp only [zpow_zero, mul_one] at hi'
    exact h hi'
  · have:(p:ℝ)^(1:ℤ) ≤ p^i := zpow_le_zpow_right₀ hp1 pos
    rw [zpow_one] at this
    linarith [hi'.1]
end Three
end APF.ResGeo.OnePtMeasRealToNNRealThry
end
end

/- P.M98009 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.OnePtMeasRealToNNRealThry
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {M:FMS.{0} (PFC p)} (B:WtModel p M) (N:Finset (OnePoint (ZMod p)))
  (s:OnePoint (ZMod p)) {γ γ':ℝ → ℝ≥0}
/-- 由field构造eval3 -/
def eval3 (γ:ℝ → ℝ≥0):M.F := field B (hom (algMap N) γ) fun t => hom (completionE N s t) γ
/-- 给出渐近几何条件 -/
def differentiableGtFderiv (γ:ℝ → ℝ≥0) (μ:ℝ):OnePoint (ZMod p) := exMatTr N (γ μ/μ.toNNReal) s
/-- 改写验证SignVec -/
theorem completionGt3 (hγ:IsBddWt p γ) (h: ∀ μ, γ μ ≠ 0 → γ μ = γ' μ) :
    SignVec (differentiableGtFderiv N s γ') (hom (algMap N) γ) fun t => hom (completionE N s t) γ where
  base := (card22 N).measRealToNNRealCont hγ
  completionE t := (cardCompletion N s t).measRealToNNRealCont hγ
  supp t μ h0 := by rw [differentiableGtFderiv, ← h μ (toNNRealDistinct N s t h0).1, (toNNRealDistinct N s t h0).2]
/-- 按定义验证SignVec -/
theorem completionGt (hγ:IsBddWt p γ):SignVec (differentiableGtFderiv N s γ) (hom (algMap N) γ) fun t => hom (completionE N s t) γ :=
  completionGt3 N s hγ fun _ _ => rfl
/-- 构造SignVec所需见证 -/
theorem completionGt2 (hγ:IsBddWt p γ) (hγ':IsBddWt p γ') (h0: ∀ μ, γ μ*γ' μ = 0) :
    SignVec (differentiableGtFderiv N s (γ+γ')) (hom (algMap N) γ) (fun t => hom (completionE N s t) γ) ∧
      SignVec (differentiableGtFderiv N s (γ+γ')) (hom (algMap N) γ') fun t => hom (completionE N s t) γ' :=
  ⟨completionGt3 N s hγ fun μ h => by simp [(mul_eq_zero.1 (h0 μ)).resolve_left h],
    completionGt3 N s hγ' fun μ h => by simp [(mul_eq_zero.1 (h0 μ)).resolve_right h]⟩
/-- 把eval3化为APF.RMA.box -/
theorem mulEqSrE (hγ:IsBddWt p γ) (hγ':IsBddWt p γ') (h0: ∀ μ, γ μ*γ' μ = 0) :
    eval3 B N s (γ+γ') = (APF.RMA.box (eval3 B N s γ) (eval3 B N s γ')) := by
  have parts := completionGt2 N s hγ hγ' h0
  simp only [eval3, (card22 N).add176 h0, (cardCompletion N s _).add176 h0]
  exact parts.1.fld5 B parts.2
/-- 把eval3化为APF.RMA.box -/
theorem eval90 {I:Set ℝ} (hγ:IsBddWt p γ) (hI:γ = I.indicator Real.toNNReal) (ω:ℝ≥0) :
    eval3 B N s (ω • γ) = (APF.RMA.box (algMap N ω • V B γ) (oneMod10 N ω • degNeEval B γ (exMatTr N ω s))) := by
  have maxEqAdd: ∀ t, hom (completionE N s t) (ω • γ) = completionE N s t ω • γ := fun t => hI ▸ indicatorE10 _ (cardCompletion N s t).zero ω I
  have spec5:hom (algMap N) (ω • γ) = algMap N ω • γ := hI ▸ indicatorE10 _ (card22 N).zero ω I
  rw [eval3, (completionGt N s (hγ.smul ω)).fld8 B (s := exMatTr N ω s) fun u hu μ _ => by simp [maxEqAdd, completionE, hu.symm],
    spec5, maxEqAdd, flatMemEq B hγ, degNeEval, B.smulEq hγ _ (valNeZero5 _)]
  simp [completionE]
/-- 以平方根项估计距离 -/
theorem distLeCard10 (hγ:IsBddWt p γ) (hγ':IsBddWt p γ') {ε:ℝ} (hε:0 ≤ ε)
    (h: ∀ μ ∈ Set.Ico 1 (p:ℝ), |(γ μ:ℝ)-γ' μ| ≤ ε):dist (eval3 B N s γ) (eval3 B N s γ') ≤
      (2+Fintype.card (OnePoint (ZMod p)))*(N.card*ε * √(B.m.real Set.univ)) := by
  have evalBd: ∀ f, EvalThree N.card f → ∀ μ ∈ Set.Ico 1 (p:ℝ), |(hom f γ μ:ℝ)-hom f γ' μ| ≤ N.card*ε :=
    fun f hf μ hμ => (hf.subLeMul4 (zero_lt_one.trans_le hμ.1)).trans
      (mul_le_mul_of_nonneg_left (h μ hμ) (Nat.cast_nonneg _))
  exact (completionGt N s hγ).distLeCard13 B (completionGt N s hγ') (by positivity) (evalBd _ (card22 N))
    fun t => evalBd _ (cardCompletion N s t)
variable {y:OnePoint (ZMod p) → M.F} (hy: ∀ v ∈ N, B.SuccCond (y v))
/-- 要求fibZMod与box换序 -/
def Eval3 (y:OnePoint (ZMod p) → M.F) (γ:ℝ → ℝ≥0):Prop :=
  fibZMod p N (fun v => (APF.RMA.box (degNeEval B γ v) (y v))) s = (APF.RMA.box (eval3 B N s γ) (fibZMod p N y s))
/-- 改写得Eval3 B N s y 0 -/
theorem constIndicator:Eval3 B N s y 0 := by
  have h0:IsBddWt p 0 := .const 0
  have indicatorE := eval90 B N s (I := ∅) h0 (Set.indicator_empty _).symm 0
  rw [zero_smul, (card22 N).zero, valEqZero167, RMA.valEqZero3, RMA.valEqZero3, boxEqTop] at indicatorE
  rw [Eval3, indicatorE, xIdL]
  exact memInvFunEq N s fun v _ => by rw [degNeEval, valEqZero121 B h0 (valNeZero5 v) fun _ _ => rfl, xIdL]
include hy
/-- 改写得Eval3 B N s y (ω•γ+γ') -/
theorem Eval3.h0Apply {I:Set ℝ} (hγ:IsBddWt p γ) (hI:γ = I.indicator Real.toNNReal) (ω:ℝ≥0)
    (hγ':IsBddWt p γ') (h0: ∀ μ, γ' μ*γ μ = 0) (h:Eval3 B N s y γ'):Eval3 B N s y (ω • γ+γ') := by
  have h0Aux: ∀ μ, (ω • γ) μ*γ' μ = 0 := fun μ => by
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm (γ μ), h0, mul_zero]
  have oneInf: ∀ v ∈ N, (APF.RMA.box (degNeEval B (ω • γ+γ') v) (y v)) = (APF.RMA.box (ω • degNeEval B γ v) (APF.RMA.box (degNeEval B γ' v) (y v))) := fun v hvAux => by
    have mem: ∀ β, IsBddWt p β → degNeEval B β v ∈ AlgMap3 (oneMod30 B fun _ => v) := fun β hβ =>
      (topExacts B _).zModIff (.inr ⟨β, v, hβ, fun _ _ => rfl, rfl⟩)
    rw [degNeEval, B.add13 (hγ.smul ω) hγ' (valNeZero5 v), ← B.smulEq hγ ω (valNeZero5 v)]
    exact AlgMap3.elimA (mem _ (hγ.smul ω)) (AlgMap3.comapBd (mem _ hγ')) (exacts2 (hy v hvAux) _)
  have parts := completionGt2 N s (hγ.smul ω) hγ' h0Aux
  rw [Eval3, memInvFunEq N s oneInf,
    card65 hγ hI ω N fun v hvAux => (matBox2 hγ' hγ h0 v).box (matBox hγ (hy v hvAux)), h,
    mulEqSrE B N s (hγ.smul ω) hγ' h0Aux, ← algMap, ← eval90 B N s hγ hI]
  exact (AlgMap3.elimA (parts.1.zModIff B) (AlgMap3.comapBd (parts.2.zModIff B))
    (exacts2 (B.succH.fib N y s hy) _)).symm
/-- 验证积满足IsBddWt -/
theorem toNNRealGt_2 {κ:ℝ → ℕ} (hκ:Measurable κ) (c:ℕ → ℝ≥0) (n:ℕ) :
    IsBddWt p (fun μ => if κ μ < n then c (κ μ)*μ.toNNReal else 0) ∧
      Eval3 B N s y fun μ => if κ μ < n then c (κ μ)*μ.toNNReal else 0 := by
  induction n with
  | zero => simpa using ⟨.const 0, constIndicator B N s⟩
  | succ n ih =>
    have indicatorE:IsBddWt p ((κ ⁻¹' {n}).indicator Real.toNNReal) := IsBddWt.idA.indicatorA (hκ (measurableSet_singleton n))
    have split:(fun μ => if κ μ < n+1 then c (κ μ)*μ.toNNReal else 0) =
        c n • (κ ⁻¹' {n}).indicator Real.toNNReal+fun μ => if κ μ < n then c (κ μ)*μ.toNNReal else 0 := by
      funext μ
      rcases lt_trichotomy (κ μ) n with h | h | h
      · simp [h, h.ne, h.le]
      · simp [h]
      · simp [h.ne', h.not_gt, h.not_ge]
    rw [split]
    refine ⟨(indicatorE.smul _).add ih.1, Eval3.h0Apply B N s hy indicatorE rfl _ ih.1 (fun μ => ?_) ih.2⟩
    by_cases h:κ μ < n <;> simp [h, Nat.ne_of_lt]
omit hy [Fact p.Prime] in
/-- 选取函数κ满足Measurable -/
theorem msLtMul (hγ:IsBddWt p γ) {δ:ℝ≥0} (hδ:0 < δ): ∃ (κ:ℝ → ℕ) (n:ℕ), Measurable κ ∧
    ∀ μ ∈ Set.Ico 1 (p:ℝ), κ μ < n ∧ |(γ μ:ℝ)-κ μ*δ*μ| ≤ δ*p := by
  obtain ⟨C, hC⟩ := hγ.2
  have hLe_2:(0:ℝ) < δ := hδ
  refine ⟨fun μ => ⌊γ μ/(δ*μ)⌋₊, ⌊(C:ℝ)/δ⌋₊ + 1,
    (hγ.1.coe_nnreal_real.div (measurable_id.const_mul _)).nat_floor, fun μ hμ => ⟨?_, ?_⟩⟩
  · refine Nat.lt_succ_of_le (Nat.floor_mono ?_)
    have:(γ μ:ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    gcongr
    exact le_mul_of_one_le_right hLe_2.le hμ.1
  · have pos:0 < δ*μ := mul_pos hLe_2 (zero_lt_one.trans_le hμ.1)
    have h₁ := (le_div_iff₀ pos).1 (Nat.floor_le (div_nonneg (γ μ).coe_nonneg pos.le))
    have h₂ := (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one ((γ μ:ℝ)/(δ*μ)))
    have h₃ := mul_le_mul_of_nonneg_left hμ.2.le hLe_2.le
    beta_reduce
    rw [abs_le]
    constructor <;> linarith
/-- 化简证环化简得Eval3 B N s y γ -/
theorem realUniv (hγ:IsBddWt p γ):Eval3 B N s y γ := by
  set R := √(B.m.real Set.univ)
  set C:ℝ := (3+Fintype.card (OnePoint (ZMod p)))*(N.card*p*R)
  have opTgt: ∀ δ:ℝ≥0, 0 < δ →
      dist (fibZMod p N (fun v => (APF.RMA.box (degNeEval B γ v) (y v))) s) (APF.RMA.box (eval3 B N s γ) (fibZMod p N y s)) ≤ δ*C := fun δ hδ => by
    obtain ⟨κ, n, hκ, h⟩ := msLtMul hγ hδ
    obtain ⟨hγ', e⟩ := toNNRealGt_2 B N s hy hκ (fun j => j*δ) n
    set γ' := fun μ:ℝ => if κ μ < n then (κ μ:ℝ≥0)*δ*μ.toNNReal else 0
    have close: ∀ μ ∈ Set.Ico 1 (p:ℝ), |(γ μ:ℝ)-γ' μ| ≤ δ*p := fun μ hμ => by
      simpa [γ', (h μ hμ).1, zero_le_one.trans hμ.1] using (h μ hμ).2
    have h₁:dist (fibZMod p N (fun v => (APF.RMA.box (degNeEval B γ v) (y v))) s) (fibZMod p N (fun v => (APF.RMA.box (degNeEval B γ' v) (y v))) s) ≤
        N.card*(δ*p*R) := by
      rw [← nsmul_eq_mul]
      refine (distBd33 N s).trans (Finset.sum_le_card_nsmul _ _ _ fun v _ => (distBd _ _ _ _).trans ?_)
      rw [dist_self, add_zero]
      exact distLeReal B hγ hγ' (valNeZero5 v) (by positivity) close
    have h₂ := (distBd (eval3 B N s γ) (fibZMod p N y s) (eval3 B N s γ') (fibZMod p N y s)).trans_eq
      (by rw [dist_self, add_zero])
    have h₃ := distLeCard10 B N s hγ hγ' (by positivity) close
    rw [e] at h₁
    refine (dist_triangle_right _ _ _).trans ((add_le_add h₁ (h₂.trans h₃)).trans_eq ?_)
    simp only [C, R]
    ring
  have lim:Tendsto (fun δ:ℝ≥0 => (δ:ℝ)*C) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((NNReal.continuous_coe.mul_const C).tendsto 0).mono_left nhdsWithin_le_nhds
  exact dist_le_zero.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall opTgt))
omit hy in
/-- 将fibZMod值化为eval3 B N s γ -/
theorem eval14 (hγ:IsBddWt p γ):fibZMod p N (degNeEval B γ) s = eval3 B N s γ := by
  have := realUniv B N s (y := fun _ => 0) (fun _ _ => B.succH.cone.zero) hγ
  simpa only [Eval3, boxEqTop, valEqZero38] using this
omit hy in
/-- 归纳证使B.F与degNeEval相等 -/
theorem iciBd {d d':FpSpace p} (hd:LinearIndependent (ZMod p) ![d, d']): ∃ B':WtModel p M, B'.m = B.m ∧
    (∀ y, B.SuccCond y → B'.SuccCond y) ∧ ∀ γ, IsBddWt p γ → ∀ v, B.F γ (oneMod9 p d d' v) = degNeEval B' γ v := by
  obtain ⟨φ, fin, dual⟩ := ringEqSm _ hd
  obtain ⟨g, hg⟩ := evGL.derE _ φ fin dual
  let B':WtModel p M :=
    { B with φ := B.φ.comp (B.a.hom g), rank_app := fun ι _ S => (B.rank_app ι _).trans (B.a.rank_hom_app g ι S) }
  have hF: ∀ γ, IsBddWt p γ → ∀ v ≠ 0, B'.F γ v = B.F γ (g.1 v) := fun γ hγ v hvAux => by
    rw [diteEqLeftConstEq2 B' hγ, diteEqLeftConstEq2 B hγ, ← PHM.smul_F _ g v hvAux]; rfl
  have hH: ∀ γ, IsBddWt p γ → ∀ ψ, NZFS p ψ → B'.H γ ψ = B.H γ (toLinOnePt g ψ) := fun γ hγ ψ hψ => by
    rw [diteEqLeftConstEq B' hγ, diteEqLeftConstEq B hγ, ← PHM.smul_H _ g ψ hψ]; rfl
  refine ⟨B', rfl, fun y hy v ψ hψ hvAux => ?_, fun γ hγ v => ?_⟩
  · rw [hF 1 (.const 1) v fun e => hvAux (by simp [e]), hH 1 (.const 1) ψ hψ]
    exact hy _ _ (hψ.toLinOnePt g) (by simpa using hvAux)
  · have h₀:g.1 (e p 0) = d := (hg 0).1
    have h₁:g.1 (e p 1) = d' := (hg 1).1
    rw [degNeEval, hF γ hγ _ (valNeZero5 v)]
    induction v <;> simp [oneMod9, ptVec, h₀, h₁]
end APF.ResGeo.OnePtMeasRealToNNRealThry
end
end

/- P.M63016 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.IntUF
open RMA CAT0
section Action
variable {K:Type} [Field K] {M:FMS.{0} K} {Γ:Type} [Group Γ]
/-- 以a.toAction为首项构造toF -/
def toF (a:Action Γ M):FMS.AppD Γ M := ⟨a.toAction, a.rank_hom_app⟩
/-- 以a.toAction为首项构造htAr -/
def htAr (a:FMS.AppD Γ M):Action Γ M := ⟨a.toAction, a.logAbs⟩
end Action
variable {p:ℕ} [Fact p.Prime] {M:FMS.{0} (PFC p)}
variable (C:Finset (OnePoint (ZMod p))) (z:OnePoint (ZMod p) → M.F) (s:OnePoint (ZMod p))
/-- 由sum_map推得sumUniv -/
theorem sumUniv (f:M.F → ℝ) :
    ∑ v ∈ C.map (ptEmb (K := PFC p) p), f (z (Function.invFun (ptEmb p) v)) = ∑ v ∈ C, f (z v) := by
  simp only [Finset.sum_map, Function.leftInverse_invFun (ptEmb (K := PFC p) p).injective _]
/-- 把mapF化为fibZMod -/
theorem transEqMatGt {I:Type} {𝒰:Ultrafilter I} (D:I → M.AntiD) {N:FMS.{0} (PFC p)}
    (U:FMS.UFProd 𝒰 (fun i => (D i).grA) N) {V:M.F}
    (hD: ∀ i j, (D i).c j = ⊤ ∨ (D i).c j = ⊥ ∨ ∃ t, (D i).c j = V.step t)
    (h:cPair V (fibZMod p C z s) ≤ ∑ v ∈ C, cPair V (z v)) :
    (U.valPolyLe fun i => (D i).valPolyLe).mapF (fibZMod p C z s) =
      fibZMod p C (fun v => (U.valPolyLe fun i => (D i).valPolyLe).mapF (z v)) s :=
  appGtGt p _ _ _ D U hD (h.trans_eq (sumUniv C z (cPair V)).symm)
/-- 把mapF化为fibZMod -/
theorem appGtInvFunGt {I:Type} {𝒰:Ultrafilter I} {P:I → FMS.{0} (PFC p)} {N:FMS.{0} (PFC p)}
    (U:FMS.UFProd 𝒰 P N) (d: ∀ i, FMS.LaxHom M (P i))
    (h: ∀ᶠ i in (𝒰:Filter I), (d i).mapF (fibZMod p C z s) = fibZMod p C (fun v => (d i).mapF (z v)) s) :
    (U.valPolyLe d).mapF (fibZMod p C z s) = fibZMod p C (fun v => (U.valPolyLe d).mapF (z v)) s := by
  simp only [U.appGt]
  refine ((U.sub35 Unit).limsupMonoEq h).trans (ultraUltrafilterGt p _ _ U (fun i => (d i).eNNRealLeMetric.le)
    (fun v i => (d i).mapF (z (Function.invFun (ptEmb p) v))) fun v _ => FMS.UFProd.ofForallGt _ _).symm
end APF.ResGeo.IntUF
end
end

/- P.M12905 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {M:FMS.{0} (PFC p)} {Γ:Type} [Group Γ]
/-- 选取N满足FMS.TopSuccLe -/
theorem exSubfldSub (a:Action Γ M) (V:M.F) (h: ∀ g, a.smul g V = V) :
    ∃ (N:FMS.{0} (PFC p)) (d:FMS.LaxHom M N) (V':N.F) (b:Action Γ N), FMS.TopSuccLe d V V' ∧
      (∀ g, b.smul g V' = V') ∧
      (∀ g (ι:Type) [Fintype ι] (S:M.Sub ι), (b.hom g).app ι (d.app ι S) = d.app ι ((a.hom g).app ι S)) ∧
      ∀ (C:Finset (OnePoint (ZMod p))) (z:OnePoint (ZMod p) → M.F) s,
        cPair V (fibZMod p C z s) ≤ ∑ v ∈ C, cPair V (z v) → d.mapF (fibZMod p C z s) = fibZMod p C (fun v => d.mapF (z v)) s := by
  obtain ⟨D, 𝒰, N, U, V', b, hD, -, grA, zMod_5, fix, -⟩ := M.ufLeTop V (IntUF.toF a) h
  exact ⟨N, _, V', IntUF.htAr b, grA, fix, fun g ι _ S => (zMod_5 g ι S).symm, fun C z s hz =>
    IntUF.transEqMatGt C z s D U hD hz⟩
/-- 选取N满足FMS.TopSuccLe -/
theorem exSubfldOnePt (V:M.F) :
    ∃ (N:FMS.{0} (PFC p)) (d:FMS.LaxHom M N) (V':N.F), FMS.TopSuccLe d V V' ∧
      ∀ (C:Finset (OnePoint (ZMod p))) (z:OnePoint (ZMod p) → M.F) s,
        cPair V (fibZMod p C z s) ≤ ∑ v ∈ C, cPair V (z v) → d.mapF (fibZMod p C z s) = fibZMod p C (fun v => d.mapF (z v)) s := by
  obtain ⟨N, d, V', -, grA, -, -, bot⟩ := exSubfldSub (IntUF.htAr (FMS.AppD.triv Unit M)) V fun _ => rfl
  exact ⟨N, d, V', grA, bot⟩
end APF.ResGeo
end
end

/- P.M57919 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {M:FMS.{0} (PFC p)} {Γ:Type} [Group Γ]
/-- 要求存在A控制积分 -/
def UnifDiff (V x:ℕ → M.F):Prop :=
  ∀ ε > 0, ∃ A:ℝ, ∀ᶠ d in atTop, ∫ t, (max (|t| - A) 0)^2 ∂differenceMes (x d) (V d) ≤ ε
/-- DirectionalUL含N及质量 -/
structure DirectionalUL (a:Action Γ M) (V:ℕ → M.F) where
  N:FMS.{0} (PFC p)
  mass:N.mass = 1
  U:Ultrafilter ℕ
  hU:(U:Filter ℕ) ≤ atTop
  embed:FMS.LaxHom M N
  low:(ℕ → M.F) → N.F
  dist_low: ∀ x y, UnifDiff V x → UnifDiff V y → dist (low x) (low y) = ultralimit U fun d => asymptoticDist (V d) (x d) (y d)
  embed_eq_low: ∀ u, embed.mapF u = low fun d => (APF.RMA.box u (V d))
  b:Action Γ N
  act_low: ∀ g x, UnifDiff V x → b.smul g (low x) = low fun d => a.smul g (x d)
  act_embed: ∀ g (ι:Type) [Fintype ι] (S:M.Sub ι), (b.hom g).app ι (embed.app ι S) = embed.app ι ((a.hom g).app ι S)
  bot: ∀ (C:Finset (OnePoint (ZMod p))) (z:OnePoint (ZMod p) → M.F) s,
    (∀ᶠ d in atTop, cPair (V d) (fibZMod p C z s) ≤ ∑ v ∈ C, cPair (V d) (z v)) →
    embed.mapF (fibZMod p C z s) = fibZMod p C (fun v => embed.mapF (z v)) s
/-- 构造L2F.FilterDist所需见证 -/
private theorem UnifDiff.lamGt {V x:ℕ → M.F} (hx:UnifDiff V x) {N:ℕ → FMS.{0} (PFC p)} {grA: ∀ d, FMS.LaxHom M (N d)}
    {V': ∀ d, (N d).F} (h: ∀ d, FMS.TopSuccLe (grA d) (V d) (V' d)) {𝒰:Ultrafilter ℕ}
    (h𝒰:(𝒰:Filter ℕ) ≤ atTop):L2F.FilterDist 𝒰 fun d => (APF.RMA.box ((grA d).mapF (x d)) (V' d)) := fun ε hε => by
  obtain ⟨A, hA⟩ := hx (ε^2) (by positivity)
  exact ⟨A.toNNReal, h𝒰 <| hA.mono fun d hd =>
    (pow_le_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ((IntUF.distLeMax2 (h d) (x d) A).trans hd)⟩
/-- 逐点证DirectionalUL非空 -/
theorem sgAct (hM:M.mass = 1) (a:Action Γ M) (V:ℕ → M.F) (h: ∀ g, ∀ᶠ d in atTop, a.smul g (V d) = V d) :
    Nonempty (DirectionalUL a V) := by
  let H:ℕ → Subgroup Γ := fun d => @MulAction.stabilizer Γ M.F _ (IntUF.toF a).mulAct (V d)
  choose N grA V' b filter3 fix zMod_5 bot using fun d => exSubfldSub (a.comp (H d).subtype) (V d) fun g => g.2
  have h𝒰:(hyperfilter ℕ:Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨Ω, ⟨U⟩⟩ := FMS.subGt (hyperfilter ℕ) N M.mass fun d => (grA d).eNNRealLeMetric.le
  obtain ⟨B, π, hπ, hB⟩ := IntUF.filterEqInc U H (fun g => h𝒰 (h g)) fun d => IntUF.toF (b d)
  have hHyperfilterFilter: ∀ g, ∀ᶠ d in (hyperfilter ℕ:Filter ℕ), ∀ (ι:Type) [Fintype ι] (S:M.Sub ι),
      ((b d).hom (π g d)).app ι ((grA d).app ι S) = (grA d).app ι ((a.hom g).app ι S) :=
    fun g => (hπ g).mono fun d hd ι _ S =>
      (zMod_5 d (π g d) ι S).trans (congrArg (fun γ => (grA d).app ι ((a.hom γ).app ι S)) hd)
  refine ⟨{
    N := Ω
    mass := (U.valPolyLe grA).eNNRealLeMetric.trans hM
    U := hyperfilter ℕ
    hU := h𝒰
    embed := U.valPolyLe grA
    low := fun x => U.mvPIffHyperfilter fun d => (APF.RMA.box ((grA d).mapF (x d)) (V' d))
    dist_low := fun x y hx hy => ?_
    embed_eq_low := fun u => ?_
    b := IntUF.htAr B
    act_low := fun g x hx => ?_
    act_embed := fun g ι _ S => (hB g ι _).trans (U.clsE ((hHyperfilterFilter g).mono fun d hd => hd ι S))
    bot := fun C z s hz => IntUF.appGtInvFunGt C z s U grA (h𝒰 (hz.mono fun d hd => bot d C z s hd)) }⟩
  · refine (subEqZeroAbsNonposIffGt ?_).symm
    simpa only [IntUF.distEqMul2 (filter3 _)] using (U.sub35 Unit).tendstoGtDist (hx.lamGt filter3 h𝒰) (hy.lamGt filter3 h𝒰)
  · simp only [IntUF.low6 (filter3 _), U.appGt]
  · refine (U.srcEqLim (b := B) (fun d => (b d).rank_hom_app (π g d)) (hB g Unit) (hx.lamGt filter3 h𝒰)).trans ?_
    refine (U.sub35 Unit).limsupMonoEq ((hHyperfilterFilter g).mono fun d hd => ?_)
    rw [FMS.coneE]
    exact congrArg₂ _ (L2F.ext (funext fun c => hd Unit _)) (fix d (π g d))
/-- 由单调性得UnifDiff V x -/
theorem evLeMono {V x:ℕ → M.F} {y y':M.F} (h: ∀ᶠ d in atTop, differenceMes (x d) (V d) = differenceMes y y') :
    UnifDiff V x := fun ε hε => by
  obtain ⟨A, hA⟩ := ((IntUF.tendstoGtDist3 (IntUF.memLpGt y y')).eventually_le_const hε).exists
  exact ⟨A, h.mono fun d hd => by rwa [hd]⟩
/-- 验证渐近几何的UnifDiff -/
theorem ofForallTopGt (V:ℕ → M.F) (u:M.F):UnifDiff V fun d => (APF.RMA.box u (V d)) :=
  evLeMono (.of_forall fun d => IntUF.xEq (V d) u)
/-- 由单调性得UnifDiff V y -/
theorem UnifDiff.congr {V x y:ℕ → M.F} (h:UnifDiff V x) (e: ∀ᶠ d in atTop, x d = y d):UnifDiff V y := fun ε hε => by
  obtain ⟨A, hA⟩ := h ε hε
  exact ⟨A, (hA.and e).mono fun d hd => hd.2 ▸ hd.1⟩
/-- 化简得UnifDiff V V -/
private theorem xE176 (V:ℕ → M.F):UnifDiff V V := by simpa only [xIdL] using ofForallTopGt V 0
/-- 选取C控制dist (x d) (V d) -/
private theorem UnifDiff.isBddGtFm {V x:ℕ → M.F} (h:UnifDiff V x): ∃ C, ∀ᶠ d in atTop, dist (x d) (V d) ≤ C := by
  obtain ⟨A, hA⟩ := h 1 one_pos
  refine ⟨√(2*1+2*A^2*M.mass), hA.mono fun d hd => Real.le_sqrt_of_sq_le ?_⟩
  linarith [IntUF.distLeMax (x d) (V d) A]
namespace DirectionalUL
variable {a:Action Γ M} {V:ℕ → M.F} (T:DirectionalUL a V)
/-- 由dist_low推得tendstoGtDist -/
private theorem tendstoGtDist {x y:ℕ → M.F} (hx:UnifDiff V x) (hy:UnifDiff V y) :
    Tendsto (fun d => asymptoticDist (V d) (x d) (y d)) T.U (𝓝 (dist (T.low x) (T.low y))) := by
  obtain ⟨C, hC⟩ := hx.isBddGtFm
  obtain ⟨D, hD⟩ := hy.isBddGtFm
  rw [T.dist_low x y hx hy]
  refine tendstoTendstoGt (C := C+D) _ (T.hU ((hC.and hD).mono fun d hd => ?_))
  rw [abs_of_nonneg (distMesNonneg _ _ _)]
  linarith [distLeDist (V d) (x d) (y d), dist_triangle_right (x d) (y d) (V d), hd.1, hd.2]
/-- 由单调性得s=r -/
private theorem limsupReal {f:ℕ → ℝ} {r s:ℝ} (h:Tendsto f T.U (𝓝 s)) (e: ∀ᶠ d in atTop, f d = r):s = r :=
  tendsto_nhds_unique h (tendsto_const_nhds.congr' (T.hU (e.mono fun _ hd => hd.symm)))
/-- 渐近几何中有r≤s -/
private theorem eNNRealBd3 {f g:ℕ → ℝ} {r s:ℝ} (h:Tendsto f T.U (𝓝 r)) (h':Tendsto g T.U (𝓝 s))
    (e: ∀ᶠ d in atTop, f d ≤ g d):r ≤ s := le_of_tendsto_of_tendsto h h' (T.hU e)
/-- 双向比较得T.low x=T.low y -/
theorem lowE2 {x y:ℕ → M.F} (h:UnifDiff V x) (e: ∀ᶠ d in atTop, x d = y d):T.low x = T.low y :=
  dist_eq_zero.1 <| T.limsupReal (T.tendstoGtDist h (h.congr e)) <| e.mono fun d hd =>
    le_antisymm (by simpa only [hd, dist_self] using distLeDist (V d) (y d) (y d)) (distMesNonneg _ _ _)
/-- 化简得T.low V=0 -/
theorem lowEqZero:T.low V = 0 := by simpa only [xIdL, FMS.LaxHom.valEqZero66] using (T.embed_eq_low 0).symm
/-- 用外延性求T.b.smul的值 -/
theorem stepEq (g:Γ) (u:M.F):T.b.smul g (T.embed.mapF u) = T.embed.mapF (a.smul g u) :=
  L2F.ext (funext fun c => T.act_embed g Unit (u.step c))
/-- 由dist102推得tendstoGtLam -/
private theorem tendstoGtLam {x:ℕ → M.F} (h:UnifDiff V x) :
    Tendsto (fun d => dist (x d) (V d)) T.U (𝓝 (radius (T.low x))) := by
  simpa only [IntUF.dist102, T.lowEqZero, radius] using T.tendstoGtDist h (xE176 V)
/-- 推出radius (T.low x)=r -/
theorem powEqRk2 {x:ℕ → M.F} (h:UnifDiff V x) {r:ℝ} (e: ∀ᶠ d in atTop, dist (x d) (V d) = r) :
    radius (T.low x) = r := T.limsupReal (T.tendstoGtLam h) e
/-- 由cPair推得tendstoGtLim -/
private theorem tendstoGtLim {x:ℕ → M.F} (hx:UnifDiff V x) (u:M.F) :
    Tendsto (fun d => (dist (x d) (V d)^2+radius u^2-asymptoticDist (V d) (x d) (APF.RMA.box u (V d))^2)/2) T.U
      (𝓝 (cPair (T.low x) (T.embed.mapF u))) := by
  rw [cPair, FMS.LaxHom.matIdEq3, T.embed_eq_low]
  exact ((((T.tendstoGtLam hx).pow 2).add_const _).sub ((T.tendstoGtDist hx (ofForallTopGt V u)).pow 2)).div_const 2
/-- 用cPair控制r -/
theorem rLeMat {x:ℕ → M.F} (hx:UnifDiff V x) (u:M.F) {r:ℝ}
    (h: ∀ᶠ d in atTop, r ≤ cPair (x d) u-cPair (V d) u):r ≤ cPair (T.low x) (T.embed.mapF u) :=
  T.eNNRealBd3 tendsto_const_nhds (T.tendstoGtLim hx u) (h.mono fun _ hd => hd.trans (IntUF.matLeDist4 _ _ _))
/-- 由单调性得(T.low x).mom1=r -/
theorem lowEqR {x:ℕ → M.F} (h:UnifDiff V x) {r:ℝ} (e: ∀ᶠ d in atTop, (x d).mom1-(V d).mom1 = r) :
    (T.low x).mom1 = r := by
  have key: ∀ c:ℝ, c*r ≤ c*(T.low x).mom1 := fun c => by
    have := T.rLeMat h (L2F.const c) (r := c*r) <| e.mono fun d hd => by
      rw [matE, matE (V d), L2F.matEqMul, L2F.matEqMul, ← hd, mul_sub]
    rwa [FMS.LaxHom.mapF, L2F.const6, matE, L2F.matEqMul] at this
  linarith [key 1, key (-1)]
/-- 用limsupReal推出dist -/
theorem dist27 {u u':M.F} (h: ∀ᶠ d in atTop, cPair (V d) (APF.RMA.box u u') = cPair (V d) u+cPair (V d) u') :
    dist (T.embed.mapF u) (T.embed.mapF u') = dist u u' ∧ T.embed.mapF (APF.RMA.box u u') = (APF.RMA.box (T.embed.mapF u) (T.embed.mapF u')) := by
  have iso:dist (T.embed.mapF u) (T.embed.mapF u') = dist u u' := by
    rw [T.embed_eq_low, T.embed_eq_low]
    exact T.limsupReal (T.tendstoGtDist (ofForallTopGt V u) (ofForallTopGt V u')) (h.mono fun _ => IntUF.dist83)
  exact ⟨iso, L2F.lipschitzMatEq _ _ _ iso⟩
/-- 证明mapF与数乘相容 -/
theorem huMatEq (c:ℝ≥0) (u:M.F):T.embed.mapF (c • u) = c • T.embed.mapF u := T.embed.contContEq2 c u
/-- 推出dist (T.low x) (T.low y)=r -/
theorem distEqMul2 {x y:ℕ → M.F} (hx:UnifDiff V x) (hy:UnifDiff V y) {r:ℝ}
    (h: ∀ᶠ d in atTop, cPair (V d) (APF.RMA.box (x d) (y d)) = cPair (V d) (x d)+cPair (V d) (y d) ∧ dist (x d) (y d) = r) :
    dist (T.low x) (T.low y) = r :=
  T.limsupReal (T.tendstoGtDist hx hy) (h.mono fun _ hd => (IntUF.dist66 hd.1).trans hd.2)
/-- 推出dist (T.low x) (T.low y)≤r -/
theorem distLeR4 {x y:ℕ → M.F} (hx:UnifDiff V x) (hy:UnifDiff V y) {r:ℝ}
    (h: ∀ᶠ d in atTop, dist (x d) (y d) ≤ r):dist (T.low x) (T.low y) ≤ r :=
  T.eNNRealBd3 (T.tendstoGtDist hx hy) tendsto_const_nhds (h.mono fun _ hd => (distLeDist _ _ _).trans hd)
/-- 由单调性，将box值化为T.low z -/
theorem low6 {x y z:ℕ → M.F} (hx:UnifDiff V x) (hy:UnifDiff V y) (hz:UnifDiff V z)
    (h: ∀ᶠ d in atTop, cPair (V d) (APF.RMA.box (x d) (y d)) = cPair (V d) (x d)+cPair (V d) (y d) ∧ (APF.RMA.box (x d) (y d)) = (APF.RMA.box (z d) (V d))) :
    (APF.RMA.box (T.low x) (T.low y)) = T.low z := by
  have norm:radius (T.low z)^2 = radius (APF.RMA.box (T.low x) (T.low y))^2 := by
    have lim := ((((T.tendstoGtLam hx).pow 2).const_mul 2).add (((T.tendstoGtLam hy).pow 2).const_mul 2)).sub
      ((T.tendstoGtDist hx hy).pow 2)
    have := tendsto_nhds_unique_of_eventuallyEq ((T.tendstoGtLam hz).pow 2) lim <| T.hU <| h.mono fun d hd => by
      simp only [IntUF.dist66 hd.1]
      exact IntUF.dist68 hd.1 hd.2
    rw [this, powEqMat, intIoi]
    ring
  have h₁:dist (T.low z) (T.low x) ≤ radius (T.low y) :=
    T.eNNRealBd3 (T.tendstoGtDist hz hx) (T.tendstoGtLam hy) (h.mono fun _ hd => IntUF.distBd128 hd.2)
  have h₂:dist (T.low z) (T.low y) ≤ radius (T.low x) :=
    T.eNNRealBd3 (T.tendstoGtDist hz hy) (T.tendstoGtLam hx)
      (h.mono fun _ hd => IntUF.distBd128 ((boxMidEqL _ _).trans hd.2))
  refine (wId ?_ ?_).symm
  · exact (pow_left_inj₀ (valNN _) (valNN _) two_ne_zero).1 norm |>.le
  · have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
    have h₄ := pow_le_pow_left₀ dist_nonneg h₂ 2
    rw [intIoi] at h₃ h₄
    linarith
/-- 由单调性证box与low换序 -/
theorem low5 {x:ℕ → M.F} {u:M.F} (hx:UnifDiff V x) (hz:UnifDiff V fun d => (APF.RMA.box (x d) u))
    (h: ∀ᶠ d in atTop, cPair (V d) (APF.RMA.box (x d) u) = cPair (V d) (x d)+cPair (V d) u) :
    (APF.RMA.box (T.low x) (T.embed.mapF u)) = T.low fun d => (APF.RMA.box (x d) u) := by
  rw [T.embed_eq_low]
  refine T.low6 hx (ofForallTopGt V u) hz (h.mono fun d hd => ?_)
  have e:(APF.RMA.box (x d) (APF.RMA.box u (V d))) = (APF.RMA.box (APF.RMA.box (x d) u) (V d)) := by
    simpa only [RMA.valEqZero3, boxEqTop, zero_add, one_smul] using add130 (V d) (x d) u hd 0 1
  exact ⟨by rw [e, IntUF.mat31, IntUF.mat31, hd, add_assoc], e⟩
/-- 双向比较传递L2F.stepCan条件 -/
theorem atTopLow {n n':M.F} (h:L2F.IsOpp n n') (hk: ∀ᶠ d in atTop, L2F.stepCan n n' (V d)) :
    L2F.IsOpp (T.embed.mapF n) (T.embed.mapF n') ∧ (∀ u, L2F.stepCan n n' u → L2F.stepCan (T.embed.mapF n) (T.embed.mapF n') (T.embed.mapF u)) ∧
    ∀ x, UnifDiff V x → (∀ᶠ d in atTop, L2F.stepCan n n' (x d)) → L2F.stepCan (T.embed.mapF n) (T.embed.mapF n') (T.low x) := by
  have zero:(APF.RMA.box n n') = 0 := h
  have topA:L2F.IsOpp (T.embed.mapF n) (T.embed.mapF n') := by
    have := (T.dist27 (u := n) (u' := n') <| hk.mono fun d hd => by
      rw [zero, matEqZero, (h.sEqStep _).1 hd]).2
    rw [zero, FMS.LaxHom.valEqZero66] at this
    exact this.symm
  refine ⟨topA, fun u hu => (topA.sEqStep _).2 (le_antisymm (topA.matNonpos _) ?_),
    fun x hx hx' => (topA.sEqStep _).2 (le_antisymm (topA.matNonpos _) ?_)⟩
  · linarith [(h.sEqStep _).1 hu, T.embed.matNonpos u n, T.embed.matNonpos u n']
  · refine T.eNNRealBd3 tendsto_const_nhds ((T.tendstoGtLim hx n).add (T.tendstoGtLim hx n')) ?_
    filter_upwards [hk, hx'] with d h₁ h₂
    linarith [(h.sEqStep _).1 h₁, (h.sEqStep _).1 h₂, IntUF.matLeDist4 (V d) (x d) n, IntUF.matLeDist4 (V d) (x d) n']
end DirectionalUL
end APF.ResGeo
end
end

/- P.M68397 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
/-- 取lo为l*(1-η/4) -/
def lo (η l:ℝ):ℝ := l*(1-η/4)
/-- 取hiEnd为l*(1+η/2) -/
def hiEnd (η l:ℝ):ℝ := l*(1+η/2)
/-- 用对数定义winMass -/
def winMass (η:ℝ):ℝ := Real.log ((1+η/2)/(1-η/4))
/-- 由Set.Ioo构造window -/
def window (η l:ℝ):Set ℝ := Set.Ioo (lo η l) (hiEnd η l)
/-- 取值为(l*(2-η/2)).toNNReal -/
def eval4 (η l:ℝ):ℝ≥0 := (l*(2-η/2)).toNNReal
/-- 取值为(hiEnd η l).toNNReal -/
def hiEndNNReal (η l:ℝ):ℝ≥0 := (hiEnd η l).toNNReal
/-- 用toNNReal定义windowTent -/
def windowTent (η l:ℝ) (μ:ℝ):ℝ≥0 := (min (hiEnd η l-μ) (2*μ-2*lo η l)).toNNReal
/-- 用indicator定义winInd -/
def winInd (η l:ℝ):ℝ → ℝ≥0 := (window η l).indicator 1
/-- 要求WinOK含seven_le及eta_pos -/
structure WinOK (p:ℕ) (η l:ℝ):Prop where
  seven_le:7 ≤ p
  eta_pos:0 < η
  eta_lt:η < 1/4
  two_le_l:2 ≤ l
  lp:2*l ≤ p
variable {p:ℕ} [Fact p.Prime]
omit [Fact (Nat.Prime p)] in
/-- 多项式估算得15/16*l≤lo η l -/
private theorem WinOK.mulBd2 {η l:ℝ} (h:WinOK p η l):15/16*l ≤ lo η l := by
  rw [lo]; nlinarith [h.eta_lt, h.two_le_l]
omit [Fact (Nat.Prime p)] in
/-- 多项式估算得lo η l<hiEnd η l -/
private theorem WinOK.iooIffLt {η l:ℝ} (h:WinOK p η l):lo η l < hiEnd η l := by
  rw [lo, hiEnd]; nlinarith [h.eta_pos, h.two_le_l]
omit [Fact (Nat.Prime p)] in
/-- 多项式估算得hiEnd η l≤9/8*l -/
private theorem WinOK.lamBd5 {η l:ℝ} (h:WinOK p η l):hiEnd η l ≤ 9/8*l := by
  rw [hiEnd]; nlinarith [h.eta_lt, h.two_le_l]
omit [Fact (Nat.Prime p)] in
/-- window η l包含于Set.Ico -/
theorem WinOK.icoInc {η l:ℝ} (h:WinOK p η l):window η l ⊆ Set.Ico 1 (p:ℝ) := fun _ hμ =>
  ⟨by linarith [hμ.1, h.mulBd2, h.two_le_l], by linarith [hμ.2, h.lamBd5, h.two_le_l, h.lp]⟩
omit [Fact (Nat.Prime p)] in
/-- 推出IsBddWt p (winInd η l) -/
theorem indicatorBase2 (η l:ℝ):IsBddWt p (winInd η l) := (IsBddWt.const 1).indicatorA measurableSet_Ioo
omit [Fact (Nat.Prime p)] in
/-- 展开得IsBddWt p (windowTent η l) -/
theorem unfoldProp (η l:ℝ):IsBddWt p (windowTent η l) := by
  refine ⟨by unfold windowTent; fun_prop, (hiEnd η l).toNNReal, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_mono ((min_le_left _ _).trans (by linarith [hμ.1]))
omit [Fact (Nat.Prime p)] in
/-- 把对数积分化为积分 -/
private theorem WinOK.mesEqInt {η l:ℝ} (h:WinOK p η l) (f:ℝ → ℝ) :
    ∫ μ in window η l, f μ ∂logMes p = ∫ μ in lo η l..hiEnd η l, μ⁻¹*f μ := by
  have measGt:MeasurableSet (window η l) := measurableSet_Ioo
  rw [logMes, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop) (by simp) _ measGt,
    Measure.restrict_restrict measGt, Set.inter_eq_left.2 h.icoInc, intervalIntegral.integral_of_le h.iooIffLt.le,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measGt fun μ hμ => ?_
  rw [ENNReal.toReal_ofReal (inv_nonneg.2 (zero_le_one.trans (h.icoInc hμ).1)), smul_eq_mul]
omit [Fact (Nat.Prime p)] in
/-- 逐点，把积分化为商 -/
private theorem WinOK.indicatorEqPow {η l:ℝ} (h:WinOK p η l) (n:ℕ) :
    ∫ μ, μ^(n+1)*(winInd η l μ:ℝ) ∂logMes p = (hiEnd η l^(n+1)-lo η l^(n+1))/(n+1) := by
  have ind:(fun μ => μ^(n+1)*(winInd η l μ:ℝ)) = (window η l).indicator fun μ => μ^(n+1) := by
    funext μ
    by_cases hμ:μ ∈ window η l <;> simp [winInd, hμ]
  rw [ind, integral_indicator (s := window η l) measurableSet_Ioo, h.mesEqInt, ← integral_pow]
  refine intervalIntegral.integral_congr fun μ hμ => ?_
  rw [Set.uIcc_of_le h.iooIffLt.le] at hμ
  have:μ ≠ 0 := by linarith [hμ.1, h.mulBd2, h.two_le_l]
  rw [pow_succ', inv_mul_cancel_left₀ this]
omit [Fact (Nat.Prime p)] in
/-- 合并积分与二重积分的条件 -/
theorem WinOK.indicatorBase {η l:ℝ} (h:WinOK p η l): ∫ μ, (winInd η l μ:ℝ) ∂logMes p = winMass η ∧
    ∫ μ, μ*(winInd η l μ:ℝ) ∂logMes p = hiEnd η l-lo η l ∧
    ∫ μ, μ^2*(winInd η l μ:ℝ) ∂logMes p = (hiEnd η l^2-lo η l^2)/2 := by
  refine ⟨?_, by simpa using h.indicatorEqPow 0, by simpa [one_add_one_eq_two] using h.indicatorEqPow 1⟩
  have ind:(fun μ => (winInd η l μ:ℝ)) = (window η l).indicator fun _ => 1 := by
    funext μ
    by_cases hμ:μ ∈ window η l <;> simp [winInd, hμ]
  have pos:0 < lo η l := by linarith [h.mulBd2, h.two_le_l]
  rw [ind, integral_indicator (s := window η l) measurableSet_Ioo, h.mesEqInt]
  simp only [mul_one]
  rw [integral_inv_of_pos pos (pos.trans h.iooIffLt), hiEnd, lo, mul_div_mul_left _ _ (by linarith [h.two_le_l]), winMass]
omit [Fact (Nat.Prime p)] in
/-- 由windowTent推得memLowLe -/
theorem WinOK.memLowLe {η l:ℝ} (h:WinOK p η l) (μ:ℝ) :
    (windowTent η l μ:ℝ) ≤ η*l/2 ∧ (0 < windowTent η l μ ↔ μ ∈ window η l) := by
  constructor
  · have h₁ := min_le_left (hiEnd η l-μ) (2*μ-2*lo η l)
    have h₂ := min_le_right (hiEnd η l-μ) (2*μ-2*lo η l)
    rw [windowTent, Real.coe_toNNReal']
    refine max_le ?_ (by nlinarith [h.eta_pos, h.two_le_l])
    simp only [hiEnd, lo] at h₁ h₂ ⊢
    linarith
  · rw [windowTent, Real.toNNReal_pos, lt_min_iff]
    exact ⟨fun e => ⟨by linarith [e.2], by linarith [e.1]⟩, fun e => ⟨by linarith [e.2], by linarith [e.1]⟩⟩
omit [Fact (Nat.Prime p)] in
/-- 线性组合证η对和的封闭性 -/
theorem WinOK.expBd2 {η l:ℝ} (h:WinOK p η l):η/2 ≤ winMass η ∧ winMass η ≤ η ∧ Real.exp (winMass η) ≤ 1+η := by
  have h₀ := h.eta_pos
  have h₁:0 < 1-η/4 := by linarith [h.eta_lt]
  have pos:0 < (1+η/2)/(1-η/4) := by positivity
  have le:(1+η/2)/(1-η/4) ≤ 1+η := by rw [div_le_iff₀ h₁]; nlinarith [h.eta_lt]
  refine ⟨le_trans ?_ (Real.one_sub_inv_le_log_of_pos pos), (Real.log_le_sub_one_of_pos pos).trans (by linarith),
    by rwa [winMass, Real.exp_log pos]⟩
  rw [inv_div, le_sub_comm, div_le_iff₀ (by positivity)]
  nlinarith [h.eta_lt]
/-- 用指数控制幂 -/
private theorem maxLeExp9 {l x:ℝ} (hl:0 < l):(max (l-x) 0)^2 ≤ l^2*Real.exp (-2*x/l) := by
  have h₁:l-x ≤ l*Real.exp (-x/l) := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x/l)) hl.le
    rwa [mul_add, mul_div_cancel₀ _ hl.ne', mul_one, neg_add_eq_sub] at this
  rw [show -2*x/l = (2:ℕ)*(-x/l) by push_cast; ring, Real.exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le h₁ (by positivity)) 2
set_option maxHeartbeats 1200000 in
omit [Fact (Nat.Prime p)] in
/-- 用l^2/ρ控制对数积分 -/
theorem WinOK.maxLePow {η l:ℝ} (h:WinOK p η l) {ρ:ℝ} (hρ:1 ≤ ρ) :
    ∫ μ in window η l, (max (l-ρ*windowTent η l μ) 0)^2 ∂logMes p ≤ l^2/ρ := by
  have hl:0 < l := by linarith [h.two_le_l]
  have hlo:0 < lo η l := by linarith [h.mulBd2]
  have hLamBd4:0 < ρ := zero_lt_one.trans_le hρ
  let E₁:ℝ → ℝ := fun μ => Real.exp (-2*(ρ*(hiEnd η l-μ))/l)
  let E₂:ℝ → ℝ := fun μ => Real.exp (-2*(ρ*(2*μ-2*lo η l))/l)
  have deriv: ∀ μ, HasDerivAt (fun μ => l/(2*ρ)*E₁ μ-l/(4*ρ)*E₂ μ) (E₁ μ+E₂ μ) μ := fun μ => by
    have d₁ := (((((hasDerivAt_id μ).const_sub (hiEnd η l)).const_mul ρ).const_mul (-2)).div_const l).exp
    have d₂ := ((((((hasDerivAt_id μ).const_mul 2).sub_const (2*lo η l)).const_mul ρ).const_mul (-2)).div_const
      l).exp
    refine ((d₁.const_mul (l/(2*ρ))).sub (d₂.const_mul (l/(4*ρ)))).congr_deriv ?_
    simp only [E₁, E₂, id]
    field_simp
    ring
  have cont:Continuous fun μ => E₁ μ+E₂ μ := by fun_prop
  have bound: ∀ μ ∈ Set.Icc (lo η l) (hiEnd η l),
      μ⁻¹*(max (l-ρ*windowTent η l μ) 0)^2 ≤ (lo η l)⁻¹*l^2*(E₁ μ+E₂ μ) := fun μ hμ => by
    rw [mul_assoc]
    refine mul_le_mul (inv_anti₀ hlo hμ.1) ((maxLeExp9 hl).trans ?_) (sq_nonneg _) (by positivity)
    rw [windowTent, Real.coe_toNNReal _ (le_min (by linarith [hμ.2]) (by linarith [hμ.1]))]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg l)
    rcases min_choice (hiEnd η l-μ) (2*μ-2*lo η l) with e | e <;> rw [e]
    exacts [le_add_of_nonneg_right (Real.exp_pos _).le, le_add_of_nonneg_left (Real.exp_pos _).le]
  have int:IntervalIntegrable (fun μ => μ⁻¹*(max (l-ρ*windowTent η l μ) 0)^2) volume (lo η l) (hiEnd η l) := by
    have ht : Continuous fun μ => (windowTent η l μ : ℝ) := by
      unfold windowTent
      exact ((continuous_const.sub continuous_id).min ((continuous_const.mul continuous_id).sub continuous_const)).max continuous_const
    have hs : Continuous fun μ => (max (l-ρ*windowTent η l μ) 0)^2 :=
      ((continuous_const.sub (continuous_const.mul ht)).max continuous_const).pow 2
    refine (ContinuousOn.mul (continuousOn_inv₀.mono fun μ hμ => ?_) hs.continuousOn).intervalIntegrable
    rw [Set.uIcc_of_le h.iooIffLt.le] at hμ
    exact (hlo.trans_le hμ.1).ne'
  rw [h.mesEqInt]
  refine (intervalIntegral.integral_mono_on h.iooIffLt.le int
    ((cont.const_mul _).intervalIntegrable _ _) bound).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun μ _ => deriv μ)
    (cont.intervalIntegrable _ _)]
  have e₁:E₁ (hiEnd η l) = 1 := by simp [E₁]
  have e₂:E₂ (lo η l) = 1 := by simp [E₂]
  have p₁:0 ≤ l/(2*ρ)*E₁ (lo η l) := by positivity
  have p₂:0 ≤ l/(4*ρ)*E₂ (hiEnd η l) := by positivity
  calc _ ≤ (lo η l)⁻¹*l^2*(l/(2*ρ)+l/(4*ρ)) := by
        rw [e₁, e₂]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = l^2/ρ*(3/4*l/lo η l) := by field_simp; ring
    _ ≤ l^2/ρ := mul_le_of_le_one_right (by positivity) ((div_le_one hlo).2 (by linarith [h.mulBd2]))
namespace WtModel
variable {M:FMS.{0} (PFC p)} (B:WtModel p M) {d d':FpSpace p} (hd:LinearIndependent (ZMod p) ![d, d'])
  {γ:ℝ → ℝ≥0} (hγ:IsBddWt p γ)
include hd hγ
/-- 构造fibZMod所需见证 -/
theorem indicatorIdL (N:Finset (OnePoint (ZMod p))) (y:OnePoint (ZMod p) → M.F) (hy: ∀ v ∈ N, B.SuccCond (y v)) (s) :
    fibZMod p N (fun v => (APF.RMA.box (B.F γ (oneMod9 p d d' v)) (y v))) s = (APF.RMA.box (fibZMod p N (fun v => B.F γ (oneMod9 p d d' v)) s) (fibZMod p N y s)) ∧
    cPair (fibZMod p N (fun v => B.F γ (oneMod9 p d d' v)) s) (fibZMod p N y s) = 0 := by
  obtain ⟨B', -, comapBd, e⟩ := OnePtMeasRealToNNRealThry.iciBd B hd
  have hy' := fun v hvAux => comapBd _ (hy v hvAux)
  simp only [e γ hγ]
  rw [OnePtMeasRealToNNRealThry.eval14 B' N s hγ, matE]
  exact ⟨OnePtMeasRealToNNRealThry.realUniv B' N s hy' hγ, (OnePtMeasRealToNNRealThry.completionGt N s hγ).fldEqZero B' (B'.succH.fib N y s hy')⟩
/-- 把fibZMod化为APF.RMA.box -/
theorem add82 {γ':ℝ → ℝ≥0} (hγ':IsBddWt p γ') (h0: ∀ μ, γ μ*γ' μ = 0) (N:Finset (OnePoint (ZMod p))) (s) :
    fibZMod p N (fun v => B.F (γ+γ') (oneMod9 p d d' v)) s =
      (APF.RMA.box (fibZMod p N (fun v => B.F γ (oneMod9 p d d' v)) s) (fibZMod p N (fun v => B.F γ' (oneMod9 p d d' v)) s)) := by
  obtain ⟨B', -, -, e⟩ := OnePtMeasRealToNNRealThry.iciBd B hd
  simp only [e γ hγ, e γ' hγ', e _ (hγ.add hγ')]
  rw [OnePtMeasRealToNNRealThry.eval14 B' N s hγ, OnePtMeasRealToNNRealThry.eval14 B' N s hγ', OnePtMeasRealToNNRealThry.eval14 B' N s (hγ.add hγ'), OnePtMeasRealToNNRealThry.mulEqSrE B' N s hγ hγ' h0]
/-- 把fibZMod化为APF.RMA.box -/
theorem card11 (N:Finset (OnePoint (ZMod p)))
    (h: ∀ μ ∈ Set.Ico (1:ℝ) p, γ μ = 0 ∨ 2*μ ≤ N.card*(γ μ:ℝ) ∧ (γ μ:ℝ) ≤ μ) {s t} (hst:s ≠ t) :
    fibZMod p N (fun v => B.F γ (oneMod9 p d d' v)) s =
      (APF.RMA.box (B.F (fun μ => N.card*γ μ-μ.toNNReal) (oneMod9 p d d' s)) (B.F ({μ | γ μ ≠ 0}.indicator Real.toNNReal) (oneMod9 p d d' t))) := by
  obtain ⟨B', -, -, e⟩ := OnePtMeasRealToNNRealThry.iciBd B hd
  have completionGt := OnePtMeasRealToNNRealThry.completionGt N s hγ
  have r := fun μ (hμ:μ ∈ Set.Ico (1:ℝ) p) => OnePtMeasRealToNNRealThry.completion3 N s hμ.1 (h μ hμ)
  have h₁:IsBddWt p fun μ => N.card*γ μ-μ.toNNReal := (hγ.smul N.card).midFldGt measurable_real_toNNReal
  have h₂:IsBddWt p ({μ | γ μ ≠ 0}.indicator Real.toNNReal) :=
    IsBddWt.idA.indicatorA (hγ.1 (measurableSet_singleton 0).compl)
  simp only [e γ hγ]
  rw [e _ h₁, e _ h₂, OnePtMeasRealToNNRealThry.eval14 B' N s hγ, OnePtMeasRealToNNRealThry.eval3, completionGt.fldEqAdd B' hst fun u hu _ μ hμ => (r μ hμ).2.1 u hu]
  congr 1
  · exact OnePtMeasRealToNNRealThry.monoIcoEq B' (completionGt.base.add (completionGt.completionE s)) h₁ (valNeZero5 s) fun μ hμ => (r μ hμ).2.2
  · exact OnePtMeasRealToNNRealThry.monoIcoEq B' (completionGt.base.add (completionGt.completionE t)) h₂ (valNeZero5 t) fun μ hμ => by
      rw [Pi.add_apply, (r μ hμ).1, (r μ hμ).2.1 t hst.symm, add_zero]
end WtModel
/-- 化简证使幂与积分相等 -/
theorem powEqInt2 (N:Finset (OnePoint (ZMod p))): ∃ Q:ℝ → ℝ≥0 → ℝ, (∀ μ, Q μ 0 = 0) ∧
    (∀ γ, IsBddWt p γ → ∀ m:Measure ℝ, IsFiniteMeasure m → m (Set.Ico 1 (p:ℝ))ᶜ = 0 →
      Integrable (fun μ => Q μ (γ μ)) m) ∧
    ∀ (M:FMS.{0} (PFC p)) (B:WtModel p M) (d d':FpSpace p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ γ, IsBddWt p γ → ∀ s, radius (fibZMod p N (fun v => B.F γ (oneMod9 p d d' v)) s)^2 = ∫ μ, Q μ (γ μ) ∂B.m := by
  refine ⟨fun μ τ => OnePtMeasRealToNNRealThry.oneMod23 (OnePtMeasRealToNNRealThry.hom (OnePtMeasRealToNNRealThry.algMap N) (fun _ => τ) μ)
    fun t => OnePtMeasRealToNNRealThry.hom (OnePtMeasRealToNNRealThry.completionE N OnePoint.infty t) (fun _ => τ) μ, fun μ => ?_,
    fun γ hγ m _ hm => (OnePtMeasRealToNNRealThry.completionGt N _ hγ).intgGt4 hm, fun M B d d' hd γ hγ s => ?_⟩
  · simp [OnePtMeasRealToNNRealThry.oneMod23, (OnePtMeasRealToNNRealThry.card22 N).valEqZero83, (OnePtMeasRealToNNRealThry.cardCompletion N _ _).valEqZero83]
  · obtain ⟨B', hm, -, e⟩ := OnePtMeasRealToNNRealThry.iciBd B hd
    simp only [e γ hγ]
    rw [OnePtMeasRealToNNRealThry.forallCardEq N s OnePoint.infty, OnePtMeasRealToNNRealThry.eval14 B' N _ hγ, OnePtMeasRealToNNRealThry.eval3, (OnePtMeasRealToNNRealThry.completionGt N _ hγ).fldEqInt, hm]
    rfl
/-- 分类证x对和的封闭性 -/
private theorem WinOK.toNNRealId {η l:ℝ} (h:WinOK p η l) {μ:ℝ} (hμ:μ ∈ Set.Ico (1:ℝ) p) {x real135 g₂:ℝ≥0}
    (hx:x = OnePtMeasRealToNNRealThry.hom (OnePtMeasRealToNNRealThry.algMap (oneMod5 p)) (fun _ => l.toNNReal) μ)
    (h₆:real135 = OnePtMeasRealToNNRealThry.hom (OnePtMeasRealToNNRealThry.completionE (oneMod5 p) (6:ZMod p) (6:ZMod p)) (fun _ => l.toNNReal) μ)
    (h₂:g₂ = OnePtMeasRealToNNRealThry.hom (OnePtMeasRealToNNRealThry.completionE (oneMod5 p) (6:ZMod p) (2:ZMod p)) (fun _ => l.toNNReal) μ) :
    x+g₂ ≤ eval4 η l ∧ x+real135-eval4 η l = windowTent η l μ ∧ (x+real135+(x+g₂):ℝ) = 3*l := by
  have hl:0 < l := by linarith [h.two_le_l]
  have pos:0 < μ := zero_lt_one.trans_le hμ.1
  set ω:ℝ≥0 := l.toNNReal/μ.toNNReal
  have hω:μ*ω = l := by rw [OnePtMeasRealToNNRealThry.toNNRealId6 pos.le, Real.coe_toNNReal l hl.le]; field_simp
  have hθ:(eval4 η l:ℝ) = 3*l-hiEnd η l := by
    rw [eval4, Real.coe_toNNReal _ (by nlinarith [h.eta_lt]), hiEnd]; ring
  have hIcoMem:(eval4 η l:ℝ) = 2*lo η l := by rw [hθ, hiEnd, lo]; ring
  have ex:(x:ℝ) = (3*l-μ*oneMod10 (oneMod5 p) ω)/2 := by
    rw [hx, OnePtMeasRealToNNRealThry.toNNRealId3 pos.le, OnePtMeasRealToNNRealThry.card12, OnePtMeasRealToNNRealThry.card4 h.seven_le]
    change μ*(((3:ℕ)*ω-oneMod10 (oneMod5 p) ω)/2) = _
    push_cast
    linarith
  have eg:(real135+g₂:ℝ) = μ*oneMod10 (oneMod5 p) ω := by
    rw [h₆, h₂, OnePtMeasRealToNNRealThry.toNNRealId3 pos.le, OnePtMeasRealToNNRealThry.toNNRealId3 pos.le, ← mul_add, ← NNReal.coe_add, (OnePtMeasRealToNNRealThry.completionIdEqZero h.seven_le ω).1]
  have hlo := h.mulBd2
  have hhi := h.lamBd5
  have nn:0 ≤ μ*oneMod10 (oneMod5 p) ω := by positivity
  rw [← NNReal.coe_le_coe, ← NNReal.coe_inj, windowTent, Real.coe_toNNReal', NNReal.coe_sub_def, NNReal.coe_add,
    NNReal.coe_add]
  refine and_assoc.1 ⟨?_, by linarith⟩
  by_cases subA:2 < 3*(ω:ℝ) ∧ 3*(ω:ℝ) < 4
  · have w := OnePtMeasRealToNNRealThry.logPos h.seven_le subA.1 subA.2 (6:ZMod p)
    have e₂:(g₂:ℝ) = 0 := by
      simp [h₂, OnePtMeasRealToNNRealThry.hom, ω, (OnePtMeasRealToNNRealThry.completionEqZero2 _ _ _ fun _ => w.2).2 _ (OnePtMeasRealToNNRealThry.zModNe h.seven_le).symm]
    have gp:μ*oneMod10 (oneMod5 p) ω = min (3*l-2*μ) (4*μ-3*l) := by
      rw [w.1, mul_min_of_nonneg _ _ pos.le, ← hω]
      congr 1 <;> ring
    refine ⟨by linarith, congrArg (max · 0) ?_⟩
    rcases le_total (3*l-2*μ) (4*μ-3*l) with c | c
    · rw [min_eq_left c] at gp
      rw [min_eq_left (by linarith)]
      linarith
    · rw [min_eq_right c] at gp
      rw [min_eq_right (by linarith)]
      linarith
  · have w := OnePtMeasRealToNNRealThry.mulBd43 h.seven_le (ω := ω) (by nlinarith [hμ.2, h.two_le_l, ω.coe_nonneg])
      (by nlinarith [hμ.1, h.lp, ω.coe_nonneg]) subA
    have gp:5*(μ*oneMod10 (oneMod5 p) ω) ≤ 3*l := by nlinarith
    refine ⟨by linarith [real135.coe_nonneg], ?_⟩
    rw [max_eq_right (by linarith [g₂.coe_nonneg]), max_eq_right]
    rcases not_and_or.1 subA with c | c
    · exact (min_le_left _ _).trans (by nlinarith [not_lt.1 c])
    · exact (min_le_right _ _).trans (by nlinarith [not_lt.1 c])
/-- 选取pr36满足IsBddWt -/
theorem icoEqIndicator {η l:ℝ} (h:WinOK p η l): ∃ pr36 pr37:ℝ → ℝ≥0, IsBddWt p pr36 ∧ IsBddWt p pr37 ∧
    (∀ μ ∈ Set.Ico (1:ℝ) p, pr37 μ ≤ eval4 η l ∧ pr36 μ-eval4 η l = windowTent η l μ ∧ (pr36 μ+pr37 μ:ℝ) = 3*l) ∧
    ∀ (M:FMS.{0} (PFC p)) (B:WtModel p M) (d d':FpSpace p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ S:Set ℝ, MeasurableSet S →
        fibZMod p (oneMod5 p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (oneMod9 p d d' v)) (6:ZMod p) =
          (APF.RMA.box (B.F (S.indicator pr36) (oneMod9 p d d' (6:ZMod p))) (B.F (S.indicator pr37) (oneMod9 p d d' (2:ZMod p)))) := by
  have hc:IsBddWt p fun _ => l.toNNReal := .const _
  have completionGt := OnePtMeasRealToNNRealThry.completionGt (oneMod5 p) (6:ZMod p) hc
  have hp := completionGt.base.add (completionGt.completionE (6:ZMod p))
  have hm := completionGt.base.add (completionGt.completionE (2:ZMod p))
  refine ⟨_, _, hp, hm, fun μ hμ => h.toNNRealId hμ rfl rfl rfl, fun M B d d' hd S hS => ?_⟩
  obtain ⟨B', -, -, e⟩ := OnePtMeasRealToNNRealThry.iciBd B hd
  simp only [e _ (hc.indicatorA hS)]
  rw [e _ (hp.indicatorA hS), e _ (hm.indicatorA hS), OnePtMeasRealToNNRealThry.eval14 B' _ _ (hc.indicatorA hS), OnePtMeasRealToNNRealThry.eval3,
    (OnePtMeasRealToNNRealThry.completionGt _ _ (hc.indicatorA hS)).fldEqAdd B' (OnePtMeasRealToNNRealThry.zModNe h.seven_le)
      fun u h₆ h₂ μ _ => by simp [OnePtMeasRealToNNRealThry.hom, (OnePtMeasRealToNNRealThry.completionIdEqZero h.seven_le _).2 u h₆ h₂]]
  simp only [(OnePtMeasRealToNNRealThry.card22 _).indicatorE6, (OnePtMeasRealToNNRealThry.cardCompletion _ _ _).indicatorE6, ← Set.indicator_add']
end APF.ResGeo
end
end

/- P.M08575 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.OneIco
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {M:FMS.{0} (PFC p)}
section PlaceSumIdentityCondition
variable (C:Finset (OnePoint (ZMod p))) {z z':OnePoint (ZMod p) → M.F} (s:OnePoint (ZMod p))
/-- 将invFun值化为v -/
private theorem invFun2 (v:OnePoint (ZMod p)):Function.invFun (ptEmb (K := PFC p) p) (ptEmb p v) = v :=
  Function.leftInverse_invFun (ptEmb p).injective v
/-- 改写证z换成z'不改变fibZMod -/
theorem memInvFunEq (h: ∀ v ∈ C, z v = z' v):fibZMod p C z s = fibZMod p C z' s :=
  rangeOnePtEq p _ _ _ _ fun v hvAux => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hvAux
    rw [invFun2, h w hw]
/-- 逐项相加控制距离 -/
theorem distBd33:dist (fibZMod p C z s) (fibZMod p C z' s) ≤ ∑ v ∈ C, dist (z v) (z' v) := by
  refine (distBd8 p _ _ _ _).trans_eq ?_
  simp only [Finset.sum_map, invFun2]
/-- 用cPair控制和式 -/
theorem sumBd10 (u:M.F): ∑ v ∈ C, cPair (z v) u ≤ cPair (fibZMod p C z s) u := by
  refine (matBd6 p _ _ _ u).trans_eq' ?_
  simp only [Finset.sum_map, invFun2]
/-- 构造L2F.stepCan所需见证 -/
private theorem invFunA {n n':M.F} (hn:(APF.RMA.box n n') = 0) (hk: ∀ v ∈ C, RMA.BindD n n' (z v)) :
    ∀ v ∈ C.map (ptEmb p), L2F.stepCan n n' (z (Function.invFun (ptEmb (K := PFC p) p) v)) := fun v hvAux => by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hvAux
  rw [invFun2]
  exact (L2F.IsOpp.sEqStep hn _).2 (hk w hw)
/-- 验证fibZMod满足RMA.BindD -/
theorem invCard {n n':M.F} (hn:(APF.RMA.box n n') = 0) (hk: ∀ v ∈ C, RMA.BindD n n' (z v)) :
    RMA.BindD n n' (fibZMod p C z s) :=
  (L2F.IsOpp.sEqStep hn _).1 (oneLab p _ _ _ hn (invFunA C hn hk))
/-- 改写证fibZMod与box换序 -/
theorem card36 {n n':M.F} (hn:(APF.RMA.box n n') = 0) (hk: ∀ v ∈ C, RMA.BindD n n' (z v)) (c:ℝ≥0) :
    fibZMod p C (fun v => (APF.RMA.box (z v) (c • n))) s = (APF.RMA.box (fibZMod p C z s) (((C.card:ℝ≥0)*c) • n)) := by
  refine (sum6 p _ _ _ hn (invFunA C hn hk) fun _ => c).trans ?_
  rw [Finset.sum_const, Finset.card_map, nsmul_eq_mul]
  rfl
end PlaceSumIdentityCondition
/-- 要求KeepKeep含keep等字段 -/
structure KeepKeep (n₀ n₀' n₁ n₁':M.F):Prop where
  hValueEqZero_7:(APF.RMA.box n₀ n₀') = 0
  hValueEqZero_2:(APF.RMA.box n₁ n₁') = 0
  keep:RMA.BindD n₀ n₀' n₁
/-- 验证素幂滤过的RMA.BindD -/
def KeepH (n₀ n₀' n₁ n₁' x:M.F):Prop := RMA.BindD n₀ n₀' x ∧ RMA.BindD n₁ n₁' x
namespace KeepKeep
variable {n₀ n₀' n₁ n₁' x y:M.F} (T:KeepKeep n₀ n₀' n₁ n₁')
include T
/-- 构造KeepH所需见证 -/
theorem boxOnePt (hx:KeepH n₀ n₀' n₁ n₁' x) (hy:KeepH n₀ n₀' n₁ n₁' y):KeepH n₀ n₀' n₁ n₁' (APF.RMA.box x y) :=
  ⟨.box T.hValueEqZero_7 hx.1 hy.1, .box T.hValueEqZero_2 hx.2 hy.2⟩
/-- 构造KeepH所需见证 -/
theorem boxKeep {C:Finset (OnePoint (ZMod p))} {z:OnePoint (ZMod p) → M.F}
    (hz: ∀ v ∈ C, KeepH n₀ n₀' n₁ n₁' (z v)) (s):KeepH n₀ n₀' n₁ n₁' (fibZMod p C z s) :=
  ⟨invCard C s T.hValueEqZero_7 fun v hvAux => (hz v hvAux).1, invCard C s T.hValueEqZero_2 fun v hvAux => (hz v hvAux).2⟩
/-- 验证APF.RMA.box满足RMA.BindD -/
private theorem boxKeep2 (hx:RMA.BindD n₀ n₀' x) (c:ℝ≥0):RMA.BindD n₀ n₀' (APF.RMA.box x (c • n₁)) :=
  .box T.hValueEqZero_7 hx (T.keep.smul c)
/-- 改写证核对shift的box变换 -/
theorem shift (hx:RMA.BindD n₀ n₀' x) (c:ℝ≥0):(APF.RMA.box x (c • (APF.RMA.box n₀ n₁))) = (APF.RMA.box (APF.RMA.box x (c • n₁)) (c • n₀)) := by
  rw [boxE, boxMidEqL (c • n₀), BindD.elimA (valEqZero12 T.hValueEqZero_7 c) (hx.stepH c) ((T.keep.smul c).stepH c)]
/-- 把box嵌套改为右结合 -/
theorem elimA (hx:KeepH n₀ n₀' n₁ n₁' x) (hy:KeepH n₀ n₀' n₁ n₁' y) (c:ℝ≥0) :
    (APF.RMA.box (APF.RMA.box x y) (c • (APF.RMA.box n₀ n₁))) = (APF.RMA.box x (APF.RMA.box y (c • (APF.RMA.box n₀ n₁)))) := by
  rw [T.shift (T.boxOnePt hx hy).1, T.shift hy.1, BindD.elimA (valEqZero12 T.hValueEqZero_2 c) (hx.2.stepH c) (hy.2.stepH c),
    BindD.elimA (valEqZero12 T.hValueEqZero_7 c) (hx.1.stepH c) ((T.boxKeep2 hy.1 c).stepH c)]
/-- 将dist值化为dist x y -/
theorem distBd (hx:KeepH n₀ n₀' n₁ n₁' x) (hy:KeepH n₀ n₀' n₁ n₁' y) (c:ℝ≥0) :
    dist (APF.RMA.box x (c • (APF.RMA.box n₀ n₁))) (APF.RMA.box y (c • (APF.RMA.box n₀ n₁))) = dist x y := by
  rw [T.shift hx.1, T.shift hy.1,
    BindD.distBd (valEqZero12 T.hValueEqZero_7 c) ((T.boxKeep2 hx.1 c).stepH c) ((T.boxKeep2 hy.1 c).stepH c),
    BindD.distBd (valEqZero12 T.hValueEqZero_2 c) (hx.2.stepH c) (hy.2.stepH c)]
/-- 把box嵌套改为左结合 -/
theorem shiftElimEq (hx:KeepH n₀ n₀' n₁ n₁' x) (hy:KeepH n₀ n₀' n₁ n₁' y) (c:ℝ≥0) :
    (APF.RMA.box (APF.RMA.box (c • n₀) x) (APF.RMA.box (c • n₁) y)) = (APF.RMA.box (APF.RMA.box x y) (c • (APF.RMA.box n₀ n₁))) := by
  rw [T.shift (T.boxOnePt hx hy).1, BindD.elimA (valEqZero12 T.hValueEqZero_2 c) (hx.2.stepH c) (hy.2.stepH c),
    boxMidEqL x (APF.RMA.box y (c • n₁)),
    BindD.elimA (valEqZero12 T.hValueEqZero_7 c) ((T.boxKeep2 hy.1 c).stepH c) (hx.1.stepH c), boxMidEqL (c • n₀) x,
    boxMidEqL (c • n₁) y, boxMidEqL]
/-- 改写证配对将box分解为和 -/
theorem topMemEq (hx:RMA.BindD n₀ n₀' x):cPair x (APF.RMA.box n₀ n₁) = cPair x n₀+cPair x n₁ := by
  rw [boxMidEqL, BindD.matBd T.hValueEqZero_7 T.keep hx, add_comm]
/-- 改写证fibZMod与box换序 -/
theorem card31 {C:Finset (OnePoint (ZMod p))} {z:OnePoint (ZMod p) → M.F}
    (hz: ∀ v ∈ C, KeepH n₀ n₀' n₁ n₁' (z v)) (c:ℝ≥0) (s) :
    fibZMod p C (fun v => (APF.RMA.box (z v) (c • (APF.RMA.box n₀ n₁)))) s = (APF.RMA.box (fibZMod p C z s) (((C.card:ℝ≥0)*c) • (APF.RMA.box n₀ n₁))) := by
  rw [memInvFunEq C s fun v hvAux => T.shift (hz v hvAux).1 c, card36 C s T.hValueEqZero_7 fun v hvAux => T.boxKeep2 (hz v hvAux).1 c,
    card36 C s T.hValueEqZero_2 fun v hvAux => (hz v hvAux).2, T.shift (T.boxKeep hz s).1]
end KeepKeep
/-- 改写得cPair (fibZMod p C z s) n=0 -/
theorem valEqZero115 {n n':M.F} (hn:(APF.RMA.box n n') = 0) {C:Finset (OnePoint (ZMod p))}
    {z:OnePoint (ZMod p) → M.F} (h: ∀ v ∈ C, cPair (z v) n = 0 ∧ cPair (z v) n' = 0) (s):cPair (fibZMod p C z s) n = 0 := by
  have a := sumBd10 (z := z) C s n
  have b := sumBd10 (z := z) C s n'
  rw [Finset.sum_eq_zero fun v hvAux => (h v hvAux).1] at a
  rw [Finset.sum_eq_zero fun v hvAux => (h v hvAux).2] at b
  linarith [matNonpos2 hn (fibZMod p C z s)]
omit [Fact (Nat.Prime p)] in
/-- 素幂滤过中有IsBddWt p 0 -/
theorem constMes:IsBddWt p 0 := IsBddWt.const 0
omit [Fact (Nat.Prime p)] in
/-- 证明γ μ*γ' μ:ℝ可积 -/
theorem intgGtReal {m:Measure ℝ} [IsFiniteMeasure m] (hm:m (Set.Ico 1 (p:ℝ))ᶜ = 0) {γ γ':ℝ → ℝ≥0}
    (h:IsBddWt p γ) (h':IsBddWt p γ'):Integrable (fun μ => (γ μ*γ' μ:ℝ)) m := by
  obtain ⟨measGt, c, hc⟩ := h.mul h'
  refine Integrable.of_bound (C := c) (measurable_coe_nnreal_real.comp measGt).aestronglyMeasurable ?_
  filter_upwards [show Set.Ico 1 (p:ℝ) ∈ ae m from hm] with μ hμ
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hc ⟨μ, hμ, rfl⟩
section WtModel
variable (B:WtModel p M) {d d':FpSpace p} {a b a' b':ℝ → ℝ≥0}
/-- 化简得B.F 0 d=0 -/
theorem valEqZero25 (hd:d ≠ 0):B.F 0 d = 0 := by
  simpa using B.smulEq constMes 0 hd
/-- 以积分表示距离平方 -/
theorem dist42 (ha:IsBddWt p a) (ha':IsBddWt p a') (hd:d ≠ 0) :
    dist (B.F a d) (B.F a' d)^2 = ∫ μ, ((a μ:ℝ)-a' μ)^2 ∂B.m := by
  have i := fun {a b} (ha:IsBddWt p a) (hb:IsBddWt p b) => intgGtReal B.icoEqZero ha hb
  rw [intIoi, ← matEqPow, ← matEqPow, B.matEqInt ha ha hd, B.matEqInt ha' ha' hd, B.matEqInt ha ha' hd,
    ← integral_add (i ha ha) (i ha' ha'), ← integral_const_mul]
  exact (integral_sub ((i ha ha).add (i ha' ha')) ((i ha ha').const_mul 2)).symm.trans
    (integral_congr_ae (.of_forall fun μ => by simp only [Pi.add_apply]; ring))
/-- 验证条件集满足BoxSum -/
private theorem constSmulEq (hd:d ≠ 0):BoxSum {x | ∃ a, IsBddWt p a ∧ B.F a d = x} where
  zero := ⟨0, constMes, valEqZero25 B hd⟩
  smul := by rintro c _ ⟨a, ha, rfl⟩; exact ⟨_, ha.smul c, B.smulEq ha c hd⟩
  box := by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact ⟨_, ha.add hb, B.add13 ha hb hd⟩
/-- 按定义，把幂化为和 -/
theorem dist33 (hd:LinearIndependent (ZMod p) ![d, d']) (ha:IsBddWt p a) (hb:IsBddWt p b)
    (ha':IsBddWt p a') (hb':IsBddWt p b'):dist (APF.RMA.box (B.F a d) (B.F b d')) (APF.RMA.box (B.F a' d) (B.F b' d'))^2 =
      dist (B.F a d) (B.F a' d)^2+dist (B.F b d') (B.F b' d')^2 :=
  (dist39 (constSmulEq B (hd.ne_zero 0)) (constSmulEq B (hd.ne_zero 1))
    (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact B.matEqZero7 ha hb hd)
    ⟨a, ha, rfl⟩ ⟨a', ha', rfl⟩ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩).1
end WtModel
end APF.ResGeo.OneIco
end
end

/- P.M83176 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.OneIco
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {M:FMS.{0} (PFC p)} {η l:ℝ}
/-- 推出winInd η l μ=1 -/
theorem indicatorEqOne {μ:ℝ} (hμ:μ ∈ window η l):winInd η l μ = 1 := Set.indicator_of_mem hμ _
/-- 推出winInd η l μ=0 -/
theorem indicatorEqZero {μ:ℝ} (hμ:μ ∉ window η l):winInd η l μ = 0 := Set.indicator_of_notMem hμ _
omit [Fact p.Prime] in
/-- 线性组合得0<lo η l -/
theorem valPos9 (h:WinOK p η l):0 < lo η l := mul_pos (by linarith [h.two_le_l]) (by linarith [h.eta_lt])
omit [Fact p.Prime] in
/-- 线性组合，将hiEnd化为积 -/
theorem exp21 (h:WinOK p η l):hiEnd η l = lo η l*Real.exp (winMass η) := by
  have:0 < 1-η/4 := by linarith [h.eta_lt]
  rw [winMass, Real.exp_log (div_pos (by linarith [h.eta_pos]) this), hiEnd, lo, mul_assoc, mul_div_cancel₀ _ this.ne']
section Dist
variable (B:WtModel p M) (hm:B.m = logMes p) (h:WinOK p η l) {d:FpSpace p} (hd:d ≠ 0) {a a':ℝ → ℝ≥0}
  (ha:IsBddWt p a) (ha':IsBddWt p a')
/-- μ属于Set.Ico -/
private theorem evalAdj2: ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1:ℝ) p := B.icoEqZero
/-- 分类证winInd可积 -/
private theorem intgGtIndicator (n:ℕ):Integrable (fun μ => μ^n*(winInd η l μ:ℝ)) B.m := by
  refine Integrable.of_bound (C := p^n) (Measurable.aestronglyMeasurable
    ((measurable_id.pow_const n).mul (measurable_coe_nnreal_real.comp (indicatorBase2 (p := p) η l).1))) ?_
  filter_upwards [evalAdj2 B] with μ hμ
  have h0:0 ≤ μ := zero_le_one.trans hμ.1
  by_cases hw:μ ∈ window η l
  · simpa [indicatorEqOne hw, abs_of_nonneg h0] using pow_le_pow_left₀ h0 hμ.2.le n
  · simp [indicatorEqZero hw]
include hm h hd ha ha'
/-- 环化简，把幂化为和 -/
theorem distEqPow2 (A b:ℝ) (e: ∀ μ ∈ Set.Ico (1:ℝ) p, (a μ:ℝ)-a' μ = (A+b*μ)*winInd η l μ) :
    dist (B.F a d) (B.F a' d)^2 =
      A^2*winMass η+2*A*b*(hiEnd η l-lo η l)+b^2*((hiEnd η l^2-lo η l^2)/2) := by
  obtain ⟨i₀, i₁, i₂⟩ := h.indicatorBase
  have n₀:Integrable (fun μ => (winInd η l μ:ℝ)) B.m := by simpa using intgGtIndicator (η := η) (l := l) B 0
  have n₁:Integrable (fun μ => μ*(winInd η l μ:ℝ)) B.m := by simpa using intgGtIndicator (η := η) (l := l) B 1
  rw [dist42 B ha ha' hd, ← i₀, ← i₁, ← i₂, ← hm, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (n₀.const_mul _) (n₁.const_mul _)]
  refine Eq.trans (integral_congr_ae ?_)
    (integral_add ((n₀.const_mul _).add (n₁.const_mul _)) ((intgGtIndicator B 2).const_mul _))
  filter_upwards [evalAdj2 B] with μ hμ
  rw [e μ hμ]
  by_cases hw:μ ∈ window η l
  · rw [indicatorEqOne hw, NNReal.coe_one]
    ring
  · simp [indicatorEqZero hw]
omit ha' in
/-- 把幂化为和 -/
theorem pow35 (A b:ℝ) (e: ∀ μ ∈ Set.Ico (1:ℝ) p, (a μ:ℝ) = (A+b*μ)*winInd η l μ) :
    radius (B.F a d)^2 = A^2*winMass η+2*A*b*(hiEnd η l-lo η l)+b^2*((hiEnd η l^2-lo η l^2)/2) := by
  rw [radius, ← valEqZero25 B hd]
  exact distEqPow2 B hm h hd ha constMes A b fun μ hμ => by simpa using e μ hμ
/-- 以平方根项估计距离 -/
theorem distLeReal {c:ℝ} (hc:0 ≤ c) (e: ∀ μ ∈ Set.Ico (1:ℝ) p, |(a μ:ℝ)-a' μ| ≤ c*winInd η l μ) :
    dist (B.F a d) (B.F a' d) ≤ c * √(winMass η) := by
  have n₀:Integrable (fun μ => (winInd η l μ:ℝ)) B.m := by simpa using intgGtIndicator (η := η) (l := l) B 0
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist42 B ha ha' hd, ← h.indicatorBase.1, ← hm, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun μ => sq_nonneg _) (n₀.const_mul _) ?_
  filter_upwards [evalAdj2 B] with μ hμ
  refine (sq_le_sq.2 ((e μ hμ).trans (le_abs_self _))).trans_eq ?_
  by_cases hw:μ ∈ window η l
  · simp [indicatorEqOne hw]
  · simp [indicatorEqZero hw]
end Dist
/-- 取expEqPow2为k*γ μ-μ.toNNReal -/
def expEqPow2 (k:ℕ) (γ:ℝ → ℝ≥0):ℝ → ℝ≥0 := fun μ => k*γ μ-μ.toNNReal
/-- 取素幂滤过中的条件集 -/
def exDifferentiableExp (γ:ℝ → ℝ≥0):ℝ → ℝ≥0 := {μ | γ μ ≠ 0}.indicator Real.toNNReal
variable {γ:ℝ → ℝ≥0} {k:ℕ} {μ:ℝ}
omit [Fact (Nat.Prime p)] in
/-- 推出IsBddWt p (expEqPow2 k γ) -/
theorem smulMeasRealToNNReal (hγ:IsBddWt p γ) (k:ℕ):IsBddWt p (expEqPow2 k γ) := (hγ.smul k).midFldGt measurable_real_toNNReal
omit [Fact (Nat.Prime p)] in
/-- 素幂滤过中传递IsBddWt条件 -/
theorem indicatorSingleton (hγ:IsBddWt p γ):IsBddWt p (exDifferentiableExp γ) :=
  IsBddWt.idA.indicatorA (hγ.1 (measurableSet_singleton 0).compl)
/-- 化简验证expEqPow2 -/
theorem toNNRealToNNRealLeIffLeCoeEq (h:γ μ = 0):expEqPow2 k γ μ = 0 ∧ exDifferentiableExp γ μ = 0 := by simp [expEqPow2, exDifferentiableExp, h]
/-- 由expEqPow2推得mul124 -/
theorem mul124 (h0:0 < μ) (h:2*μ ≤ k*(γ μ:ℝ)) :
    (expEqPow2 k γ μ:ℝ) = k*γ μ-μ ∧ (exDifferentiableExp γ μ:ℝ) = μ := by
  have ne:γ μ ≠ 0 := fun e => by rw [e] at h; simp at h; linarith
  have le:μ.toNNReal ≤ k*γ μ := Real.toNNReal_le_iff_le_coe.2 (by push_cast; linarith)
  rw [expEqPow2, NNReal.coe_sub le, exDifferentiableExp, Set.indicator_of_mem (show μ ∈ {μ | γ μ ≠ 0} from ne),
    Real.coe_toNNReal _ h0.le]
  exact ⟨by push_cast; rfl, rfl⟩
end APF.ResGeo.OneIco
end
end

/- P.M19633 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.RenamingSubset
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {M:FMS.{0} (PFC p)} {C:Finset (OnePoint (ZMod p))}
  {z z':OnePoint (ZMod p) → M.F} {s:OnePoint (ZMod p)}
/-- 将invFun值化为v -/
private theorem invEqU (v:OnePoint (ZMod p)):Function.invFun (ptEmb (K := PFC p) p) (ptEmb p v) = v :=
  Function.leftInverse_invFun (ptEmb p).injective v
/-- 推出P (Function.invFun (ptEmb p) v) -/
private theorem sfInvFunMem2 {P:OnePoint (ZMod p) → Prop} (h: ∀ v ∈ C, P v) :
    ∀ v ∈ C.map (ptEmb (K := PFC p) p), P (Function.invFun (ptEmb p) v) := fun v hvAux => by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hvAux
  rw [invEqU]
  exact h w hw
/-- z换成z'不改变fibZMod -/
theorem memInvFunEq (h: ∀ v ∈ C, z v = z' v):fibZMod p C z s = fibZMod p C z' s :=
  rangeOnePtEq p _ _ _ _ (sfInvFunMem2 h)
/-- 用cPair控制和式 -/
theorem sumBd10 (u:M.F): ∑ v ∈ C, cPair u (z v) ≤ cPair u (fibZMod p C z s) := by
  have := matBd6 p (C.map (ptEmb p)) (fun v => z (Function.invFun (ptEmb p) v)) (ptEmb p s) u
  simp only [Finset.sum_map, invEqU, matE _ u] at this
  exact this
open Classical in
/-- 分类传递RMA.BindD条件 -/
theorem card13 {n n':M.F} (hn:(APF.RMA.box n n') = 0) (hk: ∀ v ∈ C, RMA.BindD n n' (z v)) :
    RMA.BindD n n' (fibZMod p C z s) ∧
      ∀ a ∈ C, fibZMod p C (fun v => if v = a then (APF.RMA.box (z v) n) else z v) s = (APF.RMA.box (fibZMod p C z s) n) := by
  have comapBdL := sfInvFunMem2 fun v hvAux => (L2F.IsOpp.sEqStep hn _).2 (hk v hvAux)
  refine ⟨(L2F.IsOpp.sEqStep hn _).1 (oneLab p _ _ _ hn comapBdL), fun a ha => ?_⟩
  have := sum6 p _ _ (ptEmb p s) hn comapBdL fun v => if Function.invFun (ptEmb p) v = a then 1 else 0
  simp only [Finset.sum_map, invEqU, Finset.sum_ite_eq', ha, ite_true, one_smul] at this
  refine Eq.trans (rangeOnePtEq p _ _ _ _ fun v _ => ?_) this
  split_ifs <;> simp [*]
/-- 对D归纳证fibZMod与box换序 -/
theorem card18 {P:Set M.F} (hP:BoxSum P) {x:OnePoint (ZMod p) → M.F}
    {φ:OnePoint (ZMod p) → M.F → ℝ} (hz: ∀ v ∈ C, z v ∈ P) (hx: ∀ v, CharZero2 P (x v) (φ v)) {y:M.F}
    (hy:CharZero2 P y fun u => ∑ v ∈ C, φ v u):fibZMod p C (fun v => (APF.RMA.box (z v) (x v))) s = (APF.RMA.box (fibZMod p C z s) y) := by
  classical
  have part: ∀ D ⊆ C, ∃ y, CharZero2 P y (fun u => ∑ v ∈ D, φ v u) ∧
      fibZMod p C (fun v => if v ∈ D then (APF.RMA.box (z v) (x v)) else z v) s = (APF.RMA.box (fibZMod p C z s) y) := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact fun _ => ⟨0, CharZero2.aevalIff hP, by simp⟩
    | insert a D ha ih =>
      intro hD
      obtain ⟨y, hy, e⟩ := ih ((Finset.subset_insert a D).trans hD)
      obtain ⟨n', topA, par⟩ := (hx a).lamEqRk
      have mem: ∀ v ∈ C, (if v ∈ D then (APF.RMA.box (z v) (x v)) else z v) ∈ P := fun v hvAux => by
        split_ifs
        exacts [hP.box _ (hz v hvAux) _ (hx v).mem, hz v hvAux]
      refine ⟨(APF.RMA.box y (x a)), (hy.box hP (hx a)).congr fun u _ => by rw [Finset.sum_insert ha, add_comm], ?_⟩
      rw [← RMA.BindD.elimA topA (card13 topA fun v hvAux => par _ (hz v hvAux)).1 (par y hy.mem), ← e,
        ← (card13 topA fun v hvAux => par _ (mem v hvAux)).2 a (hD (Finset.mem_insert_self a D))]
      refine memInvFunEq fun v _ => ?_
      by_cases hvAux:v = a
      · simp [hvAux, ha]
      · simp [hvAux]
  obtain ⟨y', hy', e⟩ := part C subset_rfl
  rw [hy.isomorphicA hy' fun _ _ => rfl, ← e]
  exact memInvFunEq fun v hvAux => (ite_eq_left hvAux).symm
end APF.ResGeo.RenamingSubset
end
end

/- P.M92652 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.ProbabilityMono
open FMS SMS
variable {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ}
/-- 逐项，把求和化为有限和 -/
theorem evalIdEqSum {B:Type} [Fintype B] [DecidableEq B] (T:Finset B) (f:B → ℝ) :
    ∑ β, (eval3 T β:ℝ)*f β = ∑ β ∈ T, f β := by
  rw [← Finset.sum_subset (Finset.subset_univ T) fun β _ h => by simp [eval3, h]]
  exact Finset.sum_congr rfl fun β h => by simp [eval3, h]
/-- 验证条件集满足MeasurableSet -/
theorem msSetBd2 {B:Type} [Fintype B] (s t:B → ℝ≥0) (c:ℝ) :
    MeasurableSet {ω:srA B | c ≤ degNeEval s t ω} := measurableSet_le measurable_const (ms4 s t)
end APF.PPM.WittGeo.ProbabilityMono
end
end
