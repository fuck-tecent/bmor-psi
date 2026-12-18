import Conjectures.Goldbach.AlreadFieldsDiscriminant.RandomIntegerVariables
import Conjectures.Goldbach.AlreadFieldsDiscriminant.BoundedFiltrationIntegrals
import Conjectures.Goldbach.AlreadFieldsDiscriminant.PrimeWeightedDegrees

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

/- P.M28661 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
section Cone
variable {X : Type} [MetricSpace X] [RMA X] [CAT0 X]
/-- 用归纳法证明succBoxMem恒等式。 -/
private theorem succAddEq3 (u : ℕ → X) (N : ℕ) : succBoxMem u N = RMA.succBoxMem u N := by
  induction N with
  | zero => rfl
  | succ n ih => rw [succBoxMem, RMA.succBoxMem, ih]
/-- 改写后证明和式恒等式。 -/
private theorem add487 (u : ℕ → X) (n : ℕ) : spanList u (n + 1) = distUnder u n := by
  rw [spanList, succAddEq3, add52, Nat.cast_succ]
/-- 改写后证明距离的上界。 -/
theorem distBound_113 (u u' : ℕ → X) (N : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ i < N, dist (u i) (u' i) ≤ δ) :
    dist (spanList u N) (spanList u' N) ≤ δ := by
  cases N with
  | zero => simpa [spanList, succBoxMem] using h0
  | succ n =>
    rw [add487, add487]
    exact distLeR3 n fun i hi => h i (Nat.lt_succ_of_le hi)
end Cone
section G
variable {X : Type} [MulAction MixRen X] {Γ Δ Θ : Type}
variable [MetricSpace X] [RMA X] [CAT0 X]
variable [IsIsometricSMul MixRen X] [SMulCommClass MixRen ℝ≥0 X]
/-- 由projE推出RenamingDisjoint。 -/
theorem projEqRenamingZEq {I : Finset MAI} {Z : MSS → Γ} (hZImpl : DependsOn Z (I : Set MAI)) (u : X) :
    RenamingDisjoint I (stabProj Z u) := (projE (smMatCl Z).1 (smMatCl Z).2 u).1.renamingZ hZImpl
end G
end APF.ResGeo
end
end

/- P.M68071 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K : Type} [Field K] {W : GsGeo K} {Γ Δ : Type}
/-- 整理多项式得距离恒等式。 -/
theorem distEqSub_2 {Z : MSS → Γ} {Z' : MSS → Δ} (h : Loc Z) (h' : DetBy Z' Z) :
    dist (entF W Z) (entF W Z') ^ 2 = H Z - H Z' := by
  rw [intIoi, radiusentropy h, radiusentropy (h.rootConjecture h'), coneDetermined h h']
  ring
end APF.ResGeo
end
end

/- P.M52114 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
section Exact
variable {L : Type*} [CRL L]
/-- 由多项式不等式推出幂的上界。 -/
private theorem powLeExp6 {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ) (h : 10 * √t * σ ≤ a) :
    (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hk : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one (show 0 ≤ t by linarith)]
  have sq : 100 * t * σ ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by linarith), show (10 : ℝ) ^ 2 = 100 by norm_num] at this
  have ratio : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    refine le_trans ?_ (Real.exp_neg_one_gt_d9.le.trans' (show (1 : ℝ) / 25 ≤ _ by norm_num))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg σ)]
  calc (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-1) ^ ⌈t⌉₊ := by gcongr
    _ = Real.exp (-⌈t⌉₊) := by rw [← Real.exp_nat_mul, mul_neg_one]
    _ ≤ Real.exp (-t) := Real.exp_le_exp.2 (neg_le_neg (Nat.le_ceil t))
/-- 由线性关系推出距离的上界。 -/
theorem distBd23 (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ {L : Type} [CRL L] (x : L2F L) (a : ℝ≥0), IntgFac x →
    (a : ℝ) ≤ s.lam ^ c → 10 * √s.t * radius x ≤ a → dist x (x.truncate a) ≤ s.tiA c := by
  filter_upwards [lamBd2, lamBd 1 (4 * c), antitoneBd] with s ⟨ht, hl, hJA⟩ hJcAux ⟨_, _, tiA, _⟩ L _ x a hx ha hσ
  have hAlgNeZero : 0 < s.lam := by linarith
  have hJ0Aux : 0 < s.J := by linarith
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | pos
  · have root : 0 < 10 * √s.t := by positivity
    have zero : x = 0 := iffEqZeroDist.1   (le_antisymm (nonpos_of_mul_nonpos_right hσ root) (valNN x))
    have range : StepH x (0 : ℝ≥0) := zero ▸ ⟨L2F.constEqTop2 (by simp), fun _ => L2F.constEqBot3⟩
    rw [range.lamE2, dist_self]
    exact (tiA c).le
  refine (pow_le_pow_iff_left₀ dist_nonneg (tiA c).le two_ne_zero).1 ?_
  calc dist x (x.truncate a) ^ 2 ≤ a ^ 2 * (2 * ⌈s.t⌉₊ * radius x ^ 2 / a ^ 2) ^ ⌈s.t⌉₊ :=
        hx.dist15 le_rfl pos (Nat.ceil_pos.2 (by linarith))
    _ ≤ (s.lam ^ c) ^ 2 * Real.exp (-s.t) := by
        gcongr
        exact powLeExp6 ht pos (valNN x) hσ
    _ = (s.lam ^ c) ^ 2 * s.J⁻¹ := by rw [Real.exp_neg, Sc.t, Real.exp_log hJ0Aux]
    _ ≤ (s.lam ^ c) ^ 2 * (s.lam ^ (4 * c))⁻¹ := by gcongr; simpa using hJcAux
    _ = s.tiA c ^ 2 := by rw [Sc.tiA, inv_pow]; field
end Exact
section Model
variable {K : Type} [Field K] {W : GsGeo K}
end Model
/-- 由lawReal推出IntgFac。 -/
theorem submSizeSubmCond {K : Type} [Field K] {W : GsGeo K} {Γ : Type} {Z : MSS → Γ} (h : Loc Z) : IntgFac (entF W Z) :=
  lawReal (setoidKer h)
/-- 由L2F.stepIteEq2推出u.truncate恒等式。 -/
theorem actStepCondEq {K : Type} [Field K] {W : GsGeo K} (g : MixRen) (a : ℝ≥0) (u : W.M.F) :
    g • u.truncate a = (g • u).truncate a := L2F.stepIteEq2 _ (W.rank_act g Unit) (W.act.hom g).appEqTop a u
/-- 改写后证明StepH。 -/
theorem StepH.stabProj {K : Type} [Field K] {W : GsGeo K} {Γ : Type} (Z : MSS → Γ) {u : W.M.F} {R : ℝ}
    (h : StepH u R) : StepH (stabProj Z u) R := by
  lift R to ℝ≥0 using h.szLePow W.mass
  have cc := (smMatCl (X := W.M.F) Z).1.projSmul (smMatCl Z).2
  have fix : StabFix Z ((ResGeo.stabProj Z u).truncate R) := fun g hg =>
    (actStepCondEq g R _).trans (congrArg _ (CAT0.projMem cc u g hg))
  have opTgt := (L2F.lipschitzGtLam R).dist_le_mul u (ResGeo.stabProj Z u)
  rw [h.lamE2, NNReal.coe_one, one_mul] at opTgt
  rw [ResGeo.stabProj, ← CAT0.pEqProj cc fix opTgt]
  exact stepH2 R _
end APF.ResGeo
end
end

/- P.M44795 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
variable {Γ Δ : Type}
/-- 由conj'推出所需的g存在。 -/
theorem mulEqFderiv [Fintype Γ] {E E' : MSS → Γ} (h : LocU E) (h' : LocU E') : ∃ g : MixRen, moveVar g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
/-- 逐点验证moveVar恒等式。 -/
theorem locEqZ {g : MixRen} {Z : MSS → Γ} {E : MSS → Δ} (h : DetBy E Z) (hg : moveVar g Z = Z) : moveVar g E = E :=
  funext fun ω => h _ _ (congrFun hg ω)
variable {K : Type} [Field K] {W : GsGeo K} [Fintype Γ] [AddCommGroup Γ] {δ : ℝ}
/-- 改写后证明DistSm。 -/
theorem sumA3 {x y : (MSS → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : MSS → Γ} (h : LocU (pairV E E'))
    (hd : dist ((APF.RMA.box (x (fun ω => E ω + E' ω)) (y E'))) ((APF.RMA.box (x E) (y E'))) ≤ δ) : DistSm δ x y := fun F F' hF => by
  obtain ⟨g, hg⟩ := mulEqFderiv h hF
  obtain rfl : moveVar g E = F := congrArg (Prod.fst ∘ ·) hg
  obtain rfl : moveVar g E' = F' := congrArg (Prod.snd ∘ ·) hg
  obtain ⟨hE, hEImpl, hi⟩ := indepIff.1 h
  have sum : LocU fun ω => E ω + E' ω := (hi.mvPDvdEval hE fun c => Equiv.addRight c).1
  rw [← dist_smul g, isoWithEq, isoWithEq, hx g _ sum, hx g _ hE, hy g _ hEImpl] at hd
  exact hd
/-- 改写后证明IndepDist。 -/
theorem hiHX [Fintype Δ] {x : (MSS → Γ) → W.M.F} {y : (MSS → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y)
    {f : Δ → Γ} {E : MSS → Γ} {X : MSS → Δ} (h : LocU (pairV E X))
    (hd : dist ((APF.RMA.box (x (fun ω => E ω + f (X ω))) (y X))) ((APF.RMA.box (x E) (y X))) ≤ δ) (X' : MSS → Δ) (hX' : LocU X') :
    IndepDist δ x X' f (y X') := fun F hF hi' => by
  obtain ⟨g, hg⟩ := mulEqFderiv h (indepIff.2 ⟨hF, hX', hi'⟩)
  obtain rfl : moveVar g E = F := congrArg (Prod.fst ∘ ·) hg
  obtain rfl : moveVar g X = X' := congrArg (Prod.snd ∘ ·) hg
  obtain ⟨hE, hX, hi⟩ := indepIff.1 h
  have sum : LocU fun ω => E ω + f (X ω) := (hi.mvPDvdEval hE fun c => Equiv.addRight (f c)).1
  rw [← dist_smul g, isoWithEq, isoWithEq, hx g _ sum, hx g _ hE, hy g _ hX] at hd
  exact hd
/-- 改写后证明距离的上界。 -/
theorem distBound_70 {g : MixRen} {Z : MSS → Δ} (h : DetBy Z (moveVar g Z)) (h' : DetBy (moveVar g Z) Z) (v : W.M.F) :
    dist (g • stabProj Z v) (stabProj Z v) ≤ dist (g • v) v := by
  rw [loc3, ← projMonoEq h h']
  simpa [stabProj] using (CAT0.lipschitzProj ((smMatCl Z).1.projSmul (smMatCl Z).2)).dist_le_mul (g • v) v
/-- 由projE推出StabFix。 -/
theorem smMat11 (Z : MSS → Δ) (v : W.M.F) : StabFix Z (stabProj Z v) := (projE (smMatCl Z).1 (smMatCl Z).2 v).1
/-- 由smMatCl推出StabFix。 -/
theorem smMat7 {Z : MSS → Δ} {x : W.M.F} (hx : StabFix Z x) (c : ℝ≥0) : StabFix Z (c • x) := (smMatCl Z).1.smul c x hx
end APF.ResGeo.InjNat
end
end

/- P.M84161 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {Γ Δ : Type}
namespace Box
variable {q q' : ℕ} (B : Box q q')
end Box
/-- 改写后证明所需的g存在。 -/
theorem locEqCoord (q l : ℕ) (I : Finset MAI) :
    ∃ (g : MixRen) (l' : ℕ), coordIdx q l' ∉ I ∧ moveVar g (coordVar q l) = coordVar q l' := by
  obtain ⟨g, I', hd, τ, hg, -, hI, -⟩ := exDisjoint {coordIdx q l} I
  refine ⟨g, τ (q - 2) l, fun h => Finset.disjoint_left.1 hd ?_ (Finset.mem_union_right _ h), ?_⟩
  · exact hI ▸ Finset.mem_image_of_mem (equivPerm4 τ) (Finset.mem_singleton_self (coordIdx q l))
  · rw [moveVar, hg]
    rfl
/-- 由定义得所需的E存在。 -/
theorem fEqCoeff {q m : ℕ} [NeZero q] [NeZero m] (hm : m ≤ q) {X : MSS → ZMod q} {Z : MSS → Δ} (hX : LocU X)
    (hi : Indep X Z) : ∃ (E : MSS → ZMod m) (Q : MSS → Fin (q / m)), LocU (pairV E Q) ∧ Indep (pairV E Q) Z ∧
      eventProb (fun ω => lieLeNorm X ω ≠ lieLeNorm E ω + m * (Q ω : ℕ)) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, hEi, hτ⟩ := AbsLeEqCard.expBd5 (m := m) rfl hX hi
  exact ⟨E, fun ω => (AbsLeEqCard.zMod_35 _).symm (K ω),
    hE.comp (uniqueSymmApply ((Equiv.refl _).prodCongr (AbsLeEqCard.zMod_35 _).symm)),
    AbsLeEqCard.indep3 hEi fun _ _ e => congrArg (Prod.map id (AbsLeEqCard.zMod_35 _).symm) e, hτ⟩
/-- 由线性关系推出幂的上界。 -/
private theorem oneBound_58 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, s.J ^ 20 ≤ s.algMap n C₀ ∧
    ∀ p : sm12 C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.algMap n C₀ := by
  filter_upwards [mulLePow2 n h, cBd 1] with s hs hJA
  have h1 : 1 ≤ 2 * s.J ^ C₀ := by linarith [one_le_pow₀ (n := C₀) hJA]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) hs.2.2, fun p => le_trans ?_ hs.2.2⟩
  push_cast
  gcongr
  exact (pow_le_pow_left₀ (by positivity) p.2.2 n).trans (pow_le_pow_right₀ h1 (by omega))
/-- 由线性关系推出幂的上界。 -/
private theorem aLePow2 {J a q : ℝ} (hJA : 2 ≤ J) (ha : 0 ≤ a) (h : a * J ^ 15 ≤ q) (hq : 0 < q) :
    a ≤ q ∧ 64 * (a / q) ≤ J⁻¹ ^ 5 := by
  have h10Aux : (64 : ℝ) ≤ J ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hJA 10)
  refine ⟨(le_mul_of_one_le_right ha (one_le_pow₀ (by linarith))).trans h, ?_⟩
  rw [inv_pow, ← mul_div_assoc, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
  calc 64 * a * J ^ 5 ≤ J ^ 10 * a * J ^ 5 := by gcongr
    _ = a * J ^ 15 := by ring
    _ ≤ q := h
/-- 由线性关系推出所需的E存在。 -/
private theorem zModLeFinrankBound (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ (q : ℕ) [NeZero q] (X : MSS → ZMod q)
    (c : ℤ), s.algMap n C₀ ≤ q → LocU X → ∀ p : sm12 C₀ s.J, ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), LocU E ∧
      eventProb (fun ω => E ω ≠ sm2 _ (fun ω => lieLeNorm X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [oneBound_58 n h, cBd 2] with s hs hJA q _ X c hq hX p
  have hq' : (s.algMap n C₀ : ℝ) ≤ q := by exact_mod_cast hq
  have dep131 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨hm, hτ⟩ := aLePow2 hJA (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (q := q)
    (le_trans (by gcongr) ((hs.2 p).trans hq')) (by exact_mod_cast NeZero.pos q)
  obtain ⟨E, hE, -, hEImpl⟩ := AbsLeEqCard.sgEqApp (Nat.cast_le.1 hm) hX (AbsLeEqCard.indepGt hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (uniqueSymmApply (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (AbsLeEqCard.smInlLe hEImpl fun ω e => by simp [sm2, lieLeNorm, e]).trans ?_⟩
  linarith [(by positivity : 0 ≤ (((p.1 : ℕ) ^ n : ℕ) : ℝ) / q)]
/-- 沿滤子验证MatPosBits。 -/
theorem arSubIff (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ (q : ℕ) [NeZero q] (X : MSS → ZMod q),
    s.algMap n C₀ ≤ q → LocU X → MatPosBits s n C₀ (lieLeNorm X) := by
  filter_upwards [zModLeFinrankBound n h, cBd 0] with s hs hJA q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (le_mul_of_one_le_left (by positivity) one_le_two)⟩
/-- 清分母后证明所需的E存在。 -/
theorem MatPosBits.hat : ∀ᶠ s : Sc in subIff2, ∀ {n C₀ : ℕ} {V : MSS → ℤ}, MatPosBits s n C₀ V → ∀ p : sm12 C₀ s.J,
    ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), FilterPrimesPrimes s E V := by
  filter_upwards [cBd 2] with s hJA n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  refine ⟨E, hE, hτ.trans ?_⟩
  calc 2 * s.J⁻¹ ^ 5 ≤ s.J * s.J⁻¹ ^ 5 := by gcongr
    _ = s.J⁻¹ ^ 4 := by field_simp
/-- 清分母后证明幂的上界。 -/
theorem nLeLam (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ τ N : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.tiA c := by
  filter_upwards [lamBd 3 (4 * c), cBd 1, cLeLam 1] with s hc hJA hl τ N h0 hτ hN
  have hJ0Aux : 0 < s.J := by linarith
  have hi : s.J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJA
  have h32 : s.J⁻¹ ^ 3 ≤ s.J⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hi (by norm_num)
  have hH : Real.binEntropy τ ≤ 2 * s.J⁻¹ :=
    (AbsLeEqCard.binLeMul h0 (hτ.trans (pow_le_one₀ (by positivity) hi))).trans
      (by gcongr; exact Real.sqrt_le_iff.2 ⟨by positivity, hτ.trans h32⟩)
  have hAlgebraMapMemEq : τ * N ≤ s.J⁻¹ :=
    calc τ * N ≤ τ * s.J := by gcongr
      _ ≤ s.J⁻¹ ^ 2 * s.J := by gcongr; exact hτ.trans h32
      _ = s.J⁻¹ := by field_simp
  have hsq : √(Real.binEntropy τ + τ * N) ≤ s.lam⁻¹ ^ (2 * c) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, le_trans (show _ ≤ 3 * s.J⁻¹ by linarith) ?_⟩
    rw [← pow_mul, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hJ0Aux (by positivity), one_mul,
      show 2 * c * 2 = 4 * c by ring]
    exact hc
  calc s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.lam ^ c * s.lam⁻¹ ^ (2 * c) := by gcongr
    _ = s.tiA c := by rw [Sc.tiA, two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity)]; simp
open Classical in
/-- 由整数约束推出MesUnif的等价刻画。 -/
private theorem locIff_2P1483 {J z : ℝ} {L : MSS → ℤ} : MesUnif J z L ↔ Loc L ∧ ∀ A : Set ℤ, |eventProb (fun ω => L ω ∈ A) -
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0| ≤ J⁻¹ ^ 5 := by
  have box : ∀ A : Set ℤ, (𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0) =
      (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) / (2 * ⌊Real.exp z⌋ + 1) := fun A => by
    have c : (Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊).card = 2 * ⌊Real.exp z⌋₊ + 1 := by
      rw [Int.card_Icc]; omega
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, c, ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    push_cast
    rfl
  have count : ∀ {I : Finset MAI}, DependsOn L (I : Set MAI) → ∀ A : Set ℤ,
      eventProb (fun ω => L ω ∈ A) = sz3 I fun ω => L ω ∈ A := fun hI A => smUnivEq fun _ _ e => by rw [hI e]
  simp only [box]
  exact ⟨fun ⟨I, hI, h⟩ => ⟨⟨I, dependsIffInr.2 hI⟩, fun A => count (dependsIffInr.2 hI) A ▸ h A⟩,
    fun ⟨⟨I, hI⟩, h⟩ => ⟨I, dependsIffInr.1 hI, fun A => count hI A ▸ h A⟩⟩
/-- 由整数约束推出指数的上界。 -/
private theorem sizeBound_4P1483 {z : ℝ} (hz : 0 ≤ z) : 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have : 1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using hz)
  omega
open Classical in
/-- 用外延性验证eventProb恒等式。 -/
private theorem iccIdentityP1483 {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (A : Set ℤ) : eventProb (fun ω => sm60 z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0 := by
  have hX := AbsLeEqCard.coord2 (sizeBound_4P1483 hz) l
  refine (AbsLeEqCard.indepGtCongrGt hX fun x => (x.val : ℤ) + -⌊Real.exp z⌋₊ ∈ A).trans
    ((AbsLeEqCard.zEqIco _ _ fun a => if a ∈ A then (1 : ℝ) else 0).trans (Finset.expect_congr ?_ fun _ _ => rfl))
  ext a
  rw [Finset.mem_Ico, Finset.mem_Icc]
  omega
/-- 由Loc.comp推出Loc。 -/
private theorem loc9 (z : ℝ) (l : ℕ) : Loc (sm60 z l) :=
  Loc.comp ⟨_, dependsCoord _ l⟩ fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) => (x.val : ℤ) - ⌊Real.exp z⌋₊
/-- 由线性关系推出MatPosBits。 -/
theorem MesUnif.mulEqCard (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ (z : ℝ) (L : MSS → ℤ),
    s.logSubIff n C₀ ≤ z → MesUnif s.J z L → MatPosBits s n C₀ L := by
  filter_upwards [zModLeFinrankBound n h, mulLePow2 n h, evalEqDep 1] with s hs hD ht z L hz hL
  have hz0Aux : 0 ≤ z := by linarith [hD.1]
  refine ⟨hL.detLog, fun p => ?_⟩
  have hq : s.algMap n C₀ ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have : s.algMap n C₀ ≤ ⌊Real.exp z⌋₊ :=
      Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  obtain ⟨E, hE, hτ⟩ := hs _ _ ⌊Real.exp z⌋₊ hq (AbsLeEqCard.coord2 (sizeBound_4P1483 hz0Aux) 0) p
  obtain ⟨I, hI, hI'⟩ := AbsLeEqCard.polyNeNum (loc9 z 0) hL.detLog
  obtain ⟨g, -, hg⟩ := renamingBd hI hI' (ε := s.J⁻¹ ^ 5) fun A => by
    rw [iccIdentityP1483 hz0Aux]
    exact (abs_sub_le_iff.1 ((locIff_2P1483.1 hL).2 A)).2
  replace hτ := (locE2 g (AbsLeEqCard.locGt hE.1 (loc9 z 0) fun e v => e ≠ (v : ZMod _))).trans_le hτ
  refine ⟨moveVar g E, hE.locA g, le_trans (AbsLeEqCard.addBd5 fun ω h₁ h₂ => ?_) ((add_le_add hτ hg).trans_eq (by ring))⟩
  rw [sm2, ← not_not.1 h₂]
  exact h₁
/-- 由线性关系推出该结论。 -/
theorem addNeLog (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ (z : ℝ) (l l' : ℕ), 30 * s.logSubIff n C₀ ≤ z →
    exp36 (z / 2 + s.logSubIff n C₀) l ≠ exp36 (z - Real.log (expSubIff z)) l' →
    let X := sm60 (z / 2 + s.logSubIff n C₀) l
    let Y := sm60 (z - Real.log (expSubIff z)) l'
    let L := fun ω => X ω + expSubIff z * Y ω
    MesUnif s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : MixRen,
      eventProb (fun ω => moveVar g (pairV X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : sm12 C₀ s.J, ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), LocU E ∧ Indep E L ∧
      eventProb (fun ω => E ω ≠ sm2 _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [oneBound_58 n h, cBd 2, lamBd2] with s hs hJA hpos z l l' hz ne X Y L
  set D : ℝ := (s.algMap n C₀ : ℝ)
  have dep131 : ∀ a : ℝ, a ≤ s.J ^ 5 → a * s.J ^ 15 ≤ D := fun a ha =>
    le_trans (by rw [show 20 = 5 + 15 from rfl, pow_add]; gcongr) hs.1
  have isCM4 : s.J ≤ s.J ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have hD : 2 ≤ D := (hJA.trans (le_self_pow₀ (by linarith) (by norm_num))).trans hs.1
  have hD0 : 0 < D := by linarith
  have eD : Real.exp (s.logSubIff n C₀) = D := Real.exp_log hD0
  have hΔ : 0 ≤ s.logSubIff n C₀ := Real.log_nonneg (by linarith)
  have hx : D ^ 2 ≤ Real.exp (z / 2) := by
    rw [← eD, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hQ : 0 < expSubIff z := Nat.floor_pos.2 (Real.one_le_exp (by linarith))
  have ez : Real.exp z = Real.exp (z / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨⟨hA, hB, hM₁, hM₂⟩, hk, e₁, e₂, e₃, e₄⟩ := AbsLeEqCard.addBd70 hD hx (A := ⌊Real.exp (z / 2 + s.logSubIff n C₀)⌋₊)
    (B := ⌊Real.exp (z - Real.log (expSubIff z))⌋₊) (Q := expSubIff z) (M := ⌊Real.exp z⌋₊) (by rw [Real.exp_add, eD]) rfl
    (by rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hQ), ez]) (by rw [ez]) rfl
  have : NeZero (expSubIff z) := ⟨hQ.ne'⟩
  have : NeZero ((2 * ⌊Real.exp (z / 2 + s.logSubIff n C₀)⌋₊ + 1) / expSubIff z) := ⟨fun e => by
    rw [e, Nat.cast_zero] at hk
    linarith⟩
  have hXY := indepIff.2 ⟨AbsLeEqCard.coord2 (l := l) (by omega), AbsLeEqCard.coord2 (l := l') (by omega),
    AbsLeEqCard.indepCoord ne⟩
  have small := (aLePow2 hJA zero_le_one (dep131 1 (by linarith)) hD0).2
  have e6 : 6 / D = 6 * (1 / D) := by ring
  have h0 : 0 ≤ 1 / D := by positivity
  refine ⟨locIff_2P1483.2 ⟨AbsLeEqCard.locGt (loc9 _ l) (loc9 _ l') fun a b => a + expSubIff z * b, fun A =>
    (AbsLeEqCard.iccLeAdd rfl hXY hM₁ hM₂ A).trans (by linarith)⟩, fun v hvAux => ?_, fun p => ?_⟩
  · obtain ⟨g, hg⟩ := AbsLeEqCard.locLeAdd hXY v
    refine ⟨g, hg.trans ?_⟩
    have hv' := (aLePow2 hJA (abs_nonneg (v : ℝ)) (dep131 _ (by linarith [hpos.2.2])) hD0).2
    calc _ ≤ |(v : ℝ)| * (2 / D) := by rw [mul_div_assoc]; gcongr
      _ = 2 * (|(v : ℝ)| / D) := by ring
      _ ≤ _ := by linarith [(by positivity : 0 ≤ |(v : ℝ)| / D)]
  ·
    have hm : (((p.1 : ℕ) ^ n : ℕ) : ℝ) * 4 * s.J ^ 15 ≤ D := by
      refine le_trans ?_ (hs.2 p)
      rw [mul_assoc, show 20 = 5 + 15 from rfl, pow_add]
      gcongr
      exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hJA 5)
    obtain ⟨hm₁, hm₂⟩ := aLePow2 hJA (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (le_trans (by linarith) hk) (by linarith)
    obtain ⟨E, hE, hi, hτ⟩ := AbsLeEqCard.zLeAdd rfl (Nat.cast_le.1 hm₁) hXY
    have hJ0Aux : 0 ≤ s.J⁻¹ ^ 5 := by positivity
    exact ⟨E, hE, hi, hτ.trans (by linarith)⟩
end APF.ResGeo
end
end

/- P.M72875 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA
variable {Γ Δ Θ : Type}
/-- 由propextSmEq推出eventProb恒等式。 -/
theorem neCommGt (Z Z' : MSS → Γ) : eventProb (fun ω => Z ω ≠ Z' ω) = eventProb fun ω => Z' ω ≠ Z ω := propextSmEq fun _ => ne_comm
end APF.ResGeo.ENNIsDns
end
end

/- P.M14974 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 ENNIsDns
variable {Γ Δ Θ Λ : Type}
namespace ShareSmul
variable {K : Type} [Field K] {W : GsGeo K}
section Order
variable [Fintype Γ]
/-- 改写后证明距离恒等式。 -/
theorem distEq_64 {x y : (MSS → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : MSS → Γ} (hE : LocU E) (hEImpl : LocU E') :
    dist (x E') (y E') = dist (x E) (y E) := by
  obtain ⟨g, rfl⟩ := algNumsEqConj hE hEImpl
  rw [← hx g E hE, ← hy g E hE, dist_smul]
variable [AddCommGroup Γ]
/-- 由hE推出IndepDist。 -/
theorem hEHi_2 {δ : ℝ} {x : (MSS → Γ) → W.M.F} (hx : Eqv x) {Z : MSS → Δ} {f : Δ → Γ} {y : W.M.F}
    (h : IndepDist δ x Z f y) (g : MixRen) : IndepDist δ x (moveVar g Z) f (g • y) := by
  intro E hE hi
  have hEImpl := hE.locA g⁻¹
  have hi' : Indep (moveVar g⁻¹ E) Z := zId8 g Z ▸ hi.locA g⁻¹
  have sum : g • x (fun ω => moveVar g⁻¹ E ω + f (Z ω)) = x fun ω => moveVar g (moveVar g⁻¹ E) ω + f (moveVar g Z ω) :=
    hx g _ (shift (f := f ∘ Z) hEImpl hi' fun _ _ e => congrArg f e).1
  have := h _ hEImpl hi'
  rwa [← dist_smul g, isoWithEq, isoWithEq, sum, hx g _ hEImpl, zId7] at this
variable [W.IsDense]
end Order
variable [W.IsDense]
end ShareSmul
end APF.ResGeo
end
end

/- P.M51599 -/
/- 对射影直线标号的幺幂平移取平均。 -/
section
open scoped BigOperators
namespace APF.ResGeo.ExpectConst
open Finset
variable {ι α : Type} [Fintype ι] [Nonempty ι] [Fintype α] [DecidableEq α]
/-- 改写后证明两项恒等式。 -/
theorem updateEqEq (g : ι → ℝ) (v : α) : (𝔼 σ : α → ι, g (σ v)) = 𝔼 i, g i := by
  rw [← update4 (fun σ => g (σ v)) v]
  simp
variable {K : Type} {ν : ι → K} {π : ℝ}
open Classical in
/-- 改写后证明大小关系。 -/
theorem posCardLe_2 (hν : UnivFilterH ν π) (c : K) : (𝔼 i, if ν i = c then (1 : ℝ) else 0) ≤ π := by
  have pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [Fintype.expect_eq_sum_div_card, sum_boole, div_le_iff₀ pos]
  exact hν c
/-- 由expect_nonneg推出该量非负。 -/
theorem cardBdNonneg (hν : UnivFilterH ν π) : 0 ≤ π := by
  classical
  exact (expect_nonneg fun i _ => by positivity).trans (posCardLe_2 hν (ν (Classical.arbitrary ι)))
open Classical in
/-- 改写后证明大小关系。 -/
theorem updateEqExpectLeLe (hν : UnivFilterH ν π) {v w : α} (h : w ≠ v) :
    (𝔼 σ : α → ι, if ν (σ v) = ν (σ w) then (1 : ℝ) else 0) ≤ π := by
  rw [← update4 _ v]
  refine expect_le univ_nonempty fun σ _ => ?_
  simpa [Function.update_of_ne h] using posCardLe_2 hν (ν (σ w))
open Classical in
/-- 由线性关系推出Fin的上界。 -/
theorem injectiveLePow (hν : UnivFilterH ν π) (k : ℕ) :
    (𝔼 σ : Fin k → ι, if Function.Injective (ν ∘ σ) then (0 : ℝ) else 1) ≤ k ^ 2 / 2 * π := by
  have point : ∀ σ : Fin k → ι, (if Function.Injective (ν ∘ σ) then (0 : ℝ) else 1) ≤
      (∑ p ∈ (univ : Finset (Fin k)).offDiag, if ν (σ p.1) = ν (σ p.2) then (1 : ℝ) else 0) / 2 := fun σ => by
    split_ifs with h
    · exact div_nonneg (sum_nonneg fun _ _ => by positivity) zero_le_two
    · obtain ⟨v, w, hvw, ne⟩ := Function.not_injective_iff.1 h
      have sub : ({(v, w), (w, v)} : Finset (Fin k × Fin k)) ⊆ univ.offDiag := by
        simp [insert_subset_iff, ne, ne.symm]
      have := sum_le_sum_of_subset_of_nonneg (f := fun p => if ν (σ p.1) = ν (σ p.2) then (1 : ℝ) else 0) sub
        fun _ _ _ => by positivity
      rw [sum_pair (by simp [ne]), ite_eq_left (by exact hvw), ite_eq_left (by exact hvw.symm)] at this
      linarith
  refine (expect_le_expect fun σ _ => point σ).trans ?_
  rw [← expect_div, expect_sum_comm]
  have mvPLeCard := sum_le_card_nsmul (univ : Finset (Fin k)).offDiag
    (fun p => 𝔼 σ : Fin k → ι, if ν (σ p.1) = ν (σ p.2) then (1 : ℝ) else 0) π
    fun p hp => updateEqExpectLeLe hν (mem_offDiag.1 hp).2.2.symm
  have card : (((univ : Finset (Fin k)).offDiag.card : ℕ) : ℝ) ≤ k ^ 2 := by
    rw [offDiag_card, card_fin, sq]
    exact_mod_cast Nat.sub_le _ _
  rw [nsmul_eq_mul] at mvPLeCard
  have := mul_le_mul_of_nonneg_right card (cardBdNonneg hν)
  linarith
end APF.ResGeo.ExpectConst
end

/- P.M40256 -/
/- 对射影直线标号的幺幂平移取平均。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.ExpectConst
open RMA Finset
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} {ι : Type} [Fintype ι]
variable (hM : M.mass = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F} {σ : Fin (2 * r) → ι}
/-- 取lab为subAux_72 ϑ r (z (σ v)) v。 -/
abbrev lab (ϑ : ℝ) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) (v : Fin (2 * r)) : M.Sub Unit :=
  subAux_72 ϑ r (z (σ v)) v
omit [Fintype ι] in
/-- 由dite_eq_left推出injectiveData恒等式。 -/
theorem injectiveDataEqLab (h : Function.Injective (ν ∘ σ)) (s : K) :
    injectiveData hM ν ϑ r z σ s = (ϑ • (expMemC hM h (ExpectConst.lab ϑ r z σ)).fiber (s, 1)).shift (-(r * ϑ)) := dite_eq_left h
omit [Fintype ι] in
/-- 由dite_eq_right推出injectiveData为零。 -/
theorem injectiveDataEqZero_2 (h : ¬ Function.Injective (ν ∘ σ)) (s : K) : injectiveData hM ν ϑ r z σ s = 0 := dite_eq_right h
omit [Fintype ι] in
/-- 由dite_eq_left推出injectiveData_2恒等式。 -/
theorem injectiveDataEqLab_2 (h : Function.Injective (ν ∘ σ)) : injectiveData_2 hM ν ϑ r z σ = ϑ ^ 2 * (expMemC hM h (ExpectConst.lab ϑ r z σ)).rHEqSupp :=
  dite_eq_left h
omit [Fintype ι] in
/-- 由dite_eq_right推出injectiveData_2为零。 -/
theorem injectiveDataEqZero (h : ¬ Function.Injective (ν ∘ σ)) : injectiveData_2 hM ν ϑ r z σ = 0 := dite_eq_right h
omit [Fintype ι] in
/-- 改写后证明cPair恒等式。 -/
theorem matrixEq_280 (h : Function.Injective (ν ∘ σ)) (s : K) (u : M.F) :
    cPair u (injectiveData hM ν ϑ r z σ s) = -(r * ϑ) * u.mom1 + ϑ * cPair u ((expMemC hM h (ExpectConst.lab ϑ r z σ)).fiber (s, 1)) := by
  rw [injectiveDataEqLab hM h, L2F.matE26, matE2, add_comm]
omit [Fintype ι] in
/-- 改写后证明injectiveData恒等式。 -/
theorem injectiveDataEqLab_3 (h : Function.Injective (ν ∘ σ)) (s : K) :
    (injectiveData hM ν ϑ r z σ s).mom1 = -(r * ϑ) + ϑ * ∑ v, val (ExpectConst.lab ϑ r z σ v) := by
  have : totalRank (M.Sub Unit) = 1 := hM
  rw [injectiveDataEqLab hM h, L2F.natAbsEqAdd, L2F.mul2, sumEq_76, this, mul_one, add_comm]
omit [Fintype ι] in
/-- 改写后证明幂恒等式。 -/
theorem injectiveDataEq_3 (h : Function.Injective (ν ∘ σ)) (s : K) : radius (injectiveData hM ν ϑ r z σ s) ^ 2 =
    -(r * ϑ) * (injectiveData hM ν ϑ r z σ s).mom1 +
      ϑ * (-(r * ϑ) * ∑ v, val (ExpectConst.lab ϑ r z σ v) + ϑ * radius ((expMemC hM h (ExpectConst.lab ϑ r z σ)).fiber (s, 1)) ^ 2) := by
  rw [← matEqPow, matrixEq_280 hM h, matE, matrixEq_280 hM h, sumEq_76, matEqPow]
omit [Fintype ι] in
/-- 分情形证明StepH。 -/
theorem stepCondInjectiveData_2 (σ : Fin (2 * r) → ι) (s : K) : StepH (injectiveData hM ν ϑ r z σ s) (r * ϑ) := by
  by_cases h : Function.Injective (ν ∘ σ)
  swap
  · rw [injectiveDataEqZero_2 hM h]
    exact negNonposTransLt (by positivity)
  rw [injectiveDataEqLab hM h]
  rcases eq_or_ne ϑ 0 with rfl | hValuePos_4
  · simpa [RMA.zero_smul'] using negNonposTransLt (L := M.Sub Unit) le_rfl
  have pos : (0 : ℝ) < ϑ := by positivity
  refine ⟨?_, fun a ha => ?_⟩
  · rw [L2F.natAbsEqStep, L2F.stepBd hValuePos_4, sub_self, zero_div, stepEqTop_7]
  · rw [L2F.natAbsEqStep, L2F.stepBd hValuePos_4, stepEqBot_6]
    rw [lt_div_iff₀ pos]
    push_cast
    linarith
omit [Fintype ι] in
/-- 由rBound_6推出radius的上界。 -/
theorem injectiveDataLeMul (σ : Fin (2 * r) → ι) (s : K) : radius (injectiveData hM ν ϑ r z σ s) ≤ r * ϑ :=
  rBound_6 hM (by positivity) (stepCondInjectiveData_2 hM σ s)
omit [Fintype ι] in
/-- 由线性关系推出幂的上界。 -/
theorem injectiveDataBound (h : Function.Injective (ν ∘ σ)) (s : K) :
    radius (injectiveData hM ν ϑ r z σ s) ^ 2 + injectiveData_2 hM ν ϑ r z σ ≤ -(r * ϑ) * (injectiveData hM ν ϑ r z σ s).mom1 +
      ϑ * ∑ v, cPair (L2F.ofLatEl (ExpectConst.lab ϑ r z σ v)) (injectiveData hM ν ϑ r z σ (ν (σ v))) := by
  have := mul_le_mul_of_nonneg_left (powLeMatrix_14 hM h (ExpectConst.lab ϑ r z σ) s) (sq_nonneg (ϑ : ℝ))
  simp only [injectiveDataEq_3 hM h, injectiveDataEqLab_2 hM h, matrixEq_280 hM h, L2F.matIdEq, sum_add_distrib, ← mul_sum]
  simp only [Function.comp] at this ⊢
  linarith
omit [Fintype ι] in
/-- 改写后证明距离的上界。 -/
theorem distLeMul_73 (v : Fin (2 * r)) (i : ι) (h : Function.Injective (ν ∘ σ))
    (h' : Function.Injective (ν ∘ Function.update σ v i)) (s : K) :
    dist (injectiveData hM ν ϑ r z (Function.update σ v i) s) (injectiveData hM ν ϑ r z σ s) ≤ 2 * ϑ := by
  rw [injectiveDataEqLab hM h, injectiveDataEqLab hM h', L2F.dist17, RMA.dist_smul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right (distBound_145 hM h' _ h _ v (fun w hw => ?_) s) ϑ.2
  simp [ExpectConst.lab, Function.update_of_ne hw]
open Classical in
/-- 按条件分段定义suppLeLog。 -/
def suppLeLog (ν : ι → K) {k : ℕ} (σ : Fin k → ι) : ℝ := if Function.Injective (ν ∘ σ) then 0 else 1
omit [Fintype ι] in
/-- 分情形证明差的上界。 -/
theorem matrixLeUpdate (v : Fin (2 * r)) (i : ι) (U : M.Sub Unit) (s : K) :
    cPair (L2F.ofLatEl U) (injectiveData hM ν ϑ r z (Function.update σ v i) s) - cPair (L2F.ofLatEl U) (injectiveData hM ν ϑ r z σ s) ≤
      2 * ϑ + r * ϑ * suppLeLog ν (Function.update σ v i) + r * ϑ * suppLeLog ν σ := by
  have hm : totalRank (M.Sub Unit) = 1 := hM
  have b₁ := (abs_le.1 ((mulLeOfLeOneLeftOneBoundLe hm U _).trans (injectiveDataLeMul hM (ν := ν) (ϑ := ϑ) (z := z) σ s))).1
  have b₂ := (abs_le.1 ((mulLeOfLeOneLeftOneBoundLe hm U _).trans
    (injectiveDataLeMul hM (ν := ν) (ϑ := ϑ) (z := z) (Function.update σ v i) s))).2
  have h₀ : (0 : ℝ) ≤ ϑ := ϑ.2
  have h₁ : (0 : ℝ) ≤ r * ϑ := by positivity
  by_cases h : Function.Injective (ν ∘ σ) <;> by_cases h' : Function.Injective (ν ∘ Function.update σ v i) <;>
    simp only [suppLeLog, h, h', ite_true, ite_false, mul_zero, mul_one, add_zero]
  · exact (matLeDist _ _ _).trans ((mul_le_of_le_one_left dist_nonneg (oneBd3 hm U)).trans
      (distLeMul_73 hM v i h h' s))
  · rw [injectiveDataEqZero_2 hM h', matEqZero]; linarith
  · rw [injectiveDataEqZero_2 hM h, matEqZero]; linarith
  · rw [injectiveDataEqZero_2 hM h, injectiveDataEqZero_2 hM h', matEqZero]; linarith
variable [Nonempty ι]
omit [Field K] [Infinite K] in
/-- 整理多项式得乘积的上界。 -/
theorem powBoundAux_139 (hν : UnivFilterH ν π) : (𝔼 σ : Fin (2 * r) → ι, suppLeLog ν σ) ≤ 2 * r ^ 2 * π := by
  refine (injectiveLePow hν (2 * r)).trans_eq ?_
  push_cast
  ring
/-- 由线性关系推出乘积的上界。 -/
theorem matrixLePow_7 (hν : UnivFilterH ν π) (v : Fin (2 * r)) :
    (𝔼 σ : Fin (2 * r) → ι, (cPair (L2F.ofLatEl (ExpectConst.lab ϑ r z σ v)) (injectiveData hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (injectiveData hM ν ϑ r z σ (ν i)))) ≤ 2 * ϑ + 4 * r ^ 3 * π * ϑ := by
  have step : (𝔼 σ : Fin (2 * r) → ι, 𝔼 i,
      (cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (injectiveData hM ν ϑ r z (Function.update σ v i) (ν i)) -
        cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (injectiveData hM ν ϑ r z σ (ν i)))) ≤
      𝔼 σ : Fin (2 * r) → ι, 𝔼 i, (2 * ϑ + r * ϑ * suppLeLog ν (Function.update σ v i) + r * ϑ * suppLeLog ν σ) :=
    expect_le_expect fun σ _ => expect_le_expect fun i _ => matrixLeUpdate hM v i _ _
  simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
    update4 (suppLeLog ν) v] at step
  rw [expect_sub_distrib, ← update4 _ v]
  simp only [ExpectConst.lab, Function.update_self]
  have := mul_le_mul_of_nonneg_left (powBoundAux_139 (r := r) hν) (show (0 : ℝ) ≤ r * ϑ by positivity)
  linarith
/-- 用幂运算定义intCoeff。 -/
def intCoeff (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  radius (injectiveData hM ν ϑ r z σ 0) ^ 2 - (𝔼 i, cPair (z i) (injectiveData hM ν ϑ r z σ (ν i))) + injectiveData_2 hM ν ϑ r z σ
omit [Nonempty ι] in
/-- 化简后证明intCoeff为零。 -/
theorem valueEqZero_227 (h : ¬ Function.Injective (ν ∘ σ)) : intCoeff hM ν ϑ r z σ = 0 := by
  simp [intCoeff, injectiveDataEqZero_2 hM h, injectiveDataEqZero hM h, matEqZero, valEqZero8]
/-- 分情形证明intCoeff的上界。 -/
theorem rangeLeAdd_3 (hValuePos_4 : 0 < ϑ) (hz : ∀ i, StepStep (z i) ϑ (r * ϑ)) (σ : Fin (2 * r) → ι) :
    intCoeff hM ν ϑ r z σ ≤ ϑ * ∑ v, (cPair (L2F.ofLatEl (ExpectConst.lab ϑ r z σ v)) (injectiveData hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (injectiveData hM ν ϑ r z σ (ν i))) := by
  by_cases h : Function.Injective (ν ∘ σ)
  swap
  · simp [valueEqZero_227 hM h, injectiveDataEqZero_2 hM h, matEqZero]
  have key := injectiveDataBound hM (ϑ := ϑ) (z := z) h 0
  have cellA : ∀ i, cPair (z i) (injectiveData hM ν ϑ r z σ (ν i)) = -(r * ϑ) * (injectiveData hM ν ϑ r z σ 0).mom1 +
      ϑ * ∑ v, cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (injectiveData hM ν ϑ r z σ (ν i)) := fun i => by
    rw [stepEq_18 hValuePos_4 (hz i), injectiveDataEqLab_3 hM h, injectiveDataEqLab_3 hM h]
    rfl
  simp only [intCoeff, cellA, expect_add_distrib, ← mul_expect, Fintype.expect_const, expect_sum_comm,
    sum_sub_distrib]
  linarith
/-- 整理多项式得乘积的上界。 -/
theorem powBoundAux_164 (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π) (hz : ∀ i, StepStep (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, intCoeff hM ν ϑ r z σ) ≤ 4 * r * ϑ ^ 2 + 8 * r ^ 4 * π * ϑ ^ 2 := by
  refine (expect_le_expect fun σ _ => rangeLeAdd_3 hM hValuePos_4 hz σ).trans ?_
  rw [← mul_expect, expect_sum_comm]
  have := sum_le_card_nsmul univ _ _ fun v _ => matrixLePow_7 hM (ϑ := ϑ) (r := r) (z := z) hν v
  refine (mul_le_mul_of_nonneg_left this ϑ.2).trans_eq ?_
  simp only [card_fin, nsmul_eq_mul, NNReal.val_eq_coe]
  push_cast
  ring
end APF.ResGeo.ExpectConst
end
end

/- P.M18710 -/
/- 对射影直线标号的幺幂平移取平均。 -/
section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ExpectConst
open RMA Finset
/-- 改写后证明积分的上界。 -/
theorem integralLeToReal {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    {g : ℝ → ℝ≥0∞} (hg : ∫⁻ t, g t ≠ ∞) (h : ∀ t, ENNReal.ofReal (f t) ≤ g t) :
    ∫ t in a..b, f t ≤ (∫⁻ t, g t).toReal := by
  rw [intervalIntegral.integral_of_le hab, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf.1]
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans
    (ENNReal.toReal_mono hg ((setLIntegral_le_lintegral _ _).trans (lintegral_mono h)))
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} {hM : M.mass = 1} (L : LatticeEvaluation M hM)
/-- 由L2F.msSndEq推出L.evalEq_14恒等式。 -/
theorem evalEqEq_27 (s : K) (ξ : L2F L.S) : (L.evalEq_14 s ξ).mom1 = ξ.mom1 := L2F.msSndEq _ _ _ ξ
/-- 逐点验证所需的H存在。 -/
theorem exliftA {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit) :
    ∃ H : L2F L.S, (∀ s, L.evalEq_14 s H = (expMemC hM hc U).fiber (s, 1)) ∧ L.stepSub_2 H ≤ ENNReal.ofReal (expMemC hM hc U).rHEqSupp ∧
      ∀ (ξ : L2F L.S) (R : ℝ), 0 ≤ R → StepH ξ R → L.stepSub_2 ξ ≠ ∞ →
        ∑ v, cPair (L2F.ofLatEl (U v)) (L.evalEq_14 (c v) ξ) - (L.stepSub_2 ξ).toReal ≤ cPair ξ H := by
  obtain ⟨H, htRank, torsionPoints, hdegAux⟩ := L.hn (dataAux_2 c hc U)
  have ev : ∀ s, L.evalEq_14 s H = (expMemC hM hc U).fiber (s, 1) := fun s => L2F.ext (funext (htRank s))
  refine ⟨H, ev, torsionPoints, fun ξ R hR hξ fin => ?_⟩
  have mean : H.mom1 = ∑ v, val (U v) := by rw [← evalEqEq_27 L 0, ev, sumEq_76]
  have node : ∀ v, cPair (L2F.ofLatEl (U v)) (L.evalEq_14 (c v) ξ) =
      -R * val (U v) + ∫ a in -R..R, cPair (L2F.ofLatEl ((L.evalEq_14 (c v) ξ).step a)) (L2F.ofLatEl (U v)) := fun v => by
    have := (L.stepCondIff (c v)).2 hξ
    rw [matE, L2F.mat60 hR this.1 this.2, L2F.matIdEq]
  have revA := fun v => L2F.intervalGtMat (L.evalEq_14 (c v) ξ) (L2F.ofLatEl (U v)) (-R) R
  have hIntegrableEqInt := L2F.intervalGtMat ξ H (-R) R
  have rangeInt : IntervalIntegrable (fun a => ∑ v, cPair (L2F.ofLatEl ((L.evalEq_14 (c v) ξ).step a)) (L2F.ofLatEl (U v)))
      volume (-R) R := (IntervalIntegrable.sum univ fun v _ => revA v).congr fun a _ => by simp
  have key := integralLeToReal (by linarith) (rangeInt.sub hIntegrableEqInt) fin fun a => by
    rcases eq_or_ne (L.dg (ξ.step a)) ∞ with h | h
    · rw [h]; exact le_top
    refine ENNReal.ofReal_le_of_le_toReal ?_
    have := hdegAux U c (fun _ => rfl) (fun _ => rfl) _ h
    simp only [L2F.mat29, inf_comm _ (U _)]
    exact sub_le_comm.1 this
  rw [intervalIntegral.integral_sub rangeInt hIntegrableEqInt, intervalIntegral.integral_finsetSum fun v _ => revA v] at key
  rw [L2F.mat60 hR hξ.1 hξ.2, mean]
  simp only [node, sum_add_distrib, ← mul_sum, LatticeEvaluation.stepSub_2]
  linarith
variable {L} {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F} {ξ : L2F L.S}
/-- 以求和定义matrixLab。 -/
def matrixLab (L : LatticeEvaluation M hM) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (ξ : L2F L.S) (σ : Fin (2 * r) → ι) : ℝ :=
  -(r * ϑ) * ξ.mom1 + ϑ * (∑ v, cPair (L2F.ofLatEl (ExpectConst.lab ϑ r z σ v)) (L.evalEq_14 (ν (σ v)) ξ) - (L.stepSub_2 ξ).toReal)
/-- 整理多项式得乘积恒等式。 -/
theorem matrixLabEq (hValuePos_4 : 0 < ϑ) (hz : ∀ i, StepStep (z i) ϑ (r * ϑ)) (ξ : L2F L.S) :
    (𝔼 σ : Fin (2 * r) → ι, matrixLab L ν ϑ r z ξ σ) = L.matrixEvalEq ν ϑ z ξ := by
  have coord : ∀ v, (𝔼 σ : Fin (2 * r) → ι, cPair (L2F.ofLatEl (ExpectConst.lab ϑ r z σ v)) (L.evalEq_14 (ν (σ v)) ξ)) =
      𝔼 i, cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (L.evalEq_14 (ν i) ξ) := fun v =>
    updateEqEq (fun i => cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (L.evalEq_14 (ν i) ξ)) v
  have cellA : ∀ i, cPair (z i) (L.evalEq_14 (ν i) ξ) =
      -(r * ϑ) * ξ.mom1 + ϑ * ∑ v, cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (L.evalEq_14 (ν i) ξ) := fun i => by
    rw [stepEq_18 hValuePos_4 (hz i), evalEqEq_27]
    rfl
  simp only [matrixLab, LatticeEvaluation.matrixEvalEq, cellA, expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
    expect_sum_comm, coord]
  ring
omit [Fintype ι] [Nonempty ι] in
/-- 由线性关系推出matrixLab的上界。 -/
theorem matrixLabLePow (hξ : StepH ξ (r * ϑ)) (σ : Fin (2 * r) → ι) : matrixLab L ν ϑ r z ξ σ ≤ 3 * (r * ϑ) ^ 2 := by
  have hm : totalRank (M.Sub Unit) = 1 := hM
  have h₀ : (0 : ℝ) ≤ r * ϑ := by positivity
  have radius := rBound_6 L.hOneEq_3 h₀ hξ
  have mean := (abs_le.1 ((rBd5 L.hOneEq_3 ξ).trans radius)).1
  have algMapIff := sum_le_card_nsmul univ (fun v => cPair (L2F.ofLatEl (ExpectConst.lab ϑ r z σ v)) (L.evalEq_14 (ν (σ v)) ξ)) (r * ϑ)
    fun v _ => (le_abs_self _).trans ((mulLeOfLeOneLeftOneBoundLe hm _ _).trans ((L.evalEqEq_11 _ ξ).trans_le radius))
  rw [card_fin, nsmul_eq_mul] at algMapIff
  push_cast at algMapIff
  have h₁ := mul_le_mul_of_nonneg_left ((sub_le_self _ (L.stepSub_2 ξ).toReal_nonneg).trans algMapIff) ϑ.coe_nonneg
  have h₂ := mul_le_mul_of_nonneg_left mean h₀
  rw [matrixLab]
  linarith
/-- 由多项式不等式推出StepH。 -/
theorem rangeCoeNonneg (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π) (hπ : 2 * r * π ≤ 1) (hz : ∀ i, StepH (z i) (r * ϑ))
    (hξ : L.StepSubSubalgebraEndCond ν ϑ z ξ) : StepH ξ (r * ϑ) := by
  obtain ⟨finIdx, h', range⟩ := L.exMatIsUnit hν (show (0 : ℝ) < ϑ from hValuePos_4) (R := r * ϑ) (by positivity)
    (by nlinarith [ϑ.coe_nonneg]) z hz
  have : dist ξ finIdx ≤ 0 := by simpa using hξ.evalBd h'
  rwa [dist_le_zero.1 this]
/-- 由线性关系推出所需的Ξ存在。 -/
theorem distLeMatrixLab (hξ : L.StepSubSubalgebraEndCond ν ϑ z ξ) (range : StepH ξ (r * ϑ)) {σ : Fin (2 * r) → ι}
    (h : Function.Injective (ν ∘ σ)) : ∃ Ξ : L2F L.S, (∀ s, L.evalEq_14 s Ξ = injectiveData hM ν ϑ r z σ s) ∧
      dist Ξ ξ ^ 2 ≤ intCoeff hM ν ϑ r z σ + radius ξ ^ 2 - matrixLab L ν ϑ r z ξ σ := by
  obtain ⟨H, htRank, torsionPoints, hdegAux⟩ := exliftA L h (ExpectConst.lab ϑ r z σ)
  have ev : ∀ s, L.evalEq_14 s ((ϑ • H).shift (-(r * ϑ))) = injectiveData hM ν ϑ r z σ s := fun s => by
    rw [L.evalEqEq_21, L.evalEqEq_8, htRank, injectiveDataEqLab hM h]
  refine ⟨_, ev, ?_⟩
  have top22 : L.stepSub_2 H ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top torsionPoints
  have hNatAbsEqMul : L.stepSub_2 ((ϑ • H).shift (-(r * ϑ))) = ϑ * L.stepSub_2 H := by rw [L.natAbsEq_16, L.mulEq_109]
  have up := hξ.finrankBound_22 (ζ := (ϑ • H).shift (-(r * ϑ))) (hNatAbsEqMul ▸ ENNReal.mul_ne_top ENNReal.coe_ne_top top22)
  have dg := mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (valNonneg59 _) torsionPoints) (sq_nonneg (ϑ : ℝ))
  have low := mul_le_mul_of_nonneg_left (hdegAux ξ _ (by positivity) range hξ.1) ϑ.coe_nonneg
  have prod : cPair ((ϑ • H).shift (-(r * ϑ))) ξ = ϑ * cPair ξ H + -(r * ϑ) * ξ.mom1 := by
    rw [L2F.mat33, mat4, matE]
  simp only [LatticeEvaluation.matrixEvalEq, ev, hNatAbsEqMul, ENNReal.toReal_mul, ENNReal.coe_toReal] at up
  simp only [Function.comp] at low
  rw [intIoi, intCoeff, ← ev 0, L.evalEqEq_11, injectiveDataEqLab_2 hM h, matrixLab]
  linarith
/-- 分情形证明所需的err存在。 -/
theorem distLeErr_2 (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π) (hπ : 2 * r * π ≤ 1) (hz : ∀ i, StepStep (z i) ϑ (r * ϑ))
    (hξ : L.StepSubSubalgebraEndCond ν ϑ z ξ) : ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 4 * r * ϑ ^ 2 + 14 * r ^ 4 * π * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (injectiveData hM ν ϑ r z σ s) (L.evalEq_14 s ξ) ^ 2 ≤ err σ := by
  have range := rangeCoeNonneg hValuePos_4 hν hπ (fun i => (hz i).2) hξ
  have opTgt : ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (injectiveData hM ν ϑ r z σ s) (L.evalEq_14 s ξ) ^ 2 ≤
      intCoeff hM ν ϑ r z σ + radius ξ ^ 2 - matrixLab L ν ϑ r z ξ σ := fun σ h s => by
    obtain ⟨Ξ, ev, powerSeriesCoeff_13⟩ := distLeMatrixLab hξ range h
    rw [← ev]
    exact (pow_le_pow_left₀ dist_nonneg (L.distBound_40 s Ξ ξ) 2).trans powerSeriesCoeff_13
  refine ⟨fun σ => intCoeff hM ν ϑ r z σ + radius ξ ^ 2 - matrixLab L ν ϑ r z ξ σ + 3 * (r * ϑ) ^ 2 * suppLeLog ν σ,
    fun σ => ?_, ?_, fun σ h s => ?_⟩
  · by_cases h : Function.Injective (ν ∘ σ)
    · simpa [suppLeLog, h] using (sq_nonneg _).trans (opTgt σ h 0)
    · have := matrixLabLePow (ν := ν) (z := z) range σ
      simp only [suppLeLog, h, ite_false, valueEqZero_227 hM h]
      linarith [sq_nonneg (radius ξ)]
  · simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const, matrixLabEq hValuePos_4 hz,
      hξ.powEq_53]
    have h₁ := powBoundAux_164 hM hValuePos_4 hν hz
    have h₂ := mul_le_mul_of_nonneg_left (powBoundAux_139 (r := r) hν) (show (0 : ℝ) ≤ 3 * (r * ϑ) ^ 2 by positivity)
    linarith
  · simpa [suppLeLog, h] using opTgt σ h s
end APF.ResGeo.ExpectConst
end
end

/- P.M50908 -/
/- 对射影直线标号的幺幂平移取平均。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA ExpectConst
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} {ι : Type} [Fintype ι]
variable [Nonempty ι] (hM : M.mass = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F}
omit [Nonempty ι] in
/-- 分情形证明injectiveData_2非负。 -/
theorem injectiveDataNonneg (σ) : 0 ≤ injectiveData_2 hM ν ϑ r z σ := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [injectiveDataEqLab_2 hM h]
    exact mul_nonneg (sq_nonneg _) (valNonneg59 _)
  · rw [injectiveDataEqZero hM h]
omit [Nonempty ι] in
/-- 由hM推出StepH。 -/
theorem stepCondInjectiveData (σ s) : StepH (injectiveData hM ν ϑ r z σ s) (r * ϑ) := stepCondInjectiveData_2 hM σ s
omit [Nonempty ι] in
/-- 分情形证明radius恒等式。 -/
theorem injectiveDataEq_2 (σ s s') : radius (injectiveData hM ν ϑ r z σ s) = radius (injectiveData hM ν ϑ r z σ s') := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [← sq_eq_sq₀ (valNN _) (valNN _)]
    simp only [injectiveDataEq_3 hM h, injectiveDataEqLab_3 hM h, powEq_118]
  · rw [injectiveDataEqZero_2 hM h, injectiveDataEqZero_2 hM h]
omit [Nonempty ι] in
/-- 改写后证明cPair的上界。 -/
theorem matrixBound_38 (hValuePos_4 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (z₀ u : M.F)
    (h₀ : StepStep z₀ ϑ (r * ϑ)) (hu : ∀ i a, cPair (L2F.ofLatEl ((z i).step a)) u = cPair (L2F.ofLatEl (z₀.step a)) u) (s : K) :
    cPair z₀ u ≤ cPair (injectiveData hM ν ϑ r z σ s) u := by
  have pos := BinFm.aId (dataAux_2 _ h (ExpectConst.lab ϑ r z σ)) _ (valNeZero4 s) u
  rw [stepEq_18 hValuePos_4 h₀, matE (injectiveData hM ν ϑ r z σ s), matrixEq_280 hM h, matE u]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ pos) ϑ.coe_nonneg) _
  exact Finset.sum_congr rfl fun v _ => (hu (σ v) _).symm
omit [Nonempty ι] in
/-- 改写后证明injectiveData恒等式。 -/
theorem injectiveDataEq (hValuePos_4 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (z₀ : M.F)
    (h₀ : StepStep z₀ ϑ (r * ϑ)) (hu : ∀ i a, val ((z i).step a) = val (z₀.step a)) (s : K) :
    (injectiveData hM ν ϑ r z σ s).mom1 = z₀.mom1 := by
  have hm : totalRank (M.Sub Unit) = 1 := hM
  have cellA := stepEq_18 hValuePos_4 h₀ (L2F.const 1)
  simp only [L2F.cardEqC, matE _ (L2F.const 1), L2F.matEqMul, L2F.matIdEq, hm, one_mul, mul_one] at cellA
  rw [injectiveDataEqLab_3 hM h, cellA]
  simp only [ExpectConst.lab, subAux_72, hu]
  rfl
/-- 由线性关系推出幂的上界。 -/
private theorem unifLeCard {c : ℝ} (hc : c ≤ 80) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    4 * r * (ϑ : ℝ) ^ 2 + c * r ^ 4 * π * ϑ ^ 2 ≤ 5 * r * ϑ ^ 2 := by
  have h₁ : c * r ^ 3 * π ≤ 1 := le_trans (by gcongr) hπ
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show (0 : ℝ) ≤ r * ϑ ^ 2 by positivity)
  linarith
/-- 借助单调性证明幂至多为一。 -/
private theorem finrankLeMult {m : ℕ} (hm₀ : m ≠ 0) (hm : m ≤ 3) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    80 * r ^ m * π ≤ 1 := by
  have : (r : ℝ) ^ m ≤ r ^ 3 := by
    rcases r.eq_zero_or_pos with rfl | hr
    · simp [hm₀]
    · exact pow_le_pow_right₀ (Nat.one_le_cast.2 hr) hm
  exact le_trans (by gcongr) hπ
/-- 由powBoundAux_164推出幂的上界。 -/
theorem injectiveDataLePow (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π) (hπ : 80 * r ^ 3 * π ≤ 1) (hz : ∀ i, StepStep (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, (radius (injectiveData hM ν ϑ r z σ 0) ^ 2 -
      (𝔼 i, cPair (z i) (injectiveData hM ν ϑ r z σ (ν i))) + injectiveData_2 hM ν ϑ r z σ)) ≤ 5 * r * ϑ ^ 2 :=
  (powBoundAux_164 hM hValuePos_4 hν hz).trans (unifLeCard (by norm_num) (cardBdNonneg hν) hπ)
/-- 由线性关系推出所需的err存在。 -/
theorem distLeErr (L : LatticeEvaluation M hM) (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    (hz : ∀ i, StepStep (z i) ϑ (r * ϑ)) {ξ : L2F L.S} (hξ : L.StepSubSubalgebraEndCond ν ϑ z ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (injectiveData hM ν ϑ r z σ s) (L.evalEq_14 s ξ) ^ 2 ≤ err σ := by
  have hπ₀ := cardBdNonneg hν
  have hπ₁ := finrankLeMult one_ne_zero (by norm_num) hπ₀ hπ
  have : 0 ≤ r * π := by positivity
  obtain ⟨err, h₀, h₁, h₂⟩ := distLeErr_2 hValuePos_4 hν (by linarith) hz hξ
  exact ⟨err, h₀, h₁.trans (unifLeCard (by norm_num) hπ₀ hπ), h₂⟩
section Compare
variable {N : FMS.{0} K} (hN : N.mass = 1) (φ : M.toSMS.Hom N.toSMS)
  (hφ : ∀ A : M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A)
omit [Infinite K] in
/-- 由L2F.dist30推出距离恒等式。 -/
private theorem distEq_71 (x y : M.F) : dist (FMS.mapF φ hφ x) (FMS.mapF φ hφ y) = dist x y :=
  L2F.dist30 _ _ _ (map_inf (φ.app Unit)) x y
omit [Fintype ι] [Nonempty ι] in
/-- 逐点验证injectiveData恒等式。 -/
private theorem injectiveDataEq_4 (hValuePos_4 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (s : K) :
    injectiveData hN ν ϑ r (fun i => FMS.mapF φ hφ (z i)) σ s = FMS.mapF φ hφ (injectiveData hM ν ϑ r z σ s) := by
  have hom := BinFm.appD φ hφ (dataAux_2 _ h (ExpectConst.lab ϑ r z σ))
    (dataAux_2 _ h (ExpectConst.lab ϑ r (fun i => FMS.mapF φ hφ (z i)) σ)) rfl (fun v => ?_) (s, 1)
  · rw [injectiveDataEqLab hN h, injectiveDataEqLab hM h, hom]
    refine L2F.ext (funext fun a => ?_)
    simp only [FMS.mapF, L2F.natAbsEqStep, L2F.stepBd hValuePos_4.ne', L2F.stepE2]
  · refine L2F.ext (funext fun a => ?_)
    change (L2F.ofLatEl (φ.app Unit (ExpectConst.lab ϑ r z σ v))).step a = φ.app Unit ((L2F.ofLatEl (ExpectConst.lab ϑ r z σ v)).step a)
    simp only [L2F.stepEqBot2]
    split_ifs
    exacts [(φ.app Unit).map_top'.symm, rfl, (φ.app Unit).map_bot'.symm]
omit [Field K] [Infinite K] in
/-- 分情形证明所需的σ存在。 -/
private theorem jLeRk (hν : UnivFilterH ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {f : (Fin (2 * r) → ι) → ℝ} {B : ℝ}
    (hB : 0 < B) (h₀ : ∀ σ, 0 ≤ f σ) (hf : (𝔼 σ, f σ) ≤ B) : ∃ σ, Function.Injective (ν ∘ σ) ∧ f σ ≤ 2 * B := by
  have hπ₂ := finrankLeMult two_ne_zero (by norm_num) (cardBdNonneg hν) hπ
  have mean : (𝔼 σ, (f σ + 4 * B * suppLeLog ν σ)) ≤ 2 * B := by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    have : (𝔼 σ : Fin (2 * r) → ι, suppLeLog ν σ) ≤ 1 / 4 := (powBoundAux_139 hν).trans (by linarith)
    nlinarith
  obtain ⟨σ, -, hσ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty mean
  by_cases h : Function.Injective (ν ∘ σ)
  · exact ⟨σ, h, by simpa [suppLeLog, h] using hσ⟩
  · simp only [suppLeLog, h, ite_false] at hσ
    linarith [h₀ σ]
/-- 由多项式不等式推出距离的上界。 -/
private theorem distLeMul_83 (L : LatticeEvaluation M hM) (L' : LatticeEvaluation N hN) (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π)
    (hπ : 80 * r ^ 3 * π ≤ 1) (hr : 0 < r) (hz : ∀ i, StepStep (z i) ϑ (r * ϑ))
    (hz' : ∀ i, StepStep (FMS.mapF φ hφ (z i)) ϑ (r * ϑ)) {ξ : L2F L.S} {finIdx : L2F L'.S} (hξ : L.StepSubSubalgebraEndCond ν ϑ z ξ)
    (hAevalIffEval : L'.StepSubSubalgebraEndCond ν ϑ (fun i => FMS.mapF φ hφ (z i)) finIdx) (s : K) :
    dist (FMS.mapF φ hφ (L.evalEq_14 s ξ)) (L'.evalEq_14 s finIdx) ≤ 7 * √r * ϑ := by
  obtain ⟨e, e₀, e₁, e₂⟩ := distLeErr hM L hValuePos_4 hν hπ hz hξ
  obtain ⟨e', realAux_104, e₁', e₂'⟩ := distLeErr hN L' hValuePos_4 hν hπ hz' hAevalIffEval
  obtain ⟨σ, h, hσ⟩ := jLeRk hν hπ (f := fun σ => e σ + e' σ) (B := 10 * r * ϑ ^ 2) (by positivity)
    (fun σ => add_nonneg (e₀ σ) (realAux_104 σ)) (by rw [Finset.expect_add_distrib]; linarith)
  have h₁ := e₂ σ h s
  have h₂ := e₂' σ h s
  rw [← distEq_71 φ hφ] at h₁
  rw [injectiveDataEq_4 hM hN φ hφ hValuePos_4 h] at h₂
  refine (dist_triangle_left _ _ (FMS.mapF φ hφ (injectiveData hM ν ϑ r z σ s))).trans ?_
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, mul_pow, Real.sq_sqrt r.cast_nonneg]
  have : (0 : ℝ) ≤ r * ϑ ^ 2 := by positivity
  nlinarith [sq_nonneg (dist (FMS.mapF φ hφ (injectiveData hM ν ϑ r z σ s)) (FMS.mapF φ hφ (L.evalEq_14 s ξ)) -
    dist (FMS.mapF φ hφ (injectiveData hM ν ϑ r z σ s)) (L'.evalEq_14 s finIdx))]
end Compare
omit hM in
/-- 由多项式不等式推出所需的ζ存在。 -/
private theorem inlBoundBound {hM : M.mass = 1} (L : LatticeEvaluation M hM) (hValuePos_4 : (0 : ℝ) < ϑ) (hν : UnivFilterH ν π)
    (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hr : R ≤ r * ϑ) (hz : ∀ i, StepH (z i) R) {ξ : L2F L.S}
    (hξ : L.StepSubSubalgebraEndCond ν ϑ z ξ) : ∃ ζ, L.StepSubSubalgebraEndCond ν ϑ (fun i => (z i).discretize ϑ 0 hValuePos_4) ζ ∧ dist ξ ζ ≤ ϑ := by
  have hm : totalRank (M.Sub Unit) = 1 := hM
  have hπ₀ := cardBdNonneg hν
  have hπ₁ := finrankLeMult one_ne_zero (by norm_num) hπ₀ hπ
  have : 0 ≤ r * π := by positivity
  obtain ⟨ζ, hζ, -⟩ := L.exMatIsUnit hν hValuePos_4 (R := r * ϑ) (by positivity) (by nlinarith) _
    fun i => (inlBound_4 hValuePos_4 (hz i) hr).2
  refine ⟨ζ, hζ, (hξ.evalBd hζ).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)⟩
  simpa [hm] using L2F.distLeMul (θ := 0) hValuePos_4 (z i)
/-- 由线性关系推出距离的上界。 -/
theorem appStepCond {N : FMS.{0} K} (hN : N.mass = 1) (φ : M.toSMS.Hom N.toSMS)
    (hφ : ∀ A : M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A) (L : LatticeEvaluation M hM) (L' : LatticeEvaluation N hN)
    (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hR : 0 ≤ R) (hr : R + ϑ ≤ r * ϑ)
    (hz : ∀ i, StepH (z i) R) {ξ : L2F L.S} {finIdx : L2F L'.S} (hξ : L.StepSubSubalgebraEndCond ν ϑ z ξ)
    (hAevalIffEval : L'.StepSubSubalgebraEndCond ν ϑ (fun i => FMS.mapF φ hφ (z i)) finIdx) (s : K) :
    dist (FMS.mapF φ hφ (L.evalEq_14 s ξ)) (L'.evalEq_14 s finIdx) ≤ 9 * √r * ϑ := by
  have pos : (0 : ℝ) < ϑ := hValuePos_4
  have hr₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith) pos
  have hr' : R ≤ r * ϑ := by linarith
  have hz' : ∀ i, StepH (FMS.mapF φ hφ (z i)) R := fun i =>
    ⟨(congrArg (φ.app Unit) (hz i).1).trans (map_top _), fun a ha =>
      (congrArg (φ.app Unit) ((hz i).2 a ha)).trans (map_bot _)⟩
  obtain ⟨ζ, hζ, d⟩ := inlBoundBound L pos hν hπ hr' hz hξ
  obtain ⟨ζ', hζ', d'⟩ := inlBoundBound L' pos hν hπ hr' hz' hAevalIffEval
  have cellA := distLeMul_83 hM hN φ hφ L L' hValuePos_4 hν hπ (by exact_mod_cast hr₁)
    (fun i => inlBound_4 pos (hz i) hr') (fun i => inlBound_4 pos (hz' i) hr') hζ hζ' s
  have h₁ := (distEq_71 φ hφ _ _).trans_le ((L.distBound_40 s ξ ζ).trans d)
  have h₂ := (L'.distBound_40 s finIdx ζ').trans d'
  have h₃ := dist_triangle4_right (FMS.mapF φ hφ (L.evalEq_14 s ξ)) (L'.evalEq_14 s finIdx) (FMS.mapF φ hφ (L.evalEq_14 s ζ)) (L'.evalEq_14 s ζ')
  have h₄ : (ϑ : ℝ) ≤ √r * ϑ := le_mul_of_one_le_left pos.le (Real.one_le_sqrt.2 hr₁)
  linarith
end APF.ResGeo
end
end

/- P.M40626 -/
/- 对射影直线标号的幺幂平移取平均。 -/
section
open scoped BigOperators
noncomputable section
namespace APF.ResGeo.MatIsSymmCases
open Finset ExpectConst
variable {ι K : Type} [Fintype ι] {ν : ι → K} {π : ℝ}
/-- 改写后证明UnivFilterH。 -/
theorem cardAux_37 [Nonempty ι] (h : Function.Injective ν) : UnivFilterH ν (1 / Fintype.card ι) := fun c => by
  classical
  have pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [one_div, inv_mul_cancel₀ pos.ne', Nat.cast_le_one]
  exact card_le_one.2 fun i hi j hj => h ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm)
open Classical in
/-- 按条件分段定义injectiveAux_38。 -/
def injectiveAux_38 [Zero K] (ν : ι → K) {k : ℕ} (σ : Fin k → ι) : ℝ :=
  if Function.Injective (ν ∘ σ) ∧ ∀ v, ν (σ v) ≠ 0 then 0 else 1
omit [Fintype ι] in
/-- 由injectiveAux_38推出injectiveAux_38非负。 -/
theorem injectiveNonneg [Zero K] {k : ℕ} (σ : Fin k → ι) : 0 ≤ injectiveAux_38 ν σ := by
  unfold injectiveAux_38
  split_ifs <;> norm_num
omit [Fintype ι] in
/-- 用反证法证明Function.Injective等条件同时成立。 -/
theorem injectiveNeZero_2 [Zero K] {k : ℕ} {σ : Fin k → ι} (h : injectiveAux_38 ν σ < 1) :
    Function.Injective (ν ∘ σ) ∧ ∀ v, ν (σ v) ≠ 0 := by
  by_contra hn
  simp only [injectiveAux_38, hn, ite_false, lt_self_iff_false] at h
/-- 分情形证明Fin的上界。 -/
theorem injectiveLePow_2 [Nonempty ι] [Zero K] (hν : UnivFilterH ν π) (k : ℕ) :
    (𝔼 σ : Fin k → ι, injectiveAux_38 ν σ) ≤ (k ^ 2 / 2 + k) * π := by
  classical
  have point : ∀ σ : Fin k → ι, injectiveAux_38 ν σ ≤ (if Function.Injective (ν ∘ σ) then (0 : ℝ) else 1) +
      ∑ v, if ν (σ v) = 0 then (1 : ℝ) else 0 := fun σ => by
    have h₀ : (0 : ℝ) ≤ ∑ v, if ν (σ v) = 0 then (1 : ℝ) else 0 := sum_nonneg fun _ _ => by positivity
    by_cases h : Function.Injective (ν ∘ σ)
    swap
    · simp only [injectiveAux_38, h, false_and, ite_false]
      linarith
    by_cases h' : ∀ v, ν (σ v) ≠ 0
    · simp [injectiveAux_38, h, h']
    obtain ⟨v, hvAux⟩ : ∃ v, ν (σ v) = 0 := by simpa using h'
    have := single_le_sum (f := fun v => if ν (σ v) = 0 then (1 : ℝ) else 0) (fun _ _ => by positivity) (mem_univ v)
    simpa only [injectiveAux_38, h, h', hvAux, and_false, ite_true, ite_false, zero_add] using this
  refine (expect_le_expect fun σ _ => point σ).trans ?_
  rw [expect_add_distrib, expect_sum_comm, add_mul]
  refine add_le_add (injectiveLePow hν k) ?_
  have := sum_le_card_nsmul univ _ π fun (v : Fin k) _ =>
    (updateEqEq (fun i => if ν i = 0 then (1 : ℝ) else 0) v).trans_le (posCardLe_2 hν 0)
  simpa only [card_fin, nsmul_eq_mul] using this
end APF.ResGeo.MatIsSymmCases
end
end

/- P.M22128 -/
/- 整理沿滤子最终成立的尺度不等式。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.L2Pt
open RMA
/-- 汇集t、lam等数据。 -/
structure toAffPt2 (s : Sc) : Prop where
  t : 100 ≤ s.t
  lam : 100 * s.t ^ 2 ≤ s.lam
  J : s.lam ≤ s.J
/-- 沿滤子验证toAffPt2。 -/
theorem subIff6 : ∀ᶠ s : Sc in subIff2, toAffPt2 s := by
  filter_upwards [evalEqDep 100, evalE9 100 2, lamBd2] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩
namespace toAffPt2
variable {s : Sc} (h : toAffPt2 s)
include h
/-- 由线性关系推出s.t为正。 -/
theorem valPos5 : 0 < s.t := by linarith [h.t]
/-- 由多项式不等式推出乘积的上界。 -/
theorem mulLePow10 : 100 * s.t ≤ s.t ^ 2 := by nlinarith [h.t]
/-- 由多项式不等式推出s.lam的上界。 -/
theorem facBd : 100 ≤ s.lam := by nlinarith [h.t, h.lam, h.mulLePow10]
/-- 由线性关系推出s.lam至少为一。 -/
theorem logBd2 : 1 ≤ s.lam := by linarith [h.facBd]
/-- 由线性关系推出s.lam为正。 -/
theorem lamStrictBd : 0 < s.lam := by linarith [h.facBd]
/-- 由pow_pos推出s.inverseLogPower为正。 -/
theorem valPos4 (a : ℕ) : 0 < s.inverseLogPower a := pow_pos (inv_pos.2 h.valPos5) a
/-- 由pow_pos推出s.tiA为正。 -/
theorem valPos21 (c : ℕ) : 0 < s.tiA c := pow_pos (inv_pos.2 h.lamStrictBd) c
/-- 由线性关系推出s.inverseLogPower的上界。 -/
theorem powLeLeOneInvPosLe {a b : ℕ} (hab : a ≤ b) : s.inverseLogPower b ≤ s.inverseLogPower a :=
  pow_le_pow_of_le_one (inv_pos.2 h.valPos5).le (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
/-- 由inv_pos.2推出s.tiA的上界。 -/
theorem powLeLeOneInvPosLe2 {a b : ℕ} (hab : a ≤ b) : s.tiA b ≤ s.tiA a :=
  pow_le_pow_of_le_one (inv_pos.2 h.lamStrictBd).le (inv_le_one_of_one_le₀ h.logBd2) hab
/-- 由Nat.zero_le推出s.tiA至多为一。 -/
theorem oneBd14 (c : ℕ) : s.tiA c ≤ 1 := h.powLeLeOneInvPosLe2 (Nat.zero_le c)
/-- 改写后证明乘积为一。 -/
theorem lamEqOne : s.lam * s.tiA 1 = 1 := by rw [Sc.tiA, pow_one, mul_inv_cancel₀ h.lamStrictBd.ne']
/-- 改写后证明幂恒等式。 -/
theorem pow20 (r a : ℕ) : s.t ^ r * s.inverseLogPower (a + r) = s.inverseLogPower a := by
  rw [Sc.inverseLogPower, Sc.inverseLogPower, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.valPos5.ne', one_pow, mul_one]
/-- 改写后证明乘积的上界。 -/
theorem addBd26 (a : ℕ) : 100 * s.inverseLogPower (a + 1) ≤ s.inverseLogPower a := by
  rw [← h.pow20 1 a, pow_one]
  exact mul_le_mul_of_nonneg_right h.t (h.valPos4 _).le
/-- 由hab推出乘积的上界。 -/
theorem mulBd8 {a b : ℕ} (hab : a < b) : 100 * s.inverseLogPower b ≤ s.inverseLogPower a :=
  le_trans (mul_le_mul_of_nonneg_left (h.powLeLeOneInvPosLe hab) (by norm_num)) (h.addBd26 a)
/-- 由h.mulBd8推出乘积至多为一。 -/
theorem mulLeOne2 {a : ℕ} (ha : 0 < a) : 100 * s.inverseLogPower a ≤ 1 := h.mulBd8 ha
/-- 由h.logBd2推出幂的上界。 -/
theorem derivle {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.logBd2 hab
/-- 逐步推得幂的上界。 -/
theorem lamBd7 {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b :=
  calc 100 * s.lam ^ a ≤ s.lam * s.lam ^ a := mul_le_mul_of_nonneg_right h.facBd (pow_pos h.lamStrictBd a).le
    _ = s.lam ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ s.lam ^ b := h.derivle hab
/-- 由one_le_pow₀推出幂至少为一。 -/
theorem oneLeLam (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.logBd2
/-- 由线性关系推出幂的上界。 -/
theorem lamBd8 {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.lamBd7 ha, h.lamBd7 hb, h.oneLeLam m]
/-- 由多项式不等式推出幂的上界。 -/
theorem lamBd10 : 100 * (s.lam * s.t ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.lamStrictBd]
/-- 由le_self_pow₀推出s.J的上界。 -/
theorem powBd52 : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.logBd2.trans h.J) three_ne_zero
/-- 由多项式不等式推出s.J的上界。 -/
theorem powBoundAux_72 : s.J ≤ 2 * s.J ^ 2 := by nlinarith [h.J, h.logBd2]
end toAffPt2
/-- 由多项式不等式推出对数的上界。 -/
theorem logBound_62 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ k ≤ m,
    400 * Real.log (s.algMap n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [mulLePow2 n h, evalEqDep (400 * ((m + 1) * ((n + 4) * C₀ + 21))), evalEqDep 1] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.algMap n C₀ := by
    have := Real.log_le_self (x := s.algMap n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.logSubIff at this
    linarith
  have hpowA : (1 : ℝ) ≤ s.algMap n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.algMap n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.algMap n C₀ ^ (m + 1) :=
    calc ((s.algMap n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.algMap n C₀ * s.algMap n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.algMap n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.algMap n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.logSubIff n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.logSubIff
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * s.t)) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * s.t := by ring
    _ ≤ s.t ^ 2 := by rw [sq]; gcongr
/-- 由线性关系推出s.algMap至少为一。 -/
theorem oneBound_58 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, 1 ≤ s.algMap n C₀ := by
  filter_upwards [mulLePow2 n h, evalEqDep 1] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.logSubIff, h0, Nat.cast_zero, Real.log_zero] at this
  linarith
/-- 由epsilon推出所需的f存在。 -/
theorem existsEpsilonMono {C₀ : ℕ} {J ε : ℝ} {α : sm12 C₀ J → Type*} [∀ p, Nonempty (α p)] {Q : ∀ p, α p → Prop}
    (h : EvalGtNcard ε fun p => ∃ x, Q p x) : ∃ f : ∀ p, α p, EvalGtNcard ε fun p => Q p (f p) :=
  ⟨fun p => Classical.epsilon (Q p), h.mono le_rfl fun _ hp => Classical.epsilon_spec hp⟩
/-- 由h.comp推出Loc。 -/
theorem locAux_13 {q : ℕ} {X : MSS → ZMod q} (h : Loc X) : Loc (lieLeNorm X) := h.comp fun x => (x.val : ℤ)
/-- 改写后证明lieLeNorm的上界。 -/
theorem qBd {q : ℕ} [NeZero q] (X : MSS → ZMod q) (ω : MSS) : |(lieLeNorm X ω : ℝ)| ≤ q := by
  rw [lieLeNorm, Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (ZMod.val_lt _).le
/-- 逐点验证moveVar恒等式。 -/
theorem eIdL {Γ : Type} (g : MixRen) (Z : MSS → Γ) : moveVar g⁻¹ (moveVar g Z) = Z :=
  funext fun ω => congrArg Z (g.1.symm_apply_apply ω)
/-- 逐点验证moveVar恒等式。 -/
theorem zE4 {Γ : Type} (g : MixRen) (Z : MSS → Γ) : moveVar g (moveVar g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)
/-- 由iNotMem推出所需的l存在。 -/
theorem mDistinct (q : ℕ) (m : MAI) : ∃ l, m ≠ coordIdx q l :=
  (iNotMem q {m}).imp fun _ h e => h (Finset.mem_singleton.2 e.symm)
/-- 用归纳法证明所需的i存在。 -/
theorem existsValuationCond {Y : Type*} {St : ℕ → Y → Prop} {ValH : Y → Prop} {N : Y → ℝ} {M : ℕ} {κ N₀ : ℝ}
    (hκ : 0 ≤ κ) (hN : ∀ y, 0 ≤ N y) (hM : N₀ < M * κ) (start : ∃ y, St 0 y ∧ N y ≤ N₀)
    (step : ∀ i < M, ∀ y, St i y → N y ≤ N₀ → ValH y ∨ ∃ y', St (i + 1) y' ∧ N y' ≤ N y - κ) :
    ∃ i < M, ∃ y, St i y ∧ ValH y := by
  by_contra none
  have sFinA : ∀ i ≤ M, ∃ y, St i y ∧ N y ≤ N₀ - i * κ := by
    intro i hi
    induction i with
    | zero => simpa using start
    | succ i ih =>
      obtain ⟨y, hy, indepAux_45⟩ := ih (by omega)
      have : 0 ≤ (i : ℝ) * κ := by positivity
      rcases step i hi y hy (by linarith) with good | ⟨y', hy', hN'⟩
      · exact absurd ⟨i, hi, y, hy, good⟩ none
      · exact ⟨y', hy', by push_cast; linarith⟩
  obtain ⟨y, -, hy⟩ := sFinA M le_rfl
  linarith [hN y]
end APF.ResGeo.L2Pt
end
end

/- P.M64699 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.OfDiscreteIco
open UFTopUnif IdxDiscrete
variable {R : UFTopUnif} {σ κ τ : Type} [Fintype σ] [Fintype κ] [Fintype τ]
/-- 由comp推出Tendsto。 -/
theorem tendstoGtLog_8 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendstoFilter
/-- 由comp推出对数至少为一。 -/
theorem oneLeLog_13 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Real.log (R.J i) :=
  (Real.tendsto_log_atTop.comp tendstoFilter).eventually_ge_atTop 1
/-- 由多项式不等式推出R.J的上界。 -/
theorem expBound_138 {z : ℕ → ℝ} (hz : R.FilterLogCond z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i ≤ Real.exp (z i) := by
  filter_upwards [hz.1, oneLeLog_13, valuePos_18] with i h₁ h₂ hJA
  rw [← Real.log_le_iff_le_exp hJA]
  rw [logA17] at h₁
  nlinarith
/-- 由线性关系推出R.FilterRealCond。 -/
theorem expGt_4 {x y : ℕ → ℝ} {a c : ℕ → ℕ} (hx : R.FilterLogCond x) (h : ∀ᶠ i in (R.U : Filter ℕ),
    1 ≤ c i ∧ R.J i * c i ≤ Real.exp (y i) ∧ R.J i * (a i * Real.exp (y i)) ≤ c i * Real.exp (x i)) :
    R.FilterRealCond fun i => 2 * (a i * Real.exp (y i) / c i + 1) / Real.exp (x i) + 2 * c i / Real.exp (y i) +
      2 * c i / Real.exp (x i + Real.log (c i)) := by
  refine FilterRealCond.add (FilterRealCond.add ?_ (expGt_6 (h.mono fun _ h => h.2.1))) (expGt_6 ?_)
  · refine fEq_5 (mulOneDivIsBigOReflGt 4) (fun i => by positivity) ?_
    filter_upwards [h, expBound_138 hx, valuePos_18] with i h hx hJA
    have hc : (0 : ℝ) < c i := by exact_mod_cast h.1
    have h₁ : R.J i * (a i * Real.exp (y i) / c i) ≤ Real.exp (x i) := by
      rw [← mul_div_assoc, div_le_iff₀' hc]
      exact h.2.2
    rw [div_le_div_iff₀ (Real.exp_pos _) hJA]
    linarith
  · filter_upwards [h, expBound_138 hx] with i h hx
    have hc : (0 : ℝ) < c i := by exact_mod_cast h.1
    rw [Real.exp_add, Real.exp_log hc]
    gcongr
/-- 改写后证明Measure.pi恒等式。 -/
theorem measureEqProd_2 (μ : σ → Measure ℤ) [∀ α, IsProbabilityMeasure (μ α)] {α γ : σ} (hNeA : α ≠ γ) :
    (Measure.pi μ).map (fun v => (v α, v γ)) = (μ α).prod (μ γ) := by
  have h := (iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun hNeA
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply α).aemeasurable
    (measurable_pi_apply γ).aemeasurable).1 h, (measurePreserving_eval μ α).map_eq, (measurePreserving_eval μ γ).map_eq]
/-- 沿滤子验证R.MesUnif。 -/
theorem addGtLog_4 {Z : σ → smVarieties} {z : σ → ℕ → ℝ} (h : R.LocMeasureCond_2 Z z) {α γ : σ} (hNeA : α ≠ γ) {a c : ℕ → ℕ}
    (hac : ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (a i) (c i))
    (hc : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ c i ∧ R.J i * c i ≤ Real.exp (z γ i) ∧
      R.J i * (a i * Real.exp (z γ i)) ≤ c i * Real.exp (z α i))
    (hs : R.FilterLogCond fun i => z α i + Real.log (c i)) :
    R.MesUnif (coeffEqSupp c • Z α + coeffEqSupp a • Z γ) fun i => z α i + Real.log (c i) := by
  refine monoValueNonneg_4 (fun i => ((h.1 α i).evalEqZero (h.1 γ i)).comp fun v => c i * v.1 + a i * v.2) hs ?_
  refine ((h.measureGt_2 fun i v => (c i : ℤ) * v α + a i * v γ).add (expGt_4 (h.2.1 α) hc)).mono'
    (Eventually.of_forall fun _ => valNonneg27 _ _) ?_
  filter_upwards [hac, hc] with i hac hc
  refine (addBd17 _ _ _).trans (add_le_add le_rfl ?_)
  have := measureLeExp_7 (z α i) (z γ i) hc.1 hac
  rwa [← measureEqProd_2 (fun α => mes4 (z α i)) hNeA, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    at this
/-- 沿滤子验证R.FilterRealCond。 -/
theorem measureGt_3 {z : ℕ → ℝ} {t : ℝ} (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) {Q : ℕ → ℕ}
    (h1 : ∀ i, 1 ≤ Q i) (hE : R.FilterExp2 (coeffEqSupp Q)) (hQ : Q = 1 ∨ R.logLeRk2 (fun i => Real.log (Q i)) < t) :
    R.FilterRealCond fun i => fderivEqAdd ((mes4 (z i)).map fun x => x % (Q i : ℤ)) (mesAux6 (Q i)) := by
  rcases hQ with hQ | hQ
  · simp only [hQ, Pi.one_apply, Nat.cast_one, mes14, valEqZero39]
    exact zeroGt
  refine (expGt_6 ?_).mono (fun _ => valNonneg27 _ _) fun i => mesLeExp _ (h1 i)
  have h₁ := tendstoGtLog_8.add hE.filterGtLog.1
  rw [zero_add] at h₁
  filter_upwards [h₁.eventually_lt hz hQ, valuePos_18] with i hi hJA
  have hAevalGtElim : (0 : ℝ) < Q i := by exact_mod_cast h1 i
  rw [← add_div, div_lt_div_iff_of_pos_right hJA, ← Real.log_mul hJA.ne' hAevalGtElim.ne'] at hi
  exact ((Real.log_lt_iff_lt_exp (mul_pos hJA hAevalGtElim)).1 hi).le
/-- 逐点验证R.subfieldAux_2。 -/
theorem subfieldGtElim_2 {X Y : κ → smVarieties} {W : τ → smVarieties} {x y : ℕ → ℝ} {w : τ → ℕ → ℝ} {u : ℕ → ℕ}
    (h : R.LocMeasureCond_2 (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w)))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (y i) ∧
      R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i)) {t t' : ℝ}
    (ht : Tendsto (fun i => (x i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t))
    (ht' : Tendsto (fun i => (y i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t')) :
    R.subfieldAux_2 (Sum.elim (fun k => coeffEqSupp u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => t) (Sum.elim (fun _ => t') fun β => R.logLeRk2 (w β))) := by
  intro Q h1 hE hQ
  have h1Core : ∀ s i, (1 : ℤ) ≤ Q s i := fun s i => by exact_mod_cast h1 s i
  let φ : ℕ → κ → ℤ × ℤ → ℤ × ℤ := fun i k v => ((u i * v.1 + v.2) % Q (.inl k) i, v.1 % Q (.inr (.inl k)) i)
  let ψ : ℕ → τ → ℤ → ℤ := fun i β v => v % Q (.inr (.inr β)) i
  have pair27 : ∀ k, R.FilterRealCond fun i => fderivEqAdd (((mes4 (x i)).prod (mes4 (y i))).map (φ i k))
      ((mesAux6 (Q (.inl k) i)).prod (mesAux6 (Q (.inr (.inl k)) i))) := fun k => by
    have hx : R.FilterLogCond x := h.2.1 (.inl k)
    refine ((expGt_4 (a := fun _ => 1) hx hu).add ((measureGt_3 ht (h1 (.inl k)) (hE _) (hQ _)).add
      (measureGt_3 ht' (h1 (.inr (.inl k))) (hE _) (hQ _)))).mono' (Eventually.of_forall fun _ => valNonneg27 _ _) ?_
    filter_upwards [hu] with i hu using measureLeExp_5 _ _ hu.1 (h1Core _ _) (h1Core _ _)
  have hW : ∀ β, R.FilterRealCond fun i => fderivEqAdd ((mes4 (w β i)).map (ψ i β)) (mesAux6 (Q (.inr (.inr β)) i)) := fun β =>
    have hw : R.FilterLogCond (w β) := h.2.1 (.inr (.inr β))
    measureGt_3 hw.tendstoGtTop5 (h1 _) (hE _) (hQ (.inr (.inr β)))
  have hmapAux := h.measureGt_2 fun i v =>
    liE (fun k => φ i k (v (.inl k), v (.inr (.inl k))), fun β => ψ i β (v (.inr (.inr β))))
  refine (hmapAux.add ((FilterRealCond.mprA pair27).add (FilterRealCond.mprA hW))).mono (fun _ => valNonneg27 _ _) fun i => ?_
  have := fun s => isProbMeasMeas (h1Core s i)
  have hglue := measureLeInl (fun s => mes4 (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w) s i))
    (fun s => mesAux6 (Q s i)) (φ i) (ψ i)
  simp only [Sum.elim_inl, Sum.elim_inr] at hglue
  refine (addBd17 _ _ _).trans (add_le_add (le_of_eq ?_) hglue)
  refine congrArg (fun F => fderivEqAdd (prodMes.map F) _) (funext fun ω => funext fun s => ?_)
  rcases s with k | k | β <;> rfl
end APF.Ultralimits.OfDiscreteIco
end

/- P.M67877 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal
namespace APF.Ultralimits.OfDiscreteIco
open ResGeo (coordIdx coordVar)
/-- 分情形证明prodMes.map恒等式。 -/
theorem mes16 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {E : MSS → ∀ α, ZMod (q α)} (h : LocU E) :
    prodMes.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun α => mesAux6 (q α) := by
  have := fun α => isProbMeasMeas (u := q α) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (q α)))
  have l : Loc fun ω α => ((E ω α).val : ℤ) := h.1.comp fun x α => ((x α).val : ℤ)
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.pi_singleton,
    ENNReal.toReal_prod, ← measureReal_def, map_measureReal_apply (msA l) MeasurableSet.of_discrete]
  have hc : ∀ α, (Set.Ico (0 : ℤ) (q α)).ncard = q α := fun α => by
    rw [← Finset.coe_Ico, Set.ncard_coe_finset]
    simp
  simp only [← measureReal_def, unifEqNcard2 (Set.finite_Ico _ _), hc]
  by_cases hinAux : ∀ α, c α ∈ Set.Ico (0 : ℤ) (q α)
  · have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod (q α))} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
      refine forall_congr' fun α => ⟨fun h' => by rw [← h', Int.cast_natCast, ZMod.natCast_zmod_val], fun h' => ?_⟩
      rw [h', ZMod.val_intCast, Int.emod_eq_of_lt (hinAux α).1 (hinAux α).2]
    rw [e]
    refine (h.2 _).trans ?_
    simp [hinAux]
  · obtain ⟨α, hα⟩ := not_forall.1 hinAux
    have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
      rw [← Set.mem_singleton_iff.1 hω]
      exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩
    rw [e, measureReal_empty, Finset.prod_eq_zero (Finset.mem_univ α) (by simp [hα])]
variable {κ σ ι : Type} [Fintype κ] [Fintype σ] [DecidableEq ι] (detCol : σ → ι) (c : κ → ι) {Q : κ → ℕ}
/-- 由整数约束推出所需的F存在。 -/
theorem flatLeCard (hQ : ∀ b, 2 ≤ Q b) (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) :
    ∃ F : MSS → σ → ℤ, Loc F ∧ (prodMes.map F = Measure.pi fun α => mesAux6 (∏ b with c b = detCol α, Q b : ℕ)) ∧
      ∀ b α, detCol α = c b → ∀ ω ω' : MSS, ω (coordIdx (Q b) (idx (b, α))) = ω' (coordIdx (Q b) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b] := by
  classical
  have e : ∀ α, ∏ b with c b = detCol α, Q b = ∏ b : {b // c b = detCol α}, Q b := fun α =>
    Finset.prod_subtype _ (by simp) _
  simp only [e]
  have : ∀ b, NeZero (Q b) := fun b => ⟨by have := hQ b; omega⟩
  have : ∀ α, NeZero (∏ b : {b // c b = detCol α}, Q b) := fun α => ⟨Finset.prod_ne_zero_iff.2 fun b _ => NeZero.ne _⟩
  let evalLeN := fun α => ZMod.prodEquivPi (fun b : {b // c b = detCol α} => Q b) fun b b' h => hc (Subtype.coe_ne_coe.2 h)
  let comapFiniteIndex : (Σ α, {b // c b = detCol α}) ↪ ℕ := ⟨fun p => idx (p.2, p.1), by
    rintro ⟨α, b, hb⟩ ⟨α', b', hb'⟩ h
    obtain ⟨rfl, rfl⟩ : b = b' ∧ α = α' := Prod.ext_iff.1 (idx.injective h)
    rfl⟩
  have hE := (coordGt3 (fun p : Σ α, {b // c b = detCol α} => Q p.2) (fun p => hQ _) comapFiniteIndex).comp (ResGeo.uniqueSymmApply
    ((Equiv.piCurry fun α (b : {b // c b = detCol α}) => ZMod (Q b)).trans
      (Equiv.piCongrRight fun α => (evalLeN α).symm.toEquiv)))
  refine ⟨_, hE.1.comp fun x α => ((x α).val : ℤ), mes16 hE, fun b α hb ω ω' h => ?_⟩
  have hrootsAux_9 : ∀ x, (((ZMod.val x : ℕ) : ℤ) : ZMod (Q b)) = evalLeN α x ⟨b, hb.symm⟩ := fun x => by
    rw [Int.cast_natCast, ZMod.natCast_val]
    exact ((ZMod.prodEquivPi_apply (fun b : {b // c b = detCol α} => Q b) _ x ⟨b, hb.symm⟩).trans
      (ZMod.castHom_apply _)).symm
  have key : ∀ ω : MSS, ((((evalLeN α).symm fun b => coordVar (Q b) (idx (b, α)) ω).val : ℤ) : ZMod (Q b)) =
      coordVar (Q b) (idx (b, α)) ω := fun ω => by
    have := congrFun ((evalLeN α).apply_symm_apply fun b => coordVar (Q b) (idx (b, α)) ω) ⟨b, hb.symm⟩
    exact (hrootsAux_9 _).trans this
  refine (ZMod.intCast_eq_intCast_iff _ _ _).1 ((key ω).trans (Eq.trans ?_ (key ω').symm))
  simp only [coordVar, h]
/-- 用反证法证明所需的g存在。 -/
theorem exetaleChart {Z : σ → MSS → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b, 2 ≤ Q b)
    (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) :
    ∃ g : APF.ResGeo.MixRen, ∀ b α, detCol α = c b → ∀ h : APF.ResGeo.MixRen,
      (∀ ω, (g⁻¹ * h * g : APF.ResGeo.MixRen).1 ω (coordIdx (Q b) (idx (b, α))) = ω (coordIdx (Q b) (idx (b, α)))) →
      prodMes.real {ω | ¬ Z α ω ≡ moveVar h (Z α) ω [ZMOD Q b]} ≤
        2 * fderivEqAdd (prodMes.map fun ω α => Z α ω % (∏ b with c b = detCol α, Q b : ℕ))
          (Measure.pi fun α => mesAux6 (∏ b with c b = detCol α, Q b : ℕ)) := by
  obtain ⟨F, lF, hF, hres⟩ := flatLeCard detCol c hQ hc idx
  have locAux_68 : Loc fun ω α => Z α ω % (∏ b with c b = detCol α, Q b : ℕ) :=
    (ResGeo.Loc.prodSubms l).comp fun x α => x α % (∏ b with c b = detCol α, Q b : ℕ)
  obtain ⟨g, hg⟩ := realBd2 lF locAux_68
  rw [hF, absMesEq] at hg
  refine ⟨g, fun b α hb h hh => ?_⟩
  set suppLeLog : MSS → Prop := fun ω => moveVar g F ω ≠ fun α => Z α ω % (∏ b with c b = detCol α, Q b : ℕ) with hUnivGtGood
  have hLocEq_21 : Loc suppLeLog := ((lF.locA g).evalEqZero locAux_68).comp fun v => v.1 ≠ v.2
  have hgood : ∀ ω, ¬ suppLeLog ω → F (g.1.symm ω) α ≡ Z α ω [ZMOD Q b] := fun ω hω => by
    rw [show F (g.1.symm ω) α = _ from congrFun (not_not.1 hω) α]
    refine (Int.mod_modEq _ _).of_dvd (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ ?_))
    simp [hb]
  have hsub : {ω | ¬ Z α ω ≡ moveVar h (Z α) ω [ZMOD Q b]} ⊆ {ω | suppLeLog ω} ∪ {ω | moveVar h suppLeLog ω} := fun ω hω => by
    by_contra hcon
    obtain ⟨h₁, h₂⟩ := not_or.1 hcon
    refine hω ((hgood ω h₁).symm.trans ((hres b α hb _ _ ?_).trans (hgood _ h₂)))
    rw [← hh (g.1.symm (h.1.symm ω))]
    simp [Equiv.Perm.inv_def]
  have homMove : prodMes.real {ω | moveVar h suppLeLog ω} = prodMes.real {ω | suppLeLog ω} := ResGeo.locE2 h hLocEq_21
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [homMove, two_mul]
  exact add_le_add hg hg
end APF.Ultralimits.OfDiscreteIco
end

/- P.M40987 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace UFTopUnif
open IdxDiscrete OfDiscreteIco
variable {R : UFTopUnif} {κ τ : Type} [Fintype κ] [Fintype τ]
/-- 汇集hElimGt、idealQuotient等数据。 -/
structure IsCMCond (R : UFTopUnif) (X Y : κ → smVarieties) (W : τ → smVarieties) (x y : ℕ → ℝ) (w : τ → ℕ → ℝ) (u : ℕ → ℕ) : Prop where
  hElimGt : R.LocMeasureCond_2 (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w))
  idealQuotient : ∀ᶠ i in (R.U : Filter ℕ), x i = y i + 2 * Real.log (R.J i)
  hLogBound_4 : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i ∧ Real.log (u i) + Real.log (R.J i) ≤ y i
  depth : 0 < R.logLeRk2 fun i => Real.log (u i)
  transLt : R.FilterLogCond y
  size : R.FilterLogCond fun i => x i + Real.log (u i)
variable {X Y : κ → smVarieties} {W : τ → smVarieties} {x y w u}
/-- 由线性关系推出Tendsto。 -/
private theorem IsCMCond.tendstoGtLog_27 (h : R.IsCMCond X Y W x y w u) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.logLeRk2 fun i => Real.log (u i))) := by
  obtain ⟨c, -, hc⟩ := h.transLt.2
  refine (FilterExp2.filterGtLog ⟨c, ?_⟩).1
  filter_upwards [hc, h.hLogBound_4, oneLeLog_13] with i hc hu hJA
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  rw [Int.cast_natCast, Nat.abs_cast, ← Real.log_le_iff_le_exp hu0]
  linarith [hu.2]
/-- 改写后证明Tendsto。 -/
private theorem IsCMCond.tendstoGtFilter_5 (h : R.IsCMCond X Y W x y w u) :
    Tendsto (fun i => x i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logLeRk2 y)) := by
  have := h.transLt.tendstoGtTop5.add (tendstoGtLog_8.const_mul 2)
  rw [mul_zero, add_zero] at this
  refine this.congr' (h.idealQuotient.mono fun i hi => ?_)
  simp only [hi, add_div, mul_div_assoc]
/-- 化简后证明Tendsto。 -/
private theorem IsCMCond.tendstoGtLog_20 (h : R.IsCMCond X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t + R.logLeRk2 fun i => Real.log (u i))) := by
  simpa only [add_div] using hz.add h.tendstoGtLog_27
/-- 化简后证明Tendsto。 -/
private theorem IsCMCond.tendstoGtLog_21 (h : R.IsCMCond X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t - R.logLeRk2 fun i => Real.log (u i))) := by
  simpa only [sub_div] using hz.sub h.tendstoGtLog_27
/-- 由线性关系推出指数至少为一。 -/
private theorem IsCMCond.oneLeExp_8 (h : R.IsCMCond X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (y i) ∧ R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i) := by
  filter_upwards [h.idealQuotient, h.hLogBound_4, oneLeLog_13, valuePos_18] with i hx hu hl hJA
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  have hlu := Real.log_natCast_nonneg (u i)
  rw [Nat.cast_one, one_mul, ← Real.exp_log hu0, ← Real.exp_log hJA, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨by omega, by linarith [hu.2], by linarith⟩
/-- 由线性关系推出指数至少为一。 -/
private theorem IsCMCond.oneLeExp_4 (h : R.IsCMCond X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (x i) ∧ R.J i * ((1 : ℕ) * Real.exp (x i)) ≤ u i * Real.exp (y i) := by
  have h3 := tendstoGtLog_8 (R := R).const_mul 3
  rw [mul_zero] at h3
  filter_upwards [h.idealQuotient, h.hLogBound_4, oneLeLog_13, valuePos_18, h3.eventually_lt h.tendstoGtLog_27 h.depth]
    with i hx hu hl hJA hd
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hJA] at hd
  rw [Nat.cast_one, one_mul, ← Real.exp_log hu0, ← Real.exp_log hJA, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨by omega, by linarith [hu.2], by linarith⟩
/-- 由线性关系推出R.FilterLogCond。 -/
private theorem IsCMCond.logGt_2 (h : R.IsCMCond X Y W x y w u) : R.FilterLogCond fun i => y i + Real.log (u i) := by
  obtain ⟨c, hc, hx⟩ := h.size.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [h.transLt.1] with i hi using hi.trans (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  · filter_upwards [hx, h.idealQuotient, oneLeLog_13] with i h₁ h₂ h₃
    linarith
/-- 逐点验证系数恒等式。 -/
private theorem zEq_49 (Z : smVarieties) : coeffEqSupp (fun _ => 1) • Z = Z := by
  funext i ω
  simp
/-- 化简后证明R.MesUnif。 -/
theorem IsCMCond.addGtLog_3 (h : R.IsCMCond X Y W x y w u) (k : κ) :
    R.MesUnif (X k + coeffEqSupp u • Y k) fun i => y i + Real.log (u i) := by
  have := addGtLog_4 h.hElimGt (α := .inr (.inl k)) (γ := .inl k) (by simp) (a := fun _ => 1)
    (Eventually.of_forall fun i => Nat.coprime_one_left (u i)) h.oneLeExp_4 h.logGt_2
  rwa [zEq_49, add_comm] at this
/-- 化简后证明R.MesUnif。 -/
theorem IsCMCond.addGtLog_2 (h : R.IsCMCond X Y W x y w u) (k : κ) :
    R.MesUnif (coeffEqSupp u • X k + Y k) fun i => x i + Real.log (u i) := by
  have := addGtLog_4 h.hElimGt (α := .inl k) (γ := .inr (.inl k)) (by simp) (a := fun _ => 1)
    (Eventually.of_forall fun i => Nat.coprime_one_left (u i)) h.oneLeExp_8 h.size
  rwa [zEq_49] at this
/-- 由线性关系推出对数的上界。 -/
theorem IsCMCond.logEq_32 (h : R.IsCMCond X Y W x y w u) : R.logLeRk2 (fun i => Real.log (u i)) ≤ R.logLeRk2 y ∧ R.logLeRk2 x = R.logLeRk2 y ∧
    R.logLeRk2 (fun i => x i + Real.log (u i)) = R.logLeRk2 y + R.logLeRk2 (fun i => Real.log (u i)) ∧
    R.logLeRk2 (fun i => y i + Real.log (u i)) = R.logLeRk2 y + R.logLeRk2 fun i => Real.log (u i) := by
  refine ⟨le_of_tendsto_of_tendsto h.tendstoGtLog_27 h.transLt.tendstoGtTop5 ?_, limsupReal h.tendstoGtFilter_5,
    limsupReal (h.tendstoGtLog_20 h.tendstoGtFilter_5), limsupReal (h.tendstoGtLog_20 h.transLt.tendstoGtTop5)⟩
  filter_upwards [h.hLogBound_4, oneLeLog_13, valuePos_18] with i hu hl hJA
  exact div_le_div_of_nonneg_right (by linarith [hu.2]) hJA.le
/-- 逐点验证R.subfieldAux_2。 -/
theorem IsCMCond.subfieldGtElim (h : R.IsCMCond X Y W x y w u) :
    R.subfieldAux_2 (Sum.elim (fun k => X k + coeffEqSupp u • Y k) (Sum.elim Y W))
      (Sum.elim (fun _ => R.logLeRk2 y + R.logLeRk2 fun i => Real.log (u i))
        (Sum.elim (fun _ => R.logLeRk2 y - R.logLeRk2 fun i => Real.log (u i)) fun β => R.logLeRk2 (w β))) := by
  have hswap : R.LocMeasureCond_2 (Sum.elim Y (Sum.elim X W)) (Sum.elim (fun _ => y) (Sum.elim (fun _ => x) w)) := by
    let e : κ ⊕ κ ⊕ τ → κ ⊕ κ ⊕ τ := Sum.elim (fun k => .inr (.inl k)) (Sum.elim .inl fun β => .inr (.inr β))
    have he : Function.Involutive e := by rintro (k | k | β) <;> rfl
    convert h.hElimGt.comp ⟨e, he.injective⟩ using 1 <;> funext s <;> rcases s with k | k | β <;> rfl
  simpa only [add_comm (X _)] using
    subfieldGtElim_2 hswap h.oneLeExp_4 (h.tendstoGtLog_20 h.transLt.tendstoGtTop5) (h.tendstoGtLog_21 h.tendstoGtFilter_5)
/-- 由h.hElimGt推出R.subfieldAux_2。 -/
theorem IsCMCond.subfieldGtElim_3 (h : R.IsCMCond X Y W x y w u) :
    R.subfieldAux_2 (Sum.elim (fun k => coeffEqSupp u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => R.logLeRk2 y + R.logLeRk2 fun i => Real.log (u i))
        (Sum.elim (fun _ => R.logLeRk2 y - R.logLeRk2 fun i => Real.log (u i)) fun β => R.logLeRk2 (w β))) :=
  subfieldGtElim_2 h.hElimGt h.oneLeExp_8 (h.tendstoGtLog_20 h.tendstoGtFilter_5) (h.tendstoGtLog_21 h.transLt.tendstoGtTop5)
/-- 由定义得所需的H存在。 -/
theorem existsProjectiveVarietiesReal_2 {σ ι : Type} [Fintype σ] [DecidableEq κ] [DecidableEq ι] {Z : σ → smVarieties} (l : ∀ α i, Loc (Z α i))
    (detCol : σ → ι) (c : κ → ι) (Q : κ → ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b, 2 ≤ Q b i) ∧
      Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i))
    (hu : R.MeasureUniformOnCond_3 Z fun α i => ∏ b with c b = detCol α, Q b i) :
    ∃ H : κ → Set ProjVarsAux, ProjectiveVarietiesPairwiseCond H ∧ ∀ b, ∀ g ∈ H b, ∀ α, detCol α = c b → R.RealZMODCond (Q b) (Z α) (g • Z α) := by
  obtain ⟨idx⟩ := nonempty_embedding_nat (κ × σ)
  let I : κ → ℕ → Finset MAI := fun b i => Finset.univ.image fun α => ResGeo.coordIdx (Q b i) (idx (b, α))
  choose! g hg using fun i (hi : (∀ b, 2 ≤ Q b i) ∧ Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i)) =>
    exetaleChart detCol c (fun α => l α i) hi.1 hi.2 idx
  refine ⟨_, ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α hα => ?_⟩
  · refine Finset.disjoint_left.2 fun m hm hm' => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨α', -, e⟩ := Finset.mem_image.1 hm'
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd e))).symm
  · refine (FilterRealCond.algMapA6 hu 2).mono' (Eventually.of_forall fun _ => measureReal_nonneg) (hQ.mono fun i hi => ?_)
    exact hg i hi b α hα (h i) fun ω => hh i ω _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))
end UFTopUnif
end APF.Ultralimits
end
