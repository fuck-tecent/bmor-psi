import Conjectures.Goldbach.AlreadFieldsFixed.SubfieldTransfer
import Conjectures.Goldbach.AlreadFieldsFixed.TangentCoordinateBounds
import Conjectures.Goldbach.AlreadFieldsFixed.LocalNormComparison

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 在素数处特化局部坐标，借助总次数界和子模归属控制误差。 -/

/- P.M16263 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
namespace Arithmetic.RelativeForm.ClsPrimesCondition
/-- 由monoLeRfl_5推出该结论。 -/
theorem levelsConclusionScaleDenominator : ExplicitInequalitiesEffectiveForm :=
  levelsConclusion monoLeRfl_5 scaleDenominator_2
/-- 由normLeEval推出该结论。 -/
theorem finitePlaceRangeFilter : ArithRelativeFormCond_12 := fun normLeEval fibreAux =>
  algebraMapFinitePlace finitePlace_3 idealEqIdealBound finitePlaceNormLtOneIffMem (idealAbsNorm_7 normLeEval idealEqIdealBound) rangeFilter_20
      (filterFactorial fibreAux) (finitePlaceHasFiniteMulSupport_2 fibreAux)
/-- 由normLeEval推出该结论。 -/
theorem linearPlace : ArithRelativeFormCond_11 := fun normLeEval minor maximalEqLog wittVectorRangeBound row =>
  finrankPosFintypeCardLeFinran minor maximalEqLog row (logHentry matrixDetApply_3 finitePlace_3)
      (embeddingMapMatrix normLeEval Variants.PrAxioms.SymbolBound.htermEquiv)
    (belowAlgebraMap maximalEqLog numberFieldProdAbsEqOne belowHsupp) (belowFinrank maximalEqLog belowHsupp wittVectorRangeBound) eqZeroOrPosFactorial
end Arithmetic.RelativeForm.ClsPrimesCondition
noncomputable section
namespace Arithmetic.RelativeForm.NumFieldMatrixCond_4
open NumberField Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.One Real
variable {F : Type} [Field F]
/-- 由线性关系推出所需的e存在。 -/
theorem fEqMonom (w : AbsoluteValue F ℝ) {u x : F} {W : ℕ} (u0 : u ≠ 0) (hx : x ≠ 0)
    (hu : 0 < -log (w u))
    (h : |log (w x)| ≤ W * -log (w u)) :
    ∃ e : ℤ, e.natAbs ≤ W ∧ w (x / 1 * u ^ (-e)) ≤ 1 ∧ w (1 / x * u ^ (e + 1)) ≤ 1 := by
  have p₁ := w.pos hx
  have p₂ := w.pos u0
  have h₁ := (le_div_iff₀ hu).1 (Int.floor_le (-log (w x) / -log (w u)))
  have h₂ := (div_lt_iff₀ hu).1 (Int.lt_floor_add_one (-log (w x) / -log (w u)))
  generalize ⌊-log (w x) / -log (w u)⌋ = e at h₁ h₂
  have h₃ : (e : ℝ) ≤ W := le_of_mul_le_mul_right (by linarith [(abs_le.1 h).1]) hu
  have h₄ : (-W : ℝ) < e + 1 := lt_of_mul_lt_mul_right (by linarith [(abs_le.1 h).2]) hu.le
  have h₅ : e ≤ W := by exact_mod_cast h₃
  have h₆ : -(W : ℤ) < e + 1 := by exact_mod_cast h₄
  refine ⟨e, by omega, ?_, ?_⟩ <;> rw [← log_nonpos_iff (w.nonneg _), map_mul, map_zpow₀, map_div₀,
      map_one,
    log_mul (by positivity) (by positivity), log_zpow, log_div (by positivity) (by positivity),
        log_one] <;>
    push_cast <;> linarith
variable [NumberField F]
/-- 由log构造logIdeal_10。 -/
def logIdeal_10 (w : FinitePlace F) : ℝ := log (Ideal.absNorm w.maximalIdeal.asIdeal)
/-- 由log_pos推出logIdeal_10为正。 -/
theorem logIdealPos (w : FinitePlace F) : 0 < logIdeal_10 w :=
  log_pos (Nat.one_lt_cast.2 (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))
/-- 改写后证明log恒等式。 -/
theorem logEqVAdd (w : FinitePlace F) {x : F} (hx : x ≠ 0) : log (w x) =
    -(order w x * logIdeal_10 w) := by
  have hvAux : w.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
      WithZeroMulInt.toNNReal_neg_apply _ hvAux,
    NNReal.coe_zpow, NNReal.coe_natCast, log_zpow, order,
        Int.cast_neg, neg_mul, neg_neg,
    logIdeal_10]
/-- 由norm_le_one推出至多为一。 -/
theorem oneBound_90 (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal x
  rwa [FinitePlace.norm_embedding_eq] at h
/-- 化简后证明至多为一。 -/
theorem oneBound_27 (w : FinitePlace F) (n : ℤ) : w (n : F) ≤ 1 := by simpa using oneBound_90 w n
/-- 用归纳法证明两项为一。 -/
theorem oneEq_70 (w : FinitePlace F) {W : ℕ} (h : w (primorial W : F) = 1) {e : ℤ}
    (h₀ : e ≠ 0)
    (he : e.natAbs ≤ W) : w (e : F) = 1 := by
  have nat : ∀ m : ℕ, w (m : F) ≤ 1 := fun m => by simpa using oneBound_27 w m
  have key : ∀ m : ℕ, m ≠ 0 → m ≤ W → w (m : F) = 1 := fun m => by
    induction m using induction_on_primes with
    | zero => simp
    | one => simp
    | prime_mul p m hp ih =>
      intro h₁ h₂
      have m0 : m ≠ 0 := right_ne_zero_of_mul h₁
      obtain ⟨c, hc⟩ : p ∣ primorial W :=
          Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2
        (Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right p m0.bot_lt).trans h₂)), hp⟩)
      rw [hc, Nat.cast_mul, map_mul] at h
      rw [Nat.cast_mul, map_mul, ih m0 ((Nat.le_mul_of_pos_left m hp.pos).trans h₂), mul_one]
      exact le_antisymm (nat p) (h.ge.trans (mul_le_of_le_one_right (apply_nonneg _ _) (nat c)))
  have := key e.natAbs (Int.natAbs_ne_zero.2 h₀) he
  rcases Int.natAbs_eq e with h' | h' <;> rw [h']
  · simpa using this
  · rw [Int.cast_neg, Int.cast_natCast]
    exact (w.1.map_neg _).trans this
/-- 化简后证明Function.support。 -/
theorem supportGtLog_4 (y : F) : (Function.support fun w : FinitePlace F => log (w y)).Finite := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · exact (FinitePlace.hasFiniteMulSupport hy).subset fun w h e =>
        h ((congrArg log e).trans log_one)
/-- 用反证法证明属于log。 -/
theorem infinitePlaceEqZero_2 {y : F} (hy : y ≠ 0) (T : Finset (FinitePlace F))
    (h : (Function.support fun w : FinitePlace F => log (w y)) ⊆ T) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v y) + ∑ w ∈ T, log (w y) = 0 :=
  CharZeroH.infinitePlaceEqZero_3 y hy T fun w hw =>
    eq_one_of_pos_of_log_eq_zero (w.1.pos hy) (by_contra fun e => hw (h e))
/-- 由线性关系推出属于log。 -/
theorem infinitePlaceLeFinrank (y : F) (T : Finset (FinitePlace F)) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * |log (v y)| + ∑ w ∈ T, |log (w y)| ≤
        2 * (Module.finrank ℚ F * AbcStatement.ht y) := by
  have one : ∀ t : F, ∑ v : InfinitePlace F, (v.mult : ℝ) * posLog (v t) + ∑ w ∈ T, posLog (w t) ≤
      Height.logHeight₁ t := fun t => by
    classical
    obtain ⟨fin, le⟩ := FinitePlaceCoreTheory.supportFinitePlace F Unit (fun _ => t) (fun _ => ()) fun _ => ()
    rw [finsum_eq_sum_of_support_subset (s := T ∪ fin.toFinset) _ fun w
        h => by simpa using Or.inr (by simpa using h),
      Fintype.sum_unique fun _ : Unit => Height.logHeight₁ t] at le
    exact le_trans (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
        Finset.subset_union_left
      fun _ _ _ => posLog_nonneg)) le
  have := add_le_add (one y) (one y⁻¹)
  rw [AbcStatement.ht, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')]
  simp only [abs_log_eq_posLog_add_posLog_inv, mul_add, Finset.sum_add_distrib]
  simp only [map_inv₀, Height.logHeight₁_inv] at this
  linarith
section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} {𝓛 : IsAlgClosedCharZeroCond_2 σ r} {c₀ : 𝓛.γ → F}
  (ε : Fin s ≃ σ) {x : σ ⊕ Fin r → F}
  {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
  {ν : Matrix (Fin r') (σ ⊕ Fin r) F}
/-- 用外延性验证所需的κ存在。 -/
theorem exetaleChart (isInt181 : RelativeTangentData 𝓛 c₀ x V A) (w : AbsoluteValue F ℝ) (infPlace : EtaleCoord σ s 𝓛.s r)
    (u : Bool × Bool → Fˣ) (D l' : ℕ)
    {W : ℕ} (setoidA : infPlace.ShiftCond W) (hu : ∀ b, w (u (b, infPlace.real)) ≤ 1)
    (hw : if infPlace.real then w 2 = 2 else IsNonarchimedean w)
    (hk : infPlace.kind = 1 → w (infPlace.e infPlace.i₀) = 1 ∧ ∀ l, w (infPlace.e l) ≤ 1)
    (hx : ∀ l, w (x l / 1 * (u (false, infPlace.real) : F) ^ (-infPlace.e l)) ≤ 1 ∧
      w (1 / x l * (u (false, infPlace.real) : F) ^ (infPlace.e l + if infPlace.kind = 2 then 1 else 0)) ≤ 1)
    (hB : (A.submatrix id infPlace.B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (infPlace.B j) = 0) →
      ∀ l, w (u (true, infPlace.real) * ((ν b + Matrix.vecMul y A) l / x l)) ≤ 1) {O : ℝ}
    (hO : ∀ C : Matrix σ σ F, C.det ≠ 0 →
        (∀ a, ∃ ρ : F, w (u (false, infPlace.real) * ρ) ≤ 1 ∧ (infPlace.kind ≠ 1 → ρ = 0) ∧
      ∀ l, w ((C * V) a l / x l - ρ * infPlace.e l) ≤ 1) → O ≤ -log (w C.det)) :
    ∃ κ : EtaleCoord σ s 𝓛.s r, κ.Regular (arithmeticRelativeForm ε x V A ν) W ∧
      (∀ i, w (adjIdeal u κ.real (κ.evalE2 (arithmeticRelativeForm ε x V A ν) i)) ≤ 1) ∧
      log (w (adjIdeal u κ.real (κ.mvP4 (arithmeticRelativeForm ε x V A ν) D W l'))) + l' * O ≤
        D * log (w (∏ l, x l)) - l' * log (w (∏ i, x (.inl i))) -
          (Fintype.card (σ ⊕ Fin r) * (D + 1) : ℕ) * log (w (u (true, infPlace.real))) +
          (infPlace.valuationEqOne_2 D W - if infPlace.kind = 1 then (l' : ℝ) else 0) * -log (w (u (false, infPlace.real))) := by
  have x0 := isInt181.ne_zero
  have hV : ∀ a b, (arithmeticRelativeForm ε x V A ν).x (.inl (ε b)) * (arithmeticRelativeForm ε x V A ν).V (.inl (ε b)) a =
      if a = b then 1 else 0 :=
    fun a b => (mul_div_cancel₀ _ (x0 _)).trans ((isInt181.dual _ _).trans (by simp))
  have base : infPlace.algMap (arithmeticRelativeForm ε x V A ν) ≠ 0 := by
    refine ne_of_eq_of_ne ?_ (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) =>
      inv_ne_zero (x0 (infPlace.B i))) hB.1)
    rw [← Matrix.det_transpose, ← Matrix.det_mul_column]
    exact congrArg Matrix.det (Matrix.ext fun i j => div_eq_inv_mul _ _)
  have col : ∀ a c l, (arithmeticRelativeForm ε x V A ν).ν l a + ∑ k, (arithmeticRelativeForm ε x V A ν).A l k * c k =
      (ν a + Matrix.vecMul c A) l / x l := fun a c l => by
    simp only [arithmeticRelativeForm, Pi.add_apply, Matrix.vecMul, dotProduct, add_div, Finset.sum_div]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
  obtain ⟨τ, p0, he, C, hC, hρ⟩ := valuationDistinct_5 w infPlace (arithmeticRelativeForm ε x V A ν) ε
      (u (false, infPlace.real)).ne_zero (hu false)
    (hu true) hV hw hk hx base fun a c h l => by
      rw [col]
      exact hB.2 a c (fun j => (div_eq_zero_iff.1 ((col a c _).symm.trans (h j))).resolve_right
          (x0 _)) l
  refine ⟨{infPlace with τ := τ}, ⟨setoidA, base.isUnit, fun i => (p0 i).isUnit⟩, he, ?_⟩
  have h₁ := congrArg log (EtaleCoord.lastEqOne {infPlace with τ := τ} _ w ε (fun h => (hk h).1) hV)
  have h₂ := congrArg (fun y => log (w y)) hC
  have C0 := right_ne_zero_of_mul_eq_one hC
  have h₃ := hO (C.submatrix ε.symm ε.symm) (by rwa [Matrix.det_submatrix_equiv_self]) fun a => by
    obtain ⟨ρ, ρ₁, ρ₂, hKind⟩ := hρ (ε.symm a)
    refine ⟨ρ, ρ₁, ρ₂, fun l => (congrArg (fun y => w (y - _)) ?_).trans_le (hKind l)⟩
    simp [Matrix.mul_apply, ← ε.sum_comp, Finset.sum_div, arithmeticRelativeForm, mul_div_assoc]
  have idealMem : (EtaleCoord.radial {infPlace with τ := τ} (s + r) : ℝ) * l' = if infPlace.kind =
      1 then (l' : ℝ) else 0 := by
    simp [EtaleCoord.radial]
  have a₁ := w.pos (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => x0 l)
  have a₂ := w.pos (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => x0 (.inl l))
  have a₃ := w.pos (p0 (Fin.last _))
  have a₄ := w.pos (p0 ⟨s, by omega⟩)
  have a₅ := w.pos (u (false, infPlace.real)).ne_zero
  have a₆ := w.pos (u (true, infPlace.real)).ne_zero
  have a₇ := w.pos C0
  clear hO hB hx hk hw hu hρ he col base hV setoidA hC
  rw [Matrix.det_submatrix_equiv_self] at h₃
  replace h₁ := (log_mul a₃.ne' a₂.ne').symm.trans (h₁.trans log_one)
  simp only [map_mul, map_zpow₀, map_one, log_one] at h₂
  rw [log_mul (by positivity) a₇.ne', log_mul (by positivity) a₄.ne', log_zpow] at h₂
  change log (w ((∏ l, x l) ^ D * _ ^ l' / _ ^ l' * _ ^ (_ - (infPlace.valuationEqOne_2 D W : ℤ)) * _ ^ _)) + _ ≤ _
  rw [← idealMem, map_mul, map_mul, map_div₀, map_mul, map_pow, map_pow, map_pow, map_zpow₀, map_zpow₀,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_zpow, log_zpow]
  simp only [EtaleCoord.mvP4]
  push_cast
  linear_combination (l' : ℝ) * h₁ - (l' : ℝ) * h₂ + mul_le_mul_of_nonneg_left h₃
      (Nat.cast_nonneg (α := ℝ) l')
/-- 由整数约束推出EtaleCoord。 -/
theorem etaleCoordinatesShiftCond (s' W : ℕ) : {κ : EtaleCoord σ s s' r | κ.ShiftCond W}.Finite :=
  (((Set.Finite.pi' fun _ : σ ⊕ Fin r => Set.finite_Icc (-W : ℤ) W).prod
      (Set.finite_univ (α := Fin 3 × Bool × (σ ⊕ Fin r) ×
    (Fin (s + r) ≃ σ ⊕ Fin r) × (Fin s' → σ ⊕ Fin r)))).image
    fun y => ⟨y.2.1, y.2.2.1, y.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2⟩).subset fun κ h =>
      ⟨⟨κ.e, κ.kind, κ.real, κ.i₀, κ.τ, κ.B⟩,
          ⟨fun l => by have := h.1 l; constructor <;> dsimp only <;> omega, trivial⟩, rfl⟩
end
end Arithmetic.RelativeForm.NumFieldMatrixCond_4
end
namespace Arithmetic.RelativeForm
open BinGauss Variants.PrAxioms.MatFld
/-- 由bounded推出该结论。 -/
theorem arithmeticOne_4 : ArithRelativeFormCond := fun bounded =>
  hrHl elimInl_2
    (spanHr (hsizeCard bounded matrixEq_53) numDen_3 etaleCoordinatesEvalEq cardCardCongr
        etaleCoordinatesInjOn) hspanExistsLinearIndependent
    etaleCoordinatesInjOn (numDen bounded numDen_2 nameEqName evalEqTangent hunitCard
        etaleCoordinatesEvalEq) unfoldHBdef bounded
end Arithmetic.RelativeForm
noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial NumberField APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.One
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
section
variable {F : Type} [Field F] [NumberField F]
/-- 由h₁推出MvPolyAevalCond_2。 -/
private theorem arithmeticOne {σ : Type} {e e' : ℕ} {h h' : ℝ} {t : σ → F}
    (H : MvPolyAevalCond_2 e h t) (he : e ≤ e') (hh : h ≤ h') :
    MvPolyAevalCond_2 e' h' t :=
  let ⟨P, h₁, h₂, h₃, h₄⟩ := H
  ⟨P, h₁, h₂.trans he, fun a => (h₃ a).trans hh, h₄⟩
omit [NumberField F] in
/-- 改写后证明μ.elim恒等式。 -/
private theorem elimEq_32 {Φ : Type} {v : Φ → F} {b : Bool} {μ : Option (Φ × (Bool × Bool → ℤ))}
    {y : F × F × ℤ × ℤ}
    (h : IdealSpanCond v b μ y) (u : Bool × Bool → Fˣ) (h₀ : y.2.1 ≠ 0) : μ.elim 0 (wittVector_13 v u) =
        adjIdeal u b y := by
  refine mul_left_cancel₀ h₀ ((h.spec u).trans ?_)
  rw [adjIdeal, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ h₀, mul_assoc]
  simp
/-- 化简后证明κ.evalE2非零。 -/
private theorem denNeZero2 {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' W : ℕ}
    {κ : EtaleCoord σ s s' r}
    {z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' F} (h : κ.Regular z W) (hx : ∀ l, z.x l ≠ 0) : ∀ i,
        (κ.evalE2 z i).2.1 ≠ 0 := by
  rintro ((((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j))
  exacts [one_ne_zero, one_ne_zero, hx l, one_ne_zero, (h.2.2 _).ne_zero, h.2.1.ne_zero,
      (h.2.2 _).ne_zero, one_ne_zero,
    mul_ne_zero (by split_ifs <;> simp) (h.2.2 _).ne_zero]
end
/-- 由多项式不等式推出该结论。 -/
theorem bGtHc : ArithRelativeFormCond_7 := by
  classical
  rintro logA bGt pderiv11 midAux_2 a G G' ⟨arithmeticAux, up⟩ hM hF F _ _ σ _ _ r 𝓛 c₀ K k δ l y g Q x V A J Λ hr hs
      hk hK hδ hy hl ha hg isInt181
    ⟨γ', _, c', r', ν, hCommuteEqUnits, hc', hr', hq, hN⟩ hJA hH hSphereMem
  obtain ⟨mono, rkEqSm, add, -⟩ := (bGt a).2.2 G arithmeticAux
  obtain ⟨l', e₁, e₂, e₃, e₄⟩ := addEqPow_5 hr (by omega : r ≤ K) hk hl
  have lt : l < 2 ^ l := Nat.lt_two_pow_self
  rw [pow_succ] at ha
  have sec := fun γ Φ ψ 𝓜 𝒩 j I => midAux_2 σ γ Φ ψ
      (Fintype.card σ) r r' K δ l y l' 𝓛 𝓜 𝒩 j I hr hK hy e₁
  have hPowEqLeMulOfPosLeft : l + 10 * K + 10 ≤ K * 2 ^ l * (l + 10 * K + 10) :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have Wa : K * 2 ^ l * (l + 10 * K + 10) ≤ a ^ 3 := by
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  generalize K * 2 ^ l * (l + 10 * K + 10) = W at sec hPowEqLeMulOfPosLeft Wa
  generalize l + 10 * K + 10 = D at sec hPowEqLeMulOfPosLeft e₂ e₃
  have pa : ∀ e ≤ 100, a ^ e ≤ G^[1] g :=
      fun e he => rkEqSm 0 g a e (by omega) (he.trans (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))
  have K1 : K ≤ G^[1] g := le_trans (by rw [pow_one]; omega) (pa 1 (by norm_num))
  have unifIffSr : W ≤ G^[1] g := Wa.trans (pa 3 (by norm_num))
  have n₁ : _ ≤ G^[2] g := (add 1 g K W K1 unifIffSr).1
  have n₂ : _ ≤ G^[2] g := (add 1 g (G g) K le_rfl K1).1
  have n₃ : _ ≤ G^[2] g := (add 1 g W W unifIffSr unifIffSr).1
  have n₄ : _ ≤ G^[3] g := (add 2 g ((W + 1) ^ 2) (K + 1) (by nlinarith) (by omega)).1
  have hSummableEq : G (G^[2] g) = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
  have hValueNeZero_33 : _ ≤ G^[4] g := (add 3 g _ _ le_rfl le_rfl).1
  have hPowEqMono_6 : G^[4] g ≤ G' g := (mono 4 9 g g (by norm_num) le_rfl).trans (up g)
  have hPowEqMono_3 : G^[2] g ≤ G^[3] g := mono 2 3 g g (by norm_num) le_rfl
  clear mono rkEqSm add pa up
  generalize G^[2] g = g₂ at *
  generalize G^[3] g = g₃ at *
  have hValueNonneg_39 : 0 ≤ Λ := by
    obtain ⟨-, -, m, -, h, -⟩ := hN
    exact (modularCard.valueNonneg_7 m).trans h
  have H1 : 1 + Λ ≤ height c₀ + Λ := add_le_add
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _))) le_rfl
  have E₁ : cfAux_2 F ≤ logFinrank (G' g) F := (logA F).1 ▸ ((logA F).2 1).2.2 _ (by omega)
  have E₃ : logFinrank g₃ F ≤ logFinrank (G' g) F := ((logA F).2 g₃).2.2 _ (by omega)
  have E₀ := ((logA F).2 (G' g)).1
  have isUnitLead : ∀ t : ℕ, t ≤ (Q + 2) ^ g₃ * g₃ → t * (height c₀ + Λ + logFinrank (G' g) F) ≤ J :=
      fun t h => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) hJA
    exact_mod_cast h.trans ((Nat.mul_le_mul_left _
        (Nat.lt_pow_self (by omega : 1 < Q + 2)).le).trans
      ((pow_add _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (by omega))))
  have facBd : ∀ t : ℕ, t ≤ (Q + 2) ^ g₃ * g₃ → t * (height c₀ + Λ) ≤ J := fun t h =>
    (mul_le_mul_of_nonneg_left (by linarith) t.cast_nonneg).trans (isUnitLead t h)
  have IsNoetherianRingIsAlgCond : Q + 2 ≤ (Q + 2) ^ g₃ := Nat.le_self_pow (by omega) _
  have HJ : height c₀ + Λ ≤ J := by simpa using facBd 1 (Nat.mul_pos (by omega) (by omega))
  have J0A : 0 ≤ J := by linarith
  obtain ⟨u, infPlace, κ₁, u₁, lamSm, u₃, u₄, u₅⟩ :=
      pderiv11 F σ r r' _ K k D W l' 𝓛 c₀ (Fintype.equivFin σ).symm x V A ν J Λ hr hK hk e₂
    hPowEqLeMulOfPosLeft e₃ isInt181 hN ((mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)).trans
      (isUnitLead _ (le_trans (by rw [mul_assoc, mul_comm (K + 1)]; omega)
          (Nat.le_mul_of_pos_left _ (by omega))))) hH hSphereMem
  rcases hM F σ γ' _ r r' δ g D W l' 𝓛 c₀ (Fintype.equivFin σ).symm c' x V A ν Λ hs
      (by omega) hr' e₂ hPowEqLeMulOfPosLeft Wa hg hCommuteEqUnits hc' hδ isInt181
    hN hq with h | ⟨γ, Φ, ψ, _, _, _, 𝓜, I, c, j, 𝒩, ϑ, v, val, size, sat, hc, mulEqCard, pt, hvAux, hz, all⟩
  · refine arithmeticOne h (by omega) ((le_div_iff₀' (by positivity)).2 ?_)
    have := facBd ((Q + 1) * G g) (Nat.mul_le_mul (by omega) (by omega))
    push_cast at this
    linarith
  choose f₀ hf₀ using fun w => all _ (lamSm _ (.inl ⟨w, rfl⟩))
  choose f₁ hf₁ using fun w => all _ (lamSm _ (.inr ⟨w, rfl⟩))
  obtain ⟨-, -, rep⟩ := mulEqCard F c _ ϑ v sat pt
  rw [hz] at rep
  have existsNeZeroInjective := fun f i => elimEq_32 ((rep f).2.2 i) u (denNeZero2 (rep f).1 isInt181.ne_zero i)
  have mvP4 := fun f => elimEq_32 (rep f).2.1 u (pow_ne_zero _ ((rep f).1.2.2 _).ne_zero)
  have le : G g ≤ g₂ := by omega
  have valLePow : ∀ {ι : Type} {P : MvPolynomial ι ℤ}, BddDegA (G g) P → BddDegA g₂ P := fun h =>
    ⟨h.1.trans le, h.2.trans (Nat.pow_le_pow_right two_pos le)⟩
  have deg : ∀ {p : ℕ} [Fact p.Prime] {ι : Type}
      {P : psIdl (APF.ResGeo.PFC p) fun _ : ι => 2 ^ l + 1},
      P ∈ smDep p _ _ 1 (20 * K * W : ℕ) → P ∈ smDep p _ _ 1 g₂ := fun h =>
    depIffSupp.2 fun b hb => (depIffSupp.1 h b hb).trans (Nat.cast_le.2 (by linarith))
  obtain ⟨v₁, v₂, v₃, hExistsCongr, hClasses, hClasses_3, hClasses_2⟩ := val
  have cs : 𝓛.s ≤ Fintype.card σ := (Fintype.card_fin _).ge.trans (Fintype.card_le_of_embedding 𝓛.e)
  refine arithmeticOne (hF γ Φ _ ψ _ _ 𝓜 I 𝒩.classes (2 ^ l + 1) g₂ Q
      ⟨v₁, v₂, v₃.trans le, valLePow hExistsCongr,
    ⟨hClasses.1.trans le, fun i => valLePow (hClasses.2 i)⟩, fun f => ⟨(hClasses_3 f).1.trans le, fun i => valLePow ((hClasses_3 f).2 i)⟩,
        fun b => valLePow (hClasses_2 b)⟩
    ⟨size.1.trans le, fun f i => ⟨(size.2 f i).1.trans le, fun b μ h =>
        ((size.2 f i).2 b μ h).trans le⟩⟩ hs (Nat.succ_pos _)
    (by omega) (fun p _ hp c hc Ω _ _ T Θ v h₁ h₂ => ?_) F J c _ ϑ v u f₀ f₁ ?_ (fun i => ?_) sat pt
    (fun f => (hvAux f).trans ?_) (fun b => (u₁ b).trans (mul_le_mul_of_nonneg_right ?_ J0A))
        (fun w i => ?_) (fun w i => ?_) ?_)
    (by omega) le_rfl
  · obtain ⟨P, P₁, P₂, P₃⟩ := sec γ Φ ψ 𝓜 𝒩 j I mulEqCard p (by omega) c hc Ω T Θ v h₁ h₂
    exact ⟨P, deg P₁, P₂, fun f => let ⟨R, R₁, R₂⟩ := P₃ f; ⟨R, deg R₁, R₂⟩⟩
  · have := isUnitLead ((Q + 2) ^ g₃) (Nat.le_mul_of_pos_right _ (by omega))
    rw [hSummableEq]
    push_cast at this
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans this
  · have := facBd ((Q + 2) ^ g₃ * G g) (Nat.mul_le_mul_left _ (by omega))
    rw [hSummableEq]
    push_cast at this
    exact (mul_le_mul_of_nonneg_left (hc i) (by positivity)).trans (by rwa [← mul_assoc])
  · have h₂ : (G g * (K + 1) : ℝ) ≤ g₂ := by exact_mod_cast (by linarith : G g * (K + 1) ≤ g₂)
    linarith [mul_le_mul_of_nonneg_left (add_le_add HJ hH) (Nat.cast_nonneg (α := ℝ) (G g)),
        mul_le_mul_of_nonneg_right h₂ J0A]
  · exact_mod_cast (by omega : 6 * K + 1 ≤ g₂)
  · exact (congrArg w (existsNeZeroInjective _ i)).trans_le (hf₀ w ▸ u₃ w i)
  · exact (congrArg w (existsNeZeroInjective _ i)).trans_le (hf₁ w ▸ u₄ w i)
  · have e : ∀ f, 𝒩.classes.mvP4 v u f = _ := mvP4
    have h : Module.finrank ℚ F * J ≤ infinitePlaceMult_2 (𝒩.classes.mvP4 v u) f₀ f₁ := by
      simpa only [infinitePlaceMult_2, e, hf₀, hf₁] using u₅
    exact h.trans (le_mul_of_one_le_left ((mul_nonneg (Nat.cast_nonneg _) J0A).trans h)
        (Nat.one_le_cast.2 (by omega)))
end Arithmetic.RelativeForm
end
noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial NumberField Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.One Arithmetic.One.ArithRelativeFormCond_3
  Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
/-- 改写后证明subst的上界。 -/
private theorem totalDegreeBound_2 {γ ι F : Type} [Field F] (c : γ → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (subst c P).totalDegree ≤ P.totalDegree := by
  rw [subst, aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans
      (le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree hd))
  refine (totalDegree_pow _ _).trans (mul_le_of_le_one_right' ?_)
  rcases i with i | i <;> simp
/-- 用外延性验证该结论。 -/
theorem hgateTotalDegree : ArithRelativeFormCond_3 := by
  intro logA bGt gate F _ _ K k L Q s r 𝓛 c x V A J hk hKStrictBound hs hr hK hs' size isInt181 hJA hsum hSphereMem
  obtain ⟨l, hl⟩ : ∃ l, l = 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1) := ⟨_, rfl⟩
  have le : exLogCard (2 ^ (l + 1)) 8 (2 ^ 2 ^ L) ≤ 2 ^ 2 ^ arithmeticOne_2 K k L :=
    (powLeSize bGt l _ _ (le_trans (by omega) (powBd61 L K l))).trans
      (monotoneTower (le_trans (Nat.le_add_right _ 2) (hl ▸ logBound_6 K k L hk)))
  have gate := gate (2 ^ (l + 1)) F (Fin s) r 𝓛 c K k (2 ^ L) l (2 * L + 4 * K + 40)
      (2 ^ 2 ^ L) Q x V A J 0 hr
    (hs.trans_eq hs'.symm) hk ((congrArg (· + r) (Fintype.card_fin s)).trans_le hK)
    (fun i => (totalDegreeBound_2 _ _).trans (size.2.2 i).1) (hl ▸ powBoundAux_137 K k L hKStrictBound) hl.ge le_rfl
    size isInt181
  generalize exLogCard (2 ^ (l + 1)) 8 (2 ^ 2 ^ L) = E at le gate
  generalize 2 ^ 2 ^ arithmeticOne_2 K k L = κ at le hJA ⊢
  have gEqInl : Function.Surjective 𝓛.e :=
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨𝓛.e.injective, by simp [hs']⟩).2
  have red : ∀ q, MatrixIsSymmHermiteHermiteData x A (Fin.elim0 : Matrix (Fin 0) _ F) q :=
      fun q => ⟨fun j => .inl (𝓛.e j), by
    rw [show A.submatrix id (fun j => Sum.inl (𝓛.e j)) = 1 from Matrix.ext fun i j => isInt181.existsSubmodSpan i j,
        Matrix.det_one]
    exact one_ne_zero, fun b => b.elim0⟩
  obtain ⟨H, H0, deg, coeffs, ev⟩ := gate
      ⟨Empty, inferInstance, Empty.elim, 0, Fin.elim0, by simp, fun j => j.elim, by simp,
    fun b => b.elim0, fun b => b.elim0, fun z => ⟨z ∘ 𝓛.e, 0, fun i => by
      obtain ⟨j, rfl⟩ := gEqInl i
      simp [Matrix.vecMul, dotProduct, isInt181.existsSubmodSpan]⟩, 1, one_ne_zero, by
      have : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
      simp [modularCard.varLocalHeight, this], fun _ => red _, fun _ => red _⟩ (le_trans (by
      have h₀ : 0 ≤ height c := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ =>
        div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _))
      have h₁ := (logA F).2 E
      push_cast
      exact mul_le_mul (pow_le_pow_right₀ (by linarith [Q.cast_nonneg (α := ℝ)]) le)
          (by linarith [h₁.2.2 κ le])
        (by linarith [h₁.1]) (by positivity)) hJA) hsum hSphereMem
  refine ⟨rename 𝓛.e H, fun h => H0 (rename_injective _ 𝓛.e.injective (by rwa [map_zero])),
    (totalDegree_rename_le _ _).trans (deg.trans le), fun α => ?_, by rwa [eval_rename]⟩
  obtain ⟨α, rfl⟩ := Finsupp.mapDomain_surjective gEqInl α
  rw [coeff_rename_mapDomain _ 𝓛.e.injective]
  exact coeffs α
end Arithmetic.RelativeForm
end
end

/- P.M17998 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open AbcStatement (ht)
namespace LangCond_7
variable {k γ ι : Type} [Field k]
/-- 由boundedDegree_2推出BddDegA。 -/
theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : BddDegA g P) :
    BddDegA g' P :=
  (boundedDegree_2 σ σ g g' P P).1 hg hP
/-- 由boundedDegree_2推出BddDegA。 -/
theorem boundedDegreeMvPoly {σ : Type} (i : σ) : BddDegA 1 (X i : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 0 0 0 0).2.2.1 i
/-- 由boundedDegree_2推出BddDegA。 -/
theorem boundedDegreeRename {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) (f : σ → τ) :
    BddDegA g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := boundedDegree_2 σ τ g 0 P 0
  exact h hP f
/-- 由boundedDegree_2推出optionEquivLeft。 -/
theorem optionEquivLeftAux {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : BddDegA g R) :
    NatDegreeBddDegreeCond g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := boundedDegree_2 σ σ g 0 0 0
  exact h R hR
/-- 用归纳法证明求值恒等式。 -/
theorem aevalEq_15 (c : γ → k) (y : ι → k) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (subst c f) = aeval (Sum.elim c y) f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases i with j | j <;> simp
/-- 用归纳法证明求值恒等式。 -/
theorem optionEquivLeftEqAeval_4 (c : γ → k) (y : k) (Q : MvPolynomial (Option γ) ℤ) :
    (optionEquivLeft ℤ γ Q).eval₂ (aeval c).toRingHom y = aeval (fun o => o.elim y c) Q := by
  induction Q using MvPolynomial.induction_on with
  | C n => rw [optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
             aeval_C, aeval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | j <;> simp
/-- 由div_nonneg推出ht非负。 -/
theorem valNonneg2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
/-- 由线性关系推出height至少为一。 -/
theorem oneLeHeight [NumberField k] [Fintype γ] (c : γ → k) : 1 ≤ height c := by
  unfold height
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => valNonneg2 (c j)
  linarith
/-- 由多项式不等式推出乘积的上界。 -/
theorem nLeAdd {b : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond b G) (n : ℕ) : n ≤ G n ∧ b * (n + 1) < G n := by
  have hpowA : (b + n + 2) ^ 2 ≤ arithmeticAux b n :=
    Nat.pow_le_pow_right (by omega) ((by norm_num : 2 ≤ 10 ^ 2).trans
        (Nat.pow_le_pow_left (by omega) 2))
  have hsq : n ≤ (b + n + 2) ^ 2 := (by omega : n ≤ b + n + 2).trans (Nat.le_self_pow two_ne_zero _)
  have hlt : b * (n + 1) < (b + n + 2) ^ 2 := by nlinarith
  exact ⟨hsq.trans (hpowA.trans (hG.2 n)), hlt.trans_le (hpowA.trans (hG.2 n))⟩
/-- 用归纳法证明幂的上界。 -/
theorem bLePow {b : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond b G) (n m : ℕ) : m ≤ G^[n] m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (nLeAdd hG _).1
/-- 用反证法证明ht的上界。 -/
theorem heightLogHeight [NumberField k] {b : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond b G) (oneLeExpExp : Lang.NumFieldPolyCond G)
    (hparA : CharZeroMvPolyCond_4 b G) {d g : ℕ} {𝓛 : IsAlgClosedCharZeroCond_2 (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k}
    (hd : d ≤ b)
    (hsize : 𝓛.CardAbs g) (hst : LamAevalCond 𝓛 c a) (hs : 𝓛.s = 0) (l : Fin d) :
    ht (a l) ≤ G (G (G g)) * height c := by
  have hg : 1 ≤ G g := by
    have hpos : 0 < arithmeticAux b g := by unfold arithmeticAux; positivity
    exact hpos.trans_le (hG.2 g)
  set T := Finset.univ.map 𝓛.e
  have hT : ∀ t : T, False := fun t => by
    obtain ⟨j, -, -⟩ := Finset.mem_map.1 t.2
    exact absurd j.2 (by omega)
  obtain ⟨P, hPb, hP0, hPx⟩ := hparA (G g) k k 𝓛.γ (Fin d) c T 𝓛.R (X (.inr l)) a
    (by simp; omega)
    (fun i => boundedDegree (nLeAdd hG g).1 (hsize.2.1 i))
    (boundedDegree hg (boundedDegreeMvPoly _)) hst
  set e : 𝓛.γ ⊕ Option T → Option 𝓛.γ := Sum.elim some fun _ => none
  have hunique : ∀ f : Option T → k, f = fun _ => f none := by
    intro f; funext o; rcases o with _ | t
    · rfl
    · exact (hT t).elim
  have heval : ∀ y, (optionEquivLeft ℤ 𝓛.γ (rename e P)).eval₂ (aeval c).toRingHom y =
      aeval (Sum.elim c fun _ => y) P := by
    intro y
    have hcomp : (fun o => o.elim y c) ∘ e = Sum.elim c fun _ => y := by
      funext o; rcases o with j | o <;> rfl
    rw [optionEquivLeftEqAeval_4, aeval_rename, hcomp]
  have hsub : ∀ f : Option T → k, aeval f (subst c P) = aeval (Sum.elim c fun _ => f none) P := by
    intro f; rw [aevalEq_15]; conv_lhs => rw [hunique f]
  have hbound := oneLeExpExp (G (G g)) k 𝓛.γ c (a l) _
      (optionEquivLeftAux (boundedDegreeRename hPb e))
    (by
      by_contra hallAux
      push Not at hallAux
      apply hP0
      refine MvPolynomial.funext fun f => ?_
      show aeval f (subst c P) = aeval f 0
      rw [map_zero, hsub, ← heval, Polynomial.eval₂_eq_sum_range]
      simp [hallAux])
    (by rw [heval]; rw [hsub] at hPx; simpa [subst] using hPx)
  simpa [height] using hbound
end LangCond_7
open LangCond_7 in
/-- 由多项式不等式推出LangCond_7。 -/
theorem hstepHsize_2 : LangCond_7 := by
  intro b G G' hstepA oneLeExpExp hparA k _ _ d g 𝓛 c a hd hsize hst hs
  have hG := hstepA.1
  set N := G (G (G g))
  have hH := oneLeHeight c
  have hcoord : ∑ l, ht (a l) ≤ d * (N * height c) := by
    calc ∑ l, ht (a l) ≤ ∑ _l : Fin d, N * height c :=
          Finset.sum_le_sum fun l _ => heightLogHeight hG oneLeExpExp hparA hd hsize hst hs l
      _ = d * (N * height c) := by simp [Finset.sum_const]
  have hconst : d * (N + 1) < G' g := by
    have h1 : d * (N + 1) < G N := ((Nat.mul_le_mul_right _ hd).trans_lt (nLeAdd hG N).2)
    have h4 : G N = G^[4] g := by simp only [N, Function.iterate_succ_apply',
                                    Function.iterate_zero_apply]
    have h9Aux : G^[4] g ≤ G^[9] g := by
      rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
      exact bLePow hG 5 _
    exact h1.trans_le ((h4 ▸ h9Aux).trans (hstepA.2 g))
  have hAddEqHconst : ((d * (N + 1) : ℕ) : ℝ) < G' g := by exact_mod_cast hconst
  have hpos : (0 : ℝ) < height c := by linarith
  calc ∑ l, ht (a l) + d ≤ d * (N * height c) + d * height c := by
        gcongr
        nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    _ = ((d * (N + 1) : ℕ) : ℝ) * height c := by push_cast; ring
    _ < G' g * height c := mul_lt_mul_of_pos_right hAddEqHconst hpos
end Arithmetic.RelativeForm
end
namespace Arithmetic.RelativeForm
open Polynomial NumberField Module Height Height.AdmissibleAbsValues
open AbcStatement (ht)
namespace NumFieldLogHeightCond_6
/-- 清分母后证明ht的上界。 -/
theorem logBound_302 {K : Type} [Field K] [NumberField K] {ι : Type} (s : Finset ι)
    (y : ι → K) (x : K)
    {C : ℝ} (hC : 0 < C) (e : ℕ) (h : mulHeight₁ x ≤ C ^ totalWeight K * ∏ i ∈ s,
        mulHeight₁ (y i) ^ e) :
    ht x ≤ Real.log C + e * ∑ i ∈ s, ht (y i) := by
  have hw : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  have diffExp : Real.log (mulHeight₁ x) ≤ totalWeight K * Real.log C + e * ∑ i ∈ s,
      Real.log (mulHeight₁ (y i)) := by
    have hpos : ∀ i ∈ s, 0 < mulHeight₁ (y i) ^ e := fun i _ => pow_pos (mulHeight₁_pos _) e
    refine (Real.log_le_log (mulHeight₁_pos x) h).trans (le_of_eq ?_)
    rw [Real.log_mul (pow_pos hC _).ne' (Finset.prod_pos hpos).ne', Real.log_pow,
      Real.log_prod (fun i hi => (hpos i hi).ne'), Finset.mul_sum]
    simp only [Real.log_pow]
  have hRkE : ∀ z : K, ht z = Real.log (mulHeight₁ z) / finrank ℚ K := fun z => rfl
  have key : Real.log C + e * ∑ i ∈ s, ht (y i) =
      (totalWeight K * Real.log C + e * ∑ i ∈ s, Real.log (mulHeight₁ (y i))) / finrank ℚ K := by
    simp only [hRkE, totalWeight_eq_finrank, ← Finset.sum_div]
    field_simp
  rw [key, hRkE]
  exact div_le_div_of_nonneg_right diffExp hw.le
end NumFieldLogHeightCond_6
open NumFieldLogHeightCond_6 in
/-- 由多项式不等式推出该结论。 -/
theorem lmulCharpoly_2 : NumFieldFinrankCond_26 := by
  intro k F _ _ _ _ _ d x₀ hd
  classical
  set p : k[X] := (Algebra.lmul k F x₀).charpoly with hp
  have hmonic : p.Monic := LinearMap.charpoly_monic _
  have hdegAux : p.natDegree = d := by rw [hp, LinearMap.charpoly_natDegree, hd]
  have hd0Aux : 0 < d := hd ▸ finrank_pos
  have hcoefA : ∀ l : Fin d, lmulCharpoly k d x₀ l = p.coeff l := fun l => rfl
  have hLog3 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  constructor
  ·
    set a : Fin d → F := fun l => algebraMap k F (lmulCharpoly k d x₀ l) with ha
    have oneLeExpExp : x₀ ^ d + ∑ l, a l * x₀ ^ (l : ℕ) = 0 := by
      have h0 := Algebra.aeval_self_charpoly_lmul (R := k) x₀
      rw [← hp, aeval_eq_sum_range, hdegAux, Finset.sum_range_succ, ← hdegAux, hmonic.coeff_natDegree,
          hdegAux, one_smul,
        ← Fin.sum_univ_eq_sum_range (fun i => p.coeff i • x₀ ^ i)] at h0
      rw [← h0, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Algebra.smul_def]
      rfl
    have hH : mulHeight₁ x₀ ≤ (d : ℝ) ^ totalWeight F * ∏ l ∈ Finset.univ,
        mulHeight₁ (a l) ^ 1 := by
      refine mulHeightLeTotalWeight Finset.univ a x₀ d 1 (Nat.cast_nonneg d) (fun v _ => ?_)
          (fun v hvAux => ?_)
      · simpa only [pow_one] using maxLeRange_2 v hd0Aux a x₀ oneLeExpExp
      · simpa only [pow_one] using maxLeRange_3
            (isNonarchimedean v hvAux) a x₀ oneLeExpExp
    have h := logBound_302 Finset.univ a x₀ (Nat.cast_pos.mpr hd0Aux) 1 hH
    have hinv : ∀ l, ht (a l) = ht (lmulCharpoly k d x₀ l) := fun l => finCasesArithEqEq (algebraMap k F) _
    simp only [hinv, Nat.cast_one, one_mul] at h
    have hLdNonneg : Real.log d ≤ d := (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hd0Aux)).trans
        (by linarith)
    linarith
  ·
    intro e P hP
    set L := p.SplittingField
    have : FiniteDimensional ℚ L := Module.Finite.trans k L
    have : NumberField L := ⟨⟩
    have hsplit : (p.map (algebraMap k L)).Splits := SplittingField.splits p
    set S := (p.map (algebraMap k L)).roots with hS
    have hprodA : p.map (algebraMap k L) = (S.map fun t => X - C t).prod :=
      hsplit.eq_prod_roots_of_monic (hmonic.map _)
    have hcard : Multiset.card S = d := by
      rw [← hdegAux, ← natDegree_map (f := algebraMap k L)]
      exact splits_iff_card_roots.mp hsplit
    set r : Fin S.toList.length → L := S.toList.get with hr
    have hMatrixZModEqZMod : Finset.univ.val.map r = S := by
      rw [Fin.univ_val_map, hr, List.ofFn_get, Multiset.coe_toList]
    have hι : Fintype.card (Fin S.toList.length) = d := by
      rw [Fintype.card_fin, Multiset.length_toList, hcard]
    have hMulHeight_3 : ∀ i, ht (r i) = ht x₀ := fun i => by
      refine isIntegralIsIntegralEq (k := k) x₀ (r i)
          (minpolyAlgebraMap (k := k) x₀ (r i) ?_)
      have hm : r i ∈ S := Multiset.mem_toList.mp (List.get_mem _ _)
      exact (mem_roots (hmonic.map (algebraMap k L)).ne_zero).mp hm
    set y : Fin d → L := fun l => algebraMap k L (lmulCharpoly k d x₀ l) with hy
    have hyS : ∀ l : Fin d, y l = (-1) ^ (d - l) * (Finset.univ.val.map r).esymm (d - l) :=
        fun l => by
      have h := congrArg (fun q : Polynomial L => q.coeff l) hprodA
      simp only [coeff_map] at h
      show algebraMap k L (p.coeff l) = _
      rw [h, Multiset.prod_X_sub_C_coeff S (by rw [hcard]; exact l.2.le), hcard, hMatrixZModEqZMod]
    have habs : ∀ (v : AbsoluteValue L ℝ) (l : Fin d), v (y l) =
        v ((Finset.univ.val.map r).esymm (d - l)) :=
      fun v l => by rw [hyS, v.map_mul, v.map_pow, v.map_neg, v.map_one, one_pow, one_mul]
    set N : ℝ := ∑ m ∈ P.support, ((P.coeff m).natAbs : ℝ) with hN
    have hN2 : max N 1 ≤ 2 ^ e := max_le (by rw [hN]; exact_mod_cast hP.2)
        (one_le_pow₀ (by norm_num))
    have hvalAux : MvPolynomial.aeval y P =
        algebraMap k L (MvPolynomial.aeval (lmulCharpoly k d x₀) P) := by
      exact (MvPolynomial.comp_aeval_apply (lmulCharpoly k d x₀) (algebraMap k L).toIntAlgHom P).symm
    have hH : mulHeight₁ (MvPolynomial.aeval y P) ≤ (max N 1 * 2 ^ (d * e)) ^ totalWeight L *
        ∏ i ∈ Finset.univ, mulHeight₁ (r i) ^ e := by
      refine mulHeightLeTotalWeight Finset.univ r _ _ e (by positivity) (fun v _ => ?_)
          (fun v hvAux => ?_)
      · have hB : ∀ l, max (v (y l)) 1 ≤ 2 ^ d * ∏ i, max (v (r i)) 1 := fun l => by
          have h := maxLeCard v r (d - l)
          rw [hι] at h
          rw [habs]
          exact h
        have hB1 : (1 : ℝ) ≤ 2 ^ d * ∏ i, max (v (r i)) 1 := by
          have h1 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
          have h2 : (1 : ℝ) ≤ ∏ i, max (v (r i)) 1 :=
              Finset.one_le_prod₀ fun i _ => le_max_right _ _
          nlinarith
        refine (maxBound_9 v P hP.1 y _ hB1 hB).trans (le_of_eq ?_)
        rw [mul_pow, ← pow_mul, Finset.prod_pow, mul_assoc]
      · have hna := isNonarchimedean v hvAux
        have hB : ∀ l, max (v (y l)) 1 ≤ ∏ i, max (v (r i)) 1 := fun l => by
          rw [habs]
          exact maxBound_16 hna r _
        have hB1 : (1 : ℝ) ≤ ∏ i, max (v (r i)) 1 := Finset.one_le_prod₀ fun i _ => le_max_right _ _
        refine (maxBound_10 hna P hP.1 y _ hB1 hB).trans (le_of_eq ?_)
        rw [Finset.prod_pow]
    have h := logBound_302 Finset.univ r _ (by positivity) e hH
    rw [hvalAux, finCasesArithEqEq] at h
    simp only [hMulHeight_3, Finset.sum_const, Finset.card_univ, hι, nsmul_eq_mul] at h
    have hLogDistinct : Real.log (max N 1 * 2 ^ (d * e)) ≤ e + d * e := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have h1 : Real.log (max N 1) ≤ e * Real.log 2 := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hN2
      push_cast
      nlinarith [Real.log_pos (one_lt_two : (1 : ℝ) < 2), (Nat.cast_nonneg e : (0 : ℝ) ≤ e),
        mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
    have hd1Aux : (1 : ℝ) ≤ d := by exact_mod_cast hd0Aux
    have hRkE : 0 ≤ ht x₀ := div_nonneg (zero_le_logHeight₁ x₀) (Nat.cast_nonneg _)
    have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    nlinarith [mul_nonneg he hRkE, mul_nonneg (mul_nonneg he hRkE) (by linarith : (0 : ℝ) ≤ d - 1),
      mul_nonneg he (by nlinarith : (0 : ℝ) ≤ (d : ℝ) ^ 2 - d),
          mul_nonneg (mul_nonneg he hRkE) (by linarith : (0 : ℝ) ≤ d)]
end Arithmetic.RelativeForm
namespace Arithmetic.RelativeForm
/-- 由ι'推出NumFieldMatrixCond_3。 -/
theorem leTransMulLeMulOfNonnegLeft : NumFieldMatrixCond_3 := by
  intro k σ ι ι' _ _ _ _ f x V g g' hg ⟨S, o, o', hS, hsum, hC⟩
  refine ⟨S, o, o', hS, le_trans (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)) hsum,
      fun C hdetAux => ⟨?_, ?_⟩⟩
  · intro w hw
    refine (hC C hdetAux).1 w fun a => ?_
    obtain ⟨c, hc, hl⟩ := hw a
    exact ⟨c, hc, fun l => hl (f l)⟩
  · intro w hw
    exact (hC C hdetAux).2 w fun a l => hw a (f l)
end Arithmetic.RelativeForm
end

/- P.M27795 -/
/- 在正特征下逐步消去多项式变量。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open APF APF.PPM.WCP Arithmetic.V
section wittVector_133
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {κ S : Type} [CommRing S]
  [Algebra K S]
omit [CharP K p] in
variable (p K) in
/-- 逐点定义submodAux_407。 -/
private def submodAux_407 (n : ℕ) (r : κ → WittVector p S) (w : ℝ) : Submodule K S :=
  (smDep2 p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap
omit [CharP K p] in
/-- 改写后证明乘积的上界。 -/
private theorem submodBound_48 (n : ℕ) (r : κ → WittVector p S) (w w' : ℝ) :
    submodAux_407 p K n r w * submodAux_407 p K n r w' ≤ submodAux_407 p K n r (w + w') := by
  rw [Submodule.mul_le]
  rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
  exact ⟨P * Q, mulDep3 hP hQ, by simp⟩
/-- 改写后证明属于submodAux_407。 -/
private theorem submodMembership_79 (hL : UniformlyEncardCond.PrimeCharPCond_2) (n : ℕ) (r : κ → WittVector p S)
    (u : WittVector p S) :
    (1 : S) ∈ submodAux_407 p K n r 0 * UniformlyEncardCond.submodAux_17 p K n (fun _ : Unit => u) 0 := by
  rw [← mul_one (1 : S)]
  refine Submodule.mul_mem_mul ⟨1, ?_, by simp⟩ (hL p K n Unit S fun _ => u).2.1
  rw [← MvPolynomial.C_1]
  exact Arithmetic.submoduleMatrix.ConstSaturation.depMembership_19 1 1
/-- 改写后证明属于submodAux_407。 -/
private theorem mulMemSubmod_12 (hL : UniformlyEncardCond.PrimeCharPCond_2) (n : ℕ) (r : κ → WittVector p S)
    (u : WittVector p S)
    {w w' : ℝ} {s t : S} (hs : s ∈ submodAux_407 p K n r w * UniformlyEncardCond.submodAux_17 p K n (fun _ : Unit => u) w)
    (ht : t ∈ submodAux_407 p K n r w' * UniformlyEncardCond.submodAux_17 p K n (fun _ : Unit => u) w') :
    s * t ∈ submodAux_407 p K n r (w + w') * UniformlyEncardCond.submodAux_17 p K n (fun _ : Unit => u) (w + w') := by
  have h := Submodule.mul_mem_mul hs ht
  rw [mul_mul_mul_comm] at h
  refine mul_le_mul' (submodBound_48 n r w w') ?_ h
  rw [Submodule.mul_le]
  intro y hy z hz
  exact (hL p K n Unit S fun _ => u).2.2.1 w w' y z hy hz
/-- 用归纳法证明属于submodAux_407。 -/
private theorem powMemSubmod_13 (hL : UniformlyEncardCond.PrimeCharPCond_2) (n : ℕ) (r : κ → WittVector p S)
    (u : WittVector p S)
    {w : ℝ} {s : S} (hs : s ∈ submodAux_407 p K n r w * UniformlyEncardCond.submodAux_17 p K n (fun _ : Unit => u) w)
    (e : ℕ) :
    s ^ e ∈ submodAux_407 p K n r (e * w) * UniformlyEncardCond.submodAux_17 p K n (fun _ : Unit => u) (e * w) := by
  induction e with
  | zero => simpa using submodMembership_79 hL n r u
  | succ e ih =>
    rw [pow_succ]
    have h := mulMemSubmod_12 hL n r u ih hs
    rwa [show (e : ℝ) * w + w = ((e + 1 : ℕ) : ℝ) * w by push_cast; ring] at h
omit [CharP K p] in
/-- 由整数约束推出系数恒等式。 -/
private theorem coeffEqMvPoly_4 (r : κ → WittVector p S) (u : WittVector p S) (i : κ) {m j : ℕ}
    (hj : j ≤ m) :
    (r i * u).coeff j = MvPolynomial.eval₂Hom (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : inrE (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      ((aevalId p (fun _ : κ => m + 1) (submoduleMatrix.RationalPointAux.MatCoeffCarrier K (m + 1) Unit) i *
        WittVector.map MvPolynomial.C (aevalId p (fun _ : Unit => m + 1) K ())).coeff j) := by
  have hY : ∀ k ≤ m, (r i).coeff k = (WittVector.map (MvPolynomial.eval₂Hom
      (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : inrE (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2))
      (aevalId p (fun _ : κ => m + 1) (submoduleMatrix.RationalPointAux.MatCoeffCarrier K (m + 1) Unit) i)).coeff k := by
    intro k hk
    have hk' : k < m + 1 := by omega
    rw [WittVector.map_coeff]
    simp only [aevalId, WittVector.coeff_mk, hk', ↓reduceDIte]
    exact (MvPolynomial.eval₂Hom_X' (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : inrE (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
          (⟨(i, k), hk'⟩ : inrE fun _ : κ => m + 1)).symm
  have hU : ∀ k ≤ m, u.coeff k = (WittVector.map (MvPolynomial.eval₂Hom
      (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : inrE (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2))
      (WittVector.map MvPolynomial.C (aevalId p (fun _ : Unit => m + 1) K ()))).coeff k := by
    intro k hk
    have hk' : k < m + 1 := by omega
    rw [WittVector.map_coeff, WittVector.map_coeff, MvPolynomial.eval₂Hom_C]
    simp only [aevalId, WittVector.coeff_mk, hk', ↓reduceDIte]
    exact (MvPolynomial.aeval_X (R := K) (fun v : inrE (fun _ : Unit => m + 1) => u.coeff v.1.2)
      (⟨((), k), hk'⟩ : inrE fun _ : Unit => m + 1)).symm
  rw [← WittVector.map_coeff, map_mul]
  refine WVD.wittIffCoeff.1 ?_ j hj
  rw [map_mul, map_mul, WVD.wittIffCoeff.2 hY, WVD.wittIffCoeff.2 hU]
omit [CharP K p] in
/-- 由整数约束推出属于submodAux_407。 -/
private theorem coeffMemDep {n : ℕ} (r : κ → WittVector p S) (u : WittVector p S) (i : κ) {j : ℕ}
    (hj : j < n) :
    (r i * u).coeff j ∈ submodAux_407 p K n r ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) *
      UniformlyEncardCond.submodAux_17 p K n (fun _ : Unit => u) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have hZImpl : ∀ k < m + 1, (aevalId p (fun _ : Unit => m + 1) K ()).coeff k ∈
      smDep p _ K 1 (1 * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1))) := by
    intro k hk
    simp only [aevalId, WittVector.coeff_mk, hk, ↓reduceDIte]
    refine depIffSupp.2 fun a ha => le_of_eq ?_
    rw [depIffSupp2.1 (Arithmetic.submoduleMatrix.ConstSaturation.depMembership_12 (p := p) (K := K) _) a ha]
    simp only [natBd]
    ring
  have h1 := (Arithmetic.submoduleMatrix.ConstSaturation.depGtAevalEq (p := p) (K := K) (dep := fun _ : Unit => m + 1)
      (κ := κ) (m + 1) m 1
    (1 * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (Arithmetic.submoduleMatrix.ConstSaturation.wittVectorGt_5 m (inrE fun _ : κ => m + 1) 1 1 _ hZImpl) j hj'
  have h2 := (Arithmetic.submoduleMatrix.ConstSaturation.depGtAevalEq_2 (p := p) (K := submoduleMatrix.RationalPointAux.MatCoeffCarrier K (m + 1) Unit)
      (m + 1) m i).mul
    (Arithmetic.submoduleMatrix.ConstSaturation.depWittVector (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1))
      (aevalId p (fun _ : Unit => m + 1) K ())) j hj'
  have e1 : 1 * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * ((((0 : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  have e2 : (p : ℝ) / (p : ℝ) ^ (m + 1) * ((((1 : ℤ) + 0) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  rw [Arithmetic.submoduleMatrix.ConstSaturation.depIff_3, e2] at h2
  have h1Impl := Arithmetic.submoduleMatrix.ConstSaturation.depIffCoeff.1 h1
  rw [e1] at h1Impl
  rw [coeffEqMvPoly_4 (K := K) r u i hj', MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine Submodule.mul_mem_mul_rev ⟨MvPolynomial.monomial a 1, depIffSupp2.2 fun b hb => ?_, ?_⟩
      ⟨_, h1Impl a, rfl⟩
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact depIffSupp2.1 h2 a ha
  · change MvPolynomial.aeval (fun v : inrE (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (MvPolynomial.monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl
/-- 用归纳法证明属于submodAux_407。 -/
private theorem depMemFinsupp (hL : UniformlyEncardCond.PrimeCharPCond_2) {n : ℕ} (r : κ → WittVector p S)
    (u : WittVector p S)
    (a : ProjH fun _ : κ => n) :
    ev K (fun _ : κ => n) (fun i => r i * u) (MvPolynomial.monomial a 1) ∈
      submodAux_407 p K n r (idlEqP p 1 a) * UniformlyEncardCond.submodAux_17 p K n (fun _ : Unit => u) (idlEqP p 1 a) := by
  classical
  induction a using Finsupp.induction with
  | zero => simpa [idlEqP] using submodMembership_79 hL n r u
  | single_add v e f _ _ ih =>
    rw [← one_mul (1 : K), ← MvPolynomial.monomial_mul_monomial, map_mul]
    have hvAux : ev K (fun _ : κ => n) (fun i => r i * u)
        (MvPolynomial.monomial (Finsupp.single v e) 1) =
        (r v.1.1 * u).coeff v.1.2 ^ e := by
      rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
      change MvPolynomial.aeval (fun v : inrE (fun _ : κ => n) => (r v.1.1 * u).coeff v.1.2)
          (MvPolynomial.X v) ^ e = _
      rw [MvPolynomial.aeval_X]
    have h := mulMemSubmod_12 hL n r u (powMemSubmod_13 hL n r u (coeffMemDep r u v.1.1 v.2) e) ih
    rw [hvAux]
    have hd : idlEqP p 1 (Finsupp.single v e + f) =
        e * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n) + idlEqP p 1 f := by
      simp [idlEqP, Finsupp.weight_single, natBd]
    rwa [hd]
end wittVector_133
/-- 改写后证明乘积的上界。 -/
theorem mulLeAdd_10 (hL : UniformlyEncardCond.PrimeCharPCond_2) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η κ S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (r : κ → WittVector p S)
    (u : WittVector p S)
    {c : ℕ} (hu : UniformlyEncardCond.OfEquivEquivCond p K n x c u) (k : ℕ) :
    submodAux_57 p K n k (fun i => r i * u) ≤
        submodAux_57 p K n k r * UniformlyEncardCond.submodAux_17 p K n x ((c * k : ℕ) : ℝ) := by
  classical
  have hB : ∀ d : ℝ, d ≤ k →
      UniformlyEncardCond.submodAux_17 p K n (fun _ : Unit => u) d ≤ UniformlyEncardCond.submodAux_17 p K n x ((c * k : ℕ) : ℝ) := by
    intro d hd
    refine ((hL p K n Unit S fun _ => u).1 hd).trans ?_
    have h := (hL p K n η S x).2.2.2.2.2.2.2 Unit (fun _ => u) c k fun _ => hu
    simpa [Nat.cast_mul] using h
  have hA : ∀ d : ℝ, 1 ≤ d → d ≤ k → submodAux_407 p K n r d ≤ submodAux_57 p K n k r := by
    intro d h1 h2
    refine Submodule.map_mono fun P hP => ⟨depIffSupp3.2 fun a ha => ?_, depIffSupp.2 fun a ha => ?_⟩
    · rw [depIffSupp2.1 hP a ha]; exact h1
    · rw [depIffSupp2.1 hP a ha]; exact h2
  rintro _ ⟨P, hP, rfl⟩
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : MvPolynomial.monomial a (P.coeff a) = P.coeff a • MvPolynomial.monomial a (1 : K) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  have ha1Aux := depIffSupp3.1 hP.1 a ha
  have ha2Aux := depIffSupp.1 hP.2 a ha
  exact Submodule.smul_mem _ _ (mul_le_mul' (hA _ ha1Aux ha2Aux) (hB _ ha2Aux) (depMemFinsupp hL r u a))
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open APF APF.PPM.WCP MvPolynomial Arithmetic.V Arithmetic.submoduleMatrix.RationalPointAux
open Arithmetic.V.DegreeOneTransfer (specialize XEqGetCond LeadInlCarrier InrInlCarrier)
open Arithmetic.V.EffectiveForm (BddDegA)
open APF.ResGeo (PFC)
open Fintype (card)
open Arithmetic.AllDegreesForm
open Arithmetic.V.DegreeOneTransfer.DenCofCond (grpOverInr coeffEq_9 submodDepMembership submodDepMembership_2
  qMemDep pMemSubmodDep)
variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ]
/-- 用幂运算定义coeffAux_14。 -/
def coeffAux_14 (p : ℕ) (n : ℕ) {S : Type} [CommRing S] (w : WittVector p S) : S :=
  w.coeff 0 ^ p ^ (n - 1)
/-- 定义inlInr_82的取值规则。 -/
private def inlInr_82 (j : μ) (f : φ) (b : Bool) :
    Option ζ → ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × InrInlCarrier ζ φ)
  | none => .inl (.inr (j, .inl (f, if b then 1 else 0)))
  | some i => .inr (j, some (f, b, i))
omit [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] in
/-- 由inlInr_82推出Function.Injective。 -/
private theorem injectiveInlInr_2 (j : μ) (f : φ) (b : Bool) :
    Function.Injective (inlInr_82 (ι := ι) (ζ := ζ) j f b) := by
  rintro (_ | a) (_ | c) h <;> simp_all [inlInr_82]
/-- 以求和定义sub85。 -/
private def sub85 (p : ℕ) [Fact p.Prime] (n : ℕ) (j : μ) (c : Fin 4) (b : Bool)
    (R' : φ → MatCoeffCarrier (PFC p) n (Option ζ)) :
    MatCoeffCarrier (PFC p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × InrInlCarrier ζ φ) :=
  ∑ f, grpOverInr p (PFC p) n (.inl (.inr (j, .inl (f, c)))) * pull p (PFC p) n
      (inlInr_82 j f b) (R' f)
/-- 逐点验证所需的P存在。 -/
theorem wittVectorEqCoeff_17 (relativeFormAvoidsCenters : WittTaylorExpansion.PrimeCharPCond_8) (p : ℕ) [Fact p.Prime] (n k : ℕ) (hn : 0 < n) (j : μ)
    (R : φ → MatCoeffCarrier (PFC p) n ζ) (hR : ∀ f, R f ∈ smDep p _ _ 1 k)
    (τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × InrInlCarrier ζ φ → ℝ) (s s' : ℝ)
    (hτ : 0 ≤ s ∧ ∀ f, τ (.inl (.inr (j, .inl (f, 1)))) ≤ s ∧
        τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' ∧
      ∀ i, τ (.inr (j, some (f, true, i))) ≤ s) :
    ∃ P Q : MatCoeffCarrier (PFC p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × InrInlCarrier ζ φ),
      P ∈ smDep p _ _ τ (τ (.inl (.inr (j, .inr 1))) + s' + (n * k : ℕ) * s) ∧
      P ∈ smDep p _ _ 1 ((n * k + 2 : ℕ) : ℝ) ∧ Q ∈ smDep p _ _ 1 ((n * k + 2 : ℕ) : ℝ) ∧
      ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] [CharP S p] (x : Pt p ((Option ι ⊕ μ ×
          (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × InrInlCarrier ζ φ) S) (Z : φ → ζ → WittVector p S),
        (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) =
            x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
        ev (PFC p) _ x P = coeffAux_14 p n (x (.inl (.inr (j, .inr 1)))) * ∑ f,
            coeffAux_14 p n (x (.inl (.inr (j, .inl (f, 2))))) *
            coeffAux_14 p n (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) * ev (PFC p) _ (Z f) (R f) ∧
        ev (PFC p) _ x Q = ∑ f, coeffAux_14 p n (x (.inl (.inr (j, .inl (f, 3))))) *
            coeffAux_14 p n (x (.inl (.inr (j, .inl (f, 0))))) ^ (n * k) * ev (PFC p) _ (Z f) (R f) +
          coeffAux_14 p n (x (.inr (j, none))) * ∑ f, coeffAux_14 p n (x (.inl (.inr (j, .inl (f, 2))))) *
            coeffAux_14 p n (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) * ev (PFC p) _ (Z f) (R f) := by
  have hpf : InjectiveSubmodDepCond p (PFC p) n := Arithmetic.submoduleMatrix.ConstSaturation.primeCharP_2 p (PFC p) n
  choose R' hR' using fun f => relativeFormAvoidsCenters p (PFC p) ζ n k (R f) hn (hR f)
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpull1 : ∀ f b, pull p (PFC p) n (inlInr_82 (ι := ι) j f b) (R' f) ∈ smDep p _ _ 1
      ((n * k : ℕ) : ℝ) :=
    fun f b => (hpf _ (injectiveInlInr_2 j f b)).1 1 _ _ (by
      rw [Pi.one_comp]; exact SuppWt.qDep (hR' f).1)
  have hInrMembership : ∀ c b, sub85 (ι := ι) p n j c b R' ∈ smDep p _ _ 1 (1 + ((n * k : ℕ) : ℝ)) :=
      fun c b =>
    Submodule.sum_mem _ fun f _ => mulDep (submodDepMembership_2 hn _) (hpull1 f b)
  have hPullMembership : ∀ f, pull p (PFC p) n (inlInr_82 (ι := ι) j f true) (R' f) ∈
      smDep p _ _ τ (s * ((n * k : ℕ) : ℝ)) :=
    fun f => (hpf _ (injectiveInlInr_2 j f true)).1 τ _ _ (pMemSubmodDep (fun o => by
      cases o with
      | none => simpa [inlInr_82] using (hτ.2 f).1
      | some i => exact (hτ.2 f).2.2 i) (hR' f).1)
  have hvalAux : ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] [CharP S p]
      (x : Pt p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × InrInlCarrier ζ φ) S)
      (Z : φ → ζ → WittVector p S),
      (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) =
          x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
      ∀ f b, ev (PFC p) _ x (pull p (PFC p) n (inlInr_82 j f b) (R' f)) =
        coeffAux_14 p n (x (.inl (.inr (j, .inl (f, if b then 1 else 0))))) ^ (n * k) * ev (PFC p) _ (Z f)
            (R f) := by
    intro S _ _ _ x Z hx f b
    rw [(hpf _ (injectiveInlInr_2 j f b)).2.2.1 S x]
    have he : x ∘ inlInr_82 j f b =
        fun o : Option ζ => o.elim 1 (Z f) * x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) := by
      funext o
      cases o with
      | none => simp [inlInr_82]
      | some i => simp only [Function.comp_apply, inlInr_82, Option.elim_some]; rw [hx, mul_comm]
    rw [he, (hR' f).2 S _ (Z f)]
    rfl
  have hEquivPerm : ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] [CharP S p]
      (x : Pt p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × InrInlCarrier ζ φ) S)
      (Z : φ → ζ → WittVector p S),
      (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) =
          x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
      ∀ c b, ev (PFC p) _ x (sub85 p n j c b R') = ∑ f,
          coeffAux_14 p n (x (.inl (.inr (j, .inl (f, c))))) *
        coeffAux_14 p n (x (.inl (.inr (j, .inl (f, if b then 1 else 0))))) ^ (n * k) * ev (PFC p) _ (Z f)
            (R f) := by
    intro S _ _ _ x Z hx c b
    simp only [sub85, map_sum, map_mul, coeffEq_9 hn, hvalAux S x Z hx, mul_assoc]
    rfl
  refine ⟨grpOverInr p (PFC p) n (.inl (.inr (j, .inr 1))) * sub85 p n j 2 true R',
    sub85 p n j 3 false R' + grpOverInr p (PFC p) n (.inr (j, none)) * sub85 p n j 2 true R', ?_,
        ?_, ?_, ?_⟩
  · refine qMemDep (mulDep (submodDepMembership hn τ _) (Submodule.sum_mem _ fun f _ =>
      mulDep (qMemDep (submodDepMembership hn τ _) (hτ.2 f).2.1) (hPullMembership f))) (le_of_eq ?_)
    ring
  · exact qMemDep (mulDep (submodDepMembership_2 hn _) (hInrMembership 2 true)) (by push_cast; linarith)
  · exact add_mem (qMemDep (hInrMembership 3 false) (by push_cast; linarith))
      (qMemDep (mulDep (submodDepMembership_2 hn _) (hInrMembership 2 true)) (by push_cast; linarith))
  · intro S _ _ _ x Z hx
    have h1 := hEquivPerm S x Z hx 2 true
    have h0 := hEquivPerm S x Z hx 3 false
    simp only [↓reduceIte, Bool.false_eq_true] at h1 h0
    refine ⟨?_, ?_⟩
    · rw [map_mul, coeffEq_9 hn, h1]
      rfl
    · rw [map_add, map_mul, coeffEq_9 hn, h1, h0]
      rfl
end Arithmetic.FixedDegree
end
end

/- P.M04966 -/
/- 在正特征下逐步消去多项式变量。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open APF APF.PPM.WCP MvPolynomial Arithmetic.V Arithmetic.submoduleMatrix.RationalPointAux
open Arithmetic.V.DegreeOneTransfer (specialize XEqGetCond LeadInlCarrier InrInlCarrier inrInl_2)
open Arithmetic.V.DegreeOneTransfer.DenCofCond (wittVector_19 wittVectorEqCoeff_2 derivationEq_4 coeffEq_9 qMemDep)
open Arithmetic.V.EffectiveForm (BddDegA)
open APF.ResGeo (PFC)
open Fintype (card)
open Arithmetic.AllDegreesForm
/-- 由整数约束推出乘积的上界。 -/
private lemma addLePow_23 {g n k c k' : ℕ} (hn : n ≤ g) (hk : k ≤ g) (hc : c ≤ g)
    (hk' : (g + 2) ^ 20 ≤ k') :
    g + n * k + (1 + c * g) ≤ (g + 2) ^ 3 ∧ 2 + n * k ≤ (g + 2) ^ 3 ∧
      2 * (g + 2) ^ 3 + 2 * (g + 2) ^ 8 ≤ (g + 2) ^ 12 ∧ (g + 2) ^ 3 ≤ k' ∧ n * k + 2 ≤ k' := by
  have hnk : n * k ≤ g * g := Nat.mul_le_mul hn hk
  have hcg : c * g ≤ g * g := Nat.mul_le_mul_right _ hc
  have h3 : (g + 2) ^ 3 = g * g * g + 6 * (g * g) + 12 * g + 8 := by ring
  have coreCond_54 : (g + 2) ^ 3 ≤ (g + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have exp148 : 16 ≤ (g + 2) ^ 4 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (show 2 ≤ g + 2 by omega) 4)
  have memComplSingletonIff : (g + 2) ^ 3 ≤ k' := le_trans (Nat.pow_le_pow_right (by omega) (by norm_num)) hk'
  refine ⟨by omega, by omega, ?_, memComplSingletonIff, by omega⟩
  calc 2 * (g + 2) ^ 3 + 2 * (g + 2) ^ 8 ≤ 16 * (g + 2) ^ 8 := by omega
    _ ≤ (g + 2) ^ 4 * (g + 2) ^ 8 := Nat.mul_le_mul_right _ exp148
    _ = (g + 2) ^ 12 := by ring
/-- 整理多项式得和式恒等式。 -/
private lemma qEqCof {φ S : Type} [Fintype φ] [DecidableEq φ] [CommRing S] {A : ℕ}
    {q d e M U mu cof x0 den zMod_273 sub4 elimTraceEnd_5 : S} {y g n0 n1 b v ρ π : φ → S}
    (hde : d * e = 1) (hvb : ∀ f, v f * b f = 1) (hDenEqOne : den * zMod_273 = 1)
    (hq : ∀ f, q = e * b f * ρ f + π f)
    (hidAux : den * ∏ f, b f =
      cof * x0 ^ A * M * ∑ f, y f * n1 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f')
    (hM : M * ∑ f, y f * n1 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f' =
      U * (∑ f, g f * n0 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f' +
        mu * ∑ f, y f * n1 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f'))
    (hP : sub4 = M * ∑ f, y f * n1 f ^ A * ρ f)
    (hQ : elimTraceEnd_5 = ∑ f, g f * n0 f ^ A * ρ f + mu * ∑ f, y f * n1 f ^ A * ρ f) :
    q = sub4 * (cof * x0 ^ A * zMod_273) + ∑ f, π f * (cof * x0 ^ A * zMod_273 * M * y f * n1 f ^ A * d * v f) ∧
      sub4 - U * elimTraceEnd_5 =
        -∑ f, π f * (d * v f * (M * y f * n1 f ^ A - U * g f * n0 f ^ A - U * mu * y f * n1
            f ^ A)) := by
  have hρ : ∀ f, ρ f = d * v f * (q - π f) := fun f => by
    linear_combination (-(d * v f)) * hq f - ρ f * (v f * b f) * hde - ρ f * hvb f
  have hV : ∀ a : φ → S, (∑ f, a f * ∏ f' ∈ Finset.univ.erase f, b f') * ∏ f, v f = ∑ f,
      a f * v f := by
    intro a
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    have h1 : (∏ f' ∈ Finset.univ.erase f, b f') * ∏ f' ∈ Finset.univ.erase f, v f' = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun f' _ => by rw [mul_comm]; exact hvb f'
    rw [← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ f)]
    linear_combination (a f * v f) * h1
  have hbasisAux : (∏ f, b f) * ∏ f, v f = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun f _ => by rw [mul_comm]; exact hvb f
  have h2 := hV fun f => y f * n1 f ^ A * d
  have h3 := hV fun f => g f * n0 f ^ A * d
  simp only [mul_assoc] at h2 h3
  have hs : ∀ a : φ → S, ∑ f, a f * ρ f = q * ∑ f, a f * (d * v f) - ∑ f,
      π f * (a f * (d * v f)) := by
    intro a
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ => by rw [hρ f]; ring
  have hsy := hs fun f => y f * n1 f ^ A
  have hsg := hs fun f => g f * n0 f ^ A
  have primrecSuccPoly : ∑ f, π f * (cof * x0 ^ A * zMod_273 * M * y f * n1 f ^ A * d * v f) =
      cof * x0 ^ A * zMod_273 * M * ∑ f, π f * (y f * n1 f ^ A * (d * v f)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
  have hAsIdealNotMem : ∑ f, π f * (d * v f * (M * y f * n1 f ^ A - U * g f * n0 f ^ A - U * mu * y f * n1
      f ^ A)) =
      M * ∑ f, π f * (y f * n1 f ^ A * (d * v f)) - U * ∑ f, π f * (g f * n0 f ^ A * (d * v f)) -
        U * mu * ∑ f, π f * (y f * n1 f ^ A * (d * v f)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [primrecSuccPoly, hAsIdealNotMem]
  simp only [mul_assoc] at hsy hsg hidAux hM hP hQ h2 h3 ⊢
  constructor
  · linear_combination (-(cof * (x0 ^ A * zMod_273))) * hP - cof * (x0 ^ A * (zMod_273 * M)) * hsy +
      q * (cof * (x0 ^ A * (zMod_273 * M))) * h2 + q * zMod_273 * (∏ f, v f) * hidAux -
      q * (∏ f, b f) * (∏ f, v f) * hDenEqOne - q * hbasisAux
  · linear_combination hP + M * hsy - U * hQ - U * hsg - U * mu * hsy +
      q * (-M * h2 + U * h3 + U * mu * h2 + (∏ f, v f) * hM)
section genAux
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {η S : Type} [CommRing S] [Algebra (PFC p) S] [CharP S p]
  (y : η → WittVector p S)
/-- 清分母后证明属于submodAux_17。 -/
private lemma wittVectorMemSubmod_2 (hn : 0 < n) {c : ℝ} {w : WittVector p S}
    (hw : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y c w) :
    wittVector_19 p n S w ∈ UniformlyEncardCond.submodAux_17 p (PFC p) n y c := by
  have h := UniformlyEncardCond.powMemMul p (PFC p) n y (hw 0 hn) (p ^ (n - 1))
  rw [wittVectorEqCoeff_2]
  convert h using 2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [Nat.add_sub_cancel, zero_add, pow_one]
  push_cast
  field_simp
  ring
/-- 改写后证明属于submodAux_17。 -/
private lemma wittVectorMemSubmod (w : WittVector p (PFC p)) :
    wittVector_19 p n S (WittVector.map (algebraMap (PFC p) S) w) ∈ UniformlyEncardCond.submodAux_17 p (PFC p) n y 0 := by
  rw [wittVectorEqCoeff_2, WittVector.map_coeff, ← map_pow]
  exact UniformlyEncardCond.algebraMapMemSubmod_2 p (PFC p) n y _
omit [Algebra (PFC p) S] in
/-- 改写后证明wittVector_19恒等式。 -/
private lemma wittVectorEqEval_2 {γ σ : Type} (c : γ → WittVector p S) (z : σ → WittVector p S)
    (F : MvPolynomial (γ ⊕ σ) ℤ) :
    wittVector_19 p n S (derivationAux_2 c z F) = eval₂ (Int.castRingHom S)
        (fun a => wittVector_19 p n S (Sum.elim c z a)) F := by
  rw [derivationAux_2, ← RingHom.comp_apply, comp_eval₂Hom, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _
omit [CharP S p] in
/-- 改写后证明属于submodAux_17。 -/
private lemma evalMemSubmod_2 {σ : Type} (v : σ → S) (hvAux : ∀ a, v a ∈ UniformlyEncardCond.submodAux_17 p (PFC p) n y 1)
    (F : MvPolynomial σ ℤ) {g : ℕ} (hF : F.totalDegree ≤ g) :
    eval₂ (Int.castRingHom S) v F ∈ UniformlyEncardCond.submodAux_17 p (PFC p) n y g := by
  have h : eval₂ (Int.castRingHom S) v F = aeval v (map (Int.castRingHom (PFC p)) F) := by
    rw [aeval_def, eval₂_map]
    congr 1
    exact RingHom.ext_int _ _
  rw [h]
  refine UniformlyEncardCond.mvPolyMemSubmod p (PFC p) n y v (fun _ => 1) hvAux _ fun d hd => ?_
  have hdegAux : d.degree ≤ g := (le_totalDegree (support_map_subset _ _ hd)).trans hF
  have hw : Finsupp.weight (fun _ : σ => (1 : ℝ)) d = (d.degree : ℝ) := by
    rw [Finsupp.degree_eq_weight_one]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [hw]
  exact_mod_cast hdegAux
omit [CharP S p] in
/-- 用归纳法证明属于submodAux_17。 -/
private lemma prodCoeff {α : Type} (s : Finset α) (f : α → S) {c : ℝ}
    (h : ∀ a ∈ s, f a ∈ UniformlyEncardCond.submodAux_17 p (PFC p) n y c) :
    ∏ a ∈ s, f a ∈ UniformlyEncardCond.submodAux_17 p (PFC p) n y (s.card * c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using UniformlyEncardCond.submodZeroMemMem p (PFC p) n y
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    convert UniformlyEncardCond.mulMemAdd p (PFC p) n y (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)) using 2
    push_cast
    ring
end genAux
variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]
/-- 逐点验证所需的P存在。 -/
theorem pMemSubmodDep_4 (relativeFormAvoidsCenters : WittTaylorExpansion.PrimeCharPCond_8) (𝒜 : MvPLenD γ ι ζ φ μ κ) (n k g : ℕ)
    (den cof : μ → _) (num : μ → _) (hn : 0 < n)
    (hP : ∀ j, XEqGetCond (𝒜.val6 j) (n * k) 0 (den j) (cof j) (num j))
    (hg : n + k + card φ + card μ ≤ g)
    (hb : ∀ j, BddDegA g (den j) ∧ BddDegA g (cof j) ∧ ∀ l, BddDegA g (num j l))
    (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVectorSubfieldCarrier p) (c : γ → WittVectorSubfieldCarrier p)
    (hc : ∀ a, c' (some a) = c' none * c a)
    (τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × InrInlCarrier ζ φ → ℝ) (s s' : μ → ℝ)
    (hτ : ∀ j, 0 ≤ s j ∧ ∀ f, τ (.inl (.inr (j, .inl (f, 1)))) ≤ s j ∧
      τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' j ∧ ∀ i, τ (.inr (j, some (f, true, i))) ≤ s j)
    (k' : ℕ) (hk' : (g + 2) ^ 20 ≤ k')
    (S : Type) [Field S] [Algebra (PFC p) S] [CharP S p]
    (x : Pt p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × InrInlCarrier ζ φ) S) (E : WittVector p S)
    (hE : mvPolyWittVector p (PFC p) (x ∘ .inl) (specialize c' (∏ j, rename (algebraMapEq_9 j) (den j))) * E = 1)
    (hnum : ∀ l, x (.inr l) = E * mvPolyWittVector p (PFC p) (x ∘ .inl)
      (specialize c' (rename (algebraMapEq_9 l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1,
          rename (algebraMapEq_9 j) (den j))))
    (t : ι → WittVector p S) (AuxiliaryModularForms : WittVector p S)
    (hX : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l)
    (hWittVecGt : derivationAux_2 (fun a => WittVector.map (algebraMap (PFC p) S) (c a)) t 𝒜.D * AuxiliaryModularForms = 1)
    (hDs : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
        o.elim E (x ∘ .inl)) (((g + 2) ^ 8 : ℕ) : ℝ)
      (derivationAux_2 (fun a => WittVector.map (algebraMap (PFC p) S) (c a)) t 𝒜.D))
    (hSubfieldMembership : ∀ j f, ∃ v ∈ UniformlyEncardCond.submodAux_17 p (PFC p) n (fun o :
        Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) => o.elim E (x ∘ .inl)) (((g + 2) ^ 8 : ℕ) : ℝ),
      v * (derivationAux_2 (fun a => WittVector.map (algebraMap (PFC p) S) (c a)) t (𝒜.β j f)).coeff
          0 ^ p ^ (n - 1) = 1)
    (j : μ) (q : S) (submodSubfield_56 : Submodule (PFC p) S)
    (hq : ∀ f, q ∈ Submodule.span (PFC p)
        {(AuxiliaryModularForms * derivationAux_2 (fun a => WittVector.map (algebraMap (PFC p) S) (c a)) t (𝒜.β j f)).coeff
            0 ^ p ^ (n - 1)} *
        UniformlyEncardCond.submodAux_17 p (PFC p) n
          (fun i => AuxiliaryModularForms * derivationAux_2 (fun a => WittVector.map (algebraMap (PFC p) S) (c a)) t (𝒜.z j f i))
              k ⊔ submodSubfield_56) :
    ∃ P R : MatCoeffCarrier (PFC p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × InrInlCarrier ζ φ),
      P ∈ smDep p _ _ τ (τ (.inl (.inr (j, .inr 1))) + s' j + (n * k : ℕ) * s j) ∧
          P ∈ smDep p _ _ 1 k' ∧
      R ∈ smDep p _ _ 1 k' ∧
      q ∈ Submodule.span (PFC p) {ev (PFC p) _ x P} * UniformlyEncardCond.submodAux_17 p (PFC p) n
          (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) => o.elim E (x ∘ .inl)) k' ⊔
        submodSubfield_56 * UniformlyEncardCond.submodAux_17 p (PFC p) n (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
            o.elim E (x ∘ .inl)) (((g + 2) ^ 12 : ℕ) : ℝ) ∧
      ev (PFC p) _ x (P - aevalEqInl_2 p (PFC p) n (.inr (j, .inr 0)) * R) ∈
        submodSubfield_56 * UniformlyEncardCond.submodAux_17 p (PFC p) n (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
            o.elim E (x ∘ .inl)) (((g + 2) ^ 12 : ℕ) : ℝ) := by
  classical
  have hcSImpl : ∀ a, WittVector.map (algebraMap (PFC p) S) (c' (some a)) =
      WittVector.map (algebraMap (PFC p) S) (c' none) * WittVector.map (algebraMap (PFC p) S) (c a) :=
    fun a => by rw [hc a, map_mul]
  let cS : Option γ → WittVector p S := fun a => WittVector.map (algebraMap (PFC p) S) (c' a)
  let cc : γ → WittVector p S := fun a => WittVector.map (algebraMap (PFC p) S) (c a)
  let wittVectorInl : μ → LeadInlCarrier ι φ → WittVector p S := fun i w => x (.inl (Sum.map id (fun w => (i, w)) w))
  have hspec : ∀ i (F : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ),
      mvPolyWittVector p (PFC p) (x ∘ .inl) (specialize c' (rename (algebraMapEq_9 i) F)) = derivationAux_2 cS (wittVectorInl i) F := by
    intro i F
    rw [derivationEq_4]
    change eval₂ _ _ (rename _ F) = eval₂ _ _ F
    rw [eval₂_rename]
    congr 1
    funext w
    rcases w with a | o | w <;> rfl
  have hspImpl : ∀ (s : Finset μ)
      (F : μ → MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ),
      specialize c' (∏ i ∈ s, F i) = ∏ i ∈ s, specialize c' (F i) := fun s F =>
    map_prod (aeval (R := ℤ) (Sum.elim (fun g => C (c' g)) X)) F s
  have hsmImpl : ∀ F G : MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ,
      specialize c' (F * G) = specialize c' F * specialize c' G := fun F G =>
    map_mul (aeval (R := ℤ) (Sum.elim (fun g => C (c' g)) X)) F G
  have hprodA : (∏ i, derivationAux_2 cS (wittVectorInl i) (den i)) * E = 1 := by
    simpa only [hspImpl, map_prod, hspec] using hE
  set zMod_273 := E * ∏ i ∈ Finset.univ.erase j, derivationAux_2 cS (wittVectorInl i) (den i) with univErase_22
  have hDenEqOne : derivationAux_2 cS (wittVectorInl j) (den j) * zMod_273 = 1 := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => derivationAux_2 cS (wittVectorInl i) (den i))
      (Finset.mem_univ j)] at hprodA
    linear_combination hprodA
  have hw : ∀ l, x (.inr (j, l)) = zMod_273 * derivationAux_2 cS (wittVectorInl j) (num j l) := fun l => by
    rw [hnum (j, l)]
    simp only [hsmImpl, hspImpl, map_mul, map_prod, hspec]
    ring
  have hden : IsUnit (derivationAux_2 cS (wittVectorInl j) (den j)) := IsUnit.of_mul_eq_one _ hDenEqOne
  have hProdEqDerivation : ∀ l, derivationAux_2 cS (wittVectorInl j) (den j) * x (.inr (j, l)) = derivationAux_2 cS (wittVectorInl j) (num j l) :=
      fun l => by
    rw [hw l]
    linear_combination derivationAux_2 cS (wittVectorInl j) (num j l) * hDenEqOne
  obtain ⟨-, hidAux, hEval6⟩ := (hP j (WittVector p S) cS (wittVectorInl j)).2 cc t 0 hcSImpl (fun l => hX l)
    (by simp [MvPLenD.val6, evalDerivation])
  obtain ⟨hz, hM⟩ := (hEval6 hden (fun l => x (.inr (j, l)))).1 hProdEqDerivation
  simp only [MvPLenD.val6, evalDerivation, Polynomial.eval₂_C, pow_zero, mul_one] at hidAux hz hM
  have hR : ∀ f, ∃ subalgebraEnd_3 ∈ smDep p (fun _ : ζ => n) (PFC p) 1 k, ∃ flipCond_13 ∈ submodSubfield_56,
      q = wittVector_19 p n S (AuxiliaryModularForms * derivationAux_2 cc t (𝒜.β j f)) *
        ev (PFC p) _ (fun i => AuxiliaryModularForms * derivationAux_2 cc t (𝒜.z j f i)) subalgebraEnd_3 + flipCond_13 := by
    intro f
    obtain ⟨a, ha, flipCond_13, hFDivisibility_2, rfl⟩ := Submodule.mem_sup.1 (hq f)
    obtain ⟨z, ⟨subalgebraEnd_3, hSubalgebraEndMembership, rfl⟩, rfl⟩ := Submodule.mem_span_singleton_mul.1 ha
    exact ⟨subalgebraEnd_3, hSubalgebraEndMembership, flipCond_13, hFDivisibility_2, rfl⟩
  choose R aevalCoeff_5 π hπ hMulLeM using hR
  obtain ⟨P, Q, hPMemSubmodDep, hP1, hQ1Aux, hvalAux⟩ := wittVectorEqCoeff_17 relativeFormAvoidsCenters p n k hn j R aevalCoeff_5 τ (s j) (s' j) (hτ j)
  have hZImpl : ∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) =
      x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * (AuxiliaryModularForms * derivationAux_2 cc t (𝒜.z j f i)) := by
    intro f b i
    have h1 : derivationAux_2 cc t 𝒜.D * x (.inr (j, some (f, b, i))) =
        x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * derivationAux_2 cc t (𝒜.z j f i) := hz f b i
    linear_combination AuxiliaryModularForms * h1 - x (.inr (j, some (f, b, i))) * hWittVecGt
  obtain ⟨mvPolyAux_37, hValLtOne_3⟩ := hvalAux S x (fun f i => AuxiliaryModularForms * derivationAux_2 cc t (𝒜.z j f i)) hZImpl
  choose v hvAux hvb using hSubfieldMembership j
  have hbbImpl : ∀ w : WittVector p S, coeffAux_14 p n w = wittVector_19 p n S w := fun _ => rfl
  simp only [hbbImpl] at mvPolyAux_37 hValLtOne_3
  have hidImpl_2 := congrArg (wittVector_19 p n S) hidAux
  have hM' := congrArg (wittVector_19 p n S) hM
  simp only [inrInl_2, map_mul, map_pow, map_prod, map_sum, map_add] at hidImpl_2 hM'
  simp only [LeadInlCarrier.polynomialMvPoly_5, ite_true, ite_false, Bool.false_eq_true] at hidImpl_2 hM'
  have hde : wittVector_19 p n S (derivationAux_2 cc t 𝒜.D) * wittVector_19 p n S AuxiliaryModularForms = 1 := by rw [← map_mul, hWittVecGt, map_one]
  have hWittVectorEq_20 : wittVector_19 p n S (derivationAux_2 cS (wittVectorInl j) (den j)) * wittVector_19 p n S zMod_273 = 1 := by
    rw [← map_mul, hDenEqOne, map_one]
  obtain ⟨key1Impl, key2Impl⟩ := qEqCof (A := n * k) (q := q) (d := wittVector_19 p n S (derivationAux_2 cc t 𝒜.D))
    (e := wittVector_19 p n S AuxiliaryModularForms) (M := wittVector_19 p n S (x (.inl (.inr (j, .inr 1)))))
    (U := wittVector_19 p n S (x (.inl (.inr (j, .inr 0))))) (mu := wittVector_19 p n S (x (.inr (j, none))))
    (cof := wittVector_19 p n S (derivationAux_2 cS (wittVectorInl j) (cof j))) (x0 := wittVector_19 p n S (x (.inl (.inl none))))
    (den := wittVector_19 p n S (derivationAux_2 cS (wittVectorInl j) (den j))) (zMod_273 := wittVector_19 p n S zMod_273)
    (sub4 := ev (PFC p) _ x P) (elimTraceEnd_5 := ev (PFC p) _ x Q)
    (y := fun f => wittVector_19 p n S (x (.inl (.inr (j, .inl (f, 2))))))
    (g := fun f => wittVector_19 p n S (x (.inl (.inr (j, .inl (f, 3))))))
    (n0 := fun f => wittVector_19 p n S (x (.inl (.inr (j, .inl (f, 0))))))
    (n1 := fun f => wittVector_19 p n S (x (.inl (.inr (j, .inl (f, 1))))))
    (b := fun f => wittVector_19 p n S (derivationAux_2 cc t (𝒜.β j f))) (v := v)
    (ρ := fun f => ev (PFC p) _ (fun i => AuxiliaryModularForms * derivationAux_2 cc t (𝒜.z j f i)) (R f)) (π := π)
    hde hvb hWittVectorEq_20 (fun f => by rw [hMulLeM f, map_mul]) hidImpl_2 hM' mvPolyAux_37 hValLtOne_3
  set y : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) → WittVector p S :=
    fun o => o.elim E (x ∘ .inl)
  have hgen : ∀ l, wittVector_19 p n S (x (.inl l)) ∈ UniformlyEncardCond.submodAux_17 p (PFC p) n y 1 := fun l =>
    wittVectorMemSubmod_2 y hn (UniformlyEncardCond.oneMulDepMembership p (PFC p) n y (some l))
  have hgEImpl : wittVector_19 p n S E ∈ UniformlyEncardCond.submodAux_17 p (PFC p) n y 1 :=
    wittVectorMemSubmod_2 y hn (UniformlyEncardCond.oneMulDepMembership p (PFC p) n y none)
  have aevalEqEvalEval : ∀ i (F : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ), F.totalDegree ≤ g →
      wittVector_19 p n S (derivationAux_2 cS (wittVectorInl i) F) ∈ UniformlyEncardCond.submodAux_17 p (PFC p) n y g := by
    intro i F hF
    rw [wittVectorEqEval_2]
    refine evalMemSubmod_2 y _ (fun a => ?_) F hF
    rcases a with a | w
    · exact UniformlyEncardCond.monotoneAux_3 p (PFC p) n y zero_le_one (wittVectorMemSubmod y (c' a))
    · exact hgen _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hμ : ((Finset.univ.erase j).card : ℝ) ≤ card μ := by exact_mod_cast Finset.card_le_univ _
  have hWittVectorEqBy_4 : wittVector_19 p n S zMod_273 ∈ UniformlyEncardCond.submodAux_17 p (PFC p) n y (1 + card μ * g) := by
    rw [univErase_22, map_mul, map_prod]
    refine UniformlyEncardCond.monotoneAux_3 p (PFC p) n y ?_ (UniformlyEncardCond.mulMemAdd p (PFC p) n y hgEImpl
      (prodCoeff y _ _ fun i _ => aevalEqEvalEval i _ (hb i).1.1))
    have := mul_le_mul_of_nonneg_right hμ hg0
    linarith
  obtain ⟨hT, hT2Impl, h12, memComplSingletonIff, hk2Aux⟩ := 
    addLePow_23 (g := g) (n := n) (k := k) (c := card μ) (by omega) (by omega) (by omega) hk'
  have hAdjoinEqTop_2 : (g : ℝ) + ((n * k : ℕ) : ℝ) + (1 + card μ * g) ≤ ((g + 2) ^ 3 : ℕ) := by
    exact_mod_cast hT
  have hPowEq_224 : (2 : ℝ) + ((n * k : ℕ) : ℝ) ≤ ((g + 2) ^ 3 : ℕ) := by exact_mod_cast hT2Impl
  have genMulMembership : 2 * (((g + 2) ^ 3 : ℕ) : ℝ) + 2 * (((g + 2) ^ 8 : ℕ) : ℝ) ≤ ((g + 2) ^ 12 : ℕ) := by
    exact_mod_cast h12
  have hLamEqBy_11 : (((g + 2) ^ 3 : ℕ) : ℝ) ≤ k' := by exact_mod_cast memComplSingletonIff
  have rk : ((n * k + 2 : ℕ) : ℝ) ≤ k' := by
    exact_mod_cast hk2Aux
  have hMulEqCastNonneg : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have mono := UniformlyEncardCond.monotoneAux_3 p (PFC p) n y
  have mul := fun {a b : ℝ} {u w : S} (hu : u ∈ UniformlyEncardCond.submodAux_17 p (PFC p) n y a)
    (hw : w ∈ UniformlyEncardCond.submodAux_17 p (PFC p) n y b) => UniformlyEncardCond.mulMemAdd p (PFC p) n y hu hw
  have hpowA := fun (l : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
    UniformlyEncardCond.powMemMul p (PFC p) n y (hgen l) (n * k)
  have hd : wittVector_19 p n S (derivationAux_2 cc t 𝒜.D) ∈ UniformlyEncardCond.submodAux_17 p (PFC p) n y ((g + 2) ^ 8 : ℕ) :=
    wittVectorMemSubmod_2 y hn hDs
  have ho : wittVector_19 p n S (derivationAux_2 cS (wittVectorInl j) (cof j)) * wittVector_19 p n S
      (x (.inl (.inl none))) ^ (n * k) *
      wittVector_19 p n S zMod_273 ∈ UniformlyEncardCond.submodAux_17 p (PFC p) n y ((g + 2) ^ 3 : ℕ) :=
    mono (by linarith) (mul (mul (aevalEqEvalEval j _ (hb j).2.1.1) (hpowA _)) hWittVectorEqBy_4)
  have hmuImpl : wittVector_19 p n S (x (.inr (j, none))) ∈ UniformlyEncardCond.submodAux_17 p (PFC p) n y ((g + 2) ^ 3 : ℕ) := by
    rw [hw, map_mul]
    exact mono (by linarith) (mul hWittVectorEqBy_4 (aevalEqEvalEval j _ ((hb j).2.2 none).1))
  have finsuppSingle_53 : ∀ a b c : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2), wittVector_19 p n S (x (.inl a)) *
      wittVector_19 p n S (x (.inl b)) * wittVector_19 p n S (x (.inl c)) ^ (n * k) ∈
        UniformlyEncardCond.submodAux_17 p (PFC p) n y ((g + 2) ^ 3 : ℕ) := fun a b c =>
    mono (by linarith) (mul (mul (hgen a) (hgen b)) (hpowA c))
  have hxb : ev (PFC p) _ x (aevalEqInl_2 p (PFC p) n (.inr (j, .inr 0))) =
      wittVector_19 p n S (x (.inl (.inr (j, .inr 0)))) :=
    coeffEq_9 hn x _
  refine ⟨P, Q, hPMemSubmodDep, qMemDep hP1 rk, qMemDep hQ1Aux rk, ?_, ?_⟩
  · rw [key1Impl]
    refine add_mem (Submodule.mem_sup_left
        (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _)
      (mono hLamEqBy_11 ho))) (Submodule.mem_sup_right (Submodule.sum_mem _ fun f _ =>
        Submodule.mul_mem_mul (hπ f) ?_))
    have h1 := mul (mul (mul ho (finsuppSingle_53 (.inr (j, .inr 1)) (.inr (j, .inl (f, 2)))
        (.inr (j, .inl (f, 1)))))
      hd) (hvAux f)
    simp only [mul_assoc] at h1 ⊢
    exact mono (by linarith) h1
  · rw [map_sub, map_mul, hxb, key2Impl]
    refine neg_mem (Submodule.sum_mem _ fun f _ => Submodule.mul_mem_mul (hπ f) ?_)
    have h2 := finsuppSingle_53 (.inr (j, .inr 1)) (.inr (j, .inl (f, 2))) (.inr (j, .inl (f, 1)))
    have h3 := finsuppSingle_53 (.inr (j, .inr 0)) (.inr (j, .inl (f, 3))) (.inr (j, .inl (f, 0)))
    have h4 := mul (mul (mul (hgen (.inr (j, .inr 0))) hmuImpl) (hgen (.inr (j, .inl (f, 2)))))
      (hpowA (.inr (j, .inl (f, 1))))
    have h5 : wittVector_19 p n S (x (.inl (.inr (j, .inr 1)))) * wittVector_19 p n S
        (x (.inl (.inr (j, .inl (f, 2))))) *
        wittVector_19 p n S (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) -
        wittVector_19 p n S (x (.inl (.inr (j, .inr 0)))) * wittVector_19 p n S
            (x (.inl (.inr (j, .inl (f, 3))))) *
          wittVector_19 p n S (x (.inl (.inr (j, .inl (f, 0))))) ^ (n * k) -
        wittVector_19 p n S (x (.inl (.inr (j, .inr 0)))) * wittVector_19 p n S (x (.inr (j, none))) *
          wittVector_19 p n S (x (.inl (.inr (j, .inl (f, 2))))) * wittVector_19 p n S
              (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) ∈
        UniformlyEncardCond.submodAux_17 p (PFC p) n y (2 * ((g + 2) ^ 3 : ℕ)) :=
      sub_mem (sub_mem (mono (by linarith) h2) (mono (by linarith) h3)) (mono (by linarith) h4)
    exact mono (by linarith) (mul (mul hd (hvAux f)) h5)
end Arithmetic.FixedDegree
end
end
