import Conjectures.Goldbach.AlreadFieldsGeneral.RelativeForm3
import Conjectures.Goldbach.AlreadFieldsGeneral.RelativeForm3Part2
import Conjectures.Goldbach.AlreadFieldsGeneral.RelativeForm4

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。
-/

/- P.M16263 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
namespace Arithmetic.RelativeForm.ClsPrimesCond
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
      (embeddingMapMatrix normLeEval VariantsCore.PrAxioms.MvPolyEffectiveFormCond.htermEquiv)
    (belowAlgebraMap maximalEqLog numberFieldProdAbsEqOne belowHsupp) (belowFinrank maximalEqLog belowHsupp wittVectorRangeBound) eqZeroOrPosFactorial
end Arithmetic.RelativeForm.ClsPrimesCond
noncomputable section
namespace Arithmetic.RelativeForm.NumberFieldMatrixCond_4
open NumberField Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.One Real
variable {F : Type} [Field F]
/-- 由线性关系推出所需的e存在。 -/
theorem fEqMonomial (w : AbsoluteValue F ℝ) {u x : F} {W : ℕ} (u0 : u ≠ 0) (hx : x ≠ 0)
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
    obtain ⟨fin, le⟩ := FinitePlaceCore.supportFinitePlace F Unit (fun _ => t) (fun _ => ()) fun _ => ()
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
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} {𝓛 : EliminationChart σ r} {c₀ : 𝓛.γ → F}
  (ε : Fin s ≃ σ) {x : σ ⊕ Fin r → F}
  {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
  {ν : Matrix (Fin r') (σ ⊕ Fin r) F}
/-- 用外延性验证所需的κ存在。 -/
theorem exetaleChart (isInt181 : RelativeInequalityAt 𝓛 c₀ x V A) (w : AbsoluteValue F ℝ) (infPlace : EtaleCoordinates σ s 𝓛.s r)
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
    ∃ κ : EtaleCoordinates σ s 𝓛.s r, κ.RegularCore (arithRelativeForm ε x V A ν) W ∧
      (∀ i, w (adjIdeal u κ.real (κ.evalE2 (arithRelativeForm ε x V A ν) i)) ≤ 1) ∧
      log (w (adjIdeal u κ.real (κ.mvP4 (arithRelativeForm ε x V A ν) D W l'))) + l' * O ≤
        D * log (w (∏ l, x l)) - l' * log (w (∏ i, x (.inl i))) -
          (Fintype.card (σ ⊕ Fin r) * (D + 1) : ℕ) * log (w (u (true, infPlace.real))) +
          (infPlace.valuationEqOne_2 D W - if infPlace.kind = 1 then (l' : ℝ) else 0) * -log (w (u (false, infPlace.real))) := by
  have x0 := isInt181.ne_zero
  have hV : ∀ a b, (arithRelativeForm ε x V A ν).x (.inl (ε b)) * (arithRelativeForm ε x V A ν).V (.inl (ε b)) a =
      if a = b then 1 else 0 :=
    fun a b => (mul_div_cancel₀ _ (x0 _)).trans ((isInt181.dual _ _).trans (by simp))
  have base : infPlace.algMap (arithRelativeForm ε x V A ν) ≠ 0 := by
    refine ne_of_eq_of_ne ?_ (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) =>
      inv_ne_zero (x0 (infPlace.B i))) hB.1)
    rw [← Matrix.det_transpose, ← Matrix.det_mul_column]
    exact congrArg Matrix.det (Matrix.ext fun i j => div_eq_inv_mul _ _)
  have col : ∀ a c l, (arithRelativeForm ε x V A ν).ν l a + ∑ k, (arithRelativeForm ε x V A ν).A l k * c k =
      (ν a + Matrix.vecMul c A) l / x l := fun a c l => by
    simp only [arithRelativeForm, Pi.add_apply, Matrix.vecMul, dotProduct, add_div, Finset.sum_div]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
  obtain ⟨τ, p0, he, C, hC, hρ⟩ := valuationDistinct_5 w infPlace (arithRelativeForm ε x V A ν) ε
      (u (false, infPlace.real)).ne_zero (hu false)
    (hu true) hV hw hk hx base fun a c h l => by
      rw [col]
      exact hB.2 a c (fun j => (div_eq_zero_iff.1 ((col a c _).symm.trans (h j))).resolve_right
          (x0 _)) l
  refine ⟨{infPlace with τ := τ}, ⟨setoidA, base.isUnit, fun i => (p0 i).isUnit⟩, he, ?_⟩
  have h₁ := congrArg log (EtaleCoordinates.lastEqOne {infPlace with τ := τ} _ w ε (fun h => (hk h).1) hV)
  have h₂ := congrArg (fun y => log (w y)) hC
  have C0 := right_ne_zero_of_mul_eq_one hC
  have h₃ := hO (C.submatrix ε.symm ε.symm) (by rwa [Matrix.det_submatrix_equiv_self]) fun a => by
    obtain ⟨ρ, ρ₁, ρ₂, hKind⟩ := hρ (ε.symm a)
    refine ⟨ρ, ρ₁, ρ₂, fun l => (congrArg (fun y => w (y - _)) ?_).trans_le (hKind l)⟩
    simp [Matrix.mul_apply, ← ε.sum_comp, Finset.sum_div, arithRelativeForm, mul_div_assoc]
  have idealMem : (EtaleCoordinates.polyAux_2 {infPlace with τ := τ} (s + r) : ℝ) * l' = if infPlace.kind =
      1 then (l' : ℝ) else 0 := by
    simp [EtaleCoordinates.polyAux_2]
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
  simp only [EtaleCoordinates.mvP4]
  push_cast
  linear_combination (l' : ℝ) * h₁ - (l' : ℝ) * h₂ + mul_le_mul_of_nonneg_left h₃
      (Nat.cast_nonneg (α := ℝ) l')
/-- 由整数约束推出EtaleCoordinates。 -/
theorem etaleCoordinatesShiftCond (s' W : ℕ) : {κ : EtaleCoordinates σ s s' r | κ.ShiftCond W}.Finite :=
  (((Set.Finite.pi' fun _ : σ ⊕ Fin r => Set.finite_Icc (-W : ℤ) W).prod
      (Set.finite_univ (α := Fin 3 × Bool × (σ ⊕ Fin r) ×
    (Fin (s + r) ≃ σ ⊕ Fin r) × (Fin s' → σ ⊕ Fin r)))).image
    fun y => ⟨y.2.1, y.2.2.1, y.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2⟩).subset fun κ h =>
      ⟨⟨κ.e, κ.kind, κ.real, κ.i₀, κ.τ, κ.B⟩,
          ⟨fun l => by have := h.1 l; constructor <;> dsimp only <;> omega, trivial⟩, rfl⟩
end
end Arithmetic.RelativeForm.NumberFieldMatrixCond_4
end
namespace Arithmetic.RelativeForm
open BinGauss VariantsCore.PrAxioms.MatFld
/-- 由bounded推出该结论。 -/
theorem arithOne_4 : ArithRelativeFormCond := fun bounded =>
  hrHl elimInl_2
    (spanHr (hsizeCard bounded matrixEq_53) numDen_3 etaleCoordinatesEvalEq cardCardCongr
        etaleCoordinatesInjOn) hspanExistsLinearIndependent
    etaleCoordinatesInjOn (numDen bounded numDen_2 nameEqName evalEqTangent hunitCard
        etaleCoordinatesEvalEq) unfoldHBdef bounded
end Arithmetic.RelativeForm
noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial NumberField APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.One
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
section
variable {F : Type} [Field F] [NumberField F]
/-- 由h₁推出MvPolyAevalCond_2。 -/
private theorem arithOne {σ : Type} {e e' : ℕ} {h h' : ℝ} {t : σ → F}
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
    {κ : EtaleCoordinates σ s s' r}
    {z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' F} (h : κ.RegularCore z W) (hx : ∀ l, z.x l ≠ 0) : ∀ i,
        (κ.evalE2 z i).2.1 ≠ 0 := by
  rintro ((((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j))
  exacts [one_ne_zero, one_ne_zero, hx l, one_ne_zero, (h.2.2 _).ne_zero, h.2.1.ne_zero,
      (h.2.2 _).ne_zero, one_ne_zero,
    mul_ne_zero (by split_ifs <;> simp) (h.2.2 _).ne_zero]
end
/-- 由多项式不等式推出该结论。 -/
theorem bGtHc : ArithRelativeFormCond_7 := by
  classical
  rintro logA bGt pderiv11 midAux_2 a G G' ⟨arithAux, up⟩ hM hF F _ _ σ _ _ r 𝓛 c₀ K k δ l y g Q x V A J Λ hr hs
      hk hK hδ hy hl ha hg isInt181
    ⟨γ', _, c', r', ν, hCommuteEqUnits, hc', hr', hq, hN⟩ hJA hH hSphereMem
  obtain ⟨mono, rkEqSm, add, -⟩ := (bGt a).2.2 G arithAux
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
  have uniformPointsIffValRing : W ≤ G^[1] g := Wa.trans (pa 3 (by norm_num))
  have n₁ : _ ≤ G^[2] g := (add 1 g K W K1 uniformPointsIffValRing).1
  have n₂ : _ ≤ G^[2] g := (add 1 g (G g) K le_rfl K1).1
  have n₃ : _ ≤ G^[2] g := (add 1 g W W uniformPointsIffValRing uniformPointsIffValRing).1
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
  have H1 : 1 + Λ ≤ heightCore c₀ + Λ := add_le_add
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _))) le_rfl
  have E₁ : cfAux_2 F ≤ logFinrank (G' g) F := (logA F).1 ▸ ((logA F).2 1).2.2 _ (by omega)
  have E₃ : logFinrank g₃ F ≤ logFinrank (G' g) F := ((logA F).2 g₃).2.2 _ (by omega)
  have E₀ := ((logA F).2 (G' g)).1
  have isUnitLead : ∀ t : ℕ, t ≤ (Q + 2) ^ g₃ * g₃ → t * (heightCore c₀ + Λ + logFinrank (G' g) F) ≤ J :=
      fun t h => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) hJA
    exact_mod_cast h.trans ((Nat.mul_le_mul_left _
        (Nat.lt_pow_self (by omega : 1 < Q + 2)).le).trans
      ((pow_add _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (by omega))))
  have facBd : ∀ t : ℕ, t ≤ (Q + 2) ^ g₃ * g₃ → t * (heightCore c₀ + Λ) ≤ J := fun t h =>
    (mul_le_mul_of_nonneg_left (by linarith) t.cast_nonneg).trans (isUnitLead t h)
  have IsNoetherianRingIsAlgebraicCond : Q + 2 ≤ (Q + 2) ^ g₃ := Nat.le_self_pow (by omega) _
  have HJ : heightCore c₀ + Λ ≤ J := by simpa using facBd 1 (Nat.mul_pos (by omega) (by omega))
  have J0A : 0 ≤ J := by linarith
  obtain ⟨u, infPlace, κ₁, u₁, lamSm, u₃, u₄, u₅⟩ :=
      pderiv11 F σ r r' _ K k D W l' 𝓛 c₀ (Fintype.equivFin σ).symm x V A ν J Λ hr hK hk e₂
    hPowEqLeMulOfPosLeft e₃ isInt181 hN ((mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)).trans
      (isUnitLead _ (le_trans (by rw [mul_assoc, mul_comm (K + 1)]; omega)
          (Nat.le_mul_of_pos_left _ (by omega))))) hH hSphereMem
  rcases hM F σ γ' _ r r' δ g D W l' 𝓛 c₀ (Fintype.equivFin σ).symm c' x V A ν Λ hs
      (by omega) hr' e₂ hPowEqLeMulOfPosLeft Wa hg hCommuteEqUnits hc' hδ isInt181
    hN hq with h | ⟨γ, Φ, ψ, _, _, _, 𝓜, I, c, j, 𝒩, ϑ, v, val, size, sat, hc, mulEqCard, pt, hvAux, hz, all⟩
  · refine arithOne h (by omega) ((le_div_iff₀' (by positivity)).2 ?_)
    have := facBd ((Q + 1) * G g) (Nat.mul_le_mul (by omega) (by omega))
    push_cast at this
    linarith
  choose f₀ hf₀ using fun w => all _ (lamSm _ (.inl ⟨w, rfl⟩))
  choose f₁ hf₁ using fun w => all _ (lamSm _ (.inr ⟨w, rfl⟩))
  obtain ⟨-, -, rep⟩ := mulEqCard F c _ ϑ v sat pt
  rw [hz] at rep
  have partEnt := fun f i => elimEq_32 ((rep f).2.2 i) u (denNeZero2 (rep f).1 isInt181.ne_zero i)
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
  refine arithOne (hF γ Φ _ ψ _ _ 𝓜 I 𝒩.classes (2 ^ l + 1) g₂ Q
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
  · exact (congrArg w (partEnt _ i)).trans_le (hf₀ w ▸ u₃ w i)
  · exact (congrArg w (partEnt _ i)).trans_le (hf₁ w ▸ u₄ w i)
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
  Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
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
  have le : degreeError (2 ^ (l + 1)) 8 (2 ^ 2 ^ L) ≤ 2 ^ 2 ^ arithOne_2 K k L :=
    (powLeSize bGt l _ _ (le_trans (by omega) (powBd61 L K l))).trans
      (monotoneTower (le_trans (Nat.le_add_right _ 2) (hl ▸ logBound_6 K k L hk)))
  have gate := gate (2 ^ (l + 1)) F (Fin s) r 𝓛 c K k (2 ^ L) l (2 * L + 4 * K + 40)
      (2 ^ 2 ^ L) Q x V A J 0 hr
    (hs.trans_eq hs'.symm) hk ((congrArg (· + r) (Fintype.card_fin s)).trans_le hK)
    (fun i => (totalDegreeBound_2 _ _).trans (size.2.2 i).1) (hl ▸ powBoundAux_137 K k L hKStrictBound) hl.ge le_rfl
    size isInt181
  generalize degreeError (2 ^ (l + 1)) 8 (2 ^ 2 ^ L) = E at le gate
  generalize 2 ^ 2 ^ arithOne_2 K k L = κ at le hJA ⊢
  have gEqInl : Function.Surjective 𝓛.e :=
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨𝓛.e.injective, by simp [hs']⟩).2
  have red : ∀ q, MatrixIsSymmHermiteHermiteData x A (Fin.elim0 : Matrix (Fin 0) _ F) q :=
      fun q => ⟨fun j => .inl (𝓛.e j), by
    rw [show A.submatrix id (fun j => Sum.inl (𝓛.e j)) = 1 from Matrix.ext fun i j => isInt181.existsSubmSpan i j,
        Matrix.det_one]
    exact one_ne_zero, fun b => b.elim0⟩
  obtain ⟨H, H0, deg, coeffs, ev⟩ := gate
      ⟨Empty, inferInstance, Empty.elim, 0, Fin.elim0, by simp, fun j => j.elim, by simp,
    fun b => b.elim0, fun b => b.elim0, fun z => ⟨z ∘ 𝓛.e, 0, fun i => by
      obtain ⟨j, rfl⟩ := gEqInl i
      simp [Matrix.vecMul, dotProduct, isInt181.existsSubmSpan]⟩, 1, one_ne_zero, by
      have : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
      simp [modularCard.localHeight, this], fun _ => red _, fun _ => red _⟩ (le_trans (by
      have h₀ : 0 ≤ heightCore c := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ =>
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

/- P.M91672 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open NumberField Module Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.One Real NumberFieldMatrixCond_4 Arithmetic.AllDegreesForm
/-- 分情形证明该结论。 -/
theorem valuationEqArch : ArithRelativeFormCond_5 := by
  classical
  rintro valE2 arch F _ _ σ _ _ r r' s K k D W l' 𝓛 c₀ ε x V A ν J Λ hr hK hk hOneLeLogDiscr hDW hl isInt181
      ⟨-, -, m, m0, hΛ, hB, hB'⟩ hJA hH
    ⟨S, o, o', sqrtAux_6, hG, ho⟩ z
  choose B hB using hB
  choose B' hB' using hB'
  have x0 := isInt181.ne_zero
  have hCardEqBy_13 : Fintype.card (σ ⊕ Fin r) ≤ K := by
    rwa [Fintype.card_sum, ← Fintype.card_congr ε, Fintype.card_fin, Fintype.card_fin]
  have submAux_24 : 0 < W := lt_of_lt_of_le (by positivity) (hl.trans (hOneLeLogDiscr.trans hDW))
  have uniformPointsIffValRing : (1 : ℝ) ≤ W := Nat.one_le_cast.2 submAux_24
  have K0 : (0 : ℝ) ≤ K := K.cast_nonneg
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have hValueNonneg_39 : 0 ≤ Λ := (modularCard.valueNonneg_7 m).trans hΛ
  have E1Core : 1 ≤ cfAux_2 F := by
    unfold cfAux_2
    linarith [log_nonneg d1, (valueNonnegUnfold_2 F).1]
  push_cast at hJA
  have LamAlgebraicNumbersCondition : 100 * (cfAux_2 F + Λ) ≤ J := le_trans (mul_le_mul_of_nonneg_right (by
    nlinarith [mul_nonneg K0 (sq_nonneg ((W : ℝ) + 1))]) (by linarith)) hJA
  have J0A : 0 ≤ J := by linarith
  have hMulNonnegEq_4 := mul_nonneg K0 J0A
  obtain ⟨n, hn⟩ : ∃ n : AbsoluteValue F ℝ → ℝ, ∀ w, n w = ∑ l, |log (w (x l))| := ⟨_, fun _ => rfl⟩
  have n0 : ∀ w, 0 ≤ n w := fun w => hn w ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
  have nlA : ∀ w l, |log (w (x l))| ≤ n w := fun w l =>
    hn w ▸ Finset.single_le_sum (f := fun l => |log (w (x l))|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ l)
  have sumEqLog : ∀ T : Finset (FinitePlace F), ∑ v : InfinitePlace F, v.mult * n v.1 + ∑ w ∈ T, n w.1 ≤
      2 * (finrank ℚ F * (K * J)) := fun T => by
    simp only [hn, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := T), ← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun l _ => infinitePlaceLeFinrank (x l) T).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    gcongr
  have hInfinitePlaceEqSumNonneg : 0 ≤ ∑ v : InfinitePlace F, v.mult * n v.1 :=
      Finset.sum_nonneg fun v _ => mul_nonneg v.mult.cast_nonneg (n0 _)
  obtain ⟨N, hN⟩ : ∃ N : FinitePlace F → ℕ, ∀ w, N w = ∑ l, (order w (x l)).natAbs :=
      ⟨_, fun _ => rfl⟩
  have nN : ∀ w : FinitePlace F, n w.1 = N w * logIdeal_10 w := fun w => by
    rw [hn, hN, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => (congrArg abs (logEqVAdd w (x0 l))).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos (logIdealPos w), Nat.cast_natAbs, Int.cast_abs]
  have fin : (Function.support fun w : FinitePlace F => n w.1).Finite :=
    (Set.finite_iUnion fun l => supportGtLog_4 (x l)).subset fun w h => by
      obtain ⟨l, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hn _).symm.trans_ne h)
      exact Set.mem_iUnion.2 ⟨l, abs_ne_zero.1 h⟩
  obtain ⟨U, S₀, U0A, U₁, U₂, U₃, U₄⟩ := valE2 F (fun w => n w.1) W submAux_24 fin fun w => by
    rcases Nat.eq_zero_or_pos (N w) with h | h
    · exact .inl (by rw [nN, h, Nat.cast_zero, zero_mul])
    · exact .inr ((le_mul_of_one_le_left (logIdealPos w).le (Nat.one_le_cast.2 h)).trans
          (nN w).ge)
  rw [finsum_eq_sum _ fin] at U₁ U₄
  have hFinEq := sumEqLog fin.toFinset
  obtain ⟨t, t₁, t₂⟩ := arch F (fun v => n v.1 / W) fun v => div_nonneg (n0 _) W.cast_nonneg
  have tpos : ∀ v : InfinitePlace F, 0 < -log (v t) := fun v => by
    linarith [(t₂ v).1, div_nonneg (n0 v.1) W.cast_nonneg]
  have t0 : t ≠ 0 := fun h => by simpa [h] using tpos (Classical.arbitrary _)
  obtain ⟨M, M0, M₁, M₂⟩ : ∃ M : ℕ, M ≠ 0 ∧ exp Λ ≤ M ∧ log M ≤ Λ + 1 :=
    ⟨⌈exp Λ⌉₊, (Nat.ceil_pos.2 (exp_pos Λ)).ne', Nat.le_ceil _,
        (log_le_iff_le_exp (Nat.cast_pos.2 (Nat.ceil_pos.2
      (exp_pos Λ)))).2 (by
        rw [exp_add]
        nlinarith [Nat.ceil_lt_add_one (exp_pos Λ).le, one_le_exp hValueNonneg_39, add_one_le_exp (1 : ℝ)])⟩
  replace U0A : (U : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 U0A
  replace m0 : (m : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 m0
  let u : Bool × Bool → Fˣ := fun b => if b.2 then
      (if b.1 then (Units.mk0 (M : F) (Nat.cast_ne_zero.2 M0))⁻¹
    else Units.mk0 t t0) else if b.1 then Units.mk0 _ m0 else Units.mk0 _ U0A
  have u₁ : (u (false, false) : F) = U := rfl
  have lamSm : (u (true, false) : F) = m := rfl
  have u₃ : (u (false, true) : F) = t := rfl
  have u₄ : (u (true, true) : F) = (M : F)⁻¹ := rfl
  clear_value u
  let τ₀ : Fin (s + r) ≃ σ ⊕ Fin r := finSumFinEquiv.symm.trans (ε.sumCongr (Equiv.refl _))
  have P0 : (primorial W : F) ≠ 0 := Nat.cast_ne_zero.2 (primorial_pos W).ne'
  have pole : ∀ e : σ ⊕ Fin r → ℤ, (∀ l, (e l).natAbs ≤ W) → ((W + ∑ l, (e l).natAbs : ℕ) : ℝ) ≤
      (K + 1) * W := fun e h => by
    have := (Finset.sum_le_card_nsmul _ _ W fun l _ => h l).trans (Nat.mul_le_mul_right W hCardEqBy_13)
    exact_mod_cast (by linarith : W + ∑ l, (e l).natAbs ≤ (K + 1) * W)
  have end3 : (0 : ℝ) ≤ D - l' := sub_nonneg.2 (Nat.cast_le.2 hOneLeLogDiscr)
  obtain ⟨b, hb⟩ : ∃ b : AbsoluteValue F ℝ → ℝ, ∀ w, b w =
      D * log (w (∏ l, x l)) - l' * log (w (∏ i, x (.inl i))) -
      (Fintype.card (σ ⊕ Fin r) * (D + 1) : ℕ) * log (w m) - (K + 1) * W * log (w (primorial W)) +
      (D - l' + K + 2) * n w := ⟨_, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : EtaleCoordinates σ s 𝓛.s r → F, ∀ κ, β κ = adjIdeal u κ.real (κ.mvP4 z D W l') :=
      ⟨_, fun _ => rfl⟩
  have hEtaleCoordinatesBound : ∀ v : InfinitePlace F, ∃ κ : EtaleCoordinates σ s 𝓛.s r, κ.RegularCore z W ∧
      (∀ i, v (adjIdeal u κ.real (κ.evalE2 z i)) ≤ 1) ∧
      log (v (β κ)) + l' * o' v ≤ b v.1 + J := fun v => by
    have nat : ∀ j : ℕ, v.1 (j : F) = j := fun j => by
      rw [← InfinitePlace.coe_apply, ← InfinitePlace.norm_embedding_eq, map_natCast,
          Complex.norm_natCast]
    have M₃ : W * -log (v.1 t) ≤ n v.1 + 3 * W := by
      have := mul_le_mul_of_nonneg_left (t₂ v).2 W.cast_nonneg
      rwa [mul_add, mul_div_cancel₀ _ (by linarith), mul_comm (W : ℝ) 3] at this
    choose e e₁ e₂ using fun l => fEqMonomial v.1 (W := W) t0 (x0 l) (tpos v)
      ((nlA _ l).trans ((div_le_iff₀' (by linarith)).1
          ((le_add_of_nonneg_right zero_le_one).trans (t₂ v).1)))
    obtain ⟨κ, κ₁, κ₂, κ₃⟩ := exetaleChart ε isInt181 v.1 ⟨2, true, e, .inr ⟨0, hr⟩, τ₀, B' v⟩ u D l'
        ⟨e₁, nofun, nofun⟩
      (by
        rintro (_ | _)
        · exact u₃ ▸ (log_nonpos_iff (apply_nonneg _ _)).1 (neg_pos.1 (tpos v)).le
        · rw [u₄, map_inv₀, nat]
          exact inv_le_one_of_one_le₀ (Nat.one_le_cast.2 M0.bot_lt)) (nat 2) nofun
              (fun l => u₃ ▸ e₂ l)
      ⟨(hB' v).1, fun a y h l => by
        rw [u₄, map_mul, map_inv₀, nat, inv_mul_le_iff₀ (by positivity), mul_one]
        exact ((hB' v).2 a y h l).trans M₁⟩ (O := o' v) fun C C0 h => (ho C C0).2 v fun a l => by
        obtain ⟨ρ, -, h₁, h₂⟩ := h a
        have := h₂ l
        rwa [h₁ nofun, zero_mul, sub_zero] at this
    refine ⟨κ, κ₁, κ₂, hβ κ ▸ κ₃.trans ?_⟩
    have h₁ := mul_le_mul_of_nonneg_right (pole e e₁) (show 0 ≤ -log (v.1 t) from (tpos v).le)
    have h₂ : log (primorial W) ≤ W * 2 := (log_le_log (Nat.cast_pos.2 (primorial_pos W))
      (Nat.cast_le.2 (primorial_le_four_pow W))).trans (by
        rw [Nat.cast_pow, log_pow, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, log_pow]
        exact mul_le_mul_of_nonneg_left (by push_cast; linarith [log_two_lt_d9]) W.cast_nonneg)
    have h₃ : ((Fintype.card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) ≤ K * (W + 1) := by
      exact_mod_cast Nat.mul_le_mul hCardEqBy_13 (Nat.succ_le_succ hDW)
    have hm : log (v.1 m) ≤ Λ := le_trans (log_le_log (v.1.pos m0) (le_max_of_le_right
      ((InfinitePlace.norm_embedding_eq v _).ge.trans (norm_embedding_le_house _ _)))) hΛ
    have h₄ := (mul_le_mul_of_nonneg_left (add_le_add hm M₂) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right h₃ (by linarith))
    have h₅ := mul_le_mul_of_nonneg_left h₂ (by positivity : (0 : ℝ) ≤ (K + 1) * W)
    have h₆ := mul_le_mul_of_nonneg_left M₃ (by positivity : (0 : ℝ) ≤ K + 1)
    have h₇ : 0 ≤ (K + 1) * (98 * W ^ 2 + 196 * W + 99) + (W + 1) *
        (100 * (K + 1) * W + 98 * K + 100) * Λ := by positivity
    have h₈ := mul_nonneg (by linarith : (0 : ℝ) ≤ D - l' + 1) (n0 v.1)
    have h₉ := mul_le_mul_of_nonneg_left E1Core (by positivity : (0 : ℝ) ≤ 100 * (K + 1) * (W + 1) ^ 2)
    change _ + (((W + ∑ l, (e l).natAbs : ℕ) : ℝ) - 0) * _ ≤ _
    rw [hb, u₃, u₄, map_inv₀, log_inv, nat, nat]
    linarith
  have key₁ : ∀ w : FinitePlace F, ∃ κ : EtaleCoordinates σ s 𝓛.s r, κ.RegularCore z W ∧
      (∀ i, w (adjIdeal u κ.real (κ.evalE2 z i)) ≤ 1) ∧
      log (w (β κ)) + l' * o w ≤ b w.1 + (K + 1) * W * if w ∈ S₀ then -log (w U) else 0 :=
          fun w => by
    have lq := logIdealPos w
    have hP : log (w.1 (primorial W)) ≤ 0 := log_nonpos (apply_nonneg _ _)
      (show w _ ≤ 1 by simpa using oneBound_27 w (primorial W))
    have hP' := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ (K + 1) * W) hP
    have main := fun (kind : Fin 3) e i₀ setoidA hk hx (hq : kind = 1 →
        w U = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧ e = fun l => order w (x l)) =>
      exetaleChart ε isInt181 w.1 ⟨kind, false, e, i₀, τ₀, B w⟩ u D l' (W := W) setoidA
        (by rintro (_ | _); exacts [u₁ ▸ oneBound_90 w U, lamSm ▸ oneBound_90 w m])
            (FinitePlace.add_le w) hk hx
        ⟨(hB _).1, fun a y h l => lamSm ▸ (hB _).2 a y h l⟩ (O := o w) fun C C0 h =>
            (ho C C0).1 w fun a => by
          obtain ⟨ρ, h₀, h₁, h₂⟩ := h a
          by_cases hk : kind = 1
          · obtain ⟨h₃, rfl⟩ := hq hk
            rw [map_mul, u₁, show w.1 U = _ from h₃,
                inv_mul_le_iff₀ (Nat.cast_pos.2 (lt_trans one_pos
              (HeightOneSpectrum.one_lt_absNorm _))), mul_one] at h₀
            exact ⟨ρ, h₀, h₂⟩
          · exact ⟨0, by simp, fun l => by
              have := h₂ l
              rw [h₁ hk, zero_mul] at this
              rwa [zero_mul]⟩
    simp only [u₁, lamSm] at main
    have exact : ∀ e : σ ⊕ Fin r → ℤ, (∀ l, log (w.1 (x l)) = e l * log (w.1 U)) → ∀ l,
        w.1 (x l / 1 * (U : F) ^ (-e l)) ≤ 1 ∧ w.1 (1 / x l * (U : F) ^ (e l + 0)) ≤ 1 :=
            fun e h l => by
      have p₁ := w.1.pos (x0 l)
      have p₂ := w.1.pos U0A
      constructor <;> rw [← log_nonpos_iff (w.1.nonneg _), map_mul, map_zpow₀, map_div₀, map_one,
        log_mul (by positivity) (by positivity), log_zpow, log_div (by positivity) (by positivity),
            log_one, h] <;> simp
    have instValSubrMax := nN w
    have h₇ := n0 w.1
    have h₈ := mul_nonneg end3 h₇
    have h₉ := mul_nonneg K0 h₇
    have two : 0 < -log (w.1 U) → n w.1 ≤ W * -log (w.1 U) → ∀ y, -log (w.1 U) ≤
        y - log (w.1 (primorial W)) →
        ∃ κ : EtaleCoordinates σ s 𝓛.s r, κ.RegularCore z W ∧ (∀ i, w (adjIdeal u κ.real (κ.evalE2 z i)) ≤ 1) ∧
          log (w (β κ)) + l' * o w ≤ b w.1 + (K + 1) * W * y := fun h₁ h₂ y h₃ => by
      choose e e₁ e₂ using fun l => fEqMonomial w.1 (W := W) U0A (x0 l) h₁ ((nlA _ l).trans h₂)
      obtain ⟨κ, κ₁, κ₂, κ₃⟩ := main 2 e (.inr ⟨0, hr⟩) ⟨e₁, nofun, nofun⟩ nofun e₂ nofun
      refine ⟨κ, κ₁, κ₂, hβ κ ▸ κ₃.trans ?_⟩
      change _ + (((W + ∑ l, (e l).natAbs : ℕ) : ℝ) - 0) * _ ≤ _
      rw [hb]
      linarith [mul_le_mul (pole e e₁) h₃ h₁.le (by positivity)]
    split_ifs with hw
    · exact two (neg_pos.2 (log_neg (w.1.pos U0A) (U₂ w hw).1)) (U₂ w hw).2 _
          ((le_sub_self_iff _).2 hP)
    by_cases h0 : N w = 0
    · obtain ⟨κ, κ₁, κ₂, κ₃⟩ := main 0 0 (.inr ⟨0, hr⟩) ⟨fun _ => submAux_24.le, fun _ => rfl, nofun⟩ nofun
          (exact 0 fun l => by
        have := nlA w.1 l
        rw [instValSubrMax, h0] at this
        simpa [-log_eq_zero] using this) nofun
      refine ⟨κ, κ₁, κ₂, hβ κ ▸ κ₃.trans ?_⟩
      change _ + (((0 : ℕ) : ℝ) - 0) * _ ≤ _
      rw [hb, Nat.cast_zero]
      linarith
    obtain ⟨hU, hW⟩ := (U₃ w hw).resolve_left
        (instValSubrMax.trans_ne (mul_ne_zero (Nat.cast_ne_zero.2 h0) lq.ne'))
    have hDifferentiableAtEq : -log (w.1 U) = logIdeal_10 w := by
      rw [show w.1 U = _ from hU, log_inv, neg_neg, logIdeal_10]
    by_cases h1 : w (primorial W) = 1
    · obtain ⟨i₀, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hN w).symm.trans_ne h0)
      have sMon7 : N w ≤ W := Nat.cast_le.1 (le_of_mul_le_mul_right (instValSubrMax.ge.trans hW) lq)
      have le : ∀ l, (order w (x l)).natAbs ≤ W := fun l => (Finset.single_le_sum
        (f := fun l => (order w (x l)).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans
            (hN w ▸ sMon7)
      obtain ⟨κ, κ₁, κ₂, κ₃⟩ := main 1 (fun l => order w (x l)) i₀
          ⟨le, nofun, fun _ => Int.natAbs_ne_zero.1 hi⟩
        (fun _ => ⟨oneEq_70 w h1 (Int.natAbs_ne_zero.1 hi) (le _), fun _ => oneBound_27 w _⟩)
        (exact _ fun l => (logEqVAdd w (x0 l)).trans (by rw [← hDifferentiableAtEq]; ring)) fun _ => ⟨hU, rfl⟩
      refine ⟨κ, κ₁, κ₂, hβ κ ▸ κ₃.trans ?_⟩
      change _ + (((D + 2 * ∑ l, (order w (x l)).natAbs : ℕ) : ℝ) - l') * _ ≤ _
      have := mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left lq.le
        (Nat.one_le_cast.2 (Nat.pos_of_ne_zero h0))).trans instValSubrMax.ge) end3
      rw [hb, ← hN, hDifferentiableAtEq, Nat.cast_add, Nat.cast_mul 2, Nat.cast_ofNat]
      linarith
    · refine two (hDifferentiableAtEq ▸ lq) (hDifferentiableAtEq ▸ hW) 0 ?_
      have e : log (w.1 (primorial W)) = _ := logEqVAdd w P0
      have neg : log (w.1 (primorial W)) < 0 :=
          hP.lt_of_ne fun h => h1 (eq_one_of_pos_of_log_eq_zero (w.1.pos P0) h)
      have pos : (1 : ℝ) ≤ order w (primorial W : F) := by
        exact_mod_cast (Int.cast_pos.1 ((mul_pos_iff_of_pos_right lq).1 (by linarith)) :
            0 < order w (primorial W : F))
      rw [hDifferentiableAtEq, e]
      linarith [le_mul_of_one_le_left lq.le pos]
  choose κ κ₁ κ₂ κ₃ using hEtaleCoordinatesBound
  choose κ' key6 keyAux_10 keyAux_9 using key₁
  refine ⟨u, κ, κ', ?_, ?_, κ₂, keyAux_10, ?_⟩
  · rintro ⟨_ | _, _ | _⟩
    · refine u₁ ▸ (AlgOfSizeQuotOfSizeCond.oneNeZeroHspanLe U).trans (U₁.trans ?_)
      linarith [(div_le_iff₀' (by linarith)).2
          (show 3 * ∑ w ∈ fin.toFinset, n w.1 ≤ finrank ℚ F * (6 * (K * J)) by linarith)]
    · refine u₃ ▸ t₁.trans ?_
      have h₁ : ∑ v : InfinitePlace F, v.mult * (n v.1 / W) ≤ ∑ v : InfinitePlace F,
          v.mult * n v.1 :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
            (div_le_self (n0 _) uniformPointsIffValRing) v.mult.cast_nonneg
      have h₂ := sumEqLog ∅
      rw [Finset.sum_empty] at h₂
      linarith [(div_le_iff₀' (by linarith)).2
          (h₁.trans (show _ ≤ finrank ℚ F * (2 * (K * J)) by linarith))]
    · exact lamSm ▸ (AlgOfSizeQuotOfSizeCond.oneNeZeroHspanLe m).trans (by linarith)
    · exact u₄ ▸ (FinitePlaceCore.finrankFinrankPos_6 F M M0).2.trans (by linarith)
  · rintro _ (⟨_, rfl⟩ | ⟨_, rfl⟩)
    exacts [κ₁ _, key6 _]
  simp only [← hβ]
  have fβ : (Function.support fun w : FinitePlace F => log (w (β (κ' w)))).Finite :=
    ((etaleCoordinatesShiftCond 𝓛.s W).biUnion fun κ _ => supportGtLog_4 (β κ)).subset fun w h =>
        Set.mem_biUnion (key6 w).1 h
  obtain ⟨T, hT⟩ := ((((((fβ.union (supportGtLog_4 (∏ l, x l))).union
      (supportGtLog_4 (∏ i, x (.inl i)))).union
    (supportGtLog_4 (m : F))).union (supportGtLog_4 (primorial W : F))).union S.finite_toSet).union
    S₀.finite_toSet).exists_finset_coe
  have sub := hT.ge
  simp only [Set.le_eq_subset, Set.union_subset_iff, Finset.coe_subset] at sub
  obtain ⟨⟨⟨⟨⟨⟨s₁, s₂⟩, s₃⟩, s₄⟩, s₅⟩, s₆⟩, s₇⟩ := sub
  have hInfinitePlaceEq_10 : ∑ v : InfinitePlace F, v.mult * b v.1 + ∑ w ∈ T, b w.1 =
      (D - l' + K + 2) * (∑ v : InfinitePlace F, v.mult * n v.1 + ∑ w ∈ T, n w.1) := by
    have z₁ := infinitePlaceEqZero_2 (Finset.prod_ne_zero_iff.2 fun l _ => x0 l) T s₂
    have z₂ := infinitePlaceEqZero_2 (Finset.prod_ne_zero_iff.2 fun l _ => x0 _) T s₃
    have z₃ := infinitePlaceEqZero_2 m0 T s₄
    have hLtTwoPowSelf := infinitePlaceEqZero_2 P0 T s₅
    simp only [InfinitePlace.coe_apply, FinitePlace.coe_apply] at z₁ z₂ z₃ hLtTwoPowSelf
    simp only [hb, mul_add (InfinitePlace.mult _ : ℝ), mul_sub (InfinitePlace.mult _ : ℝ),
      mul_left_comm (InfinitePlace.mult _ : ℝ), Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
    linear_combination D * z₁ - l' * z₂ - (Fintype.card (σ ⊕ Fin r) * (D + 1) : ℕ) *
        z₃ - (K + 1) * W * hLtTwoPowSelf
  have hSumLeSumEq_4 := Finset.sum_le_sum fun (v : InfinitePlace F) (_ : v ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (κ₃ v) (v.mult.cast_nonneg (α := ℝ))
  have hSumLeSumEq_5 := Finset.sum_le_sum fun w (_ : w ∈ T) => keyAux_9 w
  simp only [mul_add (InfinitePlace.mult _ : ℝ), mul_left_comm (InfinitePlace.mult _ : ℝ),
      Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at hSumLeSumEq_4
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
      Finset.inter_eq_right.2 s₇,
    ← Finset.sum_subset s₆ fun w _ h => sqrtAux_6 w h] at hSumLeSumEq_5
  have h₁ : 2 * (K * (D - l') + 4 * (K + 1) ^ 2) * J ≤ l' * (J / k) := by
    have : (2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) : ℝ) ≤ l' := by
      rw [← Nat.cast_sub hOneLeLogDiscr]; exact_mod_cast hl
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right this J0A]
  have h₂ := mul_le_mul_of_nonneg_left (((le_div_iff₀' (by linarith)).1 U₄).trans
    (show _ ≤ 4 * (finrank ℚ F * (K * J)) by linarith)) (by positivity : (0 : ℝ) ≤ K + 1)
  have submExpEq_5 : (0 : ℝ) ≤ finrank ℚ F * J := by positivity
  rw [infinitePlaceMult_2, finsum_eq_sum_of_support_subset _ s₁]
  linarith [mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg (α := ℝ) l'), mul_nonneg K0 submExpEq_5,
      mul_nonneg K0 (mul_nonneg K0 submExpEq_5),
    mul_le_mul_of_nonneg_left (sumEqLog T) (by linarith : (0 : ℝ) ≤ D - l' + K + 2),
    mul_le_mul_of_nonneg_left h₁ (by linarith : (0 : ℝ) ≤ finrank ℚ F)]
end Arithmetic.RelativeForm
end
end

/- P.M78993 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm.PderivCInrInjective
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.RelativeForm.PderivXSubstitution
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
variable {k : Type} [Field k] {d N : ℕ} {𝓛 : EliminationChart (Fin d) 0} {a : Fin d → k}
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)
omit [Field k] in
/-- 化简后证明和式恒等式。 -/
theorem aevalEq_152 {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x w : ι → k) (n : ι) :
    ∑ l, aeval x (pderiv l (X n : MvPolynomial ι ℤ)) * w l = w n := by
  simp [pderiv_X, Pi.single_apply]
omit [Field k] in
/-- 化简后证明derivationPderiv恒等式。 -/
theorem derivationPderivEq_2 {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k)
    (x w : ι → k) (n : ι) :
    derivationPderiv c x w (X (.inr n) : MvPolynomial (γ ⊕ ι) ℤ) = w n := by
  classical
  simp [derivationPderiv, pderiv_X, Pi.single_apply]
/-- 改写后证明derivationPderiv恒等式。 -/
theorem derivationPderivEqDerivation (c : 𝓛.γ → k) (w : ArithRelativeFormCarrier 𝓛 a ξ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    derivationPderiv c (val4 𝓛 a ξ) w (lift 𝓛 a ξ P) =
      ∑ m, evalAt c a (pderiv (.inr m) P) * ∑ l,
          aeval (val4 𝓛 a ξ) (pderiv l (coordA 𝓛 a ξ m)) * w l := by
  classical
  have hvAux : (fun n => evalAt c (val4 𝓛 a ξ)
      (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (coordA 𝓛 a ξ l)) n :
          MvPolynomial _ ℤ)) =
      Sum.elim c a := by
    simp only [derivationEqAeval]
    exact aevalEqElim 𝓛 a ξ c
  rw [lift, derivationPderivEqAeval, hvAux, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, derivationPderivEqZero_2, mul_zero, Finset.sum_const_zero,
      zero_add,
    derivationPderivEqAeval_2, derivationEqAeval]
/-- 分情形证明和式恒等式。 -/
theorem aevalEq_367 {v : Matrix (Fin 𝓛.s) (Fin d) k}
    (hvAux : ∀ i j, v i (𝓛.e j) = if i = j then 1 else 0)
    (i : Fin 𝓛.s) (m : Fin d) :
    ∑ l, aeval (val4 𝓛 a ξ) (pderiv l (coordA 𝓛 a ξ m)) * tangentCore 𝓛 a ξ v i l = v i m := by
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [coordEqInl, aevalEq_152, hvAux]
    rfl
  · rw [coordEqMvPoly 𝓛 a ξ ⟨m, h⟩]
    simp only [map_sub, pderiv_C, sub_zero, mvPolyAux_197, aevalEq_152, tangentCore, Sum.elim_inr,
      Equiv.apply_symm_apply, variantsAux]
/-- 改写后证明evalAt恒等式。 -/
theorem derivationEqAeval_5 (c : 𝓛.γ → k) (Q : MvPolynomial (Fin d) ℤ) (m : Fin d) :
    evalAt c a (pderiv (.inr m) (rename .inr Q : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ)) =
        aeval a (pderiv m Q) := by
  rw [pderiv_rename Sum.inr_injective, derivationEqAeval, aeval_rename]
  rfl
/-- 改写后证明derivationPderiv为零。 -/
theorem derivationPderivEqZero (c : 𝓛.γ → k) {v : Matrix (Fin 𝓛.s) (Fin d) k}
    (hvAux : UnivDerivationCond 𝓛 c a v)
    (i : Fin 𝓛.s) (δ : VariantsCore 𝓛 a ξ) : derivationPderiv c (val4 𝓛 a ξ) (tangentCore 𝓛 a ξ v i)
        (matrixCard 𝓛 a ξ δ) = 0 := by
  classical
  rcases δ with u | _ | z
  · rw [matrixCard, derivationPderivEqDerivation]
    simp only [aevalEq_367 ξ hvAux.1]
    exact hvAux.2 i u.1 u.2
  · rw [matrixCard, derivationPderivEq, derivationPderivEqZero_3, mvPolyAux_197, rename_X, derivationPderivEq_2]
    simp [tangentCore, variantsAux]
  · rw [matrixCard, derivationPderivEq, derivationPderivEqDerivation, mvPolyAux_197, rename_X, derivationPderivEq_2]
    simp only [aevalEq_367 ξ hvAux.1, derivationEqAeval_5]
    simp [tangentCore, variantsAux]
end Arithmetic.RelativeForm.PderivCInrInjective
end
noncomputable section
namespace Arithmetic.RelativeForm.PderivCInrInjective
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.RelativeForm.PderivXSubstitution
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
variable {k : Type} [Field k] {d N : ℕ} {𝓛 : EliminationChart (Fin d) 0} {a : Fin d → k}
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)
/-- 逐点定义matrixVariants。 -/
def matrixVariants (c : 𝓛.γ → k) : Matrix (VariantsCore 𝓛 a ξ) (VariantsCore 𝓛 a ξ) k :=
  fun δ δ' => evalAt c (val4 𝓛 a ξ) (pderiv (.inr (.inr ((cardOnePt2 𝓛 a ξ).symm δ'))) (matrixCard 𝓛 a ξ δ))
omit [Field k] in
/-- 化简后证明和式恒等式。 -/
theorem aevalEq_292 {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x : ι → k)
    (Q : MvPolynomial ι ℤ)
    (n : ι) : ∑ l, aeval x (pderiv l Q) * (if l = n then 1 else 0) = aeval x (pderiv n Q) := by
  simp
omit [Field k] in
/-- 化简后证明derivationPderiv恒等式。 -/
theorem derivationEq_72 {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k)
    (x : ι → k) (n : ι)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : derivationPderiv c x (fun l => if l = n then 1 else 0) P =
        evalAt c x (pderiv (.inr n) P) := by
  simp [derivationPderiv]
/-- 分情形证明求值恒等式。 -/
theorem aevalEq_350 (m : Fin d) (u : UnivCarrier 𝓛) :
    aeval (val4 𝓛 a ξ) (pderiv (.inr ((cardOnePt2 𝓛 a ξ).symm (.inl u))) (coordA 𝓛 a ξ m)) = if m =
        u.1 then 1 else 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    have hNeA : 𝓛.e j ≠ u.1 := fun he => u.2 (he ▸ univMem2 𝓛 j)
    rw [coordEqInl, pderiv_X, if_neg hNeA]
    simp [Pi.single_apply]
  · rw [coordEqMvPoly 𝓛 a ξ ⟨m, h⟩, mvPolyAux_197]
    simp only [map_sub, pderiv_C, sub_zero, pderiv_X, Pi.single_apply, Sum.inr.injEq,
        Equiv.apply_eq_iff_eq,
      Sum.inl.injEq, Subtype.ext_iff]
    split_ifs <;> simp_all
/-- 分情形证明求值为零。 -/
theorem aevalEqZero_45 (m : Fin d) (ε : Unit ⊕ AevalCarrier a ξ) :
    aeval (val4 𝓛 a ξ) (pderiv (.inr ((cardOnePt2 𝓛 a ξ).symm (.inr ε))) (coordA 𝓛 a ξ m)) = 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [coordEqInl, pderiv_X]
    simp [Pi.single_apply]
  · rw [coordEqMvPoly 𝓛 a ξ ⟨m, h⟩, mvPolyAux_197]
    simp [pderiv_X, Pi.single_apply]
/-- 改写后证明evalAt恒等式。 -/
theorem derivationEq_68 (c : 𝓛.γ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) (δ : VariantsCore 𝓛 a ξ) :
    evalAt c (val4 𝓛 a ξ) (pderiv (.inr (.inr ((cardOnePt2 𝓛 a ξ).symm δ))) (lift 𝓛 a ξ P)) =
      ∑ m, evalAt c a (pderiv (.inr m) P) *
        aeval (val4 𝓛 a ξ) (pderiv (.inr ((cardOnePt2 𝓛 a ξ).symm δ)) (coordA 𝓛 a ξ m)) := by
  classical
  rw [← derivationEq_72, derivationPderivEqDerivation]
  simp only [aevalEq_292]
/-- 改写后证明matrixVariants恒等式。 -/
theorem matrixVariants_5 (c : 𝓛.γ → k) (u u' : UnivCarrier 𝓛) :
    matrixVariants (a := a) ξ c (.inl u) (.inl u') = evalAt c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
  rw [matrixVariants, matrixCard, derivationEq_68]
  simp only [aevalEq_350, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
/-- 改写后证明matrixVariants为零。 -/
theorem matrixVariants_4 (c : 𝓛.γ → k) (u : UnivCarrier 𝓛) (ε : Unit ⊕ AevalCarrier a ξ) :
    matrixVariants (a := a) ξ c (.inl u) (.inr ε) = 0 := by
  rw [matrixVariants, matrixCard, derivationEq_68]
  simp [aevalEqZero_45]
/-- 改写后证明matrixVariants恒等式。 -/
theorem matrixVariants_3 (c : 𝓛.γ → k) (ε ε' : Unit ⊕ AevalCarrier a ξ) :
    matrixVariants (a := a) ξ c (.inr ε) (.inr ε') = if ε = ε' then 1 else 0 := by
  classical
  rcases ε with _ | z
  · simp only [matrixVariants, matrixCard, mvPolyAux_197, rename_X, map_sub, pderiv_X, Pi.single_apply,
        Sum.inr.injEq,
      Equiv.apply_eq_iff_eq, map_one, Derivation.map_one_eq_zero, sub_zero]
    split_ifs <;> simp_all [eq_comm]
  · rw [matrixVariants, matrixCard, map_sub, map_sub, derivationEq_68]
    simp only [aevalEqZero_45, mul_zero, Finset.sum_const_zero, sub_zero, mvPolyAux_197,
        rename_X, pderiv_X,
      Pi.single_apply, Sum.inr.injEq, Equiv.apply_eq_iff_eq]
    split_ifs <;> simp_all [eq_comm]
/-- 逐点验证Matrix.of非零。 -/
theorem matrixNeZero_58 (c : 𝓛.γ → k) (hS : LamAevalCond 𝓛 c a) :
    (Matrix.of fun u u' : UnivCarrier 𝓛 => evalAt c a (pderiv (.inr u'.1) (𝓛.R u.1))).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨w, hw, hInlEq_3⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hw
  have key := hS.2 (fun l => if h : l ∈ Finset.univ.map 𝓛.e then 0 else w ⟨l, h⟩)
      (fun l hl => by simp [hl])
    (fun i hi => ?_)
  · funext u
    simpa [u.2] using congrFun key u.1
  · have h1 := congrFun hInlEq_3 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ Finset.univ.map 𝓛.e)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [l.2]), zero_add, ← h1]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [pderivEqAeval_2, aevalEq_15, dif_neg u.2, mul_comm]
/-- 用外延性验证matrixVariants非零。 -/
theorem matrixVariants_2 (c : 𝓛.γ → k) (hS : LamAevalCond 𝓛 c a) :
    (matrixVariants (a := a) ξ c).det ≠ 0 := by
  classical
  have h12 : (matrixVariants (a := a) ξ c).toBlocks₁₂ = 0 := by
    ext u ε
    exact matrixVariants_4 ξ c u ε
  have memComplSingletonIff_2 : (matrixVariants (a := a) ξ c).toBlocks₂₂ = 1 := by
    ext ε ε'
    rw [Matrix.toBlocks₂₂, Matrix.of_apply, matrixVariants_3, Matrix.one_apply]
  have h11Core : (matrixVariants (a := a) ξ c).toBlocks₁₁ = Matrix.of fun u u' : UnivCarrier 𝓛 =>
      evalAt c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
    ext u u'
    exact matrixVariants_5 ξ c u u'
  rw [← Matrix.fromBlocks_toBlocks (matrixVariants (a := a) ξ c), h12, Matrix.det_fromBlocks_zero₁₂,
      memComplSingletonIff_2, Matrix.det_one, mul_one,
    h11Core]
  exact matrixNeZero_58 c hS
/-- 改写后证明求值恒等式。 -/
theorem aevalEqDerivation_5 (c : 𝓛.γ → k) (i j : Fin (uNeRk 𝓛 a ξ)) :
    aeval (val4 𝓛 a ξ) (pderiv (Sum.inr j : ArithRelativeFormCarrier 𝓛 a ξ)
        (subst c (matrixCard 𝓛 a ξ (cardOnePt2 𝓛 a ξ i)))) =
      evalAt c (val4 𝓛 a ξ) (pderiv (.inr (.inr j)) (matrixCard 𝓛 a ξ (cardOnePt2 𝓛 a ξ i))) := by
  classical
  rw [PderivXSubstitution.pderivEqAeval_2, PderivXSubstitution.aevalEq_15]
/-- 用外延性验证求值非零。 -/
theorem aevalNeZero_13 (c : 𝓛.γ → k) (hS : LamAevalCond 𝓛 c a) :
    aeval (val4 𝓛 a ξ) (Arithmetic.V.SubIffFam.matrixDependent fun j => subst c ((supportMatrix 𝓛 a ξ).ρ j)) ≠ 0 := by
  classical
  rw [Arithmetic.V.SubIffFam.matrixDependent, AlgHom.map_det]
  have hE : (aeval (val4 𝓛 a ξ)).mapMatrix
      (Matrix.of fun i j => pderiv (.inr j) (subst c ((supportMatrix 𝓛 a ξ).ρ i))) =
      (matrixVariants (a := a) ξ c).submatrix (cardOnePt2 𝓛 a ξ) (cardOnePt2 𝓛 a ξ) := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
        matrixVariants,
      Equiv.symm_apply_apply]
    exact aevalEqDerivation_5 ξ c i j
  rw [hE, Matrix.det_submatrix_equiv_self]
  exact matrixVariants_2 ξ c hS
end Arithmetic.RelativeForm.PderivCInrInjective
end
noncomputable section
namespace Arithmetic.RelativeForm.PderivCInrInjective
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.submoduleMatrix.CoreNatAbs
/-- 改写后证明supportCoeff恒等式。 -/
theorem renameEq_3 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    supportCoeff (rename f P) = supportCoeff P := by
  classical
  unfold supportCoeff
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h =>
      Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]
/-- 改写后证明差的上界。 -/
theorem subLeAdd_3 {σ : Type} (P Q : MvPolynomial σ ℤ) : supportCoeff (P - Q) ≤
    supportCoeff P + supportCoeff Q := by
  rw [sub_eq_add_neg]
  exact (supportCoeffBound_3 _ _).trans (by rw [supportCoeffEq])
/-- 改写后证明MatDer。 -/
theorem mvPolyAux_78 {σ : Type} (n : σ) : MatDer 2 1 (X n : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X n).le, ?_⟩
  rw [X, supportCoeffLeNatAbs]
  norm_num
/-- 由整数约束推出MatDer。 -/
theorem mvPolyAux_523 {σ : Type} (n : σ) {t : ℤ} (ht : t.natAbs ≤ 1) :
    MatDer 2 1 (X n - C t : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X n).le (by rw [totalDegree_C]; omega)),
    (subLeAdd_3 _ _).trans ?_⟩
  rw [X, C_apply, supportCoeffLeNatAbs, supportCoeffLeNatAbs]
  norm_num
  omega
/-- 逐步推得求值的上界。 -/
theorem aevalLeSupportCoeff {σ τ : Type} {b : ℕ} (Φ : σ → MvPolynomial τ ℤ) (hΦ : ∀ m, MatDer 2 1 (Φ m))
    {P : MvPolynomial σ ℤ} (hP : BddDegA b P) :
    (aeval Φ P).totalDegree ≤ b ∧ supportCoeff (aeval Φ P) ≤ 2 ^ b * 2 ^ b := by
  have hm : ∀ m ∈ P.support, 1 * (m.sum fun _ e => e) ≤ b := fun m hm => by
    rw [one_mul]
    exact (le_totalDegree hm).trans hP.1
  rw [P.as_sum, map_sum]
  constructor
  · exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun m hm' => (aevalLeSum Φ hΦ m _).1.trans (hm m hm'))
  · refine (supportCoeffBound _ _).trans ?_
    calc ∑ m ∈ P.support, supportCoeff (aeval Φ (monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ b := Finset.sum_le_sum fun m hm' =>
          (aevalLeSum Φ hΦ m _).2.trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hm m hm')))
      _ = (∑ m ∈ P.support, (P.coeff m).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_right _ hP.2
variable {k : Type} [Field k] {d N : ℕ} (𝓛 : EliminationChart (Fin d) 0) (a : Fin d → k)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)
/-- 分情形证明MatDer。 -/
theorem coordAux_12 (l : Fin d) : MatDer 2 1 (coordA 𝓛 a ξ l) := by
  by_cases h : l ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [coordEqInl]
    exact mvPolyAux_78 _
  · rw [coordEqMvPoly 𝓛 a ξ ⟨l, h⟩, mvPolyAux_197]
    exact mvPolyAux_523 _ (shiftLeOne a l)
/-- 改写后证明MatDer。 -/
theorem elimGtInl (m : 𝓛.γ ⊕ Fin d) :
    MatDer 2 1 (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (coordA 𝓛 a ξ l)) m :
      MvPolynomial (𝓛.γ ⊕ ArithRelativeFormCarrier 𝓛 a ξ) ℤ) := by
  rcases m with g | l
  · exact mvPolyAux_78 _
  · have h := coordAux_12 𝓛 a ξ l
    exact ⟨(totalDegree_rename_le _ _).trans
        h.1, by rw [Sum.elim_inr, renameEq_3 Sum.inr_injective]; exact h.2⟩
/-- 由elimGtInl推出lift的上界。 -/
theorem liftLeSupportCoeff {b : ℕ} {P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ} (hP : BddDegA b P) :
    (lift 𝓛 a ξ P).totalDegree ≤ b ∧ supportCoeff (lift 𝓛 a ξ P) ≤ 2 ^ b * 2 ^ b :=
  aevalLeSupportCoeff _ (elimGtInl 𝓛 a ξ) hP
/-- 由trans推出BddDegA。 -/
theorem boundedDegreeRename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial σ ℤ}
    (hP : BddDegA b P) : BddDegA b (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (renameEq_3 hf P).trans_le hP.2⟩
/-- 由整数约束推出BddDegA。 -/
theorem boundedDegreeMatrixCard {g e : ℕ} (hg : 𝓛.CardAbs g) (equivFinAux_5 : e ≤ g) (hξ : ∀ i, BddDegA e (ξ i))
    (δ : VariantsCore 𝓛 a ξ) :
    BddDegA (2 * g + 1) (matrixCard 𝓛 a ξ δ) := by
  have h2 : ∀ n : ℕ, n ≤ g → 2 ^ n * 2 ^ n ≤ 2 ^ (2 * g) := fun n hn => by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (2 * g + 1) = 2 ^ (2 * g) + 2 ^ (2 * g) := by ring
  have h4 : 1 ≤ 2 ^ (2 * g) := Nat.one_le_two_pow
  rcases δ with u | _ | z
  · have h := liftLeSupportCoeff 𝓛 a ξ (hg.2.1 u.1)
    exact ⟨h.1.trans (by omega), h.2.trans ((h2 g le_rfl).trans (by omega))⟩
  · rw [matrixCard, mvPolyAux_197, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (by simp)),
      (subLeAdd_3 _ _).trans ?_⟩
    rw [X, supportCoeffLeNatAbs, supportCoeffEqOne]
    omega
  · have h := liftLeSupportCoeff 𝓛 a ξ (boundedDegreeRename Sum.inr_injective (hξ z.1))
    rw [matrixCard, mvPolyAux_197, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega))
        (h.1.trans (by omega))),
      (subLeAdd_3 _ _).trans ?_⟩
    rw [X, supportCoeffLeNatAbs]
    have := (h.2.trans (h2 e equivFinAux_5))
    simp only [Int.natAbs_one]
    omega
/-- 由整数约束推出supportMatrix。 -/
theorem supportMatrix_2 {g e : ℕ} (hg : 𝓛.CardAbs g) (equivFinAux_5 : e ≤ g) (hξ : ∀ i, BddDegA e (ξ i)) :
    (supportMatrix 𝓛 a ξ).CardAbs (2 * g + 1) :=
  ⟨hg.1.trans (by omega), fun _ => ⟨by simp [supportMatrix], by simp [supportMatrix]⟩,
    fun j => boundedDegreeMatrixCard 𝓛 a ξ hg equivFinAux_5 hξ (cardOnePt2 𝓛 a ξ j)⟩
/-- 逐步推得所需的P存在。 -/
theorem boundedDegreeEqAeval_2 {e : ℕ} (he : 0 < e) (hξ : ∀ i, BddDegA e (ξ i)) (l : ArithRelativeFormCarrier 𝓛 a ξ) :
    ∃ P : MvPolynomial (Fin d) ℤ, BddDegA e P ∧ val4 𝓛 a ξ l = aeval a P := by
  have h2 : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  rcases l with j | j
  · refine ⟨X (𝓛.e j), ⟨(totalDegree_X _).trans_le he, ?_⟩, by simp [val4]⟩
    have := (mvPolyAux_78 (𝓛.e j)).2
    exact this.trans (by simpa using h2)
  · simp only [val4, Sum.elim_inr]
    rcases cardOnePt2 𝓛 a ξ j with u | _ | z
    · have hs := mvPolyAux_523 u.1 (t := -shift a u.1) (by simpa using shiftLeOne a u.1)
      refine ⟨X u.1 - C (-shift a u.1), ⟨hs.1.trans he, hs.2.trans (by simpa using h2)⟩, ?_⟩
      simp [variantsAux_2]
    · exact ⟨1, ⟨by simp, by rw [← supportCoeff, supportCoeffEqOne]; exact Nat.one_le_two_pow⟩, by
          simp [variantsAux_2]⟩
    · exact ⟨ξ z.1, hξ z.1, rfl⟩
end Arithmetic.RelativeForm.PderivCInrInjective
end
end

/- P.M21622 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
namespace Arithmetic.RelativeForm
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam PderivCInrInjective
/-- 逐点验证该结论。 -/
theorem totalDegreeCard : NumberFieldMatrixCond_6 := by
  intro k _ _ d g e N 𝓛 c a v ξ he equivFinAux_5 hg hS hvAux hξ ha
  have hr : 𝓛.s + uNeRk 𝓛 a ξ ≤ d + N + 1 := by
    have h1 : Fintype.card (UnivCarrier 𝓛) = d - 𝓛.s := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_map, Finset.card_univ,
          Fintype.card_fin,
        Fintype.card_fin]
    have h2 : 𝓛.s ≤ d := by simpa using Finset.card_le_univ (Finset.univ.map 𝓛.e)
    have h3 : Fintype.card (AevalCarrier a ξ) ≤ N := by
      simpa using Fintype.card_le_of_injective _
          (Subtype.val_injective (p := fun i => aeval a (ξ i) ≠ 0))
    simp only [uNeRk, VariantsCore, Fintype.card_sum, Fintype.card_unit]
    omega
  have hT : ∀ j : Fin 𝓛.s, j ∈ Finset.univ.map (supportMatrix 𝓛 a ξ).e := fun j =>
    Finset.mem_map_of_mem (supportMatrix 𝓛 a ξ).e (Finset.mem_univ j)
  refine ⟨uNeRk 𝓛 a ξ, supportMatrix 𝓛 a ξ, c, val4 𝓛 a ξ, tangentCore 𝓛 a ξ v, tangentCore 𝓛 a ξ v,
    fun z => .inr ((cardOnePt2 𝓛 a ξ).symm (.inr (.inr z))), Fintype.card_pos_iff.2 ⟨.inr (.inl ())⟩,
        hr, rfl,
    supportMatrix_2 𝓛 a ξ hg equivFinAux_5 hξ, rfl, ?_, rfl, fun z => ⟨by simp [val4, variantsAux_2], fun j => by
      simp [tangentCore, variantsAux]⟩, boundedDegreeEqAeval_2 𝓛 a ξ he hξ⟩
  exact
    { ne_zero := valuationEqNeZero ξ ha
      zero := fun i => derivationEqZero_3 ξ c hS (cardOnePt2 𝓛 a ξ i)
      hAevalNeZero := aevalNeZero_13 ξ c hS
      etale := ⟨fun i hi => absurd (hT i) hi, fun w hw _ => funext fun l => hw l (hT l)⟩
      dual := fun i j => rfl
      tangent := fun i m => derivationPderivEqZero ξ c hvAux i (cardOnePt2 𝓛 a ξ m)
      existsSubmSpan := fun i j => rfl
      cAux := fun i => ⟨fun m => derivationPderivEqZero ξ c hvAux i (cardOnePt2 𝓛 a ξ m),
        fun j hj => absurd (hT j) hj⟩ }
end Arithmetic.RelativeForm
end

/- P.M26645 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
namespace Arithmetic.RelativeForm
/-- 按相对次数与精度参数汇总四组辅助估计，同时得到递推常数界及幂塔界。 -/
theorem relativeBounds : (∀ r n, RelativeAt r n (arithRelativeForm_2 r n) (arithRelativeForm_3 r n)) ∧ RelativeTowerBound :=
  combineRelativeBounds
    ⟨maxStep, shortFilter, hcalcCard_2, bGtCancel, hstepNumBound_2, ClsPrimesCond.levelsConclusionScaleDenominator,
        bGtLift,
      arithRelativeForm_4⟩
    ⟨valuationEqArch, arithOne_4, bGtHc, hgateTotalDegree⟩
    ⟨hcongStepHunitOrder, lmulCharpolyPowerSeries, fEqArith, algebraicClosureArith, toAlgebraOfAlgebraMapEq, keyMaximalIdeal,
        subNeZeroFinitePlace,
      ClsPrimesCond.finitePlaceRangeFilter, ClsPrimesCond.linearPlace, mvPolyFactorial⟩
    ⟨basisCard, hstepPowerSeries, cutUniv, hstepHsize_2, inlInr_28, totalDegreeCard,
        lmulCharpoly_2, leTransMulLeMulOfNonnegLeft,
      hsizePowBound, dualContractionCoordinateCompare, bGtFactorial⟩
/-- 选取常数仅依赖于次数及精度的幂塔估计。 -/
theorem relativeTowerBound : RelativeTowerBound := relativeBounds.2
end Arithmetic.RelativeForm
end

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。

P.M26645 的 w290036 给出相对次数为 r 时的三层幂塔界。P.M79240 的 w180504
令基域为有理数域，再以绝对次数 d 代入 r。高度、根基、对数判别式均除以 d。
每个有限处只要在 x 或 x − 1 处的赋值异于一，便贡献一次对数范数。
-/

/-- 对有理数域应用相对界，以判别式为一及对数为零化简余项。 -/
theorem Conjectures.Goldbach.AlreadFieldsGeneral : (by
  classical
  exact
    let absoluteLogHeight {F : Type} [Field F] [NumberField F] (x : F) : ℝ := Height.logHeight₁ x / Module.finrank ℚ F
    let logarithmicRadical {F : Type} [Field F] [NumberField F] (x : F) : ℝ :=
      (∑ᶠ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ F
    let SharpInequalityAt (d : ℕ) (ε C : ℝ) : Prop :=
      ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
        absoluteLogHeight x ≤ (1 + ε) * (logarithmicRadical x + Real.log |(NumberField.discr F : ℝ)| / d) + C
    ∀ d n : ℕ,
      SharpInequalityAt d (1 / (n + 1)) (2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)) := by
  exact Arithmetic.RelativeForm.sharpInequalityOfRelative Arithmetic.RelativeForm.relativeTowerBound
