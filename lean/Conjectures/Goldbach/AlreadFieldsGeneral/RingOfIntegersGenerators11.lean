import Conjectures.Goldbach.AlreadFieldsGeneral.BoundedFiltrationIntegrals
import Conjectures.Goldbach.AlreadFieldsGeneral.RandomIntegerVariables
import Conjectures.Goldbach.AlreadFieldsGeneral.RingOfIntegersGenerators3
import Conjectures.Goldbach.AlreadFieldsGeneral.RingOfIntegersGenerators4
import Conjectures.Goldbach.AlreadFieldsGeneral.RingOfIntegersGenerators6
import Conjectures.Goldbach.AlreadFieldsGeneral.RingOfIntegersGenerators8
import Conjectures.Goldbach.AlreadFieldsGeneral.RingOfIntegersGenerators9
import Conjectures.Goldbach.AlreadFieldsGeneral.WittCellGeometry
import Conjectures.Goldbach.AlreadFieldsGeneral.WordMatrices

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

/- P.M25942 -/
/- 用格点计数比较盒中的平均值与秩。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
/-- 由线性关系推出交的上界。 -/
private theorem monoInfLeLe {L : Type*} [CRL L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (hZImpl : Z ≤ Y ⊔ V' ⊔ T) : val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have cut : V ⊓ (Y ⊔ V') ≤ Y := by
    have h : Y ⊔ V' ≤ Y ⊓ V ⊔ V' := sup_le (hY.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right
    refine (inf_le_inf_left V h).trans ?_
    rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, hV.symm.inf_eq_bot, sup_bot_eq]
    exact inf_le_left
  have h₁ : val (E ⊓ Z) ≤ val (E ⊓ (Y ⊔ V' ⊔ T)) := RLat.strictMonotoneLe (inf_le_inf_left E hZImpl)
  have h₂ := RLat.subLeAdd E (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)
  have h₃ := RLat.val_sup_add_val_inf (Y ⊔ V') T
  have h₄ := CRL.padicNonneg ((Y ⊔ V') ⊓ T)
  have h₅ : val (E ⊓ (Y ⊔ V')) ≤ val (E ⊓ Y) :=
    RLat.strictMonotoneLe (le_inf inf_le_left ((inf_le_inf_right _ hE).trans cut))
  linarith
section measurabilityAux
variable {K : Type} [Field K] {M : FMS.{0} K}
/-- 改写后证明秩恒等式。 -/
private theorem polynomialEq_46 {g : M.toSMS.saEnd} {f : Polynomial K} (hf : f.coeff 0 = 1) {n : ℕ} {A : M.Sub Unit}
    (hA : A ≤ Sub.sub18 (g ^ n) ⊥) : rank (A.sub3 (Polynomial.aeval g f) : M.Sub Unit) = rank A := by
  have isRelBind : IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have h := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at h
    linear_combination -h⟩
  obtain ⟨a, b, hab⟩ := isRelBind.pow_right (n := n)
  have one : Polynomial.aeval g a * Polynomial.aeval g f + Polynomial.aeval g b * g ^ n = 1 := by
    simpa using congrArg (Polynomial.aeval g) hab
  have bot : A ⊓ Sub.sub18 (Polynomial.aeval g f) ⊥ = ⊥ := by
    refine le_bot_iff.1 ((Sub.aId4 _).ge.trans ?_)
    rw [← one]
    refine (Sub.addBd11 _ _ _).trans (sup_le ?_ ?_) <;> rw [Sub.mul15] <;>
      refine (Sub.monotoneLLe _ ((Sub.galConnectionSub _).l_le ?_)).trans (Sub.subEqBot5 _).le
    exacts [inf_le_right, inf_le_left.trans hA]
  rw [sub6 (Polynomial.aeval g f) A, bot, FMS.rank_bot, add_zero]
/-- 改写后证明求值的上界。 -/
private theorem polynomialLeB {g : M.toSMS.saEnd} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ Sub.sub18 (g ^ n) ⊥) (h : ∀ i ≤ n, A.sub3 (g ^ i) ≤ B) : A.sub3 (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.sumLeB fun i _ => (Sub.smulMemLe _ _ _).trans ?_
  rcases le_total i n with hi | hi
  · exact h i hi
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add, Sub.mul15]
    exact ((Sub.monotoneLLe _ ((Sub.galConnectionSub _).l_le hA)).trans (Sub.subEqBot5 _).le).trans bot_le
end measurabilityAux
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
namespace ResidueParameter
variable (S : ResidueParameter dep)
/-- 由ceil_lt_add_one推出S.submAux_35的上界。 -/
private theorem submLtAdd : (S.submAux_35 : ℝ) < S.P.N + 1 := Nat.ceil_lt_add_one S.valPos7.le
/-- 由多项式不等式推出S.P.N的上界。 -/
private theorem posCardLe : 8 ≤ S.P.N := by
  have h₁ := S.factorialBoundValuePosLe
  have h₂ := S.ok.cardDepLe
  have h₃ := S.ok.ε_pos
  have h₄ : (0 : ℝ) ≤ Fintype.card (WCP.inrE dep) * S.P.ε := by positivity
  rw [S.ok.variableChangeEq] at h₁
  nlinarith [S.valPos7]
/-- 由S.P.msSr推出MeasurableSet。 -/
private theorem measurableSetBound_6 (c : ℝ) :
    MeasurableSet (S.P.srCl ∩ {ω | ∀ β' : WCP.inrE dep, S.P.y ω β' ≤ c}) := by
  have := S.P.msSr (B := WCP.inrE dep)
  refine S.P.msSetSr2.inter ?_
  measurability
/-- 由线性关系推出S.P.y非负。 -/
private theorem valueNonneg_185 {ω : srA (WCP.inrE dep)} (h : ω ∈ S.P.srCl) (β : WCP.inrE dep) :
    0 ≤ (ω β).2 ∧ (ω β).2 < S.P.y ω β := by
  have h₁ := (h.1 β).2
  simp only [morGt] at h₁
  exact ⟨(h.2 β).1, by simp only [BindD.y]; linarith⟩
/-- 由多项式不等式推出乘积的上界。 -/
private theorem fIffLeCard : (exCastSubmat (fIff dep) S.κ).real (S.P.srCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submAux_35 + 2}) ≤
    2 * (S.P.r * (3 * S.P.N) ^ Fintype.card (WCP.inrE dep)) := by
  have hN := S.posCardLe
  have hNBd4 := S.submLtAdd
  let G : Set (WCP.inrE dep → ℝ) := Set.Icc 0 fun _ => 3 * S.P.N
  have sub : S.P.srCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submAux_35 + 2} ⊆ S.P.subringAux_55 G := fun ω h =>
    ⟨h.1.1, fun β => (S.valueNonneg_185 h.1 β).1, fun β => by linarith [(S.valueNonneg_185 h.1 β).2, h.2 β]⟩
  have intE : volume.real G = (3 * S.P.N) ^ Fintype.card (WCP.inrE dep) := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal fun _ => by simp only [Pi.zero_apply]; linarith]
    simp
  have flat := S.ok.hMulBound_9 G measurableSet_Icc fun x hx β => ⟨hx.1 β, by linarith [hx.2 β]⟩
  rw [intE] at flat
  have pos : 0 ≤ S.P.r * (3 * S.P.N) ^ Fintype.card (WCP.inrE dep) := by have := S.ok.r_pos; positivity
  have small : 10 * Fintype.card (WCP.inrE dep) * S.P.ε ≤ 1 := by nlinarith [S.ok.cardDepLe, S.ok.ε_pos]
  refine (measureReal_mono sub).trans ?_
  nlinarith [(abs_le.1 flat).2, mul_le_mul_of_nonneg_right small pos]
/-- 由多项式不等式推出秩的上界。 -/
private theorem cellLeCard (β : WCP.inrE dep) :
    rank (S.X.C.cell (S.P.srCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submAux_35 + 2}) ⊓
      S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.submAux_35)) ≤
      2 * (S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep))) := by
  refine (S.X.meet β _ (S.P.A + S.P.Δ - 2 * S.submAux_35 - 2) _ S.P.s (S.measurableSetBound_6 _) S.ok.hValueNonneg_16
    fun ω h => ⟨?_, ?_⟩).trans ?_
  · have := h.2 β
    simp only [BindD.y] at this
    linarith
  · obtain ⟨h₀, h₁⟩ := S.valueNonneg_185 h.1 β
    have completionE := S.ok.completionE β
    simp only [BindD.y] at h₁
    have hj : (0 : ℝ) < (fIff dep β : ℝ) + 1 := by positivity
    have key : (ω β).1 + (fIff dep β * (ω β).1 + (ω β).2) / (fIff dep β + 1) + (S.P.A + S.P.Δ) / (fIff dep β + 1) ≤
        2 * (S.P.A + S.P.Δ) := by
      rw [add_assoc, ← add_div, ← le_sub_iff_add_le', div_le_iff₀ hj]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (fIff dep β)) (h₀.trans h₁.le)]
    linarith [S.submLtAdd, S.valPos7]
  · rw [S.X.law]
    refine (mul_le_mul_of_nonneg_left S.fIffLeCard (Real.exp_pos _).le).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left S.ok.small S.ok.r_pos.le]
/-- 用反证法证明秩的上界。 -/
theorem liftLeCard (β : WCP.inrE dep) :
    rank (S.m.lift (S.X.C.cell (S.P.srCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submAux_35 + 2})) ⊓
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.submAux_35))) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := by
  have meet := S.cellLeCard β
  set E := S.X.C.cell (S.P.srCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submAux_35 + 2}) with hE
  set Y := S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.submAux_35) with hY
  let T : Set (srA (WCP.inrE dep)) := {ω | ∃ β, S.P.R ≤ (ω β).2}
  have hT : MeasurableSet T := by measurability
  have hV := S.P.msSetSr4 (B := WCP.inrE dep)
  have hK : S.X.smMat5 S.P ≤ S.X.C.cell S.P.sr49ᶜ ⊔ S.X.C.cell T := by
    rw [← S.X.C.hCell2 _ _ hV.compl hT]
    refine S.X.C.cellBd (S.P.msSetSr.diff S.P.msSetSr2) (hV.compl.union hT)
      (LE.le.eventuallySubset fun ω h => ?_)
    by_contra hω
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, T, Set.mem_ofPred_eq, not_exists, not_le] at hω
    exact h.2 ⟨hω.1, fun β' => ⟨(h.1 β').2, hω.2 β'⟩⟩
  have keep : Y = Y ⊓ S.X.C.cell S.P.sr49 ⊔ Y ⊓ S.X.C.cell S.P.sr49ᶜ :=
    S.X.single26 β _ {v | ∀ β', S.P.A ≤ v β' ∧ v β' < S.P.A + S.P.Δ} (by measurability)
  have logA : rank (E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.smMat5 S.P)) ≤ rank (E ⊓ Y) + val (S.X.C.cell T) :=
    monoInfLeLe (S.X.C.isComplCell hV) keep
      (S.X.C.cellBd (S.measurableSetBound_6 _) hV (LE.le.eventuallySubset fun ω h => h.1.1))
      (by rw [sup_assoc]; exact sup_le_sup inf_le_left hK)
  rw [S.X.C.hCellEqReal T hT, S.X.law] at logA
  rw [← S.m.hLiftEq Y, ← S.m.lift_inf _ _ le_sup_right]
  refine (S.m.logLePow _).trans ?_
  have pos : 0 ≤ S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := measureReal_nonneg.trans S.ok.tail
  linarith [powSucc (inf_le_left : E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.smMat5 S.P) ⊓ S.X.M S.P ≤ _), S.ok.tail,
    valNonneg5 (E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.smMat5 S.P) ⊓ S.X.smMat5 S.P)]
/-- 改写后证明幂恒等式。 -/
private theorem mulEqEqMvPoly (β : WCP.inrE dep) (i : ℕ) :
    S.mulEq β ^ i = S.h.μ (MvPolynomial.X β ^ (S.p ^ β.1.2 * i)) := by
  rw [mulEq, ← pow_mul, map_pow]
/-- 清分母后证明幂的上界。 -/
private theorem mulEqBound (β : WCP.inrE dep) (i : ℕ) {H H' : Set (WCP.inrE dep → ℕ)}
    (h : ∀ d ∈ H, ∀ d', S.comapA d' β = S.comapA d β + i → (∀ β' ≠ β, S.comapA d' β' = S.comapA d β') → d' ∈ H') :
    (S.m.a.G.midFldGt H).sub3 (S.mulEq β ^ i) ≤ S.m.a.G.midFldGt H' := by
  have mv := S.mvPolyMonomial_2 (Finsupp.single β (S.p ^ β.1.2 * i))
  rw [← MvPolynomial.X_pow_eq_monomial, ← mulEqEqMvPoly] at mv
  refine (S.m.a.G.sBdSubIdLe (fun d => (?_ : _ = _ * S.m.a.G.π d).trans (congrArg (· * _) (mv d))) H).trans
    (S.m.a.G.sSubLe ?_)
  · rw [mul_assoc, S.m.a.G.idem]
  · rintro _ ⟨d, hd, rfl⟩ -
    refine h d hd _ ?_ fun β' hβ => ?_
    · have hp : (S.p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.hp.out.ne_zero
      simp only [WittGeo.comapA, Pi.add_apply, Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul]
      push_cast
      field_simp
      ring
    · simp [WittGeo.comapA, Finsupp.single_eq_of_ne hβ]
/-- 由线性关系推出乘积的上界。 -/
private theorem comapLeLift : S.m.a.G.midFldGt {d | ∀ β', S.comapA d β' ≤ 2 * S.submAux_35} ≤
    S.m.lift (S.X.C.cell (S.P.srCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submAux_35 + 2})) := by
  refine S.m.a.G.coordLeZero fun d hd => (S.m.liftBound_2 d).trans (S.m.mono (S.X.C.cellBd ?_ (S.measurableSetBound_6 _)
    (LE.le.eventuallySubset fun ω h => ⟨h.1, fun β' => ?_⟩)))
  · have := S.P.msSr (B := WCP.inrE dep)
    refine S.P.msSetSr2.inter ?_
    measurability
  · linarith [(abs_le.1 (h.2 β')).2, hd β']
/-- 逐点验证幂的上界。 -/
private theorem depComap (β : WCP.inrE dep) {J : S.m.N.toSMS.saEnd}
    (hJA : J ∈ WCP.iteratedPreimage S.p (midCl S.p) (dep := WCP.elimInrDep dep) S.m.a.T
      fun w => w β ≤ 2 * S.p ^ (S.ddA + β.1.2) ∧ ∀ β' ≠ β, w β' = 0) :
    (S.m.a.G.midFldGt {d | S.comapA d β ≤ S.submAux_35}).sub3
      (idealSpan S.m.a.T (WCP.wittVec2 S.p (midCl S.p) (Pi.single β ((S.p : ℤ) ^ β.1.2))) * J) ≤
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.submAux_35)) := by
  have evalEqCard : eval3 {β} = Pi.single β 1 := by
    funext β'
    simp [eval3, Pi.single_apply]
  rw [Sub.mul15, ← evalEqCard]
  refine (Sub.monotoneLLe _ (S.depSubm_2 hJA _)).trans (S.m.a.G.sBd3 ?_)
  rintro _ ⟨d, hd, w, hw, rfl⟩
  refine S.m.move _ _ _ _ ?_
  have hp : (0 : ℝ) < (S.p : ℝ) ^ (S.ddA + β.1.2) := pow_pos (Nat.cast_pos.2 S.hp.out.pos) _
  have hw' : (w β : ℝ) / (S.p : ℝ) ^ (S.ddA + β.1.2) ≤ 2 := (div_le_iff₀ hp).2 (by exact_mod_cast hw.1)
  have add : S.comapA (d + w) β = S.comapA d β + (w β : ℝ) / (S.p : ℝ) ^ (S.ddA + β.1.2) := by
    simp only [WittGeo.comapA, Pi.add_apply, Nat.cast_add, add_div]
  rw [Finset.sum_singleton]
  linarith [show S.comapA d β ≤ S.submAux_35 from hd]
/-- 由线性关系推出秩的上界。 -/
theorem subLeCard_4 (β : WCP.inrE dep) :
    rank (Sub.sub18 (S.mulEq β ^ S.submAux_35) ⊥ ⊓ S.m.a.G.midFldGt {d | S.comapA d β ≤ S.submAux_35 ∧ ∀ β', S.comapA d β' ≤ 2 * S.submAux_35}) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := by
  obtain ⟨J, hJA, f, hf, e⟩ := S.h.lift.top β
  replace e : _ = Polynomial.aeval (S.mulEq β) f := e
  rw [← polynomialEq_46 hf inf_le_left]
  refine (powSucc (le_inf ?_ ?_)).trans (S.liftLeCard β)
  · refine (polynomialLeB f inf_le_left fun i hi => ?_).trans S.comapLeLift
    refine (Sub.monotoneLLe _ inf_le_right).trans (S.mulEqBound β i fun d hd d' h₁ h₂ β' => ?_)
    rcases eq_or_ne β' β with rfl | hβ
    · linarith [hd.1, (Nat.cast_le (α := ℝ)).2 hi]
    · exact (h₂ β' hβ).trans_le (hd.2 β')
  · rw [← e]
    refine (Sub.monotoneLLe _ (inf_le_right.trans (S.m.a.G.sSubLe ?_))).trans (S.depComap β hJA)
    exact fun d hd _ => hd.1
/-- 用归纳法证明乘积的上界。 -/
private theorem subLeCard_5 (T : Finset (WCP.inrE dep)) :
    rank (Sub.sub18 (S.h.μ (∏ β ∈ T, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.submAux_35))) ⊥ ⊓
      S.m.a.G.midFldGt {d | (∀ β ∈ T, S.comapA d β ≤ S.submAux_35) ∧ ∀ β, S.comapA d β ≤ 2 * S.submAux_35}) ≤
      T.card * (5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep))) := by
  induction T using Finset.induction_on with
  | empty =>
    have bot : Sub.sub18 (1 : S.m.N.toSMS.saEnd) (⊥ : S.m.N.Sub Unit) = ⊥ :=
      le_bot_iff.1 ((Sub.aId4 _).ge.trans ((Sub.galConnectionSub _).l_u_le _))
    simp [bot, FMS.rank_bot]
  | insert β T hβ ih =>
    rw [sub6 (S.mulEq β ^ S.submAux_35), Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul,
      Finset.prod_insert hβ, mul_comm (MvPolynomial.X β ^ _), map_mul, ← mulEqEqMvPoly]
    refine add_le_add ((powSucc (le_inf ?_ ?_)).trans ih) ((powSucc (le_inf inf_le_right ?_)).trans (S.subLeCard_4 β))
    · refine (Sub.galConnectionSub _).le_u ?_
      rw [← Sub.mul15]
      exact (Sub.galConnectionSub _).l_le inf_le_left
    · refine (Sub.monotoneLLe _ inf_le_right).trans
        (S.mulEqBound β _ fun d hd d' h₁ h₂ => ⟨fun β' h => ?_, fun β' => ?_⟩)
      · exact (h₂ β' (ne_of_mem_of_not_mem h hβ)).trans_le (hd.1 β' (Finset.mem_insert_of_mem h))
      · rcases eq_or_ne β' β with rfl | h
        · linarith [hd.1 β' (Finset.mem_insert_self _ _)]
        · exact (h₂ β' h).trans_le (hd.2 β')
    · exact inf_le_left.trans (inf_le_right.trans
        (S.m.a.G.sSubLe fun d hd _ => ⟨hd.1 β (Finset.mem_insert_self _ _), hd.2⟩))
/-- 由线性关系推出基数的上界。 -/
theorem kernel : rank (S.cardEqLinMap ⊓ S.m.a.G.midFldGt {d | ∀ β, S.comapA d β ≤ S.submAux_35}) ≤
    5 * Fintype.card (WCP.inrE dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := by
  refine le_trans (powSucc (inf_le_inf_left _ (S.m.a.G.sSubLe fun d hd _ => ?_)))
    ((S.subLeCard_5 Finset.univ).trans_eq ?_)
  · exact ⟨fun β _ => hd β, fun β => by linarith [hd β, Nat.cast_nonneg (α := ℝ) S.submAux_35]⟩
  · rw [Finset.card_univ]
    ring
end ResidueParameter
end APF.PPM.WittGeo
end
end

/- P.M43370 -/
/- 用格点计数比较盒中的平均值与秩。 -/
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace APF.PPM.WittGeo.RPosPiUnivIcc
open FMS SMS
section Cube
variable {B : Type} [Fintype B]
/-- 逐点定义expE。 -/
def expE (B : Type) (x y : ℝ) : Set (B → ℝ) := Set.pi Set.univ fun _ => Set.Icc x y
omit [Fintype B] in
/-- 化简后证明属于expE。 -/
theorem subIff14 {x y : ℝ} {v : B → ℝ} : v ∈ expE B x y ↔ ∀ β, x ≤ v β ∧ v β ≤ y := by
  simp only [expE, Set.mem_univ_pi, Set.mem_Icc]
/-- 由univ_pi推出MeasurableSet。 -/
theorem measurableSetExpEq (x y : ℝ) : MeasurableSet (expE B x y) := .univ_pi fun _ => measurableSet_Icc
/-- 改写后证明volume.real恒等式。 -/
theorem volumeEqCard_2 {x y : ℝ} (h : x ≤ y) : volume.real (expE B x y) = (y - x) ^ Fintype.card B := by
  rw [expE, Set.pi_univ_Icc, measureReal_def, Real.volume_Icc_pi_toReal (fun _ => h), Finset.prod_const,
    Finset.card_univ]
end Cube
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : ResidueParameter dep)
/-- 取cellA为(S.p : ℝ) ^ β.1.2。 -/
abbrev cellA (β : WCP.inrE dep) : ℝ := (S.p : ℝ) ^ β.1.2
/-- 由one_le_pow₀推出cellA至少为一。 -/
theorem oneBound_81 (β : WCP.inrE dep) : 1 ≤ cellA S β :=
  one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)
/-- 由线性关系推出基数至多为一。 -/
theorem cardLeOne : 100 * Fintype.card (WCP.inrE dep) * S.P.ε + 100 * S.P.ε ≤ 1 := by linarith [S.ok.cardDepLe]
/-- 由mul_nonneg推出基数非负。 -/
theorem cardNonneg : 0 ≤ Fintype.card (WCP.inrE dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
/-- 由线性关系推出S.P.ε的上界。 -/
theorem cardDepLe : S.P.ε ≤ 1 / 100 := by linarith [cardLeOne S, cardNonneg S]
/-- 由线性关系推出乘积的上界。 -/
theorem mulBoundAux_65 : 100 * S.P.Δ ≤ S.P.N := by
  have := mul_le_mul_of_nonneg_right (cardDepLe S) S.valPos7.le
  linarith [S.ok.variableChangeEq]
/-- 改写后证明商的上界。 -/
theorem comapBound_5 {t d : WCP.inrE dep → ℕ} (h : d ∈ S.intBd t) (β : WCP.inrE dep) :
    t β / cellA S β ≤ S.comapA d β ∧ S.comapA d β < t β / cellA S β + 1 := by
  obtain ⟨low, high⟩ := S.toCMemIntegralBound.1 h β
  refine ⟨low, high.trans_le ?_⟩
  rw [add_div]
  exact add_le_add le_rfl ((div_le_one (one_pos.trans_le (oneBound_81 S β))).2 (oneBound_81 S β))
/-- 由framePre构造elimInrDep_7。 -/
def elimInrDep_7 (a : ℝ) : Set (WCP.inrE dep → ℕ) := ⋃ t ∈ framePre (cellA S) a S.P.Δ, S.intBd t
variable {S} {a : ℝ}
/-- 化简后证明属于elimInrDep_7。 -/
theorem powIff_35 {d : WCP.inrE dep → ℕ} : d ∈ elimInrDep_7 S a ↔ ∀ β, ∃ t : ℕ, d β / S.p ^ S.ddA = t ∧
    a ≤ t / (S.p : ℝ) ^ β.1.2 ∧ t / (S.p : ℝ) ^ β.1.2 < a + S.P.Δ := by
  simp only [elimInrDep_7, Set.mem_iUnion, frameIffMul (oneBound_81 S), exists_prop]
  exact ⟨fun ⟨t, ht, hd⟩ β => ⟨t β, hd β, ht β⟩, fun h => by
    choose t ht using h
    exact ⟨t, fun β => (ht β).2, fun β => (ht β).1⟩⟩
/-- 由线性关系推出和式的上界。 -/
theorem aLeComap {d : WCP.inrE dep → ℕ} (h : d ∈ elimInrDep_7 S a) (β : WCP.inrE dep) :
    a ≤ S.comapA d β ∧ S.comapA d β < a + S.P.Δ + 1 := by
  simp only [elimInrDep_7, Set.mem_iUnion, frameIffMul (oneBound_81 S), exists_prop] at h
  obtain ⟨t, ht, hd⟩ := h
  have opTgt := comapBound_5 S hd β
  constructor <;> linarith [(ht β).1, (ht β).2]
/-- 由线性关系推出属于elimInrDep_7。 -/
theorem dMembership {d : WCP.inrE dep → ℕ} (h : ∀ β, a + 1 ≤ S.comapA d β ∧ S.comapA d β < a + S.P.Δ) :
    d ∈ elimInrDep_7 S a := by
  have own : d ∈ S.intBd fun β => d β / S.p ^ S.ddA := fun _ => rfl
  refine powIff_35.2 fun β => ⟨_, rfl, ?_⟩
  have opTgt := comapBound_5 S own β
  constructor <;> linarith [(h β).1, (h β).2]
/-- 逐点验证秩恒等式。 -/
theorem framePreEq_4 {Z : S.m.N.Sub Unit} (h : S.m.a.G.IsLocalIdeal Z) :
    rank (Z ⊓ S.m.a.G.midFldGt (elimInrDep_7 S a)) = ∑ t ∈ framePre (cellA S) a S.P.Δ, rank (Z ⊓ S.oneLeVal t) :=
  h.sum93 _ _ fun _ _ _ _ hNeA => Set.disjoint_left.2 fun _ hd hd' =>
    hNeA (funext fun β => (hd β).symm.trans (hd' β))
/-- 改写后证明秩恒等式。 -/
theorem cellEqFIff {E : Set (srA (WCP.inrE dep))} (hE : MeasurableSet E) :
    rank (S.X.C.cell E) = (exCastSubmat (fIff dep) S.κ).real E := by
  rw [← S.X.law, ← S.X.C.hCellEqReal E hE, subCardEq]
/-- 由线性关系推出S.m.a.G.midFldGt的上界。 -/
theorem liftBound_13 : S.m.a.G.midFldGt (elimInrDep_7 S a) ≤
    S.m.lift (S.X.C.cell (S.P.subringAux_124 (expE _ (a - 2) (a + S.P.Δ + 3)))) := by
  refine S.m.a.G.coordLeZero fun d hd => (S.m.liftBound_2 d).trans (S.m.mono ?_)
  refine S.X.C.cellBd (S.P.msSetSr2.inter ?_) (S.P.measurableSetSubring_5 (measurableSetExpEq _ _))
    (LE.le.eventuallySubset fun ω hω => ⟨hω.1.1, subIff14.2 fun β => ?_⟩)
  · rw [Set.ofPred_forall]
    exact .iInter fun β => measurableSet_le
      (((measurable_pi_apply β).comp S.P.msSr).sub_const _).abs measurable_const
  · have opTgt := abs_le.1 (hω.2 β)
    have hDep_3 := aLeComap hd β
    constructor <;> linarith
/-- 由线性关系推出和式的上界。 -/
theorem liftBound_11 : S.m.lift (S.X.C.cell (S.P.subringAux_124 (expE _ (a + 3) (a + S.P.Δ - 3)))) ≤
    S.m.a.G.midFldGt (elimInrDep_7 S a) := by
  refine (S.m.liftLeComap _ (S.P.measurableSetSubring_5 (measurableSetExpEq _ _))).trans (S.m.a.G.sSubLe ?_)
  rintro d ⟨ω, hω, hd⟩ -
  refine dMembership fun β => ?_
  have opTgt := abs_le.1 (hd β)
  have hSubIffEq_2 := subIff14.1 hω.1.2 β
  constructor <;> linarith
/-- 由线性关系推出和式的包含关系。 -/
theorem subringInclusion_3 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    S.P.subringAux_124 (expE (WCP.inrE dep) (a + 3) (a + S.P.Δ - 3)) ⊆ S.P.srCl := by
  refine fun ω hω => ⟨hω.1, fun β => ?_⟩
  have level := hω.1 β
  have hSubIffEq_2 := subIff14.1 hω.2 β
  simp only [BindD.y, morGt] at level hSubIffEq_2
  constructor <;> linarith [S.factorialBoundValuePosLe, S.ok.hMulBound_2, S.valPos7]
/-- 由matMass推出exCastSubmat的上界。 -/
theorem depLeLift {E : Set (srA (WCP.inrE dep))} (hE : MeasurableSet E) (h : E ⊆ S.P.srCl) :
    (exCastSubmat (fIff dep) S.κ).real E ≤ rank (S.m.lift (S.X.C.cell E)) := by
  have matMass : E ∩ S.P.sr28 = E := Set.inter_eq_left.2 fun ω hω β => ⟨((h hω).1 β).1, ((h hω).2 β).1⟩
  have hAlgClosId3 : E ∩ (S.P.sr28 \ S.P.srCl) = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 (h hω.1)
  have := S.m.hLiftBound (S.X.C.cell E)
  rwa [MatZeroLocus.M, MatZeroLocus.smMat5, ← S.X.C.hCellE _ _ hE S.P.msSetSr,
    ← S.X.C.hCellE _ _ hE (S.P.msSetSr.diff S.P.msSetSr2), matMass, hAlgClosId3, S.X.C.cellEqBot, FMS.rank_bot,
    sub_zero, cellEqFIff hE] at this
/-- 由线性关系推出秩的上界。 -/
theorem liftLeDep {E : Set (srA (WCP.inrE dep))} (hE : MeasurableSet E) : rank (S.m.lift (S.X.C.cell E)) ≤
    (exCastSubmat (fIff dep) S.κ).real E + S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := by
  have h₁ := S.m.logLePow (S.X.C.cell E)
  have h₂ : rank (S.X.C.cell E ⊓ S.X.M S.P) ≤ rank (S.X.C.cell E) := powSucc inf_le_left
  linarith [valNonneg5 (S.X.C.cell E ⊓ S.X.smMat5 S.P), cellEqFIff (S := S) hE]
/-- 由多项式不等式推出秩的上界。 -/
theorem cardBound_60 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) : rank (S.m.a.G.midFldGt (elimInrDep_7 S a)) ≤
    (1 + (13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε) * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := by
  have hΔ := S.factorialBoundValuePosLe
  have hb := cardLeOne S
  have hb₀ := cardNonneg S
  have hε := S.ok.ε_pos
  have flat := (abs_le.1 (S.ok.hMulBound_18 (expE _ (a - 2) (a + S.P.Δ + 3)) (measurableSetExpEq _ _) fun x hx β => by
    constructor <;> linarith [(subIff14.1 hx β).1, (subIff14.1 hx β).2, mulBoundAux_65 S])).2
  have side : (S.P.Δ + 5) ^ Fintype.card (WCP.inrE dep) ≤ _ :=
    powBoundAux_126 (ε := S.P.ε) (by linarith) (by norm_num) hε.le (by linarith [S.ok.facBd]) (by linarith)
  rw [volumeEqCard_2 (by linarith), show a + S.P.Δ + 3 - (a - 2) = S.P.Δ + 5 by ring] at flat
  have len := (powSucc (liftBound_13 (a := a))).trans (liftLeDep (S.P.measurableSetSubring_5 (measurableSetExpEq _ _)))
  have hX : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep) := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left side S.ok.r_pos.le)
    (show 0 ≤ 1 + 10 * Fintype.card (WCP.inrE dep) * S.P.ε by linarith)
  have h₂ : (1 + 10 * Fintype.card (WCP.inrE dep) * S.P.ε) * (1 + 2 * Fintype.card (WCP.inrE dep) * S.P.ε) + S.P.ε ^ 2 ≤
      1 + (13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h₂ hX]
/-- 由多项式不等式推出基数的上界。 -/
theorem cardBound_67 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    (1 - (13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε) * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) ≤
      rank (S.m.a.G.midFldGt (elimInrDep_7 S a)) := by
  have hΔ := S.factorialBoundValuePosLe
  have hb := cardLeOne S
  have hb₀ := cardNonneg S
  have hε := S.ok.ε_pos
  have flat := (abs_le.1 (S.ok.hMulBound_18 (expE _ (a + 3) (a + S.P.Δ - 3)) (measurableSetExpEq _ _) fun x hx β => by
    constructor <;> linarith [(subIff14.1 hx β).1, (subIff14.1 hx β).2, mulBoundAux_65 S])).1
  have side : _ ≤ (S.P.Δ - 6) ^ Fintype.card (WCP.inrE dep) :=
    powBoundAux_143 (ε := S.P.ε) _ (by linarith) (by linarith) (by linarith [S.ok.facBd])
  rw [volumeEqCard_2 (by linarith), show a + S.P.Δ - 3 - (a + 3) = S.P.Δ - 6 by ring] at flat
  have len := (depLeLift (S.P.measurableSetSubring_5 (measurableSetExpEq _ _)) (subringInclusion_3 ha ha')).trans
    (powSucc liftBound_11)
  have hX : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep) := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left side S.ok.r_pos.le)
    (show 0 ≤ 1 - 10 * Fintype.card (WCP.inrE dep) * S.P.ε by linarith)
  have h₂ : 1 - (13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε ≤
      (1 - 10 * Fintype.card (WCP.inrE dep) * S.P.ε) * (1 - Fintype.card (WCP.inrE dep) * S.P.ε) := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h₂ hX]
end APF.PPM.WittGeo.RPosPiUnivIcc
end
end

/- P.M58451 -/
/- 用格点计数比较盒中的平均值与秩。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
/-- 由线性关系推出基数的上界。 -/
theorem ResidueParameter.expLeRange (S : ResidueParameter dep) (t : WCP.inrE dep → ℕ) {a : WCP.ProjH dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.submAux_35) :
    rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤ rank (S.oneLeVal (t + a)) := by
  have rank := sub6 (S.h.μ (MvPolynomial.monomial a 1)) (S.oneLeVal t)
  have image := powSucc ((S.mvPolyMonomial_2 a).oneLeVal t)
  have kernel := powSucc (inf_le_inf_left (S.oneLeVal t) (S.subBound_14 h))
  linarith
namespace RPosPiUnivIcc
variable (S : ResidueParameter dep)
/-- 由线性关系推出基数的上界。 -/
private theorem subBound_42 {t t' : WCP.inrE dep → ℕ} (ht : t ∈ framePre (cellA S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ framePre (cellA S) (3 * S.P.Δ) S.P.Δ) : rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤ rank (S.oneLeVal t') := by
  rw [frameIffMul (oneBound_81 S)] at ht ht'
  have pos : ∀ β, 0 < cellA S β := fun β => one_pos.trans_le (oneBound_81 S β)
  have le : t ≤ t' := fun β => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (pos β)).1
    (by linarith [(ht β).2, (ht' β).1]))
  have shift := S.expLeRange t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => by
    have h₁ : (t' β : ℝ) ≤ S.submAux_35 * cellA S β := (div_le_iff₀ (pos β)).1
      (by linarith [(ht' β).2, mulBoundAux_65 S, S.factorialBoundValuePosLe, show S.P.N ≤ S.submAux_35 from Nat.le_ceil _])
    have h₂ : t' β ≤ S.p ^ β.1.2 * S.submAux_35 := by
      rw [mul_comm]
      exact_mod_cast h₁
    exact (Nat.sub_le _ _).trans h₂
  rwa [Finsupp.coe_equivFunOnFinite_symm, add_tsub_cancel_of_le le] at shift
/-- 化简后证明属于framePre。 -/
private theorem framePreEq_11 (a : ℝ) :
    ∑ t ∈ framePre (cellA S) a S.P.Δ, rank (S.oneLeVal t) = rank (S.m.a.G.midFldGt (elimInrDep_7 S a)) := by
  simpa only [top_inf_eq] using (framePreEq_4 (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm
/-- 由线性关系推出属于framePre。 -/
private theorem framePreLeCard : ∑ t ∈ framePre (cellA S) (2 * S.P.Δ) S.P.Δ, rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤
    5 * Fintype.card (WCP.inrE dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := by
  simp only [inf_comm _ S.cardEqLinMap]
  rw [← framePreEq_4 S.sub79]
  refine le_trans (powSucc (inf_le_inf_left _ (S.m.a.G.sSubLe ?_))) S.kernel
  intro d hd _ β
  linarith [(aLeComap hd β).2, mulBoundAux_65 S, S.factorialBoundValuePosLe, show S.P.N ≤ S.submAux_35 from Nat.le_ceil _]
/-- 由线性关系推出基数的上界。 -/
private theorem rkLeNcard {a : ℝ} (ha : 0 ≤ a) : (framePre (cellA S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (WCP.inrE dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 := by
  refine (insertLeSubfield (oneBound_81 S) ha (by linarith [S.factorialBoundValuePosLe])).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (powBoundAux_126 (by linarith [S.factorialBoundValuePosLe]) zero_le_one S.ok.ε_pos.le
    (by linarith [S.ok.facBd]) (by linarith [cardLeOne S, cardNonneg S, S.ok.ε_pos])) S.valuePos_41.le
/-- 由线性关系推出基数的上界。 -/
private theorem cardLeFramePre_2 {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (WCP.inrE dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 ≤
      (framePre (cellA S) a S.P.Δ).card := by
  refine le_trans ?_ (cardLeFramePre (oneBound_81 S) ha (by linarith [S.factorialBoundValuePosLe]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (powBoundAux_143 _ (by linarith [S.factorialBoundValuePosLe]) (by linarith [cardDepLe S])
    (by linarith [S.ok.facBd])) S.valuePos_41.le
/-- 清分母后证明所需的t存在。 -/
private theorem subLeMul_8 {η : ℝ} (hη : η = (13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε) :
    ∃ t ∈ framePre (cellA S) (2 * S.P.Δ) S.P.Δ, |rank (S.oneLeVal t) - S.P.r / S.elimInrDep_6| ≤ 5 * η * (S.P.r / S.elimInrDep_6) ∧
      rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤ 5 * η * (S.P.r / S.elimInrDep_6) := by
  have hΔ := S.factorialBoundValuePosLe
  have hN := mulBoundAux_65 S
  have hb := cardLeOne S
  have hb₀ := cardNonneg S
  have hε := S.ok.ε_pos
  have hV : 0 < S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 := mul_pos (pow_pos (by linarith) _) S.valuePos_41
  have total : S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 * (S.P.r / S.elimInrDep_6) =
      S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep) := by field_simp [S.valuePos_41.ne']
  have up : 1 + 2 * Fintype.card (WCP.inrE dep) * S.P.ε ≤ 1 + η := by linarith
  have down : 1 - η ≤ 1 - Fintype.card (WCP.inrE dep) * S.P.ε := by linarith
  have many : ∀ a, 0 ≤ a → (1 - η) * (S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6) ≤ (framePre (cellA S) a S.P.Δ).card :=
    fun a ha => by linarith [cardLeFramePre_2 S ha, mul_le_mul_of_nonneg_right down hV.le]
  refine jLeRk (T₂ := framePre (cellA S) (3 * S.P.Δ) S.P.Δ) (m := fun t => rank (S.oneLeVal t))
    (k := fun t => rank (S.oneLeVal t ⊓ S.cardEqLinMap)) hV (div_pos S.ok.r_pos S.valuePos_41) (by linarith) (by linarith) hε
    (by linarith) (fun _ => valNonneg5 _) ?_ ?_ (many _ (by linarith)) ?_ ?_ ?_ fun _ ht _ ht' => subBound_42 S ht ht'
  · exact Finset.card_pos.1 (Nat.cast_pos.1 ((mul_pos (by linarith) hV).trans_le (many _ (by linarith))))
  · linarith [rkLeNcard S (a := 2 * S.P.Δ) (by linarith), mul_le_mul_of_nonneg_right up hV.le]
  · rw [total, framePreEq_11, hη]
    exact cardBound_67 le_rfl (by linarith)
  · rw [total, framePreEq_11, hη]
    exact cardBound_60 (by linarith) (by linarith)
  · rw [total]
    refine (framePreLeCard S).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)))
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
end RPosPiUnivIcc
/-- 由线性关系推出所需的t存在。 -/
theorem appE2 (dep : ι → ℕ) : DepCond_6 dep fun S C => ∃ t, S.GeneralPositionA t C := by
  refine ⟨5 * (13 * Fintype.card (WCP.inrE dep) + 1), 1, by positivity, one_pos, fun S _ => ?_⟩
  obtain ⟨t, ht, mass, ker⟩ := RPosPiUnivIcc.subLeMul_8 S rfl
  rw [RPosPiUnivIcc.frameIffMul (RPosPiUnivIcc.oneBound_81 S)] at ht
  have back : S.elimInrDep_6 * (S.P.r / S.elimInrDep_6) = S.P.r := mul_div_cancel₀ _ S.valuePos_41.ne'
  have bound : S.elimInrDep_6 * (5 * ((13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε) * (S.P.r / S.elimInrDep_6)) =
      5 * (13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε * S.P.r := by
    rw [mul_left_comm, back]
    ring
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, ?_⟩
  · rw [← bound, ← back, ← mul_sub, abs_mul, abs_of_pos S.valuePos_41, back]
    exact mul_le_mul_of_nonneg_left mass S.valuePos_41.le
  · exact (mul_le_mul_of_nonneg_left ker S.valuePos_41.le).trans_eq bound
end APF.PPM.WittGeo
end
end

/- P.M90945 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module GenerationCharNeOne
/-- 逐点定义detGtBlocks。 -/
private def detGtBlocks {R : Type} {D : ℕ} (s : Fin 3 → Fin D → R) : Fin (3 * D) → R :=
  fun i => s (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
section Combinatorics
variable {R : Type} [CommRing R]
/-- 分情形证明所需的e存在。 -/
private lemma sumEq_309 (D : ℕ) :
    ∃ e : Finset (Fin D) ≃ Fin (2 ^ D), ∀ B, (e B : ℕ) = ∑ j ∈ B, 2 ^ (j : ℕ) := by
  let ind : Finset (Fin D) ≃ (Fin D → Fin 2) :=
    { toFun := fun B i => if i ∈ B then 1 else 0
      invFun := fun f => Finset.univ.filter fun i => f i = 1
      left_inv := fun B => by ext i; by_cases h : i ∈ B <;> simp [h]
      right_inv := fun f => by
        funext i
        by_cases h : f i = 1
        · simp [h]
        · have h0 : f i = 0 := by omega
          simp [h0] }
  refine ⟨ind.trans finFunctionFinEquiv, fun B => ?_⟩
  rw [Equiv.trans_apply, finFunctionFinEquiv_apply]
  simp only [ind, Equiv.coe_fn_mk]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ B)]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (· ∉ B)), add_zero]
  · exact Finset.sum_congr rfl fun i hi => by simp [hi]
  · intro i hi
    simp only [Finset.mem_filter] at hi
    simp [hi.2]
/-- 逐点验证所需的c存在。 -/
private lemma valueEqSum_3 {D : ℕ} (s : Fin 3 → Fin D → R)
    (C : (Fin 3 → Finset (Fin D)) → ℤ) :
    ∃ c : Finset (Fin (3 * D)) → ℤ, (∀ J, ∃ f, c J = C f) ∧
      valueAux (detGtBlocks s) c = ∑ f, (C f : R) * ∏ b, ∏ j ∈ f b, s b j := by
  let ψ : (Fin 3 → Finset (Fin D)) ≃ Finset (Fin (3 * D)) :=
    { toFun := fun f => Finset.univ.filter fun i =>
        (finProdFinEquiv.symm i).2 ∈ f (finProdFinEquiv.symm i).1
      invFun := fun J b => Finset.univ.filter fun j => finProdFinEquiv (b, j) ∈ J
      left_inv := fun f => by
        funext b; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      right_inv := fun J => by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Prod.mk.eta, Equiv.apply_symm_apply] }
  refine ⟨fun J => C (ψ.symm J), fun J => ⟨_, rfl⟩, ?_⟩
  unfold valueAux
  rw [← ψ.sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Equiv.symm_apply_apply]
  congr 1
  simp only [phaseAux, Finset.empty_subset, ite_true, Finset.sdiff_empty]
  calc ∏ x ∈ ψ f, detGtBlocks s x = ∏ x, if x ∈ ψ f then detGtBlocks s x else 1 := by
        rw [Finset.prod_ite_mem, Finset.univ_inter]
    _ = ∏ p : Fin 3 × Fin D, if p.2 ∈ f p.1 then s p.1 p.2 else 1 :=
        (Fintype.prod_equiv finProdFinEquiv _ _ fun p => by
          simp only [ψ, detGtBlocks, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.symm_apply_apply]).symm
    _ = ∏ b, ∏ j, if j ∈ f b then s b j else 1 := Fintype.prod_prod_type _
    _ = ∏ b, ∏ j ∈ f b, s b j := by
        refine Finset.prod_congr rfl fun b _ => ?_
        rw [Finset.prod_ite_mem, Finset.univ_inter]
/-- 由p.1构造toFunInvFun_15。 -/
private def toFunInvFun_15 (α : Type) : α × α × α ≃ (Fin 3 → α) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun f := (f 0, f 1, f 2)
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i <;> rfl
/-- 整理多项式得oneLeVal恒等式。 -/
private lemma univEq_54 {D : ℕ} (u : Fin D → R) (g : Finset (Fin D)) :
    oneLeVal u g = ∑ L ∈ Finset.univ.filter (g ⊆ ·), (-1 : R) ^ (L \ g).card * ∏ i ∈ L, u i := by
  have h1 : ∏ i ∈ gᶜ, (1 - u i) = ∑ t ∈ gᶜ.powerset, (-1 : R) ^ t.card * ∏ i ∈ t, u i := by
    have := Finset.prod_add (fun i => -u i) (fun _ => (1 : R)) gᶜ
    simp only [Finset.prod_const_one, mul_one] at this
    rw [show (∏ i ∈ gᶜ, (1 - u i)) = ∏ i ∈ gᶜ, (-u i + 1) from
      Finset.prod_congr rfl fun i _ => by ring, this]
    exact Finset.sum_congr rfl fun t _ => by rw [Finset.prod_neg]
  rw [oneLeVal, h1, Finset.mul_sum]
  refine Finset.sum_nbij' (fun t => g ∪ t) (fun L => L \ g) ?_ ?_ ?_ ?_ ?_
  · intro t _
    simp
  · intro L _
    simp [Finset.subset_compl_iff_disjoint_right, Finset.sdiff_disjoint]
  · intro t ht
    have hd : Disjoint g t :=
      (Finset.subset_compl_iff_disjoint_right.mp (Finset.mem_powerset.mp ht)).symm
    exact Finset.union_sdiff_cancel_left hd
  · intro L hL
    exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hL).2
  · intro t ht
    have hd : Disjoint g t :=
      (Finset.subset_compl_iff_disjoint_right.mp (Finset.mem_powerset.mp ht)).symm
    rw [Finset.union_sdiff_cancel_left hd, Finset.prod_union hd]
    ring
/-- 整理多项式得和式恒等式。 -/
private lemma powersetEqSum_2 {D : ℕ} (e : Finset (Fin D) ≃ Fin (2 ^ D))
    (u : Fin D → R) (θ h : R) (N : Finset (Fin D) → Fin (2 ^ D) → Fin (2 ^ D) → ℤ)
    (he : ∀ B, (e B : ℕ) = ∑ j ∈ B, 2 ^ (j : ℕ)) :
    ∑ f : Fin 3 → Finset (Fin D),
      ((∑ g ∈ (f 0).powerset, (-1) ^ (f 0 \ g).card * N g (e (f 1)) (e (f 2)) : ℤ) : R) *
        ((∏ j ∈ f 0, u j) * (∏ j ∈ f 1, θ ^ 2 ^ (j : ℕ)) * ∏ j ∈ f 2, h ^ 2 ^ (j : ℕ)) =
      ∑ g, oneLeVal u g * ∑ k : Fin (2 ^ D), ∑ l : Fin (2 ^ D),
        (N g k l : R) * θ ^ (k : ℕ) * h ^ (l : ℕ) := by
  have hpowA : ∀ (x : R) (B : Finset (Fin D)), ∏ j ∈ B, x ^ 2 ^ (j : ℕ) = x ^ (e B : ℕ) := by
    intro x B
    rw [Finset.prod_pow_eq_pow_sum, he]
  have hS : ∀ g, ∑ k : Fin (2 ^ D), ∑ l : Fin (2 ^ D), (N g k l : R) * θ ^ (k : ℕ) * h ^ (l : ℕ) =
      ∑ B, ∑ C, (N g (e B) (e C) : R) * θ ^ (e B : ℕ) * h ^ (e C : ℕ) := by
    intro g
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun B _ => (e.sum_comp _).symm
  simp_rw [hS, univEq_54, Finset.sum_mul]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun L => L.powerset) (fun g L => by simp)]
  rw [← (toFunInvFun_15 (Finset (Fin D))).sum_comp]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [hpowA]
  push_cast
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := A.powerset)]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.sum_comm (s := A.powerset)]
  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun g _ => ?_
  have h0 : toFunInvFun_15 (Finset (Fin D)) (A, B, C) 0 = A := rfl
  have h1 : toFunInvFun_15 (Finset (Fin D)) (A, B, C) 1 = B := rfl
  have h2 : toFunInvFun_15 (Finset (Fin D)) (A, B, C) 2 = C := rfl
  rw [h0, h1, h2]
  ring
/-- 改写后证明和式恒等式。 -/
private lemma sumEqN_2 (H K n : ℕ) (hn : n < H ^ K) :
    ∑ l : Fin K, n / H ^ (l : ℕ) % H * H ^ (l : ℕ) = n := by
  have h := finFunctionFinEquiv_apply (finFunctionFinEquiv.symm (⟨n, hn⟩ : Fin (H ^ K)))
  rw [Equiv.apply_symm_apply] at h
  exact h.symm
/-- 整理多项式得和式恒等式。 -/
private lemma powersetEqSum {R : Type} [CommRing R] {D H : ℕ} (e : Finset (Fin D) ≃ Fin (2 ^ D))
    (he : ∀ B, (e B : ℕ) = ∑ j ∈ B, 2 ^ (j : ℕ)) (u : Fin D → R) (θ : R)
    (P' : Finset (Fin D) → ℕ → ℕ) (hlt : ∀ g k, P' g k < H ^ 2 ^ D) :
    ∑ f : Fin 3 → Finset (Fin D), ((∑ g ∈ (f 0).powerset, (-1) ^ (f 0 \ g).card *
        ((P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H : ℕ) : ℤ) : ℤ) : R) *
        ((∏ j ∈ f 0, u j) * (∏ j ∈ f 1, θ ^ 2 ^ (j : ℕ)) * ∏ j ∈ f 2, (H : R) ^ 2 ^ (j : ℕ)) =
      ∑ g, oneLeVal u g * ∑ k : Fin (2 ^ D), (P' g k : R) * θ ^ (k : ℕ) := by
  rw [powersetEqSum_2 e u θ (H : R) (fun g k l => ((P' g k / H ^ (l : ℕ) % H : ℕ) : ℤ)) he]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h' : ((∑ l : Fin (2 ^ D), P' g k / H ^ (l : ℕ) % H * H ^ (l : ℕ) : ℕ) : R) =
      (P' g k : R) := by
    rw [sumEqN_2 H (2 ^ D) _ (hlt g k)]
  rw [← h', Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
  ring
end Combinatorics
/-- 由多项式不等式推出该结论。 -/
theorem housePosSumEq : NumberFieldHouseCond_2 := by
  intro F _ _ a A ha hA
  obtain ⟨u, θ, hgen⟩ := sumMemRange a ha
  obtain ⟨M, hM0Aux, haM, hMle⟩ := housePos a ha
  obtain ⟨e, he⟩ := sumEq_309 (indicator2 F)
  set H : ℕ := ⌊Real.exp A⌋₊ + 1 with hH
  have zeroRe_2 : Real.exp A < H := by rw [hH]; push_cast; exact Nat.lt_floor_add_one _
  have realAux_55 : (H : ℝ) - 1 ≤ Real.exp A := by
    rw [hH]; push_cast; simpa using Nat.floor_le (Real.exp_pos A).le
  have hd2Core : (finrank ℚ F) ≤ 2 ^ (indicator2 F) := finrankLeIndicatorEq
  have hd0Aux : (finrank ℚ F) ≠ 0 := (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have infinitePlaceAux_45 : M < H ^ 2 ^ (indicator2 F) := by
    have h1 : (M : ℝ) < (H : ℝ) ^ (finrank ℚ F) := by
      refine hMle.trans_lt ?_
      have h0 : 0 ≤ house (a : F) := house_nonneg _
      exact (pow_le_pow_left₀ h0 hA (finrank ℚ F)).trans_lt
        (pow_lt_pow_left₀ zeroRe_2 (Real.exp_pos A).le hd0Aux)
    have h2 : (H : ℝ) ^ (finrank ℚ F) ≤ (H : ℝ) ^ 2 ^ (indicator2 F) :=
      pow_le_pow_right₀
        (by rw [hH]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊Real.exp A⌋₊]) hd2Core
    exact_mod_cast h1.trans_le h2
  let s' : Fin 3 → Fin (indicator2 F) → 𝓞 F :=
    ![u, fun j => θ ^ 2 ^ (j : ℕ), fun j => (H : 𝓞 F) ^ 2 ^ (j : ℕ)]
  have finsuppSingle_53 : ∀ b j, ∃ z : 𝓞 F, a ∣ s' b j - z ∧
      house (z : F) ≤ finrankExp F * house (a : F) :=
    fun b j => houseBound_9 a (s' b j) ha
  choose s powersetAux_2 powersetAux using finsuppSingle_53
  have hμ : 0 ≤ finrankExp F := by unfold finrankExp; positivity
  refine ⟨detGtBlocks s, fun i => (powersetAux _ _).trans (mul_le_mul_of_nonneg_left hA hμ), ?_⟩
  intro x
  obtain ⟨P, hP⟩ := hgen x
  let MatrixRootCond : Finset (Fin (indicator2 F)) → ℕ → ℤ := fun g k => if k < (finrank ℚ F) then P g k else 0
  let P' : Finset (Fin (indicator2 F)) → ℕ → ℕ := fun g k => (MatrixRootCond g k % (M : ℤ)).toNat
  have hIndicatorEqEqBy_4 : ∀ g k, P' g k < H ^ 2 ^ (indicator2 F) := by
    intro g k
    have h1 : MatrixRootCond g k % (M : ℤ) < M := Int.emod_lt_of_pos _ (by exact_mod_cast hM0Aux)
    have h2 : 0 ≤ MatrixRootCond g k % (M : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hM0Aux.ne')
    refine lt_trans ?_ infinitePlaceAux_45
    simp only [P']
    omega
  let C : (Fin 3 → Finset (Fin (indicator2 F))) → ℤ := fun f =>
    ∑ g ∈ (f 0).powerset, (-1) ^ (f 0 \ g).card *
      ((P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H : ℕ) : ℤ)
  obtain ⟨c, hcCCore, hvalAux⟩ := valueEqSum_3 s C
  refine ⟨c, ?_, ?_⟩
  · have hq : ∀ y z : 𝓞 F, a ∣ y - z ↔
        Ideal.Quotient.mk (Ideal.span {a}) y = Ideal.Quotient.mk (Ideal.span {a}) z := by
      intro y z; rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have hP' : ∀ g k, Ideal.Quotient.mk (Ideal.span {a}) (P' g k : 𝓞 F) =
        Ideal.Quotient.mk (Ideal.span {a}) (MatrixRootCond g k : 𝓞 F) := by
      intro g k
      rw [← hq]
      have h2 : 0 ≤ MatrixRootCond g k % (M : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hM0Aux.ne')
      have h3 : ((P' g k : ℕ) : ℤ) = MatrixRootCond g k % (M : ℤ) := Int.toNat_of_nonneg h2
      have h5 : ((P' g k : ℕ) : 𝓞 F) = ((MatrixRootCond g k % (M : ℤ) : ℤ) : 𝓞 F) := by
        rw [← h3]; push_cast; rfl
      have h4 : (P' g k : 𝓞 F) - (MatrixRootCond g k : 𝓞 F) =
          (M : 𝓞 F) * ((-(MatrixRootCond g k / (M : ℤ)) : ℤ) : 𝓞 F) := by
        rw [h5, Int.emod_def]; push_cast; ring
      rw [h4]; exact Dvd.dvd.mul_right haM _
    have hs' : ∀ b j, Ideal.Quotient.mk (Ideal.span {a}) (s b j) =
        Ideal.Quotient.mk (Ideal.span {a}) (s' b j) :=
      fun b j => ((hq _ _).mp (powersetAux_2 b j)).symm
    have h2 : ∀ f : Fin 3 → Finset (Fin (indicator2 F)), ∏ b, ∏ j ∈ f b, s' b j =
        (∏ j ∈ f 0, u j) * (∏ j ∈ f 1, θ ^ 2 ^ (j : ℕ)) *
          ∏ j ∈ f 2, (H : 𝓞 F) ^ 2 ^ (j : ℕ) := by
      intro f; rw [Fin.prod_univ_three]; rfl
    have h4 : ∀ g, ∑ k : Fin (2 ^ (indicator2 F)), (MatrixRootCond g k : 𝓞 F) * θ ^ (k : ℕ) =
        ∑ k ∈ Finset.range (finrank ℚ F), (P g k : 𝓞 F) * θ ^ k := by
      intro g
      rw [Fin.sum_univ_eq_sum_range (fun k => (MatrixRootCond g k : 𝓞 F) * θ ^ k) (2 ^ (indicator2 F))]
      rw [← Finset.sum_subset (Finset.range_subset_range.mpr hd2Core)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        simp [MatrixRootCond, Finset.mem_range.mp hk]
      · intro k _ hk
        have : ¬ k < (finrank ℚ F) := fun h => hk (Finset.mem_range.mpr h)
        simp [MatrixRootCond, this]
    have hsum := powersetEqSum e he u θ P' hIndicatorEqEqBy_4
    have h6Aux : Ideal.Quotient.mk (Ideal.span {a})
        (∑ f : Fin 3 → Finset (Fin (indicator2 F)), (C f : 𝓞 F) * ∏ b, ∏ j ∈ f b, s b j) =
        Ideal.Quotient.mk (Ideal.span {a})
          (∑ g, oneLeVal u g * ∑ k ∈ Finset.range (finrank ℚ F), (P g k : 𝓞 F) * θ ^ k) := by
      have h7 : Ideal.Quotient.mk (Ideal.span {a})
          (∑ f : Fin 3 → Finset (Fin (indicator2 F)), (C f : 𝓞 F) * ∏ b, ∏ j ∈ f b, s b j) =
          Ideal.Quotient.mk (Ideal.span {a})
            (∑ f : Fin 3 → Finset (Fin (indicator2 F)), (C f : 𝓞 F) * ∏ b, ∏ j ∈ f b, s' b j) := by
        simp only [map_sum, map_mul, map_prod, hs']
      rw [h7]
      simp only [h2]
      rw [hsum]
      simp only [← h4]
      simp only [map_sum, map_mul, map_pow, hP']
    rw [hq, hvalAux, h6Aux]
    exact (Ideal.Quotient.eq.mpr hP)
  · intro J
    obtain ⟨f, hf⟩ := hcCCore J
    rw [hf]
    have hH0 : 0 < H := by rw [hH]; omega
    have htermA : ∀ g ∈ (f 0).powerset,
        |(((-1) ^ (f 0 \ g).card * ((P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H : ℕ) : ℤ) : ℤ) : ℝ)|
          ≤ Real.exp A := by
      intro g _
      have hlt : P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H + 1 ≤ H := Nat.mod_lt _ hH0
      have h' : ((P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H : ℕ) : ℝ) + 1 ≤ H := by
        exact_mod_cast hlt
      rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul, Int.cast_natCast, Nat.abs_cast]
      linarith
    have hsum : |((C f : ℤ) : ℝ)| ≤ 2 ^ (indicator2 F) * Real.exp A := by
      simp only [C]; push_cast
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ (fun g hg => by
        have := htermA g hg; push_cast at this; exact this)).trans ?_
      rw [Finset.card_powerset, nsmul_eq_mul]; push_cast
      have hc : (f 0).card ≤ (indicator2 F) := (Finset.card_le_univ _).trans (by simp)
      have : (2 : ℝ) ^ (f 0).card ≤ 2 ^ (indicator2 F) := pow_le_pow_right₀ (by norm_num) hc
      exact mul_le_mul_of_nonneg_right this (Real.exp_pos A).le
    have h2 : (0 : ℝ) ≤ 2 ^ (indicator2 F) := by positivity
    calc |((C f : ℤ) : ℝ)| ≤ 2 ^ (indicator2 F) * Real.exp A := hsum
      _ ≤ 2 ^ (indicator2 F) * (Real.exp A + 2) := by nlinarith
/-- 由housePosSumEq推出该结论。 -/
theorem arithAllDegreesForm_24 : NumberFieldHouseCond_2 := housePosSumEq
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped nonZeroDivisors ComplexConjugate
section Dual
variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
/-- 由ℤ⁰构造basisFinrank_6。 -/
private def basisFinrank_6 : Basis (Fin (finrank ℚ F)) ℚ F :=
  Basis.localizationLocalization ℚ ℤ⁰ F ω
/-- 由Algebra.traceForm构造basisFinrank。 -/
private def basisFinrank : Basis (Fin (finrank ℚ F)) ℚ F :=
  (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) (basisFinrank_6 ω)
/-- 由ℤ⁰推出basisFinrank_6恒等式。 -/
private theorem basisFinrankEq (j : Fin (finrank ℚ F)) : basisFinrank_6 ω j = ((ω j : 𝓞 F) : F) :=
  Basis.localizationLocalization_apply ℚ ℤ⁰ F ω j
/-- 改写后证明秩恒等式。 -/
private theorem traceEq_29 (k j : Fin (finrank ℚ F)) :
    Algebra.trace ℚ F (basisFinrank ω k * basisFinrank_6 ω j) = if j = k then 1 else 0 := by
  rw [← Algebra.traceForm_apply]
  exact LinearMap.BilinForm.apply_dualBasis_left _ _ _ _
/-- 用外延性验证秩恒等式。 -/
private theorem traceEqBasisFinrank (k : Fin (finrank ℚ F)) (z : F) :
    Algebra.trace ℚ F (basisFinrank ω k * z) = (basisFinrank_6 ω).repr z k := by
  have h : (Algebra.traceForm ℚ F) (basisFinrank ω k) = (basisFinrank_6 ω).coord k := by
    refine (basisFinrank_6 ω).ext fun i => ?_
    rw [Algebra.traceForm_apply, traceEq_29, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply]
  have h' := LinearMap.congr_fun h z
  rwa [Algebra.traceForm_apply, Basis.coord_apply] at h'
/-- 改写后证明秩恒等式。 -/
private theorem traceEqRepr_2 (k : Fin (finrank ℚ F)) (a : 𝓞 F) :
    Algebra.trace ℚ F (basisFinrank ω k * (a : F)) = (ω.repr a k : ℚ) := by
  rw [traceEqBasisFinrank]
  simp [basisFinrank_6]
/-- 改写后证明和式恒等式。 -/
private theorem yEqTrace (y : F) :
    y = ∑ j, Algebra.trace ℚ F (y * basisFinrank_6 ω j) • basisFinrank ω j := by
  conv_lhs => rw [← (basisFinrank ω).sum_repr y]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [basisFinrank, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]
/-- 整理多项式得和式为一。 -/
private theorem basisFinrankEqOne : ∑ j, ((ω j : 𝓞 F) : F) * basisFinrank ω j = 1 := by
  classical
  rw [(basisFinrank ω).ext_elem_iff]
  intro i
  rw [basisFinrank, LinearMap.BilinForm.dualBasis_repr_apply, LinearMap.BilinForm.dualBasis_repr_apply,
    Algebra.traceForm_apply, Algebra.traceForm_apply, one_mul, Finset.sum_mul, map_sum,
    Algebra.trace_eq_matrix_trace (basisFinrank_6 ω), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, ← traceEqBasisFinrank]
  simp only [basisFinrankEq, basisFinrank]
  congr 1
  ring
/-- 整理多项式得秩恒等式。 -/
private theorem basisFinrankEqRepr (x : 𝓞 F) (k : Fin (finrank ℚ F)) :
    (x : F) * basisFinrank ω k = ∑ j, ((ω.repr (x * ω j) k : ℤ) : F) * basisFinrank ω j := by
  conv_lhs => rw [yEqTrace ω ((x : F) * basisFinrank ω k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : Algebra.trace ℚ F ((x : F) * basisFinrank ω k * basisFinrank_6 ω j) =
      (ω.repr (x * ω j) k : ℚ) := by
    rw [← traceEqRepr_2, basisFinrankEq]
    congr 1
    push_cast
    ring
  rw [h, Rat.smul_def, Rat.cast_intCast]
/-- 改写后证明属于FractionalIdeal.dual。 -/
private theorem basisFinrankMemFractionalIdeal (k : Fin (finrank ℚ F)) :
    basisFinrank ω k ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro z hz
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hz
  refine ⟨ω.repr a k, ?_⟩
  rw [Algebra.traceForm_apply]
  have h := traceEqRepr_2 ω k a
  simpa using h.symm
/-- 改写后证明所需的z存在。 -/
private theorem basisFinrankEq_2 (δ : 𝓞 F) (hδ : δ ∈ differentIdeal ℤ (𝓞 F))
    (k : Fin (finrank ℚ F)) : ∃ z : 𝓞 F, (z : F) = (δ : F) * basisFinrank ω k := by
  have h1 : ((δ : 𝓞 F) : F) ∈
      ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) :=
    (FractionalIdeal.mem_coeIdeal _).mpr ⟨δ, hδ, rfl⟩
  rw [coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)] at h1
  have h2 := FractionalIdeal.mul_mem_mul h1 (basisFinrankMemFractionalIdeal ω k)
  rw [inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)] at h2
  exact (FractionalIdeal.mem_one_iff _).mp h2
end Dual
section House
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明Algebra.trace恒等式。 -/
private theorem traceEqInfinitePlace (x : F) :
    ((Algebra.trace ℚ F x : ℚ) : ℝ) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (w.embedding x).re := by
  classical
  have h : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ φ : F →+* ℂ, φ x := by
    rw [Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ => φ x) (fun σ => σ x)
      fun _ => rfl]
    exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F)
  have h' : ((Algebra.trace ℚ F x : ℚ) : ℝ) = ∑ φ : F →+* ℂ, (φ x).re := by
    rw [← Complex.re_sum, ← h, Complex.ratCast_re]
  rw [h', ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => (w.embedding x).re), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro φ hφ
  rw [← (Finset.mem_filter.mp hφ).2]
  rcases InfinitePlace.embedding_mk_eq φ with h | h <;> simp [h, ComplexEmbedding.conjugate_coe_eq]
/-- 改写后证明共轭绝对值的上界。 -/
private theorem houseLeB (y : F) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ w : InfinitePlace F, w y ≤ B) : house y ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _
/-- 分情形证明共轭绝对值的上界。 -/
private theorem houseLeMul_2 (y : F) (S : ℝ) (hS : 0 ≤ S)
    (h : ∀ a : 𝓞 F, |((Algebra.trace ℚ F (y * a) : ℚ) : ℝ)| ≤ S * house (a : F)) :
    house y ≤ 2 * S := by
  classical
  obtain ⟨w₀, -, hw₀⟩ :=
    Finset.exists_max_image Finset.univ (fun w : InfinitePlace F => w y) Finset.univ_nonempty
  set g := w₀ y with hg
  have hg0 : 0 ≤ g := apply_nonneg _ _
  have hy : house y ≤ g := houseLeB y g hg0 fun w => hw₀ w (Finset.mem_univ _)
  rcases hg0.eq_or_lt with hDivNeZeroDistinct | hGPos
  · linarith
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  have hd1Core : 1 ≤ d := by
    rw [hd]; exact_mod_cast Module.finrank_pos
  set μ := finrankExp F with hμ
  have hμ0 : 0 < μ := by
    rw [hμ, finrankExp]; positivity
  set R : ℝ := 3 * d * μ with hR
  set e : ℂ := w₀.embedding y with he
  have hNeA : ‖e‖ = g := InfinitePlace.norm_embedding_eq w₀ y
  set t : InfinitePlace F → ℂ := fun w => if w = w₀ then ((R / g : ℝ) : ℂ) * conj e else 0
    with ht
  have htle : ∀ w, ‖t w‖ ≤ R := by
    intro w
    simp only [ht]
    split_ifs
    · rw [norm_mul, Complex.norm_real, Complex.norm_conj, hNeA, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), div_mul_cancel₀ _ hGPos.ne']
    · rw [norm_zero]; positivity
  set x : mixedSpace F := (fun w => (t w.1).re, fun w => t w.1) with hx
  obtain ⟨u, hu, aevalAux_80⟩ := hnormUnits F 1 (fun _ => 1) one_ne_zero (fun _ => one_pos)
    (by simp) x
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hu
  have valuationAlgebraMap_5 : ∀ w : InfinitePlace F, ‖w.embedding (a : F) - t w‖ ≤ μ := by
    intro w
    have hc := aevalAux_80 w
    rw [mul_one] at hc
    by_cases hw : w.IsReal
    · rw [normAtPlace_apply_of_isReal hw] at hc
      have hr : ∀ z : F, w.embedding z = ((InfinitePlace.embedding_of_isReal hw z : ℝ) : ℂ) :=
        fun z => (InfinitePlace.embedding_of_isReal_apply hw z).symm
      have htwAux : t w = (((t w).re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp
        · simp only [ht, Complex.ofReal_im]
          split_ifs with h0
          · subst h0
            rw [he, hr y, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im]
          · simp
      conv_lhs => rw [hr (a : F), htwAux]
      rw [← Complex.ofReal_sub, Complex.norm_real, norm_sub_rev]
      simpa [hx, mixedEmbedding_apply_isReal] using hc
    · have hw' : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
      rw [normAtPlace_apply_of_isComplex hw'] at hc
      rw [norm_sub_rev]
      simpa [hx, mixedEmbedding_apply_isComplex] using hc
  have ha : house ((a : 𝓞 F) : F) ≤ R + μ := by
    refine houseLeB _ _ (by positivity) fun w => ?_
    rw [← InfinitePlace.norm_embedding_eq]
    calc ‖w.embedding (a : F)‖ = ‖t w + (w.embedding (a : F) - t w)‖ := by
          rw [add_sub_cancel]
      _ ≤ ‖t w‖ + ‖w.embedding (a : F) - t w‖ := norm_add_le _ _
      _ ≤ R + μ := add_le_add (htle w) (valuationAlgebraMap_5 w)
  have pair27 : ∀ w, (w.embedding y * t w).re = if w = w₀ then R * g else 0 := by
    intro w
    simp only [ht]
    split_ifs with h0
    · rw [h0, ← he, mul_left_comm, Complex.mul_conj', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re, hNeA, pow_two, ← mul_assoc,
        div_mul_cancel₀ _ hGPos.ne']
    · simp
  have hlowAux : ∀ w : InfinitePlace F,
      (w.embedding y * t w).re - g * μ ≤ (w.embedding (y * a)).re := by
    intro w
    have h1 : w.embedding (y * a) =
        w.embedding y * t w + w.embedding y * (w.embedding (a : F) - t w) := by
      rw [map_mul]; ring
    have h2 : ‖w.embedding y * (w.embedding (a : F) - t w)‖ ≤ g * μ := by
      rw [norm_mul, InfinitePlace.norm_embedding_eq]
      exact mul_le_mul (hw₀ w (Finset.mem_univ _)) (valuationAlgebraMap_5 w) (norm_nonneg _) hg0
    have h3 := Complex.abs_re_le_norm (w.embedding y * (w.embedding (a : F) - t w))
    rw [h1, Complex.add_re]
    linarith [neg_abs_le (w.embedding y * (w.embedding (a : F) - t w)).re]
  have htrAux : R * g - d * (g * μ) ≤ ((Algebra.trace ℚ F (y * a) : ℚ) : ℝ) := by
    rw [traceEqInfinitePlace]
    have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * ((w.embedding y * t w).re - g * μ) =
        (w₀.mult : ℝ) * (R * g) - d * (g * μ) := by
      simp only [mul_sub, Finset.sum_sub_distrib, pair27, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [← Finset.sum_mul, hd, ← InfinitePlace.sum_mult_eq]
      push_cast
      ring
    have hm : (1 : ℝ) ≤ w₀.mult := InfinitePlace.one_le_mult
    have hRLeG : 0 ≤ R * g := by positivity
    calc R * g - d * (g * μ) ≤ (w₀.mult : ℝ) * (R * g) - d * (g * μ) := by nlinarith
      _ = _ := hsum.symm
      _ ≤ _ := Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (hlowAux w) (by positivity)
  have hupAux := (le_abs_self _).trans (h a)
  have hS' : S * house ((a : 𝓞 F) : F) ≤ S * (R + μ) := mul_le_mul_of_nonneg_left ha hS
  have key : 2 * d * μ * g ≤ 2 * d * μ * (2 * S) := by
    rw [hR] at htrAux hS'
    have h1 : S * μ * 1 ≤ S * μ * d := mul_le_mul_of_nonneg_left hd1Core (mul_nonneg hS hμ0.le)
    linarith
  have := le_of_mul_le_mul_left key (by positivity)
  linarith
end House
/-- 改写后证明该结论。 -/
theorem basisFinrankTraceEq : NumberFieldBasisCond_4 := by
  intro F _ _ ω hω
  refine ⟨fun k => basisFinrank ω k, fun j k => ?_, basisFinrankEqOne ω, basisFinrankEqRepr ω, fun k => ?_,
    fun δ hδ k => basisFinrankEq_2 ω δ hδ k⟩
  · rw [← basisFinrankEq]
    exact traceEq_29 ω k j
  · refine houseLeMul_2 _ _ (Real.exp_pos _).le fun a => ?_
    rw [traceEqRepr_2]
    have h := hω.hReprLeExpLog a k
    push_cast
    exact h
end Arithmetic.AllDegreesForm
end
end

/- P.M96868 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial
/-- 用反证法证明所需的f存在。 -/
private theorem idealNotMem {R : Type*} [CommRing R] [IsNoetherianRing R] {r : ℕ}
    {I M : Ideal R} [hI : I.IsPrime] (hM : M.IsMaximal) (hIM : I ≤ M) (hNeA : I ≠ M)
    (g : Fin (r + 1) → R) (hg : Ideal.span (Set.range g) = M) (π t : R) (hπ : π ∈ M)
    (ht : t ∉ M) (hloc : ∀ x ∈ M, ∃ c, t * x - c * π ∈ I) :
    ∃ f : Fin r → R, (∀ i, f i ∈ I) ∧ ∃ t' ∉ M, ∀ P ∈ I, t' * P ∈ Ideal.span (Set.range f) := by
  classical
  have hspanA : ∀ x ∈ M, ∃ a : Fin (r + 1) → R, ∑ i, a i * g i = x := by
    intro x hx
    rw [← hg] at hx
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hx
    exact ⟨a, by simpa [smul_eq_mul] using ha⟩
  have indicatorAux_20 : t ∉ I := fun h ↦ ht (hIM h)
  have hMulEq_30 : π ∉ I := by
    intro h
    refine hNeA (le_antisymm hIM fun x hx ↦ ?_)
    obtain ⟨c, hc⟩ := hloc x hx
    have htx : t * x ∈ I := by simpa using I.add_mem hc (I.mul_mem_left c h)
    exact (hI.mem_or_mem htx).resolve_left indicatorAux_20
  have hGLeM : ∀ i, g i ∈ M := fun i ↦ hg ▸ Ideal.subset_span ⟨i, rfl⟩
  choose c hc using fun i ↦ hloc (g i) (hGLeM i)
  set h : Fin (r + 1) → R := fun i ↦ t * g i - c i * π with hh
  obtain ⟨b, hb⟩ := hspanA π hπ
  have key : (t - ∑ i, b i * c i) * π = ∑ i, b i * h i := by
    have hMulEqSum : t * π = ∑ i, b i * (t * g i) := by
      rw [← hb, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [sub_mul, hMulEqSum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [hh]; ring
  have hSumEq_7 : (t - ∑ i, b i * c i) ∈ I := by
    have : (t - ∑ i, b i * c i) * π ∈ I := key ▸ I.sum_mem fun i _ ↦ I.mul_mem_left _ (hc i)
    exact (hI.mem_or_mem this).resolve_right hMulEq_30
  obtain ⟨j, hj⟩ : ∃ j, c j ∉ M := by
    by_contra! hallAux
    have hs : ∑ i, b i * c i ∈ M := M.sum_mem fun i _ ↦ M.mul_mem_left _ (hallAux i)
    exact ht (by simpa using M.add_mem (hIM hSumEq_7) hs)
  have hgjAux : g j ∉ I := by
    intro hgICore
    have : c j * π ∈ I := by
      have : c j * π = t * g j - h j := by simp only [hh]; ring
      rw [this]
      exact I.sub_mem (I.mul_mem_left _ hgICore) (hc j)
    rcases hI.mem_or_mem this with h' | h'
    · exact hj (hIM h')
    · exact hMulEq_30 h'
  set e : Fin (r + 1) → R := fun i ↦ c j * h i - c i * h j with he
  set f : Fin r → R := fun k ↦ e (j.succAbove k) with hf
  set J := Ideal.span (Set.range f) with hJA
  have hSubEq_4 : ∀ i, e i ∈ J := by
    intro i
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
    · have : e i = 0 := by simp only [he]; ring
      rw [this]
      exact J.zero_mem
    · exact Ideal.subset_span ⟨k, rfl⟩
  have hJI : J ≤ I := by
    rw [hJA, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact I.sub_mem (I.mul_mem_left _ (hc _)) (I.mul_mem_left _ (hc j))
  have ht2Aux : c j * t ∉ M := fun h' ↦ (hM.isPrime.mem_or_mem h').elim hj ht
  have hsplit : ∀ P ∈ I, ∃ q ∈ J, ∃ w ∈ I, c j * t * P = q + w * g j := by
    intro P hP
    obtain ⟨a, ha⟩ := hspanA P (hIM hP)
    refine ⟨∑ i, a i * e i, J.sum_mem fun i _ ↦ J.mul_mem_left _ (hSubEq_4 i),
      ∑ i, a i * c i * t, ?_, ?_⟩
    · have hidAux : (∑ i, a i * c i * t) * g j = c j * t * P - ∑ i, a i * e i := by
        rw [← ha, Finset.mul_sum, Finset.sum_mul, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [he, hh]; ring
      have : (∑ i, a i * c i * t) * g j ∈ I := by
        rw [hidAux]
        exact I.sub_mem (I.mul_mem_left _ hP) (hJI (J.sum_mem fun i _ ↦ J.mul_mem_left _ (hSubEq_4 i)))
      exact (hI.mem_or_mem this).resolve_right hgjAux
    · rw [← ha, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [he, hh]; ring
  set N : Submodule R (R ⧸ J) := Submodule.map J.mkQ I with hN
  have hSubmEq_24 : N.FG := (IsNoetherian.noetherian I).map _
  have hle : N ≤ M • N := by
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨q, hq, w, hw, hHsplit_3⟩ := hsplit P hP
    obtain ⟨y, z, hz, hyz⟩ := hM.exists_inv ht2Aux
    have hrepr : J.mkQ P = g j • J.mkQ (y * w) + z • J.mkQ P := by
      rw [← map_smul, ← map_smul, ← map_add, Submodule.mkQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.eq]
      have : P - (g j • (y * w) + z • P) = y * q := by
        simp only [smul_eq_mul]
        linear_combination y * hHsplit_3 - P * hyz
      rw [this]
      exact J.mul_mem_left _ hq
    rw [hrepr]
    exact add_mem (Submodule.smul_mem_smul (hGLeM j) ⟨y * w, I.mul_mem_left _ hw, rfl⟩)
      (Submodule.smul_mem_smul hz ⟨P, hP, rfl⟩)
  obtain ⟨t', hByEq_33, ht'⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul M N hSubmEq_24 hle
  refine ⟨f, fun k ↦ hJI (Ideal.subset_span ⟨k, rfl⟩), t', fun h' ↦ hM.ne_top ?_, fun P hP ↦ ?_⟩
  · rw [Ideal.eq_top_iff_one]
    simpa using M.sub_mem h' hByEq_33
  · have h0 := ht' _ ⟨P, hP, rfl⟩
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    simpa [smul_eq_mul] using h0
/-- 改写后证明所需的π存在。 -/
private theorem mulEq_796 {O : Type*} [CommRing O] [IsDedekindDomain O]
    {p : Ideal O} [hp : p.IsPrime] (hbot : p ≠ ⊥) :
    ∃ π ∈ p, ∃ a ∉ p, ∀ x ∈ p, ∃ c, a * x = c * π := by
  obtain ⟨π, hπ, hAsIdealNotMem⟩ := SetLike.exists_of_lt (by simpa using Ideal.pow_succ_lt_pow hbot 1)
  have hdvd : p ∣ Ideal.span {π} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hπ)
  obtain ⟨q, hq⟩ := hdvd
  have hqp : ¬ q ≤ p := by
    intro hle
    apply hAsIdealNotMem
    have : Ideal.span {π} ≤ p ^ 2 := by
      rw [hq, pow_two]
      exact Ideal.mul_mono_right hle
    exact this (Ideal.mem_span_singleton_self π)
  obtain ⟨a, haq, hap⟩ := SetLike.not_le_iff_exists.1 hqp
  refine ⟨π, hπ, a, hap, fun x hx ↦ ?_⟩
  have : a * x ∈ Ideal.span {π} := by
    rw [hq, mul_comm a x]
    exact Ideal.mul_mem_mul hx haq
  exact Ideal.mem_span_singleton'.1 this |>.imp fun c hc ↦ hc.symm
/-- 化简后证明valueAux恒等式。 -/
private theorem valueEqAeval_2 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R)
    (c : Finset (Fin r) → ℤ) :
    valueAux s c = aeval s (∑ J, C (c J) * ∏ i ∈ J, X i : MvPolynomial (Fin r) ℤ) := by
  simp [valueAux, phaseAux, map_sum, map_prod]
/-- 改写后证明该结论。 -/
theorem hsurjMvPoly : ArithAllDegreesFormCond_22 := by
  intro hmax F _ _ r s M hsurj hM hle
  set φ : MvPolynomial (Fin r) ℤ →+* 𝓞 F := (aeval s : MvPolynomial (Fin r) ℤ →ₐ[ℤ] 𝓞 F).toRingHom
    with hDerivativeEq_4
  have hφ : Function.Surjective φ := by
    intro y
    obtain ⟨c, hc⟩ := hsurj y
    exact ⟨_, (valueEqAeval_2 s c).symm.trans hc⟩
  have hrel : evalEqZero_4 s = RingHom.ker φ := rfl
  rw [hrel] at hle ⊢
  have hcomap : (M.map φ).comap φ = M := by
    rw [Ideal.comap_map_of_surjective _ hφ, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.2 hle
  have hIsMaxEqIdeal : (M.map φ).IsMaximal := by
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective φ hφ hM).resolve_left fun htop ↦ ?_
    exact hM.ne_top (by rw [← hcomap, htop, Ideal.comap_top])
  have hbot : M.map φ ≠ ⊥ := by
    intro h
    rw [h] at hIsMaxEqIdeal
    exact RingOfIntegers.not_isField F (Ring.isField_iff_maximal_bot.2 hIsMaxEqIdeal)
  have hNeA : RingHom.ker φ ≠ M := by
    intro h
    exact hbot (by rw [Ideal.map_eq_bot_iff_le_ker, h])
  have hkerAux : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨q, hq, hMStrictBound⟩ : ∃ q : ℕ, q.Prime ∧ (q : MvPolynomial (Fin r) ℤ) ∈ M := by
    refine ⟨ringChar (𝓞 F ⧸ M.map φ), CharP.char_is_prime (𝓞 F ⧸ M.map φ) _, ?_⟩
    have h1 : ((ringChar (𝓞 F ⧸ M.map φ) : ℕ) : 𝓞 F) ∈ M.map φ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
      exact ringChar.Nat.cast_ringChar (R := 𝓞 F ⧸ M.map φ)
    exact hcomap.le (by rw [Ideal.mem_comap, map_natCast]; exact h1)
  obtain ⟨g, hg⟩ := hmax r M q hM hq hMStrictBound
  obtain ⟨π, hπ, a, ha, hloc⟩ := mulEq_796 hbot
  obtain ⟨π', rfl⟩ := hφ π
  obtain ⟨a', rfl⟩ := hφ a
  have hπ' : π' ∈ M := by rw [← hcomap]; exact hπ
  have ha' : a' ∉ M := by rw [← hcomap]; exact ha
  refine idealNotMem hM hle hNeA g hg π' a' hπ' ha' fun x hx ↦ ?_
  obtain ⟨c, hc⟩ := hloc (φ x) (Ideal.mem_map_of_mem φ hx)
  obtain ⟨c', rfl⟩ := hφ c
  exact ⟨c', by rw [RingHom.mem_ker, map_sub, map_mul, map_mul, hc, sub_self]⟩
end Arithmetic.AllDegreesForm
end
namespace Arithmetic.AllDegreesForm
open Finset
/-- 改写后证明属于addSubmonoidIffCoeff。 -/
private lemma degreeIff_3 {r m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ addSubmonoidIffCoeff r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [addSubmonoidIffCoeff, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨k, hk, hμ⟩
    have hd : μ.degree = k := (Finsupp.degree_eq_sum μ).trans hμ
    rw [hd]
    exact hk
  · intro h
    exact ⟨μ.degree, h, (Finsupp.degree_eq_sum μ).symm⟩
/-- 改写后证明μ.degree的上界。 -/
private lemma degreeBoundAux {r : ℕ} (μ : Fin r →₀ ℕ) (i : Fin r) : μ i ≤ μ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact single_le_sum (fun j _ => Nat.zero_le (μ j)) (mem_univ i)
/-- 由整数约束推出乘积的上界。 -/
private lemma addStrictBound_7 {x x' c c' B : ℕ} (hx : x < x') (hc : c < B) :
    x * B + c < x' * B + c' :=
  calc x * B + c < x * B + B := by omega
    _ = (x + 1) * B := by ring
    _ ≤ x' * B := Nat.mul_le_mul_right B hx
    _ ≤ x' * B + c' := Nat.le_add_right _ _
/-- 由μ.degree构造degreeAux_4。 -/
private def degreeAux_4 {r : ℕ} (m : ℕ) (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ℕ :=
  ((m - (μ.degree - μ i₁)) * (m + 1) + (m - μ i₂)) * (m + 1) + μ i₁
/-- 由整数约束推出degreeAux_4的上界。 -/
private lemma degreeStrictBound_3 {r m : ℕ} {i₁ i₂ : Fin r} {μ ν : Fin r →₀ ℕ} (hμ : μ ∈ addSubmonoidIffCoeff r m)
    (hν : ν ∈ addSubmonoidIffCoeff r m) (h : DegreeMvPolyCond i₁ i₂ ν μ) : degreeAux_4 m i₁ i₂ ν < degreeAux_4 m i₁ i₂ μ := by
  have hμm := (degreeIff_3.1 hμ).2
  have hSubmChartEq_3 := (degreeIff_3.1 hν).2
  have hμ₁ := degreeBoundAux μ i₁
  have hμ₂ := degreeBoundAux μ i₂
  have hν₁ := degreeBoundAux ν i₁
  have hν₂ := degreeBoundAux ν i₂
  unfold degreeAux_4
  rcases h with (h | ⟨h₁, h₂⟩) | ⟨h₁, h₂, h₃⟩
  · exact addStrictBound_7 (addStrictBound_7 (by omega) (by omega)) (by omega)
  · rw [h₁]
    exact addStrictBound_7 (by omega) (by omega)
  · rw [h₁, h₂]
    omega
/-- 由equivMapDomain构造finsuppEquivMapDomain。 -/
private def finsuppEquivMapDomain {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivMapDomain (Equiv.swap i₁ i₂) μ
/-- 化简后证明i₁恒等式。 -/
private lemma equivEq_21 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) (j : Fin r) :
    finsuppEquivMapDomain i₁ i₂ μ j = μ (Equiv.swap i₁ i₂ j) := by
  simp [finsuppEquivMapDomain, Finsupp.equivMapDomain_apply]
/-- 化简后证明i₁恒等式。 -/
private lemma degreeEq_8 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    (finsuppEquivMapDomain i₁ i₂ μ).degree = μ.degree := by
  simp only [Finsupp.degree_eq_sum, equivEq_21]
  exact Equiv.sum_comp (Equiv.swap i₁ i₂) (fun j => μ j)
/-- 用外延性验证i₁恒等式。 -/
private lemma equivEqEq {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    finsuppEquivMapDomain i₁ i₂ (finsuppEquivMapDomain i₁ i₂ μ) = μ := by
  ext j
  simp [equivEq_21]
/-- 逐点定义rangeBiUnion_2。 -/
private def rangeBiUnion_2 (r k : ℕ) : Finset (Fin r →₀ ℕ) :=
  (range (k + 1)).biUnion fun j => finsuppAntidiag univ j
/-- 由整数约束推出属于rangeBiUnion_2。 -/
private lemma degreeIff_6 {r k : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ rangeBiUnion_2 r k ↔ μ.degree ≤ k := by
  simp only [rangeBiUnion_2, mem_biUnion, mem_range, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨j, hj, hμ⟩
    have hd : μ.degree = j := (Finsupp.degree_eq_sum μ).trans hμ
    omega
  · intro h
    exact ⟨μ.degree, by omega, (Finsupp.degree_eq_sum μ).symm⟩
/-- 用归纳法证明基数的上界。 -/
private lemma cardLePow_53 (r k : ℕ) : (rangeBiUnion_2 r k).card ≤ (r + 1) ^ k := by
  induction k with
  | zero =>
    have hsub : rangeBiUnion_2 r 0 ⊆ {0} := by
      intro μ hμ
      rw [degreeIff_6, Finsupp.degree_eq_sum, Nat.le_zero, sum_eq_zero_iff] at hμ
      rw [mem_singleton]
      ext j
      simpa using hμ j (mem_univ j)
    simpa using card_le_card hsub
  | succ k ih =>
    have hsub : rangeBiUnion_2 r (k + 1) ⊆ ((univ : Finset (Option (Fin r))) ×ˢ rangeBiUnion_2 r k).image
        fun p => p.2 + p.1.elim 0 fun i => Finsupp.single i 1 := by
      intro μ hμ
      rw [degreeIff_6] at hμ
      rw [mem_image]
      by_cases hk : μ.degree ≤ k
      · exact ⟨(none, μ), mem_product.2 ⟨mem_univ _, degreeIff_6.2 hk⟩, by simp⟩
      · have hNeA : ∃ i, μ i ≠ 0 := by
          by_contra hallAux
          simp only [not_exists, not_not] at hallAux
          rw [Finsupp.degree_eq_sum, sum_eq_zero fun i _ => hallAux i] at hk
          omega
        obtain ⟨i, hi⟩ := hNeA
        have hle : Finsupp.single i 1 ≤ μ := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
        have haddAux : μ - Finsupp.single i 1 + Finsupp.single i 1 = μ := tsub_add_cancel_of_le hle
        have hdegAux : (μ - Finsupp.single i 1).degree + 1 = μ.degree := by
          conv_rhs => rw [← haddAux]
          rw [map_add, Finsupp.degree_single]
        have hν : μ - Finsupp.single i 1 ∈ rangeBiUnion_2 r k := degreeIff_6.2 (by omega)
        refine ⟨(some i, μ - Finsupp.single i 1), mem_product.2 ⟨mem_univ _, hν⟩, ?_⟩
        simpa using haddAux
    calc (rangeBiUnion_2 r (k + 1)).card ≤ _ := card_le_card hsub
      _ ≤ _ := card_image_le
      _ = (r + 1) * (rangeBiUnion_2 r k).card := by simp [card_product]
      _ ≤ (r + 1) * (r + 1) ^ k := Nat.mul_le_mul_left _ ih
      _ = (r + 1) ^ (k + 1) := by ring
/-- 分情形证明Finsupp.single恒等式。 -/
private lemma finsuppEq_69 {r : ℕ} {i₁ : Fin r} {μ : Fin r →₀ ℕ}
    (h : μ.degree = μ i₁) : μ = Finsupp.single i₁ (μ i₁) := by
  rw [Finsupp.degree_eq_sum, ← add_sum_erase _ _ (mem_univ i₁)] at h
  have hz := sum_eq_zero_iff.1 (show ∑ j ∈ univ.erase i₁, μ j = 0 by omega)
  ext j
  by_cases hj : j = i₁
  · subst hj
    simp
  · rw [Finsupp.single_eq_of_ne hj]
    exact hz j (mem_erase.2 ⟨hj, mem_univ j⟩)
/-- 用外延性验证RankInjOnCond。 -/
theorem codeEquivFin : RankInjOnCond := by
  intro r m i₁ i₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · classical
    let E := addSubmonoidIffCoeff r m
    let code : (Fin r →₀ ℕ) → ℕ := fun μ => if h : μ ∈ E then (E.equivFin ⟨μ, h⟩ : ℕ) else 0
    have hcode : ∀ μ ∈ E, code μ < E.card := by
      intro μ hμ
      simp only [code, hμ, ↓reduceDIte]
      exact (E.equivFin ⟨μ, hμ⟩).isLt
    refine ⟨fun μ => degreeAux_4 m i₁ i₂ μ * E.card + code μ, ?_, ?_⟩
    · intro μ hμ ν hν h
      have hkeyAux : degreeAux_4 m i₁ i₂ μ = degreeAux_4 m i₁ i₂ ν := by
        rcases lt_trichotomy (degreeAux_4 m i₁ i₂ μ) (degreeAux_4 m i₁ i₂ ν) with hlt | heq | hgt
        · exact absurd h (ne_of_lt (addStrictBound_7 hlt (hcode μ hμ)))
        · exact heq
        · exact absurd h (ne_of_gt (addStrictBound_7 hgt (hcode ν hν)))
      have hc : code μ = code ν := by
        simp only [hkeyAux] at h
        omega
      simp only [code, show μ ∈ E from hμ, show ν ∈ E from hν, ↓reduceDIte] at hc
      have := E.equivFin.injective (Fin.ext hc)
      exact congrArg Subtype.val this
    · intro μ hμ ν hν h
      exact addStrictBound_7 (degreeStrictBound_3 hμ hν h) (hcode ν hν)
  · simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
    refine sum_nbij' (finsuppEquivMapDomain i₁ i₂) (finsuppEquivMapDomain i₁ i₂) ?_ ?_ ?_ ?_ ?_
    · intro μ hμ
      rw [degreeIff_3, degreeEq_8]
      exact degreeIff_3.1 hμ
    · intro μ hμ
      rw [degreeIff_3, degreeEq_8]
      exact degreeIff_3.1 hμ
    · intro μ _
      exact equivEqEq i₁ i₂ μ
    · intro μ _
      exact equivEqEq i₁ i₂ μ
    · intro μ _
      rw [degreeEq_8, equivEq_21, Equiv.swap_apply_right]
  · calc (addSubmonoidIffCoeff r m).card ≤ (rangeBiUnion_2 r m).card := by
          refine card_le_card fun μ hμ => degreeIff_6.2 ?_
          exact (degreeIff_3.1 hμ).2.le
      _ ≤ (r + 1) ^ m := cardLePow_53 r m
  · have hsub : (addSubmonoidIffCoeff r m).filter (fun μ => μ.degree = μ i₁) ⊆
        (Ico 1 m).image fun k => Finsupp.single i₁ k := by
      intro μ hμ
      rw [mem_filter] at hμ
      obtain ⟨hSingleEqFinsupp, hdegAux⟩ := hμ
      rw [mem_image]
      refine ⟨μ i₁, ?_, (finsuppEq_69 hdegAux).symm⟩
      rw [mem_Ico, ← hdegAux]
      exact degreeIff_3.1 hSingleEqFinsupp
    calc _ ≤ _ := card_le_card hsub
      _ ≤ (Ico 1 m).card := card_image_le
      _ ≤ m := by simp
/-- 由codeEquivFin推出RankInjOnCond。 -/
theorem arithAllDegreesForm_45 : RankInjOnCond := codeEquivFin
end Arithmetic.AllDegreesForm
namespace Arithmetic.AllDegreesForm
/-- 由inlDerivative推出code。 -/
theorem codeInlDerivative : CodeDenominatorFiniteCodeData where
  code := finrankFinrankPos_11
  inlDerivative := valueNonnegFinrank arithAllDegreesForm_25 finrankFinrankPos_10 arithAllDegreesForm_20
      houseKey (houseAux finrankFinrankPos_8)
  denominator := mvPolyAux_241
  finite := arithAllDegreesForm_24
  infinite := hsizeFinrankBound
  kernel := singleHkMatrixCast
  matrixCard := indicatorEqFinrank
  dualAux_3 := expHP
  extend := hsHr
  value := hbFrame
  generators := liftFinsuppAux
  mvPolyNorm := hdiffPos basisFinrankTraceEq arithAllDegreesForm_21
      mvPolyAux_293
  conductor := eqZeroOrPosAbsurd
  maximal := arithAllDegreesForm_26
  codeAux := hsurjMvPoly
  power := hsurjHdiff
  symbol := sizeLog
  codeAux_2 := eqZeroOrPosAbsurd_3
  suppIdeal := arithAllDegreesForm_23
  codeAux_3 := arithAllDegreesForm_39
  normal := arithAllDegreesForm_33
  inverse := mvPolySubIff
  parameter := arithAllDegreesForm_36
  small := eqZeroOrPosLow
  monomial := hleadMonomialCond
  shift := arithAllDegreesForm_31
  order := arithAllDegreesForm_45
  flag := hcondHlift
  hkConstantCoeff := germAux_2
  presentation := arithAllDegreesForm_22
  data := unfoldOneBound
/-- 由dualValue_2推出该结论。 -/
theorem dualValue : NumberFieldIndicatorEq := dualValue_2 codeInlDerivative
end Arithmetic.AllDegreesForm
end

/- P.M34001 -/
/- 通过矩阵描述子模序列，比较其秩与极限。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace WordScale
variable {σ : WordScale} {m m' : ℕ → ℕ}
/-- 要求所需的c存在。 -/
def FilterCond_3 (σ : WordScale) (m : ℕ → ℕ) : Prop := ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J
/-- 验证σ.u至少为一。 -/
theorem oneBound_229 (σ : WordScale) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 1 ≤ σ.u J := σ.tendstoGtHyperfilter.eventually_ge_atTop 1
/-- 由h.imp推出σ.FilterCond_3。 -/
theorem FilterCond_3.mono (h : σ.FilterCond_3 m) (le : ∀ J, m' J ≤ m J) : σ.FilterCond_3 m' :=
  h.imp fun _ hc => hc.mono fun J hJA => (pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 (le J)) 3).trans hJA
/-- 由线性关系推出σ.FilterCond_3。 -/
theorem FilterCond_3.add (h : σ.FilterCond_3 m) (h' : σ.FilterCond_3 m') : σ.FilterCond_3 fun J => m J + m' J := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  have := add_pow_le (Nat.cast_nonneg (α := ℝ) (m J)) (Nat.cast_nonneg (m' J)) 3
  push_cast
  norm_num at this
  linarith
/-- 改写后证明σ.FilterCond_3。 -/
theorem FilterCond_3.algMapA6 (h : σ.FilterCond_3 m) (k : ℕ) : σ.FilterCond_3 fun J => k * m J := by
  obtain ⟨c, hc⟩ := h
  refine ⟨k ^ 3 * c, hc.mono fun J hJA => ?_⟩
  push_cast
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hJA (by positivity)
/-- 化简后证明σ.FilterCond_3。 -/
theorem filterCondGtOne (σ : WordScale) : σ.FilterCond_3 fun _ => 1 := ⟨1, σ.oneBound_229.mono fun J hJA => by simpa using hJA⟩
/-- 由线性关系推出Tendsto。 -/
theorem FilterCond_3.tendstoGt_6 (h : σ.FilterCond_3 m) {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J| ≤ C * (m J * lamBinEnt (m J))) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 0) := by
  have lim := (MatrixWindow.tendstoGtMul h).const_mul C
  rw [mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hf, σ.oneBound_229] with J hJA hu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (a := σ.u J) (by linarith), ← mul_div_assoc]
  gcongr
/-- 改写后证明Tendsto。 -/
theorem FilterCond_3.tendstoGtMul (h : σ.FilterCond_3 m) : Tendsto (fun J => lamBinEnt (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine h.tendstoGt_6 (C := 1) (.of_forall fun J => ?_)
  rw [abs_of_nonneg (valNonneg22 _), one_mul]
  rcases Nat.eq_zero_or_pos (m J) with e | e
  · simp [e, lamBinEnt]
  · exact le_mul_of_one_le_left (valNonneg22 _) (Nat.one_le_cast.2 e)
end WordScale
namespace MatrixWindow
open AGG
variable {A : AGG} {σ : WordScale} {l : MatrixWindow A σ} {S : ℕ → A.M.Sub Unit}
/-- 由trans推出mvPPoly2的上界。 -/
theorem belowIff_8 {hS : ∀ J, A.StepGen (S J)} {ϑ : ℝ} :
    mvPPoly2 ϑ (midFldGt S hS) ≤ l ↔ BelowA σ S (fun J => expAux_19 (σ.u J) ϑ • 1) l.S l.t :=
  belowIff_5.trans (belowIff_6 (S' := S) (t' := fun J => expAux_19 (σ.u J) ϑ • 1) fun _ => Fintype.equivFin Unit)
variable {d : ArakDeg A} (R : (liEqInl d σ).Real)
/-- 改写后证明Tendsto。 -/
theorem tendstoGtMatrix_13 (h : l.WordCond) (hS : ∀ J, A.StepGen (S J)) (φ : ℝ) :
    Tendsto (fun J => d.ratDefect (dirSp (l.S J) (S J)) (Matrix.fromCols (l.t J) (expAux_19 (σ.u J) φ • 1)) / σ.u J) σ.𝒰
      (𝓝 (R.C.toLatSys.logIdx (R.U l ⊔ R.C.scale (-φ) (R.U (midFldGt S hS))))) := by
  have lim := ((h.mono (lBound_4 l (mvPPoly2 φ (midFldGt S hS)))).U R).2.2
  rw [supLeMonoEq, show R.U (mvPPoly2 φ (midFldGt S hS)) = _ from R.hEq6 φ _] at lim
  refine lim.congr fun J => ?_
  rw [xGtCols, equivFinEquivEq]
  congr 1
  refine submSystemSubEq d ((Equiv.refl _).sumCongr (Fintype.equivFin Unit)) (smsSubmodules (l.word J) (hS J))
    (fun x => and_congr Iff.rfl iffSub) ?_
  rintro k (i | i) <;> rfl
end MatrixWindow
end APF
end
end

/- P.M60125 -/
/- 通过矩阵描述子模序列，比较其秩与极限。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace MatrixWindow
open AGG
variable {A : AGG} {σ : WordScale}
/-- 改写后证明幂恒等式。 -/
theorem expLog_9 {x : ℚ} (hx : x ≠ 0) (i : ℤ) :
    |((x ^ i : ℚ) : ℝ)| = Real.exp (i * Real.log |(x : ℝ)|) := by
  rw [← Real.log_zpow, Real.exp_log (zpow_pos (by positivity) i), Rat.cast_zpow, abs_zpow]
/-- 按条件分段定义matrixAux_626。 -/
def matrixAux_626 (x : ℚ) (r : ℕ) (a : ℝ) (N : ℚ) : Matrix (Fin (2 * r + 1)) Unit ℚ :=
  .of fun i _ => if ((i : ℕ) : ℤ) - r = max ⌈a⌉ (-r) then N * x ^ (-(((i : ℕ) : ℤ) - r)) else 0
/-- 借助单调性证明StepLog2。 -/
theorem matrixExp_2 {x : ℚ} (hx : 1 ≤ |x|) (r : ℕ) (a : ℝ) {N : ℚ} (hN : 0 < N) :
    StepLog2 (matrixAux_626 x r a N) (Real.exp (Real.log N - a * Real.log |(x : ℝ)|)) := fun i _ => by
  have hx' : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast hx
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [matrixAux_626, Matrix.of_apply]
  split_ifs with h
  · rw [Rat.cast_mul, abs_mul, expLog_9 (abs_pos.1 (one_pos.trans_le hx)), abs_of_pos hN',
      sub_eq_add_neg (Real.log N), Real.exp_add, Real.exp_log hN', ← neg_mul]
    gcongr
    · exact Real.log_nonneg hx'
    · rw [h, Int.cast_neg, neg_le_neg_iff]
      exact (Int.le_ceil a).trans (Int.cast_le.2 (le_max_left _ _))
  · simpa using (Real.exp_pos _).le
/-- 逐点验证NullH。 -/
theorem nullCondMatrix_4 {z : A.M.F} {r : ℕ} (hz : BinFm.IntStep z r) {x : ℚ} (hx : x ≠ 0) (a : ℝ) (N : ℚ)
    {S : A.M.Sub Unit} (hS : S ≤ z.step a) :
    NullH (matrixAux_626 x r a N) S (N • 1) (sub37 z r) (mat110 x r) := fun w hw => by
  have col : ∀ i, arAct A.M.W (matrixAux_626 x r a N) w i = matrixAux_626 x r a N i () • w () := fun i => by simp [arEqSum]
  constructor
  · refine AnalyticKronecker.iffEquiv.2 fun i => ?_
    rw [col, matrixAux_626, Matrix.of_apply]
    split_ifs with h
    · have le : z.step a ≤ z.step (((i : ℕ) : ℝ) - r) := by
        have e : ((i : ℕ) : ℝ) - r = (max ⌈a⌉ (-r) : ℤ) := by exact_mod_cast h
        rcases max_choice ⌈a⌉ (-r) with h' | h' <;> rw [e, h']
        · exact (hz.1 a).le
        · exact_mod_cast hz.2.1.ge.trans' le_top
      exact Submodule.smul_mem _ _ (le (hS hw))
    · rw [zero_smul]
      exact Submodule.zero_mem _
  · rcases le_or_gt a r with h | h
    · have h' : ⌈a⌉ ≤ r := Int.ceil_le.2 (by exact_mod_cast h)
      let j : Fin (2 * r + 1) := ⟨(max ⌈a⌉ (-r) + r).toNat, by omega⟩
      have hj : ((j : ℕ) : ℤ) - r = max ⌈a⌉ (-r) := by simp only [j]; omega
      funext u
      rw [actE, arEqEval, arEqSum, Finset.sum_eq_single j (fun i _ hi => ?_) (by simp), col, smul_smul, matrixAux_626,
        Matrix.of_apply, ite_eq_left hj, mat110, mul_left_comm, ← zpow_add₀ hx, add_neg_cancel, zpow_zero, mul_one]
      · rfl
      · rw [col, matrixAux_626, Matrix.of_apply, ite_eq_right fun e => hi (Fin.ext (by omega)), zero_smul, smul_zero]
    · rw [AnalyticKronecker.subIff3.1 ((hz.exComputableCase.high a h).le (hS hw)), map_zero, map_zero, map_zero]
variable {lam r : ℕ → ℕ} {c : ℕ} {z : ℕ → A.M.F} {x : ℕ → ℚ} {ξ : ℝ}
/-- 由hl.algMapA6推出σ.FilterCond_3。 -/
theorem filterCondGtAdd (hl : σ.FilterCond_3 lam) (hr : ∀ J, r J ≤ c * lam J) : σ.FilterCond_3 fun J => 2 * r J + 1 :=
  (((hl.algMapA6 c).mono hr).algMapA6 2).add σ.filterCondGtOne
/-- 由整数约束推出所需的C存在。 -/
theorem existsFilterExp_2 (hr : ∀ J, r J ≤ c * lam J) (h₁ : ∀ J, 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ C : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (mat110 (x J) (r J)) (Real.exp (C * σ.u J)) := by
  refine ⟨c * (ξ + 1), ?_⟩
  filter_upwards [hx.eventually_le_const (lt_add_one ξ), σ.atTopA] with J hJA hu k i
  have log : 0 ≤ Real.log |(x J : ℝ)| := Real.log_nonneg (by exact_mod_cast h₁ J)
  have le : ((((i : ℕ) : ℤ) - r J : ℤ) : ℝ) ≤ c * lam J := by
    have := i.2
    have := hr J
    exact_mod_cast (by omega : ((i : ℕ) : ℤ) - r J ≤ (c * lam J : ℕ))
  rw [mat110, expLog_9 (abs_pos.1 (one_pos.trans_le (h₁ J))), Real.exp_le_exp]
  rw [div_le_iff₀ hu] at hJA
  refine (mul_le_mul_of_nonneg_right le log).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hJA c.cast_nonneg
/-- 汇集fin、int等数据。 -/
structure LamFilterCondFinOneLeData (σ : WordScale) (lam : ℕ → ℕ) (c : ℕ) (z : ℕ → A.M.F) (r : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ) : Prop where
  crossProductAux : σ.FilterCond_3 lam
  fin : ∀ J, A.IsFinGenerated (z J)
  int : ∀ J, BinFm.IntStep (z J) (r J)
  range : ∀ J, r J ≤ c * lam J
  one_le : ∀ J, 1 ≤ |x J|
  lim : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)
namespace LamFilterCondFinOneLeData
variable (h : LamFilterCondFinOneLeData σ lam c z r x ξ)
/-- 逐点定义sub69。 -/
def sub69 : MatrixWindow A σ :=
  ⟨fun J => 2 * r J + 1, fun J => sub37 (z J) (r J), fun J => mat110 (x J) (r J),
    fun J => rootSub (h.fin J) _, filterCondGtAdd h.crossProductAux h.range, existsFilterExp_2 h.range h.one_le h.lim⟩
/-- 沿滤子验证乘积的上界。 -/
theorem mulBoundAux_81 (b : ℝ) {S : ℕ → A.M.Sub Unit} (hS : ∀ J, A.StepGen (S J))
    (le : ∀ J, S J ≤ (z J).step (b * lam J)) : mvPPoly2 (ξ * b) (midFldGt S hS) ≤ h.sub69 := by
  refine belowIff_8.2 ⟨fun J => matrixAux_626 (x J) (r J) (b * lam J) (expAux_19 (σ.u J) (ξ * b)), fun ε hε => ?_,
    .of_forall fun J => nullCondMatrix_4 (h.int J) (abs_pos.1 (one_pos.trans_le (h.one_le J))) _ _ (le J)⟩
  have lim := (σ.tendstoGtLog_10 (ξ * b)).sub (h.lim.const_mul b)
  rw [mul_comm b ξ, sub_self] at lim
  filter_upwards [lim.eventually_le_const hε, σ.atTopA] with J hJA hu k i
  refine (matrixExp_2 (h.one_le J) _ _ (valuePos_42 _ _) k i).trans (Real.exp_le_exp.2 ?_)
  rwa [← mul_div_assoc, ← sub_div, div_le_iff₀ hu, ← mul_assoc] at hJA
/-- 改写后证明乘积的上界。 -/
theorem mulBoundAux_185 : mvPPoly2 (ξ * -c) o ≤ h.sub69 :=
  h.mulBoundAux_81 (-c) _ fun J => ((h.int J).exComputableCase.low _ (by
    rw [neg_mul, neg_le_neg_iff]
    exact_mod_cast h.range J)).ge
/-- 化简后证明h.sub69.WordCond。 -/
theorem mulNegMulBound : h.sub69.WordCond := ⟨ξ * c, by simpa only [mul_neg] using h.mulBoundAux_185⟩
/-- 借助单调性证明R.C.toLatSys.logIdx的上界。 -/
theorem intLeEvalNe {d : ArakDeg A} (R : (liEqInl d σ).Real) {μ : ℝ}
    (hμ : Tendsto (fun J => (z J).mom1 * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 μ)) :
    R.C.toLatSys.logIdx (R.U h.sub69) ≤ μ := by
  obtain ⟨C, hC, sections2⟩ := d.oneLeLog4
  have err : Tendsto (fun J => C * (r J : ℝ) ^ 2 * Real.log (2 * r J) / σ.u J) σ.𝒰 (𝓝 0) := by
    refine ((h.crossProductAux.algMapA6 c).mono h.range).tendstoGt_6 (C := C) (.of_forall fun J => le_of_eq ?_)
    rw [show C * (r J : ℝ) ^ 2 * Real.log (2 * r J) = C * (r J * lamBinEnt (r J)) by rw [lamBinEnt]; ring]
    exact abs_of_nonneg (mul_nonneg hC (mul_nonneg (r J).cast_nonneg (valNonneg22 _)))
  refine le_of_tendsto_of_tendsto (h.mulNegMulBound.U R).2.2 (add_zero μ ▸ hμ.add err) ?_
  filter_upwards [σ.atTopA] with J hu
  rw [← add_div]
  gcongr
  exact sections2 _ _ _ (h.fin J) (h.int J) (h.one_le J)
end LamFilterCondFinOneLeData
end MatrixWindow
end APF
end
end

/- P.M31322 -/
/- 通过矩阵描述子模序列，比较其秩与极限。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace MatrixWindow
open AGG
variable {A : AGG} {σ : WordScale} {d : ArakDeg A} (R : (liEqInl d σ).Real)
  {𝔏 : Type} [CRL 𝔏] (𝔘 : CRL.UFProd σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
/-- 由A.mass.le推出totalRank至多为一。 -/
theorem rangeLeAdd (A : AGG) (_J : ℕ) : totalRank (A.M.Sub Unit) ≤ 1 := A.mass.le
/-- 逐点定义idlInc。 -/
def idlInc (lam : ℕ → ℕ) (y : ℕ → A.M.F) : L2F 𝔏 :=
  (𝔘.filterEqLim 1 (rangeLeAdd A)).choose fun J => (lam J : ℝ≥0)⁻¹ • y J
/-- 汇集le等数据。 -/
structure SignVec (σ : WordScale) (lam : ℕ → ℕ) : Prop where
  tendstoGtHyperfilter : Tendsto lam σ.𝒰 atTop
  le : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (lam J : ℝ) ^ 3 ≤ c * σ.u J
variable {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}
/-- 验证lam非零。 -/
theorem SignVec.lamNeZero (hl : SignVec σ lam) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), lam J ≠ 0 := hl.tendstoGtHyperfilter.eventually_ne_atTop 0
/-- 改写后证明cPair恒等式。 -/
private theorem matrixEq_209 (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) :
    cPair (idlInc 𝔘 lam y) (idlInc 𝔘 lam z) = ultralimit σ.𝒰 (fun J => cPair ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)) ∧
      (𝔘.filterEqLim 1 (rangeLeAdd A)).choose (fun J => (APF.RMA.box ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J))) =
        (APF.RMA.box (idlInc 𝔘 lam y) (idlInc 𝔘 lam z)) ∧
      ∀ a, (idlInc 𝔘 lam y).step a = ⨅ b ∈ Set.Iio a, 𝔘.cls fun J => ((lam J : ℝ≥0)⁻¹ • y J).step b :=
  (𝔘.filterEqLim 1 (rangeLeAdd A)).choose_spec _ _ fun ε hε => ⟨c, .of_forall fun J => by
    rw [L2F.LowS.lamE2 (hy.exComputableCase J), L2F.LowS.lamE2 (hz.exComputableCase J), dist_self, dist_self]
    exact ⟨hε.le, hε.le⟩⟩
/-- 改写后证明idlInc恒等式。 -/
theorem idealEqIio (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (β : ℝ) :
    (idlInc 𝔘 lam y).step β = ⨅ b ∈ Set.Iio β, 𝔘.cls fun J => (y J).step (b * lam J) := by
  rw [(matrixEq_209 𝔘 hy hy).2.2]
  exact iInf_congr fun b => iInf_congr fun _ =>
    𝔘.clsE (hl.lamNeZero.mono fun J hJA => L2F.stepEq_33 hJA _ _)
/-- 由idealEqIio推出idlInc的上界。 -/
theorem idealInclusionLeCls (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) {b β : ℝ} (h : b < β) :
    (idlInc 𝔘 lam y).step β ≤ 𝔘.cls fun J => (y J).step (b * lam J) :=
  (idealEqIio 𝔘 hl hy β).le.trans (iInf₂_le b h)
/-- 改写后证明乘积的上界。 -/
theorem clsLeIdealInclusion (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (β : ℝ) :
    (𝔘.cls fun J => (y J).step (β * lam J)) ≤ (idlInc 𝔘 lam y).step β := by
  rw [idealEqIio 𝔘 hl hy]
  exact le_iInf₂ fun _ hb => OrderHomClass.mono 𝔘.cls fun J =>
    (y J).anti (mul_le_mul_of_nonneg_right (le_of_lt hb) (lam J).cast_nonneg)
/-- 沿滤子验证idlInc。 -/
theorem idealInclusionLam (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) : (idlInc 𝔘 lam y).LowS c where
  low a ha := by
    refine top_le_iff.1 (𝔘.idealIncEqTop.ge.trans (le_trans (𝔘.clsE ?_).le (clsLeIdealInclusion 𝔘 hl hy a)))
    filter_upwards [hl.lamNeZero] with J hJA
    rw [← L2F.stepEq_33 hJA, (hy.exComputableCase J).low a ha, Pi.top_apply]
  high a ha := by
    obtain ⟨b, h₁, h₂⟩ := exists_between ha
    refine le_bot_iff.1 ((idealInclusionLeCls 𝔘 hl hy h₂).trans ((𝔘.clsE ?_).trans 𝔘.clsEqBot).le)
    filter_upwards [hl.lamNeZero] with J hJA
    rw [← L2F.stepEq_33 hJA, (hy.exComputableCase J).high b h₁, Pi.bot_apply]
/-- 整理多项式得Tendsto。 -/
theorem tendstoGtMatrix_4 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) :
    Tendsto (fun J => cPair (y J) (z J) / (lam J : ℝ) ^ 2) σ.𝒰 (𝓝 (cPair (idlInc 𝔘 lam y) (idlInc 𝔘 lam z))) := by
  have bound : ∀ J, |cPair ((lam J : ℝ≥0)⁻¹ • y J) ((lam J : ℝ≥0)⁻¹ • z J)| ≤ c * c := fun J =>
    (matLeMul _ _).trans (mul_le_mul ((hy.exComputableCase J).filterLeB c.cast_nonneg (rangeLeAdd A J))
      ((hz.exComputableCase J).filterLeB c.cast_nonneg (rangeLeAdd A J)) (valNN _) c.cast_nonneg)
  rw [(matrixEq_209 𝔘 hy hz).1]
  refine (tendstoTendstoGt σ.𝒰 (.of_forall bound)).congr' (hl.lamNeZero.mono fun J _ => ?_)
  simp only [mat9, NNReal.coe_inv, NNReal.coe_natCast]
  ring
/-- 逐点验证idlInc恒等式。 -/
private theorem idealInclusionEqConst (hl : SignVec σ lam) : (idlInc 𝔘 lam fun J => (L2F.const (lam J) : A.M.F)) = L2F.const 1 := by
  have hy := SmSmH2.const A lam
  refine L2F.ext (funext fun β => ?_)
  rcases le_or_gt β 1 with h | h
  · rw [L2F.constEqTop2 h]
    refine top_le_iff.1 (𝔘.idealIncEqTop.ge.trans (le_trans (congrArg _ (funext fun J => ?_)).ge (clsLeIdealInclusion 𝔘 hl hy β)))
    exact L2F.constEqTop2 (mul_le_of_le_one_left (lam J).cast_nonneg h)
  · rw [L2F.constEqBot3 h, (idealInclusionLam 𝔘 hl hy).high β (by simpa using h)]
/-- 清分母后证明Tendsto。 -/
theorem tendstoGtLam_10 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) :
    Tendsto (fun J => (y J).mom1 / lam J) σ.𝒰 (𝓝 (idlInc 𝔘 lam y).mom1) := by
  have lim := tendstoGtMatrix_4 𝔘 hl ((SmSmH2.const A lam).lam2 (Nat.le_add_left 1 c)) (hy.lam2 (Nat.le_add_right c 1))
  rw [idealInclusionEqConst 𝔘 hl, L2F.matEqMul, one_mul] at lim
  refine lim.congr' (hl.lamNeZero.mono fun J hJA => ?_)
  simp only [L2F.matEqMul]
  field_simp
/-- 改写后证明idlInc恒等式。 -/
theorem idealInclusionEq_7 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) :
    idlInc 𝔘 lam (fun J => (APF.RMA.box (y J) (z J))) = (APF.RMA.box (idlInc 𝔘 lam y) (idlInc 𝔘 lam z)) := by
  have _ := hl
  rw [← (matrixEq_209 𝔘 hy hz).2.1, idlInc]
  simp only [boxE]
/-- 整理多项式得Tendsto。 -/
theorem tendstoGtDist_4 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) (ξ : ℝ≥0) :
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) σ.𝒰 (𝓝 (dist (ξ • idlInc 𝔘 lam y) (idlInc 𝔘 lam z))) := by
  have expand : ∀ {L : Type} [CRL L] (a b : L2F L), dist (ξ • a) b ^ 2 = ξ ^ 2 * cPair a a + cPair b b - 2 * ξ * cPair a b :=
    fun a b => by rw [intIoi, val3, mat4, matEqPow, matEqPow]; ring
  have lim := ((((tendstoGtMatrix_4 𝔘 hl hy hy).const_mul ((ξ : ℝ) ^ 2)).add (tendstoGtMatrix_4 𝔘 hl hz hz)).sub
    ((tendstoGtMatrix_4 𝔘 hl hy hz).const_mul (2 * (ξ : ℝ)))).sqrt
  rw [← expand, Real.sqrt_sq dist_nonneg] at lim
  refine lim.congr fun J => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (lam J).cast_nonneg), div_pow, expand]
  congr 1
  ring
/-- 逐点验证idlInc恒等式。 -/
theorem idealInclusionEq_18 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (g : ℕ → renamingGroup MAI) {γ₀ : 𝔏 → 𝔏}
    (h : ∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) (β : ℝ) :
    (idlInc 𝔘 lam fun J => A.toGsGeo.actFil (g J) (y J)).step β = γ₀ ((idlInc 𝔘 lam y).step β) := by
  obtain ⟨γ, hγ, evalBd⟩ := 𝔘.injEqIsPushout 𝔘 (fun J => (A.act.hom (g J)).app Unit) 1 (.of_forall fun J =>
    ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by simp only [FMS.subCardEq, A.rank_act, one_mul, le_refl]⟩)
  obtain rfl : γ₀ = γ := funext fun S => by
    obtain ⟨S, rfl⟩ := 𝔘.surj S
    rw [h, hγ]
  have anti : Antitone fun b : Set.Iio β => 𝔘.cls fun J => (y J).step (b * lam J) := fun _ _ hb =>
    OrderHomClass.mono 𝔘.cls fun J => (y J).anti (mul_le_mul_of_nonneg_right hb (lam J).cast_nonneg)
  rw [idealEqIio 𝔘 hl hy, idealEqIio 𝔘 hl (hy.valStrictBd g), iInf_subtype', iInf_subtype',
    CRL.directedSupEq γ.mono evalBd anti.directed_ge]
  exact iInf_congr fun b => (hγ _).symm
/-- 由hy推出A.SmSmH2。 -/
theorem lamAux_36 {r : ℕ → ℕ} (hy : ∀ J, A.IsFinGenerated (y J) ∧ BinFm.IntStep (y J) (r J) ∧ r J ≤ c * lam J) :
    A.SmSmH2 lam c y := fun J => ⟨(hy J).1, (hy J).2.1.lam2 (hy J).2.2⟩
/-- 清分母后证明Tendsto。 -/
theorem tendstoGtLog_13 (hl : SignVec σ lam) (hz : A.SmSmH2 lam c z) {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => (z J).mom1 * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 (ξ • idlInc 𝔘 lam z).mom1) := by
  rw [L2F.mul2]
  refine (hx.mul (tendstoGtLam_10 𝔘 hl hz)).congr' (hl.lamNeZero.mono fun J hJA => ?_)
  field_simp
/-- 由线性关系推出所需的l存在。 -/
theorem exWittTruncate (hl : SignVec σ lam) {r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (hz : ∀ J, A.IsFinGenerated (z J) ∧ BinFm.IntStep (z J) (r J) ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ l : MatrixWindow A σ, l.WordCond ∧ R.U l = ((surjIffVal R 𝔘).realizeFiltration (ξ • idlInc 𝔘 lam z)).pt.1 ∧
      ∀ J U, A.StepGen U →
        d.suppGtLog (l.S J) (l.t J) U = d.suppGtLog (sub37 (z J) (r J)) (mat110 (x J) (r J)) U := by
  have T : LamFilterCondFinOneLeData σ lam c z r x ξ :=
    ⟨hl.le, fun J => (hz J).1, fun J => (hz J).2.1, fun J => (hz J).2.2.1, fun J => (hz J).2.2.2, hx⟩
  have hs : A.SmSmH2 lam c z := lamAux_36 fun J => ⟨T.fin J, T.int J, T.range J⟩
  refine ⟨T.sub69, T.mulNegMulBound, ?_, fun _ _ _ => rfl⟩
  have mem := (T.mulNegMulBound.U R).1
  have subAux_140 := fun S => ((surjIffVal R 𝔘).pure S).1
  have low : ∀ b b', b' < b →
      R.C.scale (-(ξ * b')) ((surjIffVal R 𝔘).realize ((idlInc 𝔘 lam z).step b)) ≤ R.U T.sub69 := fun b b' hb => by
    have word := fun J => (T.fin J).2 (b' * lam J)
    refine ((CSys.monotoneA _ (subAux_140 _) (subAux_140 _)).2 ((surjIffVal R 𝔘).realize.mono (idealInclusionLeCls 𝔘 hl hs hb))).trans ?_
    rw [grpOverEq_16 R 𝔘 _ word]
    exact (R.hEq6 _ _).ge.trans (R.mono (T.mulBoundAux_81 b' word fun _ => le_rfl))
  have le : ((surjIffVal R 𝔘).realizeFiltration (ξ • idlInc 𝔘 lam z)).pt.1 ≤ R.U T.sub69 := by
    refine (surjIffVal R 𝔘).grpOverBound_3 ((idealInclusionLam 𝔘 hl hs).smul ξ) mem fun β => ?_
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [RMA.valEqZero3, L2F.stepEqBot]
      split_ifs with hβ
      · have := low (-c) (-c - 1) (sub_one_lt _)
        rw [(idealInclusionLam 𝔘 hl hs).low _ le_rfl] at this
        exact (CSys.subNonnegLe (by simpa using hβ) (subAux_140 _)).trans this
      · rw [GeoPlace.subEqBot, CSys.subEqBot4]
        exact bot_le
    · have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
      refine CSys.aLeN mem fun ε hε => ?_
      have := low (β / ξ) ((β - ε) / ξ) (by gcongr; linarith)
      rw [mul_div_cancel₀ _ pos.ne'] at this
      rw [L2F.stepBd hξ, show -β = -ε + -(β - ε) by ring, CSys.singleEqMul _ _ (subAux_140 _)]
      exact (CSys.monotoneA _ (R.C.scaleC _ _ (subAux_140 _)) (R.mem _)).2 this
  refine (CSys.aEqB_25 ((surjIffVal R 𝔘).realizeFiltration _).pt.2 mem le ?_).symm
  exact (T.intLeEvalNe R (tendstoGtLog_13 𝔘 hl hs hx)).trans ((surjIffVal R 𝔘).intE8 _).ge
/-- 借助单调性证明Tendsto。 -/
theorem tendstoGt_30 {l : MatrixWindow A σ} (h : l.WordCond) (U : ℕ → A.M.Sub Unit) (hU : ∀ J, A.StepGen (U J)) :
    Tendsto (fun J => d.suppGtLog (l.S J) (l.t J) (U J) / σ.u J) σ.𝒰 (𝓝 (R.C.limTop2 (R.U (midFldGt U hU)) (R.U l))) := by
  obtain ⟨mem, ⟨φ₀, hφ₀⟩, intE⟩ := h.U R
  obtain ⟨pure, rk⟩ := tendstoGt_14 R U hU
  obtain ⟨C, hC⟩ := l.norm
  obtain ⟨φ, h₀, h₁, h₂⟩ : ∃ φ, 0 ≤ φ ∧ φ₀ ≤ φ ∧ C ≤ φ := ⟨max 0 (max φ₀ C), by simp, by simp, by simp⟩
  have value := (CSys.comapNeEqInt2 pure mem φ).2
  rw [← CSys.comapNeE pure mem (CSys.BddDegA.mono hφ₀ h₁).2, CSys.nId, mul_comm] at value
  have lim := (intE.sub (tendstoGtMatrix_13 R h hU φ)).add (rk.mul (σ.tendstoGtLog_10 φ))
  have err := (((WordScale.FilterCond_3.algMapA6 l.rank 2).add σ.filterCondGtOne).tendstoGtMul).const_mul 3
  rw [mul_zero] at err
  rw [value]
  refine lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err)
  filter_upwards [hC, h.subEqTop_9, σ.atTopA] with J hJA top hu
  have norm : StepLog2 (l.t J) (expAux_19 (σ.u J) φ) := fun k i => (hJA k i).trans <| by
    rw [expAux_19, ite_eq_left h₀, Rat.cast_intCast]
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h₂ hu.le)).trans (Int.le_ceil _)
  have hWordEq := d.matLeCard2 (l.word J) top (hU J) (valuePos_42 (σ.u J) φ) norm
  rw [Fintype.card_fin] at hWordEq
  rw [Real.dist_eq, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← add_div, ← sub_div, abs_div, abs_of_pos hu,
    abs_sub_comm]
  gcongr
section Sum
variable {v : GeoPlace 𝔏} {n : v.T.toLatSys.X} {φ : ℝ} {χ : ℕ → A.M.Sub Unit → ℝ}
  (lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.StepGen (U J)) →
    Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (v.T.limTop2 (v.realize (𝔘.cls U)) n.pt.1)))
include lim
/-- 用反证法证明差的上界。 -/
theorem stepBoundAux_54 (hy : ∀ J, A.IsFinGenerated (y J)) (hb : v.T.BddDegA n.pt.1 φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ a b, a ≤ b → |χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε := by
  have matrixInr : ∀ J, ∃ a b, a ≤ b ∧ (|χ J ((y J).step a) - χ J ((y J).step b)| ≤
      φ * (val ((y J).step a) - val ((y J).step b)) + ε → ∀ a b, a ≤ b →
        |χ J ((y J).step a) - χ J ((y J).step b)| ≤ φ * (val ((y J).step a) - val ((y J).step b)) + ε) := fun J => by
    by_contra! h
    obtain ⟨-, a, b, hab, suppLeLog⟩ := h 0 0 le_rfl
    exact suppLeLog.not_ge (h a b hab).1
  choose a b hab matrixInr using matrixInr
  have left := ((lim _ fun J => (hy J).2 (a J)).sub (lim _ fun J => (hy J).2 (b J))).abs
  have right := (((𝔘.tendstoGtTop8 fun J => (y J).step (a J)).sub
    (𝔘.tendstoGtTop8 fun J => (y J).step (b J))).const_mul φ).add_const ε
  have lt := (v.grpOverClosed hb
    (OrderHomClass.mono 𝔘.cls fun J => (y J).anti (hab J))).trans_lt (lt_add_of_pos_right _ hε)
  exact (left.eventually_lt right lt).mono fun J hJA => matrixInr J hJA.le
/-- 清分母后证明Tendsto。 -/
theorem tendstoGtLam8 (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (hφ : 0 ≤ φ) (hb : v.T.BddDegA n.pt.1 φ)
    (h0 : v.intE n = 0) (bot : ∀ J, χ J ⊥ = 0) (top : ∀ J, χ J ⊤ = 0) :
    Tendsto (fun J => ∫ a, χ J (((lam J : ℝ≥0)⁻¹ • y J).step a)) σ.𝒰 (𝓝 (v.b (idlInc 𝔘 lam y) n)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨K, hK, small⟩ := ((eventually_ge_atTop (c + 1)).and ((tendsto_const_div_atTop_nhds_zero_nat
    ((c + 1) * (2 * dist n L2Pt.o + 2 * φ))).eventually_lt_const (show 0 < ε / 3 by positivity))).exists
  have hK' : (c : ℝ) + 1 ≤ K := by exact_mod_cast hK
  have hLtOfLtOfLeEq_26 : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK'
  obtain ⟨δ, hδ, hFieldSimp⟩ : ∃ δ : ℝ, 0 < δ ∧ K * δ = c + 1 := ⟨(c + 1) / K, by positivity, by field_simp⟩
  have δ₁ : δ ≤ 1 := le_of_mul_le_mul_left (by rw [hFieldSimp, mul_one]; exact hK') hLtOfLtOfLeEq_26
  rw [← hFieldSimp, mul_assoc, mul_div_cancel_left₀ _ hLtOfLtOfLeEq_26.ne'] at small
  have opTgt := v.iocGrpOver (idealInclusionLam 𝔘 hl hy) hδ hφ h0 hb
    (C := fun i => 𝔘.cls fun J => (y J).step (i * δ * lam J))
    (fun i => idealInclusionLeCls 𝔘 hl hy (by push_cast; linarith)) (fun i => clsLeIdealInclusion 𝔘 hl hy _) (K := K) (by linarith)
  have sumsA := (tendsto_finsetSum (Finset.Ioc (-(K : ℤ)) K) fun i _ =>
    lim _ fun J => (hy J).1.2 (i * δ * lam J)).const_mul δ
  have hη : 0 < ε / 3 / (2 * (c + 1)) := by positivity
  filter_upwards [Metric.tendsto_nhds.1 sumsA (ε / 3) (by positivity), hl.lamNeZero,
    stepBoundAux_54 𝔘 lim (fun J => (hy J).1.smul (lam J : ℝ≥0)⁻¹) hb hη] with J h₁ ne evalBd
  have h₂ := (hy.exComputableCase J).stepIoc ((hy J).1.smul _).1 hδ hφ (χ J) (bot J) (top J) evalBd (K := K)
    (by linarith)
  have e : δ * (2 * K * (ε / 3 / (2 * (c + 1)))) = ε / 3 := by rw [← hFieldSimp]; field_simp
  have m : totalRank (A.M.Sub Unit) = 1 := A.mass
  simp only [L2F.stepEq_33 ne _ (_ * δ), m, mul_add δ, e] at h₂
  rw [Real.dist_eq, abs_lt] at h₁ ⊢
  rw [abs_le] at h₂ opTgt
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, opTgt.1, opTgt.2]
end Sum
/-- 由整数约束推出Tendsto。 -/
theorem tendstoGtIoc_3 (hl : SignVec σ lam) {r : ℕ → ℕ} (hr : ∀ J, r J ≤ c * lam J) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 0)) : Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), FMS.rank ((y J).step i) * a J) / (lam J * σ.u J)) σ.𝒰 (𝓝 0) := by
  have lim := ha.abs.const_mul (2 * c : ℝ)
  rw [abs_zero, mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hl.lamNeZero] with J hJA
  have pos : (0 : ℝ) < lam J := by positivity
  have bound : ∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), FMS.rank ((y J).step i) ≤ 2 * c * lam J := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => (CRL.leTopNonnegLe _).trans (rangeLeAdd A J)).trans ?_
    have := hr J
    rw [nsmul_eq_mul, mul_one, Int.card_Ioc, mul_assoc]
    exact_mod_cast (by omega : ((r J : ℤ) - -(r J : ℤ)).toNat ≤ 2 * (c * lam J))
  rw [← Finset.sum_mul, mul_div_mul_comm, Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun i _ => FMS.valNonneg5 _) pos.le)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 bound) (abs_nonneg _)
/-- 整理多项式得Tendsto。 -/
theorem tendstoGtIoc_2 (hl : SignVec σ lam) {l : MatrixWindow A σ} (h : l.WordCond) {r : ℕ → ℕ}
    (hy : ∀ J, A.IsFinGenerated (y J) ∧ BinFm.IntStep (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.scale (R.C.toLatSys.logIdx (R.U l)) (R.U l)) {a : ℕ → ℝ}
    (ha : Tendsto (fun J => a J / σ.u J) σ.𝒰 (𝓝 (R.C.toLatSys.logIdx (R.U l)))) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.suppGtLog (l.S J) (l.t J) ((y J).step i) -
      FMS.rank ((y J).step i) * a J)) / (lam J * σ.u J)) σ.𝒰 (𝓝 ((surjIffVal R 𝔘).b (idlInc 𝔘 lam y) n)) := by
  obtain ⟨mem, ⟨φ, hφ⟩, intE⟩ := h.U R
  let χ : ℕ → A.M.Sub Unit → ℝ := fun J U =>
    (d.suppGtLog (l.S J) (l.t J) U - FMS.rank U * d.ratDefect (l.S J) (l.t J)) / σ.u J
  have bot : ∀ J, χ J ⊥ = 0 := fun J => by simp [χ, d.botEqZero_2 (l.word J), FMS.rank_bot]
  have top : ∀ J, χ J ⊤ = 0 := fun J => by simp [χ, d.topEq_25, show FMS.rank (⊤ : A.M.Sub Unit) = 1 from A.mass]
  have lim : ∀ U : ℕ → A.M.Sub Unit, (∀ J, A.StepGen (U J)) →
      Tendsto (fun J => χ J (U J)) σ.𝒰 (𝓝 (R.C.limTop2 ((surjIffVal R 𝔘).realize (𝔘.cls U)) n.pt.1)) := fun U hU => by
    obtain ⟨pure, rk⟩ := tendstoGt_14 R U hU
    rw [grpOverEq_16 R 𝔘 U hU, hn, ← neg_neg (R.C.toLatSys.logIdx _), CSys.add30 pure mem, neg_mul, mul_comm]
    exact ((tendstoGt_30 R h U hU).sub (rk.mul intE)).congr fun J => by simp only [χ]; ring
  have hb : R.C.BddDegA n.pt.1 (|φ| + |R.C.toLatSys.logIdx (R.U l)|) :=
    hn ▸ (CSys.BddDegA.mono hφ (le_abs_self φ)).scale (R.mem l) _
  have h0 : (surjIffVal R 𝔘).intE n = 0 := by
    change R.C.toLatSys.logIdx n.pt.1 = 0
    rw [hn, CSys.intE6 _ mem]
    simp
  have main := tendstoGtLam8 𝔘 (v := surjIffVal R 𝔘) lim hl (lamAux_36 hy) (by positivity) hb h0 bot top
  have diff : Tendsto (fun J => (d.ratDefect (l.S J) (l.t J) - a J) / σ.u J) σ.𝒰 (𝓝 0) := by
    simpa only [sub_div, sub_self] using intE.sub ha
  have sum := main.add (tendstoGtIoc_3 (y := y) hl (fun J => (hy J).2.2) diff)
  rw [add_zero] at sum
  refine sum.congr' (hl.lamNeZero.mono fun J hJA => ?_)
  simp only [L2F.stepEq_33 hJA]
  rw [Measure.integral_comp_mul_right (fun a => χ J ((y J).step a)), (hy J).2.1.stepEqIoc _ (bot J) (top J),
    abs_of_nonneg (by positivity), smul_eq_mul, ← Finset.sum_div, ← div_eq_inv_mul, div_div, mul_comm (σ.u J),
    ← add_div, ← Finset.sum_add_distrib]
  exact congrArg (· / _) (Finset.sum_congr rfl fun i _ => by ring)
/-- 由tendstoGtIoc_2推出Tendsto。 -/
theorem tendstoGtIoc (hl : SignVec σ lam) {l : MatrixWindow A σ} (h : l.WordCond) {r : ℕ → ℕ}
    (hy : ∀ J, A.IsFinGenerated (y J) ∧ BinFm.IntStep (y J) (r J) ∧ r J ≤ c * lam J) (n : R.C.X)
    (hn : n.pt.1 = R.C.scale (R.C.toLatSys.logIdx (R.U l)) (R.U l)) :
    Tendsto (fun J => (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), (d.suppGtLog (l.S J) (l.t J) ((y J).step i) -
      FMS.rank ((y J).step i) * (R.C.toLatSys.logIdx (R.U l) * σ.u J))) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((surjIffVal R 𝔘).b (idlInc 𝔘 lam y) n)) :=
  tendstoGtIoc_2 R 𝔘 hl h hy n hn <| tendsto_const_nhds.congr' <|
    σ.atTopA.mono fun _ hu => (mul_div_cancel_right₀ _ hu.ne').symm
end MatrixWindow
end APF
end
end

/- P.M33273 -/
/- 比较域次数、理想与饱和格的界。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace MatrixWindow
open AGG
variable {A : AGG} {σ : WordScale} {d : ArakDeg A} (R : (liEqInl d σ).Real)
  {𝔏 : Type} [CRL 𝔏] (𝔘 : CRL.UFProd σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
  {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}
/-- 改写后证明Tendsto。 -/
theorem tendstoGtLam_13 (hl : SignVec σ lam) {r' r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (h : ∀ J, A.IsFinGenerated (y J) ∧ A.IsFinGenerated (z J) ∧ BinFm.IntStep (y J) (r' J) ∧ BinFm.IntStep (z J) (r J) ∧
      r' J ≤ c * lam J ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => d.logBd16 (y J) (z J) (r' J) (r J) (x J) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((surjIffVal R 𝔘).b (idlInc 𝔘 lam y) ((surjIffVal R 𝔘).isUnitIffEval (ξ • idlInc 𝔘 lam z)))) := by
  obtain ⟨l, mulNegMulBound, hU, hb⟩ := exWittTruncate (d := d) R 𝔘 hl (c := c)
    (fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2⟩) hx
  have intE : R.C.toLatSys.logIdx (R.U l) = (ξ • idlInc 𝔘 lam z).mom1 := hU ▸ (surjIffVal R 𝔘).intE8 _
  have hz : A.SmSmH2 lam c z := lamAux_36 fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2.1⟩
  refine (tendstoGtIoc_2 R 𝔘 hl mulNegMulBound (c := c) (fun J => ⟨(h J).1, (h J).2.2.1, (h J).2.2.2.2.1⟩) _
    (by rw [intE, hU]; exact (surjIffVal R 𝔘).negNegStepEq _) (intE ▸ tendstoGtLog_13 𝔘 hl hz hx)).congr fun J => ?_
  simp only [hb J _ ((h J).1.2 _), ArakDeg.logBd16]
/-- 由线性关系推出属于Finset.Ioc。 -/
theorem iocBound_10 {ι : Type} [Fintype ι] {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} (h₀ : A.StepGen S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {y z : A.M.F} {r : ℕ} (hr : 1 ≤ r) (xEqZero : A.IsFinGenerated y) (sr8 : A.IsFinGenerated z)
    (hy : BinFm.IntStep y r) (hz : BinFm.IntStep z r) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.suppGtLog S₀ t (y.step i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.suppGtLog S₀ t (z.step i) -
        d.primesLog y z - 24 * lamBinEnt r * (4 * Fintype.card ι) ≤
      ∑ i ∈ Finset.Ioc (-((r + r : ℕ) : ℤ)) (r + r : ℕ), d.suppGtLog S₀ t (((APF.RMA.box (y) (z))).step i) := by
  have merge := d.toRHEqRank one_pos (Nat.one_le_cast.2 hr) xEqZero sr8 (suppMonomialIff.2 hy) (suppMonomialIff.2 hz)
    (fun U => d.suppGtLog S₀ t U + d.deg U) (by rw [d.botEqZero_2 h₀, d.degEqZero, add_zero]) (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) (4 * Fintype.card ι) (by positivity)
    fun _ _ => d.degBoundAux_3 h₀ ht
  have D : ∀ {w : A.M.F} {r : ℕ}, BinFm.IntStep w r → d.D w = -∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.deg (w.step i) :=
    fun hw => by rw [ArakDeg.D, hw.stepEqIoc _ d.degEqZero d.degEqZero2]
  simp only [div_one, Nat.floor_natCast, one_mul, mul_one, Finset.sum_add_distrib] at merge
  rw [ArakDeg.primesLog, D hy, D hz, D (hy.castBox hz), lamBinEnt, Nat.cast_add, ← two_mul]
  linarith
/-- 清分母后证明和式的上界。 -/
theorem idealInclusionBound_7 (hl : SignVec σ lam) (hc : 1 ≤ c) (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.primesLog (y J) (z J) ≤ κ * (lam J * σ.u J))
    {n : R.C.X} (hn : n ∈ pointsCore R) (h0 : R.C.toLatSys.logIdx n.pt.1 = 0) :
    (surjIffVal R 𝔘).b (idlInc 𝔘 lam y) n + (surjIffVal R 𝔘).b (idlInc 𝔘 lam z) n - κ ≤
      (surjIffVal R 𝔘).b ((APF.RMA.box (idlInc 𝔘 lam y) (idlInc 𝔘 lam z))) n := by
  obtain ⟨l, mulNegMulBound, hU⟩ := hn
  rw [hU] at h0
  have lim : ∀ {c : ℕ} {w : ℕ → A.M.F} {r : ℕ → ℕ}, (∀ J, r J = c * lam J) → A.SmSmH2 lam c w → Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), d.suppGtLog (l.S J) (l.t J) ((w J).step i)) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((surjIffVal R 𝔘).b (idlInc 𝔘 lam w) n)) := fun hr hw => by
    simpa only [h0, zero_mul, mul_zero, sub_zero] using tendstoGtIoc R 𝔘 hl mulNegMulBound
      (fun J => ⟨(hw J).1, hr J ▸ (hw J).2, (hr J).le⟩) n (by rw [h0, CSys.sId (R.mem l), hU])
  have err : Tendsto (fun J => 96 * c * (l.m J * Real.log (2 * (c * lam J : ℕ))) / σ.u J) σ.𝒰 (𝓝 0) := by
    refine (WordScale.FilterCond_3.add l.rank (WordScale.FilterCond_3.algMapA6 hl.le c)).tendstoGt_6 (C := 96 * c) ?_
    filter_upwards [hl.lamNeZero] with J hJA
    have one : (1 : ℝ) ≤ (c * lam J : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos hc (Nat.pos_of_ne_zero hJA))
    have m₀ : (0 : ℝ) ≤ l.m J := Nat.cast_nonneg _
    have log : 0 ≤ Real.log (2 * (c * lam J : ℕ)) := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg (by positivity), lamBinEnt, Nat.cast_add, ← one_mul (Real.log _)]
    gcongr <;> linarith
  have left := (((lim (fun _ => rfl) hy).add (lim (fun _ => rfl) hz)).sub_const κ).sub err
  rw [sub_zero] at left
  rw [← idealInclusionEq_7 𝔘 hl hy hz]
  refine le_of_tendsto_of_tendsto left (lim (r := fun J => c * lam J + c * lam J) (fun _ => (add_mul ..).symm)
    (hy.box hz)) ?_
  filter_upwards [h, hl.lamNeZero, mulNegMulBound.subEqTop_9, σ.atTopA] with J hκ hJA top hu
  have pos : (0 : ℝ) < lam J := by positivity
  have step := iocBound_10 (d := d) (l.word J) top (Nat.mul_pos hc (Nat.pos_of_ne_zero hJA)) (hy J).1 (hz J).1
    (hy J).2 (hz J).2
  have e : 96 * c * (l.m J * Real.log (2 * (c * lam J : ℕ))) / σ.u J =
      24 * lamBinEnt (c * lam J) * (4 * Fintype.card (Fin (l.m J))) / (lam J * σ.u J) := by
    rw [lamBinEnt, Fintype.card_fin, Nat.cast_mul]
    field_simp
    ring
  rw [e, ← mul_div_cancel_right₀ κ (mul_pos pos hu).ne', ← add_div, ← sub_div, ← sub_div]
  gcongr
  linarith
/-- 改写后证明和式的上界。 -/
theorem idealInclusionBound (hl : SignVec σ lam) (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.primesLog (y J) (z J) ≤ κ * (lam J * σ.u J))
    (n) (hn : n ∈ (surjIffVal R 𝔘).B) (h0 : (surjIffVal R 𝔘).intE n = 0) :
    (surjIffVal R 𝔘).b (idlInc 𝔘 lam y) n + (surjIffVal R 𝔘).b (idlInc 𝔘 lam z) n - κ ≤
      (surjIffVal R 𝔘).b ((APF.RMA.box (idlInc 𝔘 lam y) (idlInc 𝔘 lam z))) n := by
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.1 (xMemClosure R hn h0)
  have cont : ∀ w, Tendsto (fun i => (surjIffVal R 𝔘).b w (a i)) atTop (𝓝 ((surjIffVal R 𝔘).b w n)) := fun w => by
    have opTgt := (tendsto_iff_dist_tendsto_zero.1 lim).const_mul (2 * radius w)
    rw [mul_zero] at opTgt
    exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun i => (surjIffVal R 𝔘).distH0 w (ha i).2 h0) opTgt)
  exact le_of_tendsto_of_tendsto' (((cont _).add (cont _)).sub_const κ) (cont _) fun i => idealInclusionBound_7 R 𝔘 hl
    (Nat.le_add_left 1 c) (hy.lam2 (Nat.le_add_right c 1)) (hz.lam2 (Nat.le_add_right c 1)) h (ha i).1 (ha i).2
end MatrixWindow
end APF
end
end

/- P.M03955 -/
/- 比较域次数、理想与饱和格的界。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
variable {A : AGG} (d : ArakDeg A)
/-- 由多项式不等式推出Tendsto。 -/
theorem tendstoGtLam20 {𝒰 : Filter ℕ} {u lam : ℕ → ℕ} (hlam : Tendsto lam 𝒰 atTop)
    (hu : ∃ c : ℝ, ∀ᶠ J in 𝒰, (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Tendsto (fun J => lam J * Real.log (u J)) 𝒰 atTop := by
  obtain ⟨c, hc⟩ := hu
  have h₁ : Tendsto (fun J => (lam J : ℝ) * (1 / (|c| + 1))) 𝒰 atTop :=
    (tendsto_natCast_atTop_atTop.comp hlam).atTop_mul_const (by positivity)
  refine tendsto_atTop_mono' _ ?_ h₁
  filter_upwards [hc, hlam.eventually_ge_atTop 1] with J hJA h1
  have h1Core : (1 : ℝ) ≤ lam J := by exact_mod_cast h1
  have hl : 0 ≤ Real.log (u J) := Real.log_natCast_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [le_abs_self c]
/-- 逐点验证Nonempty。 -/
theorem lamAux_34 (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (u lam : ℕ → ℕ)
    (hlam : Tendsto lam 𝒰 atTop) (hu : ∃ c : ℝ, ∀ᶠ J in (𝒰 : Filter ℕ), (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Nonempty (d.LimitDegree 𝒰 u lam) := by
  let σ : WordScale := ⟨𝒰, h𝒰, fun J => lam J * Real.log (u J), tendstoGtLam20 hlam hu⟩
  have hl : MatrixWindow.SignVec σ lam := ⟨hlam, hu.imp fun c hc => hc.mono fun J hJA => by
    have := mul_le_mul_of_nonneg_left hJA (Nat.cast_nonneg (α := ℝ) (lam J))
    change (lam J : ℝ) ^ 3 ≤ c * (lam J * Real.log (u J))
    nlinarith⟩
  have e : ∀ J, (lam J : ℝ) ^ 2 * Real.log (u J) = lam J * σ.u J := fun J => by simp only [σ]; ring
  obtain ⟨R⟩ := (MatrixWindow.liEqInl d σ).localNeZero2
  obtain ⟨𝔏, _, ⟨𝔘⟩⟩ := CRL.subGt σ.𝒰 (fun _ => A.M.Sub Unit) 1 (MatrixWindow.rangeLeAdd A)
  obtain ⟨a, ha⟩ := MatrixWindow.subEqApp R
  obtain ⟨mv, algMap147⟩ := a.existsToFunInvFun
  have zMod_5 : ∀ c y (g : ℕ → renamingGroup MAI), A.SmSmH2 lam c y → ∀ n,
      (MatrixWindow.surjIffVal R 𝔘).isUnitIffEval (MatrixWindow.idlInc 𝔘 lam fun J => A.toGsGeo.actFil (g J) (y J)) =
        a.shiftBdSubty g ((MatrixWindow.surjIffVal R 𝔘).isUnitIffEval (MatrixWindow.idlInc 𝔘 lam y)) ∧
      (MatrixWindow.surjIffVal R 𝔘).b (MatrixWindow.idlInc 𝔘 lam fun J => A.toGsGeo.actFil (g J) (y J)) (a.shiftBdSubty g n) =
        (MatrixWindow.surjIffVal R 𝔘).b (MatrixWindow.idlInc 𝔘 lam y) n := fun c y g hy n => by
    obtain ⟨γ₀, γ, h₀, h₁, -, h₂⟩ := MatrixWindow.clsEq_4 R 𝔘 a ha g
    have : (MatrixWindow.idlInc 𝔘 lam fun J => A.toGsGeo.actFil (g J) (y J)) = γ (MatrixWindow.idlInc 𝔘 lam y) :=
      L2F.ext (funext fun β => by rw [h₁, MatrixWindow.idealInclusionEq_18 𝔘 hl hy g h₀])
    rw [this]
    exact h₂ _ n
  refine ⟨{ 𝔏 := 𝔏, v := MatrixWindow.surjIffVal R 𝔘, cls := MatrixWindow.idlInc 𝔘 lam, mv := mv
            subsemiringDepMemOfEqOfMemMem := fun g n hn => (algMap147 g n).symm ▸ MatrixWindow.closureMembership R a ha g hn
            hIntegralEqEq := fun g n => (algMap147 g n).symm ▸ a.intE g n.pt.2
            oEq := fun g => (algMap147 g _).trans (a.baseActEq g)
            tendstoGtMatrix_4 := fun c y z => MatrixWindow.tendstoGtMatrix_4 𝔘 hl
            tendstoGtLam_10 := fun c y => MatrixWindow.tendstoGtLam_10 𝔘 hl
            idealInclusionEq_7 := fun c y z => MatrixWindow.idealInclusionEq_7 𝔘 hl
            tendstoGtDist_4 := fun c y z ξ hy hz => MatrixWindow.tendstoGtDist_4 𝔘 hl hy hz ξ
            artinLSeriesEq := fun c y g hy => (zMod_5 c y g hy L2Pt.o).1.trans (algMap147 g _).symm
            sumCongrEq := fun c y g n hy => (algMap147 g n).symm ▸ (zMod_5 c y g hy n).2
            naturalAux_18 := fun c y z r' r x ξ h hx => ?_
            lamAux_30 := fun c y z κ hy hz h => MatrixWindow.idealInclusionBound R 𝔘 hl hy hz (by simpa only [e] using h) }⟩
  simp only [e]
  refine MatrixWindow.tendstoGtLam_13 R 𝔘 hl h (hx.congr' ?_)
  filter_upwards [hlam.eventually_ge_atTop 1] with J h1
  have : (lam J : ℝ) ≠ 0 := by positivity
  simp only [σ]
  rw [mul_div_mul_left _ _ this]
end ArakDeg
end APF
end
end

/- P.M90345 -/
/- 将算术次数与按素数对数加权的局部秩比较。 -/
section
open Filter
namespace APF.ArakDeg
variable {A : AGG} (d : ArakDeg A)
/-- 沿滤子验证所需的C存在。 -/
theorem existsAtTopFilterUpwards : ∃ C, d.NumMap C := by
  have h : ∀ᶠ C in atTop, d.NumMap C := by
    filter_upwards [eventually_ge_atTop 0, d.atTopAux_17, d.mes4, d.atTopAux_11, d.atTopAux_9, d.atTopAux_14, d.atTopAux_10, d.atTopAux_15,
      d.atTopAux_19, d.atTopAux_7] with C h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    exact ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
  exact h.exists
end APF.ArakDeg
end
