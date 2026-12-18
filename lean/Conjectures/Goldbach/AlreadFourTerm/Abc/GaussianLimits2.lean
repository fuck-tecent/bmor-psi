import Conjectures.Goldbach.AlreadFourTerm.Abc.FieldGenerators
import Conjectures.Goldbach.AlreadFourTerm.Abc.GaussianLimits
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M17319 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FMS.{0} (midCl p)} {κ : ℝ}
namespace MatZeroLocus
variable (X : MatZeroLocus p Ω j κ)
private theorem expLeRange {E F : Set (srA B)} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    X.C.cell E ≤ X.C.cell F := X.C.cellBd hE hF h.eventuallySubset
omit [Fintype B] [DecidableEq B] in
private theorem msGt24 (β : B) : Measurable fun ω : srA B => (ω β).1 := (measurable_pi_apply β).fst
private theorem cellBd2 (P : BindD) {E F : Set (srA B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ∩ P.srCl ⊆ F) : X.algIndepEqZero P (X.C.cell E) ≤ X.algIndepEqZero P (X.C.cell F) := by
  have hM : MeasurableSet (P.sr28 : Set (srA B)) := P.msSetSr
  have hK := hM.diff P.msSetSr2
  rw [SumPoly.rkBdIff, M, smMat5, ← X.C.hCellE _ _ hE hM, ← X.C.hCellE _ _ hF hM,
    ← X.C.hCell2 _ _ (hF.inter hM) hK]
  refine X.expLeRange (hE.inter hM) ((hF.inter hM).union hK) fun ω hω => ?_
  by_cases hR : ω ∈ P.srCl
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]
variable (p) in
private def rHBd (P : BindD) (D : ℕ) (H : Set (B → ℕ)) : Set (srA B) := {ω | ∃ h ∈ H, ∀ β, mvPEqZero (p := p) P D ω β = h β}
omit [DecidableEq B] [Fact p.Prime] in
private theorem msSet20 (P : BindD) (D : ℕ) (H : Set (B → ℕ)) : MeasurableSet (rHBd p P D H) := by
  have m : Measurable (mvPEqZero (p := p) P D : srA B → B → ℤ) :=
    Measurable.of_eval fun β => ((msGt24 β).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))
variable (p B) in
private def box (P : BindD) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)
omit [Fact p.Prime] in
private theorem boxMem4 (P : BindD) (D : ℕ) {ω : srA B} (hω : ω ∈ P.srCl) : ω ∈ rHBd p P D (box B p P D) := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  have normLeEval : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have hvAux := hω.1 β
    have hx := hω.2 β
    simp only [morGt] at hvAux
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hvAux.1, hx.2]) hq),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hvAux.2, hx.1]) hq)⟩
  refine ⟨fun β => (mvPEqZero (p := p) P D ω β).toNat, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun β => ?_), fun β => ?_⟩
  · have := normLeEval β
    rw [Finset.mem_range, mvPEqZero]
    omega
  · have := normLeEval β
    simp only [mvPEqZero]
    omega
end MatZeroLocus
namespace SACell
variable {X : MatZeroLocus p Ω j κ} {D c : ℕ} (u : SACell X D c) (P : BindD)
end SACell
omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem castSubCastNatCast (P : BindD) (D : ℕ) {ω : srA B} {β : B} {h : ℕ} (e : MatZeroLocus.mvPEqZero (p := p) P D ω β = h) :
    |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [MatZeroLocus.mvPEqZero, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', BindD.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D), Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.floor_le ((ω β).1 * (p : ℝ) ^ D), Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]
omit [Fintype B] [DecidableEq B] in
private theorem powBoundAux_448 (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ} (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ comapA p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (comapA p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β = d β + c * (p : ℝ) ^ j β := by
    rw [comapA, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l
omit [Fintype B] [DecidableEq B] in
private theorem oneLeCastOut (P : BindD) {D s : ℕ} (hs : s ≤ p ^ D) {ω : srA B} {β : B} {h : ℕ} {d : B → ℕ}
    (e : MatZeroLocus.mvPEqZero (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - comapA p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have low : (h : ℝ) ≤ comapA p j D d β * (p : ℝ) ^ D := by
    simpa using powBoundAux_448 (j := j) (c := 0) D (l.1.trans (Nat.le_add_right _ _))
  have high : comapA p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : comapA p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [comapA, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (castSubCastNatCast P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;> nlinarith [this.1, this.2]
namespace LiftSubLiftInfCellData
variable {M : FMS.{0} (midCl p)} {c s : ℕ} {w : SubRead M j c} {η : ℝ} (g : LiftSubLiftInfCellData w s η)
omit [Fintype B] in
private theorem mono : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]
omit [Fintype B] in
private theorem liftEqSucc : g.lift ⊥ = ⊥ :=
  CRL.aEqBot (L := g.N.Sub Unit) ((g.logLePow ⊥).trans_eq (by rw [FMS.rank_bot, mul_zero]))
end LiftSubLiftInfCellData
private theorem MatZeroLocus.oneBound_117 (X : MatZeroLocus p Ω j κ) (P : BindD) (S : Ω.Sub Unit) : rank (X.algIndepEqZero P S) ≤ 1 := by
  have top : rank (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.hCellEqTop, ← subCardEq, X.C.hCellEqReal _ .univ, X.law, probReal_univ]
  have h₁ : rank (S ⊓ X.M P) ≤ rank (⊤ : Ω.Sub Unit) := strictrank.monotone le_top
  have h₂ : 0 ≤ rank (S ⊓ X.smMat5 P) := ENNReal.toReal_nonneg
  rw [SumPoly.rkBdE]
  linarith
private theorem sumEq_180 (T : Finset B) (ω : srA B) : degNeEval (eval3 T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [degNeEval, eval3, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]
section Mod
variable {X : MatZeroLocus p Ω j κ} {P : BindD} {D c s : ℕ} {η : ℝ} {w : SubRead (X.FlipH P) j (c + 1)} (g : LiftSubLiftInfCellData w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.midFldGt H = X.algIndepEqZero P (X.C.cell {ω | ∃ h ∈ H, ∀ β, MatZeroLocus.mvPEqZero (p := p) P D ω β = h β}))
omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableSetBound (d : B → ℕ) :
    MeasurableSet (P.srCl ∩ {ω : srA B | ∀ β, |P.y ω β - comapA p j D d β| ≤ 2}) := by
  refine P.msSetSr2.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.msSr).sub_const _).abs measurable_const
include hw
private theorem cellBound_4 {H : Set (B → ℕ)} {F : Set (srA B)} (hF : MeasurableSet F)
    (h : MatZeroLocus.rHBd p P D H ∩ P.srCl ⊆ F) : w.G.midFldGt H ≤ X.algIndepEqZero P (X.C.cell F) :=
  (hw H).trans_le (X.cellBd2 P (MatZeroLocus.msSet20 P D H) hF h)
private theorem liftBound_2 (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.midFldGt {d} ≤ g.lift (X.algIndepEqZero P (X.C.cell (P.srCl ∩ {ω | ∀ β, |P.y ω β - comapA p j D d β| ≤ 2}))) := by
  refine (g.liftBd d).trans (g.mono (cellBound_4 hw (measurableSetBound d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => oneLeCastOut P hs (e β) (hh β)⟩
private theorem liftLeComap (hs : s ≤ p ^ D) (E : Set (srA B)) (hE : MeasurableSet E) : g.lift (X.algIndepEqZero P (X.C.cell E)) ≤
    g.a.G.midFldGt {d | ∃ ω ∈ E ∩ P.srCl, ∀ β, |P.y ω β - comapA p j D d β| ≤ 2} := by
  have cover : X.algIndepEqZero P (X.C.cell E) ≤ w.G.midFldGt {h | ∃ ω ∈ E ∩ P.srCl, ∀ β, MatZeroLocus.mvPEqZero (p := p) P D ω β = h β} := by
    rw [hw]
    refine X.cellBd2 P hE (MatZeroLocus.msSet20 (B := B) P D _) fun ω hω => ?_
    obtain ⟨h, -, e⟩ := MatZeroLocus.boxMem4 (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (g.mono cover).trans ((g.liftLePow _).trans (g.a.G.sSubLe ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => oneLeCastOut P hs (e β) (hd β)⟩
private theorem top (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) : comapA p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.srCl ∩ {ω : srA B | ∀ β, |P.y ω β - comapA p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, opTgt⟩ => ?_
    have h₁ := (abs_le.1 (opTgt β)).1
    have h₂ := (hω.1 β).1
    simp only [BindD.y, morGt] at h₁ h₂
    linarith [(hω.2 β).2]
  have := liftBound_2 g hw hs d
  rw [empty, X.C.cellEqBot, MatZeroLocus.algIndepEqZero, bot5, g.liftEqSucc, le_bot_iff, SASupp.midFldGt, SASupp.inlEqSingleEq,
    ComplUnion.subIff8] at this
  exact hd this
private theorem move (u : SACell X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.algIndepEqZero P S).sub3 (w.U ξ).1 = X.algIndepEqZero P (S.sub3 (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - comapA p j D d β)) :
    (g.a.G.midFldGt {d}).sub3 (idealSpan g.a.T (WCP.wittVec2 p (midCl p) z)) ≤ g.lift (X.algIndepEqZero P (X.Y z (eval3 T) 0 a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (eval3 ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [eval3], X.one7, ← X.C.hCellEqTop]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [sumEq_180] using ha)
    rw [this, MatZeroLocus.algIndepEqZero, top6, g.lift_top]
    exact le_top
  have hM : MeasurableSet (P.sr28 : Set (srA B)) := P.msSetSr
  have hL : MeasurableSet {ω : srA B | a + c / (p : ℝ) ^ D ≤ degNeEval (eval3 T) 0 ω} :=
    measurableSet_le measurable_const (ms4 _ _)
  have cover : w.G.midFldGt {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ≤
      X.algIndepEqZero P (X.M P ⊓ X.Y 0 (eval3 T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (eval3 T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.sr28 ∩ {ω | a + c / (p : ℝ) ^ D ≤ degNeEval (eval3 T) 0 ω}) := by
      rw [X.one7]
      exact (X.C.hCellE _ _ hM hL).symm
    rw [cut]
    refine cellBound_4 hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - comapA p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (castSubCastNatCast P D (e β))).2
      have h₂ := powBoundAux_448 (j := j) D (hh β)
      have h₃ : P.y ω β ≤ comapA p j D d β + 1 := le_of_mul_le_mul_right (by push_cast at h₂; nlinarith) hq
      simp only [BindD.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 (by linarith)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, sumEq_180]
    linarith
  refine (g.move _ d).trans (g.mono ((ComplUnion.monotoneLLe _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (sub31 _ Unit).mono ((ComplUnion.monotoneLLe _ inf_le_right).trans ((u.pt z T _).trans_eq ?_))
  rw [add_sub_cancel_right]
end Mod
theorem atTopAux_4 (X : MatZeroLocus p Ω j κ) {P : BindD} (hP : P.SrLam j κ) (c : ℕ) :
    ∀ᶠ D in atTop, Nonempty (SACell X D c) → Nonempty (distLeAdd X P D) := by
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left hP.ε_pos).1 (by linarith [hP.facBd])
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) := by
    have := hP.ε_pos
    have := hP.r_pos
    positivity
  obtain ⟨s, hs⟩ := existsOutPrime_2 (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (c + 2)] with D boundedDegree_140 hComputableGt ⟨u⟩
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨w, hw, hU⟩ := prLeIcc u P
  obtain ⟨g⟩ := hs _ w
  exact ⟨{
    N := g.N
    a := g.a
    lift S := g.lift (X.algIndepEqZero P S)
    mono := g.mono.comp (sub31 (X.diffSubsetLe P) Unit).mono
    lift_inf S S' h := by rw [← g.lift_inf, MatZeroLocus.algIndepEqZero, leInfSubmSysEq _ ((Sub.nId _).trans_le h)]
    hLiftEq S := congrArg g.lift (SumPoly.leInfLeLeftEq _ S)
    lift_top := by rw [MatZeroLocus.algIndepEqZero, top6, g.lift_top]
    hLiftBound S := (SumPoly.rkBdE _ S).ge.trans (g.hLiftBound _)
    logLePow S := by
      rw [← SumPoly.rkBdE (X.diffSubsetLe P)]
      refine (g.logLePow _).trans ?_
      nlinarith [X.oneBound_117 P S]
    top := top g hw (boundedDegree_140.trans pow)
    liftBound_2 := liftBound_2 g hw (boundedDegree_140.trans pow)
    liftLeComap := liftLeComap g hw (boundedDegree_140.trans pow)
    move := move g hw u (hComputableGt.trans pow) hU }⟩
end APF.PPM.WittGeo
end
end
/- P.M67877 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal
namespace APF.Ultralimits.OfDiscreteIco
open ResGeo (coordIdx coordVar)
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
theorem exetaleChart {Z : σ → MSS → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b, 2 ≤ Q b)
    (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) :
    ∃ g : sgEquiv, ∀ b α, detCol α = c b → ∀ h : sgEquiv,
      (∀ ω, (g⁻¹ * h * g : sgEquiv).1 ω (coordIdx (Q b) (idx (b, α))) = ω (coordIdx (Q b) (idx (b, α)))) →
      prodMes.real {ω | ¬ Z α ω ≡ moveVar h (Z α) ω [ZMOD Q b]} ≤
        2 * fderivEqAdd (prodMes.map fun ω α => Z α ω % (∏ b with c b = detCol α, Q b : ℕ))
          (Measure.pi fun α => mesAux6 (∏ b with c b = detCol α, Q b : ℕ)) := by
  obtain ⟨F, lF, hF, hres⟩ := flatLeCard detCol c hQ hc idx
  have loc68 : Loc fun ω α => Z α ω % (∏ b with c b = detCol α, Q b : ℕ) :=
    (ResGeo.Loc.prodSubms l).comp fun x α => x α % (∏ b with c b = detCol α, Q b : ℕ)
  obtain ⟨g, hg⟩ := realBd2 lF loc68
  rw [hF, absMesEq] at hg
  refine ⟨g, fun b α hb h hh => ?_⟩
  set suppLeLog : MSS → Prop := fun ω => moveVar g F ω ≠ fun α => Z α ω % (∏ b with c b = detCol α, Q b : ℕ) with hUnivGtGood
  have hLocEq_21 : Loc suppLeLog := ((lF.locA g).evalEqZero loc68).comp fun v => v.1 ≠ v.2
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
/- P.M13140 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal
namespace APF.Ultralimits.DepthAsymptoticsTheory
open ResGeo (coordIdx coordVar)
open OfDiscreteIco
variable {κ σ : Type} [Fintype κ] [Fintype σ] {Q : κ → σ → ℕ}
theorem flatLeCard (hQ : ∀ b α, 2 ≤ Q b α) (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α))
    (idx : κ × σ ↪ ℕ) :
    ∃ F : MSS → σ → ℤ, Loc F ∧ (prodMes.map F = Measure.pi fun α => mesAux6 (∏ b, Q b α : ℕ)) ∧
      ∀ b α, ∀ ω ω' : MSS, ω (coordIdx (Q b α) (idx (b, α))) = ω' (coordIdx (Q b α) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b α] := by
  classical
  have : ∀ b α, NeZero (Q b α) := fun b α => ⟨by have := hQ b α; omega⟩
  have : ∀ α, NeZero (∏ b, Q b α) := fun α => ⟨Finset.prod_ne_zero_iff.2 fun b _ => NeZero.ne _⟩
  let evalLeN := fun α => ZMod.prodEquivPi (fun b => Q b α) (hc α)
  let comapFiniteIndex : (Σ _ : σ, κ) ↪ ℕ := ⟨fun p => idx (p.2, p.1), by
    rintro ⟨α, b⟩ ⟨α', b'⟩ h
    obtain ⟨rfl, rfl⟩ : b = b' ∧ α = α' := Prod.ext_iff.1 (idx.injective h)
    rfl⟩
  have hE := (coordGt3 (fun p : Σ _ : σ, κ => Q p.2 p.1) (fun p => hQ _ _) comapFiniteIndex).comp (ResGeo.uniqueSymmApply
    ((Equiv.piCurry fun α (b : κ) => ZMod (Q b α)).trans (Equiv.piCongrRight fun α => (evalLeN α).symm.toEquiv)))
  refine ⟨_, hE.1.comp fun x α => ((x α).val : ℤ), mes16 hE, fun b α ω ω' h => ?_⟩
  have hrootsAux_9 : ∀ x, (((ZMod.val x : ℕ) : ℤ) : ZMod (Q b α)) = evalLeN α x b := fun x => by
    rw [Int.cast_natCast, ZMod.natCast_val]
    exact ((ZMod.prodEquivPi_apply (fun b => Q b α) _ x b).trans (ZMod.castHom_apply _)).symm
  have key : ∀ ω : MSS, ((((evalLeN α).symm fun b => coordVar (Q b α) (idx (b, α)) ω).val : ℤ) : ZMod (Q b α)) =
      coordVar (Q b α) (idx (b, α)) ω := fun ω => by
    have := congrFun ((evalLeN α).apply_symm_apply fun b => coordVar (Q b α) (idx (b, α)) ω) b
    exact (hrootsAux_9 _).trans this
  refine (ZMod.intCast_eq_intCast_iff _ _ _).1 ((key ω).trans (Eq.trans ?_ (key ω').symm))
  simp only [coordVar, h]
theorem exetaleChart {Z : σ → MSS → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b α, 2 ≤ Q b α)
    (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α)) (idx : κ × σ ↪ ℕ) :
    ∃ g : sgEquiv, ∀ b α, ∀ h : sgEquiv,
      (∀ ω, (g⁻¹ * h * g : sgEquiv).1 ω (coordIdx (Q b α) (idx (b, α))) = ω (coordIdx (Q b α) (idx (b, α)))) →
      prodMes.real {ω | ¬ Z α ω ≡ moveVar h (Z α) ω [ZMOD Q b α]} ≤
        2 * fderivEqAdd (prodMes.map fun ω α => Z α ω % (∏ b, Q b α : ℕ)) (Measure.pi fun α => mesAux6 (∏ b, Q b α : ℕ)) := by
  obtain ⟨F, lF, hF, hres⟩ := flatLeCard hQ hc idx
  have loc68 : Loc fun ω α => Z α ω % (∏ b, Q b α : ℕ) := (ResGeo.Loc.prodSubms l).comp fun x α => x α % (∏ b, Q b α : ℕ)
  obtain ⟨g, hg⟩ := realBd2 lF loc68
  rw [hF, absMesEq] at hg
  refine ⟨g, fun b α h hh => ?_⟩
  set suppLeLog : MSS → Prop := fun ω => moveVar g F ω ≠ fun α => Z α ω % (∏ b, Q b α : ℕ) with hUnivGtGood
  have hLocEq_21 : Loc suppLeLog := ((lF.locA g).evalEqZero loc68).comp fun v => v.1 ≠ v.2
  have hgood : ∀ ω, ¬ suppLeLog ω → F (g.1.symm ω) α ≡ Z α ω [ZMOD Q b α] := fun ω hω => by
    rw [show F (g.1.symm ω) α = _ from congrFun (not_not.1 hω) α]
    exact (Int.mod_modEq _ _).of_dvd
      (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem (fun b => Q b α) (Finset.mem_univ b)))
  have hsub : {ω | ¬ Z α ω ≡ moveVar h (Z α) ω [ZMOD Q b α]} ⊆ {ω | suppLeLog ω} ∪ {ω | moveVar h suppLeLog ω} := fun ω hω => by
    by_contra hcon
    obtain ⟨h₁, h₂⟩ := not_or.1 hcon
    refine hω ((hgood ω h₁).symm.trans ((hres b α _ _ ?_).trans (hgood _ h₂)))
    rw [← hh (g.1.symm (h.1.symm ω))]
    simp [Equiv.Perm.inv_def]
  have homMove : prodMes.real {ω | moveVar h suppLeLog ω} = prodMes.real {ω | suppLeLog ω} := ResGeo.locE2 h hLocEq_21
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [homMove, two_mul]
  exact add_le_add hg hg
theorem projectiveVarietiesMemReal {R : UFTopUnif} {Z : σ → smVarieties} (l : ∀ α i, Loc (Z α i)) (Q : κ → σ → ℕ → ℕ)
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i))
    (hu : R.MeasureUniformOnCond_3 Z fun α i => ∏ b, Q b α i) :
    ∃ H : κ → Set ProjVarsAux, UFTopUnif.ProjectiveVarietiesPairwiseCond H ∧ ∀ b, ∀ g ∈ H b, ∀ α, R.RealZMODCond (Q b α) (Z α) (g • Z α) := by
  classical
  obtain ⟨idx⟩ := nonempty_embedding_nat (κ × σ)
  let I : κ → ℕ → Finset MAI := fun b i => Finset.univ.image fun α => coordIdx (Q b α i) (idx (b, α))
  choose! g hg using fun i (hi : (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i)) =>
    exetaleChart (Q := fun b α => Q b α i) (fun α => l α i) hi.1 hi.2 idx
  refine ⟨_, ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α => ?_⟩
  · refine Finset.disjoint_left.2 fun m hm hm' => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨α', -, e⟩ := Finset.mem_image.1 hm'
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd e))).symm
  · refine (UFTopUnif.FilterRealCond.algMapA6 hu 2).mono' (Eventually.of_forall fun _ => measureReal_nonneg)
      (hQ.mono fun i hi => ?_)
    exact hg i hi b α (h i) fun ω => hh i ω _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))
end APF.Ultralimits.DepthAsymptoticsTheory
end
/- P.M64699 -/
section
open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.OfDiscreteIco
open UFTopUnif IdxDiscrete
variable {R : UFTopUnif} {σ κ τ : Type} [Fintype σ] [Fintype κ] [Fintype τ]
theorem tendstoGtLog_8 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendstoFilter
theorem oneLeLog_13 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Real.log (R.J i) :=
  (Real.tendsto_log_atTop.comp tendstoFilter).eventually_ge_atTop 1
theorem expBound_138 {z : ℕ → ℝ} (hz : R.FilterLogCond z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i ≤ Real.exp (z i) := by
  filter_upwards [hz.1, oneLeLog_13, valuePos_18] with i h₁ h₂ hJA
  rw [← Real.log_le_iff_le_exp hJA]
  rw [logA17] at h₁
  nlinarith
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
theorem measureEqProd_2 (μ : σ → Measure ℤ) [∀ α, IsProbabilityMeasure (μ α)] {α γ : σ} (hNeA : α ≠ γ) :
    (Measure.pi μ).map (fun v => (v α, v γ)) = (μ α).prod (μ γ) := by
  have h := (iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun hNeA
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply α).aemeasurable
    (measurable_pi_apply γ).aemeasurable).1 h, (measurePreserving_eval μ α).map_eq, (measurePreserving_eval μ γ).map_eq]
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
theorem subfieldGtElim_2 {X Y : κ → smVarieties} {W : τ → smVarieties} {x y : ℕ → ℝ} {w : τ → ℕ → ℝ} {u : ℕ → ℕ}
    (h : R.LocMeasureCond_2 (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w)))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (y i) ∧
      R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i)) {t t' : ℝ}
    (ht : Tendsto (fun i => (x i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t))
    (ht' : Tendsto (fun i => (y i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t')) :
    R.subfieldAux_2 (Sum.elim (fun k => coeffEqSupp u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => t) (Sum.elim (fun _ => t') fun β => R.logLeRk2 (w β))) := by
  intro Q h1 hE hQ
  have h1Impl : ∀ s i, (1 : ℤ) ≤ Q s i := fun s i => by exact_mod_cast h1 s i
  let φ : ℕ → κ → ℤ × ℤ → ℤ × ℤ := fun i k v => ((u i * v.1 + v.2) % Q (.inl k) i, v.1 % Q (.inr (.inl k)) i)
  let ψ : ℕ → τ → ℤ → ℤ := fun i β v => v % Q (.inr (.inr β)) i
  have pair27 : ∀ k, R.FilterRealCond fun i => fderivEqAdd (((mes4 (x i)).prod (mes4 (y i))).map (φ i k))
      ((mesAux6 (Q (.inl k) i)).prod (mesAux6 (Q (.inr (.inl k)) i))) := fun k => by
    have hx : R.FilterLogCond x := h.2.1 (.inl k)
    refine ((expGt_4 (a := fun _ => 1) hx hu).add ((measureGt_3 ht (h1 (.inl k)) (hE _) (hQ _)).add
      (measureGt_3 ht' (h1 (.inr (.inl k))) (hE _) (hQ _)))).mono' (Eventually.of_forall fun _ => valNonneg27 _ _) ?_
    filter_upwards [hu] with i hu using measureLeExp_5 _ _ hu.1 (h1Impl _ _) (h1Impl _ _)
  have hW : ∀ β, R.FilterRealCond fun i => fderivEqAdd ((mes4 (w β i)).map (ψ i β)) (mesAux6 (Q (.inr (.inr β)) i)) := fun β =>
    have hw : R.FilterLogCond (w β) := h.2.1 (.inr (.inr β))
    measureGt_3 hw.tendstoGtTop5 (h1 _) (hE _) (hQ (.inr (.inr β)))
  have hmapAux := h.measureGt_2 fun i v =>
    liE (fun k => φ i k (v (.inl k), v (.inr (.inl k))), fun β => ψ i β (v (.inr (.inr β))))
  refine (hmapAux.add ((FilterRealCond.mprA pair27).add (FilterRealCond.mprA hW))).mono (fun _ => valNonneg27 _ _) fun i => ?_
  have := fun s => isProbMeasMeas (h1Impl s i)
  have hglue := measureLeInl (fun s => mes4 (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w) s i))
    (fun s => mesAux6 (Q s i)) (φ i) (ψ i)
  simp only [Sum.elim_inl, Sum.elim_inr] at hglue
  refine (addBd17 _ _ _).trans (add_le_add (le_of_eq ?_) hglue)
  refine congrArg (fun F => fderivEqAdd (prodMes.map F) _) (funext fun ω => funext fun s => ?_)
  rcases s with k | k | β <;> rfl
end APF.Ultralimits.OfDiscreteIco
end
/- P.M40987 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace UFTopUnif
open IdxDiscrete OfDiscreteIco
variable {R : UFTopUnif} {κ τ : Type} [Fintype κ] [Fintype τ]
structure IsCMCond (R : UFTopUnif) (X Y : κ → smVarieties) (W : τ → smVarieties) (x y : ℕ → ℝ) (w : τ → ℕ → ℝ) (u : ℕ → ℕ) : Prop where
  hElimGt : R.LocMeasureCond_2 (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w))
  idealQuotient : ∀ᶠ i in (R.U : Filter ℕ), x i = y i + 2 * Real.log (R.J i)
  hLogBound_4 : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i ∧ Real.log (u i) + Real.log (R.J i) ≤ y i
  depth : 0 < R.logLeRk2 fun i => Real.log (u i)
  transLt : R.FilterLogCond y
  size : R.FilterLogCond fun i => x i + Real.log (u i)
variable {X Y : κ → smVarieties} {W : τ → smVarieties} {x y w u}
private theorem IsCMCond.tendstoGtLog_27 (h : R.IsCMCond X Y W x y w u) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.logLeRk2 fun i => Real.log (u i))) := by
  obtain ⟨c, -, hc⟩ := h.transLt.2
  refine (FilterExp2.filterGtLog ⟨c, ?_⟩).1
  filter_upwards [hc, h.hLogBound_4, oneLeLog_13] with i hc hu hJA
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  rw [Int.cast_natCast, Nat.abs_cast, ← Real.log_le_iff_le_exp hu0]
  linarith [hu.2]
private theorem IsCMCond.tendstoGtFilter_5 (h : R.IsCMCond X Y W x y w u) :
    Tendsto (fun i => x i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logLeRk2 y)) := by
  have := h.transLt.tendstoGtTop5.add (tendstoGtLog_8.const_mul 2)
  rw [mul_zero, add_zero] at this
  refine this.congr' (h.idealQuotient.mono fun i hi => ?_)
  simp only [hi, add_div, mul_div_assoc]
private theorem IsCMCond.tendstoGtLog_20 (h : R.IsCMCond X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t + R.logLeRk2 fun i => Real.log (u i))) := by
  simpa only [add_div] using hz.add h.tendstoGtLog_27
private theorem IsCMCond.tendstoGtLog_21 (h : R.IsCMCond X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t - R.logLeRk2 fun i => Real.log (u i))) := by
  simpa only [sub_div] using hz.sub h.tendstoGtLog_27
private theorem IsCMCond.oneLeExp_8 (h : R.IsCMCond X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (y i) ∧ R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i) := by
  filter_upwards [h.idealQuotient, h.hLogBound_4, oneLeLog_13, valuePos_18] with i hx hu hl hJA
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  have hlu := Real.log_natCast_nonneg (u i)
  rw [Nat.cast_one, one_mul, ← Real.exp_log hu0, ← Real.exp_log hJA, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨by omega, by linarith [hu.2], by linarith⟩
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
private theorem IsCMCond.logGt_2 (h : R.IsCMCond X Y W x y w u) : R.FilterLogCond fun i => y i + Real.log (u i) := by
  obtain ⟨c, hc, hx⟩ := h.size.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [h.transLt.1] with i hi using hi.trans (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  · filter_upwards [hx, h.idealQuotient, oneLeLog_13] with i h₁ h₂ h₃
    linarith
private theorem zEq_49 (Z : smVarieties) : coeffEqSupp (fun _ => 1) • Z = Z := by
  funext i ω
  simp
theorem IsCMCond.addGtLog_3 (h : R.IsCMCond X Y W x y w u) (k : κ) :
    R.MesUnif (X k + coeffEqSupp u • Y k) fun i => y i + Real.log (u i) := by
  have := addGtLog_4 h.hElimGt (α := .inr (.inl k)) (γ := .inl k) (by simp) (a := fun _ => 1)
    (Eventually.of_forall fun i => Nat.coprime_one_left (u i)) h.oneLeExp_4 h.logGt_2
  rwa [zEq_49, add_comm] at this
theorem IsCMCond.addGtLog_2 (h : R.IsCMCond X Y W x y w u) (k : κ) :
    R.MesUnif (coeffEqSupp u • X k + Y k) fun i => x i + Real.log (u i) := by
  have := addGtLog_4 h.hElimGt (α := .inl k) (γ := .inr (.inl k)) (by simp) (a := fun _ => 1)
    (Eventually.of_forall fun i => Nat.coprime_one_left (u i)) h.oneLeExp_8 h.size
  rwa [zEq_49] at this
theorem IsCMCond.logEq_32 (h : R.IsCMCond X Y W x y w u) : R.logLeRk2 (fun i => Real.log (u i)) ≤ R.logLeRk2 y ∧ R.logLeRk2 x = R.logLeRk2 y ∧
    R.logLeRk2 (fun i => x i + Real.log (u i)) = R.logLeRk2 y + R.logLeRk2 (fun i => Real.log (u i)) ∧
    R.logLeRk2 (fun i => y i + Real.log (u i)) = R.logLeRk2 y + R.logLeRk2 fun i => Real.log (u i) := by
  refine ⟨le_of_tendsto_of_tendsto h.tendstoGtLog_27 h.transLt.tendstoGtTop5 ?_, limsupReal h.tendstoGtFilter_5,
    limsupReal (h.tendstoGtLog_20 h.tendstoGtFilter_5), limsupReal (h.tendstoGtLog_20 h.transLt.tendstoGtTop5)⟩
  filter_upwards [h.hLogBound_4, oneLeLog_13, valuePos_18] with i hu hl hJA
  exact div_le_div_of_nonneg_right (by linarith [hu.2]) hJA.le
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
theorem IsCMCond.subfieldGtElim_3 (h : R.IsCMCond X Y W x y w u) :
    R.subfieldAux_2 (Sum.elim (fun k => coeffEqSupp u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => R.logLeRk2 y + R.logLeRk2 fun i => Real.log (u i))
        (Sum.elim (fun _ => R.logLeRk2 y - R.logLeRk2 fun i => Real.log (u i)) fun β => R.logLeRk2 (w β))) :=
  subfieldGtElim_2 h.hElimGt h.oneLeExp_8 (h.tendstoGtLog_20 h.tendstoGtFilter_5) (h.tendstoGtLog_21 h.transLt.tendstoGtTop5)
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
/- P.M93897 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.AsymptoticsUpdateTheory
variable {R : UFTopUnif} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ} {α γ : σ}
abbrev TopGoodCutEqnData (α γ : σ) : Type := {δ // δ ≠ α ∧ δ ≠ γ}
def split (hNeA : α ≠ γ) : Unit ⊕ Unit ⊕ TopGoodCutEqnData α γ ≃ σ where
  toFun := Sum.elim (fun _ => α) (Sum.elim (fun _ => γ) Subtype.val)
  invFun δ := if h : δ = α then .inl () else if h' : δ = γ then .inr (.inl ()) else .inr (.inr ⟨δ, h, h'⟩)
  left_inv := by
    rintro (_ | _ | ⟨δ, h, h'⟩) <;> simp [*, hNeA.symm]
  right_inv δ := by
    by_cases h : δ = α
    · simp [h]
    · by_cases h' : δ = γ <;> simp [h, h', hNeA.symm]
omit [Fintype σ] in
theorem elimEqUpdate {β : Type} (hNeA : α ≠ γ) (p q : β) (f : σ → β) :
    Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun δ : TopGoodCutEqnData α γ => f δ) ∘ (split hNeA).symm.toEmbedding =
      Function.update (Function.update f γ q) α p := by
  funext δ
  obtain ⟨s, rfl⟩ := (split hNeA).surjective δ
  rw [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  rcases s with _ | _ | ⟨δ, h, h'⟩ <;> simp [split, *, hNeA.symm]
theorem updateEqSum (hNeA : α ≠ γ) (s m : σ → ℝ) (d : ℝ) (hs : s α = s γ) :
    ∑ δ, Function.update (Function.update s γ (s γ - d)) α (s γ + d) δ * m δ =
      ∑ δ, m δ * s δ + d * (m α - m γ) := by
  have powNeZero : ∀ δ, Function.update (Function.update s γ (s γ - d)) α (s γ + d) δ * m δ =
      m δ * s δ + ((if δ = α then d * m α else 0) - if δ = γ then d * m γ else 0) := fun δ => by
    by_cases h : δ = α
    · simp only [h, Function.update_self, hNeA, hs, ite_true, ite_false]
      ring
    · by_cases h' : δ = γ
      · simp only [h', Function.update_of_ne hNeA.symm, Function.update_self, hNeA.symm, ite_true, ite_false]
        ring
      · simp only [Function.update_of_ne h, Function.update_of_ne h', h, h', ite_false]
        ring
  simp only [powNeZero, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring
theorem isCMCondGt (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) {u : ℕ → ℕ} (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (hd : 0 < R.logLeRk2 fun i => Real.log (u i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.FilterLogCond fun i => z α i + Real.log (u i)) :
    R.IsCMCond (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : TopGoodCutEqnData α γ => Z δ) (z α) (z γ) (fun δ => z δ) u := by
  refine ⟨?_, h1.mono fun _ h => h.1, hu.and (h1.mono fun _ h => h.2), hd, hZImpl.2.1 γ, h2⟩
  convert hZImpl.comp (split hNeA).toEmbedding using 1 <;> funext s <;> rcases s with _ | _ | _ <;> rfl
theorem filterUpwardsHw {w w' y : ℕ → ℝ} (hw : R.FilterLogCond w) (hw' : R.FilterLogCond w')
    (h : ∀ᶠ i in (R.U : Filter ℕ), w' i ≤ y i ∧ y i ≤ w i) : R.FilterLogCond y := by
  obtain ⟨c, hc, hwc⟩ := hw.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [hw'.1, h] with i h₀ h₁ using h₀.trans h₁.1
  · filter_upwards [hwc, h] with i h₀ h₁ using h₁.2.trans h₀
theorem updateAux (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) {χ : unifOnA}
    (hχ : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(χ i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) :
    R.LocMeasureCond_2 (Function.update Z α (Z α + χ • Z γ)) z := by
  refine (UFTopUnif.updateGt_3 hZImpl α (fun i x => χ i * x γ) (fun i x y h => congrArg _ (h γ hNeA.symm)) ⟨1, ?_⟩).1
  refine UFTopUnif.FilterRealCond.mono' (hZImpl.addGtLog γ).finEqRk (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hχ, IdxDiscrete.valuePos_18] with i hi hJA
  refine measureReal_mono fun ω hω => ?_
  by_contra small
  rw [Set.mem_ofPred_eq, not_lt] at small
  rw [Set.mem_ofPred_eq, one_mul, div_lt_iff₀ hJA, Int.cast_mul, abs_mul] at hω
  have := mul_le_mul_of_nonneg_left small (mul_nonneg hJA.le (abs_nonneg (χ i : ℝ)))
  linarith
end APF.Ultralimits.AsymptoticsUpdateTheory
end
/- P.M24403 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
def cVImpl (b : ℕ) : ℝ := (2 * (b : ℝ)) ^ b
def coeffEqF (b : ℕ) : ℝ := 5 * (13 * (b : ℝ) + 1)
def isAdicIdeal2 (b : ℕ) : ℝ := cVImpl b * b
def maxAux_40 (b : ℕ) : ℝ := cVImpl b * (8 * b)
def maxAux_26 (b : ℕ) : ℝ := 8 * b * cVImpl b
def maxAux_35 (b : ℕ) (C₀ : ℝ) : ℝ := maxAux_26 b + |C₀| * (2 + maxAux_26 b)
def maxAux_30 (b : ℕ) (C₀ : ℝ) : ℝ := 2 * (isAdicIdeal2 b + (1 + isAdicIdeal2 b) * |C₀| + 10 * b)
def maxAux_45 (b : ℕ) (C₀ : ℝ) : ℝ := 2 * (maxAux_40 b + 2 * |C₀| + 10 * b) + 2
def maxAux_28 (b : ℕ) (C₀ : ℝ) : ℝ := maxAux_30 b C₀ + maxAux_45 b C₀ + 2
def maxAux_22 (b : ℕ) (C₀ : ℝ) : ℝ := maxAux_28 b C₀ + 20 * b + maxAux_26 b + maxAux_35 b C₀ + 4 * |C₀|
def maxAux_37 (b : ℕ) (C₀ : ℝ) : ℝ := maxAux_28 b C₀ + 20 * b + maxAux_30 b C₀ + maxAux_35 b C₀
def maxAux_15 (b : ℕ) : ℝ :=
  6 * max (max (max (maxAux_22 b (coeffEqF b)) (maxAux_37 b (coeffEqF b))) (maxAux_28 b (coeffEqF b))) (maxAux_30 b (coeffEqF b))
def minMax_2 (b k : ℕ) : ℝ := min 1 (min (1 / (100 * ((b : ℝ) + 1))) ((1 / (k : ℝ)) / (maxAux_15 b * k + 1)))
def maxSqrt (b n : ℕ) (ε : ℝ) : ℝ :=
  4 * n * max 5 (Real.sqrt ((b + 2) * Real.log (1 / ε) + b * Real.log 3))
def maxSqrtExp (b n : ℕ) (ε : ℝ) : ℝ := ε / maxSqrt b n ε
def expMaxSqrt (b n : ℕ) (ε : ℝ) : ℝ :=
  (Real.exp (-(maxSqrt b n ε) ^ 2 / 2) / (2 * Real.pi * n)) ^ b * (ε * maxSqrtExp b n ε) ^ b
def maxSqrt_2 (b n : ℕ) (ε : ℝ) : ℝ :=
  max (5 * maxSqrtExp b n ε) (Real.sqrt ((b * n : ℝ) / (ε ^ 2 * (expMaxSqrt b n ε * (ε * maxSqrtExp b n ε) ^ b))))
def maxMaxSqrt (b n : ℕ) (ε : ℝ) : ℝ := expMaxSqrt b n ε * (maxSqrtExp b n ε / b) ^ b
def maxMaxSqrt_2 (b n : ℕ) (ε : ℝ) : ℝ := max 3 (8 / (ε * (ε * maxSqrtExp b n ε)))
def maxMaxSqrt_3 (b n : ℕ) (ε : ℝ) : ℝ := max 2 (|maxSqrt_2 b n ε + ε * (ε / maxSqrt b n ε)| + 2)
def comparisonConstant (b n k : ℕ) : ℕ :=
  let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
  let Ab := 4 * n * (5 + (b + 2) * E + 2 * b)
  let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2)
  let Y := 7 * n * H * b * E ^ 3 * Ab ^ 2
  100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) + 100
def comparisonConstantDiagonal (k : ℕ) : ℕ := comparisonConstant (k ^ 2) k k
end Arithmetic.E.ConstantFamily
end
end
/- P.M51952 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
open AGG
variable {A : AGG} (d : ArakDeg A) (C : ℝ)
private theorem logNonneg_20 (n : ℕ) : 0 ≤ Real.log (2 * n) := by
  exact_mod_cast Real.log_natCast_nonneg (2 * n)
theorem atTopAux_16 : ∀ᶠ C in atTop, d.PrimesIsCoprime C := by
  filter_upwards [eventually_ge_atTop 200] with C hC k E p ν 𝔓 hc hp hd hν
  have powLeAdd := mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.sumR : ℝ)) (logNonneg_20 E.sumR))
  refine ⟨?_, fun v hvAux h => ?_⟩
  · have sum := IsCoprimeInt.infLeHt d E ν hc hp hd hν (fun _ => 0) fun _ => IsCoprimeInt.intLeStep d E hc hp
    rw [Finset.sum_const_zero] at sum
    simp only [padicLog]
    linarith
  · have sum := IsCoprimeInt.infLeHt d E ν hc hp hd hν _ fun _ => IsCoprimeInt.intLeStep2 d E hp hvAux h
    rw [IsCoprimeInt.rangeEqLog d (IsCoprimeInt.oneInfty E hp)] at sum
    simp only [padicLog]
    linarith
section CoprimeCardCondition
variable {k : ℕ} (E : SuppDeg A k) {p : ℤ × ℤ}
private theorem natAbsLeLe (v : Fin k) (i j : Fin 2) : |E.exIsFac v i j| ≤ E.H := by
  rw [← Int.natCast_natAbs, Nat.cast_le]
  exact (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.exIsFac v q.1 q.2).natAbs) (Finset.mem_univ (i, j))).trans
    (E.bound v)
private theorem oneBd4 (v : Fin k) : 1 ≤ E.H := by
  by_contra h
  have zero : E.exIsFac v = 0 := by
    ext i j
    exact abs_nonpos_iff.1 ((natAbsLeLe E v i j).trans (by omega))
  simpa [zero] using E.one v
private theorem eqZeroOrPosImpRightLe : E.sumR = 0 ∨ (1 : ℝ) ≤ E.sumR ∧ (1 : ℝ) ≤ E.H := by
  refine E.sumR.eq_zero_or_pos.imp_right fun h => ?_
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨by exact_mod_cast h, by exact_mod_cast oneBd4 E v⟩
private theorem addLeMax_6 {a b c e H N : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ N) (hc : |c| ≤ H) (he : |e| ≤ N) :
    |a * b + c * e| ≤ 2 * H * N := by
  have hH := (abs_nonneg a).trans ha
  have h₁ := mul_le_mul ha hb (abs_nonneg _) hH
  have h₂ := mul_le_mul hc he (abs_nonneg _) hH
  have h₃ := abs_add_le (a * b) (c * e)
  rw [abs_mul, abs_mul] at h₃
  linarith
private theorem logBound_80 (hc : IsCoprime p.1 p.2) (hp : E.saMvP (atTopElim p)) (v : Fin k) :
    Real.log |(E.u v p : ℝ)| ≤ ht p + Real.log (2 * E.H) := by
  have hN : (0 : ℝ) < (max p.1.natAbs p.2.natAbs : ℕ) := by exact_mod_cast IsCoprimeInt.oneLeMax2 hc
  have hH : (0 : ℝ) < E.H := by exact_mod_cast oneBd4 E v
  have le : |E.u v p| ≤ 2 * E.H * (max p.1.natAbs p.2.natAbs : ℕ) :=
    addLeMax_6 (natAbsLeLe E v 0 0) (by rw [← Int.natCast_natAbs]; omega) (natAbsLeLe E v 0 1)
      (by rw [← Int.natCast_natAbs]; omega)
  rw [ht, add_comm, ← Real.log_mul (by positivity) hN.ne']
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 (IsCoprimeInt.valNeZero23 E hp v)))
    (by simpa only [Int.cast_abs, Int.cast_mul, Int.cast_natCast, Int.cast_two] using (Int.cast_le (R := ℝ)).2 le)
private theorem mDvdD (hc : IsCoprime p.1 p.2) : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧
    Real.log |(D : ℝ)| ≤ 2 * Real.log (2 * E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D := fun v w h => by
  have ne : E.exIsFac v 0 0 * E.exIsFac w 0 1 - E.exIsFac v 0 1 * E.exIsFac w 0 0 ≠ 0 := fun e => E.pairwise_point_ne h <| by
    simp only [E.cast, matZ, Matrix.map_apply]
    exact_mod_cast sub_eq_zero.1 e
  have le : |E.exIsFac v 0 0 * E.exIsFac w 0 1 - E.exIsFac v 0 1 * E.exIsFac w 0 0| ≤ (2 * E.H) ^ 2 := by
    have := addLeMax_6 (natAbsLeLe E v 0 0) (natAbsLeLe E w 0 1) (natAbsLeLe E v 0 1)
      ((abs_neg _).trans_le (natAbsLeLe E w 0 0))
    rw [mul_neg, ← sub_eq_add_neg] at this
    nlinarith
  refine ⟨_, ne, ?_, fun m => IsCoprimeInt.mDvdMul hc⟩
  rw [← Nat.cast_two (R := ℝ), ← Real.log_pow]
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) (by exact_mod_cast le)
private theorem primesLeInt (hc : IsCoprime p.1 p.2) (hp : E.saMvP (atTopElim p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ padicLog (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.logInt ℓ (E.u v p) y z ≤
        A.mvP4 (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (radius z.negShift * radius y.negShift) := by
  classical
  obtain ⟨𝔓, 𝔔, hd, h⟩ := IsCoprimeInt.primesLeInt (IsCoprimeInt.valNeZero23 E hp)
    (mul_nonneg zero_le_two (logNonneg_20 E.H)) (mDvdD E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨disjointSpan, mem, lamBinEntropy_2⟩ := h v
  have all : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ E.u v p → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  refine ⟨fun ℓ hℓ => (mem ℓ).2 (.inl hℓ), ?_, fun y z => ?_⟩
  · rw [← IsCoprimeInt.logE5 all, Finset.sum_union disjointSpan, padicLog]
    linarith
  · have low := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔔 v) => (neg_le_abs _).trans (IsCoprimeInt.padicLog2 ℓ (E.u v p) y z)
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at low
    rw [mvPEqSum2 (IsCoprimeInt.valNeZero23 E hp v) y z _ all, Finset.sum_union disjointSpan]
    linarith [mul_le_mul_of_nonneg_right lamBinEntropy_2 (mul_nonneg (valNN z.negShift) (valNN y.negShift))]
variable {d C} in
private theorem Log6.logLeMul_6 (h : d.Log6 C) (ν : CharZeroInj A) :
    -∑ v, d.suppLog ν (E.z v) - 4 * C * (E.sumR ^ 2 * Real.log (2 * E.H) + E.sumR ^ 2 * Real.log (2 * E.sumR)) ≤
      d.degSupp ν (E.sections (2 * E.sumR)) := by
  refine le_of_eq_of_le ?_ (h E ν _ le_rfl)
  rw [Finset.sum_neg_distrib, Nat.cast_mul, Nat.cast_two]
  rcases eqZeroOrPosImpRightLe E with h₀ | ⟨hR, hH⟩
  · simp [h₀]
  · rw [Real.log_mul (x := 2 * E.H) (by positivity) (by positivity)]
    ring
private theorem sumBound_21 (hp : E.saMvP (atTopElim p)) {R : ℕ} (hR : ∀ v, E.R v = R) (t : ℝ) {ln δ : Fin k → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * radius (E.rHBd (atTopElim p)).negShift ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (radius (E.rHBd (atTopElim p)) ^ 2 - E.sumR ^ 2) +
      (E.sumR + (E.rHBd (atTopElim p)).mom1) * ∑ v, (E.R v - (E.z v).mom1) * ln v := by
  have dEqAdd : (E.sumR : ℝ) = k * R := by simp [BinFm.Data.sumR, hR]
  have inner : t * (E.sumR - (E.rHBd (atTopElim p)).mom1) - 2 * R * ∑ v, δ v ≤ ∑ v, (E.R v - (E.z v).mom1) * ln v := by
    rw [IsCoprimeInt.sum3 E hp, BinFm.Data.sumR, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (IsCoprimeInt.rBd5 (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (IsCoprimeInt.rBd5 (IsCoprimeInt.oneInfty E hp))
  have dualNum2 := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hδ v))
  rw [L2F.pow3 (show totalRank (A.M.Sub Unit) = 1 from A.mass)]
  rw [dEqAdd] at dualNum2 range ⊢
  linarith
end CoprimeCardCondition
theorem atTopAux_9 : ∀ᶠ C in atTop, d.IsCoprimeLog C := by
  obtain ⟨C₁, gam, h₁⟩ := (d.atTopLogCond.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, star, h₂⟩ := (d.atTopAux_16.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (8 * C₁ + C₂)] with C hC k E p hc hp
  have low := gam.logLeMul_6 E (CharZeroInj.triv A)
  have main := (star E p (CharZeroInj.triv A) (fun _ => ∅) hc hp (fun _ _ _ => by simp) fun _ => by simp).1
  have height := mul_nonneg (Real.log_natCast_nonneg (max p.1.natAbs p.2.natAbs)) (sq_nonneg (radius (E.rHBd (atTopElim p))))
  simp only [padicLog, Finset.sum_empty, mul_zero, Finset.sum_const_zero, trivE] at low main
  rw [← ht] at height
  rcases eqZeroOrPosImpRightLe E with h₀ | ⟨hR, hH⟩
  · simp only [h₀, Nat.cast_zero] at low main ⊢
    linarith
  have hLogEqLogLeLog_11 : Real.log (2 * E.H) ≤ Real.log (2 * E.H * E.sumR) := Real.log_le_log (by positivity) (by nlinarith)
  have hLogEqLogLeLog_6 : Real.log (2 * E.sumR) ≤ Real.log (2 * E.H * E.sumR) := Real.log_le_log (by positivity) (by nlinarith)
  have sq := sq_nonneg (E.sumR : ℝ)
  linarith [mul_le_mul_of_nonneg_left hLogEqLogLeLog_11 (mul_nonneg h₁ sq), mul_le_mul_of_nonneg_left hLogEqLogLeLog_6 (mul_nonneg h₁ sq),
    mul_le_mul_of_nonneg_left hLogEqLogLeLog_6 (mul_nonneg h₂ sq),
    mul_le_mul_of_nonneg_right hC (mul_nonneg sq ((logNonneg_20 E.sumR).trans hLogEqLogLeLog_6))]
private theorem logBound_110 {C C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C) (k R H : ℕ) :
    4 * C₁ * ((k * R : ℕ) ^ 2 * Real.log (2 * H) + (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ))) +
      C₂ * (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ)) + 10 * (k ^ 3 * R ^ 2 * Real.log (2 * H)) ≤ log7 C k R H := by
  have expE : (k : ℝ) ^ 2 ≤ k ^ 3 := by
    rw [pow_succ _ 2, sq]
    exact_mod_cast Nat.mul_le_mul_right k (Nat.le_mul_self k)
  have X := mul_nonneg (sq_nonneg (R : ℝ)) (logNonneg_20 H)
  have Y := mul_nonneg (sq_nonneg ((k * R : ℕ) : ℝ)) (logNonneg_20 (k * R))
  have X' := mul_nonneg (pow_nonneg k.cast_nonneg 3) X
  rw [log7, mul_assoc 2 (k : ℝ)]
  rw [Nat.cast_mul] at Y ⊢
  linarith [mul_le_mul_of_nonneg_right hC X', mul_le_mul_of_nonneg_right hC Y, mul_nonneg h₂ X',
    mul_le_mul_of_nonneg_right expE (mul_nonneg h₁ X)]
theorem atTopAux_14 : ∀ᶠ C in atTop, d.IsCoprimeSupp C := by
  obtain ⟨C₁, gam, h₁⟩ := (d.atTopLogCond.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, star, h₂⟩ := (d.atTopAux_16.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (4 * C₁ + C₂ + 10)] with C hC k E R p ν hR hc hp hν
  have dEqAdd : E.sumR = k * R := by simp [BinFm.Data.sumR, hR]
  obtain ⟨𝔓, hd, share⟩ := primesLeInt E hc hp
  obtain ⟨fin, inf⟩ := star E p ν 𝔓 hc hp hd fun v =>
    Finset.disjoint_left.2 fun ℓ hℓ hDecEq => hν ℓ hDecEq v ((share v).1 ℓ hℓ)
  have low := gam.logLeMul_6 E ν
  have err := dEqAdd ▸ logBound_110 h₁ h₂ hC k R E.H
  have hLogEqLogLeLog_11 := logNonneg_20 E.H
  have dualAux_3 : ∀ v, radius (E.z v).negShift * radius (E.rHBd (atTopElim p)).negShift ≤ k * R ^ 2 := fun v => by
    have := mul_le_mul (IsCoprimeInt.rBd2 (E.int v)) (IsCoprimeInt.rBd2 (IsCoprimeInt.oneInfty E hp)) (valNN _) (by positivity)
    rw [hR, dEqAdd, Nat.cast_mul] at this
    linarith
  have expIdentityMemSubalgebra : ∑ v, ∑ ℓ ∈ 𝔓 v, A.logInt ℓ (E.u v p) (E.rHBd (atTopElim p)) (E.z v) ≤
      ∑ v, A.mvP4 (E.u v p) (E.rHBd (atTopElim p)) (E.z v) + 2 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) := by
    refine (Finset.sum_le_sum fun v _ => ((share v).2.2 _ _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (dualAux_3 v) (by positivity)) _)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have mid : ∀ ln hMax3 : Fin k → ℝ, (∀ v, 0 ≤ hMax3 v) →
      (∀ v, ht p - hMax3 v ≤ Real.log |(E.u v p : ℝ)| + ln v) →
      ht p * radius (E.rHBd (atTopElim p)).negShift ^ 2 - 4 * k * R ^ 2 * ∑ v, hMax3 v - 8 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) ≤
        ht p * (radius (E.rHBd (atTopElim p)) ^ 2 - E.sumR ^ 2) + (E.sumR + (E.rHBd (atTopElim p)).mom1) *
          (∑ v, (E.R v - (E.z v).mom1) * padicLog (𝔓 v) (E.u v p) + ∑ v, (E.R v - (E.z v).mom1) * ln v) := by
    intro ln hMax3 pos h
    have := sumBound_21 E hp hR (ht p) (ln := fun v => padicLog (𝔓 v) (E.u v p) + ln v)
      (δ := fun v => hMax3 v + k * (2 * Real.log (2 * E.H))) (fun v => add_nonneg (pos v) (by positivity))
      fun v => by linarith [(share v).2.1, h v]
    simp only [mul_add (E.R _ - _ : ℝ), Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
    linarith
  have hMax3 : ∀ v, ht p - max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤ Real.log |(E.u v p : ℝ)| + 0 := fun v => by
    linarith [le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0]
  refine ⟨?_, fun v => ?_, fun v₀ hvAux h => ?_⟩
  · have := mid (fun _ => 0) _ (fun v => le_max_right _ 0) hMax3
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at this
    linarith
  · have mvP4 := (le_abs_self _).trans (mvPLog (IsCoprimeInt.valNeZero23 E hp v) (E.rHBd (atTopElim p)) (E.z v))
    have err := logBound_110 (C := C) le_rfl le_rfl (by linarith) k R E.H
    have expE : (k : ℝ) ≤ k ^ 3 := by exact_mod_cast Nat.le_self_pow three_ne_zero k
    have X := mul_nonneg (sq_nonneg (R : ℝ)) hLogEqLogLeLog_11
    linarith [mul_le_mul_of_nonneg_right (logBound_80 E hc hp v)
        (mul_nonneg (valNN (E.z v).negShift) (valNN (E.rHBd (atTopElim p)).negShift)),
      mul_le_mul_of_nonneg_left (dualAux_3 v) hLogEqLogLeLog_11, mul_le_mul_of_nonneg_right expE X,
      mul_nonneg (pow_nonneg k.cast_nonneg 3) X]
  ·
    have node : ht p = Real.log |(E.u v₀ p : ℝ)| + Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
      have u : E.u v₀ p = p.1 := by simp [SuppDeg.u, hvAux]
      have h₁ : (p.1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (u ▸ IsCoprimeInt.valNeZero23 E hp v₀)
      have h₂ : (p.2 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
      simp [u, IsCoprimeInt.log15 h, Real.log_div h₂ h₁]
    have := mid (fun v => if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0)
      (fun v => if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0) (fun v => by positivity) fun v => by
        by_cases e : v = v₀
        · simp [e, node]
        · simpa only [ne_eq, e, not_false_eq_true, ite_true, ite_false] using hMax3 v
    have main := inf v₀ hvAux h
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_filter] at this
    rw [show d.logBd16 (E.rHBd (atTopElim p)) (E.z v₀) (k * R) R = d.logBd16 _ _ E.sumR (E.R v₀) by rw [dEqAdd, hR]]
    linarith
end ArakDeg
end APF
end
end
/- P.M02258 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
variable {A : AGG} (d : ArakDeg A)
theorem atTopAux_7 : ∀ᶠ C in atTop, d.SuppMonomialH C := by
  obtain ⟨C₁, star, hC₁⟩ := (d.atTopAux_16.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, gam, hC₂⟩ := (d.atTopLogCond.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₃, hValuePos_31, sections2⟩ := d.oneLeLog4
  filter_upwards [eventually_ge_atTop (C₁ + 8 * C₂ + 2 * C₃ + 329)] with C hC a b c E R₀ R₁ ν ha hab add isRelBind hR₀ hR₁
    fin range mvPIffEval off
  have h : FromColsSubTh.SubIffFam a b c E R₀ R₁ ν := ⟨ha, hab, add, isRelBind, hR₀, hR₁, fin, range, mvPIffEval, off⟩
  have dEqAdd := h.dEqAdd
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2 (by exact_mod_cast add ▸ Nat.le_add_right a b)
  have towerA := sections2 _ R₀ (c / a) (fin 0) (h.int 0) (hx.trans (le_abs_self _))
  rw [abs_of_nonneg (by positivity), Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at towerA
  have above := h.evalEqZero3 d star
  have below := h.finEqRk d towerA
  have sections := gam h.eval8 ν (2 * E.sumR) (by rw [h.evalEqMul]; omega)
  simp only [FromColsSubTh.SubIffFam.eval8, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc,
    Nat.cast_one, Nat.cast_mul, Nat.cast_two, mul_one] at sections
  change _ ≤ d.degSupp ν (h.eval8.sections (2 * E.sumR)) at sections
  have m₁ := FromColsSubTh.logBd25 (m := 2 * E.sumR + 2 * R₁) (n := E.sumR) (by omega) (by nlinarith)
  have m₂ := FromColsSubTh.logBd25 (m := 4 * R₀ + 3) (n := E.sumR) (by omega) (by nlinarith)
  have m₃ := FromColsSubTh.logBd25 (m := (2 * R₀ + 2) * (2 * R₁) + (2 * E.sumR + 2 * R₁)) (n := E.sumR) (by omega) (by nlinarith)
  have n₀ : (R₀ : ℝ) ≤ E.sumR := by exact_mod_cast (by omega : R₀ ≤ E.sumR)
  have n₁ : (R₁ : ℝ) ≤ E.sumR := by exact_mod_cast (by omega : R₁ ≤ E.sumR)
  have r₀ : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have r₁ : (0 : ℝ) ≤ R₁ := R₁.cast_nonneg
  generalize (E.sumR : ℝ) = n at *
  have hn : 1 ≤ n := r₀.trans n₀
  have two : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have l₀ : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log two_pos (by linarith)
  have l₁ : Real.log (2 * R₀) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  have l₂ : Real.log (2 * (2 * n)) ≤ 2 * Real.log (2 * n) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith
  have l₃ : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
  generalize Real.log (2 * n) = L at *
  have hL : 0 ≤ L := two.trans l₀
  have expE : n ^ 2 * L ≤ n ^ 3 * L := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by norm_num)) hL
  have e₁ : Real.log 2 * (R₁ * n) ≤ L * (n * n) := by gcongr
  have e₂ : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ L * (4 * n * (n + n)) := by gcongr
  have e₃ : 2 * R₁ * (C₃ * R₀ ^ 2 * Real.log (2 * R₀) + 3 * lamBinEnt (4 * R₀ + 3)) ≤
      2 * n * (C₃ * n ^ 2 * L + 3 * (32 * n ^ 2 * L)) := by
    have := valNonneg22 (4 * R₀ + 3)
    gcongr
  have e₄ : C₂ * (2 * n) ^ 2 * Real.log (2 * (2 * n)) ≤ C₂ * (2 * n) ^ 2 * (2 * L) := by gcongr
  have e₅ := mul_le_mul_of_nonneg_left expE hC₁
  have e₆ := mul_le_mul_of_nonneg_left expE hC₂
  have e₇ := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ n ^ 3 * L)
  have e₈ : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg c)
  linarith
end ArakDeg
end APF
end
end
/- P.M62650 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
variable {A : AGG} (d : ArakDeg A)
theorem atTopAux_19 : ∀ᶠ C in atTop, d.PrimesLog3 C := by
  obtain ⟨C₀, hC₀⟩ := d.atTopAux_5.exists
  filter_upwards [eventually_ge_atTop (C₀ + 96)] with C hC k E h₀
  exact ⟨PadicPure.rangeA2 E, PadicPure.rangeNonneg2 E, PadicPure.rangeLeLog d E hC₀ hC h₀,
    fun u ℓ z' R' hu hoff fin hz => PadicPure.padicValBd2 d E ℓ h₀ hu hoff fin hz⟩
end ArakDeg
end APF
end
end
/- P.M01621 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
variable {A : AGG} (d : ArakDeg A)
theorem atTopAux_15 : ∀ᶠ C in atTop, d.IsCoprimeMass C := by
  obtain ⟨C₀, h₀, gam⟩ := ((eventually_ge_atTop 0).and d.atTopAux_5).exists
  filter_upwards [eventually_ge_atTop (16 * C₀ + 416)] with C hC k E p hp
  exact ⟨AGG.massA E.toData E.fin (ResTriv.zNeZero3 ℚ hp), ResTriv.errBd d E h₀ gam hC hp⟩
end ArakDeg
end APF
end
end
/- P.M90345 -/
section
open Filter
namespace APF.ArakDeg
variable {A : AGG} (d : ArakDeg A)
theorem existsAtTopFilterUpwards : ∃ C, d.NumMap C := by
  have h : ∀ᶠ C in atTop, d.NumMap C := by
    filter_upwards [eventually_ge_atTop 0, d.atTopAux_17, d.mes4, d.atTopAux_11, d.atTopAux_9, d.atTopAux_14, d.atTopAux_10, d.atTopAux_15,
      d.atTopAux_19, d.atTopAux_7] with C h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    exact ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
  exact h.exists
end APF.ArakDeg
end
/- P.M11889 -/
section
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
open APF
section
open RMA CAT0
open ArakDeg
section
open AGG
variable {A : AGG} (d : ArakDeg A) {y z : A.M.F} {δ R : ℝ}
theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.finInlBound {C : ℝ} (hC : (3 + 4 * √gsRealA) * Real.pi ≤ C) :
    d.InlBd C := by
  intro x δ θ hδ a hx
  have fin : A.IsFinGenerated (((A.F x).discretize δ θ hδ).truncate a) := by
    refine ⟨L2F.rangeInlBd _ θ hδ a, fun b => ?_⟩
    rw [L2F.stepE]
    split_ifs
    exacts [sub24, smsGen ⟨x, _, hx, rfl⟩, sub21]
  have hs : 0 < x.norm + δ := add_pos_of_nonneg_of_pos x.normNonneg hδ
  have bound : ∀ b, -d.deg ((((A.F x).discretize δ θ hδ).truncate a).step b) ≤
      (3 + 4 * √gsRealA) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := fun b => by
    rw [L2F.stepE]
    split_ifs
    · rw [d.degEqZero2, neg_zero]; positivity
    · refine (neg_le.1 (d.step _ ⟨x, _, hx, rfl⟩)).trans ?_
      rw [A.toGsGeo.stepEqNorm hx]
      refine binLeReal x.normNonneg hδ (abs_le.2 ⟨?_, ?_⟩)
      · have := Int.le_ceil ((b - θ) / δ)
        rw [div_le_iff₀ hδ] at this
        linarith
      · have := Int.ceil_lt_add_one ((b - θ) / δ)
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
        linarith
    · rw [d.degEqZero, neg_zero]; positivity
  refine ⟨fin, ?_⟩
  have le := integral_mono (d.intgGtDeg fin).neg
      ((intgGtPow hs).const_mul _) bound
  rw [integral_const_mul, intEqMul hs] at le
  rw [D, ← integral_neg, (A.toGsGeo.normE hx).2]
  exact le.trans (by nlinarith)
theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.degLog_3 {C : ℝ} (hC : 96 ≤ C) : d.LogLog C := by
  intro y z δ R hδ hR xEqZero sr8 hy hz
  have h := d.stepBd10 hδ hR xEqZero sr8 hy hz d.deg d.degEqZero d.degEqZero2 (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.degBd hS hS'
  have pos : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg ((one_le_div hδ).2 (by linarith)))
  have := mul_le_mul_of_nonneg_right hC pos
  simp only [primesLog, D]
  linarith
end
open ArakDeg
section
open AGG
variable {A : AGG} (d : ArakDeg A)
private theorem logBound_121Local11889 {C C' : ℝ} (h : C ≤ C') (H m : ℕ) :
    C * m ^ 2 * Real.log (2 * H * m) ≤ C' * m ^ 2 * Real.log (2 * H * m) := by
  have log : 0 ≤ Real.log (2 * H * m) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * m)
  gcongr
theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.logBound_58 {C : ℝ} (hC : 90 ≤ C) : d.Log6 C := by
  intro k E ν e he
  linarith [RedEmptyLeft.logBd59 E d ν he, logBound_121Local11889 hC E.H e]
private theorem logBound_49Local11889 {C : ℝ} (hC : 90 ≤ C) {k : ℕ} (E : SuppDeg A k) (hR : 1 ≤ E.sumR) {e : ℕ}
    (he : e ≤ 2 * E.sumR + 1) (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.localDefect P (RedEmptyLeft.generalAdj E e) (RedEmptyLeft.numSpan E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) := by
  have law := RedEmptyLeft.logLeDeg E d hR he s
  rw [Finset.sum_neg_distrib] at law
  linarith [d.nonpos _ (finA E.toData E.fin e), logBound_121Local11889 hC E.H E.sumR]
theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.eNNRealToRealNonneg {C : ℝ} (hC : 90 ≤ C) : d.LogDeg C := by
  intro k E e he hR
  refine ⟨?_, fun P => A.localDefect P (RedEmptyLeft.generalAdj E e) (RedEmptyLeft.numSpan E e), fun _ =>
      ENNReal.toReal_nonneg,
    logBound_49Local11889 d hC E hR he, fun P E' h => RedEmptyLeft.subBd10 E d h e⟩
  have law := RedEmptyLeft.logLeDeg E d hR he ∅
  rw [Finset.sum_empty, add_zero] at law
  linarith [logBound_121Local11889 hC E.H E.sumR]
theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.hpSumLeSum {C : ℝ} (hC : 90 ≤ C) :
    d.EvalPrimes C := by
  intro k E
  refine ⟨RedEmptyLeft.evalA2 E, RedEmptyLeft.evalNonnegA E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => RedEmptyLeft.powEqEval E h hp hp', fun p hp =>
        RedEmptyLeft.dist31 E h hp⟩⟩
  have powNeZero := Finset.sum_le_sum fun P (_ : P ∈ s) =>
    mul_le_mul_of_nonneg_right (RedEmptyLeft.evalLeRange E d P) (Real.log_natCast_nonneg P)
  simp only [Finset.sum_mul] at powNeZero
  rw [Finset.sum_comm] at powNeZero
  refine powNeZero.trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj =>
      logBound_49Local11889 d hC E ?_ ?_ s).trans_eq ?_)
  · have := Finset.mem_range.1 hj
    omega
  · have := Finset.mem_range.1 hj
    omega
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]
end
end
end
end
end
/- P.M77016 -/
section
end
/- P.M24947 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {K : Type} [Field K] {M : FMS.{0} K} {ι : Type} [Fintype ι]
theorem ceilNonposOne (U : M.Sub Unit) : BinFm.IntStep (L2F.ofLatEl U : M.F) 1 := by
  refine ⟨fun a => ?_, L2F.stepEqTop U (by norm_num), L2F.stepEqBot3 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [L2F.stepEqBot2, h₀, h₁]
def dataAux_2 {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (U : Fin k → M.Sub Unit) : BinFm.Data M k where
  g v := BinFm.toZeroMat (c v : OnePoint K)
  det v := onePtNeZero (c v)
  pairwise_point_ne := pairwiseNeOnePt h
  z v := L2F.ofLatEl (U v)
  R _ := 1
  int v := ceilNonposOne (U v)
def subAux_72 (ϑ : ℝ) (r : ℕ) (z : M.F) (v : Fin (2 * r)) : M.Sub Unit := z.step (((v : ℕ) + 1 - r) * ϑ)
variable [Infinite K]
open Classical in
def injectiveData (hM : M.mass = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) (s : K) : M.F :=
  if h : Function.Injective (ν ∘ σ) then
    (ϑ • ((dataAux_2 (ν ∘ σ) h fun v => subAux_72 ϑ r (z (σ v)) v).h hM).fiber (s, 1)).shift (-(r * ϑ))
  else 0
open Classical in
def injectiveData_2 (hM : M.mass = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  if h : Function.Injective (ν ∘ σ) then
    ϑ ^ 2 * ((dataAux_2 (ν ∘ σ) h fun v => subAux_72 ϑ r (z (σ v)) v).h hM).rHEqSupp
  else 0
end APF.ResGeo
end
end
/- P.M46990 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
section PlaceSumIdentityCondition
variable {K : Type} [Field K] {M : FMS.{0} K} {k : ℕ}
def onePt2 (K : Type) [Field K] : Fin 3 → OnePoint K := ![((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty]
def mat12 (ρ : ℕ) (x : M.F) : M.F := (x.discretize 1 0 one_pos).truncate ρ
end PlaceSumIdentityCondition
variable {p : ℕ} [Fact p.Prime] [NeZero p]
end APF.Ultralimits
end
end
/- P.M63347 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
section srAux7
variable {A : AGG} (d : ArakDeg A) (R : UFTopUnif) (lam : ℕ → ℕ)
structure IntLog (y : ℕ → A.M.F) : Prop where
  fin : ∀ i, A.IsFinGenerated (y i)
  range : ∃ ρ : ℕ → ℕ, (∀ i, BinFm.IntStep (y i) (ρ i)) ∧
    (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)
  mean : (fun i => (y i).mom1) =o[(R.U : Filter ℕ)] fun i => (lam i : ℝ)
  height : (fun i => d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (lam i : ℝ) ^ 2 * R.J i
abbrev filterAux_6 (A : AGG) := separationQuotientUltrafilter R.U (fun _ => A.M.F) (fun _ => 0) fun i => 1 / (lam i : ℝ)
def InlH (y : ℕ → A.M.F) (x : filterAux_6 R lam A) : Prop := IntLog d R lam y ∧ ∃ h, x = SeparationQuotient.mk ⟨y, h⟩
def lam5 (a : ℝ≥0) : Set (filterAux_6 R lam A) :=
  {x | ∃ y, InlH d R lam y x ∧ ∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) ⌈(a : ℝ) * lam i⌉₊}
def lamA : Set (filterAux_6 R lam A) := {x | ∃ y, InlH d R lam y x} ∩ closure (⋃ a, lam5 d R lam a)
noncomputable def sInfInlCond (x : filterAux_6 R lam A) : ℝ :=
  sInf {r | ∃ y, InlH d R lam y x ∧ r = ultralimit R.U fun i => d.D (y i) / ((lam i : ℝ) ^ 2 * R.J i)}
def InlCondLamCond (x : filterAux_6 R lam A) (w : ∀ p : ℕ × Nat.Primes, (A.res p.2).M.F) : Prop :=
  ∃ y, InlH d R lam y x ∧ (fun p => dist (A.reduceFil p.2 (y p.1)) (w p)) =o[R.filterPrimes] fun p => (lam p.1 : ℝ)
end srAux7
structure IndepH (R : UFTopUnif) where
  A : AGG
  d : ArakDeg A
  c₀ : ℝ
  hA : d.NumMap c₀
  lam : ℕ → ℕ
  tendstoGtLam_2 : Tendsto lam atTop atTop
  powBd15 : ∀ᶠ i in atTop, Real.log (R.J i) ≤ lam i
  lamLeExp : ∀ᶠ i in atTop, (lam i : ℝ) ≤ R.J i ^ (1 / 20 : ℝ)
  κ : ℝ
  κ₁ : ℝ
  hValuePos_7 : 0 < κ
  mvPolynomialIff : ℕ → ℝ
  naturalAux_20 : ℕ → ℝ
  hTendstoGtLam : Tendsto (fun i => mvPolynomialIff i / (lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 κ)
  hTendstoGtLam_2 : Tendsto (fun i => naturalAux_20 i / lam i) (R.U : Filter ℕ) (𝓝 κ₁)
  ζ : ∀ p : ℕ × Nat.Primes, BotCases (p := p.2) (A.res p.2) R.n
  lam3 : ∀ᶠ p in R.filterPrimes, SmOnePt (ζ p) (mvPolynomialIff p.1) (naturalAux_20 p.1) (lam p.1)
  rangeAux_3 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin R.n → ℝ≥0) (k : ℕ) (ε : ℝ), α ≠ γ →
    SubMem (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < ε →
    ∀ᶠ p in R.filterPrimes, Ar5 (ζ p) (mvPolynomialIff p.1) α γ a k (ε * (lam p.1 : ℝ) ^ 2)
  lift : ∀ z, R.FilterLogCond z → ∀ j : Fin R.n, ∃ (L : smVarieties) (y : ℕ → A.M.F) (E : _), R.MesUnif L z ∧ IntLog d R lam y ∧
    ultralimit R.U (fun i => d.D (y i) / ((lam i : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.logLeRk2 z ∧ R.FilterPrimesPrimes (fun _ : Unit => L) E ∧
    (fun p => dist (A.reduceFil p.2 (y p.1)) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes] fun p => (lam p.1 : ℝ)
end APF.Ultralimits
end
end
/- P.M91281 -/
section
open scoped NNReal BigOperators
namespace APF.Ultralimits.IsBigAsymptotics
open RMA
theorem ofApplyEqRange (σ : Type) [DecidableEq σ] (n : ℕ) (κ : ℝ) (x y : σ × Fin n) :
    cardEqT σ n κ x y = cardEqT σ n 1 x y * κ := by
  simp only [cardEqT]
  split_ifs <;> simp
theorem singleSumEqSingleGt {Γ : Type} [Fintype Γ] {E : Unit → MSS → Γ} (h : LocU fun ω α => E α ω) : LocU (E ()) :=
  (ResGeo.iffIndep.1 h).1 ()
theorem distBound_109 {L : Type*} [CRL L] (x y : L2F L) (A : ℝ≥0) :
    dist x (x.truncate A) ≤ 2 * dist x y + dist y (y.truncate A) := by
  have short := (L2F.lipschitzGtLam A).dist_le_mul y x
  rw [NNReal.coe_one, one_mul, dist_comm y x] at short
  linarith [dist_triangle4 x y (y.truncate A) (x.truncate A)]
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {κ κ₁ : ℝ} {l : ℝ≥0}
  (h : SmOnePt ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MSS → ZMod (p ^ n)}
  (hE : LocU fun ω α => E α ω)
include h hE
theorem valEqZero87 : ζ E 0 = 0 := by
  rw [← zero_smul ℝ≥0 (0 : σ × Fin n → ℝ≥0), h.smul E 0 0 hE, RMA.zero_smul']
theorem distLePow_20 (a : σ × Fin n → ℝ≥0) {c : ℝ} {A t : ℝ≥0} (hA : 0 < A) (ht : 0 < t)
    (hc : RMA.radius (ζ E a) ≤ c * t) : dist (ζ E a) ((ζ E a).truncate (A * t)) ≤ 2 * c ^ 2 / A * t := by
  have tail := h.tail E a (A * t) hE
  have hPowLePowLeftEq_3 := pow_le_pow_left₀ (RMA.valNN _) hc 4
  have root : (A * t : ℝ≥0) * dist (ζ E a) ((ζ E a).truncate (A * t)) ≤ 2 * (c * t) ^ 2 :=
    le_of_sq_le_sq (by nlinarith [sq_nonneg ((c * t) ^ 2)]) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hA)]
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < t by exact_mod_cast ht)
  push_cast at root
  linarith
end APF.Ultralimits.IsBigAsymptotics
end
/- P.M66229 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.BddDeg
theorem logLePow_6 (k : ℕ) {s : ℝ} (hs : 0 < s) : ∀ᶠ J : ℝ in atTop, Real.log J ^ k ≤ J ^ s := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop k hs).eventuallyLE, eventually_ge_atTop 0] with J h h₀
  rw [Real.rpow_natCast, Real.norm_of_nonneg (Real.rpow_nonneg h₀ s)] at h
  exact (le_abs_self _).trans h
theorem tendstoGtLog_17 (k : ℕ) : Tendsto (fun J : ℝ => Real.log J ^ k / J) atTop (𝓝 0) :=
  Real.isLittleO_pow_log_id_atTop.tendsto_div_nhds_zero
theorem tendstoGtLog_14 : Tendsto (fun J : ℝ => (Real.log J)⁻¹) atTop (𝓝 0) :=
  Real.tendsto_log_atTop.inv_tendsto_atTop
theorem tendstoSubringMembership : Tendsto srMem atTop (𝓝 0) := by
  have := tendstoGtLog_14.pow 2
  rwa [zero_pow two_ne_zero] at this
variable {b : ℕ} {J : ℝ}
theorem tendstoGtLog_6 (hb : b ≠ 0) : Tendsto (fun J : ℝ => Real.log J ^ b) atTop atTop :=
  (tendsto_pow_atTop hb).comp Real.tendsto_log_atTop
theorem oneLePowLogBoundLe (h : 3 ≤ Real.log J) : (1 : ℝ) ≤ lePrimes b J := (one_le_pow₀ (by linarith)).trans logBd17
theorem logBound_87 (h : 3 ≤ Real.log J) : lePrimes b J ≤ Real.log J ^ (b + 1) := by
  have one : 1 ≤ Real.log J ^ b := one_le_pow₀ (by linarith)
  have := Nat.ceil_lt_add_one (zero_le_one.trans one)
  rw [pow_succ]
  nlinarith
theorem tendstoGtAtTop_51 (hb : b ≠ 0) (m : ℕ) {f : ℝ → ℝ} {κ : ℝ}
    (h : ∀ᶠ J in atTop, |f J - κ * (Real.log J ^ b) ^ m| ≤ 3 * srMem J * (Real.log J ^ b) ^ m) :
    Tendsto (fun J => f J / (lePrimes b J : ℝ) ^ m) atTop (𝓝 κ) := by
  have pos := (tendstoGtLog_6 hb).eventually_gt_atTop 0
  have first : Tendsto (fun J => f J / (Real.log J ^ b) ^ m) atTop (𝓝 κ) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      (by simpa only [mul_zero] using tendstoSubringMembership.const_mul 3))
    filter_upwards [h, pos] with J hJA h₀
    rwa [Real.dist_eq, div_sub' (by positivity), abs_div, abs_of_pos (pow_pos h₀ m), div_le_iff₀ (by positivity),
      mul_comm _ κ]
  have second := (tendsto_nat_ceil_div_atTop.comp (tendstoGtLog_6 hb)).pow m
  have := first.div second (by simp)
  rw [one_pow, div_one] at this
  refine this.congr' (pos.mono fun J h₀ => ?_)
  simp only [Pi.div_apply, Function.comp, div_pow]
  exact div_div_div_cancel_right₀ (by positivity) _ _
end APF.Ultralimits.BddDeg
end
end
/- P.M11041 -/
section
open Filter Topology Asymptotics
noncomputable section
namespace APF.Ultralimits.TransIsLtOne
variable {R : UFTopUnif} (S : IndepH R) {f : ℕ → ℝ}
theorem tendstoGtLam_2 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendstoGtLam_2.mono_left R.hU)
theorem lamBound_3 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i := (tendstoGtLam_2 S).eventually_ge_atTop 1
theorem oneBound_6 (R : UFTopUnif) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i :=
  (R.hJA.mono_left R.hU).eventually_ge_atTop 1
theorem lamPos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) ^ 2 * R.J i := by
  filter_upwards [lamBound_3 S, oneBound_6 R] with i h h'
  positivity
theorem fEqFilter (h : Tendsto (fun i => f i / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    f =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  isLittleO_of_tendsto' ((lamBound_3 S).mono fun _ h₁ h₀ => absurd (h₀ ▸ h₁) (by norm_num)) h
theorem tendstoGtLam_5 {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ c) :
    Tendsto (fun i => f i / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := c).div_atTop (tendstoGtLam_2 S))
  filter_upwards [h] with i hi
  rw [norm_div, Real.norm_natCast]
  exact div_le_div_of_nonneg_right hi (Nat.cast_nonneg _)
theorem filterEq_5 (R : UFTopUnif) (c : ℝ) :
    (fun _ => c) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound |c| ?_
  filter_upwards [oneBound_6 R] with i hi
  exact le_mul_of_one_le_right (abs_nonneg c) ((Real.one_le_rpow hi (by norm_num)).trans (le_abs_self _))
theorem lamEqFilter : (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.lamLeExp, oneBound_6 R] with i hi hJA
  rw [Real.norm_natCast]
  exact hi.trans ((Real.rpow_le_rpow_of_exponent_le hJA (by norm_num)).trans (le_abs_self _))
theorem addEqFilter (h₀ : ∀ i, 0 ≤ f i) (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) (c : ℕ) :
    (fun i => ((⌈f i⌉₊ + c : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) (h.add (filterEq_5 R (1 + c)))
  rw [Real.norm_natCast, Nat.cast_add]
  exact le_trans (by linarith [Nat.ceil_lt_add_one (h₀ i)]) (le_abs_self _)
theorem powEqFilter (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    (fun i => f i ^ 2) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  have power : (fun i => (R.J i ^ (1 / 10 : ℝ)) ^ 2) =o[(R.U : Filter ℕ)] R.J := by
    have base : (fun x : ℝ => x ^ (1 / 5 : ℝ)) =o[atTop] fun x => x ^ (1 : ℝ) := by
      refine isLittleO_of_tendsto' ((eventually_gt_atTop 0).mono fun x hx h => absurd h (by positivity)) ?_
      refine (tendsto_rpow_neg_atTop (show (0 : ℝ) < 4 / 5 by norm_num)).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← Real.rpow_sub hx]
      norm_num
    refine (base.comp_tendsto (R.hJA.mono_left R.hU)).congr' ?_ (.of_forall fun i => Real.rpow_one _)
    filter_upwards [oneBound_6 R] with i hi
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  refine ((h.pow 2).trans_isLittleO power).trans_isBigO (.of_bound' ?_)
  filter_upwards [lamBound_3 S, oneBound_6 R] with i h₁ h₂
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)]
  exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ h₁)
theorem filterLeC_2 (h : f =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |f i / ((S.lam i : ℝ) ^ 2 * R.J i)| ≤ C := by
  obtain ⟨C, hC⟩ := h.bound
  refine ⟨C, ?_⟩
  filter_upwards [hC, lamPos S] with i hi pos
  rwa [abs_div, div_le_iff₀ (abs_pos.2 pos.ne')]
theorem lamEq_14 (i : ℕ) (a : ℝ) : |1 / (S.lam i : ℝ)| * a = a / S.lam i := by
  rw [abs_of_nonneg (by positivity), one_div, inv_mul_eq_div]
end APF.Ultralimits.TransIsLtOne
end
end
/- P.M85574 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA TransIsLtOne
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
abbrev filterAux_6 := APF.Ultralimits.filterAux_6 R S.lam S.A
abbrev IntLog := APF.Ultralimits.IntLog S.d R S.lam
abbrev InlH := APF.Ultralimits.InlH S.d R S.lam
abbrev lam5 := APF.Ultralimits.lam5 S.d R S.lam
abbrev lamA := APF.Ultralimits.lamA S.d R S.lam
abbrev sInfInlCond := APF.Ultralimits.sInfInlCond S.d R S.lam
def ht (y : ℕ → S.A.M.F) : ℝ := ultralimit R.U fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)
theorem lipschitzWithGt (g : ProjVarsAux) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => g i • y :=
  (S.A.toGsGeo.isoAux2 (g i)).lipschitzWith
theorem exFilter (g : ProjVarsAux) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (g i • (0 : S.A.M.F)) 0 ≤ C :=
  ⟨0, .of_forall fun i => by rw [GsGeo.arLeftMat, GsGeo.exFilter, dist_self, mul_zero]⟩
def filterAux_13 (g : ProjVarsAux) : S.filterAux_6 → S.filterAux_6 := (separationQuotientUltrafilter.injEqIsPushout (fun i y => g i • y) 1 (S.lipschitzWithGt g) (S.exFilter g)).choose
theorem lipschitzGtLam (a : ℝ≥0) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => (y.truncate (a * S.lam i)).negShift :=
  .of_dist_le_mul fun y z => (L2F.distBd2 (matE7 S.A) _ _).trans ((L2F.lipschitzGtLam _).dist_le_mul y z)
theorem existsFilter_2 (a : ℝ≥0) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (((0 : S.A.M.F).truncate (a * S.lam i)).negShift) 0 ≤ C :=
  ⟨0, .of_forall fun i => by rw [TransIsLtOne.existsFilter_2, L2F.valEqZero42, dist_self, mul_zero]⟩
def filterAux_12 (a : ℝ≥0) : S.filterAux_6 → S.filterAux_6 :=
  (separationQuotientUltrafilter.injEqIsPushout (fun i y => (y.truncate (a * S.lam i)).negShift) 1 (S.lipschitzGtLam a) (S.existsFilter_2 a)).choose
private abbrev boundedFiltrationFamily := UltrafilterMetricSpaceBddData R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)
private theorem lipschitzWithFilter (g : ProjVarsAux) : LipschitzWith 1 (S.filterAux_13 g) :=
  (separationQuotientUltrafilter.injEqIsPushout _ 1 (S.lipschitzWithGt g) (S.exFilter g)).choose_spec.1
private def boundedFiltrationFamily.map {S : IndepH R} (f : ℕ → S.A.M.F → S.A.M.F) (evalBd : ∀ i, LipschitzWith 1 (f i))
    (zero : ∀ i, f i 0 = 0) (p : S.boundedFiltrationFamily) : S.boundedFiltrationFamily :=
  ⟨fun i => f i (p.val i), p.bdd.imp fun _ h => h.mono fun i hi => le_trans
    (mul_le_mul_of_nonneg_left (by simpa [zero] using (evalBd i).dist_le_mul (p.val i) 0) (abs_nonneg _)) hi⟩
private def boundedFiltrationFamily.valStrictBd {S : IndepH R} (g : ProjVarsAux) : S.boundedFiltrationFamily → S.boundedFiltrationFamily :=
  boundedFiltrationFamily.map (fun i y => g i • y) (S.lipschitzWithGt g) fun i => S.A.toGsGeo.exFilter (g i)
private def boundedFiltrationFamily.inlLeDist {S : IndepH R} (a : ℝ≥0) : S.boundedFiltrationFamily → S.boundedFiltrationFamily :=
  boundedFiltrationFamily.map (fun i y => (y.truncate (a * S.lam i)).negShift) (S.lipschitzGtLam a) fun i => by rw [TransIsLtOne.existsFilter_2, L2F.valEqZero42]
private theorem filterEq_29 (g : ProjVarsAux) (p : S.boundedFiltrationFamily) : S.filterAux_13 g (separationQuotientUltrafilter.mk p) = separationQuotientUltrafilter.mk (p.valStrictBd g) :=
  (separationQuotientUltrafilter.injEqIsPushout _ 1 (S.lipschitzWithGt g) (S.exFilter g)).choose_spec.2 p _ fun _ => rfl
private theorem filterEq_20 (a : ℝ≥0) (p : S.boundedFiltrationFamily) : S.filterAux_12 a (separationQuotientUltrafilter.mk p) = separationQuotientUltrafilter.mk (p.inlLeDist a) :=
  (separationQuotientUltrafilter.injEqIsPushout _ 1 (S.lipschitzGtLam a) (S.existsFilter_2 a)).choose_spec.2 p _ fun _ => rfl
variable {S} {x z : S.filterAux_6} {y y' : ℕ → S.A.M.F}
private theorem boundedFiltrationFamily.tendstoGtDist (p q : S.boundedFiltrationFamily) : Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (separationQuotientUltrafilter.mk p) (separationQuotientUltrafilter.mk q))) :=
  (separationQuotientUltrafilter.tendstoGtDist p q).congr fun i => lamEq_14 S i _
private theorem boundedFiltrationFamily.rep (p : S.boundedFiltrationFamily) (h : S.IntLog y)
    (e : Tendsto (fun i => dist (p.val i) (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.InlH y (separationQuotientUltrafilter.mk p) := by
  obtain ⟨C, hC⟩ := p.bdd
  refine ⟨h, ⟨1 + C, ?_⟩, separationQuotientUltrafilter.mk_eq_mkCore.2 (e.congr fun i => (lamEq_14 S i _).symm)⟩
  filter_upwards [hC, e.eventually_le_const one_pos] with i h₁ h₂
  rw [lamEq_14] at h₁ ⊢
  refine (div_le_div_of_nonneg_right (dist_triangle_left (y i) 0 (p.val i)) (Nat.cast_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add h₂ h₁
private theorem filterEq_32 (h : (fun i => (y i).mom1) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    (fun i => (y' i).mom1) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  have diff : (fun i => (y i).mom1 - (y' i).mom1) =O[(R.U : Filter ℕ)] fun i => dist (y i) (y' i) :=
    .of_bound' (.of_forall fun i => (L2F.subLeDist2 (matE7 S.A) _ _).trans (le_abs_self _))
  simpa using h.sub (diff.trans_isLittleO (fEqFilter S e))
private theorem tendstoGtDist_6 {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (y' i) ≤ c) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
  tendstoGtLam_5 S (h.mono fun _ hi => (abs_of_nonneg dist_nonneg).trans_le hi)
private theorem IntLog.filterEq_10 (h : S.IntLog y) (fin : ∀ i, S.A.IsFinGenerated (y' i)) {t : ℝ}
    (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i :=
  IsBigO.trans (.of_bound' (.of_forall fun i =>
    (Real.norm_of_nonneg (S.d.valNonneg4 (fin i))).trans_le ((le i).trans (le_abs_self _)))) (h.height.const_mul_left t)
theorem InlH.tendstoGtDist (h : S.InlH y x) (h' : S.InlH y' z) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  exact boundedFiltrationFamily.tendstoGtDist ⟨y, b⟩ ⟨y', b'⟩
theorem InlH.tendstoGtLim (h : S.InlH y x) (h' : S.InlH y' z) :
    Tendsto (fun i => RMA.cPair (y i) (y' i) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (RMA.cPair x z)) := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  refine (separationQuotientUltrafilter.tendstoGtLim ⟨y, b⟩ ⟨y', b'⟩).congr fun i => ?_
  rw [one_div, inv_pow, inv_mul_eq_div]
theorem InlH.tendstoGtLam (h : S.InlH y x) :
    Tendsto (fun i => RMA.radius (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (RMA.radius x)) ∧
    Tendsto (fun i => RMA.radius (y i).negShift / S.lam i) (R.U : Filter ℕ) (𝓝 (RMA.radius x)) ∧
    Tendsto (fun i => dist (y i) (y i).negShift / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  have centre : Tendsto (fun i => dist (y i) (y i).negShift / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [dist7 (matE7 S.A)] using h.1.mean.abs_left.tendsto_div_nhds_zero
  have fueterPolyaConjectureStatement : Tendsto (fun i => RMA.radius (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (RMA.radius x)) := by
    obtain ⟨-, b, rfl⟩ := h
    exact (separationQuotientUltrafilter.tendstoGtLam ⟨y, b⟩).congr fun i => lamEq_14 S i _
  refine ⟨fueterPolyaConjectureStatement, fueterPolyaConjectureStatement.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) centre), centre⟩
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ 0) (Nat.cast_nonneg _)
theorem IntLog.tendstoBound_3 (h : S.IntLog y) :
    Tendsto (fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (S.ht y)) ∧ 0 ≤ S.ht y := by
  obtain ⟨C, hC⟩ := filterLeC_2 S h.height
  have lim := tendstoTendstoGt R.U hC
  exact ⟨lim, ge_of_tendsto lim ((lamPos S).mono fun i hi => div_nonneg (S.d.valNonneg4 (h.fin i)) hi.le)⟩
theorem IntLog.idealBd2 (h : S.IntLog y) (hb : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), RMA.radius (y i) ≤ C * S.lam i) :
    ∃ x, S.InlH y x := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨_, h, ⟨C, ?_⟩, rfl⟩
  filter_upwards [hC, lamBound_3 S] with i hi h₁
  rwa [lamEq_14, div_le_iff₀ (by linarith)]
theorem InlH.rootFilter (h : S.InlH y x) (h' : S.IntLog y')
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.InlH y' x := by
  obtain ⟨-, b, rfl⟩ := h
  exact boundedFiltrationFamily.rep ⟨y, b⟩ h' e
theorem supportMonomEq (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧ BinFm.IntStep (y i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (hm : (fun i => (y i).mom1) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (hD : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i) :
    ∃ y', S.IntLog y' ∧ (∀ i, BinFm.IntStep (y' i) (ρ i)) ∧ ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  classical
  set y' : ℕ → S.A.M.F := fun i => if S.A.IsFinGenerated (y i) ∧ BinFm.IntStep (y i) (ρ i) then y i else 0
  have good : ∀ i, S.A.IsFinGenerated (y' i) ∧ BinFm.IntStep (y' i) (ρ i) := fun i => by
    simp only [y']
    split_ifs with hi
    exacts [hi, ⟨.aevalIff, BinFm.IntStep.aevalIff.lam2 (Nat.zero_le _)⟩]
  have statement_eq_proof_type : ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := h.mono fun i hi => ite_eq_left hi
  exact ⟨y', ⟨fun i => (good i).1, ⟨ρ, fun i => (good i).2, hρ⟩,
    hm.congr' (statement_eq_proof_type.mono fun i hi => by simp only [hi]) .rfl,
    hD.congr' (statement_eq_proof_type.mono fun i hi => by simp only [hi]) .rfl⟩, fun i => (good i).2, statement_eq_proof_type⟩
private theorem IntLog.heightLogHeight (h : S.IntLog y) (h' : S.IntLog y') {t : ℝ} (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    S.ht y' ≤ t * S.ht y :=
  le_of_tendsto_of_tendsto h'.tendstoBound_3.1 (h.tendstoBound_3.1.const_mul t) ((lamPos S).mono fun i hi => by
    simp only [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le i) hi.le)
theorem repEqZero_2 : S.InlH (fun _ => 0) 0 :=
  ⟨⟨fun _ => .aevalIff, ⟨fun _ => 0, fun _ => .aevalIff, filterEq_5 R _⟩,
    by simpa only [L2F.valEqZero6] using isLittleO_zero _ _,
    by simpa only [S.d.depEqOne] using isBigO_zero _ _⟩, _, separationQuotientUltrafilter.const2⟩
private theorem IntLog.box (h : S.IntLog y) (h' : S.IntLog y') :
    S.IntLog (fun i => (APF.RMA.box (y i) (y' i))) ∧ S.ht (fun i => (APF.RMA.box (y i) (y' i))) ≤ S.ht y + S.ht y' := by
  obtain ⟨ρ, lab, hρ⟩ := h.range
  obtain ⟨ρ', lab', hLamBd4⟩ := h'.range
  have range : (fun i => ((ρ i + ρ' i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    simpa only [Nat.cast_add] using (hρ.add hLamBd4).add (filterEq_5 R _)
  have powLeAdd := (powEqFilter S range).const_mul_left (2 * S.c₀)
  have le : ∀ i, S.d.D (APF.RMA.box (y i) (y' i)) ≤
      S.d.D (y i) + S.d.D (y' i) + 2 * S.c₀ * ((ρ i + ρ' i + 1 : ℕ) : ℝ) ^ 2 := fun i =>
    logBd70 S.d S.hA.nonneg S.hA.box (by omega) (h.fin i) (h'.fin i) ((lab i).lam2 (by omega))
      ((lab' i).lam2 (by omega))
  have fin := fun i => (h.fin i).box (h'.fin i)
  have adm : S.IntLog fun i => (APF.RMA.box (y i) (y' i)) := by
    refine ⟨fin, ⟨fun i => ρ i + ρ' i, fun i => (lab i).castBox (lab' i), ?_⟩, ?_, ?_⟩
    · simpa only [Nat.cast_add] using hρ.add hLamBd4
    · simpa only [L2F.addE] using h.mean.add h'.mean
    · refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) ((h.height.add h'.height).add powLeAdd.isBigO)
      exact (Real.norm_of_nonneg (S.d.valNonneg4 (fin i))).trans_le ((le i).trans (le_abs_self _))
  have lim := (h.tendstoBound_3.1.add h'.tendstoBound_3.1).add powLeAdd.tendsto_div_nhds_zero
  rw [add_zero] at lim
  refine ⟨adm, le_of_tendsto_of_tendsto adm.tendstoBound_3.1 lim ((lamPos S).mono fun i hi => ?_)⟩
  simp only [← add_div]
  exact div_le_div_of_nonneg_right (le i) hi.le
theorem InlH.box (h : S.InlH y x) (h' : S.InlH y' z) :
    S.InlH (fun i => (APF.RMA.box (y i) (y' i))) (APF.RMA.box x z) ∧ S.ht (fun i => (APF.RMA.box (y i) (y' i))) ≤ S.ht y + S.ht y' := by
  obtain ⟨adm, b, rfl⟩ := h
  obtain ⟨hMulVecLinEq, b', rfl⟩ := h'
  obtain ⟨⟨w, hw⟩, e, sum⟩ := separationQuotientUltrafilter.existsDistBoundBox (⟨y, b⟩ : S.boundedFiltrationFamily) ⟨y', b'⟩
  obtain rfl : w = fun i => (APF.RMA.box (y i) (y' i)) := funext e
  exact ⟨⟨(IntLog.box adm hMulVecLinEq).1, hw, sum⟩, (IntLog.box adm hMulVecLinEq).2⟩
theorem InlH.smul (h : S.InlH y x) (t : ℝ≥0) : ∃ y', S.InlH y' (t • x) ∧ S.ht y' ≤ t * S.ht y ∧
    (∀ i, dist (y' i) (t • y i) ≤ 2) ∧
    ∀ i ρ, BinFm.IntStep (y i) ρ → BinFm.IntStep (y' i) (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨adm, b, rfl⟩ := h
  choose y' fin hD opTgt lab using fun i => exAlgRange S.d (adm.fin i) t
  obtain ⟨ρ, hy, hρ⟩ := adm.range
  have e : Tendsto (fun i => dist (t • y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    tendstoGtDist_6 (.of_forall fun i => (dist_comm _ _).trans_le (opTgt i))
  have hMulVecLinEq : S.IntLog y' :=
    ⟨fin, ⟨_, fun i => lab i _ (hy i), addEqFilter (fun i => by positivity) (hρ.const_mul_left t) 1⟩,
      filterEq_32 (by simpa only [L2F.mul2] using adm.mean.const_mul_left t) e, IntLog.filterEq_10 adm fin hD⟩
  exact ⟨y', boundedFiltrationFamily.rep (separationQuotientUltrafilter.distTendstoNhdsUnique t ⟨y, b⟩) hMulVecLinEq e, IntLog.heightLogHeight adm hMulVecLinEq hD, opTgt, lab⟩
theorem InlH.valStrictBd (h : S.InlH y x) (g : ProjVarsAux) :
    S.InlH (fun i => g i • y i) (S.filterAux_13 g x) ∧ S.ht (fun i => g i • y i) = S.ht y := by
  obtain ⟨adm, b, rfl⟩ := h
  have hD : ∀ i, S.d.D (g i • y i) = S.d.D (y i) := fun i => S.d.actAbsEq (g i) (adm.fin i)
  obtain ⟨ρ, hy, hρ⟩ := adm.range
  refine ⟨⟨⟨fun i => (adm.fin i).valStrictBd _, ⟨ρ, fun i => mapTopBot (hy i) _, hρ⟩, ?_, ?_⟩, _, S.filterEq_29 g ⟨y, b⟩⟩, ?_⟩
  · simpa only [GsGeo.arLeftMat, GsGeo.sgMatEq] using adm.mean
  · simpa only [hD] using adm.height
  · simp only [ht, hD]
theorem InlH.inlLeDist (h : S.InlH y x) (a : ℝ≥0) : ∃ y', S.InlH y' (S.filterAux_12 a x) ∧ S.ht y' ≤ S.ht y ∧
    (∀ i, dist (y' i) (((y i).truncate (a * S.lam i)).negShift) ≤ 3) ∧
    ∀ i, BinFm.IntStep (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := by
  obtain ⟨adm, b, rfl⟩ := h
  obtain ⟨ρ, hy, -⟩ := adm.range
  choose y' fin hD opTgt lab using fun i => distBd29 S.d (adm.fin i) (hy i) (a * S.lam i)
  have lab' : ∀ i, BinFm.IntStep (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := fun i => by
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, mul_assoc] using lab i
  have hD' : ∀ i, S.d.D (y' i) ≤ 1 * S.d.D (y i) := fun i => (hD i).trans_eq (one_mul _).symm
  have e : Tendsto (fun i => dist ((y i).truncate (a * S.lam i)).negShift (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    tendstoGtDist_6 (.of_forall fun i => (dist_comm _ _).trans_le (opTgt i))
  have hMulVecLinEq : S.IntLog y' :=
    ⟨fin, ⟨_, lab', addEqFilter (fun i => by positivity) ((lamEqFilter S).const_mul_left _) 0⟩,
      filterEq_32 (by simpa only [L2F.valEqZero13 (matE7 S.A)] using isLittleO_zero _ _) e,
      IntLog.filterEq_10 adm fin hD'⟩
  refine ⟨y', ?_, one_mul (S.ht y) ▸ IntLog.heightLogHeight adm hMulVecLinEq hD', fun i => (opTgt i).trans (by norm_num), lab'⟩
  rw [S.filterEq_20 a ⟨y, b⟩]
  exact boundedFiltrationFamily.rep _ hMulVecLinEq e
theorem lam5.powDvdIdeal {a} (h : x ∈ S.lam5 a) : x ∈ S.lamA :=
  ⟨h.imp fun _ hy => hy.1, subset_closure (Set.mem_iUnion.2 ⟨a, h⟩)⟩
theorem lam5.mono {a a'} (h : x ∈ S.lam5 a) (ha : a ≤ a') : x ∈ S.lam5 a' :=
  h.imp fun _ hy => ⟨hy.1, hy.2.mono fun _ hi => hi.lam2 (Nat.ceil_mono (by gcongr))⟩
theorem lam5.smul {a} (h : x ∈ S.lam5 a) (t : ℝ≥0) : t • x ∈ S.lam5 (t * a) := by
  obtain ⟨y, rep, hy⟩ := h
  obtain ⟨y', coeffEqAeval, -, -, lab⟩ := InlH.smul rep t
  obtain ⟨ρ, hy', -⟩ := coeffEqAeval.1.range
  set n : ℕ → ℕ := fun i => ⌈((t * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  have e : Tendsto (fun i => dist (y' i) ((y' i).truncate (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    refine tendstoGtDist_6 (c := t + 2) (hy.mono fun i hi => ?_)
    have move := distLeSub (matE7 S.A) (y' i) (⌈(t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊⌉₊ + 1 : ℕ) (n i)
    rw [lamE2 (lab i _ hi)] at move
    refine move.trans (abs_le.2 ?_)
    have h₁ := mul_le_mul_of_nonneg_left (Nat.le_ceil ((a : ℝ) * S.lam i)) t.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)).le
      t.coe_nonneg
    have h₃ := Nat.le_ceil ((t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊)
    have h₄ := Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊ by positivity)
    have h₅ := Nat.le_ceil ((t : ℝ) * a * S.lam i)
    have h₆ := Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) * a * S.lam i by positivity)
    simp only [n]
    push_cast
    constructor <;> linarith [t.coe_nonneg]
  have fin := fun i => (coeffEqAeval.1.fin i).inlLeDist (n i)
  have lab' := fun i => lowCeilLe (hy' i) (n i)
  refine ⟨fun i => (y' i).truncate (n i), coeffEqAeval.rootFilter ⟨fin, ⟨n, lab', ?_⟩, filterEq_32 coeffEqAeval.1.mean e, ?_⟩ e,
    .of_forall lab'⟩
  · exact addEqFilter (fun i => by positivity) ((lamEqFilter S).const_mul_left _) 0
  · exact IntLog.filterEq_10 coeffEqAeval.1 fin fun i => (S.d.negLeNegMonoLe (coeffEqAeval.1.fin i) _).trans_eq (one_mul _).symm
private theorem lam5.box {a a'} (h : x ∈ S.lam5 a) (h' : z ∈ S.lam5 a') : (APF.RMA.box x z) ∈ S.lam5 (a + a' + 2) := by
  obtain ⟨y, rep, hy⟩ := h
  obtain ⟨y', coeffEqAeval, hy'⟩ := h'
  refine ⟨_, (InlH.box rep coeffEqAeval).1, ?_⟩
  filter_upwards [hy, hy', lamBound_3 S] with i hi hi' h₁
  refine (hi.castBox hi').lam2 (Nat.cast_le (α := ℝ).1 (le_trans ?_ (Nat.le_ceil _)))
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₃ := Nat.ceil_lt_add_one (show 0 ≤ (a' : ℝ) * S.lam i by positivity)
  push_cast
  linarith
private theorem lam5.valStrictBd {a} (h : x ∈ S.lam5 a) (g : ProjVarsAux) : S.filterAux_13 g x ∈ S.lam5 a := by
  obtain ⟨y, rep, hy⟩ := h
  exact ⟨_, (InlH.valStrictBd rep g).1, hy.mono fun i hi => mapTopBot hi (g i)⟩
private theorem InlH.filterMemLam (h : S.InlH y x) (a : ℝ≥0) : S.filterAux_12 a x ∈ S.lam5 (2 * a) := by
  obtain ⟨y', rep, -, -, lab⟩ := h.inlLeDist a
  exact ⟨y', rep, .of_forall lab⟩
theorem InlH.powDvdIdeal (h : S.InlH y x)
    (ht : ∀ ε > 0, ∃ a : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ), dist (y i) ((y i).truncate (a * S.lam i)) ≤ ε * S.lam i) :
    x ∈ S.lamA := by
  refine ⟨⟨y, h⟩, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  obtain ⟨a, ha⟩ := ht (ε / 2) (half_pos hε)
  refine ⟨S.filterAux_12 a x, Set.mem_iUnion.2 ⟨_, h.filterMemLam a⟩, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  have bound := h.tendstoGtLam.2.2.add_const (ε / 2)
  obtain ⟨-, b, rfl⟩ := h
  rw [S.filterEq_20 a ⟨y, b⟩, ← zero_add (ε / 2)]
  refine le_of_tendsto_of_tendsto (boundedFiltrationFamily.tendstoGtDist _ _) bound ?_
  filter_upwards [ha, lamBound_3 S] with i hi h₁
  have triA := dist_triangle (y i) (y i).negShift ((y i).truncate (a * S.lam i)).negShift
  have short := L2F.distBd2 (matE7 S.A) (y i) ((y i).truncate (a * S.lam i))
  rw [div_add' _ _ _ (by positivity)]
  exact div_le_div_of_nonneg_right (triA.trans (by linarith)) (Nat.cast_nonneg _)
private theorem coeffMapToIntAlgHom {f : S.filterAux_6 → S.filterAux_6} (hf : Continuous f) (rep : ∀ y x, S.InlH y x → ∃ y', S.InlH y' (f x))
    (bdd : ∀ a, ∀ x ∈ S.lam5 a, ∃ a', f x ∈ S.lam5 a') : ∀ x ∈ S.lamA, f x ∈ S.lamA := by
  rintro x ⟨⟨y, hy⟩, hx⟩
  refine ⟨rep y x hy, map_mem_closure hf hx fun z hz => ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hz
  exact Set.mem_iUnion.2 (bdd a z ha)
variable (S)
theorem filterMemLam_2 : (0 : S.filterAux_6) ∈ S.lamA :=
  lam5.powDvdIdeal (a := 0) ⟨_, repEqZero_2, .of_forall fun _ => BinFm.IntStep.aevalIff.lam2 (Nat.zero_le _)⟩
theorem lamMembership_2 (t : ℝ≥0) : ∀ x ∈ S.lamA, t • x ∈ S.lamA :=
  coeffMapToIntAlgHom (LipschitzWith.of_dist_le_mul fun x z => (RMA.distE t x z).le).continuous
    (fun _ _ h => (h.smul t).imp fun _ h' => h'.1) fun _ _ h => ⟨_, lam5.smul h t⟩
theorem lamGtRange : ∀ x ∈ S.lamA, ∀ z ∈ S.lamA, (APF.RMA.box x z) ∈ S.lamA := by
  rintro x ⟨⟨y, hy⟩, hx⟩ z ⟨⟨y', hy'⟩, hz⟩
  refine ⟨⟨_, (InlH.box hy hy').1⟩, map_mem_closure₂ contGt hx hz fun x hx z hz => ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
  obtain ⟨a', ha'⟩ := Set.mem_iUnion.1 hz
  exact Set.mem_iUnion.2 ⟨_, lam5.box ha ha'⟩
theorem filterMemLam_3 (g : ProjVarsAux) : ∀ x ∈ S.lamA, S.filterAux_13 g x ∈ S.lamA :=
  coeffMapToIntAlgHom (S.lipschitzWithFilter g).continuous (fun _ _ h => ⟨_, (h.valStrictBd g).1⟩) fun a _ h => ⟨a, lam5.valStrictBd h g⟩
theorem filterMemLam (a : ℝ≥0) : ∀ x ∈ S.lamA, S.filterAux_12 a x ∈ S.lam5 (2 * a) :=
  fun _ ⟨⟨_, hy⟩, _⟩ => InlH.filterMemLam hy a
theorem filterEqX (x : S.filterAux_6) : S.filterAux_13 1 x = x := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  exact (S.filterEq_29 1 p).trans (separationQuotientUltrafilter.mk_congrCore (.of_forall fun i => one_smul _ (p.val i)))
theorem filterEq_13 (g h : ProjVarsAux) (x : S.filterAux_6) : S.filterAux_13 (g * h) x = S.filterAux_13 g (S.filterAux_13 h x) := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  rw [S.filterEq_29, S.filterEq_29, S.filterEq_29]
  exact separationQuotientUltrafilter.mk_congrCore (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
theorem filterEq_18 (g : ProjVarsAux) (x z : S.filterAux_6) : S.filterAux_13 g (APF.RMA.box x z) = (APF.RMA.box (S.filterAux_13 g x) (S.filterAux_13 g z)) := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 z
  obtain ⟨w, hw, sum⟩ := separationQuotientUltrafilter.existsDistBoundBox p q
  obtain ⟨w', hw', sum'⟩ := separationQuotientUltrafilter.existsDistBoundBox (boundedFiltrationFamily.valStrictBd g p) (boundedFiltrationFamily.valStrictBd g q)
  rw [sum, S.filterEq_29, S.filterEq_29, S.filterEq_29, sum']
  refine separationQuotientUltrafilter.mk_congrCore (.of_forall fun i => ?_)
  rw [hw']
  exact (congrArg (g i • ·) (hw i)).trans (S.A.toGsGeo.sgAbsEq2 (g i) _ _)
theorem filterEq_7 (g : ProjVarsAux) (t : ℝ≥0) (x : S.filterAux_6) : S.filterAux_13 g (t • x) = t • S.filterAux_13 g x := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  rw [separationQuotientUltrafilter.subfieldEqEq, S.filterEq_29, S.filterEq_29, separationQuotientUltrafilter.subfieldEqEq]
  exact separationQuotientUltrafilter.mk_congrCore (.of_forall fun i => S.A.toGsGeo.sgAbsEq (g i) t (p.val i))
theorem matrixEq_389 (g : ProjVarsAux) (x z : S.filterAux_6) : RMA.cPair (S.filterAux_13 g x) (S.filterAux_13 g z) = RMA.cPair x z := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 z
  rw [S.filterEq_29, S.filterEq_29]
  refine tendsto_nhds_unique (separationQuotientUltrafilter.tendstoGtLim _ _) ((separationQuotientUltrafilter.tendstoGtLim p q).congr fun i => ?_)
  exact congrArg _ (S.A.toGsGeo.mat34 (g i) (p.val i) (q.val i)).symm
end IndepH
end APF.Ultralimits
end
end
/- P.M95573 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
def X : Type := S.lamA
instance : MetricCone S.X := MetricCone.toMetricSpaceSubtype S.lamA S.filterMemLam_2 S.lamMembership_2 S.lamGtRange
instance : MulAction ProjVarsAux S.X where
  smul g x := ⟨S.filterAux_13 g x.1, S.filterMemLam_3 g x.1 x.2⟩
  one_smul x := Subtype.ext (S.filterEqX x.1)
  mul_smul g h x := Subtype.ext (S.filterEq_13 g h x.1)
def D (x : S.X) : ℝ := S.sInfInlCond x.1
def isBddGtFm (a : ℝ≥0) : Set S.X := {x | x.1 ∈ S.lam5 a}
def inlLeDist (a : ℝ≥0) (x : S.X) : S.X := ⟨S.filterAux_12 a x.1, lam5.powDvdIdeal (S.filterMemLam a x.1 x.2)⟩
def rep (x : S.X) : ℕ → S.A.M.F := x.2.1.choose
theorem inlCondRep (x : S.X) : S.InlH (S.rep x) x.1 := x.2.1.choose_spec
def KillingSm (x : S.X) (w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F) : Prop := InlCondLamCond S.d R S.lam x.1 w
open Classical in
def K {σ : Type} [Fintype σ] (Z : σ → smVarieties) (a : σ × Fin R.n → ℝ≥0) : S.X :=
  if h : (∀ α i, Loc (Z α i)) ∧ ∃ x : S.X, ∃ E, R.FilterPrimesPrimes Z E ∧ S.KillingSm x fun p => S.ζ p (E p) a then h.2.choose else 0
def triA (x y z : S.A.M.F) : S.A.M.F := suppMonomialD3 S.A.mass (onePt2 ℚ) ![x, y, z] (0, 1)
def SSImpl (x y z : S.X) : ℝ := ultralimit R.U fun i => RMA.radius (S.triA (S.rep x i) (S.rep y i) (S.rep z i)) / S.lam i
def tendstoGtMvPoly (v : ℕ → ℕ) (y z : S.X) : ℝ :=
  ultralimit R.U fun i => S.A.mvP4 (v i) (S.rep y i) (S.rep z i) / ((S.lam i : ℝ) ^ 2 * R.J i)
structure MetricSpaceBotGtMulActionRepData : Type 1 where
  B : Type
  [mBImpl : MetricSpace B]
  [cBImpl : CAT0 B]
  [botGt : MulAction ProjVarsAux B]
  [iMemRules : IsIsometricSMul ProjVarsAux B]
  ν : S.X → B
  limTop : S.X → B → ℝ
private abbrev fieldProjectionType95573 {T : Sort*} (_ : T) := T
instance fieldProjection95573Aux1Part0 : fieldProjectionType95573 @MetricSpaceBotGtMulActionRepData.mBImpl := @MetricSpaceBotGtMulActionRepData.mBImpl
instance fieldProjection95573Aux1Part1 : fieldProjectionType95573 @MetricSpaceBotGtMulActionRepData.cBImpl := @MetricSpaceBotGtMulActionRepData.cBImpl
instance fieldProjection95573Aux1Part2 : fieldProjectionType95573 @MetricSpaceBotGtMulActionRepData.botGt := @MetricSpaceBotGtMulActionRepData.botGt
instance fieldProjection95573Aux1Part3 : fieldProjectionType95573 @MetricSpaceBotGtMulActionRepData.iMemRules := @MetricSpaceBotGtMulActionRepData.iMemRules
variable {S}
structure MetricSpaceBotGtMulActionRepData.ColumnAxioms (v : S.MetricSpaceBotGtMulActionRepData) : Prop where
  subgroupEquiv_5 : ∀ (g : ProjVarsAux) x, v.ν (g • x) = g • v.ν x
  hDistBound : ∀ x y, dist (v.ν x) (v.ν y) ≤ dist x y
  hDistEq_3 : ∀ x, dist (v.ν x) (v.ν 0) = idealEqLog x
  distZero : ∀ x, CAT0.IsGeodesicallyConcave (v.limTop x)
  valueEqZero_54 : ∀ x, v.limTop x (v.ν 0) = 0
  natAbsEqMul : ∀ (t : ℝ≥0) x p, v.limTop (t • x) p = t * v.limTop x p
  subgroupEquiv_6 : ∀ (g : ProjVarsAux) x p, v.limTop (g • x) (g • p) = v.limTop x p
  subLeDist_3 : ∀ x y p q, (v.limTop x p - v.limTop y p) - (v.limTop x q - v.limTop y q) ≤ dist x y * dist p q
  matrixBound_9 : ∀ x z, matA x z ≤ v.limTop x (v.ν z)
  hDistBound_4 : ∀ x p, dist p (v.ν x) ^ 2 ≤ dist p (v.ν 0) ^ 2 + idealEqLog x ^ 2 - 2 * v.limTop x p
variable (S)
abbrev MvPolyAevalCond := ℕ → ∀ ℓ, S.A.X ℓ
def logFactor (u : ℕ → ℕ) (n n' : S.MvPolyAevalCond) (i : ℕ) : ℝ :=
  (∑ ℓ ∈ valEqZero7 (u i), Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2) /
    (Real.log (u i) * (S.lam i : ℝ) ^ 2)
def IntegralEqFilterCond (u : ℕ → ℕ) (n : S.MvPolyAevalCond) : Prop :=
  (∀ i ℓ, (S.A.pl ℓ).intE (n i ℓ) = 0) ∧ ∃ C, ∀ᶠ i in (R.U : Filter ℕ), S.logFactor u n (fun _ _ => L2Pt.o) i ≤ C
variable {S}
structure SurjTendstoLogFactorRepData (u : ℕ → ℕ) (v : S.MetricSpaceBotGtMulActionRepData) (pt : S.MvPolyAevalCond → v.B) : Prop where
  surj : ∀ p, ∃ n, S.IntegralEqFilterCond u n ∧ pt n = p
  distEqPow : ∀ n n', S.IntegralEqFilterCond u n → S.IntegralEqFilterCond u n' →
    Tendsto (S.logFactor u n n') (R.U : Filter ℕ) (𝓝 (dist (pt n) (pt n') ^ 2))
  existsSmulInvSmulCastNeZero : ∀ (g : ProjVarsAux) n, S.IntegralEqFilterCond u n → S.IntegralEqFilterCond u (fun i ℓ => g i • n i ℓ) ∧ g • pt n = pt fun i ℓ => g i • n i ℓ
  inlCond_2 : ∀ (x : S.X) y, S.InlH y x.1 →
    S.IntegralEqFilterCond u (fun i ℓ => (S.A.pl ℓ).isUnitIffEval (((u i).factorization ℓ : ℝ≥0) • y i)) ∧
    v.ν x = pt fun i ℓ => (S.A.pl ℓ).isUnitIffEval (((u i).factorization ℓ : ℝ≥0) • y i)
  hTendstoGt : ∀ (x : S.X) y n, S.InlH y x.1 → S.IntegralEqFilterCond u n → Tendsto (fun i =>
    (∑ ℓ ∈ valEqZero7 (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2))
    (R.U : Filter ℕ) (𝓝 (v.limTop x (pt n)))
structure LogBoundInlCondFilterRepData (u : ℕ → ℕ) (v : S.MetricSpaceBotGtMulActionRepData) : Prop where
  logBd16 : ∀ (x z : S.X) y y' (ρ ρ' : ℕ → ℕ) (c : ℝ) (t : ℕ → ℚ) (ξ : ℝ≥0), S.InlH y x.1 → S.InlH y' z.1 →
    (∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) (ρ i) ∧ BinFm.IntStep (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ c * S.lam i ∧
      (ρ' i : ℝ) ≤ c * S.lam i ∧ 1 ≤ |t i|) →
    Tendsto (fun i => Real.log |(t i : ℝ)| / Real.log (u i)) (R.U : Filter ℕ) (𝓝 ξ) →
    Tendsto (fun i => S.d.logBd16 (y i) (y' i) (ρ i) (ρ' i) (t i) / ((S.lam i : ℝ) ^ 2 * Real.log (u i)))
      (R.U : Filter ℕ) (𝓝 (v.limTop x (v.ν (ξ • z))))
  col : ∀ (x z : S.X) y y' (c : ℕ) (e : ℝ), S.InlH y x.1 → S.InlH y' z.1 →
    (∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) (c * S.lam i) ∧ BinFm.IntStep (y' i) (c * S.lam i) ∧
      S.d.primesLog (y i) (y' i) ≤ e * ((S.lam i : ℝ) ^ 2 * Real.log (u i))) →
    ∀ n, v.limTop x n + v.limTop z n - e ≤ v.limTop (APF.Ultralimits.MetricCone.box x z) n
end IndepH
end APF.Ultralimits
end
end
/- P.M07773 -/
section
open Filter Topology Asymptotics
open scoped NNReal
noncomputable section
namespace APF.Ultralimits.OfBoundTransIsLittleOTheory
open TransIsLtOne
variable {R : UFTopUnif} {S : IndepH R} {x x' : S.filterAux_6} {y y' : ℕ → S.A.M.F}
theorem cBound_12 (h : S.InlH y x) (fin : ∀ i, S.A.IsFinGenerated (y' i)) {ρ : ℕ → ℕ} (lab : ∀ i, BinFm.IntStep (y' i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (opTgt : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) {c : ℝ}
    (height : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ c + ε) :
    S.InlH y' x ∧ S.ht y' ≤ c := by
  have diff : (fun i => (y i).mom1 - (y' i).mom1) =O[(R.U : Filter ℕ)] fun i => dist (y i) (y' i) :=
    .of_bound' (.of_forall fun i => (L2F.subLeDist2 (matE7 S.A) _ _).trans (le_abs_self _))
  have mean : (fun i => (y' i).mom1) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
    simpa using h.1.mean.sub (diff.trans_isLittleO (fEqFilter S opTgt))
  have bound : (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine .of_bound (c + 1) ?_
    filter_upwards [height 1 one_pos, lamPos S] with i hi pos
    rwa [Real.norm_of_nonneg (S.d.valNonneg4 (fin i)), Real.norm_of_nonneg pos.le, ← div_le_iff₀ pos]
  have adm : S.IntLog y' := ⟨fin, ⟨ρ, lab, hρ⟩, mean, bound⟩
  exact ⟨h.rootFilter adm opTgt,
    le_of_forall_pos_le_add fun ε hε => le_of_tendsto (IndepH.IntLog.tendstoBound_3 adm).1 (height ε hε)⟩
theorem xEq_115 (h : S.InlH y x) (h' : S.InlH y x') : x = x' :=
  eq_of_dist_eq_zero (tendsto_nhds_unique (h.tendstoGtDist h') (by simpa only [dist_self, zero_div] using
    tendsto_const_nhds))
theorem tendstoGtDist3 (h : S.InlH y x) {n : ℕ → ℕ}
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.lam5 a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    Tendsto (fun i => dist (y i) ((y i).truncate (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun ε hε => .of_forall fun i => hε.trans_le (by positivity), fun ε hε => ?_⟩
  obtain ⟨a, x', ⟨b, rep, lab⟩, close, range⟩ := approx (ε / 2) (half_pos hε)
  filter_upwards [lab, range, (h.tendstoGtDist rep).eventually_lt_const close] with i hb hn hi
  have tail := L2F.distBd53 (x := y i) (R := n i) (hb.lam2 hn).exComputableCase
  have := div_le_div_of_nonneg_right tail (Nat.cast_nonneg (S.lam i))
  rw [mul_div_assoc] at this
  linarith
theorem existsLabRange (h : S.InlH y x) {n : ℕ → ℕ}
    (hn : (fun i => (n i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.lam5 a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    ∃ y', S.InlH y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, BinFm.IntStep (y' i) (n i) := by
  obtain ⟨ρ, lab, -⟩ := h.1.range
  have lab' := fun i => lowCeilLe (lab i) (n i)
  have main := cBound_12 h (fun i => (h.1.fin i).inlLeDist (n i)) lab' hn (tendstoGtDist3 h approx) (c := S.ht y)
    fun ε hε => by
      filter_upwards [(IndepH.IntLog.tendstoBound_3 h.1).1.eventually_le_const (lt_add_of_pos_right _ hε), lamPos S]
        with i hi pos
      exact (div_le_div_of_nonneg_right (S.d.negLeNegMonoLe (h.1.fin i) _) pos.le).trans hi
  exact ⟨_, main.1, main.2, lab'⟩
variable (S) in
theorem lamEqFilter_4 :
    (fun i => ((S.lam i ^ 2 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.lamLeExp, oneBound_6 R] with i hi hJA
  have square : R.J i ^ (1 / 10 : ℝ) = (R.J i ^ (1 / 20 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [Real.norm_natCast, square, Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans (le_abs_self _)
theorem lamBound_51 (hx : x ∈ S.lamA) (h : S.InlH y x) :
    ∃ y', S.InlH y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, BinFm.IntStep (y' i) (S.lam i ^ 2) := by
  refine existsLabRange h (lamEqFilter_4 S) fun ε hε => ?_
  obtain ⟨x', hx', close⟩ := Metric.mem_closure_iff.1 hx.2 ε hε
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  refine ⟨a, x', ha, close, ((tendstoGtLam_2 S).eventually_ge_atTop a).mono fun i hi => Nat.ceil_le.2 ?_⟩
  rw [Nat.cast_pow, sq]
  exact mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)
theorem cBound_9 (h : S.InlH y x) {c : ℝ}
    (approx : ∀ ε > 0, ∃ x' ∈ S.lamA, ∃ y', S.InlH y' x' ∧ dist x x' < ε ∧ S.ht y' < c + ε) :
    ∃ y', S.InlH y' x ∧ S.ht y' ≤ c := by
  have step : ∀ k : ℕ, ∃ w : ℕ → S.A.M.F, (∀ i, S.A.IsFinGenerated (w i) ∧ BinFm.IntStep (w i) (S.lam i ^ 2)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (w i) / S.lam i < 1 / ((k : ℝ) + 1) ∧
        S.d.D (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) < c + 1 / ((k : ℝ) + 1) := fun k => by
    obtain ⟨x', powDvdIdeal, y', rep, close, low⟩ := approx _ (Nat.one_div_pos_of_nat (n := k))
    obtain ⟨w, coeffEqAeval, le, lab⟩ := lamBound_51 powDvdIdeal rep
    exact ⟨w, fun i => ⟨coeffEqAeval.1.fin i, lab i⟩, ((h.tendstoGtDist coeffEqAeval).eventually_lt_const close).and
      ((IndepH.IntLog.tendstoBound_3 coeffEqAeval.1).1.eventually_lt_const (le.trans_lt low))⟩
  choose w good small using step
  obtain ⟨m, hm, diag⟩ := tendstoBd2 R.U R.hU _ small
  have evalEqZero_6 : Tendsto (fun i => 1 / ((m i : ℝ) + 1)) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hm
  refine ⟨fun i => w (m i) i, cBound_12 h (fun i => (good _ i).1) (fun i => (good _ i).2) (lamEqFilter_4 S)
    (squeeze_zero' (.of_forall fun i => by positivity) (diag.mono fun i hi => (hi _ le_rfl).1.le) evalEqZero_6)
    fun ε hε => ?_⟩
  filter_upwards [diag, evalEqZero_6.eventually_le_const hε] with i hi small
  linarith [(hi _ le_rfl).2]
variable (S) in
theorem lipschitzWithAux_6 (a : ℝ≥0) : LipschitzWith 1 (S.filterAux_12 a) :=
  (separationQuotientUltrafilter.injEqIsPushout _ 1 (S.lipschitzGtLam a) (S.existsFilter_2 a)).choose_spec.1
theorem xEq_56 {a : ℝ≥0} (h : S.InlH y x)
    (keep : ∀ᶠ i in (R.U : Filter ℕ), (y i).truncate (a * S.lam i) = y i) : S.filterAux_12 a x = x := by
  obtain ⟨y', rep, -, close, -⟩ := h.inlLeDist a
  refine xEq_115 rep (h.rootFilter rep.1 ?_)
  have bound := h.tendstoGtLam.2.2.add (tendstoGtLam_5 S (f := fun _ => 3) (.of_forall fun _ => le_rfl))
  rw [add_zero] at bound
  refine squeeze_zero' (.of_forall fun i => by positivity) (keep.mono fun i hi => ?_) bound
  have := close i
  rw [hi] at this
  rw [← add_div]
  exact div_le_div_of_nonneg_right ((dist_triangle_right _ _ (y i).negShift).trans (by linarith)) (Nat.cast_nonneg _)
theorem xEq_65 {a a' : ℝ≥0} (h : x ∈ S.lam5 a) (ha : a + 1 ≤ a') : S.filterAux_12 a' x = x := by
  obtain ⟨y, rep, lab⟩ := h
  refine xEq_56 rep ?_
  filter_upwards [lab, lamBound_3 S] with i hi h₁
  refine L2F.LowS.lamE2 (hi.exComputableCase.mono ?_)
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 ha) (Nat.cast_nonneg (S.lam i))
  push_cast at h₃ ⊢
  linarith
end APF.Ultralimits.OfBoundTransIsLittleOTheory
end
end
